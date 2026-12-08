#!/usr/bin/env python3
"""
Панель управления Авито-монитором: сервер + Telegram Mini App.

Что делает:
  * отдаёт страницу мини-приложения (static/index.html) и API для неё;
  * принимает от парсера на ПК найденные объявления и статус;
  * сам отправляет уведомления в Telegram (очередь outbox, с повторами);
  * хранит настройки, список поисков и историю в SQLite.

Запуск: start_panel.bat (локально) или `python server.py` (на сервере).
"""
import functools
import hashlib
import hmac
import json
import logging
import math
import os
import re
import sqlite3
import threading
import time
from datetime import datetime, timedelta, timezone
from html import escape
from pathlib import Path
from urllib.parse import parse_qsl

import requests
from flask import Flask, jsonify, request, send_from_directory

try:  # приводит «в Дятьково», «в Жуковке», «в Орле» к начальной форме; без неё работает хуже
    import pymorphy3

    _MORPH = pymorphy3.MorphAnalyzer()
except Exception:  # noqa: BLE001
    _MORPH = None

BASE_DIR = Path(__file__).resolve().parent


# ----------------------------------------------------------------- настройки
def load_env(path: Path) -> None:
    if not path.exists():
        return
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        os.environ.setdefault(key.strip(), value.strip().strip('"').strip("'"))


load_env(BASE_DIR / "panel.env")

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
OWNER_ID = int(os.getenv("OWNER_ID", "0") or 0)
WORKER_KEY = os.getenv("WORKER_KEY", "").strip()
PUBLIC_URL = os.getenv("PUBLIC_URL", "").strip()
DEV_MODE = os.getenv("DEV_MODE", "0") == "1"
HOST = os.getenv("HOST", "0.0.0.0")
PORT = int(os.getenv("PORT", "3000"))
TG_PROXY = os.getenv("TELEGRAM_PROXY", "").strip()
DATA_DIR = Path(os.getenv("DATA_DIR", str(BASE_DIR / "data")))
DATA_DIR.mkdir(parents=True, exist_ok=True)
DB_PATH = DATA_DIR / "panel.db"

VERSION = "r11"  # версия сервера: видна в /health и в панели, помогает понять, что обновление применилось
ONLINE_WINDOW = 150  # парсер считается «на связи», если выходил на связь не позже 2,5 минут назад
OFFLINE_ALERT_AFTER = 420
MAX_NOTIFY_PER_BATCH = 15
MAX_SEARCHES = 10
BUILD = "reminder1"  # метка сборки сервера, видна в /health
REMINDER_ENABLED = os.getenv("REMINDER_ENABLED", "1") != "0"
REMINDER_HOUR = int(os.getenv("REMINDER_HOUR", "20"))  # во сколько присылать напоминание
REMINDER_TZ = int(os.getenv("REMINDER_TZ_OFFSET", "3"))  # часовой пояс в часах от UTC, 3 = Москва (Брянск)
REMINDER_MAX_LATE = 4 * 3600  # если сервер проспал время дольше, чем на 4 часа, напоминание пропускаем
REMINDER_TEXT = (
    "🔔 <b>Напоминание</b>\n\n"
    "Загляни за ежедневными бонусами:\n"
    "• Рубап\n"
    "• Озон\n"
    "• Яндекс Маркет: https://market.yandex.ru/kolesoprizov?source=home_coin"
)

logging.basicConfig(level=logging.INFO, format="%(asctime)s  %(message)s", datefmt="%d.%m %H:%M:%S")
log = logging.getLogger("panel")


def safe(text) -> str:
    """Убирает токен бота из текста (в ошибках requests он встречается в адресе)."""
    s = str(text)
    return s.replace(BOT_TOKEN, "***") if BOT_TOKEN else s


# ---------------------------------------------------------------------- база
SCHEMA = """
CREATE TABLE IF NOT EXISTS kv (key TEXT PRIMARY KEY, value TEXT);
CREATE TABLE IF NOT EXISTS searches (
    id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, url TEXT NOT NULL,
    enabled INTEGER NOT NULL DEFAULT 1, created INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS seen (
    search_id INTEGER NOT NULL, item_id TEXT NOT NULL, PRIMARY KEY (search_id, item_id));
CREATE TABLE IF NOT EXISTS found (
    id INTEGER PRIMARY KEY AUTOINCREMENT, search_id INTEGER NOT NULL, item_id TEXT NOT NULL,
    title TEXT, price TEXT, date_text TEXT, url TEXT, found_at INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS outbox (
    id INTEGER PRIMARY KEY AUTOINCREMENT, text TEXT NOT NULL,
    sent INTEGER NOT NULL DEFAULT 0, created INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS geo_cache3 (
    city_key TEXT NOT NULL, center_key TEXT NOT NULL, radius INTEGER NOT NULL,
    found INTEGER NOT NULL, dist REAL, PRIMARY KEY (city_key, center_key, radius));
CREATE TABLE IF NOT EXISTS favorites (
    id INTEGER PRIMARY KEY AUTOINCREMENT, item_key TEXT NOT NULL UNIQUE, search_id INTEGER,
    search_name TEXT, title TEXT, price TEXT, location TEXT, date_text TEXT, url TEXT,
    fav_at INTEGER NOT NULL);
"""

_con = None
_lock = threading.RLock()


def init_db() -> None:
    global _con
    _con = sqlite3.connect(DB_PATH, check_same_thread=False)
    _con.row_factory = sqlite3.Row
    with _lock:
        _con.executescript(SCHEMA)
        # миграции для баз, созданных старой версией
        def cols(table):
            return {r["name"] for r in _con.execute(f"PRAGMA table_info({table})")}

        if "location" not in cols("found"):
            _con.execute("ALTER TABLE found ADD COLUMN location TEXT")
        if "markup" not in cols("outbox"):
            _con.execute("ALTER TABLE outbox ADD COLUMN markup TEXT")
        _con.commit()


def run(sql: str, args=()):
    with _lock:
        cur = _con.execute(sql, args)
        _con.commit()
        return cur


def rows(sql: str, args=()) -> list:
    with _lock:
        return [dict(r) for r in _con.execute(sql, args).fetchall()]


def one(sql: str, args=()):
    r = rows(sql, args)
    return r[0] if r else None


def kv_get(key: str, default=None):
    r = one("SELECT value FROM kv WHERE key=?", (key,))
    return r["value"] if r else default


def kv_set(key: str, value) -> None:
    run("INSERT OR REPLACE INTO kv(key, value) VALUES (?, ?)", (key, str(value)))


def kv_get_json(key: str, default):
    raw = kv_get(key)
    try:
        return json.loads(raw) if raw else default
    except ValueError:
        return default


DEFAULT_SETTINGS = {
    "paused": False,
    "interval_min": 60,
    "interval_max": 120,
    "price_min": None,
    "price_max": None,
    "stop_words": [],
    "only_main_list": True,  # не брать блок «ещё объявления» из других регионов под основной выдачей
    "cities": [],  # если указаны, пропускаем только объявления из этих городов
    "skip_delivery": False,  # пропускать «доставку» без района: часто это продавцы из других городов
    "geo_center": "",  # центр поиска (город), например «Брянск»
    "geo_radius_km": 0,  # радиус в километрах по прямой, 0 — выключено
}


def get_settings() -> dict:
    s = dict(DEFAULT_SETTINGS)
    s.update(kv_get_json("settings", {}))
    return s


def save_settings(s: dict) -> None:
    kv_set("settings", json.dumps(s, ensure_ascii=False))


def enqueue(text: str, markup=None) -> None:
    run(
        "INSERT INTO outbox(text, markup, created) VALUES (?, ?, ?)",
        (text, json.dumps(markup) if markup else None, int(time.time())),
    )


def fav_markup(found_id: int, is_fav: bool) -> dict:
    label = "❤️ В избранном" if is_fav else "🤍 В избранное"
    return {"inline_keyboard": [[{"text": label, "callback_data": f"fav:{found_id}"}]]}


def toggle_favorite(found_id: int):
    """True: добавлено, False: убрано, None: объявление не найдено."""
    f = one(
        "SELECT f.*, s.name AS search_name FROM found f LEFT JOIN searches s ON s.id = f.search_id WHERE f.id=?",
        (found_id,),
    )
    if not f:
        return None
    key = f"{f['search_id']}:{f['item_id']}"
    if one("SELECT id FROM favorites WHERE item_key=?", (key,)):
        run("DELETE FROM favorites WHERE item_key=?", (key,))
        return False
    run(
        "INSERT INTO favorites(item_key, search_id, search_name, title, price, location, date_text, url, fav_at) "
        "VALUES (?,?,?,?,?,?,?,?,?)",
        (key, f["search_id"], f["search_name"], f["title"], f["price"], f["location"], f["date_text"], f["url"], int(time.time())),
    )
    return True


# ------------------------------------------------------------------ Telegram
def tg_call(method: str, payload: dict, timeout: int = 20):
    sess = requests.Session()
    kwargs = {}
    if TG_PROXY:
        sess.trust_env = False
        kwargs["proxies"] = {"http": TG_PROXY, "https": TG_PROXY}
    return sess.post(f"https://api.telegram.org/bot{BOT_TOKEN}/{method}", json=payload, timeout=timeout, **kwargs)


def tg_send(text: str, markup=None):
    """Возвращает (успех, сколько секунд подождать до повтора)."""
    payload = {"chat_id": OWNER_ID, "text": text, "parse_mode": "HTML", "disable_web_page_preview": False}
    if markup:
        payload["reply_markup"] = markup
    r = tg_call("sendMessage", payload)
    if r.status_code == 200:
        return True, 0
    retry = 0
    if r.status_code == 429:
        try:
            retry = int(r.json()["parameters"]["retry_after"])
        except Exception:  # noqa: BLE001
            retry = 10
    log.warning("Telegram вернул %s: %s", r.status_code, safe(r.text[:200]))
    return False, retry


# ------------------------------------------------------------ ежедневное напоминание
def next_reminder_after(ts: float) -> int:
    """Ближайшее время REMINDER_HOUR:00 строго после момента ts (в нужном часовом поясе)."""
    tz = timezone(timedelta(hours=REMINDER_TZ))
    now = datetime.fromtimestamp(ts, tz)
    t = now.replace(hour=REMINDER_HOUR, minute=0, second=0, microsecond=0)
    if t <= now:
        t += timedelta(days=1)
    return int(t.timestamp())


def reminder_markup() -> dict:
    return {"inline_keyboard": [[
        {"text": "✅ Перешёл", "callback_data": "rem:done"},
        {"text": "⏰ Отложить на час", "callback_data": "rem:snooze"},
    ]]}


def send_reminder(chat_id=None) -> bool:
    try:
        r = tg_call(
            "sendMessage",
            {
                "chat_id": chat_id or OWNER_ID,
                "text": REMINDER_TEXT,
                "parse_mode": "HTML",
                "disable_web_page_preview": True,
                "reply_markup": reminder_markup(),
            },
        )
        if r.status_code == 200:
            return True
        log.warning("Напоминание не отправлено: %s %s", r.status_code, safe(r.text[:200]))
    except Exception as e:  # noqa: BLE001
        log.warning("Напоминание не отправлено: %s", safe(e)[:200])
    return False


def reminder_tick(now: float):
    """Проверяет, не пора ли напомнить. False: пора, но отправить не удалось (повторим позже)."""
    st = kv_get_json("reminder", {})
    if "next" not in st:
        st["next"] = next_reminder_after(now)
        kv_set("reminder", json.dumps(st))
        return True
    daily_due = now >= st["next"]
    snooze_due = bool(st.get("snooze")) and now >= st["snooze"]
    if not (daily_due or snooze_due):
        return True
    late = (now - st["next"] > REMINDER_MAX_LATE) if daily_due and not snooze_due else False
    if not late and not send_reminder():
        return False
    if late:
        log.info("Напоминание пропущено: сервер был недоступен в нужное время")
    else:
        log.info("Напоминание отправлено")
    if daily_due:
        st["next"] = next_reminder_after(now)  # следующее: завтра в REMINDER_HOUR:00
    if snooze_due:
        st["snooze"] = 0
    kv_set("reminder", json.dumps(st))
    return True


def reminder_answer(kind: str, now: float) -> str:
    """Нажатие кнопки под напоминанием. kind: done или snooze. Возвращает текст-подтверждение."""
    st = kv_get_json("reminder", {})
    if kind == "snooze":
        st["snooze"] = int(now) + 3600
        text = "Напомню через час ⏰"
    else:
        st["snooze"] = 0  # отложенных повторов больше не нужно; завтрашнее напоминание уже запланировано
        text = "Отмечено ✅ Завтра напомню снова"
    kv_set("reminder", json.dumps(st))
    return text


def notifier_loop() -> None:
    """Отправляет сообщения из очереди и следит, что парсер на ПК жив."""
    last_cleanup = 0
    while True:
        delay = 5
        try:
            now = int(time.time())
            seen_ts = kv_get("worker_seen")
            if seen_ts and now - int(seen_ts) > OFFLINE_ALERT_AFTER and kv_get("offline_alerted") != "1":
                kv_set("offline_alerted", "1")
                enqueue("⚠️ Парсер на ПК не выходит на связь больше 7 минут (компьютер выключен или спит?).")

            if BOT_TOKEN and OWNER_ID and REMINDER_ENABLED:
                if reminder_tick(now) is False:
                    delay = max(delay, 30)
            if BOT_TOKEN and OWNER_ID:
                for r in rows("SELECT id, text, markup FROM outbox WHERE sent=0 ORDER BY id LIMIT 5"):
                    ok, retry = tg_send(r["text"], json.loads(r["markup"]) if r["markup"] else None)
                    if not ok:
                        delay = max(20, retry)
                        break
                    run("UPDATE outbox SET sent=1 WHERE id=?", (r["id"],))
                    delay = 1
                    time.sleep(0.5)

            if now - last_cleanup > 3600:
                last_cleanup = now
                run("DELETE FROM outbox WHERE sent=1 AND created<?", (now - 7 * 86400,))
                run("DELETE FROM found WHERE found_at<?", (now - 30 * 86400,))
        except Exception as e:  # noqa: BLE001
            log.warning("Отправка не удалась: %s", safe(e)[:200])
            delay = 30
        time.sleep(delay)


def handle_callback(cb: dict) -> None:
    cid = cb.get("id")
    user_id = (cb.get("from") or {}).get("id")
    data = cb.get("data", "")
    if user_id != OWNER_ID:
        tg_call("answerCallbackQuery", {"callback_query_id": cid, "text": "Нет доступа"})
        return
    if data in ("rem:done", "rem:snooze"):
        kind = data.split(":")[1]
        text = reminder_answer(kind, time.time())
        tg_call("answerCallbackQuery", {"callback_query_id": cid, "text": text})
        msg = cb.get("message") or {}
        if msg.get("message_id") and (msg.get("chat") or {}).get("id"):
            label = "✅ Перешёл" if kind == "done" else "⏰ Напомню через час"
            tg_call(
                "editMessageReplyMarkup",
                {
                    "chat_id": msg["chat"]["id"],
                    "message_id": msg["message_id"],
                    "reply_markup": {"inline_keyboard": [[{"text": label, "callback_data": "noop"}]]},
                },
            )
        return
    if data == "noop":
        tg_call("answerCallbackQuery", {"callback_query_id": cid})
        return
    if data.startswith("fav:"):
        fid = to_int_or_none(data[4:])
        state = toggle_favorite(fid) if fid is not None else None
        if state is None:
            tg_call("answerCallbackQuery", {"callback_query_id": cid, "text": "Объявление не найдено (оно уже удалено из истории)."})
            return
        tg_call(
            "answerCallbackQuery",
            {"callback_query_id": cid, "text": "Добавлено в избранное ❤️" if state else "Убрано из избранного"},
        )
        msg = cb.get("message") or {}
        if msg.get("message_id") and (msg.get("chat") or {}).get("id"):
            tg_call(
                "editMessageReplyMarkup",
                {"chat_id": msg["chat"]["id"], "message_id": msg["message_id"], "reply_markup": fav_markup(fid, state)},
            )


def updates_loop() -> None:
    """Проверяет связь с Telegram и отвечает на сообщения: кнопкой, открывающей панель."""
    try:
        r = tg_call("getMe", {})
        if r.status_code == 200:
            log.info("Telegram: бот @%s подключён", r.json()["result"].get("username"))
        else:
            log.warning("Telegram getMe: %s %s", r.status_code, safe(r.text[:200]))
    except Exception as e:  # noqa: BLE001
        log.warning("Telegram недоступен с сервера: %s", safe(e)[:200])
    try:
        tg_call("deleteWebhook", {"drop_pending_updates": False})
    except Exception:  # noqa: BLE001
        pass
    offset = 0
    while True:
        try:
            r = tg_call(
                "getUpdates",
                {"offset": offset, "timeout": 25, "allowed_updates": ["message", "callback_query"]},
                timeout=40,
            )
            if r.status_code != 200:
                log.warning("getUpdates: %s %s", r.status_code, safe(r.text[:200]))
                time.sleep(20)
                continue
            for u in r.json().get("result", []):
                offset = u["update_id"] + 1
                if u.get("callback_query"):
                    try:
                        handle_callback(u["callback_query"])
                    except Exception as e:  # noqa: BLE001
                        log.warning("callback не обработан: %s", safe(e)[:200])
                    continue
                m = u.get("message") or {}
                chat_id = (m.get("chat") or {}).get("id")
                user_id = (m.get("from") or {}).get("id")
                if not chat_id or user_id != OWNER_ID:
                    continue  # чужим не отвечаем
                if (m.get("text") or "").strip().lower() in ("/reminder", "/напоминание"):
                    send_reminder(chat_id)  # проверка: прислать напоминание прямо сейчас
                    continue
                url = effective_public_url()
                if url:
                    payload = {
                        "chat_id": chat_id,
                        "text": "Панель управления мониторингом Авито:",
                        "reply_markup": {"inline_keyboard": [[{"text": "Открыть панель", "web_app": {"url": url}}]]},
                    }
                else:
                    payload = {
                        "chat_id": chat_id,
                        "text": "Панель ещё не подключена. Задай кнопку меню в @BotFather "
                        "(/mybots, бот, Bot Settings, Menu Button) с адресом сервера и открой панель этой кнопкой.",
                    }
                tg_call("sendMessage", payload)
        except Exception as e:  # noqa: BLE001
            log.warning("getUpdates не удалось: %s", safe(e)[:200])
            time.sleep(20)


def menu_reset() -> None:
    """Сбрасывает «личную» кнопку меню в чате владельца на настройку по умолчанию из @BotFather.
    Старые копии бота могли оставить в чате кнопку со своим адресом, и она перебивает BotFather."""
    while True:
        try:
            r = tg_call("setChatMenuButton", {"chat_id": OWNER_ID, "menu_button": {"type": "default"}})
            if r.status_code == 200:
                log.info("Кнопка меню в чате сброшена на настройку из @BotFather")
                return
            log.warning("setChatMenuButton(default): %s", safe(r.text[:200]))
        except Exception as e:  # noqa: BLE001
            log.warning("Не удалось сбросить кнопку меню: %s", safe(e)[:200])
        time.sleep(60)


def menu_setter() -> None:
    """Один раз ставит в чате с ботом кнопку меню, открывающую панель."""
    while True:
        try:
            r = tg_call(
                "setChatMenuButton",
                {
                    "chat_id": OWNER_ID,
                    "menu_button": {"type": "web_app", "text": "Панель", "web_app": {"url": PUBLIC_URL}},
                },
            )
            if r.status_code == 200:
                log.info("Кнопка меню «Панель» установлена")
                return
            log.warning("setChatMenuButton: %s", safe(r.text[:200]))
        except Exception as e:  # noqa: BLE001
            log.warning("setChatMenuButton не удалось: %s", safe(e)[:200])
        time.sleep(60)


# --------------------------------------------------------------- авторизация
def check_init_data(init_data: str):
    """Проверяет подпись данных Telegram Mini App. Возвращает dict пользователя или None."""
    if not init_data or not BOT_TOKEN:
        return None
    pairs = dict(parse_qsl(init_data, keep_blank_values=True))
    their_hash = pairs.pop("hash", None)
    if not their_hash:
        return None
    data_check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
    secret = hmac.new(b"WebAppData", BOT_TOKEN.encode(), hashlib.sha256).digest()
    calc = hmac.new(secret, data_check.encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(calc, their_hash):
        return None
    try:
        if time.time() - int(pairs.get("auth_date", "0")) > 86400:
            return None
        return json.loads(pairs.get("user", "{}"))
    except ValueError:
        return None


def effective_public_url() -> str:
    return PUBLIC_URL or kv_get("public_url", "") or ""


def learn_public_url() -> None:
    """Адрес панели берём из заголовка запроса, но только после проверки подписи Telegram."""
    host = (request.headers.get("X-Forwarded-Host") or request.host or "").split(",")[0].strip()
    if not host or host.startswith(("127.", "localhost", "0.0.0.0")):
        return
    url = f"https://{host}"
    if kv_get("public_url") != url:
        kv_set("public_url", url)


def user_required(fn):
    @functools.wraps(fn)
    def wrapper(*a, **kw):
        local = request.remote_addr in ("127.0.0.1", "::1") and not request.headers.get("X-Forwarded-For")
        if DEV_MODE and local:
            return fn(*a, **kw)
        user = check_init_data(request.headers.get("X-Init-Data", ""))
        if not OWNER_ID or not user or int(user.get("id", 0)) != OWNER_ID:
            return jsonify(error="Нет доступа. Откройте панель из Telegram-бота."), 401
        learn_public_url()
        return fn(*a, **kw)

    return wrapper


def worker_required(fn):
    @functools.wraps(fn)
    def wrapper(*a, **kw):
        key = request.headers.get("X-Worker-Key", "")
        if not WORKER_KEY or not hmac.compare_digest(key, WORKER_KEY):
            return jsonify(error="forbidden"), 401
        return fn(*a, **kw)

    return wrapper


# ------------------------------------------------------------------ фильтры
def first_number(text: str):
    m = re.search(r"\d[\d\s\u00a0]*", text or "")
    if not m:
        return None
    digits = re.sub(r"\D", "", m.group(0))
    return int(digits) if digits and len(digits) <= 10 else None


def passes(item: dict, st: dict) -> bool:
    title = item["title"].lower()
    if any(w in title for w in st["stop_words"]):
        return False
    price = first_number(item["price"])
    if price is not None:
        if st["price_min"] is not None and price < st["price_min"]:
            return False
        if st["price_max"] is not None and price > st["price_max"]:
            return False
    return True


def city_ok(it: dict, cities: list) -> bool:
    """Город объявления берём из названия на Авито («в Брянске»). Нет данных о городе: пропускаем."""
    loc = it.get("location", "").lower()
    if loc and any(c.lower() in loc for c in cities):  # например «Брянский р-н» в адресе из карточки
        return True
    city = it.get("city", "").lower()
    if not city:
        return True
    for c in cities:
        c = c.lower()
        if city.startswith(c[: max(4, len(c) - 1)]):
            return True
    return False


def place_text(it: dict) -> str:
    parts = []
    city = it.get("city", "")
    if city and city.lower()[:4] not in it.get("location", "").lower():
        parts.append(f"в {city}")
    if it.get("location"):
        parts.append(it["location"])
    text = ", ".join(parts)
    if it.get("geo_unknown"):
        text += " ⚠️ на карте не найден, расстояние не проверено"
    return text


# ------------------------------------------------------------ расстояние до города
GEO_UA = "AvitoMonitorPanel/1.0 (personal use)"
MAX_GEO_LOOKUPS = 5  # столько новых городов определяем за один запрос от парсера (лимит карты: 1 запрос в секунду)
_last_geo_call = 0.0


def haversine_km(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    """Расстояние по прямой между двумя точками на земле, км."""
    r = 6371.0088
    p1, p2 = math.radians(lat1), math.radians(lat2)
    dp, dl = p2 - p1, math.radians(lon2 - lon1)
    a = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * r * math.asin(math.sqrt(a))


def nominatim(params: dict) -> list:
    """Поиск места на карте OpenStreetMap. Не чаще раза в секунду, как просят правила сервиса."""
    global _last_geo_call
    wait = 1.1 - (time.time() - _last_geo_call)
    if wait > 0:
        time.sleep(wait)
    _last_geo_call = time.time()
    r = requests.get(
        "https://nominatim.openstreetmap.org/search",
        params={**params, "format": "jsonv2", "accept-language": "ru", "countrycodes": "ru", "limit": 5},
        headers={"User-Agent": GEO_UA},
        timeout=10,
    )
    r.raise_for_status()
    return r.json()


def city_variants(name: str) -> list:
    """Названия для поиска на карте: начальная форма («Орёл») и как написано в объявлении («Орле»)."""
    variants = []
    if _MORPH:
        parts = []
        for w in re.split(r"(\s+|-)", name):
            if not w.strip() or w == "-":
                parts.append(w)
                continue
            parses = _MORPH.parse(w)
            best = next((p for p in parses if "Geox" in p.tag), parses[0])
            parts.append(best.normal_form)
        variants.append("".join(parts).strip().title())
    if name not in variants:
        variants.append(name)
    return variants


def get_center(name: str):
    """Координаты центра поиска (запоминаются). None: такого места нет на карте. Исключение: нет связи."""
    key = name.strip().lower()
    cached = kv_get_json("geo_center", {})
    if cached.get("key") == key and "lat" in cached:
        return cached
    res = nominatim({"q": name})
    if not res:
        return None
    center = {"key": key, "name": name, "lat": float(res[0]["lat"]), "lon": float(res[0]["lon"])}
    kv_set("geo_center", json.dumps(center, ensure_ascii=False))
    return center


PLACE_TYPES = {
    "city", "town", "village", "hamlet", "suburb", "municipality", "locality", "isolated_dwelling",
    "city_district", "quarter", "neighbourhood", "borough", "settlement",
}


def _norm(text: str) -> str:
    return text.lower().replace("ё", "е")


def place_distances(res: list, q: str, lat: float, lon: float) -> list:
    """Расстояния только до настоящих населённых пунктов с подходящим названием.
    Улицы, магазины и дома с похожим словом в названии отбрасываем (так «Москва» превратилась в точку у центра)."""
    stem = _norm(q)[: max(4, len(q) - 2)]
    out = []
    for r in res:
        kind = r.get("addresstype") or r.get("type") or ""
        if kind not in PLACE_TYPES:
            continue
        if not _norm(r.get("name", "")).startswith(stem):
            continue
        out.append(haversine_km(lat, lon, float(r["lat"]), float(r["lon"])))
    return out


def city_distance(city: str, center: dict, radius_km: int):
    """(найден ли город рядом с центром, расстояние в км). Ищем только в квадрате вокруг центра,
    поэтому одноимённые деревни из других областей не путаются. Исключение: нет связи с картой."""
    lat, lon = center["lat"], center["lon"]
    dlat = radius_km / 111.0 * 1.15
    dlon = dlat / max(0.2, math.cos(math.radians(lat)))
    viewbox = f"{lon - dlon},{lat + dlat},{lon + dlon},{lat - dlat}"
    for q in city_variants(city):
        res = nominatim({"q": q, "viewbox": viewbox, "bounded": 1})
        dists = place_distances(res, q, lat, lon)
        if dists:
            return True, min(dists)
    # в квадрате не нашли: ищем по всей России, чтобы отличить «далёкий город» от «карта такого названия не знает»
    for q in city_variants(city):
        res = nominatim({"q": q})
        dists = place_distances(res, q, lat, lon)
        if dists:
            return True, min(dists)
    return False, None


def radius_status(it: dict, st: dict, center: dict, budget: list, state: dict):
    """True: в радиусе, False: вне радиуса, None: пока не определили (повторим в следующий раз)."""
    city = it["city"].strip().lower()
    cname = st["geo_center"].strip().lower()
    if city.startswith(cname[: max(4, len(cname) - 1)]):
        return True  # объявление из самого центрального города
    radius = st["geo_radius_km"]
    row = one(
        "SELECT found, dist FROM geo_cache3 WHERE city_key=? AND center_key=? AND radius=?",
        (city, center["key"], radius),
    )
    if row:
        if not row["found"]:
            return "unknown"  # карта такого места не знает: не теряем объявление, пометим
        it["geo_km"] = row["dist"]
        return row["dist"] is not None and row["dist"] <= radius
    if budget[0] <= 0:
        return None
    budget[0] -= 1
    try:
        found, dist = city_distance(it["city"], center, radius)
    except Exception as e:  # noqa: BLE001
        log.warning("Карта недоступна: %s", safe(e)[:200])
        state["failed"] = True
        return None
    state["ok"] = True
    run(
        "INSERT OR REPLACE INTO geo_cache3(city_key, center_key, radius, found, dist) VALUES (?,?,?,?,?)",
        (city, center["key"], radius, 1 if found else 0, dist),
    )
    log.info("Город «%s»: %s", it["city"], f"{dist:.0f} км от центра" if found else "на карте не найден")
    if not found:
        return "unknown"
    it["geo_km"] = dist
    return dist <= radius


def apply_region_filters(items: list, st: dict):
    """Возвращает (подходящие объявления, объявления с отложенным решением, статистика для журнала)."""
    radius = st["geo_radius_km"] if st["geo_center"] else 0
    stats = {"режим": "радиус" if radius else "без радиуса", "всего": len(items), "принято": 0,
             "далеко по Авито": 0, "далеко по карте": 0, "неизвестный город в блоке ещё": 0,
             "без города в блоке ещё": 0, "отложено": 0}
    center = None
    state = {"failed": False, "ok": False}
    if radius:
        try:
            center = get_center(st["geo_center"])
        except Exception as e:  # noqa: BLE001
            log.warning("Центр поиска не определён, карта недоступна: %s", safe(e)[:200])
            state["failed"] = True
            center = False
        if center is None:
            if kv_get("geo_center_alert") != st["geo_center"]:
                kv_set("geo_center_alert", st["geo_center"])
                enqueue(f"⚠️ Центр поиска «{escape(st['geo_center'])}» не найден на карте, поэтому объявления из других городов придерживаю. Проверьте название в настройках панели.")
            center = False  # центр неизвестен: «на авось» ничего не пропускаем
    if not radius:
        if st["only_main_list"]:
            items = [it for it in items if not it["extra"]]
        if st["cities"]:
            items = [it for it in items if city_ok(it, st["cities"])]
        stats["принято"] = len(items)
        return items, [], stats

    ok, pending = [], []
    budget = [MAX_GEO_LOOKUPS]
    for it in items:  # в режиме радиуса блок «ещё объявления» проверяется по расстоянию, а не отбрасывается
        if it.get("distance_km") is not None:
            # Авито сам указал расстояние до объявления, его и используем (карта не нужна)
            if st["cities"] and it["city"] and city_ok(it, st["cities"]) and it["distance_km"] > radius:
                it["why"] = "город из вашего списка"
                ok.append(it)
            elif it["distance_km"] <= radius:
                ok.append(it)
            else:
                stats["далеко по Авито"] += 1
            continue
        if not it["city"]:
            if not it["extra"]:  # в основной выдаче город мог просто не указаться, в блоке «ещё» это чужие регионы
                it["why"] = "в карточке нет ни города, ни расстояния (основная выдача)"
                ok.append(it)
            else:
                stats["без города в блоке ещё"] += 1
            continue
        if st["cities"] and city_ok(it, st["cities"]):
            it["why"] = "город из вашего списка"
            ok.append(it)
            continue
        verdict = None if center is False else radius_status(it, st, center, budget, state)
        if verdict is True:
            ok.append(it)
        elif verdict == "unknown":
            if it["extra"]:
                # блок «ещё» это другие регионы: если карта города не знает, «на авось» не пропускаем
                stats["неизвестный город в блоке ещё"] += 1
            else:
                it["geo_unknown"] = True
                ok.append(it)
        elif verdict is None:
            pending.append(it)
            stats["отложено"] += 1
        else:
            stats["далеко по карте"] += 1
    if state["failed"] and kv_get("geo_alerted") != "1":
        kv_set("geo_alerted", "1")
        enqueue("⚠️ Не удаётся определить расстояние до городов (карта OpenStreetMap недоступна с сервера). Объявления из соседних городов придерживаю, пока связь не восстановится.")
    elif state["ok"] and not state["failed"] and kv_get("geo_alerted") == "1":
        kv_set("geo_alerted", "0")
        enqueue("✅ Карта снова доступна, расстояния определяются.")
    stats["принято"] = len(ok)
    return ok, pending, stats


def to_int_or_none(v):
    try:
        n = int(str(v).strip())
    except (TypeError, ValueError):
        return None
    return n if n >= 0 else None


def _to_float(v):
    try:
        return float(v) if v is not None else None
    except (TypeError, ValueError):
        return None


def clean_items(raw) -> list:
    out = []
    for it in (raw or [])[:100]:
        if not isinstance(it, dict):
            continue
        url = str(it.get("url", ""))[:400]
        iid = str(it.get("id", ""))[:40]
        if not iid or not url.startswith("https://www.avito.ru/"):
            continue
        out.append(
            {
                "id": iid,
                "title": str(it.get("title", ""))[:300],
                "price": str(it.get("price", ""))[:60],
                "date": str(it.get("date", ""))[:60],
                "location": str(it.get("location", ""))[:200],
                "city": str(it.get("city", ""))[:60],
                "extra": bool(it.get("extra", False)),
                "delivery": bool(it.get("delivery", False)),
                "distance_km": _to_float(it.get("distance_km")),
                "url": url,
            }
        )
    return out


def format_message(it: dict, search_name: str, multi: bool) -> str:
    lines = [it["url"], "", f"🏷 <b>{escape(it['title'])}</b>"]
    if it["price"]:
        lines.append(f"💰 {escape(it['price'])}")
    if it.get("location"):
        lines.append(f"📍 {escape(it['location'])}")
    if it.get("delivery") and not it.get("raw_district"):
        lines.append("🚚 Доставка, адрес продавца не указан")
    if it.get("distance_km") is not None:
        d = it["distance_km"]
        lines.append(f"📏 {d:.0f} км" if d >= 10 else f"📏 {d:.1f} км")
    elif it.get("geo_km") is not None:
        lines.append(f"📏 ~{it['geo_km']:.0f} км (по карте)")
    if it["date"]:
        lines.append(f"🕒 {escape(it['date'])}")
    if multi:
        lines.append(f"🔎 {escape(search_name)}")
    if it.get("why"):
        lines.append(f"ℹ️ {escape(it['why'])}")
    return "\n".join(lines)


# ---------------------------------------------------------------------- API
app = Flask(__name__, static_folder=None)


@app.get("/")
def index():
    resp = send_from_directory(BASE_DIR / "static", "index.html")
    resp.headers["Cache-Control"] = "no-store"
    return resp


@app.get("/health")
def health():
    return jsonify(ok=True, version=VERSION, build=BUILD)


# ---- для мини-приложения
@app.get("/api/state")
@user_required
def api_state():
    now = int(time.time())
    status = kv_get_json("status", {})
    seen_ts = kv_get("worker_seen")
    seen_ts = int(seen_ts) if seen_ts else None
    history = rows(
        "SELECT f.id, f.title, f.price, f.location, f.date_text, f.url, f.found_at, s.name AS search_name, "
        "(SELECT COUNT(*) FROM favorites v WHERE v.item_key = f.search_id || ':' || f.item_id) AS fav "
        "FROM found f LEFT JOIN searches s ON s.id = f.search_id ORDER BY f.id DESC LIMIT 50"
    )
    day = one("SELECT COUNT(*) AS n FROM found WHERE found_at > ?", (now - 86400,))["n"]
    return jsonify(
        now=now,
        dev=DEV_MODE,
        server_version=VERSION,
        settings=get_settings(),
        searches=rows("SELECT id, name, url, enabled FROM searches ORDER BY id"),
        status={
            "state": status.get("state"),
            "message": status.get("message", ""),
            "last_ok": status.get("last_ok"),
            "worker_seen": seen_ts,
            "worker_version": kv_get("worker_version"),
            "online": bool(seen_ts and now - seen_ts <= ONLINE_WINDOW),
        },
        found=history,
        found_24h=day,
        favorites=rows(
            "SELECT id, title, price, location, date_text, url, search_name, fav_at FROM favorites ORDER BY id DESC LIMIT 200"
        ),
    )


@app.post("/api/settings")
@user_required
def api_settings():
    d = request.get_json(silent=True) or {}
    s = get_settings()
    if "paused" in d:
        s["paused"] = bool(d["paused"])
    if "interval_min" in d or "interval_max" in d:
        im = max(30, to_int_or_none(d.get("interval_min", s["interval_min"])) or 60)
        iM = max(im + 10, to_int_or_none(d.get("interval_max", s["interval_max"])) or 120)
        s["interval_min"], s["interval_max"] = im, min(iM, 3600)
    if "price_min" in d:
        s["price_min"] = to_int_or_none(d["price_min"]) if str(d["price_min"]).strip() else None
    if "price_max" in d:
        s["price_max"] = to_int_or_none(d["price_max"]) if str(d["price_max"]).strip() else None
    if "stop_words" in d:
        raw = d["stop_words"] if isinstance(d["stop_words"], list) else re.split(r"[,\n]", str(d["stop_words"]))
        words = []
        for w in raw:
            w = str(w).strip().lower()[:40]
            if w and w not in words:
                words.append(w)
        s["stop_words"] = words[:50]
    if "only_main_list" in d:
        s["only_main_list"] = bool(d["only_main_list"])
    if "cities" in d:
        raw = d["cities"] if isinstance(d["cities"], list) else re.split(r"[,\n]", str(d["cities"]))
        cities = []
        for c in raw:
            c = str(c).strip()[:40]
            if c and c.lower() not in [x.lower() for x in cities]:
                cities.append(c)
        s["cities"] = cities[:30]
    if "skip_delivery" in d:
        s["skip_delivery"] = bool(d["skip_delivery"])
    if "geo_center" in d:
        s["geo_center"] = str(d["geo_center"]).strip()[:60]
    if "geo_radius_km" in d:
        s["geo_radius_km"] = min(to_int_or_none(d["geo_radius_km"]) or 0, 500)
    save_settings(s)
    return jsonify(settings=s)


@app.post("/api/favorites/toggle")
@user_required
def api_fav_toggle():
    d = request.get_json(silent=True) or {}
    fid = to_int_or_none(d.get("found_id"))
    state = toggle_favorite(fid) if fid is not None else None
    if state is None:
        return jsonify(error="Объявление не найдено."), 404
    return jsonify(fav=state)


@app.delete("/api/favorites/<int:fid>")
@user_required
def api_fav_delete(fid: int):
    run("DELETE FROM favorites WHERE id=?", (fid,))
    return jsonify(ok=True)


@app.post("/api/command")
@user_required
def api_command():
    d = request.get_json(silent=True) or {}
    cmd = str(d.get("type", ""))
    if cmd not in ("restart", "check_now"):
        return jsonify(error="Неизвестная команда."), 400
    kv_set("cmd_seq", int(kv_get("cmd_seq", "0") or 0) + 1)
    kv_set("cmd_type", cmd)
    return jsonify(ok=True)


@app.post("/api/searches")
@user_required
def api_search_add():
    d = request.get_json(silent=True) or {}
    name = str(d.get("name", "")).strip()[:60]
    url = str(d.get("url", "")).strip()
    if not name:
        return jsonify(error="Укажите название поиска."), 400
    if not re.match(r"^https://(www\.)?avito\.ru/[^\s]+$", url):
        return jsonify(error="Ссылка должна начинаться с https://www.avito.ru/"), 400
    if one("SELECT COUNT(*) AS n FROM searches")["n"] >= MAX_SEARCHES:
        return jsonify(error=f"Не больше {MAX_SEARCHES} поисков."), 400
    run("INSERT INTO searches(name, url, created) VALUES (?, ?, ?)", (name, url[:1500], int(time.time())))
    return jsonify(ok=True)


@app.patch("/api/searches/<int:sid>")
@user_required
def api_search_toggle(sid: int):
    d = request.get_json(silent=True) or {}
    run("UPDATE searches SET enabled=? WHERE id=?", (1 if d.get("enabled") else 0, sid))
    return jsonify(ok=True)


@app.delete("/api/searches/<int:sid>")
@user_required
def api_search_delete(sid: int):
    run("DELETE FROM seen WHERE search_id=?", (sid,))
    run("DELETE FROM found WHERE search_id=?", (sid,))
    run("DELETE FROM searches WHERE id=?", (sid,))
    return jsonify(ok=True)


# ---- для парсера на ПК
@app.get("/api/worker/config")
@worker_required
def worker_config():
    s = get_settings()
    kv_set("worker_seen", int(time.time()))  # запрос конфига считаем пульсом парсера
    return jsonify(
        cmd={"seq": int(kv_get("cmd_seq", "0") or 0), "type": kv_get("cmd_type", "")},
        paused=s["paused"],
        interval_min=s["interval_min"],
        interval_max=s["interval_max"],
        searches=rows("SELECT id, name, url FROM searches WHERE enabled=1 ORDER BY id"),
    )


@app.post("/api/worker/items")
@worker_required
def worker_items():
    d = request.get_json(silent=True) or {}
    search = one("SELECT * FROM searches WHERE id=?", (to_int_or_none(d.get("search_id")),))
    if not search:
        return jsonify(error="no such search"), 404
    sid = search["id"]
    raw_items = d.get("items") or []
    if raw_items and not any(isinstance(x, dict) and "extra" in x for x in raw_items):
        # старый парсер не присылает город и признак блока «ещё объявления»: фильтры бы не сработали
        now = int(time.time())
        if now - int(kv_get("outdated_alert", "0") or 0) > 3600:
            kv_set("outdated_alert", now)
            enqueue("⚠️ Парсер на ПК устарел (не присылает город объявления), поэтому фильтры по городам не работают. "
                    "Замените на ПК файлы avito_monitor.py и avito_worker.py и перезапустите парсер.")
        return jsonify(error="parser outdated"), 409
    items = clean_items(raw_items)
    st = get_settings()
    if st["skip_delivery"]:
        items = [it for it in items if not (it["delivery"] and not it["location"])]
    items, pending, fstats = apply_region_filters(items, st)
    log.info("Фильтр региона: %s", fstats)
    for it in items:
        it["raw_district"] = it["location"]  # район из карточки до добавления города
        it["location"] = place_text(it)  # «в Брянске, р-н Бежицкий»
    seen = {r["item_id"] for r in rows("SELECT item_id FROM seen WHERE search_id=?", (sid,))}
    seeding = not seen
    if seeding:  # при первом запуске нерешённые тоже считаем старыми, чтобы не слать их потом
        for it in pending:
            run("INSERT OR IGNORE INTO seen(search_id, item_id) VALUES (?, ?)", (sid, it["id"]))
    new = [it for it in items if it["id"] not in seen]
    for it in new:
        run("INSERT OR IGNORE INTO seen(search_id, item_id) VALUES (?, ?)", (sid, it["id"]))
    if not new:
        return jsonify(new=0, filter=fstats)
    if seeding:
        enqueue(f"🚀 Поиск «{escape(search['name'])}»: запомнил {len(new)} текущих объявлений, дальше присылаю только новые.")
        return jsonify(new=0, seeded=len(new), filter=fstats)

    for it in new:
        if it in items:
            log.info(
                "Принято: %s | город=%s | км от Авито=%s | км по карте=%s | extra=%s | %s",
                it["title"][:40], it["city"] or "-", it.get("distance_km"),
                None if it.get("geo_km") is None else round(it["geo_km"]), it["extra"], it.get("why", ""),
            )
    multi = one("SELECT COUNT(*) AS n FROM searches WHERE enabled=1")["n"] > 1
    wanted = [it for it in new if passes(it, st)]  # порядок страницы: самые новые сверху
    now = int(time.time())
    found_ids = {}
    for it in wanted:
        cur = run(
            "INSERT INTO found(search_id, item_id, title, price, location, date_text, url, found_at) VALUES (?,?,?,?,?,?,?,?)",
            (sid, it["id"], it["title"], it["price"], it["location"], it["date"], it["url"], now),
        )
        found_ids[it["id"]] = cur.lastrowid
    for it in reversed(wanted[:MAX_NOTIFY_PER_BATCH]):  # старые первыми, самое новое внизу
        enqueue(format_message(it, search["name"], multi), fav_markup(found_ids[it["id"]], False))
    if len(wanted) > MAX_NOTIFY_PER_BATCH:
        enqueue(f"…и ещё {len(wanted) - MAX_NOTIFY_PER_BATCH} новых, смотри в панели.")
    return jsonify(new=len(new), notified=len(wanted), filter=fstats)


@app.post("/api/worker/status")
@worker_required
def worker_status():
    d = request.get_json(silent=True) or {}
    state = str(d.get("state", "ok"))
    if state not in {"ok", "paused", "waiting", "blocked", "captcha", "error"}:
        state = "error"
    now = int(time.time())
    prev = kv_get_json("status", {})
    kv_set(
        "status",
        json.dumps(
            {
                "state": state,
                "message": str(d.get("message", ""))[:200],
                "updated": now,
                "last_ok": now if state == "ok" else prev.get("last_ok"),
            },
            ensure_ascii=False,
        ),
    )
    kv_set("worker_seen", now)
    if d.get("version"):
        kv_set("worker_version", str(d["version"])[:20])

    bad = {"blocked", "captcha"}
    msg = str(d.get("message", ""))[:200]
    prev_state = prev.get("state")
    if d.get("event") == "started":
        enqueue("🔄 Парсер на ПК запущен.")
    if state in bad and prev_state not in bad:
        enqueue("⚠️ Авито просит проверку. Открой окно браузера на ПК и пройди капчу, парсер ждёт.")
    elif state == "error":
        last = int(kv_get("last_error_alert", "0") or 0)
        if prev_state != "error" or now - last > 1800:
            kv_set("last_error_alert", now)
            enqueue(f"❌ Ошибка парсера: {escape(msg) or 'без подробностей'}")
    elif state == "ok" and prev_state in bad:
        enqueue("✅ Доступ к Авито восстановлен, мониторинг продолжается.")
    elif state == "ok" and prev_state == "error":
        enqueue("✅ Парсер снова работает без ошибок.")
    if kv_get("offline_alerted") == "1":
        kv_set("offline_alerted", "0")
        enqueue("✅ Парсер на ПК снова на связи.")
    return jsonify(ok=True)


# ------------------------------------------------------------------- запуск
def main() -> None:
    init_db()
    if not WORKER_KEY:
        log.warning("WORKER_KEY не задан: парсер не сможет подключиться.")
    if not (BOT_TOKEN and OWNER_ID):
        log.warning("BOT_TOKEN или OWNER_ID не заданы: уведомления в Telegram отправляться не будут.")
    threading.Thread(target=notifier_loop, daemon=True).start()
    if BOT_TOKEN and OWNER_ID:
        threading.Thread(target=updates_loop, daemon=True).start()
    if PUBLIC_URL and BOT_TOKEN and OWNER_ID:
        threading.Thread(target=menu_setter, daemon=True).start()
    elif not PUBLIC_URL:
        log.info("PUBLIC_URL не задан: адрес запомню при первом открытии панели из Telegram.")
        if BOT_TOKEN and OWNER_ID:
            threading.Thread(target=menu_reset, daemon=True).start()
    log.info("Панель: http://%s:%s  (DEV_MODE=%s)", HOST, PORT, DEV_MODE)
    try:
        from waitress import serve
    except ImportError:
        app.run(host=HOST, port=PORT, threaded=True)
    else:
        serve(app, host=HOST, port=PORT, threads=8)


if __name__ == "__main__":
    main()
