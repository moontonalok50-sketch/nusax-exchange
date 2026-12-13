import asyncio
import hashlib
import hmac
import json
import random
import secrets
import sqlite3
import threading
import time
import urllib.request
import uuid
from contextlib import asynccontextmanager
from datetime import datetime
from decimal import Decimal, InvalidOperation, ROUND_DOWN
from pathlib import Path
from typing import Dict, List

from fastapi import FastAPI, Header, HTTPException, Request, WebSocket, WebSocketDisconnect
from fastapi.middleware.cors import CORSMiddleware
from pydantic import BaseModel

DB_PATH = Path(__file__).resolve().parent / "nusax_data.db"
db_lock = threading.RLock()

INITIAL_BALANCES = {
    "IDR": Decimal("250000000"),
    "BTC": Decimal("0.05000000"),
    "ETH": Decimal("1.20000000"),
    "SOL": Decimal("15.00000000"),
    "BNB": Decimal("2.50000000"),
}

MAKER_FEE_RATE = Decimal("0.001")  # 0.10%
TAKER_FEE_RATE = Decimal("0.002")  # 0.20%

balances: Dict[str, Decimal] = dict(INITIAL_BALANCES)
prices: Dict[str, Decimal] = {
    "BTC/IDR": Decimal("1545000000"),
    "ETH/IDR": Decimal("52400000"),
    "SOL/IDR": Decimal("2850000"),
    "BNB/IDR": Decimal("10450000"),
}
avg_buy_price: Dict[str, Decimal] = {}
realized_pnl: Dict[str, Decimal] = {a: Decimal("0") for a in ["BTC", "ETH", "SOL", "BNB"]}

# OCO + Trailing Stop State per Asset
position_tpsl: Dict[str, dict] = {
    a: {"tp": None, "sl": None, "trailing_pct": None, "peak_price": None}
    for a in ["BTC", "ETH", "SOL", "BNB"]
}

stats_24h: Dict[str, dict] = {
    p: {"high": float(v), "low": float(v), "vol": 0.0, "change": 0.0}
    for p, v in prices.items()
}

open_orders: List[dict] = []
user_executions: List[dict] = []
recent_trades: List[dict] = []
ledger_entries: List[dict] = []
funding_history: List[dict] = []
security_logs: List[dict] = []
price_alerts: List[dict] = []
equity_curve: List[dict] = []
clients: List[WebSocket] = []

market_source = "Simulated Feed"
latest_exec_event: dict | None = None
latest_alert_event: dict | None = None
SESSION_TOKEN = secrets.token_hex(24)
used_nonces: Dict[str, float] = {}
rate_buckets: Dict[str, List[float]] = {}


def hash_pin(pin: str, salt: str) -> str:
    dk = hashlib.pbkdf2_hmac("sha256", pin.encode("utf-8"), salt.encode("utf-8"), 180_000)
    return dk.hex()


PIN_SALT = secrets.token_hex(16)
security_state = {
    "pin_salt": PIN_SALT,
    "pin_hash": hash_pin("123456", PIN_SALT),
    "failed_pin_attempts": 0,
    "locked_until": 0.0,
    "anti_phishing_code": "NUSAX-AMAN-2026",
    "whitelist_only": True,
    "daily_withdraw_limit": Decimal("500000000"),
    "daily_withdrawn_today": Decimal("0"),
    "active_otp": None,
    "otp_expires_at": 0.0,
}

whitelisted_accounts: List[dict] = [
    {
        "id": "WL-01",
        "provider": "BCA (DEMO)",
        "category": "BANK",
        "account_no": "8830912445",
        "holder_name": "SIMULASI AKUN DEMO",
        "verified": True,
    },
    {
        "id": "WL-02",
        "provider": "SEABANK (DEMO)",
        "category": "BANK",
        "account_no": "901448219033",
        "holder_name": "SIMULASI AKUN DEMO",
        "verified": True,
    },
]


def now_str() -> str:
    return datetime.now().strftime("%H:%M:%S")


def full_time_str() -> str:
    return datetime.now().strftime("%d/%m/%Y %H:%M:%S")


def fmt_dec(val: Decimal, places: str = "0.00000001") -> str:
    s = f"{val.quantize(Decimal(places), rounding=ROUND_DOWN):f}".rstrip("0").rstrip(".")
    return s if s else "0"


# --- SQLITE PERSISTENCE ENGINE ---
def db_conn():
    conn = sqlite3.connect(DB_PATH, check_same_thread=False)
    conn.execute("PRAGMA journal_mode=WAL;")
    return conn


def init_db():
    with db_lock:
        conn = db_conn()
        conn.execute("""
            CREATE TABLE IF NOT EXISTS kv_store (
                k TEXT PRIMARY KEY,
                v TEXT NOT NULL
            )
        """)
        conn.commit()
        row = conn.execute("SELECT v FROM kv_store WHERE k = 'state_v1'").fetchone()
        conn.close()
        if row:
            load_state_from_json(json.loads(row[0]))
            return True
        return False


def save_state_to_db():
    with db_lock:
        payload = {
            "balances": {k: str(v) for k, v in balances.items()},
            "avg_buy": {k: str(v) for k, v in avg_buy_price.items()},
            "realized_pnl": {k: str(v) for k, v in realized_pnl.items()},
            "tpsl": position_tpsl,
            "open_orders": open_orders,
            "executions": user_executions[:100],
            "ledger": ledger_entries[:120],
            "funding": funding_history[:80],
            "alerts": price_alerts[:30],
            "equity_curve": equity_curve[-120:],
            "whitelisted_accounts": whitelisted_accounts,
            "security_logs": security_logs[:50],
            "security": {
                "pin_salt": security_state["pin_salt"],
                "pin_hash": security_state["pin_hash"],
                "anti_phishing_code": security_state["anti_phishing_code"],
                "whitelist_only": security_state["whitelist_only"],
                "daily_withdraw_limit": str(security_state["daily_withdraw_limit"]),
                "daily_withdrawn_today": str(security_state["daily_withdrawn_today"]),
            },
        }
        conn = db_conn()
        conn.execute(
            "INSERT OR REPLACE INTO kv_store (k, v) VALUES ('state_v1', ?)",
            (json.dumps(payload),),
        )
        conn.commit()
        conn.close()


def load_state_from_json(data: dict):
    for k, v in data.get("balances", {}).items():
        if k in balances:
            balances[k] = Decimal(v)
    for k, v in data.get("avg_buy", {}).items():
        avg_buy_price[k] = Decimal(v)
    for k, v in data.get("realized_pnl", {}).items():
        realized_pnl[k] = Decimal(v)
    for k, v in data.get("tpsl", {}).items():
        if k in position_tpsl:
            position_tpsl[k] = {
                "tp": v.get("tp"),
                "sl": v.get("sl"),
                "trailing_pct": v.get("trailing_pct"),
                "peak_price": v.get("peak_price"),
            }
    open_orders[:] = data.get("open_orders", [])
    user_executions[:] = data.get("executions", [])
    ledger_entries[:] = data.get("ledger", [])
    funding_history[:] = data.get("funding", [])
    price_alerts[:] = data.get("alerts", [])
    equity_curve[:] = data.get("equity_curve", [])
    if data.get("whitelisted_accounts"):
        whitelisted_accounts[:] = data["whitelisted_accounts"]
    security_logs[:] = data.get("security_logs", [])
    sec = data.get("security", {})
    if sec.get("pin_salt") and sec.get("pin_hash"):
        security_state["pin_salt"] = sec["pin_salt"]
        security_state["pin_hash"] = sec["pin_hash"]
    if sec.get("anti_phishing_code"):
        security_state["anti_phishing_code"] = sec["anti_phishing_code"]
    if "whitelist_only" in sec:
        security_state["whitelist_only"] = bool(sec["whitelist_only"])
    if sec.get("daily_withdraw_limit"):
        security_state["daily_withdraw_limit"] = Decimal(sec["daily_withdraw_limit"])
    if sec.get("daily_withdrawn_today"):
        security_state["daily_withdrawn_today"] = Decimal(sec["daily_withdrawn_today"])


# --- HARDENED SECURITY & HMAC ANTI-REPLAY GUARD ---
def log_security(event: str, status: str, detail: str):
    security_logs.insert(0, {
        "id": str(uuid.uuid4())[:8].upper(),
        "time": full_time_str(),
        "event": event,
        "status": status,
        "detail": detail,
    })
    del security_logs[80:]


def check_rate_limit(bucket: str, max_calls: int = 15, window_sec: float = 10.0):
    now = time.time()
    arr = [t for t in rate_buckets.get(bucket, []) if now - t < window_sec]
    if len(arr) >= max_calls:
        log_security("Rate Limit Guard", "BLOCKED", f"Rate limit terlampaui pada {bucket}")
        raise HTTPException(429, "Terlalu banyak permintaan. Tunggu beberapa detik.")
    arr.append(now)
    rate_buckets[bucket] = arr


async def verify_signed_request(
    request: Request,
    x_session_token: str | None,
    x_timestamp: str | None,
    x_nonce: str | None,
    x_signature: str | None,
):
    if not x_session_token or not hmac.compare_digest(x_session_token, SESSION_TOKEN):
        log_security("Session Guard", "BLOCKED", "Token sesi tidak valid")
        raise HTTPException(401, "Sesi keamanan tidak valid. Muat ulang halaman (F5).")

    if not x_timestamp or not x_nonce or not x_signature:
        log_security("Signature Guard", "BLOCKED", "Header HMAC-SHA256 tidak lengkap")
        raise HTTPException(401, "Tanda tangan keamanan request tidak lengkap.")

    try:
        ts_val = float(x_timestamp)
    except ValueError:
        raise HTTPException(400, "Timestamp tidak valid")

    now = time.time()
    if abs(now - ts_val) > 35.0:
        log_security("Replay Guard", "BLOCKED", "Timestamp request kedaluwarsa (>35s)")
        raise HTTPException(401, "Permintaan kedaluwarsa. Periksa jam perangkat Anda.")

    # Purge old nonces
    for k in [nk for nk, exp in used_nonces.items() if exp < now]:
        del used_nonces[k]

    if x_nonce in used_nonces:
        log_security("Anti-Replay Guard", "BLOCKED", f"Nonce duplikat terdeteksi ({x_nonce[:8]})")
        raise HTTPException(409, "Permintaan duplikat (Replay Attack diblokir).")

    raw_body = (await request.body()).decode("utf-8")
    msg = f"{x_timestamp}.{x_nonce}.{raw_body}".encode("utf-8")
    expected_sig = hmac.new(SESSION_TOKEN.encode("utf-8"), msg, hashlib.sha256).hexdigest()

    if not hmac.compare_digest(expected_sig, x_signature.lower()):
        log_security("HMAC Integrity Check", "BLOCKED", "Integritas payload tidak cocok")
        raise HTTPException(403, "Verifikasi integritas HMAC gagal.")

    used_nonces[x_nonce] = now + 60.0


def verify_pin_or_raise(pin: str, context: str):
    now = time.time()
    if security_state["locked_until"] > now:
        rem = int(security_state["locked_until"] - now)
        raise HTTPException(423, f"PIN terkunci karena 3x salah. Coba lagi dalam {rem} detik.")

    if not pin or len(pin) != 6 or not pin.isdigit():
        raise HTTPException(400, "PIN Transaksi harus berupa 6 digit angka.")

    candidate = hash_pin(pin, security_state["pin_salt"])
    if not hmac.compare_digest(candidate, security_state["pin_hash"]):
        security_state["failed_pin_attempts"] += 1
        left = 3 - security_state["failed_pin_attempts"]
        if left <= 0:
            security_state["locked_until"] = now + 60
            security_state["failed_pin_attempts"] = 0
            log_security("PIN Brute-Force Lock", "BLOCKED", f"3x salah PIN saat {context} (Terkunci 60s)")
            save_state_to_db()
            raise HTTPException(423, "PIN salah 3x! Akun dikunci sementara selama 60 detik.")
        log_security("PIN Verification Failed", "WARN", f"PIN salah saat {context} (sisa {left} percobaan)")
        raise HTTPException(403, f"PIN Transaksi salah! Sisa {left} percobaan.")

    security_state["failed_pin_attempts"] = 0


def record_ledger(entry_type: str, asset: str, amount: Decimal, note: str):
    ledger_entries.insert(0, {
        "id": str(uuid.uuid4())[:8].upper(),
        "time": now_str(),
        "type": entry_type,
        "asset": asset,
        "amount": fmt_dec(amount),
        "balance_after": fmt_dec(balances[asset]),
        "note": note,
    })
    del ledger_entries[120:]


def get_locked_idr() -> Decimal:
    locked = Decimal("0")
    for o in open_orders:
        if o["side"] == "BUY" and o["pair"].endswith("/IDR"):
            gross = Decimal(str(o["price"])) * Decimal(str(o["amount"]))
            fee = (gross * MAKER_FEE_RATE).quantize(Decimal("1"), rounding=ROUND_DOWN)
            locked += gross.quantize(Decimal("1"), rounding=ROUND_DOWN) + fee
    return locked


def calc_total_equity() -> float:
    total = balances["IDR"] + get_locked_idr()
    for asset in ["BTC", "ETH", "SOL", "BNB"]:
        total += balances[asset] * prices[f"{asset}/IDR"]
    return float(total)


# --- REAL INDODAX TICKERS & HISTORICAL OHLCV ---
def fetch_indodax_tickers() -> dict:
    req = urllib.request.Request(
        "https://indodax.com/api/summaries",
        headers={"User-Agent": "NusaX-Institutional/5.0"},
    )
    with urllib.request.urlopen(req, timeout=4) as resp:
        return json.loads(resp.read().decode("utf-8")).get("tickers", {})


def fetch_indodax_history(pair: str, tf_sec: int) -> List[dict]:
    sym = pair.replace("/", "").lower()
    res_map = {1: "1", 5: "1", 15: "1", 60: "1", 300: "5", 900: "15"}
    resolution = res_map.get(tf_sec, "1")
    to_ts = int(time.time())
    from_ts = to_ts - max(180 * max(60, tf_sec), 14400)
    url = f"https://indodax.com/tradingview/history_v2?from={from_ts}&to={to_ts}&symbol={sym}&resolution={resolution}"
    req = urllib.request.Request(url, headers={"User-Agent": "NusaX-Institutional/5.0"})
    with urllib.request.urlopen(req, timeout=5) as resp:
        data = json.loads(resp.read().decode("utf-8"))
        if isinstance(data, list) and len(data) > 5:
            candles = []
            for row in data[-220:]:
                candles.append({
                    "time": int(row.get("Time", to_ts)),
                    "open": float(row.get("Open", 0)),
                    "high": float(row.get("High", 0)),
                    "low": float(row.get("Low", 0)),
                    "close": float(row.get("Close", 0)),
                    "volume": float(row.get("Volume", 1.0)),
                })
            return candles
    return []


async def sync_real_market():
    global market_source
    mapping = {
        "BTC/IDR": ("btc_idr", "vol_btc"),
        "ETH/IDR": ("eth_idr", "vol_eth"),
        "SOL/IDR": ("sol_idr", "vol_sol"),
        "BNB/IDR": ("bnb_idr", "vol_bnb"),
    }
    try:
        tickers = await asyncio.to_thread(fetch_indodax_tickers)
        updated = False
        for pair, (key, vol_key) in mapping.items():
            t = tickers.get(key)
            if not t or "last" not in t:
                continue
            last_p = Decimal(str(t["last"]))
            high_p = float(t.get("high", last_p))
            low_p = float(t.get("low", last_p))
            vol_v = float(t.get(vol_key, 0))
            prices[pair] = last_p
            mid_24h = (high_p + low_p) / 2 if (high_p + low_p) > 0 else float(last_p)
            chg_pct = ((float(last_p) - mid_24h) / mid_24h) * 100 if mid_24h else 0.0
            stats_24h[pair] = {
                "high": high_p,
                "low": low_p,
                "vol": vol_v,
                "change": round(chg_pct, 2),
            }
            updated = True
        if updated:
            market_source = "Indodax Live IDR"
    except Exception:
        if market_source != "Indodax Live IDR":
            market_source = "Local Feed"


def init_positions():
    for asset in ["BTC", "ETH", "SOL", "BNB"]:
        p = prices[f"{asset}/IDR"]
        avg_buy_price[asset] = (p * Decimal("0.9965")).quantize(Decimal("1"), rounding=ROUND_DOWN)
        realized_pnl[asset] = Decimal("0")
        position_tpsl[asset] = {"tp": None, "sl": None, "trailing_pct": None, "peak_price": None}


def build_orderbook(pair: str):
    mid = float(prices[pair])
    step = max(1.0, mid * 0.00032)
    asks, bids = [], []
    for i in range(1, 11):
        asks.append({"price": round(mid + step * i), "amount": round(random.uniform(0.05, 1.35), 4)})
        bids.append({"price": round(mid - step * i), "amount": round(random.uniform(0.05, 1.35), 4)})
    return {"asks": list(reversed(asks)), "bids": bids}


def snapshot():
    now = time.time()
    lock_rem = max(0, int(security_state["locked_until"] - now))
    return {
        "type": "tick",
        "session_token": SESSION_TOKEN,
        "source": market_source,
        "fees": {"maker": float(MAKER_FEE_RATE), "taker": float(TAKER_FEE_RATE)},
        "prices": {k: float(v) for k, v in prices.items()},
        "stats": stats_24h,
        "orderbooks": {p: build_orderbook(p) for p in prices},
        "balances": {k: float(v) for k, v in balances.items()},
        "locked_idr": float(get_locked_idr()),
        "avg_buy": {k: float(v) for k, v in avg_buy_price.items()},
        "realized_pnl": {k: float(v) for k, v in realized_pnl.items()},
        "tpsl": position_tpsl,
        "open_orders": open_orders,
        "executions": user_executions,
        "latest_exec": latest_exec_event,
        "latest_alert": latest_alert_event,
        "alerts": price_alerts,
        "equity_curve": equity_curve[-80:],
        "ledger": ledger_entries,
        "funding": funding_history,
        "trades": recent_trades[:24],
        "security": {
            "anti_phishing_code": security_state["anti_phishing_code"],
            "whitelist_only": security_state["whitelist_only"],
            "daily_withdraw_limit": float(security_state["daily_withdraw_limit"]),
            "daily_withdrawn_today": float(security_state["daily_withdrawn_today"]),
            "pin_locked_seconds": lock_rem,
            "whitelisted_accounts": whitelisted_accounts,
            "logs": security_logs[:35],
        },
    }


async def broadcast():
    if not clients:
        return
    data = snapshot()
    dead = []
    for ws in list(clients):
        try:
            await ws.send_json(data)
        except Exception:
            dead.append(ws)
    for ws in dead:
        if ws in clients:
            clients.remove(ws)


# --- MATCHING ENGINE WITH MAKER/TAKER FEES, SLIPPAGE & OCO TRAILING STOP ---
def calc_slippage_price(base_price: Decimal, side: str, amount: Decimal) -> tuple[Decimal, float]:
    # Simulate orderbook depth impact for large market orders
    notional = base_price * amount
    if notional <= Decimal("25000000"):
        return base_price, 0.0
    bps = min(Decimal("0.0035"), (notional / Decimal("500000000")) * Decimal("0.0012"))
    adj = base_price * (Decimal("1") + bps if side == "BUY" else Decimal("1") - bps)
    return adj.quantize(Decimal("1"), rounding=ROUND_DOWN), float(bps * 100)


def execute_trade(pair: str, side: str, exec_price: Decimal, amount: Decimal, order_type: str):
    global latest_exec_event
    base, quote = pair.split("/")
    is_maker = order_type == "LIMIT"
    fee_rate = MAKER_FEE_RATE if is_maker else TAKER_FEE_RATE

    slippage_pct = 0.0
    if order_type == "MARKET":
        exec_price, slippage_pct = calc_slippage_price(exec_price, side, amount)

    gross_idr = (exec_price * amount).quantize(Decimal("1"), rounding=ROUND_DOWN)
    if gross_idr <= Decimal("0"):
        raise HTTPException(400, "Total transaksi terlalu kecil (minimal Rp 1)")

    fee_idr = (gross_idr * fee_rate).quantize(Decimal("1"), rounding=ROUND_DOWN)
    trade_pnl = Decimal("0")

    if side == "BUY":
        total_cost = gross_idr + fee_idr
        if order_type == "MARKET":
            if balances[quote] < total_cost:
                raise HTTPException(400, f"Saldo IDR tidak mencukupi (butuh Rp {total_cost:,.0f} termasuk fee)")
            balances[quote] -= total_cost
            record_ledger("DEBIT", quote, total_cost, f"Market Buy {fmt_dec(amount)} {base} (+Fee Rp {fee_idr:,.0f})")

        old_qty = balances[base]
        old_avg = avg_buy_price.get(base, exec_price)
        new_qty = old_qty + amount
        if new_qty > Decimal("0"):
            avg_buy_price[base] = (((old_qty * old_avg) + (amount * exec_price)) / new_qty).quantize(
                Decimal("1"), rounding=ROUND_DOWN
            )
        balances[base] = new_qty
        record_ledger("CREDIT", base, amount, f"Filled {order_type} Buy {pair} @ Rp {exec_price:,.0f}")
    else:
        if order_type in ("MARKET", "TAKE_PROFIT", "STOP_LOSS", "TRAILING_STOP"):
            if balances[base] < amount:
                raise HTTPException(400, f"Saldo {base} tidak mencukupi")
            balances[base] -= amount
            record_ledger("DEBIT", base, amount, f"{order_type} Sell {fmt_dec(amount)} {base}")

        entry_avg = avg_buy_price.get(base, exec_price)
        trade_pnl = ((exec_price - entry_avg) * amount - fee_idr).quantize(Decimal("1"), rounding=ROUND_DOWN)
        realized_pnl[base] = realized_pnl.get(base, Decimal("0")) + trade_pnl

        if balances[base] <= Decimal("0.00000001"):
            balances[base] = Decimal("0")
            avg_buy_price[base] = Decimal("0")
            position_tpsl[base] = {"tp": None, "sl": None, "trailing_pct": None, "peak_price": None}

        net_credit = max(Decimal("0"), gross_idr - fee_idr)
        balances[quote] += net_credit
        record_ledger("CREDIT", quote, net_credit, f"Filled {order_type} Sell {pair} (-Fee Rp {fee_idr:,.0f})")

    exec_record = {
        "id": str(uuid.uuid4())[:8].upper(),
        "time": now_str(),
        "timestamp": int(datetime.now().timestamp()),
        "pair": pair,
        "side": side,
        "order_type": order_type,
        "price": float(exec_price),
        "amount": float(amount),
        "total_idr": float(gross_idr),
        "fee_idr": float(fee_idr),
        "slippage_pct": round(slippage_pct, 3),
        "pnl": float(trade_pnl),
    }
    user_executions.insert(0, exec_record)
    del user_executions[100:]
    latest_exec_event = exec_record

    recent_trades.insert(0, {
        "time": now_str(),
        "pair": pair,
        "side": side,
        "price": float(exec_price),
        "amount": float(amount),
    })
    del recent_trades[40:]
    save_state_to_db()


def match_limit_orders():
    remaining = []
    for order in open_orders:
        pair = order["pair"]
        base = pair.split("/")[0]
        curr = prices[pair]
        target = Decimal(str(order["price"]))
        amt = Decimal(str(order["amount"]))
        if order["side"] == "BUY" and curr <= target:
            execute_trade(pair, "BUY", target, amt, "LIMIT")
            if order.get("tp_price") or order.get("sl_price") or order.get("trailing_pct"):
                cur_cfg = position_tpsl[base]
                t_pct = order.get("trailing_pct")
                sl_val = round(order["sl_price"]) if order.get("sl_price") else cur_cfg.get("sl")
                if t_pct and t_pct > 0:
                    sl_val = round(float(target) * (1 - t_pct / 100.0))
                position_tpsl[base] = {
                    "tp": round(order["tp_price"]) if order.get("tp_price") else cur_cfg.get("tp"),
                    "sl": sl_val,
                    "trailing_pct": t_pct if t_pct and t_pct > 0 else cur_cfg.get("trailing_pct"),
                    "peak_price": float(target),
                }
                save_state_to_db()
        elif order["side"] == "SELL" and curr >= target:
            execute_trade(pair, "SELL", target, amt, "LIMIT")
        else:
            remaining.append(order)
    open_orders[:] = remaining


def check_tpsl_triggers():
    changed = False
    for asset in ["BTC", "ETH", "SOL", "BNB"]:
        qty = balances[asset]
        if qty <= Decimal("0.00000001"):
            continue
        pair = f"{asset}/IDR"
        curr = prices[pair]
        curr_f = float(curr)
        cfg = position_tpsl[asset]

        # Update Trailing Stop High-Water Mark dynamically
        t_pct = cfg.get("trailing_pct")
        if t_pct and t_pct > 0:
            peak = max(float(cfg.get("peak_price") or curr_f), curr_f)
            new_sl = round(peak * (1.0 - float(t_pct) / 100.0))
            if peak != cfg.get("peak_price") or new_sl > (cfg.get("sl") or 0):
                cfg["peak_price"] = peak
                cfg["sl"] = max(cfg.get("sl") or 0, new_sl)
                changed = True

        # OCO Execution: Triggering TP cancels SL & Trailing; Triggering SL cancels TP
        if cfg.get("tp") and curr >= Decimal(str(cfg["tp"])):
            tp_p = Decimal(str(cfg["tp"]))
            position_tpsl[asset] = {"tp": None, "sl": None, "trailing_pct": None, "peak_price": None}
            execute_trade(pair, "SELL", tp_p, qty, "TAKE_PROFIT")
            changed = True
        elif cfg.get("sl") and curr <= Decimal(str(cfg["sl"])):
            sl_p = Decimal(str(cfg["sl"]))
            exec_kind = "TRAILING_STOP" if cfg.get("trailing_pct") else "STOP_LOSS"
            position_tpsl[asset] = {"tp": None, "sl": None, "trailing_pct": None, "peak_price": None}
            execute_trade(pair, "SELL", sl_p, qty, exec_kind)
            changed = True
    if changed:
        save_state_to_db()


def check_price_alerts():
    global latest_alert_event
    triggered_any = False
    for al in price_alerts:
        if al["triggered"]:
            continue
        curr = float(prices[al["pair"]])
        if (al["condition"] == "ABOVE" and curr >= al["target"]) or (
            al["condition"] == "BELOW" and curr <= al["target"]
        ):
            al["triggered"] = True
            al["triggered_at"] = now_str()
            latest_alert_event = dict(al)
            triggered_any = True
    if triggered_any:
        save_state_to_db()


async def market_loop():
    tick_counter = 0
    while True:
        await asyncio.sleep(1.0)
        tick_counter += 1
        if tick_counter % 4 == 0:
            await sync_real_market()

        for pair in prices:
            curr = float(prices[pair])
            nxt = round(curr * (1 + random.uniform(-0.00065, 0.00065)))
            prices[pair] = Decimal(str(nxt))
            if random.random() < 0.55:
                recent_trades.insert(0, {
                    "time": now_str(),
                    "pair": pair,
                    "side": random.choice(["BUY", "SELL"]),
                    "price": nxt,
                    "amount": round(random.uniform(0.002, 0.35), 4),
                })
                del recent_trades[40:]

        match_limit_orders()
        check_tpsl_triggers()
        check_price_alerts()

        if tick_counter % 4 == 0:
            equity_curve.append({"t": now_str(), "v": round(calc_total_equity())})
            if len(equity_curve) > 120:
                equity_curve.pop(0)

        await broadcast()


@asynccontextmanager
async def lifespan(app: FastAPI):
    await sync_real_market()
    loaded = init_db()
    if not loaded:
        init_positions()
        record_ledger("CREDIT", "IDR", balances["IDR"], "Initial Deposit Saldo IDR")
        funding_history.insert(0, {
            "id": "DEP-DEMO01",
            "time": full_time_str(),
            "type": "DEPOSIT",
            "method": "Simulasi VA Demo",
            "destination": "8801900025000001",
            "gross_amount": float(balances["IDR"]),
            "fee": 0.0,
            "net_amount": float(balances["IDR"]),
            "status": "SIMULASI BERHASIL",
        })
        equity_curve.append({"t": now_str(), "v": round(calc_total_equity())})
        log_security("Security Engine Boot", "OK", "SQLite WAL, HMAC-SHA256 & PBKDF2 PIN Aktif")
        save_state_to_db()
    else:
        log_security("SQLite State Restored", "OK", "Data akun & riwayat berhasil dipulihkan dari nusax_data.db")
        save_state_to_db()

    task = asyncio.create_task(market_loop())
    yield
    task.cancel()


app = FastAPI(title="NusaX Institutional Pro Terminal Engine", lifespan=lifespan)
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_methods=["*"],
    allow_headers=["*"],
)


class OrderRequest(BaseModel):
    pair: str
    side: str
    order_type: str
    price: float
    amount: float
    tp_price: float | None = None
    sl_price: float | None = None
    trailing_pct: float | None = None


class TpSlRequest(BaseModel):
    asset: str
    tp_price: float | None = None
    sl_price: float | None = None
    trailing_pct: float | None = None


class AlertRequest(BaseModel):
    pair: str
    condition: str
    target: float
    note: str = ""


class DepositRequest(BaseModel):
    method: str
    channel_code: str
    reference_no: str
    amount: float


class WithdrawOtpRequest(BaseModel):
    pin: str
    amount: float


class WithdrawConfirmRequest(BaseModel):
    pin: str
    otp: str
    account_id: str
    amount: float


class ChangePinRequest(BaseModel):
    old_pin: str
    new_pin: str


class WhitelistAddRequest(BaseModel):
    pin: str
    category: str
    provider: str
    account_no: str
    holder_name: str


class WhitelistDeleteRequest(BaseModel):
    pin: str
    account_id: str


class SecuritySettingsRequest(BaseModel):
    pin: str
    anti_phishing_code: str
    whitelist_only: bool
    daily_withdraw_limit: float


class UnlockRequest(BaseModel):
    pin: str


@app.get("/api/state")
def get_state():
    return snapshot()


@app.get("/api/history")
async def get_history(pair: str = "BTC/IDR", tf: int = 1):
    if pair not in prices:
        raise HTTPException(400, "Pair tidak valid")
    candles = await asyncio.to_thread(fetch_indodax_history, pair, tf)
    return {"pair": pair, "tf": tf, "source": "Indodax OHLCV" if candles else "Fallback", "candles": candles}


# --- TP/SL & TRAILING STOP OCO ---
@app.post("/api/position/tpsl")
async def set_position_tpsl(
    req: TpSlRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    asset = req.asset.upper()
    if asset not in position_tpsl:
        raise HTTPException(400, "Aset tidak valid")
    if balances[asset] <= Decimal("0.00000001") and (req.tp_price or req.sl_price or req.trailing_pct):
        raise HTTPException(400, f"Anda belum memiliki posisi {asset} terbuka")

    entry = avg_buy_price.get(asset, prices[f"{asset}/IDR"])
    mark = float(prices[f"{asset}/IDR"])

    if req.tp_price and req.tp_price > 0 and Decimal(str(req.tp_price)) <= entry:
        raise HTTPException(400, "Target Take-Profit harus lebih tinggi dari harga beli rata-rata posisi")

    sl_val = round(req.sl_price) if req.sl_price and req.sl_price > 0 else None
    t_pct = round(req.trailing_pct, 2) if req.trailing_pct and req.trailing_pct > 0 else None

    if t_pct:
        if t_pct < 0.2 or t_pct > 25:
            raise HTTPException(400, "Trailing Stop harus antara 0.2% hingga 25%")
        trail_sl = round(mark * (1.0 - t_pct / 100.0))
        sl_val = max(sl_val or 0, trail_sl)

    if sl_val and Decimal(str(sl_val)) >= entry and not t_pct:
        raise HTTPException(400, "Batas Stop-Loss harus lebih rendah dari harga beli rata-rata posisi")

    position_tpsl[asset] = {
        "tp": round(req.tp_price) if req.tp_price and req.tp_price > 0 else None,
        "sl": sl_val,
        "trailing_pct": t_pct,
        "peak_price": mark if t_pct else None,
    }
    save_state_to_db()
    await broadcast()
    return {"status": "ok", "tpsl": position_tpsl[asset]}


# --- PRICE ALERTS ---
@app.post("/api/alerts")
async def create_alert(req: AlertRequest):
    if req.pair not in prices or req.target <= 0:
        raise HTTPException(400, "Parameter alert harga tidak valid")
    al = {
        "id": "ALT-" + str(uuid.uuid4())[:5].upper(),
        "pair": req.pair,
        "condition": req.condition.upper(),
        "target": round(req.target),
        "note": req.note.strip() or f"Target {req.pair}",
        "triggered": False,
        "triggered_at": None,
    }
    price_alerts.insert(0, al)
    del price_alerts[30:]
    save_state_to_db()
    await broadcast()
    return {"status": "ok", "alert": al}


@app.delete("/api/alerts/{alert_id}")
async def delete_alert(alert_id: str):
    target = next((a for a in price_alerts if a["id"] == alert_id), None)
    if target:
        price_alerts.remove(target)
        save_state_to_db()
    await broadcast()
    return {"status": "deleted"}


# --- DEPOSIT & WITHDRAW ---
@app.post("/api/deposit")
async def create_deposit(
    req: DepositRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    check_rate_limit("deposit", max_calls=8, window_sec=15.0)
    try:
        amt = Decimal(f"{req.amount:.2f}").quantize(Decimal("1"), rounding=ROUND_DOWN)
    except InvalidOperation:
        raise HTTPException(400, "Nominal deposit tidak valid")

    if amt < Decimal("10000"):
        raise HTTPException(400, "Minimal deposit adalah Rp 10.000")
    if amt > Decimal("2000000000"):
        raise HTTPException(400, "Maksimal deposit per transaksi Rp 2.000.000.000")

    balances["IDR"] += amt
    tx_id = "DEP-" + str(uuid.uuid4())[:6].upper()
    record_ledger("CREDIT", "IDR", amt, f"Deposit {req.method} ({req.channel_code})")
    funding_history.insert(0, {
        "id": tx_id,
        "time": full_time_str(),
        "type": "DEPOSIT",
        "method": f"{req.method} ({req.channel_code})",
        "destination": req.reference_no,
        "gross_amount": float(amt),
        "fee": 0.0,
        "net_amount": float(amt),
        "status": "SIMULASI DEMO",
    })
    del funding_history[80:]
    log_security("Deposit IDR Signed", "OK", f"Setoran {tx_id} sebesar Rp {amt:,.0f} terverifikasi HMAC")
    save_state_to_db()
    await broadcast()
    return {"status": "ok", "tx_id": tx_id, "net_amount": float(amt)}


@app.post("/api/withdraw/request-otp")
async def request_withdraw_otp(
    req: WithdrawOtpRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    check_rate_limit("withdraw_otp", max_calls=5, window_sec=20.0)
    verify_pin_or_raise(req.pin, "Permintaan OTP Penarikan")

    amt = Decimal(f"{req.amount:.2f}").quantize(Decimal("1"), rounding=ROUND_DOWN)
    fee = Decimal("2500")
    if amt < Decimal("50000"):
        raise HTTPException(400, "Minimal penarikan dana adalah Rp 50.000")
    if balances["IDR"] < (amt + fee):
        raise HTTPException(400, f"Saldo IDR tersedia tidak cukup (butuh Rp {amt + fee:,.0f})")

    otp_code = f"{secrets.randbelow(900000) + 100000}"
    security_state["active_otp"] = otp_code
    security_state["otp_expires_at"] = time.time() + 120
    log_security("2FA OTP Generated", "OK", f"Kode OTP penarikan Rp {amt:,.0f} diterbitkan (120 detik)")
    return {"status": "otp_sent", "otp_preview": otp_code, "expires_in": 120}


@app.post("/api/withdraw/confirm")
async def confirm_withdraw(
    req: WithdrawConfirmRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    check_rate_limit("withdraw_confirm", max_calls=5, window_sec=20.0)
    verify_pin_or_raise(req.pin, "Konfirmasi Penarikan Dana")

    if not security_state["active_otp"] or time.time() > security_state["otp_expires_at"]:
        raise HTTPException(400, "Kode OTP sudah kedaluwarsa. Minta kode OTP baru.")
    if not hmac.compare_digest(req.otp.strip(), security_state["active_otp"]):
        log_security("2FA OTP Invalid", "WARN", "Percobaan penarikan dengan kode OTP salah")
        raise HTTPException(403, "Kode OTP 2FA salah!")

    target_acc = next((a for a in whitelisted_accounts if a["id"] == req.account_id), None)
    if not target_acc:
        raise HTTPException(404, "Rekening tujuan tidak ditemukan di Whitelist")

    amt = Decimal(f"{req.amount:.2f}").quantize(Decimal("1"), rounding=ROUND_DOWN)
    fee = Decimal("2500")
    total_deduct = amt + fee

    if amt < Decimal("50000"):
        raise HTTPException(400, "Minimal penarikan Rp 50.000")
    if balances["IDR"] < total_deduct:
        raise HTTPException(400, "Saldo IDR tidak mencukupi (termasuk biaya admin Rp 2.500)")
    if security_state["daily_withdrawn_today"] + amt > security_state["daily_withdraw_limit"]:
        raise HTTPException(400, "Melebihi batas penarikan harian akun Anda")

    security_state["active_otp"] = None
    security_state["otp_expires_at"] = 0.0

    balances["IDR"] -= total_deduct
    security_state["daily_withdrawn_today"] += amt

    tx_id = "WD-" + str(uuid.uuid4())[:6].upper()
    record_ledger("DEBIT", "IDR", total_deduct, f"Withdraw {target_acc['provider']} ({target_acc['account_no']}) + Fee")
    funding_history.insert(0, {
        "id": tx_id,
        "time": full_time_str(),
        "type": "WITHDRAW",
        "method": f"{target_acc['provider']} ({target_acc['category']})",
        "destination": f"{target_acc['account_no']} - {target_acc['holder_name']}",
        "gross_amount": float(amt),
        "fee": float(fee),
        "net_amount": float(amt),
        "status": "BERHASIL",
    })
    del funding_history[80:]
    log_security("Withdrawal Executed", "OK", f"Tarik dana {tx_id} Rp {amt:,.0f} ke {target_acc['provider']}")
    save_state_to_db()
    await broadcast()
    return {"status": "ok", "tx_id": tx_id}


# --- SECURITY CENTER ---
@app.post("/api/security/pin")
async def change_pin(
    req: ChangePinRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    verify_pin_or_raise(req.old_pin, "Ubah PIN Transaksi")
    if len(req.new_pin) != 6 or not req.new_pin.isdigit():
        raise HTTPException(400, "PIN baru harus terdiri dari 6 digit angka")
    if req.old_pin == req.new_pin:
        raise HTTPException(400, "PIN baru tidak boleh sama dengan PIN lama")

    new_salt = secrets.token_hex(16)
    security_state["pin_salt"] = new_salt
    security_state["pin_hash"] = hash_pin(req.new_pin, new_salt)
    log_security("PIN Changed", "OK", "PIN Transaksi 6-digit diperbarui dengan salt baru")
    save_state_to_db()
    await broadcast()
    return {"status": "ok"}


@app.post("/api/security/whitelist/add")
async def add_whitelist(
    req: WhitelistAddRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    verify_pin_or_raise(req.pin, "Tambah Rekening Whitelist")
    if len(req.account_no.strip()) < 6:
        raise HTTPException(400, "Nomor rekening / e-wallet minimal 6 digit")
    if len(req.holder_name.strip()) < 3:
        raise HTTPException(400, "Nama pemilik rekening wajib diisi")

    acc = {
        "id": "WL-" + str(uuid.uuid4())[:4].upper(),
        "provider": req.provider.upper(),
        "category": req.category.upper(),
        "account_no": req.account_no.strip(),
        "holder_name": req.holder_name.strip().upper(),
        "verified": True,
    }
    whitelisted_accounts.append(acc)
    log_security("Whitelist Account Added", "OK", f"Menambahkan {acc['provider']} {acc['account_no']}")
    save_state_to_db()
    await broadcast()
    return {"status": "ok", "account": acc}


@app.post("/api/security/whitelist/delete")
async def delete_whitelist(
    req: WhitelistDeleteRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    verify_pin_or_raise(req.pin, "Hapus Rekening Whitelist")
    target = next((a for a in whitelisted_accounts if a["id"] == req.account_id), None)
    if not target:
        raise HTTPException(404, "Rekening tidak ditemukan")
    whitelisted_accounts.remove(target)
    log_security("Whitelist Account Removed", "WARN", f"Menghapus rekening {target['provider']} {target['account_no']}")
    save_state_to_db()
    await broadcast()
    return {"status": "ok"}


@app.post("/api/security/settings")
async def update_security_settings(
    req: SecuritySettingsRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    verify_pin_or_raise(req.pin, "Ubah Pengaturan Keamanan")
    code = req.anti_phishing_code.strip().upper()
    if len(code) < 4 or len(code) > 24:
        raise HTTPException(400, "Kode Anti-Phishing harus 4 - 24 karakter")
    limit_dec = Decimal(str(max(1000000, req.daily_withdraw_limit))).quantize(Decimal("1"), rounding=ROUND_DOWN)
    security_state["anti_phishing_code"] = code
    security_state["whitelist_only"] = req.whitelist_only
    security_state["daily_withdraw_limit"] = limit_dec
    log_security("Security Policy Updated", "OK", f"Anti-Phishing: {code} | Limit: Rp {limit_dec:,.0f}")
    save_state_to_db()
    await broadcast()
    return {"status": "ok"}


@app.post("/api/security/unlock")
async def unlock_screen(
    req: UnlockRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    verify_pin_or_raise(req.pin, "Buka Kunci Layar")
    log_security("Screen Unlocked", "OK", "Layar workstation dibuka dengan PIN valid")
    save_state_to_db()
    await broadcast()
    return {"status": "unlocked"}


# --- ORDER ENDPOINTS ---
@app.post("/api/order")
async def create_order(
    req: OrderRequest,
    request: Request,
    x_session_token: str | None = Header(default=None),
    x_timestamp: str | None = Header(default=None),
    x_nonce: str | None = Header(default=None),
    x_signature: str | None = Header(default=None),
):
    await verify_signed_request(request, x_session_token, x_timestamp, x_nonce, x_signature)
    check_rate_limit("order", max_calls=25, window_sec=10.0)
    if req.pair not in prices:
        raise HTTPException(400, "Pair tidak valid")
    try:
        amt = Decimal(f"{req.amount:.8f}").quantize(Decimal("0.00000001"), rounding=ROUND_DOWN)
        prc = Decimal(f"{req.price:.2f}").quantize(Decimal("1"), rounding=ROUND_DOWN)
    except InvalidOperation:
        raise HTTPException(400, "Format angka tidak valid")

    if amt <= Decimal("0") or prc <= Decimal("0"):
        raise HTTPException(400, "Harga dan jumlah harus lebih besar dari 0")

    base, quote = req.pair.split("/")
    ref_entry = prices[req.pair] if req.order_type == "MARKET" else prc
    if req.side == "BUY":
        if req.tp_price and req.tp_price > 0 and Decimal(str(req.tp_price)) <= ref_entry:
            raise HTTPException(400, "Target Take-Profit harus lebih tinggi dari harga beli")
        if req.sl_price and req.sl_price > 0 and Decimal(str(req.sl_price)) >= ref_entry:
            raise HTTPException(400, "Batas Stop-Loss harus lebih rendah dari harga beli")

    if req.order_type == "MARKET":
        execute_trade(req.pair, req.side, prices[req.pair], amt, "MARKET")
        if req.side == "BUY" and (req.tp_price or req.sl_price or req.trailing_pct):
            cur_cfg = position_tpsl[base]
            t_pct = round(req.trailing_pct, 2) if req.trailing_pct and req.trailing_pct > 0 else cur_cfg.get("trailing_pct")
            sl_val = round(req.sl_price) if req.sl_price and req.sl_price > 0 else cur_cfg.get("sl")
            if t_pct:
                sl_val = max(sl_val or 0, round(float(prices[req.pair]) * (1.0 - t_pct / 100.0)))
            position_tpsl[base] = {
                "tp": round(req.tp_price) if req.tp_price and req.tp_price > 0 else cur_cfg.get("tp"),
                "sl": sl_val,
                "trailing_pct": t_pct,
                "peak_price": float(prices[req.pair]) if t_pct else None,
            }
            save_state_to_db()
    else:
        gross_idr = (prc * amt).quantize(Decimal("1"), rounding=ROUND_DOWN)
        fee_idr = (gross_idr * MAKER_FEE_RATE).quantize(Decimal("1"), rounding=ROUND_DOWN)
        total_lock = gross_idr + fee_idr
        if gross_idr <= Decimal("0"):
            raise HTTPException(400, "Total order terlalu kecil")
        if req.side == "BUY":
            if balances[quote] < total_lock:
                raise HTTPException(400, f"Saldo IDR tidak cukup (butuh Rp {total_lock:,.0f} termasuk Maker Fee)")
            balances[quote] -= total_lock
            record_ledger("DEBIT", quote, total_lock, f"Lock Limit Buy {fmt_dec(amt)} {base} (+Maker Fee)")
        else:
            if balances[base] < amt:
                raise HTTPException(400, f"Saldo {base} tidak cukup untuk Limit Sell")
            balances[base] -= amt
            record_ledger("DEBIT", base, amt, f"Lock Limit Sell {fmt_dec(amt)} {base}")

        open_orders.insert(0, {
            "id": str(uuid.uuid4())[:8].upper(),
            "time": now_str(),
            "pair": req.pair,
            "side": req.side,
            "price": float(prc),
            "amount": float(amt),
            "tp_price": round(req.tp_price) if req.tp_price and req.tp_price > 0 else None,
            "sl_price": round(req.sl_price) if req.sl_price and req.sl_price > 0 else None,
            "trailing_pct": round(req.trailing_pct, 2) if req.trailing_pct and req.trailing_pct > 0 else None,
        })
        match_limit_orders()
        save_state_to_db()

    await broadcast()
    return {"status": "ok"}


@app.delete("/api/order/{order_id}")
async def cancel_order(order_id: str):
    target = next((o for o in open_orders if o["id"] == order_id), None)
    if not target:
        raise HTTPException(404, "Order tidak ditemukan")
    open_orders.remove(target)
    base, quote = target["pair"].split("/")
    amt = Decimal(str(target["amount"]))
    prc = Decimal(str(target["price"]))
    if target["side"] == "BUY":
        gross = (amt * prc).quantize(Decimal("1"), rounding=ROUND_DOWN)
        fee = (gross * MAKER_FEE_RATE).quantize(Decimal("1"), rounding=ROUND_DOWN)
        refund = gross + fee
        balances[quote] += refund
        record_ledger("CREDIT", quote, refund, f"Refund Cancel #{order_id}")
    else:
        balances[base] += amt
        record_ledger("CREDIT", base, amt, f"Refund Cancel #{order_id}")
    save_state_to_db()
    await broadcast()
    return {"status": "canceled"}


@app.post("/api/reset")
async def reset_demo():
    balances.clear()
    balances.update(INITIAL_BALANCES)
    open_orders.clear()
    user_executions.clear()
    ledger_entries.clear()
    funding_history.clear()
    price_alerts.clear()
    security_state["daily_withdrawn_today"] = Decimal("0")
    init_positions()
    record_ledger("CREDIT", "IDR", balances["IDR"], "Reset Akun Demo Rp 250 Juta")
    log_security("Demo Account Reset", "WARN", "Saldo & SQLite database di-reset ke Rp 250.000.000")
    save_state_to_db()
    await broadcast()
    return {"status": "reset"}


@app.websocket("/ws")
async def websocket_endpoint(ws: WebSocket):
    await ws.accept()
    clients.append(ws)
    await ws.send_json(snapshot())
    try:
        while True:
            await ws.receive_text()
    except WebSocketDisconnect:
        if ws in clients:
            clients.remove(ws)


if __name__ == "__main__":
    import uvicorn
    uvicorn.run("main:app", host="127.0.0.1", port=8000, reload=True)