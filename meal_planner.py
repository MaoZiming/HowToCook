#!/usr/bin/env python3
"""HowToCook meal planner.

Picks a deterministic weekly dinner menu (1 meat + 1 veg per day, simple dishes
only) for 2 people from the recipes in this repo, then emails:

  --daily   -> today's dinner + ingredients/recipe link
  --weekly  -> the full upcoming ISO-week menu + consolidated grocery list

Determinism is keyed by ISO week, so the Sunday weekly preview and each
weekday's daily reminder reference the same dishes.

Email goes via Gmail SMTP using GMAIL_APP_PASSWORD (same convention as
~/options_agent/stock-agent/backtest/email_alert.py).
"""

import argparse
import json
import os
import random
import re
import smtplib
import sys
import time
import urllib.parse
from datetime import date, timedelta
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText

REPO_ROOT = os.path.dirname(os.path.abspath(__file__))
DISHES_DIR = os.path.join(REPO_ROOT, "dishes")

EMAIL_TO = ["maoziming0616@gmail.com"]
EMAIL_FROM = "maoziming0616@gmail.com"

# "Simple" = up to 3 stars (1–5 scale used by the repo).
MAX_DIFFICULTY = 3

# Common pantry/seasoning items we assume are already at home — excluded from
# the weekly grocery list so it stays focused on what to actually buy.
PANTRY = {
    "盐", "食盐", "糖", "白糖", "冰糖", "红糖",
    "生抽", "老抽", "酱油", "醋", "陈醋", "白醋", "香醋",
    "料酒", "黄酒", "米酒", "啤酒",
    "食用油", "植物油", "油", "香油", "芝麻油", "橄榄油", "菜籽油", "花生油",
    "蒜", "蒜瓣", "大蒜", "蒜末", "蒜泥",
    "姜", "生姜", "老姜", "姜片", "姜末", "姜丝",
    "葱", "小葱", "大葱", "香葱", "葱花", "葱段", "葱白",
    "干辣椒", "辣椒", "小米辣", "花椒", "八角", "桂皮", "香叶", "茴香",
    "孜然", "五香粉", "十三香",
    "胡椒粉", "白胡椒粉", "黑胡椒粉", "胡椒",
    "辣椒粉", "辣椒油", "红油",
    "鸡精", "味精", "蚝油",
    "豆瓣酱", "郫县豆瓣酱", "甜面酱", "黄豆酱", "番茄酱", "沙拉酱", "蛋黄酱",
    "淀粉", "玉米淀粉", "土豆淀粉", "生粉", "面粉",
    "水", "清水", "饮用水", "凉水", "开水", "热水", "冷水", "凉开水",
    "白芝麻", "黑芝麻", "芝麻",
    "白酒", "高度白酒",
    "食用盐", "白砂糖", "细砂糖", "砂糖",
    "味极鲜", "美极鲜", "酱油", "蚝油", "耗油",
    "芝麻香油",
    "肉类",
}


def get_env_value(key, default=""):
    """Mirror of email_alert.py's loader: env var, then a few known .env files."""
    val = os.environ.get(key)
    if val:
        return val.strip().strip('"').strip("'")
    env_files = [
        os.path.join(REPO_ROOT, ".env"),
        "/home/eecs/ziming.mao/options_agent/stock-agent/backtest/.env",
        os.path.expanduser("~/.hermes/.env"),
    ]
    for env_file in env_files:
        if not os.path.exists(env_file):
            continue
        with open(env_file) as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                name, raw = line.split("=", 1)
                if name == key:
                    return raw.strip().strip('"').strip("'")
    return default


def find_dish_md(path):
    """A dish entry is either `<name>.md` directly or `<name>/<name>.md`."""
    if path.endswith(".md") and os.path.isfile(path):
        return path
    if os.path.isdir(path):
        name = os.path.basename(path)
        primary = os.path.join(path, f"{name}.md")
        if os.path.isfile(primary):
            return primary
        for f in sorted(os.listdir(path)):
            if f.endswith(".md"):
                return os.path.join(path, f)
    return None


_DIFF_RE = re.compile(r"难度[：:]\s*([★☆]+)")
_SECTION_RE = re.compile(r"##\s*必备原料和工具\s*\n(.*?)(?=\n##\s|\Z)", re.DOTALL)
_STEPS_RE = re.compile(r"##\s*操作\s*\n(.*?)(?=\n##\s|\Z)", re.DOTALL)
_BULLET_RE = re.compile(r"^[\*\-\+]\s+(.*)$")
_STEP_RE = re.compile(r"^\d+\.\s+(.+)$")
_IMG_EXTS = (".jpg", ".jpeg", ".png", ".webp")

_TIME_TOTAL_RE = re.compile(r"总计\s*约?\s*(\d+)\s*分钟")
_TIME_PREP_COOK_RE = re.compile(r"备菜\s*(\d+)\s*分钟[^0-9]{0,8}烹饪\s*(\d+)\s*分钟")
_TIME_OVERALL_RE = re.compile(r"预计\s*(\d+)\s*分钟")

# Tokens that indicate the bullet describes a tool/appliance/container rather
# than an edible ingredient.
_TOOL_KEYWORDS = (
    "锅", "盆", "盘", "碗", "碟", "勺", "刀", "板", "炸锅", "蒸锅", "压力锅",
    "微波炉", "烤箱", "冰箱", "保鲜膜", "锡纸", "牙签", "夹子", "筷子", "漏勺", "滤网",
    "搅拌器", "刨", "削皮器", "案板", "砧板", "袋",
    "簸箕", "吸油纸", "厨房纸", "纸巾", "铲", "铲子", "笼屉",
)
# Bullet lines that start with these are meta/notes, not ingredients.
_META_PREFIXES = ("原则", "注意", "备注", "可选", "可以选择", "建议", "提示", "说明")


def _looks_like_tool(item):
    return any(tk in item for tk in _TOOL_KEYWORDS)


def _looks_like_meta(item):
    return any(item.startswith(p) for p in _META_PREFIXES) or "：" in item or ":" in item


def parse_dish(md_path):
    name = os.path.basename(md_path)[:-3]  # strip .md
    with open(md_path, encoding="utf-8") as f:
        text = f.read()
    m = _DIFF_RE.search(text)
    difficulty = m.group(1).count("★") if m else 99

    ingredients = []
    sec = _SECTION_RE.search(text)
    if sec:
        for raw_line in sec.group(1).splitlines():
            line = raw_line.strip()
            bm = _BULLET_RE.match(line)
            if not bm:
                continue
            item = bm.group(1).strip()
            item = re.sub(r"[（(].*?[）)]", "", item).strip()
            item = item.rstrip("。，,.;；:：")
            if not item:
                continue
            # Bullets sometimes list several ingredients separated by 、 or , —
            # split so each shows up individually in the grocery list.
            for piece in re.split(r"[、,，]\s*", item):
                piece = piece.strip()
                if not piece or len(piece) > 12:
                    continue
                if _looks_like_tool(piece) or _looks_like_meta(piece):
                    continue
                ingredients.append(piece)
    steps = _parse_steps(text)
    image = _find_dish_image(md_path, name)
    minutes = _estimate_minutes(text, len(steps))

    return {
        "name": name,
        "difficulty": difficulty,
        "ingredients": ingredients,
        "steps": steps,
        "image": image,
        "minutes": minutes,
        "path": md_path,
    }


def _estimate_minutes(text, num_steps):
    """Rough cooking-time estimate, in minutes.

    Prefer an explicit "总计"/"预计"/备菜+烹饪 statement. Fall back to
    5 min prep + 3 min per step, capped at 60 — order-of-magnitude only.
    """
    m = _TIME_TOTAL_RE.search(text)
    if m:
        return int(m.group(1))
    m = _TIME_PREP_COOK_RE.search(text)
    if m:
        return int(m.group(1)) + int(m.group(2))
    m = _TIME_OVERALL_RE.search(text)
    if m:
        return int(m.group(1))
    if num_steps:
        return min(60, 5 + 3 * num_steps)
    return None


def _parse_steps(text):
    """Extract steps from `## 操作`.

    Recipes use two layouts:
      A) flat numbered list, sometimes with sub-bullets used as side notes:
           1. do this
              * tip
           2. do that
      B) section headers with indented bullets carrying the real steps:
           1. **食材处理**：
              - wash veg
              - chop meat
           2. **炒制**：
              - heat oil
              - …

    Heuristic: a numbered line whose text is empty or ends with `:`/`：` is a
    header; promote its sub-bullets to be the actual steps. Otherwise treat the
    numbered line as the step and drop its sub-bullets (they're notes).
    """
    sec = _STEPS_RE.search(text)
    if not sec:
        return []

    blocks = []  # [(top_text, [sub_text, ...])]
    for raw_line in sec.group(1).splitlines():
        stripped = raw_line.strip()
        if not stripped:
            continue
        sm = _STEP_RE.match(stripped)
        if sm:
            top = re.sub(r"\*+", "", sm.group(1)).strip()
            top = re.sub(r"\s+", " ", top)
            blocks.append([top, []])
        elif raw_line.startswith((" ", "\t")) and blocks:
            bm = _BULLET_RE.match(stripped)
            if bm:
                sub = re.sub(r"\*+", "", bm.group(1)).strip()
                sub = re.sub(r"\s+", " ", sub)
                if sub:
                    blocks[-1][1].append(sub)

    steps = []
    for top, subs in blocks:
        is_header = (not top) or top.endswith((":", "："))
        if is_header and subs:
            steps.extend(subs)
        elif top:
            steps.append(top)
    return steps


def _find_dish_image(md_path, dish_name):
    """Return an absolute path to a representative image, or None."""
    d = os.path.dirname(md_path)
    if os.path.dirname(d) == DISHES_DIR:
        # Standalone .md sitting straight in a category folder — it has no
        # folder of its own, so any images alongside belong to other dishes.
        return None
    try:
        files = os.listdir(d)
    except FileNotFoundError:
        return None
    images = [f for f in files if f.lower().endswith(_IMG_EXTS)]
    if not images:
        return None
    # Prefer: <dish>.jpg, then 成品.*, then result*.jpg, then 1.jpg, else first.
    preferred = [
        f"{dish_name}.jpg", f"{dish_name}.jpeg", f"{dish_name}.png", f"{dish_name}.webp",
        f"{dish_name}成品.jpg", f"{dish_name}成品.jpeg",
        "成品.jpg", "成品.jpeg", "成品.png",
        "result.jpg", "result1.jpg", "result.jpeg",
        "1.jpg", "1.jpeg", "1.png",
    ]
    for cand in preferred:
        if cand in images:
            return os.path.join(d, cand)
    return os.path.join(d, sorted(images)[0])


# Counted over *shoppable* ingredients only (see _shoppable_ingredients) —
# counting seasonings too would reject 凉拌鸡丝 (鸡胸肉 + 7 调料) as "complex".
MAX_INGREDIENTS = 8
# Step counts come from the parser, which splits recipes finely ("姜切片，备用"
# is its own step), so a genuinely simple dish like 凉拌鸡丝 lands at 14. Cap
# generously — 难度 and the shoppable-ingredient count already gate complexity.
MAX_STEPS = 14
EXCLUSION_FILE = os.path.join(REPO_ROOT, "不吃.md")
ON_HAND_FILE = os.path.join(REPO_ROOT, "已经有的食材.md")


def _load_simple_list(path):
    """One-line-per-item list file; blanks and `#` comments skipped."""
    try:
        with open(path, encoding="utf-8") as f:
            lines = f.readlines()
    except FileNotFoundError:
        return set()
    out = set()
    for line in lines:
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        out.add(line)
    return out


def _load_exclusions():
    """Dishes the user refuses to eat — drops them from the candidate pool."""
    return _load_simple_list(EXCLUSION_FILE)


def _load_on_hand():
    """Ingredients already at home — excluded from grocery list and overlap scoring."""
    return _load_simple_list(ON_HAND_FILE)


# Which recipe folders feed each dinner slot. 水产 is 荤菜 as far as dinner is
# concerned, and skipping it was throwing away every fish and shrimp dish in
# the repo. The remaining folders are other meal roles (主食/汤羹/早餐/甜点/
# 饮品/调料/半成品), so they don't belong in a 一荤一素 dinner.
MEAT_DIRS = ("meat_dish", "aquatic")
VEG_DIRS = ("vegetable_dish",)


def load_dishes(subdirs):
    excluded = _load_exclusions()
    out = []
    for subdir in subdirs:
        base = os.path.join(DISHES_DIR, subdir)
        for entry in sorted(os.listdir(base)):
            md = find_dish_md(os.path.join(base, entry))
            if not md:
                continue
            d = parse_dish(md)
            if d["name"] in excluded:
                continue
            if not (1 <= d["difficulty"] <= MAX_DIFFICULTY):
                continue
            if len(_shoppable_ingredients(d)) > MAX_INGREDIENTS:
                continue
            if len(d["steps"]) > MAX_STEPS:
                continue
            if not d["image"]:
                # Skip image-less dishes — every email should have a photo.
                continue
            out.append(d)
    return out


def iso_monday_for(d):
    """Monday of the ISO week containing d."""
    return d - timedelta(days=d.isoweekday() - 1)


def _shoppable_ingredients(dish):
    """Non-pantry, not-already-on-hand ingredients — the actual buy list."""
    skip = PANTRY | _load_on_hand()
    return {ing for ing in dish["ingredients"] if ing not in skip}


OVERLAP_WEIGHT = 2  # how strongly shared ingredients bias the draw


def _pick_for_overlap(pool, n, anchor_ings, rng):
    """Pick n distinct dishes from pool, favouring cumulative ingredient overlap.

    Each candidate scores by how many shoppable ingredients it shares with the
    running set (initialized from anchor_ings). Taking the argmax every time
    froze the menu: the handful of dishes built on hub ingredients (土豆 / 鸡蛋
    / 青椒) won every draw, so the same dishes shipped week after week. Instead
    we sample with weight `1 + OVERLAP_WEIGHT * overlap`, so overlap still
    steers the pick but no dish is ever unreachable. Draws come from the
    week-seeded rng, so a given week stays reproducible.

    If the pool is smaller than n (exclusions/filters trimmed it below the
    week-length), repeats are unavoidable; the picker refills from the full
    pool but drops whatever it just served and resets the running set, so the
    repeat isn't always the same "filler" dish.
    """
    if not pool:
        return []
    full_pool = sorted(pool, key=lambda d: d["name"])  # stable draw order
    candidates = list(full_pool)
    used = set(anchor_ings)
    picked = []
    while len(picked) < n:
        if not candidates:
            last = picked[-1] if picked else None
            candidates = [d for d in full_pool if d is not last] or list(full_pool)
            used = set(anchor_ings)
        weights = [
            1 + OVERLAP_WEIGHT * len(_shoppable_ingredients(d) & used)
            for d in candidates
        ]
        best = rng.choices(candidates, weights=weights)[0]
        picked.append(best)
        candidates.remove(best)
        used |= _shoppable_ingredients(best)
    return picked


# Rotation cycles are counted from this Monday. Only the origin matters, not
# the date itself — moving it reshuffles the whole forward schedule.
ROTATION_EPOCH = date(2024, 1, 1)


def _rotation_chunk(pool, monday, per_week, salt):
    """Restrict a week to its slice of a multi-week rotation.

    Drawing each week independently from the whole pool isn't enough variety:
    with ~3 weeks' worth of dishes, chance alone repeats half the menu every
    week. So the pool is dealt into `cycles = len(pool) // per_week` disjoint
    chunks and each week eats from exactly one of them — consecutive weeks
    then share nothing, and a dish can't come back for `cycles` weeks.

    The deal is reshuffled once per cycle (seeded by cycle index, not by week),
    so the rotation itself changes over time instead of becoming a fixed
    3-week loop. Everything stays a pure function of `monday`, which keeps the
    Sunday preview and the weekday reminders in agreement.
    """
    cycles = len(pool) // per_week
    if cycles < 2:
        return list(pool)  # pool too thin to rotate — use all of it
    cycle, slot = divmod((monday - ROTATION_EPOCH).days // 7, cycles)
    return _deal_chunks(pool, cycle, cycles, per_week, salt)[slot]


def _raw_deal(pool, cycle, cycles, salt):
    deck = sorted(pool, key=lambda d: d["name"])
    random.Random(cycle * 1_000_003 + salt).shuffle(deck)
    # Stride-slice so the chunks stay within one dish of each other in size.
    return [deck[i::cycles] for i in range(cycles)]


def _deal_chunks(pool, cycle, cycles, per_week, salt):
    """Deal `pool` into `cycles` disjoint chunks, one per week of the cycle.

    Within a cycle the chunks are disjoint, so no dish can come back for
    `cycles` weeks. A fresh shuffle each cycle would break that at the seam —
    the last week of one cycle and the first of the next would be independent
    draws — so the opening chunk of each cycle is dealt from dishes the
    previous cycle's final week didn't use.

    That makes a cycle depend on its predecessor, so the chain is walked
    forward from ROTATION_EPOCH rather than recursed backwards without a base
    case. It's a few dozen shuffles of a ~25-item list — cheap, and it keeps
    the whole schedule a pure function of the date.
    """
    if cycle <= 0:
        return _raw_deal(pool, cycle, cycles, salt)
    chunks = _raw_deal(pool, 0, cycles, salt)
    for c in range(1, cycle + 1):
        prev_last = {d["name"] for d in chunks[-1]}
        deck = sorted(pool, key=lambda d: d["name"])
        random.Random(c * 1_000_003 + salt).shuffle(deck)
        fresh = [d for d in deck if d["name"] not in prev_last]
        if len(fresh) < per_week:
            # Pool barely larger than a week — can't fully avoid the seam.
            chunks = _raw_deal(pool, c, cycles, salt)
            continue
        opening, spare = fresh[:per_week], fresh[per_week:]
        rest = spare + [d for d in deck if d["name"] in prev_last]
        chunks = [opening] + [rest[i :: cycles - 1] for i in range(cycles - 1)]
    return chunks


def pick_week_menu(monday):
    """Return [(date, meat, veg), ...] for the 7-day ISO week starting on `monday`.

    Seeded by (iso_year, iso_week) of that Monday so each week's plan is stable.
    The week draws from its slice of a multi-week rotation (_rotation_chunk),
    and within that slice dishes are biased toward shared ingredients so the
    consolidated grocery list stays small.
    """
    assert monday.isoweekday() == 1, f"expected Monday, got {monday} (weekday {monday.isoweekday()})"
    meats = load_dishes(MEAT_DIRS)
    vegs = load_dishes(VEG_DIRS)
    if not meats or not vegs:
        raise RuntimeError(
            f"Empty dish pool (meats={len(meats)}, vegs={len(vegs)}) — "
            "check 不吃.md / simplicity filters"
        )
    iso_year, iso_week, _ = monday.isocalendar()
    rng = random.Random(iso_year * 100 + iso_week)

    # Meats first — they tend to have richer/heavier ingredients, so use them
    # as the anchor set. Then pick vegs that piggyback on those ingredients.
    week_meats = _pick_for_overlap(
        _rotation_chunk(meats, monday, 7, salt=1), 7, anchor_ings=set(), rng=rng
    )
    meat_ings = set().union(*(_shoppable_ingredients(m) for m in week_meats))
    week_vegs = _pick_for_overlap(
        _rotation_chunk(vegs, monday, 7, salt=2), 7, anchor_ings=meat_ings, rng=rng
    )

    return [(monday + timedelta(days=i), week_meats[i], week_vegs[i]) for i in range(7)]


def build_grocery_list(menu):
    """Consolidate ingredients across the week, skipping pantry + on-hand items.

    Returns dict: ingredient -> list of dish names that need it.
    """
    skip = PANTRY | _load_on_hand()
    out = {}
    for _, meat, veg in menu:
        for dish in (meat, veg):
            for ing in dish["ingredients"]:
                # The "必备原料和工具" section is typically bare names, but a few
                # entries still smuggle in a quantity — keep the leading token.
                key = ing.split()[0] if " " in ing else ing
                if key in skip:
                    continue
                out.setdefault(key, []).append(dish["name"])
    return out


WEEKDAYS_CN = ["一", "二", "三", "四", "五", "六", "日"]


def repo_relative(p):
    return os.path.relpath(p, REPO_ROOT)


GITHUB_REPO_URL = "https://github.com/MaoZiming/HowToCook/blob/master"


def github_recipe_url(md_path):
    rel = os.path.relpath(md_path, REPO_ROOT)
    parts = [urllib.parse.quote(p) for p in rel.split(os.sep)]
    return f"{GITHUB_REPO_URL}/{'/'.join(parts)}"


def make_thumbnail_bytes(image_path, size=(100, 100), quality=60):
    """Re-encode a dish photo as a small JPEG (~3–6 KB) for email inlining.

    Gmail clips messages over ~102 KB, so the 14 thumbnails in a weekly email
    must each be tiny. 120×120 @ q70 keeps each well under 10 KB while still
    looking sharp on Retina (rendered at 54px display = 2.2× density).
    Returns None on any failure so callers can fall back to no-image cells.
    """
    try:
        from PIL import Image
    except ImportError:
        return None
    try:
        import io
        with Image.open(image_path) as img:
            img = img.convert("RGB")
            img.thumbnail(size, Image.LANCZOS)
            buf = io.BytesIO()
            img.save(buf, format="JPEG", quality=quality, optimize=True)
            return buf.getvalue()
    except Exception:
        return None


def fmt_time(dish):
    """⏱ 约 N 分钟 — empty string if we couldn't estimate."""
    m = dish.get("minutes")
    return f"约 {m} 分钟" if m else ""


def weee_search_url(item):
    """Build a Weee! search URL for an ingredient name."""
    q = urllib.parse.quote(item, safe="")
    return f"https://www.sayweee.com/zh/search/{q}?keyword={q}&trigger_type=search_active"


def _price_to_float(s):
    """Parse '$2.39' -> 2.39. Returns None if unparseable."""
    if not s:
        return None
    m = re.search(r"([0-9]+(?:\.[0-9]+)?)", s)
    return float(m.group(1)) if m else None


WEEE_CACHE_PATH = os.path.join(REPO_ROOT, ".weee_cache.json")
WEEE_CACHE_TTL = 7 * 24 * 60 * 60  # 7 days — prices change but not daily
WEEE_HTTP_TIMEOUT = 12
WEEE_UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36"


def _weee_load_cache():
    try:
        with open(WEEE_CACHE_PATH) as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def _weee_save_cache(cache):
    tmp = WEEE_CACHE_PATH + ".tmp"
    with open(tmp, "w") as f:
        json.dump(cache, f, ensure_ascii=False, indent=2)
    os.replace(tmp, WEEE_CACHE_PATH)


# Snack / processed-food keywords — when these appear in a product name we skip
# the card and try the next one, since the user is shopping for raw ingredients.
_WEEE_SNACK_PATTERNS = (
    "饼干", "薯片", "小吃", "膨化", "糖果", "巧克力", "锅巴", "麻花",
    "米饼", "蛋黄酥", "月饼", "派", "曲奇", "果冻", "棒棒糖", "肉松",
    "肉脯", "肉干", "果脯", "果干", "蜜饯", "冰淇淋", "雪糕", "饮料",
    "香酥", "酥脆", "脆片",
    "snack", "chips", "cookie", "cracker", "candy",
)

# Adjective-style modifiers that Weee's search doesn't index well. When the
# core noun is wrapped in these, the search returns weakly-related products
# (黔式腊肠 → 粽子). Strip them to recover the searchable noun.
_WEEE_MODIFIERS = (
    # Regional cuisine markers
    "黔式", "川式", "粤式", "港式", "鲁式", "闽式", "苏式", "浙式",
    "湘式", "京式", "沪式", "鄂式", "皖式", "豫式", "晋式", "台式",
    "韩式", "日式", "泰式",
    # Production / freshness
    "自制", "手工", "现做", "现切", "现磨", "现榨",
    "新鲜", "冷冻", "冰鲜", "鲜活", "速冻",
    # Stylistic
    "老式", "古法", "传统", "农家", "家常", "正宗",
)


def _strip_modifiers(name):
    """Remove regional/style adjectives to recover the searchable noun."""
    out = name
    for mod in _WEEE_MODIFIERS:
        out = out.replace(mod, "")
    return out.strip()


def _is_subsequence(short, long):
    """Do short's characters appear inside `long` in order (gaps allowed)?

    Looser than substring: matches "猪肉" inside "猪绞肉" (一头肉块 with 绞
    inserted) but still rejects "腊肠" inside "蛋黄肉粽" (no 腊 anywhere).
    """
    it = iter(long)
    return all(c in it for c in short)


def _matches_anchor(prod_name, query):
    """Sanity check that prod_name plausibly matches what we searched for.

    The check uses *subsequence* containment on the modifier-stripped core —
    that lets compound queries match products with extra terms in the middle
    ("甘竹牌鲮鱼罐头" → "甘竹牌豆豉鲮鱼罐头") while still rejecting clearly
    unrelated products ("黔式腊肠" → "广式蛋黄肉粽").
    """
    if not prod_name or not query:
        return False
    core = _strip_modifiers(query) or query
    return _is_subsequence(core, prod_name)


def _weee_search_one(query, anchor_query=None):
    """Single Weee search; return first non-snack card matching the anchor.

    `anchor_query` defaults to `query` and is what we require the product name
    to contain. Pass a different one when you retry with a stripped query but
    still want the original noun to anchor the match.
    """
    anchor = anchor_query if anchor_query is not None else query
    try:
        import requests
    except ImportError:
        return None
    q = urllib.parse.quote(query, safe="")
    url = f"https://www.sayweee.com/zh/search/{q}?keyword={q}"
    try:
        r = requests.get(url, headers={"User-Agent": WEEE_UA}, timeout=WEEE_HTTP_TIMEOUT)
        if r.status_code != 200:
            return None
        html = r.text
    except Exception:
        return None

    cards = html.split('data-testid="wid-product-card-container"')[1:]
    for raw_card in cards[:8]:
        card = raw_card[:4000]
        # Product links moved from sayweee.com to weee.com — accept both.
        href_m = re.search(r'href="(https://www\.(?:say)?weee\.com/zh/product/[^"]+)"', card)
        if not href_m:
            continue
        label_m = re.search(r'aria-label="weee\s+([^"]+?)\s+\d+"', card)
        prod_name = label_m.group(1) if label_m else query
        if any(p in prod_name.lower() for p in _WEEE_SNACK_PATTERNS):
            continue
        if not _matches_anchor(prod_name, anchor):
            continue
        product_url = re.sub(r"[?&]trace_id=[^&]+", "", href_m.group(1))
        product_url = re.sub(r"[?&]$", "", product_url)
        price_m = re.search(r"\$([0-9]+\.[0-9]{2})", card)
        return {
            "url": product_url,
            "name": prod_name,
            "price": f"${price_m.group(1)}" if price_m else "",
        }
    return None


def _weee_scrape_top(name):
    """Search Weee for `name`; if no strict match, retry with modifiers stripped.

    Two-pass: search the original name first, then the stripped core. Anchor
    requirement stays on the stripped core throughout, so we never silently
    accept a wildly off-target top result.
    """
    hit = _weee_search_one(name)
    if hit is not None:
        return hit
    core = _strip_modifiers(name)
    if core and core != name:
        return _weee_search_one(core, anchor_query=core)
    return None


def weee_lookup(name, cache=None):
    """Return cached {url, name, price} for `name`, refreshing if stale/missing.

    Negative results (no hit) are also cached (with a None payload) so we don't
    re-query the same dead ingredient on every cron run. Safe to call without a
    cache dict for one-off use.
    """
    own_cache = cache is None
    if own_cache:
        cache = _weee_load_cache()

    entry = cache.get(name)
    now = time.time()
    fresh = entry and (now - entry.get("ts", 0) < WEEE_CACHE_TTL)
    if fresh:
        return entry.get("data")

    data = _weee_scrape_top(name)
    cache[name] = {"ts": now, "data": data}
    if own_cache:
        _weee_save_cache(cache)
    return data


def fmt_daily(today, meat, veg, week_menu):
    wk = WEEKDAYS_CN[today.isoweekday() - 1]
    subject = f"🍽️ 今日晚餐 {today.strftime('%m/%d')} 周{wk}：{meat['name']} + {veg['name']}"
    week_start = week_menu[0][0]
    week_end = week_menu[-1][0]
    grocery = build_grocery_list(week_menu)

    def plain_block(label, dish):
        meta = f"{'★' * dish['difficulty']}"
        if dish.get("minutes"):
            meta += f" · ⏱ 约 {dish['minutes']} 分钟"
        out = [
            f"{label}：{dish['name']}  ({meta})",
            f"   食材：{'、'.join(dish['ingredients']) or '见菜谱'}",
        ]
        if dish["steps"]:
            out.append("   步骤：")
            for i, step in enumerate(dish["steps"], 1):
                out.append(f"      {i}. {step}")
        out.append(f"   菜谱：{github_recipe_url(dish['path'])}")
        return out

    plain_lines = [
        f"今日晚餐  {today.strftime('%Y-%m-%d')} 周{wk}",
        "两人份 · 一荤一素",
        "",
        *plain_block("🥩 荤菜", meat),
        "",
        *plain_block("🥬 素菜", veg),
        "",
        f"🛒 本周买菜清单回顾  ({week_start.strftime('%m/%d')} – {week_end.strftime('%m/%d')})",
    ]
    for item in sorted(grocery):
        plain_lines.append(f"   · {item}")
    plain = "\n".join(plain_lines)

    inline_images = {}

    def card(label, dish, color):
        img_html = ""
        if dish["image"]:
            cid = f"img-{len(inline_images)}"
            inline_images[cid] = dish["image"]
            img_html = (
                f'<img src="cid:{cid}" alt="{dish["name"]}" '
                'style="width:100%;max-width:520px;border-radius:6px;'
                'margin:8px 0;display:block;">'
            )
        steps_html = ""
        if dish["steps"]:
            items = "".join(
                f"<li style='margin:6px 0;line-height:1.55;'>{s}</li>"
                for s in dish["steps"]
            )
            steps_html = (
                f"<div style='margin-top:10px;font-size:14px;color:#333;'>"
                f"<b>步骤：</b><ol style='padding-left:22px;margin:6px 0 0;'>{items}</ol>"
                f"</div>"
            )
        time_meta = (
            f" · <span style='color:#888;'>⏱ 约 {dish['minutes']} 分钟</span>"
            if dish.get("minutes") else ""
        )
        return f"""
        <div style="margin:14px 0;padding:14px 16px;border-left:4px solid {color};
                    background:#fafafa;border-radius:4px;">
          <div style="font-size:14px;color:#666;">{label} · {'★' * dish['difficulty']}{time_meta}</div>
          <div style="font-size:20px;font-weight:600;margin:4px 0 8px;">
            <a href="{github_recipe_url(dish['path'])}" style="color:#222;text-decoration:none;border-bottom:1px dotted #bbb;">{dish['name']}</a>
          </div>
          {img_html}
          <div style="font-size:14px;color:#333;">
            <b>食材：</b>{'、'.join(dish['ingredients']) or '见菜谱'}
          </div>
          {steps_html}
        </div>
        """

    meat_card = card("荤菜", meat, "#c0392b")
    veg_card = card("素菜", veg, "#27ae60")

    weee_cache = _weee_load_cache()
    weee_hits = {item: weee_lookup(item, weee_cache) for item in grocery}
    _weee_save_cache(weee_cache)
    week_total = sum(
        _price_to_float((weee_hits.get(item) or {}).get("price")) or 0
        for item in grocery
    )
    week_total_str = f"${week_total:.2f}"

    def _grocery_row(item):
        hit = weee_hits.get(item)
        if hit and hit.get("url") and hit.get("name"):
            price_html = (
                f" <span style='color:#0a7c3a;font-weight:600;'>{hit['price']}</span>"
                if hit.get("price") else ""
            )
            link_html = (
                f"<a href='{hit['url']}' style='color:#1a73e8;text-decoration:none;'>"
                f"{hit['name']}</a>{price_html}"
            )
        else:
            link_html = (
                f"<a href='{weee_search_url(item)}' style='color:#888;text-decoration:none;'>"
                f"[Weee 搜索]</a>"
            )
        return (
            f"<div style='font-size:12px;margin:2px 0;line-height:1.5;'>"
            f"<b style='color:#222;'>{item}</b> "
            f"<span style='color:#bbb;'>→</span> {link_html}</div>"
        )

    grocery_items_html = "".join(_grocery_row(item) for item in sorted(grocery))
    grocery_section = f"""
      <div style="margin:18px 0 4px;padding:12px 14px;background:#f5faf5;
                  border:1px dashed #cfe0cf;border-radius:6px;">
        <div style="font-size:13px;color:#555;margin-bottom:8px;">
          🛒 本周买菜清单回顾 · {week_start.strftime('%m/%d')} – {week_end.strftime('%m/%d')}
          <span style="color:#0a7c3a;font-weight:600;margin-left:4px;">总计 {week_total_str}</span>
        </div>
        <div>{grocery_items_html}</div>
      </div>
    """

    html = f"""<!doctype html><html><body style="font-family:-apple-system,Helvetica,sans-serif;
                color:#222;max-width:600px;margin:0 auto;padding:20px;">
      <h2 style="margin:0 0 4px;">🍽️ 今日晚餐</h2>
      <div style="color:#888;font-size:13px;">{today.strftime('%Y-%m-%d')} 周{wk} · 两人份 · 一荤一素</div>
      {meat_card}
      {veg_card}
      {grocery_section}
    </body></html>"""

    return subject, plain, html, inline_images


def fmt_weekly(menu):
    start = menu[0][0]
    end = menu[-1][0]
    subject = f"📅 本周菜单 + 买菜清单  {start.strftime('%m/%d')} – {end.strftime('%m/%d')}"

    plain_lines = [
        f"本周晚餐计划  {start.strftime('%Y-%m-%d')} – {end.strftime('%Y-%m-%d')}",
        "两人份 · 每日一荤一素",
        "",
    ]
    for d, meat, veg in menu:
        wk = WEEKDAYS_CN[d.isoweekday() - 1]
        total = (meat.get("minutes") or 0) + (veg.get("minutes") or 0)
        time_tag = f"  ⏱ 约 {total} 分钟" if total else ""
        plain_lines.append(
            f"  {d.strftime('%m/%d')} 周{wk}：{meat['name']}（{'★' * meat['difficulty']}）"
            f" + {veg['name']}（{'★' * veg['difficulty']}）{time_tag}"
        )

    grocery = build_grocery_list(menu)
    weee_cache = _weee_load_cache()
    weee_hits = {item: weee_lookup(item, weee_cache) for item in grocery}
    _weee_save_cache(weee_cache)
    total = sum(
        _price_to_float((weee_hits.get(item) or {}).get("price")) or 0
        for item in grocery
    )
    total_str = f"${total:.2f}"

    plain_lines += ["", f"🛒 买菜清单 · 总计 {total_str}（已扣除常备调料）", ""]
    for item in sorted(grocery):
        dishes_for_item = sorted(set(grocery[item]))
        hit = weee_hits.get(item)
        if hit and hit.get("name"):
            label = f"{item} → {hit['name']}"
            if hit.get("price"):
                label += f"  {hit['price']}"
        else:
            label = item
        plain_lines.append(f"  · {label}  — {'、'.join(dishes_for_item)}")
    plain = "\n".join(plain_lines)

    # 14 thumbnails inlined at full size pushed the message to 4 MB and Gmail
    # clipped the bottom (grocery list disappeared). Shrink each photo to a
    # 120×120 JPEG (~5 KB) so the whole email stays under ~80 KB.
    inline_images = {}

    def _thumb_cell(dish, color, idx, slot):
        link_html = (
            f'<a href="{github_recipe_url(dish["path"])}" '
            f'style="color:{color};text-decoration:none;">{dish["name"]}</a> '
            f'<span style="color:#bbb;font-size:11px;">{"★" * dish["difficulty"]}</span>'
        )
        img_html = (
            '<span style="display:inline-block;width:54px;height:54px;'
            'vertical-align:middle;margin-right:8px;"></span>'
        )
        if dish.get("image"):
            thumb = make_thumbnail_bytes(dish["image"])
            if thumb:
                cid = f"wk-{idx}-{slot}"
                inline_images[cid] = thumb
                img_html = (
                    f'<img src="cid:{cid}" alt="" '
                    'style="width:54px;height:54px;object-fit:cover;border-radius:4px;'
                    'vertical-align:middle;margin-right:8px;">'
                )
        return f'<td style="padding:6px 10px;">{img_html}{link_html}</td>'

    rows = []
    for idx, (d, meat, veg) in enumerate(menu):
        wk = WEEKDAYS_CN[d.isoweekday() - 1]
        is_today = d == date.today()
        bg = "#fff8dc" if is_today else "transparent"
        total = (meat.get("minutes") or 0) + (veg.get("minutes") or 0)
        time_cell = (
            f"<td style='padding:6px 10px;color:#888;font-size:12px;white-space:nowrap;'>⏱ {total} 分</td>"
            if total else "<td></td>"
        )
        rows.append(f"""
          <tr style="background:{bg};">
            <td style="padding:6px 10px;color:#666;white-space:nowrap;vertical-align:middle;">
              {d.strftime('%m/%d')} 周{wk}{' · 今日' if is_today else ''}
            </td>
            {_thumb_cell(meat, "#c0392b", idx, "m")}
            {_thumb_cell(veg, "#27ae60", idx, "v")}
            {time_cell}
          </tr>
        """)

    def _grocery_li(item):
        hit = weee_hits.get(item)
        dishes_str = "、".join(sorted(set(grocery[item])))
        if hit and hit.get("url") and hit.get("name"):
            price_html = (
                f" <span style='color:#0a7c3a;font-weight:600;'>{hit['price']}</span>"
                if hit.get("price") else ""
            )
            link_html = (
                f"<a href='{hit['url']}' style='color:#1a73e8;text-decoration:none;'>"
                f"{hit['name']}</a>{price_html}"
            )
            return (
                f"<li style='margin:5px 0;'>"
                f"<b style='color:#222;'>{item}</b> "
                f"<span style='color:#bbb;'>→</span> "
                f"<span style='font-size:13px;'>{link_html}</span> "
                f"<span style='color:#888;font-size:12px;'>· {dishes_str}</span></li>"
            )
        # no Weee hit — fall back to a search link on a small "搜索" tag
        return (
            f"<li style='margin:5px 0;'>"
            f"<b style='color:#222;'>{item}</b> "
            f"<a href='{weee_search_url(item)}' style='color:#888;font-size:12px;text-decoration:none;'>"
            f"[Weee 搜索]</a> "
            f"<span style='color:#888;font-size:12px;'>· {dishes_str}</span></li>"
        )

    grocery_html = "".join(_grocery_li(item) for item in sorted(grocery))

    html = f"""<!doctype html><html><body style="font-family:-apple-system,Helvetica,sans-serif;
                color:#222;max-width:680px;margin:0 auto;padding:20px;">
      <h2 style="margin:0 0 4px;">📅 本周晚餐计划</h2>
      <div style="color:#888;font-size:13px;">
        {start.strftime('%Y-%m-%d')} – {end.strftime('%Y-%m-%d')} · 两人份 · 每日一荤一素
      </div>
      <table style="border-collapse:collapse;margin:14px 0;font-size:14px;width:100%;">
        {''.join(rows)}
      </table>
      <h3 style="margin:18px 0 6px;">🛒 买菜清单
        <span style="font-size:14px;color:#0a7c3a;font-weight:600;margin-left:6px;">总计 {total_str}</span>
      </h3>
      <div style="color:#888;font-size:12px;margin-bottom:6px;">
        点击 Weee! 品名跳转商品页 · 已扣除常备调料（盐、生抽、葱姜蒜等）
      </div>
      <ul style="padding-left:20px;font-size:14px;">{grocery_html}</ul>
    </body></html>"""

    return subject, plain, html, inline_images


def send_email(subject, plain, html, inline_images=None):
    password = get_env_value("GMAIL_APP_PASSWORD")
    if not password:
        print("ERROR: GMAIL_APP_PASSWORD not set in env or known .env files",
              file=sys.stderr)
        return False

    from email.mime.image import MIMEImage

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = EMAIL_FROM
    msg["To"] = ", ".join(EMAIL_TO)
    msg.attach(MIMEText(plain, "plain", "utf-8"))

    if inline_images:
        # Wrap HTML + image parts in multipart/related so cid: URIs resolve.
        related = MIMEMultipart("related")
        related.attach(MIMEText(html, "html", "utf-8"))
        for cid, source in inline_images.items():
            # Accept either a path to a full-size image or pre-rendered bytes
            # (used for shrunk thumbnails in the weekly email).
            if isinstance(source, (bytes, bytearray)):
                img = MIMEImage(bytes(source))
                filename = f"{cid}.jpg"
            else:
                if not os.path.exists(source):
                    continue
                with open(source, "rb") as f:
                    img = MIMEImage(f.read())
                filename = os.path.basename(source)
            img.add_header("Content-ID", f"<{cid}>")
            img.add_header("Content-Disposition", "inline", filename=filename)
            related.attach(img)
        msg.attach(related)
    else:
        msg.attach(MIMEText(html, "html", "utf-8"))
    try:
        with smtplib.SMTP_SSL("smtp.gmail.com", 465) as s:
            s.login(EMAIL_FROM, password)
            s.sendmail(EMAIL_FROM, EMAIL_TO, msg.as_string())
        print(f"Email sent to {', '.join(EMAIL_TO)}: {subject}")
        return True
    except Exception as e:
        print(f"Email ERROR: {e}", file=sys.stderr)
        return False


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--daily", action="store_true", help="Today's dinner")
    g.add_argument("--weekly", action="store_true", help="Weekly menu + grocery list")
    ap.add_argument("--dry-run", action="store_true", help="Print instead of sending")
    ap.add_argument("--date", help="Override today for testing (YYYY-MM-DD)")
    args = ap.parse_args()

    today = date.fromisoformat(args.date) if args.date else date.today()
    this_monday = iso_monday_for(today)

    if args.daily:
        # Daily emails draw from the menu announced last Sunday — the ISO week
        # containing today (Mon-Sun).
        menu = pick_week_menu(this_monday)
        match = next((row for row in menu if row[0] == today), None)
        if match is None:
            print("internal error: today not in generated week", file=sys.stderr)
            return 1
        d, meat, veg = match
        subject, plain, html, inline_images = fmt_daily(d, meat, veg, menu)
    else:
        # Weekly Sunday email previews the *next* ISO week, so groceries bought
        # today cover Monday–Sunday starting tomorrow.
        next_monday = this_monday + timedelta(days=7)
        menu = pick_week_menu(next_monday)
        subject, plain, html, inline_images = fmt_weekly(menu)

    if args.dry_run:
        print("=== SUBJECT ===")
        print(subject)
        print("\n=== PLAIN ===")
        print(plain)
        if inline_images:
            print("\n=== INLINE IMAGES ===")
            for cid, path in inline_images.items():
                exists = "✓" if os.path.exists(path) else "✗"
                print(f"  {exists} {cid} -> {path}")
        return 0

    return 0 if send_email(subject, plain, html, inline_images) else 1


if __name__ == "__main__":
    sys.exit(main())
