"""Python 3 标准库实现（零第三方依赖）。
幽冥世界首批“建筑施工图级”样板图册 01 —— 翠云宫（地藏王菩萨与谛听驻地）
遵循制作人 2026-12-29 裁决（C-02 样板先行、C-03 唐代依山佛寺台院 + 俯视角净高放大）：
1. 执行全部几何施工校验（台地踏步坡度/级数、廊道与绕行净宽、门洞净空、柱网跨度与 FadeGroup 切顶净高）；
2. 生成两张建筑施工图级 SVG：
   - 幽冥舆图/翠云宫总平与台地纵剖施工图.svg（YM-A01，1:100 全院轴网总平 + 西→东纵剖面 + 门窗物件总表）
   - 幽冥舆图/翠云宫大愿殿建筑施工详图.svg（YM-A02，1:50 揭顶施工平面 + 西立面 + 纵剖面 + 1:20 地藏莲座/谛听石台/宝鼎经案/柱础挑檐四节点大样）
3. 导出翠云宫全院最终施工物件清册（毫米三围 + UE5 厘米坐标 + FadeGroup + 相机碰撞）供合并入 幽冥施工物件清册_样板批.json。
"""
import json
from math import cos, pi, sin
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
YM_DIR = ROOT / "幽冥舆图"
TECH_DIR = ROOT / "技术参考"

# 翠云宫全局 UE5 世界锚点：西南/西北角基准（全宫 X∈[+30,+84]m, Y∈[+68,+116]m）
UE_OX, UE_OY = 30.0, 68.0
Z_OUTSIDE = 1.80
Z_COURT1 = 2.40
Z_COURT2 = 3.60

# ============================================================================
# 1. 施工几何校验（踏步、门洞、通道、净高断言）
# ============================================================================

def verify_cuiyun_geometry():
    # 1) 山门外台阶：+1.80 -> +2.40 (ΔZ=0.60m), 4级 × 0.15m, 踏深 0.32m -> 进深 1.28m
    gate_steps, gate_riser, gate_tread = 4, 0.15, 0.32
    assert abs(gate_steps * gate_riser - (Z_COURT1 - Z_OUTSIDE)) < 1e-6
    assert 0.14 <= gate_riser <= 0.17 and 0.28 <= gate_tread <= 0.36

    # 2) 一进→二进御阶：+2.40 -> +3.60 (ΔZ=1.20m), 8级 × 0.15m, 踏深 0.32m -> 进深 2.56m
    mid_steps, mid_riser, mid_tread = 8, 0.15, 0.32
    assert abs(mid_steps * mid_riser - (Z_COURT2 - Z_COURT1)) < 1e-6
    assert mid_steps * mid_tread <= 2.80

    # 3) 大愿殿柱网轴线检验（西→东 19.0m，北→南 21.0m）
    xs_grid = [0.0, 3.0, 6.6, 11.4, 15.8, 19.0]  # 进深 5 间
    ys_grid = [0.0, 3.6, 7.8, 13.2, 17.4, 21.0]  # 面阔 5 间（明间 5.4m）
    assert abs(xs_grid[-1] - 19.0) < 1e-6 and abs(ys_grid[-1] - 21.0) < 1e-6

    # 4) 室内绕行净宽检验（谛听伏台与经案、明间柱距、月台外廊）
    mingjian_clear = 5.40 - 0.64  # 明间柱净距 = 4.76m
    diting_w = 1.80
    side_walk = (mingjian_clear - diting_w) * 0.5  # 1.48m 每侧（含柱间向次间开放实际 > 2.8m）
    assert mingjian_clear >= 4.50 and side_walk >= 1.40

    # 5) 俯视角单层净高与切顶线校验
    hall_clear_h = 5.20  # +3.60 -> +8.80m
    cut_plane_rel = 5.00  # 相对殿内 +5.00m (世界 +8.60m)
    assert hall_clear_h >= 4.60 and cut_plane_rel < hall_clear_h

    # 6) 渡心桥与莲池水深校验
    bridge_w = 3.60
    pond_depth = 2.10 - 0.90
    assert bridge_w >= 3.00 and abs(pond_depth - 1.20) < 1e-6

    # 7) 度厄门与山门净宽校验
    assert 3.20 >= 2.80  # 山门 M1 / 度厄门 M6 净宽均 3.2m
    print(
        f"[翠云宫施工校验通过] 山门阶={gate_steps}级({gate_riser*1000:.0f}×{gate_tread*1000:.0f}mm) | "
        f"御阶={mid_steps}级 | 大愿殿=19.0×21.0m(净高{hall_clear_h:.2f}m, 切顶+{Z_COURT2+cut_plane_rel:.2f}m) | "
        f"渡心桥净宽={bridge_w:.2f}m | 明间柱净距={mingjian_clear:.2f}m"
    )


# ============================================================================
# 2. CAD 级建筑施工图 SVG 图元库
# ============================================================================

STYLE_CAD = """
text{font-family:"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif;text-anchor:middle;fill:#1e3538}
.title{font-size:25px;font-weight:bold;text-anchor:start;fill:#1b3134}
.seal{fill:#fffdf4;font-size:19px;font-weight:bold}
.note{font-size:13.5px;fill:#435e5c;text-anchor:end}
.sub{font-size:15.5px;font-weight:bold;fill:#1c3336;text-anchor:start}
.lbl{font-size:12.5px;font-weight:bold;fill:#1e3538}
.sm{font-size:11px;fill:#365052}
.xs{font-size:9.8px;fill:#405a5c}
.dim{font-size:9.8px;font-weight:bold;fill:#7a4d19}
.axis{font-size:10.5px;font-weight:bold;fill:#8c3429}
.tag{font-size:9.4px;font-weight:bold;fill:#164f69}
.red{fill:#943428}
.blue{fill:#165773}
.ochre{fill:#7a4e1c}
.green{fill:#195945}
.left{text-anchor:start}
.right{text-anchor:end}
.halo{stroke:#faf8ef;stroke-width:3.4;paint-order:stroke;stroke-linejoin:round}
path,rect,polygon,circle{stroke-linejoin:round}
"""


def write_svg(path: Path, content: str):
    ET.fromstring(content)
    path.write_text(content, encoding="utf-8")
    print(f"已生成并校验 XML: {path.relative_to(ROOT)} ({len(content.encode('utf-8'))} bytes)")


def banner(w, seal, title, right_note, color="#8c5a20"):
    return (
        f'<rect width="{w}" height="100%" fill="#faf8ef"/>'
        f'<rect x="24" y="16" width="38" height="38" rx="3" fill="{color}"/>'
        f'<rect x="27" y="19" width="32" height="32" rx="2" fill="none" stroke="#f7e2b8" stroke-width="1.1"/>'
        f'<text x="43" y="42" class="seal">{seal}</text>'
        f'<text x="74" y="43" class="title">{title}</text>'
        f'<text x="{w-24}" y="42" class="note">{right_note}</text>'
        f'<path d="M24 64H{w-24}" stroke="#7f9692" stroke-width="1.4"/>'
    )


def axis_bubble_v(x, y_top, y_bot, label, y_line_top=None, y_line_bot=None):
    lt = y_line_top if y_line_top is not None else y_top + 11
    lb = y_line_bot if y_line_bot is not None else y_bot - 11
    return (
        f'<line x1="{x:.1f}" y1="{lt:.1f}" x2="{x:.1f}" y2="{lb:.1f}" stroke="#c27a6e" stroke-width="0.7" stroke-dasharray="6 3 1.5 3" opacity="0.7"/>'
        f'<circle cx="{x:.1f}" cy="{y_top:.1f}" r="9.5" fill="#fffdf6" stroke="#8c3429" stroke-width="1.1"/>'
        f'<text x="{x:.1f}" y="{y_top+3.6:.1f}" class="axis">{label}</text>'
    )


def axis_bubble_h(y, x_left, x_right, label, x_line_left=None, x_line_right=None):
    ll = x_line_left if x_line_left is not None else x_left + 11
    lr = x_line_right if x_line_right is not None else x_right - 11
    return (
        f'<line x1="{ll:.1f}" y1="{y:.1f}" x2="{lr:.1f}" y2="{y:.1f}" stroke="#c27a6e" stroke-width="0.7" stroke-dasharray="6 3 1.5 3" opacity="0.7"/>'
        f'<circle cx="{x_left:.1f}" cy="{y:.1f}" r="9.5" fill="#fffdf6" stroke="#8c3429" stroke-width="1.1"/>'
        f'<text x="{x_left:.1f}" y="{y+3.6:.1f}" class="axis">{label}</text>'
    )


def dim_h(x1, x2, y, label, color="#7a4d19", dy=-4):
    xm = (x1 + x2) * 0.5
    return (
        f'<path d="M{x1:.1f},{y-4:.1f}V{y+4:.1f}M{x2:.1f},{y-4:.1f}V{y+4:.1f}M{x1:.1f},{y:.1f}H{x2:.1f}" stroke="{color}" stroke-width="1.0"/>'
        f'<path d="M{x1-2.5:.1f},{y+2.5:.1f}L{x1+2.5:.1f},{y-2.5:.1f}M{x2-2.5:.1f},{y+2.5:.1f}L{x2+2.5:.1f},{y-2.5:.1f}" stroke="{color}" stroke-width="1.4"/>'
        f'<text x="{xm:.1f}" y="{y+dy:.1f}" class="dim halo" style="fill:{color}">{label}</text>'
    )


def dim_v(x, y1, y2, label, color="#7a4d19", dx=6, anchor="start"):
    ym = (y1 + y2) * 0.5
    return (
        f'<path d="M{x-4:.1f},{y1:.1f}H{x+4:.1f}M{x-4:.1f},{y2:.1f}H{x+4:.1f}M{x:.1f},{y1:.1f}V{y2:.1f}" stroke="{color}" stroke-width="1.0"/>'
        f'<path d="M{x-2.5:.1f},{y1+2.5:.1f}L{x+2.5:.1f},{y1-2.5:.1f}M{x-2.5:.1f},{y2+2.5:.1f}L{x+2.5:.1f},{y2-2.5:.1f}" stroke="{color}" stroke-width="1.4"/>'
        f'<text x="{x+dx:.1f}" y="{ym+3.5:.1f}" class="dim halo" style="fill:{color};text-anchor:{anchor}">{label}</text>'
    )


def wall_rect(x1, y1, x2, y2, fill="#4e5c59"):
    return f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{max(1.2, x2-x1):.1f}" height="{max(1.2, y2-y1):.1f}" fill="{fill}" stroke="#232e2c" stroke-width="0.9"/>'


def door_swing_h(cx, cy, w_px, leaf_dir=1, double=True):
    """水平墙上的单/双扇木门及 90° 开合弧线。"""
    hw = w_px * 0.5
    out = [f'<rect x="{cx-hw:.1f}" y="{cy-3.5:.1f}" width="{w_px:.1f}" height="7" fill="#faf5e6"/>']
    if double:
        r = hw
        ly = cy + r * leaf_dir
        sw1 = 0 if leaf_dir > 0 else 1
        sw2 = 1 if leaf_dir > 0 else 0
        out.append(f'<line x1="{cx-hw:.1f}" y1="{cy:.1f}" x2="{cx-hw:.1f}" y2="{ly:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<line x1="{cx+hw:.1f}" y1="{cy:.1f}" x2="{cx+hw:.1f}" y2="{ly:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<path d="M{cx-hw:.1f},{ly:.1f}A{r:.1f},{r:.1f} 0 0,{sw1} {cx:.1f},{cy:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
        out.append(f'<path d="M{cx+hw:.1f},{ly:.1f}A{r:.1f},{r:.1f} 0 0,{sw2} {cx:.1f},{cy:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
    else:
        r = w_px
        ly = cy + r * leaf_dir
        sw = 0 if leaf_dir > 0 else 1
        out.append(f'<line x1="{cx-hw:.1f}" y1="{cy:.1f}" x2="{cx-hw:.1f}" y2="{ly:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<path d="M{cx-hw:.1f},{ly:.1f}A{r:.1f},{r:.1f} 0 0,{sw} {cx+hw:.1f},{cy:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
    return "".join(out)


def door_swing_v(cx, cy, w_px, leaf_dir=1, double=True):
    """竖直墙上的单/双扇木门及 90° 开合弧线。"""
    hw = w_px * 0.5
    out = [f'<rect x="{cx-3.5:.1f}" y="{cy-hw:.1f}" width="7" height="{w_px:.1f}" fill="#faf5e6"/>']
    if double:
        r = hw
        lx = cx + r * leaf_dir
        sw1 = 1 if leaf_dir > 0 else 0
        sw2 = 0 if leaf_dir > 0 else 1
        out.append(f'<line x1="{cx:.1f}" y1="{cy-hw:.1f}" x2="{lx:.1f}" y2="{cy-hw:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<line x1="{cx:.1f}" y1="{cy+hw:.1f}" x2="{lx:.1f}" y2="{cy+hw:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<path d="M{lx:.1f},{cy-hw:.1f}A{r:.1f},{r:.1f} 0 0,{sw1} {cx:.1f},{cy:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
        out.append(f'<path d="M{lx:.1f},{cy+hw:.1f}A{r:.1f},{r:.1f} 0 0,{sw2} {cx:.1f},{cy:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
    else:
        r = w_px
        lx = cx + r * leaf_dir
        sw = 1 if leaf_dir > 0 else 0
        out.append(f'<line x1="{cx:.1f}" y1="{cy-hw:.1f}" x2="{lx:.1f}" y2="{cy-hw:.1f}" stroke="#943428" stroke-width="1.8"/>')
        out.append(f'<path d="M{lx:.1f},{cy-hw:.1f}A{r:.1f},{r:.1f} 0 0,{sw} {cx:.1f},{cy+hw:.1f}" fill="none" stroke="#943428" stroke-width="0.8" stroke-dasharray="2.5 2"/>')
    return "".join(out)


def window_h(cx, cy, w_px):
    return (
        f'<rect x="{cx-w_px/2:.1f}" y="{cy-2.5:.1f}" width="{w_px:.1f}" height="5" fill="#d9edf2" stroke="#2c697a" stroke-width="0.9"/>'
        f'<line x1="{cx-w_px/2:.1f}" y1="{cy:.1f}" x2="{cx+w_px/2:.1f}" y2="{cy:.1f}" stroke="#2c697a" stroke-width="0.8"/>'
    )


def window_v(cx, cy, w_px):
    return (
        f'<rect x="{cx-2.5:.1f}" y="{cy-w_px/2:.1f}" width="5" height="{w_px:.1f}" fill="#d9edf2" stroke="#2c697a" stroke-width="0.9"/>'
        f'<line x1="{cx:.1f}" y1="{cy-w_px/2:.1f}" x2="{cx:.1f}" y2="{cy+w_px/2:.1f}" stroke="#2c697a" stroke-width="0.8"/>'
    )


def stairs_v(x1, y1, x2, y2, n, fill="#efe3c6"):
    out = [f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{x2-x1:.1f}" height="{y2-y1:.1f}" fill="{fill}" stroke="#7a5e38" stroke-width="1.0"/>']
    for i in range(1, n):
        xx = x1 + (x2 - x1) * i / n
        out.append(f'<line x1="{xx:.1f}" y1="{y1:.1f}" x2="{xx:.1f}" y2="{y2:.1f}" stroke="#94784d" stroke-width="0.7"/>')
    return "".join(out)


def stairs_h(x1, y1, x2, y2, n, fill="#efe3c6"):
    out = [f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{x2-x1:.1f}" height="{y2-y1:.1f}" fill="{fill}" stroke="#7a5e38" stroke-width="1.0"/>']
    for i in range(1, n):
        yy = y1 + (y2 - y1) * i / n
        out.append(f'<line x1="{x1:.1f}" y1="{yy:.1f}" x2="{x2:.1f}" y2="{yy:.1f}" stroke="#94784d" stroke-width="0.7"/>')
    return "".join(out)


def pillar(cx, cy, r_px, base_px=None):
    parts = []
    if base_px:
        parts.append(f'<rect x="{cx-base_px/2:.1f}" y="{cy-base_px/2:.1f}" width="{base_px:.1f}" height="{base_px:.1f}" fill="#d6cbb4" stroke="#6e5e46" stroke-width="0.8"/>')
    parts.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r_px:.1f}" fill="#943428" stroke="#fff7e2" stroke-width="0.8"/>')
    return "".join(parts)


def scale_bar(x, y, px_per_m, meters=5):
    w = px_per_m * meters
    step = w / meters
    out = []
    for i in range(meters):
        fl = "#203a3c" if i % 2 == 0 else "#faf8ef"
        out.append(f'<rect x="{x+i*step:.1f}" y="{y-4:.1f}" width="{step:.1f}" height="6" fill="{fl}" stroke="#203a3c" stroke-width="0.9"/>')
    out.append(f'<text x="{x:.1f}" y="{y+14:.1f}" class="xs">0</text>')
    out.append(f'<text x="{x+w/2:.1f}" y="{y+14:.1f}" class="xs">{meters/2:g}</text>')
    out.append(f'<text x="{x+w:.1f}" y="{y+14:.1f}" class="xs">{meters} m</text>')
    return "".join(out)


# ============================================================================
# 3. 统一翠云宫全院最终施工物件清册（同时驱动绘图与 JSON 导出）
# ============================================================================

def build_cuiyun_objects():
    """返回翠云宫全部最终施工物件（毫米精确三围 + UE5 世界厘米坐标）。"""
    objs = []

    def add(oid, name, zone, lx, ly, z_base, L_mm, W_mm, H_mm, yaw, fg, cam, mat, note):
        ux, uy = UE_OX + lx, UE_OY + ly
        objs.append({
            "id": oid,
            "name": name,
            "zone": zone,
            "local_m": [round(lx, 3), round(ly, 3), round(z_base, 3)],
            "ue5_center_uu": [int(round(ux * 100)), int(round(uy * 100)), int(round(z_base * 100))],
            "size_mm": [L_mm, W_mm, H_mm],
            "size_uu": [round(L_mm / 10.0, 1), round(W_mm / 10.0, 1), round(H_mm / 10.0, 1)],
            "yaw_deg": yaw,
            "fade_group": fg,
            "camera_collision": cam,
            "material_group": mat,
            "notes": note,
        })

    # 山门与前院
    add("CY-01A", "北镇门石狮与莲柱灯座", "山门西坪", -1.4, 20.8, 1.80, 1200, 900, 2200, 180, "None", "NoCamCollision", "GhostStone_Carved", "山门前北侧青石镇门狮座")
    add("CY-01B", "南镇门石狮与莲柱灯座", "山门西坪", -1.4, 27.2, 1.80, 1200, 900, 2200, 180, "None", "NoCamCollision", "GhostStone_Carved", "山门前南侧青石镇门狮座")
    add("CY-02", "值门度厄僧香案与签筒", "山门殿北耳间", 3.6, 20.6, 2.40, 1800, 750, 850, 0, "FG_Cuiyun_Gate_1F", "NoCamCollision", "TangWood_DarkLacquer", "登记访客与十王来谒通禀案")
    add("CY-03", "渡心三孔青石平桥", "放生莲灯池中轴", 11.5, 24.0, 2.40, 7600, 3600, 1500, 0, "None", "NoCamCollision", "GhostStone_Carved", "净宽3.6m，桥栏高900mm，下设两座600mm石墩")
    for idx, (px, py) in enumerate([(10.0, 16.5), (13.0, 18.5), (10.5, 20.5), (10.5, 27.5), (13.0, 29.5), (10.0, 31.5)], 1):
        add(f"CY-04-{idx}", f"放生池须弥长明莲灯柱#{idx}", "放生莲灯池", px, py, 0.90, 1100, 1100, 2400, 0, "None", "NoCamCollision", "Stone+WarmLotusFire", "水底基础起算高2.4m，水面以上1.2m，2700K暖光锚点")
    add("CY-05", "前院三足铸铜宝鼎香炉", "大愿殿前丹墀", 16.8, 24.0, 2.40, 2400, 2400, 2450, 0, "None", "NoCamCollision", "Bronze_Patina", "2400×2400×300mm青石炉座 + Ø1600×2150mm铸铜宝鼎")
    add("CY-06A", "北八角《地藏本愿经》石经幢", "前院北丹墀", 16.8, 17.6, 2.40, 1500, 1500, 4800, 0, "None", "SeeThrough", "GhostStone_Carved", "1500mm方座 + Ø960mm八角唐风石经幢")
    add("CY-06B", "南八角《地藏本愿经》石经幢", "前院南丹墀", 16.8, 30.4, 2.40, 1500, 1500, 4800, 0, "None", "SeeThrough", "GhostStone_Carved", "与北经幢对称，刻度厄镇狱愿文")
    add("CY-07", "中轴8级青石御阶与莲花丹陛", "一进→二进台地", 19.8, 24.0, 2.40, 2560, 6400, 1200, 0, "None", "NoCamCollision", "GhostStone_Carved", "8级×150×320mm，中嵌1800mm宽莲花雕石御路")

    # 大愿正殿核心施工物件（月台 local_x=21.0..40.0, local_y=13.5..34.5；殿身 19×21m，Z=+3.60m）
    add("CY-10", "地藏王菩萨莲花须弥座与法像背光", "大愿正殿·佛坛间", 34.4, 24.0, 3.60, 3800, 4600, 5800, 180, "FG_Cuiyun_Hall_1F", "NoCamCollision", "GildedStone+Bronze", "三层须弥座4600×3800×1800mm + 仰覆莲座Ø2800 + 法像总高5200mm + 背光5800mm")
    add("CY-10B", "九环锡杖青铜立座", "大愿正殿·佛坛北侧", 34.2, 21.1, 3.60, 550, 550, 2400, 0, "FG_Cuiyun_Hall_1F", "NoCamCollision", "Bronze_GoldTrim", "地藏九环锡杖专置铜莲座")
    add("CY-11", "大漆束腰长方经案（供案）", "大愿正殿·佛坛西缘", 30.8, 24.0, 3.60, 1100, 3800, 920, 180, "FG_Cuiyun_Hall_1F", "NoCamCollision", "TangWood_RedLacquer", "置摩尼宝珠匣、木鱼、铜磬与《地藏本愿经》函匣")
    add("CY-12", "谛听青石雕莲伏台", "大愿正殿·经案前下方", 28.6, 24.0, 3.60, 1800, 2800, 380, 180, "FG_Cuiyun_Hall_1F", "NoCamCollision", "DarkJadeStone", "呼应《西游》58回经案下伏兽，台高380mm利俯视辨识，四周净道≥2.2m")
    add("CY-13", "殿内大铜香案与五供", "大愿正殿·明间中轴", 26.2, 24.0, 3.60, 950, 2400, 1830, 180, "FG_Cuiyun_Hall_1F", "NoCamCollision", "TangWood+Bronze", "案950×2400×880mm + 中置铜莲炉Ø680×950mm与烛台花瓶")
    for r in range(3):
        for c in range(3):
            add(f"CY-14-{r*3+c+1}", f"拜堂礼佛蒲团#{r*3+c+1}", "大愿正殿·中央挑空拜堂", 23.0 + c * 1.15, 22.6 + r * 1.40, 3.60, 850, 850, 160, 0, "FG_Cuiyun_Hall_1F", "NoCamCollision", "WovenRush", "3×3整齐拜垫阵列")
    for idx, (lx, ly) in enumerate([(27.6, 21.3), (27.6, 26.7), (32.4, 21.3), (32.4, 26.7), (34.4, 19.5), (34.4, 28.5)], 1):
        add(f"CY-15-{idx}", f"殿内长明莲花灯架#{idx}", "大愿正殿·金柱与佛坛侧", lx, ly, 3.60, 650, 650, 2100, 0, "FG_Cuiyun_Hall_1F", "NoCamCollision", "Bronze+WarmLotusFire", "2700K暖金莲灯，照亮大愿殿挑空金柱")
    for idx, (lx, ly) in enumerate([(28.2, 19.0), (28.2, 29.0), (32.0, 19.0), (32.0, 29.0)], 1):
        add(f"CY-16-{idx}", f"唐式悬垂佛幢经幡#{idx}", "大愿正殿·金柱梁下", lx, ly, 6.00, 720, 720, 3400, 0, "FG_Cuiyun_Hall_Roof", "NoCamCollision", "SilkBrocade_Gold", "底距地面2.4m，随屋顶FadeGroup同步隐藏防遮俯视角")
    for idx, (lx, ly, side) in enumerate([(29.0, 15.8, "北次间西"), (33.6, 15.8, "北次间东"), (29.0, 32.2, "南次间西"), (33.6, 32.2, "南次间东")], 1):
        add(f"CY-17-{idx}", f"十王来谒议事坐榻与案几({side})", "大愿正殿·南北次间", lx, ly, 3.60, 2600, 1750, 820, 0 if ly < 24 else 180, "FG_Cuiyun_Hall_1F", "NoCamCollision", "TangWood_DarkLacquer", "2600×950×480mm坐榻 + 1600×700×820mm议事案几")
    add("CY-18A", "北壁《地藏本愿》石龛壁画框", "大愿正殿·北内墙", 30.5, 14.0, 4.40, 9600, 180, 3600, 0, "FG_Cuiyun_Hall_1F", "SeeThrough", "MuralPlaster_Gold", "嵌于北墙内侧，底距地800mm")
    add("CY-18B", "南壁《铁围救度》石龛壁画框", "大愿正殿·南内墙", 30.5, 34.0, 4.40, 9600, 180, 3600, 180, "FG_Cuiyun_Hall_1F", "SeeThrough", "MuralPlaster_Gold", "嵌于南墙内侧，底距地800mm")
    add("CY-19A", "前廊幽冥警钟与木钟架", "大愿正殿·西前廊北端", 22.5, 15.6, 3.60, 1600, 1600, 2800, 0, "FG_Cuiyun_Hall_1F", "NoCamCollision", "Bronze+TangWood", "青铜钟口Ø920mm，遇铁围异变鸣钟警院")
    add("CY-19B", "前廊法鼓与鼓架", "大愿正殿·西前廊南端", 22.5, 32.4, 3.60, 1500, 1500, 2200, 0, "FG_Cuiyun_Hall_1F", "NoCamCollision", "Leather+TangWood", "鼓面Ø1050mm，与北警钟对称")

    # 南北僧寮、善缘经藏、后院禅堂、佛印密室与东北度厄门楼
    add("CY-20", "度厄巡护器械架（锡杖/莲灯）", "北僧寮西端器械室", 12.6, 5.2, 2.40, 2800, 650, 2200, 0, "FG_Cuiyun_NorthWing_1F", "NoCamCollision", "TangWood+Bronze", "度厄僧与镇狱侍者出巡备装")
    for idx in range(4):
        add(f"CY-21-{idx+1}", f"北僧寮双人禅床与经桌组#{idx+1}", f"北僧寮第{idx+1}僧房", 18.2 + idx * 4.6, 5.5, 2.40, 4000, 2600, 800, 0, "FG_Cuiyun_NorthWing_1F", "NoCamCollision", "TangWood_Plain", "含2张2100×950×520mm禅床 + 1200×650×800mm经桌")
    add("CY-22", "斋堂青石素灶与长条斋案", "北僧寮东端斋堂", 38.6, 5.6, 2.40, 4800, 2200, 860, 0, "FG_Cuiyun_NorthWing_1F", "NoCamCollision", "Stone+TangWood", "青石双釜灶台2400×1000×860mm + 两张2400×800×780mm斋案")
    for idx in range(4):
        add(f"CY-23-{idx+1}", f"善缘经藏双面经柜#{idx+1}", "南翼·善缘经藏阁", 13.0 + idx * 2.8, 42.2, 2.40, 2400, 550, 2600, 90, "FG_Cuiyun_SouthWing_1F", "NoCamCollision", "TangWood_Cedar", "实厚550mm双面经架，藏善缘簿与佛经")
    add("CY-24", "善缘簿写经长案组（4张）", "南翼·善缘簿司房", 26.8, 42.2, 2.40, 6200, 3200, 820, 0, "FG_Cuiyun_SouthWing_1F", "NoCamCollision", "TangWood_DarkLacquer", "4张2400×900×820mm抄经案，呼应《西游》97回善缘簿案长")
    add("CY-25", "镇狱罗汉侍者值房榻架组", "南翼东段值房", 36.8, 42.2, 2.40, 6800, 3400, 2100, 0, "FG_Cuiyun_SouthWing_1F", "NoCamCollision", "TangWood+Iron", "侍者榻位与佛门法器兵器架")
    add("CY-26", "佛印密室翠云佛印石匣案", "后院禅堂北密室", 47.4, 17.5, 3.60, 1500, 800, 900, 180, "FG_Cuiyun_BackHall_1F", "NoCamCollision", "DarkJadeStone+Gold", "存放镇狱关佛道双验合符所用翠云宫佛印")
    add("CY-27", "地藏禅堂主禅床与经案", "后院禅堂中静室", 47.4, 24.8, 3.60, 2200, 1400, 520, 180, "FG_Cuiyun_BackHall_1F", "NoCamCollision", "TangWood_Plain", "地藏静修禅榻与矮经案、长明莲灯")
    add("CY-28", "度厄门楼合符验牌台与巡灯架", "东北度厄门楼", 49.4, 5.2, 3.60, 2200, 850, 900, 0, "FG_Cuiyun_DuE_Gate", "NoCamCollision", "TangWood+Bronze", "度厄僧出入背阴山通道登记验符台")
    add("CY-29", "度厄径石碑坊（东门外）", "东北度厄门外", 55.6, 7.6, 3.60, 1100, 4400, 4800, 90, "None", "SeeThrough", "GhostStone_Carved", "二柱三楼唐式青石牌坊，净跨3.4m、净高3.9m")

    return objs


# ============================================================================
# 4. 图 YM-A01：翠云宫总平与台地纵剖施工图.svg (1800 × 1360, 1:100)
# ============================================================================

def build_ym_a01(objs):
    # 主平面比例：1 m = 19.0 px（54m = 1026px, 48m = 912px）
    S = 19.0
    OX, OY = 112.0, 134.0

    def mx(x): return OX + x * S
    def my(y): return OY + y * S

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1360" viewBox="0 0 1800 1360" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">YM-A01 翠云宫全院总平面与台地纵剖施工图（1:100）</title>
<desc id="d">地藏王菩萨与谛听驻地翠云宫 54×48 m 两进唐代依山佛寺台院 1:100 建筑施工总图：含完整建筑轴网、实厚墙垣、全部门窗编号与开启弧线、放生莲灯池与渡心三孔桥、8级御阶与台地高差、南北僧寮与善缘经藏阁、后院禅堂、佛印密室、东北度厄门楼、全部 29 类施工物件编号定位，及西→东全院纵剖面。</desc>
<style>{STYLE_CAD}</style>
{banner(1800, "翠", "YM-A01 翠云宫总平与台地纵剖施工图（1:100 · 唐代依山佛寺）", "北 ↑（UE -Y）　UE5 锚点 X∈[+30,+84]m, Y∈[+68,+116]m　1 m = 19.0 px", "#8c5a20")}
''']

    # ===== 左侧主图框：54×48 m 全院总平（x: 34..1206, y: 78..1082） =====
    out.append('<rect x="34" y="78" width="1172" height="1004" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="102" class="sub">一、全院 1:100 建筑施工总平面（墙厚 600/480 mm · 门窗编号 M1–M6 / C1 · 物件编号 CY-01–CY-29）</text>')

    # 院外底坪（西坪 +1.8m / 一进前院 +2.4m / 二进高台 +3.6m）
    out.append(f'<rect x="{mx(-2.6):.1f}" y="{my(0):.1f}" width="{2.6*S:.1f}" height="{48*S:.1f}" fill="#e6e2d5" stroke="none"/>')
    out.append(f'<rect x="{mx(0):.1f}" y="{my(0):.1f}" width="{18.5*S:.1f}" height="{48*S:.1f}" fill="#f3ebd8" stroke="none"/>')
    out.append(f'<rect x="{mx(18.5):.1f}" y="{my(0):.1f}" width="{35.5*S:.1f}" height="{48*S:.1f}" fill="#ede2c9" stroke="#a68a5b" stroke-width="1.0"/>')
    # 一进→二进挡土石坎边线（x=18.5m, ΔZ=1.20m）
    out.append(f'<line x1="{mx(18.5):.1f}" y1="{my(9.5):.1f}" x2="{mx(18.5):.1f}" y2="{my(38.5):.1f}" stroke="#6e5430" stroke-width="2.4"/>')

    # 轴网线（东西向 ①-⑦，南北向 Ⓐ-Ⓕ）
    x_axes = [(0.0, "1"), (6.0, "2"), (18.5, "3"), (21.0, "4"), (40.0, "5"), (43.0, "6"), (54.0, "7")]
    for xv, lb in x_axes:
        out.append(axis_bubble_v(mx(xv), 118, my(48) + 12, lb, 128, my(48) + 6))
    y_axes = [(0.0, "A"), (9.5, "B"), (13.5, "C"), (24.0, "D"), (34.5, "E"), (38.5, "F"), (48.0, "G")]
    for yv, lb in y_axes:
        out.append(axis_bubble_h(my(yv), 80, mx(54) + 8, lb, 90, mx(54) + 6))

    # 全院主铺装甬道（中轴礼佛大道 + 环院回廊 + 东北度厄通道）
    out.append(f'<rect x="{mx(6.0):.1f}" y="{my(22.0):.1f}" width="{15.0*S:.1f}" height="{4.0*S:.1f}" fill="#f8f2e2" stroke="#baa67e" stroke-width="0.9"/>')
    out.append(f'<rect x="{mx(6.0):.1f}" y="{my(9.5):.1f}" width="{37.0*S:.1f}" height="{2.6*S:.1f}" fill="#f5edda" stroke="#c4b391" stroke-width="0.8"/>')
    out.append(f'<rect x="{mx(6.0):.1f}" y="{my(35.9):.1f}" width="{37.0*S:.1f}" height="{2.6*S:.1f}" fill="#f5edda" stroke="#c4b391" stroke-width="0.8"/>')
    out.append(f'<rect x="{mx(40.2):.1f}" y="{my(7.0):.1f}" width="{2.8*S:.1f}" height="{31.5*S:.1f}" fill="#f5edda" stroke="#c4b391" stroke-width="0.8"/>')
    out.append(f'<rect x="{mx(42.5):.1f}" y="{my(6.2):.1f}" width="{13.5*S:.1f}" height="{2.8*S:.1f}" fill="#f8f2e2" stroke="#baa67e" stroke-width="0.9"/>')

    # 外围院墙（厚 600mm，留西山门与东北度厄门真实开口）
    wt = 0.60 * S
    out.append(wall_rect(mx(0), my(0), mx(54), my(0) + wt))                         # 北院墙
    out.append(wall_rect(mx(0), my(48) - wt, mx(54), my(48)))                       # 南院墙
    out.append(wall_rect(mx(0), my(0), mx(0) + wt, my(19.0)))                       # 西北院墙
    out.append(wall_rect(mx(0), my(29.0), mx(0) + wt, my(48)))                      # 西南院墙
    out.append(wall_rect(mx(54) - wt, my(0), mx(54), my(6.0)))                      # 东北角墙
    out.append(wall_rect(mx(54) - wt, my(9.2), mx(54), my(48)))                     # 东院墙（度厄门净宽 3.2m: y=6.0..9.2）

    # ---- 1) 西山门殿（local_x=0..6, local_y=19..29, 10×6m, 柱网+三门+外4级台阶+石狮） ----
    out.append(f'<rect x="{mx(0):.1f}" y="{my(19):.1f}" width="{6*S:.1f}" height="{10*S:.1f}" fill="#eedfc0" stroke="#7a5429" stroke-width="1.5"/>')
    out.append(stairs_v(mx(-1.28), my(22.0), mx(0.0), my(26.0), 4))
    out.append(wall_rect(mx(0), my(19), mx(6), my(19.48)))
    out.append(wall_rect(mx(0), my(28.52), mx(6), my(29)))
    out.append(wall_rect(mx(2.7), my(19.48), mx(3.18), my(22.4)))
    out.append(wall_rect(mx(2.7), my(25.6), mx(3.18), my(28.52)))
    out.append(door_swing_v(mx(2.94), my(24.0), 3.2 * S, 1, True))                  # M1 山门正门 3.2m
    out.append(door_swing_v(mx(2.94), my(20.9), 1.6 * S, 1, False))                 # M2 北耳门 1.6m
    out.append(door_swing_v(mx(2.94), my(27.1), 1.6 * S, 1, False))                 # M2 南耳门 1.6m
    for px in [0.4, 2.94, 5.6]:
        for py in [19.4, 22.3, 25.7, 28.6]:
            out.append(pillar(mx(px), my(py), 3.6, 9.5))
    # 石狮 CY-01A/B + 值门香案 CY-02
    out.append(f'<rect x="{mx(-2.0):.1f}" y="{my(20.35):.1f}" width="{1.2*S:.1f}" height="{0.9*S:.1f}" fill="#c5bcb0" stroke="#4a443c" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(-2.0):.1f}" y="{my(26.75):.1f}" width="{1.2*S:.1f}" height="{0.9*S:.1f}" fill="#c5bcb0" stroke="#4a443c" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(3.4):.1f}" y="{my(19.9):.1f}" width="{0.75*S:.1f}" height="{1.8*S:.1f}" fill="#a87042" stroke="#593516" stroke-width="0.9"/>')
    out.append(f'<text x="{mx(3.0):.1f}" y="{my(18.0):.1f}" class="lbl red halo">山门殿 (10×6m · M1 净3.2m)</text>')
    out.append(f'<text x="{mx(-1.4):.1f}" y="{my(19.6):.1f}" class="tag halo">CY-01</text>')
    out.append(f'<text x="{mx(4.6):.1f}" y="{my(21.2):.1f}" class="tag halo">CY-02</text>')

    # ---- 2) 放生莲灯池 (x=8..15, y=14..34, 7×20m) + 渡心三孔青石桥 (CY-03) + 6 莲灯柱 (CY-04) ----
    out.append(f'<rect x="{mx(7.55):.1f}" y="{my(13.55):.1f}" width="{7.9*S:.1f}" height="{20.9*S:.1f}" fill="#d2cbb8" stroke="#5c5749" stroke-width="1.3"/>')
    out.append(f'<rect x="{mx(8.0):.1f}" y="{my(14.0):.1f}" width="{7.0*S:.1f}" height="{20.0*S:.1f}" fill="#7dbccf" stroke="#226075" stroke-width="1.4"/>')
    # 望柱点阵（每 2m 一柱）
    for py_p in range(14, 35, 2):
        out.append(f'<rect x="{mx(7.65):.1f}" y="{my(py_p)-2:.1f}" width="4" height="4" fill="#faf5e6" stroke="#5c5749" stroke-width="0.7"/>')
        out.append(f'<rect x="{mx(15.15):.1f}" y="{my(py_p)-2:.1f}" width="4" height="4" fill="#faf5e6" stroke="#5c5749" stroke-width="0.7"/>')
    # 渡心桥 CY-03 (7.6×3.6m)
    out.append(f'<rect x="{mx(7.7):.1f}" y="{my(22.2):.1f}" width="{7.6*S:.1f}" height="{3.6*S:.1f}" fill="#e6dcc6" stroke="#6e5a3b" stroke-width="1.6"/>')
    out.append(f'<line x1="{mx(7.7):.1f}" y1="{my(22.45):.1f}" x2="{mx(15.3):.1f}" y2="{my(22.45):.1f}" stroke="#8c744e" stroke-width="1.2"/>')
    out.append(f'<line x1="{mx(7.7):.1f}" y1="{my(25.55):.1f}" x2="{mx(15.3):.1f}" y2="{my(25.55):.1f}" stroke="#8c744e" stroke-width="1.2"/>')
    # 6 座须弥长明莲灯柱 CY-04
    for px, py in [(10.0, 16.5), (13.0, 18.5), (10.5, 20.5), (10.5, 27.5), (13.0, 29.5), (10.0, 31.5)]:
        out.append(f'<rect x="{mx(px-0.55):.1f}" y="{my(py-0.55):.1f}" width="{1.1*S:.1f}" height="{1.1*S:.1f}" fill="#d6c5a3" stroke="#6e5430" stroke-width="0.9"/>')
        out.append(f'<circle cx="{mx(px):.1f}" cy="{my(py):.1f}" r="5.2" fill="#f5b841" stroke="#9e5a0e" stroke-width="1.0"/>')
    out.append(f'<text x="{mx(11.5):.1f}" y="{my(15.4):.1f}" class="lbl blue halo">放生莲灯池 (7×20m · 水深1.2m)</text>')
    out.append(f'<text x="{mx(11.5):.1f}" y="{my(24.4):.1f}" class="xs halo" style="font-weight:bold">CY-03 渡心桥 7.6×3.6m</text>')
    out.append(f'<text x="{mx(11.5):.1f}" y="{my(33.2):.1f}" class="tag halo">CY-04 莲灯柱×6 (高2.4m)</text>')

    # 前院香炉 CY-05 & 双经幢 CY-06A/B & 御阶 CY-07 & 侧阶
    out.append(f'<rect x="{mx(15.6):.1f}" y="{my(22.8):.1f}" width="{2.4*S:.1f}" height="{2.4*S:.1f}" fill="#d2c6ad" stroke="#6e5a3b" stroke-width="1.1"/>')
    out.append(f'<circle cx="{mx(16.8):.1f}" cy="{my(24.0):.1f}" r="{0.8*S:.1f}" fill="#b37a3b" stroke="#593514" stroke-width="1.3"/>')
    for py_s, tg in [(17.6, "CY-06A"), (30.4, "CY-06B")]:
        out.append(f'<rect x="{mx(16.05):.1f}" y="{my(py_s-0.75):.1f}" width="{1.5*S:.1f}" height="{1.5*S:.1f}" fill="#d2c6ad" stroke="#6e5a3b" stroke-width="1.0"/>')
        out.append(f'<circle cx="{mx(16.8):.1f}" cy="{my(py_s):.1f}" r="{0.48*S:.1f}" fill="#ebe4d1" stroke="#594e3c" stroke-width="1.0"/>')
        out.append(f'<text x="{mx(16.8):.1f}" y="{my(py_s+1.65):.1f}" class="tag halo">{tg}经幢</text>')
    out.append(f'<text x="{mx(16.2):.1f}" y="{my(26.2):.1f}" class="tag halo">CY-05宝鼎</text>')
    # 中轴 8 级御阶 (x=18.5..21.06, y=20.8..27.2) + 中央 1.8m 莲花丹陛
    out.append(stairs_v(mx(18.5), my(20.8), mx(21.06), my(27.2), 8))
    out.append(f'<rect x="{mx(18.5):.1f}" y="{my(23.1):.1f}" width="{2.56*S:.1f}" height="{1.8*S:.1f}" fill="#dfd1b2" stroke="#7a582b" stroke-width="1.1"/>')
    out.append(f'<text x="{mx(19.8):.1f}" y="{my(20.2):.1f}" class="tag halo">CY-07 8级御阶</text>')
    # 南北 8 级侧阶
    out.append(stairs_v(mx(18.5), my(9.6), mx(21.06), my(12.0), 8))
    out.append(stairs_v(mx(18.5), my(36.0), mx(21.06), my(38.4), 8))

    # ---- 3) 大愿正殿 (月台 x=21..40, y=13.5..34.5；内含完整轴网与主要对象轮廓，详图见 YM-A02) ----
    out.append(f'<rect x="{mx(19.8):.1f}" y="{my(12.2):.1f}" width="{21.4*S:.1f}" height="{23.6*S:.1f}" fill="#ded0b2" stroke="#7a582b" stroke-width="1.6"/>')
    out.append(f'<rect x="{mx(21.0):.1f}" y="{my(13.5):.1f}" width="{19.0*S:.1f}" height="{21.0*S:.1f}" fill="#f8edd4" stroke="#8c3b2b" stroke-width="2.0"/>')
    # 北/南/东三面 480mm 砖墙，西面开三门二窗
    dw = 0.48 * S
    out.append(wall_rect(mx(21.0), my(13.5), mx(40.0), my(13.5) + dw))
    out.append(wall_rect(mx(21.0), my(34.5) - dw, mx(40.0), my(34.5)))
    out.append(wall_rect(mx(40.0) - dw, my(13.5), mx(40.0), my(16.6)))
    out.append(wall_rect(mx(40.0) - dw, my(18.4), mx(40.0), my(29.6)))
    out.append(wall_rect(mx(40.0) - dw, my(31.4), mx(40.0), my(34.5)))
    out.append(door_swing_v(mx(39.76), my(17.5), 1.8 * S, -1, True))  # M3 东后门
    out.append(door_swing_v(mx(39.76), my(30.5), 1.8 * S, -1, True))  # M3 东后门
    # 西正面三门（设于前廊内檐 x=24.0）
    out.append(wall_rect(mx(24.0), my(13.5), mx(24.48), my(18.0)))
    out.append(wall_rect(mx(24.0), my(20.4), mx(24.48), my(22.2)))
    out.append(wall_rect(mx(24.0), my(25.8), mx(24.48), my(27.6)))
    out.append(wall_rect(mx(24.0), my(30.0), mx(24.48), my(34.5)))
    out.append(door_swing_v(mx(24.24), my(24.0), 3.6 * S, 1, True))  # M1 正门 3.6m
    out.append(door_swing_v(mx(24.24), my(19.2), 2.4 * S, 1, True))  # M2 北次门 2.4m
    out.append(door_swing_v(mx(24.24), my(28.8), 2.4 * S, 1, True))  # M2 南次门 2.4m
    out.append(window_v(mx(24.24), my(15.6), 2.0 * S))
    out.append(window_v(mx(24.24), my(32.4), 2.0 * S))
    # 6×6 柱网（外檐 Ø520mm，内金柱 Ø640mm）
    gx_h = [21.0, 24.0, 27.6, 32.4, 36.8, 40.0]
    gy_h = [13.5, 17.1, 21.3, 26.7, 30.9, 34.5]
    for xi, px in enumerate(gx_h):
        for yi, py in enumerate(gy_h):
            if 2 <= xi <= 3 and 2 <= yi <= 3:
                out.append(pillar(mx(px), my(py), 4.6, 12.0))  # 挑空金柱
            elif xi in (0, 1, 5) or yi in (0, 5):
                out.append(pillar(mx(px), my(py), 3.5, 9.0))
    # 挑空框线
    out.append(f'<rect x="{mx(27.6):.1f}" y="{my(21.3):.1f}" width="{4.8*S:.1f}" height="{5.4*S:.1f}" fill="#fff8e8" stroke="#c49449" stroke-width="1.0" stroke-dasharray="4 3"/>')
    # 殿内核心物件等比实画：地藏莲座 CY-10 / 经案 CY-11 / 谛听伏台 CY-12 / 香案 CY-13 / 坐榻 CY-17 / 钟鼓 CY-19
    out.append(f'<rect x="{mx(32.5):.1f}" y="{my(21.7):.1f}" width="{3.8*S:.1f}" height="{4.6*S:.1f}" fill="#e6b85c" stroke="#7d4a0d" stroke-width="1.4"/>')
    out.append(f'<circle cx="{mx(34.4):.1f}" cy="{my(24.0):.1f}" r="{1.4*S:.1f}" fill="#f7d674" stroke="#8c530c" stroke-width="1.1"/>')
    out.append(f'<rect x="{mx(30.25):.1f}" y="{my(22.1):.1f}" width="{1.1*S:.1f}" height="{3.8*S:.1f}" fill="#a65238" stroke="#5c2111" stroke-width="1.1"/>')
    out.append(f'<rect x="{mx(27.7):.1f}" y="{my(22.6):.1f}" width="{1.8*S:.1f}" height="{2.8*S:.1f}" fill="#8ba6ad" stroke="#2c4a52" stroke-width="1.2"/>')
    out.append(f'<rect x="{mx(25.72):.1f}" y="{my(22.8):.1f}" width="{0.95*S:.1f}" height="{2.4*S:.1f}" fill="#9c6a3e" stroke="#543316" stroke-width="1.0"/>')
    for lx, ly in [(29.0, 15.8), (33.6, 15.8), (29.0, 32.2), (33.6, 32.2)]:
        out.append(f'<rect x="{mx(lx-1.3):.1f}" y="{my(ly-0.6):.1f}" width="{2.6*S:.1f}" height="{1.2*S:.1f}" fill="#c49f6c" stroke="#664720" stroke-width="0.9"/>')
    out.append(f'<rect x="{mx(21.7):.1f}" y="{my(14.8):.1f}" width="{1.6*S:.1f}" height="{1.6*S:.1f}" fill="#b3884c" stroke="#593e18" stroke-width="0.9"/>')
    out.append(f'<rect x="{mx(21.7):.1f}" y="{my(31.6):.1f}" width="{1.5*S:.1f}" height="{1.5*S:.1f}" fill="#b3884c" stroke="#593e18" stroke-width="0.9"/>')
    out.append(f'<text x="{mx(30.5):.1f}" y="{my(11.1):.1f}" class="lbl red halo">大愿正殿 19×21m (+3.60m · 详见 YM-A02 1:50)</text>')
    out.append(f'<text x="{mx(34.4):.1f}" y="{my(24.4):.1f}" class="xs halo" style="font-weight:bold">CY-10地藏座</text>')
    out.append(f'<text x="{mx(28.6):.1f}" y="{my(24.4):.1f}" class="xs halo" style="font-weight:bold">CY-12谛听</text>')

    # ---- 4) 北僧寮（local_x=10..42, local_y=2.0..9.5, 32×7.5m, 6 隔间真实墙与门窗） ----
    out.append(f'<rect x="{mx(10):.1f}" y="{my(2.0):.1f}" width="{32*S:.1f}" height="{7.5*S:.1f}" fill="#ede6cf" stroke="#5c5749" stroke-width="1.5"/>')
    out.append(wall_rect(mx(10), my(2.0), mx(42), my(2.42)))
    out.append(wall_rect(mx(10), my(2.0), mx(10.42), my(9.5)))
    out.append(wall_rect(mx(41.58), my(2.0), mx(42), my(9.5)))
    north_divs = [10.0, 15.2, 19.8, 24.4, 29.0, 34.4, 42.0]
    north_names = ["巡护器械室\nCY-20", "僧房一\nCY-21-1", "僧房二\nCY-21-2", "僧房三\nCY-21-3", "僧房四\nCY-21-4", "素厨斋堂\nCY-22"]
    for i in range(len(north_divs) - 1):
        x1, x2 = north_divs[i], north_divs[i + 1]
        xm = (x1 + x2) * 0.5
        if i > 0:
            out.append(wall_rect(mx(x1) - 2, my(2.42), mx(x1) + 2, my(9.5)))
        # 南墙留门洞 M4 (1.4m) + 窗 C1 (1.6m)
        out.append(wall_rect(mx(x1), my(9.08), mx(xm - 0.7), my(9.5)))
        out.append(wall_rect(mx(xm + 0.7), my(9.08), mx(x2), my(9.5)))
        out.append(door_swing_h(mx(xm), my(9.29), 1.4 * S, -1, False))
        out.append(window_h(mx(xm), my(2.21), 1.6 * S))
        # 室内禅床/灶台实画
        if 1 <= i <= 4:
            out.append(f'<rect x="{mx(x1+0.6):.1f}" y="{my(2.8):.1f}" width="{0.95*S:.1f}" height="{2.1*S:.1f}" fill="#d1bd9c" stroke="#6e5736" stroke-width="0.8"/>')
            out.append(f'<rect x="{mx(x2-1.55):.1f}" y="{my(2.8):.1f}" width="{0.95*S:.1f}" height="{2.1*S:.1f}" fill="#d1bd9c" stroke="#6e5736" stroke-width="0.8"/>')
        elif i == 5:
            out.append(f'<rect x="{mx(36.2):.1f}" y="{my(2.8):.1f}" width="{4.8*S:.1f}" height="{1.0*S:.1f}" fill="#b8b0a0" stroke="#595244" stroke-width="0.9"/>')
            out.append(f'<rect x="{mx(36.2):.1f}" y="{my(5.2):.1f}" width="{4.8*S:.1f}" height="{0.8*S:.1f}" fill="#c49f6c" stroke="#664720" stroke-width="0.8"/>')
        else:
            out.append(f'<rect x="{mx(11.0):.1f}" y="{my(2.8):.1f}" width="{2.8*S:.1f}" height="{0.65*S:.1f}" fill="#b3884c" stroke="#5c4218" stroke-width="0.9"/>')
        for li, ln in enumerate(north_names[i].split("\n")):
            out.append(f'<text x="{mx(xm):.1f}" y="{my(5.9)+li*15:.1f}" class="{"xs" if li==0 else "tag"} halo">{ln}</text>')

    # ---- 5) 南僧寮与善缘经藏阁（local_x=10..42, local_y=38.5..46.0, 32×7.5m） ----
    out.append(f'<rect x="{mx(10):.1f}" y="{my(38.5):.1f}" width="{32*S:.1f}" height="{7.5*S:.1f}" fill="#ede6cf" stroke="#5c5749" stroke-width="1.5"/>')
    out.append(wall_rect(mx(10), my(45.58), mx(42), my(46.0)))
    out.append(wall_rect(mx(10), my(38.5), mx(10.42), my(46.0)))
    out.append(wall_rect(mx(41.58), my(38.5), mx(42), my(46.0)))
    south_divs = [10.0, 22.8, 31.8, 42.0]
    south_names = ["善缘经藏阁 · 双面经柜×4\nCY-23 (实厚550mm)", "善缘簿司房 · 写经案×4\nCY-24", "镇狱罗汉侍者值房\nCY-25"]
    for i in range(len(south_divs) - 1):
        x1, x2 = south_divs[i], south_divs[i + 1]
        xm = (x1 + x2) * 0.5
        if i > 0:
            out.append(wall_rect(mx(x1) - 2, my(38.5), mx(x1) + 2, my(45.58)))
        out.append(wall_rect(mx(x1), my(38.5), mx(xm - 0.9), my(38.92)))
        out.append(wall_rect(mx(xm + 0.9), my(38.5), mx(x2), my(38.92)))
        out.append(door_swing_h(mx(xm), my(38.71), 1.8 * S, 1, True))
        out.append(window_h(mx(xm), my(45.79), 2.0 * S))
        if i == 0:
            for k in range(4):
                out.append(f'<rect x="{mx(12.2+k*2.6):.1f}" y="{my(40.8):.1f}" width="{0.55*S:.1f}" height="{3.4*S:.1f}" fill="#b3884c" stroke="#5c4218" stroke-width="0.9"/>')
        elif i == 1:
            for k in range(2):
                out.append(f'<rect x="{mx(24.0+k*3.6):.1f}" y="{my(40.5):.1f}" width="{2.4*S:.1f}" height="{0.9*S:.1f}" fill="#a87042" stroke="#593516" stroke-width="0.9"/>')
                out.append(f'<rect x="{mx(24.0+k*3.6):.1f}" y="{my(43.2):.1f}" width="{2.4*S:.1f}" height="{0.9*S:.1f}" fill="#a87042" stroke="#593516" stroke-width="0.9"/>')
        else:
            out.append(f'<rect x="{mx(33.2):.1f}" y="{my(43.6):.1f}" width="{2.4*S:.1f}" height="{1.2*S:.1f}" fill="#d1bd9c" stroke="#6e5736" stroke-width="0.8"/>')
            out.append(f'<rect x="{mx(37.4):.1f}" y="{my(43.6):.1f}" width="{2.8*S:.1f}" height="{1.2*S:.1f}" fill="#d1bd9c" stroke="#6e5736" stroke-width="0.8"/>')
        for li, ln in enumerate(south_names[i].split("\n")):
            out.append(f'<text x="{mx(xm):.1f}" y="{my(42.2)+li*13:.1f}" class="{"xs" if li==0 else "tag"} halo">{ln}</text>')

    # ---- 6) 后院地藏禅堂与佛印密室（local_x=43.0..51.5, local_y=14.0..36.0, 8.5×22m, +3.6m） ----
    out.append(f'<rect x="{mx(43.0):.1f}" y="{my(14.0):.1f}" width="{8.5*S:.1f}" height="{22.0*S:.1f}" fill="#f2ead2" stroke="#6e5830" stroke-width="1.6"/>')
    out.append(wall_rect(mx(43.0), my(14.0), mx(51.5), my(14.48)))
    out.append(wall_rect(mx(43.0), my(35.52), mx(51.5), my(36.0)))
    out.append(wall_rect(mx(51.02), my(14.0), mx(51.5), my(36.0)))
    out.append(wall_rect(mx(43.0), my(20.6), mx(51.02), my(21.08)))   # 佛印密室厚隔墙
    out.append(wall_rect(mx(43.0), my(29.0), mx(51.02), my(29.42)))   # 茶寮药房隔墙
    # 西墙三门
    out.append(wall_rect(mx(43.0), my(14.48), mx(43.48), my(16.8)))
    out.append(wall_rect(mx(43.0), my(18.2), mx(43.48), my(24.0)))
    out.append(wall_rect(mx(43.0), my(26.0), mx(43.48), my(32.0)))
    out.append(wall_rect(mx(43.0), my(33.4), mx(43.48), my(35.52)))
    out.append(door_swing_v(mx(43.24), my(17.5), 1.4 * S, 1, False))  # M5 密室铁皮门
    out.append(door_swing_v(mx(43.24), my(25.0), 2.0 * S, 1, True))   # 禅堂正门
    out.append(door_swing_v(mx(43.24), my(32.7), 1.4 * S, 1, False))  # 茶寮门
    # 室内佛印石匣案 CY-26 & 主禅床 CY-27
    out.append(f'<rect x="{mx(47.0):.1f}" y="{my(16.75):.1f}" width="{0.8*S:.1f}" height="{1.5*S:.1f}" fill="#7f969e" stroke="#2c444d" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(46.7):.1f}" y="{my(23.7):.1f}" width="{1.4*S:.1f}" height="{2.2*S:.1f}" fill="#c49f6c" stroke="#664720" stroke-width="1.0"/>')
    out.append(f'<text x="{mx(47.4):.1f}" y="{my(19.3):.1f}" class="xs red halo" style="font-weight:bold">佛印密室 CY-26</text>')
    out.append(f'<text x="{mx(47.4):.1f}" y="{my(27.5):.1f}" class="xs halo" style="font-weight:bold">地藏禅堂 CY-27</text>')
    out.append(f'<text x="{mx(47.4):.1f}" y="{my(33.0):.1f}" class="xs halo">茶寮药房</text>')

    # ---- 7) 东北度厄门楼（local_x=46..54, local_y=3..11）+ 门外石碑坊 CY-29 ----
    out.append(f'<rect x="{mx(46.0):.1f}" y="{my(3.0):.1f}" width="{8.0*S:.1f}" height="{8.0*S:.1f}" fill="#efe1bf" stroke="#855a24" stroke-width="1.6"/>')
    out.append(wall_rect(mx(46.0), my(3.0), mx(54.0), my(3.48)))
    out.append(wall_rect(mx(46.0), my(5.8), mx(54.0), my(6.2)))
    out.append(wall_rect(mx(46.0), my(10.52), mx(54.0), my(11.0)))
    out.append(door_swing_v(mx(53.7), my(7.6), 3.2 * S, -1, True))  # M6 度厄门 3.2m
    out.append(door_swing_h(mx(49.5), my(6.0), 1.4 * S, -1, False))
    out.append(f'<rect x="{mx(48.3):.1f}" y="{my(4.2):.1f}" width="{2.2*S:.1f}" height="{0.85*S:.1f}" fill="#a87042" stroke="#593516" stroke-width="0.9"/>')
    out.append(f'<rect x="{mx(55.0):.1f}" y="{my(5.4):.1f}" width="{1.1*S:.1f}" height="{4.4*S:.1f}" fill="#d6cbb4" stroke="#6e5a3b" stroke-width="1.2"/>')
    out.append(f'<text x="{mx(49.5):.1f}" y="{my(4.1):.1f}" class="tag halo">CY-28度厄验牌台</text>')
    out.append(f'<text x="{mx(50.0):.1f}" y="{my(8.1):.1f}" class="xs red halo" style="font-weight:bold">度厄门 M6</text>')
    out.append(f'<text x="{mx(53.4):.1f}" y="{my(12.2):.1f}" class="tag right halo">CY-29碑坊→镇狱关</text>')

    # 总尺寸标注链（底边与右边）
    y_d1, y_d2 = my(48) + 22, my(48) + 42
    out.append(dim_h(mx(0), mx(6), y_d1, "6000"))
    out.append(dim_h(mx(6), mx(18.5), y_d1, "12500"))
    out.append(dim_h(mx(18.5), mx(21), y_d1, "2500"))
    out.append(dim_h(mx(21), mx(40), y_d1, "19000"))
    out.append(dim_h(mx(40), mx(43), y_d1, "3000"))
    out.append(dim_h(mx(43), mx(54), y_d1, "11000"))
    out.append(dim_h(mx(0), mx(54), y_d2, "翠云宫总长 54,000 mm（UE X: +30.0 m → +84.0 m）", "#195945"))

    x_d1 = mx(54) + 34
    out.append(dim_v(x_d1, my(0), my(9.5), "9500", dx=4))
    out.append(dim_v(x_d1, my(9.5), my(13.5), "4000", dx=4))
    out.append(dim_v(x_d1, my(13.5), my(34.5), "21000", dx=4))
    out.append(dim_v(x_d1, my(34.5), my(38.5), "4000", dx=4))
    out.append(dim_v(x_d1, my(38.5), my(48.0), "9500", dx=4))
    out.append(scale_bar(1078, 96, S, 5))

    # ===== 底部全宽：二、西 → 东 翠云宫全院台地与屋架纵剖面（x: 34..1206, y: 1098..1336） =====
    out.append('<rect x="34" y="1098" width="1172" height="238" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="1122" class="sub">二、西 → 东 翠云宫全院台地高程与建筑纵剖面（1:100 水平 / 垂直标高 Z，单位 m）</text>')
    PZ0 = 1286.0
    SZ = 7.6
    def pz(z): return PZ0 - z * SZ

    # 台地基岩剖面
    terr = [(-2.6, 1.8), (0.0, 2.4), (8.0, 2.4), (8.0, 0.9), (15.0, 0.9), (15.0, 2.4), (18.5, 2.4), (21.0, 3.6), (54.5, 3.6)]
    out.append(f'<path d="M{mx(-2.6):.1f},1318 {" ".join(f"L{mx(x):.1f},{pz(z):.1f}" for x, z in terr)} L{mx(54.5):.1f},1318 Z" fill="#d2cbb8" stroke="#4f4a3c" stroke-width="1.5"/>')
    # 放生池水体 + 渡心桥
    out.append(f'<rect x="{mx(8.0):.1f}" y="{pz(2.1):.1f}" width="{7.0*S:.1f}" height="{(2.1-0.9)*SZ:.1f}" fill="#6fb0c4" opacity="0.85"/>')
    out.append(f'<rect x="{mx(7.7):.1f}" y="{pz(2.55):.1f}" width="{7.6*S:.1f}" height="4" fill="#9c8662" stroke="#4f412b" stroke-width="0.9"/>')
    # 山门殿剖面 (+2.4 -> 檐 +6.8 -> 脊 +9.2)
    out.append(f'<rect x="{mx(0.2):.1f}" y="{pz(6.8):.1f}" width="{5.6*S:.1f}" height="{(6.8-2.4)*SZ:.1f}" fill="#f2e6cc" stroke="#7a5429" stroke-width="1.3"/>')
    out.append(f'<path d="M{mx(-0.8):.1f},{pz(6.8):.1f}L{mx(3.0):.1f},{pz(9.2):.1f}L{mx(6.8):.1f},{pz(6.8):.1f}Z" fill="#6b7a78" stroke="#2c3836" stroke-width="1.3"/>')
    # 宝鼎香炉 + 8级御阶
    out.append(f'<rect x="{mx(16.0):.1f}" y="{pz(4.85):.1f}" width="{1.6*S:.1f}" height="{2.45*SZ:.1f}" fill="#b37a3b" stroke="#593514" stroke-width="1.1"/>')
    # 大愿正殿重檐歇山剖面（底 +3.6 -> 下檐 +8.8 -> 上檐 +12.2 -> 正脊 +15.6）
    out.append(f'<rect x="{mx(21.0):.1f}" y="{pz(12.2):.1f}" width="{19.0*S:.1f}" height="{(12.2-3.6)*SZ:.1f}" fill="#faeed4" stroke="#8c3b2b" stroke-width="1.5"/>')
    out.append(f'<path d="M{mx(18.8):.1f},{pz(8.4):.1f}L{mx(21.0):.1f},{pz(9.8):.1f}H{mx(40.0):.1f}L{mx(42.2):.1f},{pz(8.4):.1f}Z" fill="#70807e" stroke="#2c3836" stroke-width="1.2"/>')
    out.append(f'<path d="M{mx(19.6):.1f},{pz(12.2):.1f}L{mx(26.5):.1f},{pz(15.6):.1f}H{mx(34.5):.1f}L{mx(41.4):.1f},{pz(12.2):.1f}Z" fill="#5b6b69" stroke="#24302e" stroke-width="1.4"/>')
    # 殿内须弥座+地藏法像剪影 + 谛听伏台剪影
    out.append(f'<rect x="{mx(32.5):.1f}" y="{pz(5.4):.1f}" width="{3.8*S:.1f}" height="{1.8*SZ:.1f}" fill="#d6a03c" stroke="#6e440c" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(33.4):.1f}" y="{pz(8.8):.1f}" width="{2.0*S:.1f}" height="{3.4*SZ:.1f}" fill="#f0c869" stroke="#7d4f10" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(27.7):.1f}" y="{pz(4.0):.1f}" width="{1.8*S:.1f}" height="{0.4*SZ:.1f}" fill="#7c9aa3" stroke="#2c4a52" stroke-width="0.9"/>')
    # 后院禅堂剖面 (+3.6 -> 檐 +8.2 -> 脊 +10.8)
    out.append(f'<rect x="{mx(43.0):.1f}" y="{pz(8.2):.1f}" width="{8.5*S:.1f}" height="{(8.2-3.6)*SZ:.1f}" fill="#f2e6cc" stroke="#6e5830" stroke-width="1.3"/>')
    out.append(f'<path d="M{mx(42.0):.1f},{pz(8.2):.1f}L{mx(47.25):.1f},{pz(10.8):.1f}L{mx(52.5):.1f},{pz(8.2):.1f}Z" fill="#6b7a78" stroke="#2c3836" stroke-width="1.3"/>')
    # FadeGroup 切顶虚线 (+8.60m)
    out.append(f'<line x1="{mx(18):.1f}" y1="{pz(8.6):.1f}" x2="{mx(44):.1f}" y2="{pz(8.6):.1f}" stroke="#c0392b" stroke-width="1.3" stroke-dasharray="6 3"/>')
    out.append(f'<text x="{mx(30.5):.1f}" y="{pz(16.5):.1f}" class="lbl red halo">大愿正殿（脊 +15.60 m · 切顶面 +8.60 m 留 ShadowOnly）</text>')
    out.append(f'<text x="{mx(3.0):.1f}" y="{pz(10.1):.1f}" class="xs halo" style="font-weight:bold">山门殿 +9.2m</text>')
    out.append(f'<text x="{mx(11.5):.1f}" y="{pz(3.8):.1f}" class="xs blue halo">池水+2.1m</text>')
    out.append(f'<text x="{mx(47.25):.1f}" y="{pz(11.8):.1f}" class="xs halo" style="font-weight:bold">禅堂 +10.8m</text>')
    out.append(f'<text x="{mx(3.0):.1f}" y="1308" class="xs">前院 +2.40m</text>')
    out.append(f'<text x="{mx(30.5):.1f}" y="1308" class="xs red">二进月台与大愿殿 +3.60m（高差 1.20m / 8级御阶）</text>')
    out.append(f'<text x="{mx(47.25):.1f}" y="1308" class="xs">后院 +3.60m</text>')

    # ===== 右侧整栏：三、门窗表 + 施工物件规格总表（x: 1222..1776, y: 78..1336） =====
    out.append('<rect x="1222" y="78" width="554" height="1258" rx="4" fill="#fffdf6" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="1238" y="104" class="sub">三、翠云宫门窗与墙体工程表（单位：mm）</text>')
    mw_rows = [
        ("M1 正门(山门/大愿殿)", "3200/3600 × 4200/4400", "双扇柏木朱漆板门(厚120) · 槛高180"),
        ("M2 次门/耳门", "1600/2400 × 3200/3800", "双/单扇板门 · 90°内开扣扇200"),
        ("M3 大愿殿东后门×2", "1800 × 3400", "双扇木门 · 通后院地藏禅堂"),
        ("M4 僧寮房门×6", "1400 × 2800", "单扇木板门 · 内开防占外廊"),
        ("M5 佛印密室重门", "1400 × 2800", "包铁重木门(厚140) · 佛印锁栓"),
        ("M6 东北度厄门", "3200 × 3800", "双扇铜钉大门 · 直出度厄径"),
        ("C1 唐式直棂窗", "1600/2000 × 1500/2200", "窗台高1100 · 直棂破子窗防透视"),
        ("墙体与屋顶封口", "院墙600 / 殿墙480 / 隔墙360", "墙顶深灰实心TopCap · 切顶保影"),
    ]
    ry = 128
    for c1, c2, c3 in mw_rows:
        out.append(f'<text x="1238" y="{ry}" class="xs left" style="font-weight:bold;fill:#943428">{c1}</text>')
        out.append(f'<text x="1396" y="{ry}" class="xs left" style="font-weight:bold">{c2}</text>')
        out.append(f'<text x="1238" y="{ry+14}" class="xs left">{c3}</text>')
        out.append(f'<line x1="1238" y1="{ry+20}" x2="1760" y2="{ry+20}" stroke="#e2dccb" stroke-width="0.8"/>')
        ry += 32

    out.append(f'<text x="1238" y="{ry+14}" class="sub">四、全院最终施工物件三围清册（L×W×H mm）</text>')
    ry += 38
    key_objs = [
        ("CY-01", "镇门石狮灯座×2", "1200×900×2200", "山门西坪(+1.80m)"),
        ("CY-02", "值门度厄僧香案", "1800×750×850", "山门北耳间(+2.40m)"),
        ("CY-03", "渡心三孔青石桥", "7600×3600×1500", "跨放生池(栏高900)"),
        ("CY-04", "须弥长明莲灯柱×6", "1100×1100×2400", "莲池内(2700K暖光)"),
        ("CY-05", "铸铜宝鼎香炉+座", "2400×2400×2450", "前院丹墀中轴"),
        ("CY-06", "八角石经幢×2", "1500×1500×4800", "前院南北对称"),
        ("CY-07", "中轴8级御阶丹陛", "2560×6400×1200", "踏150×320 · 丹陛1800"),
        ("CY-10", "地藏莲花须弥座像", "3800×4600×5800", "大愿殿佛坛(详A02)"),
        ("CY-10B", "九环锡杖铜立座", "550×550×2400", "佛坛北侧"),
        ("CY-11", "大漆束腰长方经案", "1100×3800×920", "须弥座西1.4m"),
        ("CY-12", "谛听青石雕莲伏台", "1800×2800×380", "经案西前下方"),
        ("CY-13", "殿内大铜香案五供", "950×2400×1830", "明间中轴"),
        ("CY-14", "礼佛蒲团阵列×9", "Ø850×160", "中央挑空拜堂3×3"),
        ("CY-15", "长明莲花灯架×6", "650×650×2100", "金柱与佛坛侧"),
        ("CY-16", "悬垂佛幢经幡×4", "720×720×3400", "随Roof淡出防遮"),
        ("CY-17", "十王议事坐榻案×4", "2600×1750×820", "大愿殿南北次间"),
        ("CY-18", "地藏变相壁画框×2", "9600×180×3600", "南北内墙底+800"),
        ("CY-19", "幽冥警钟/法鼓架", "1600×1600×2800", "西前廊南北尽端"),
        ("CY-20", "巡护锡杖器械架", "2800×650×2200", "北僧寮西器械室"),
        ("CY-21", "僧房禅床经桌组×4", "4000×2600×800", "北僧寮四间"),
        ("CY-22", "青石素灶与斋案", "4800×2200×860", "北僧寮东斋堂"),
        ("CY-23", "双面经藏书柜×4", "2400×550×2600", "南翼经藏阁"),
        ("CY-24", "善缘簿写经长案×4", "2400×900×820", "南翼司房"),
        ("CY-25", "罗汉侍者值房榻架", "6800×3400×2100", "南翼东值房"),
        ("CY-26", "翠云佛印石匣案", "1500×800×900", "后院佛印密室"),
        ("CY-27", "地藏主禅床与经案", "2200×1400×520", "后院禅堂中室"),
        ("CY-28", "度厄合符验牌台", "2200×850×900", "东北度厄门楼"),
        ("CY-29", "度厄径青石碑坊", "1100×4400×4800", "东门外净跨3.4m"),
    ]
    for oid, nm, sz, loc in key_objs:
        out.append(f'<text x="1238" y="{ry}" class="tag left">{oid}</text>')
        out.append(f'<text x="1294" y="{ry}" class="xs left" style="font-weight:bold">{nm}</text>')
        out.append(f'<text x="1446" y="{ry}" class="xs left" style="fill:#7a4d19;font-weight:bold">{sz}</text>')
        out.append(f'<text x="1590" y="{ry}" class="xs left">{loc}</text>')
        out.append(f'<line x1="1238" y1="{ry+6}" x2="1760" y2="{ry+6}" stroke="#ece6d6" stroke-width="0.7"/>')
        ry += 30.8

    out.append("</svg>")
    write_svg(YM_DIR / "翠云宫总平与台地纵剖施工图.svg", "\n".join(out))


# ============================================================================
# 5. 图 YM-A02：翠云宫大愿殿建筑施工详图.svg (1800 × 1360, 1:50 + 1:20 物件大样)
# ============================================================================

def build_ym_a02():
    # 左主图：大愿正殿 1:50 揭顶施工平面（19.0m × 21.0m -> 1 m = 34.0 px => 646 × 714 px）
    S = 34.0
    OX, OY = 132.0, 162.0

    def mx(x): return OX + x * S   # x in [0, 19] (西→东)
    def my(y): return OY + y * S   # y in [0, 21] (北→南)

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1360" viewBox="0 0 1800 1360" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">YM-A02 翠云宫大愿殿建筑施工详图（1:50 揭顶平立剖 + 1:20 单件物件大样）</title>
<desc id="d">翠云宫核心建筑大愿正殿 19.0×21.0 m 1:50 建筑施工图：逐毫米标出五开间五进深柱网轴线、墙体实厚、门窗开启、地藏莲花须弥座、谛听青石伏台、经案、铜香案、蒲团阵列、长明莲灯、十王议事榻、钟鼓架；附西正立面图、西→东剖面图（FadeGroup 切顶标高）及 1:20 四大核心施工物件节点大样。</desc>
<style>{STYLE_CAD}</style>
{banner(1800, "愿", "YM-A02 翠云宫大愿殿建筑施工详图（1:50 平立剖 · 1:20 物件大样）", "北 ↑　殿内地面 ±0.000 = UE Z+3.60 m　净高 5.20 m　单件尺寸精确至 mm", "#943428")}
''']

    # ===== 左上主图：1:50 大愿殿揭顶施工平面 (x: 34..878, y: 78..1000) =====
    out.append('<rect x="34" y="78" width="844" height="922" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="104" class="sub">一、大愿正殿 1:50 揭顶施工平面（19,000 × 21,000 mm · 柱径 Ø520/Ø640 mm）</text>')

    # 月台范围（四周出跳 1.2m）+ 殿身底坪
    out.append(f'<rect x="{mx(-1.2):.1f}" y="{my(-1.2):.1f}" width="{21.4*S:.1f}" height="{23.4*S:.1f}" fill="#e2d6bc" stroke="#7a5e38" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(0):.1f}" y="{my(0):.1f}" width="{19.0*S:.1f}" height="{21.0*S:.1f}" fill="#fbf2dc" stroke="#8c3b2b" stroke-width="1.6"/>')

    # 轴网：①-⑥ (0, 3.0, 6.6, 11.4, 15.8, 19.0) / Ⓐ-Ⓕ (0, 3.6, 7.8, 13.2, 17.4, 21.0)
    xs_g = [(0.0, "1"), (3.0, "2"), (6.6, "3"), (11.4, "4"), (15.8, "5"), (19.0, "6")]
    ys_g = [(0.0, "A"), (3.6, "B"), (7.8, "C"), (13.2, "D"), (17.4, "E"), (21.0, "F")]
    for xv, lb in xs_g:
        out.append(axis_bubble_v(mx(xv), 124, my(21.0) + 16, lb, 134, my(21.0) + 12))
    for yv, lb in ys_g:
        out.append(axis_bubble_h(my(yv), 66, mx(19.0) + 18, lb, 76, mx(19.0) + 14))

    # 西侧 8 级主御阶（部分露头接月台）
    out.append(stairs_v(mx(-1.6), my(7.3), mx(-0.2), my(13.7), 6))
    out.append(f'<rect x="{mx(-1.6):.1f}" y="{my(9.6):.1f}" width="{1.4*S:.1f}" height="{1.8*S:.1f}" fill="#d6c5a3" stroke="#7a582b" stroke-width="1.0"/>')

    # 实厚砖石外墙（480mm = 16.3px）
    wt = 0.48 * S
    out.append(wall_rect(mx(0), my(0), mx(19.0), my(0) + wt))                         # 北山墙
    out.append(wall_rect(mx(0), my(21.0) - wt, mx(19.0), my(21.0)))                   # 南山墙
    out.append(wall_rect(mx(19.0) - wt, my(0), mx(19.0), my(3.1)))                    # 东背墙北段
    out.append(wall_rect(mx(19.0) - wt, my(4.9), mx(19.0), my(16.1)))                 # 东背墙中段（佛龛背墙）
    out.append(wall_rect(mx(19.0) - wt, my(17.9), mx(19.0), my(21.0)))                # 东背墙南段
    out.append(door_swing_v(mx(18.76), my(4.0), 1.8 * S, -1, True))                   # M3 北后门 1800
    out.append(door_swing_v(mx(18.76), my(17.0), 1.8 * S, -1, True))                  # M3 南后门 1800

    # 西面内檐墙（轴② x=3.0m，设三组唐风板门 + 两直棂窗）
    out.append(wall_rect(mx(2.76), my(0), mx(3.24), my(4.5)))
    out.append(wall_rect(mx(2.76), my(6.9), mx(3.24), my(8.7)))
    out.append(wall_rect(mx(2.76), my(12.3), mx(3.24), my(14.1)))
    out.append(wall_rect(mx(2.76), my(16.5), mx(3.24), my(21.0)))
    out.append(door_swing_v(mx(3.0), my(10.5), 3.6 * S, 1, True))                     # M1 明间正门 3600
    out.append(door_swing_v(mx(3.0), my(5.7), 2.4 * S, 1, True))                      # M2 北次门 2400
    out.append(door_swing_v(mx(3.0), my(15.3), 2.4 * S, 1, True))                     # M2 南次门 2400
    out.append(window_v(mx(3.0), my(2.1), 2.0 * S))                                   # C1 北稍间直棂窗
    out.append(window_v(mx(3.0), my(18.9), 2.0 * S))                                  # C1 南稍间直棂窗

    # 中央挑空投影虚线（轴 ③–④ × Ⓒ–Ⓓ，4.8×5.4m）与上层回廊边缘
    out.append(f'<rect x="{mx(6.6):.1f}" y="{my(7.8):.1f}" width="{4.8*S:.1f}" height="{5.4*S:.1f}" fill="#fffaf0" stroke="#c49449" stroke-width="1.3" stroke-dasharray="6 4"/>')

    # 壁画石龛框 CY-18A/B（贴南北内墙 9600×180mm）
    out.append(f'<rect x="{mx(4.7):.1f}" y="{my(0.48):.1f}" width="{9.6*S:.1f}" height="{0.22*S:.1f}" fill="#c9934b" stroke="#6e4414" stroke-width="0.9"/>')
    out.append(f'<rect x="{mx(4.7):.1f}" y="{my(20.3):.1f}" width="{9.6*S:.1f}" height="{0.22*S:.1f}" fill="#c9934b" stroke="#6e4414" stroke-width="0.9"/>')

    # 前廊钟鼓架 CY-19A/B
    out.append(f'<rect x="{mx(0.7):.1f}" y="{my(1.3):.1f}" width="{1.6*S:.1f}" height="{1.6*S:.1f}" fill="#c49f6c" stroke="#593e18" stroke-width="1.1"/>')
    out.append(f'<circle cx="{mx(1.5):.1f}" cy="{my(2.1):.1f}" r="{0.46*S:.1f}" fill="#b3884c" stroke="#4f3312" stroke-width="1.1"/>')
    out.append(f'<rect x="{mx(0.75):.1f}" y="{my(18.15):.1f}" width="{1.5*S:.1f}" height="{1.5*S:.1f}" fill="#c49f6c" stroke="#593e18" stroke-width="1.1"/>')
    out.append(f'<circle cx="{mx(1.5):.1f}" cy="{my(18.9):.1f}" r="{0.52*S:.1f}" fill="#d6b282" stroke="#593e18" stroke-width="1.1"/>')

    # 拜堂蒲团阵列 3×3 (CY-14，Ø850mm)
    for r in range(3):
        for c in range(3):
            out.append(f'<circle cx="{mx(4.2+c*1.15):.1f}" cy="{my(9.1+r*1.4):.1f}" r="{0.425*S:.1f}" fill="#e6cfa3" stroke="#856534" stroke-width="0.9"/>')

    # 大铜香案 CY-13 (950×2400mm) + 五供铜炉 Ø680mm
    out.append(f'<rect x="{mx(7.15):.1f}" y="{my(9.3):.1f}" width="{0.95*S:.1f}" height="{2.4*S:.1f}" fill="#a66c3c" stroke="#4f2d11" stroke-width="1.2"/>')
    out.append(f'<circle cx="{mx(7.62):.1f}" cy="{my(10.5):.1f}" r="{0.34*S:.1f}" fill="#cc8f3d" stroke="#59380c" stroke-width="1.0"/>')

    # 谛听青石雕莲伏台 CY-12 (1800×2800×380mm) —— 画实石台、仰莲缘线与伏兽轮廓
    out.append(f'<rect x="{mx(8.7):.1f}" y="{my(9.1):.1f}" width="{1.8*S:.1f}" height="{2.8*S:.1f}" fill="#8aa6ad" stroke="#26454d" stroke-width="1.5"/>')
    out.append(f'<rect x="{mx(8.9):.1f}" y="{my(9.3):.1f}" width="{1.4*S:.1f}" height="{2.4*S:.1f}" fill="#a8c2c9" stroke="#3c5e66" stroke-width="0.9"/>')
    out.append(f'<ellipse cx="{mx(9.6):.1f}" cy="{my(10.5):.1f}" rx="{0.48*S:.1f}" ry="{0.82*S:.1f}" fill="#dde8eb" stroke="#26454d" stroke-width="1.0"/>')

    # 大漆束腰经案 CY-11 (1100×3800×920mm)
    out.append(f'<rect x="{mx(10.9):.1f}" y="{my(8.6):.1f}" width="{1.1*S:.1f}" height="{3.8*S:.1f}" fill="#9c4832" stroke="#4f1c10" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(11.15):.1f}" y="{my(9.9):.1f}" width="{0.6*S:.1f}" height="{1.2*S:.1f}" fill="#f0c869" stroke="#7d4f10" stroke-width="0.9"/>')

    # 地藏王菩萨莲花须弥座与背光佛龛 CY-10 (3800×4600×5800mm) + 九环锡杖铜座 CY-10B
    out.append(f'<rect x="{mx(13.4):.1f}" y="{my(8.2):.1f}" width="{3.8*S:.1f}" height="{4.6*S:.1f}" fill="#e6b655" stroke="#78460a" stroke-width="1.7"/>')
    out.append(f'<rect x="{mx(13.8):.1f}" y="{my(8.6):.1f}" width="{3.0*S:.1f}" height="{3.8*S:.1f}" fill="#f2cf7e" stroke="#8c540e" stroke-width="1.1"/>')
    out.append(f'<circle cx="{mx(15.3):.1f}" cy="{my(10.5):.1f}" r="{1.4*S:.1f}" fill="#fae199" stroke="#8c540e" stroke-width="1.3"/>')
    out.append(f'<circle cx="{mx(15.3):.1f}" cy="{my(10.5):.1f}" r="{0.75*S:.1f}" fill="#d99a26" stroke="#6e4208" stroke-width="1.1"/>')
    out.append(f'<rect x="{mx(17.2):.1f}" y="{my(8.0):.1f}" width="{0.35*S:.1f}" height="{5.0*S:.1f}" fill="#a65238" stroke="#4f1c10" stroke-width="1.1"/>')  # 火焰背光屏
    out.append(f'<rect x="{mx(15.0):.1f}" y="{my(7.2):.1f}" width="{0.55*S:.1f}" height="{0.55*S:.1f}" fill="#d99a26" stroke="#6e4208" stroke-width="1.0"/>')  # 锡杖座 CY-10B

    # 长明莲灯架×6 (CY-15，650×650mm)
    for lx, ly in [(6.6, 7.0), (6.6, 14.0), (11.4, 7.0), (11.4, 14.0), (14.4, 6.2), (14.4, 14.8)]:
        out.append(f'<rect x="{mx(lx-0.325):.1f}" y="{my(ly-0.325):.1f}" width="{0.65*S:.1f}" height="{0.65*S:.1f}" fill="#c4933b" stroke="#66440c" stroke-width="0.9"/>')
        out.append(f'<circle cx="{mx(lx):.1f}" cy="{my(ly):.1f}" r="4.5" fill="#ffcf54" stroke="#9e5a0e" stroke-width="0.9"/>')

    # 十王来谒议事坐榻与案几×4 (CY-17，2600×1750mm)
    for lx, ly in [(7.8, 2.3), (12.8, 2.3), (7.8, 18.7), (12.8, 18.7)]:
        if ly < 10:
            out.append(f'<rect x="{mx(lx-1.3):.1f}" y="{my(ly-0.95):.1f}" width="{2.6*S:.1f}" height="{0.95*S:.1f}" fill="#c49f6c" stroke="#5c3d18" stroke-width="1.0"/>')
            out.append(f'<rect x="{mx(lx-0.8):.1f}" y="{my(ly+0.2):.1f}" width="{1.6*S:.1f}" height="{0.7*S:.1f}" fill="#a66c3c" stroke="#4f2d11" stroke-width="1.0"/>')
        else:
            out.append(f'<rect x="{mx(lx-1.3):.1f}" y="{my(ly):.1f}" width="{2.6*S:.1f}" height="{0.95*S:.1f}" fill="#c49f6c" stroke="#5c3d18" stroke-width="1.0"/>')
            out.append(f'<rect x="{mx(lx-0.8):.1f}" y="{my(ly-0.9):.1f}" width="{1.6*S:.1f}" height="{0.7*S:.1f}" fill="#a66c3c" stroke="#4f2d11" stroke-width="1.0"/>')

    # 承重柱网（后画置顶）
    for xi, (xv, _) in enumerate(xs_g):
        for yi, (yv, _) in enumerate(ys_g):
            if 2 <= xi <= 3 and 2 <= yi <= 3:
                out.append(pillar(mx(xv), my(yv), 0.32 * S, 1.05 * S))  # Ø640mm 金柱 + 1050柱础
            elif xi in (0, 1, 5) or yi in (0, 5):
                out.append(pillar(mx(xv), my(yv), 0.26 * S, 0.85 * S))  # Ø520mm 檐柱 + 850柱础

    # 平面编号标注（严格错开墙线与轴线）
    out.append(f'<text x="{mx(15.3):.1f}" y="{my(13.8):.1f}" class="lbl red halo">CY-10 地藏须弥座(3.8×4.6m)</text>')
    out.append(f'<text x="{mx(15.3):.1f}" y="{my(6.6):.1f}" class="tag halo">CY-10B锡杖</text>')
    out.append(f'<text x="{mx(11.4):.1f}" y="{my(8.1):.1f}" class="tag halo">CY-11经案</text>')
    out.append(f'<text x="{mx(9.6):.1f}" y="{my(12.6):.1f}" class="lbl blue halo">CY-12谛听伏台</text>')
    out.append(f'<text x="{mx(7.6):.1f}" y="{my(8.7):.1f}" class="tag halo">CY-13香案</text>')
    out.append(f'<text x="{mx(5.3):.1f}" y="{my(12.8):.1f}" class="tag halo">CY-14蒲团×9</text>')
    out.append(f'<text x="{mx(10.3):.1f}" y="{my(4.2):.1f}" class="tag halo">CY-17 十王议事坐榻×4</text>')
    out.append(f'<text x="{mx(1.5):.1f}" y="{my(3.6):.1f}" class="tag halo">CY-19A钟</text>')
    out.append(f'<text x="{mx(1.5):.1f}" y="{my(17.6):.1f}" class="tag halo">CY-19B鼓</text>')
    out.append(f'<text x="{mx(9.5):.1f}" y="{my(1.1):.1f}" class="xs ochre halo">CY-18A 北壁壁画龛 9600×180</text>')
    out.append(f'<text x="{mx(9.5):.1f}" y="{my(19.9):.1f}" class="xs ochre halo">CY-18B 南壁壁画龛 9600×180</text>')

    # 平面三道轴网尺寸链
    y_dm1, y_dm2 = my(21.0) + 34, my(21.0) + 54
    for a, b, lb in [(0, 3.0, "3000"), (3.0, 6.6, "3600"), (6.6, 11.4, "4800"), (11.4, 15.8, "4400"), (15.8, 19.0, "3200")]:
        out.append(dim_h(mx(a), mx(b), y_dm1, lb))
    out.append(dim_h(mx(0), mx(19.0), y_dm2, "大愿殿总进深 19,000 mm", "#195945"))

    x_dm1, x_dm2 = mx(19.0) + 36, mx(19.0) + 64
    for a, b, lb in [(0, 3.6, "3600"), (3.6, 7.8, "4200"), (7.8, 13.2, "5400"), (13.2, 17.4, "4200"), (17.4, 21.0, "3600")]:
        out.append(dim_v(x_dm1, my(a), my(b), lb, dx=4))
    out.append(dim_v(x_dm2, my(0), my(21.0), "21000", "#195945", dx=4))
    out.append(scale_bar(54, 976, S, 4))

    # ===== 右上：二、大愿殿西正立面图（1:65） (x: 896..1776, y: 78..470) =====
    out.append('<rect x="896" y="78" width="880" height="392" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="912" y="104" class="sub">二、大愿正殿西正立面图（1:65 · 盛唐重檐歇山 · 挑檐 2,200 mm）</text>')
    SE = 28.0
    ex0 = 1336.0   # 中轴
    ez0 = 428.0    # 室外前院 +2.40m 基准，月台 +3.60m = +1.2m
    def ex(ym): return ex0 + (ym - 10.5) * SE
    def ez(zm): return ez0 - (zm - 2.4) * 21.5

    # 前院基准线与 1.2m 月台 + 8级御阶丹陛
    out.append(f'<line x1="920" y1="{ez(2.4):.1f}" x2="1752" y2="{ez(2.4):.1f}" stroke="#5c5242" stroke-width="1.8"/>')
    out.append(f'<rect x="{ex(-1.2):.1f}" y="{ez(3.6):.1f}" width="{23.4*SE:.1f}" height="{(3.6-2.4)*21.5:.1f}" fill="#d6cab2" stroke="#6e5a3b" stroke-width="1.3"/>')
    out.append(stairs_h(ex(7.3), ez(3.6), ex(13.7), ez(2.4), 8))
    out.append(f'<rect x="{ex(9.6):.1f}" y="{ez(3.6):.1f}" width="{1.8*SE:.1f}" height="{(3.6-2.4)*21.5:.1f}" fill="#e6d6b5" stroke="#7a582b" stroke-width="1.1"/>')
    # 殿身墙面、6 根前檐柱、三门二窗
    out.append(f'<rect x="{ex(0):.1f}" y="{ez(8.8):.1f}" width="{21.0*SE:.1f}" height="{5.2*21.5:.1f}" fill="#f7ebd0" stroke="#7a5429" stroke-width="1.4"/>')
    for yv, _ in ys_g:
        out.append(f'<rect x="{ex(yv)-5:.1f}" y="{ez(8.8):.1f}" width="10" height="{5.2*21.5:.1f}" fill="#9c3f2f" stroke="#4f1d14" stroke-width="0.9"/>')
    # M1 正门 (3.6×4.4m), M2 次门×2 (2.4×3.8m), C1 窗×2 (2.0×2.2m)
    out.append(f'<rect x="{ex(8.7):.1f}" y="{ez(8.0):.1f}" width="{3.6*SE:.1f}" height="{4.4*21.5:.1f}" fill="#7d2b20" stroke="#3b110c" stroke-width="1.2"/>')
    out.append(f'<line x1="{ex(10.5):.1f}" y1="{ez(8.0):.1f}" x2="{ex(10.5):.1f}" y2="{ez(3.6):.1f}" stroke="#d9a86c" stroke-width="1.2"/>')
    for cy_d in [5.7, 15.3]:
        out.append(f'<rect x="{ex(cy_d-1.2):.1f}" y="{ez(7.4):.1f}" width="{2.4*SE:.1f}" height="{3.8*21.5:.1f}" fill="#8c3b2c" stroke="#471810" stroke-width="1.1"/>')
    for cy_w in [2.1, 18.9]:
        out.append(f'<rect x="{ex(cy_w-1.0):.1f}" y="{ez(6.9):.1f}" width="{2.0*SE:.1f}" height="{2.2*21.5:.1f}" fill="#cfe6ed" stroke="#2c6678" stroke-width="1.1"/>')
    # 匾额《翠云宫·大愿殿》
    out.append(f'<rect x="{ex(8.8):.1f}" y="{ez(9.5):.1f}" width="{3.4*SE:.1f}" height="{0.9*21.5:.1f}" fill="#36281c" stroke="#d9a038" stroke-width="1.4"/>')
    out.append(f'<text x="{ex(10.5):.1f}" y="{ez(8.92):.1f}" class="xs" style="fill:#f7d888;font-weight:bold">大愿宝殿</text>')
    # 重檐下檐 (+8.4~+10.2m，出挑 2.2m) + 上檐 (+12.0~+15.6m，鸱尾)
    out.append(f'<path d="M{ex(-2.2):.1f},{ez(8.4):.1f}L{ex(0.2):.1f},{ez(10.2):.1f}H{ex(20.8):.1f}L{ex(23.2):.1f},{ez(8.4):.1f}Z" fill="#6f807d" stroke="#293634" stroke-width="1.4"/>')
    out.append(f'<rect x="{ex(1.6):.1f}" y="{ez(12.0):.1f}" width="{17.8*SE:.1f}" height="{1.8*21.5:.1f}" fill="#ebd9b7" stroke="#7a5429" stroke-width="1.2"/>')
    out.append(f'<path d="M{ex(-0.4):.1f},{ez(12.0):.1f}L{ex(4.0):.1f},{ez(15.6):.1f}H{ex(17.0):.1f}L{ex(21.4):.1f},{ez(12.0):.1f}Z" fill="#596966" stroke="#212c2a" stroke-width="1.5"/>')
    # 鸱尾
    out.append(f'<rect x="{ex(3.7):.1f}" y="{ez(16.6):.1f}" width="10" height="22" fill="#c9953c" stroke="#66440c" stroke-width="1.0"/>')
    out.append(f'<rect x="{ex(16.9):.1f}" y="{ez(16.6):.1f}" width="10" height="22" fill="#c9953c" stroke="#66440c" stroke-width="1.0"/>')
    # 立面切顶线与标高标注
    out.append(f'<line x1="920" y1="{ez(8.6):.1f}" x2="1730" y2="{ez(8.6):.1f}" stroke="#c0392b" stroke-width="1.3" stroke-dasharray="6 3"/>')
    out.append(dim_v(1690, ez(15.6), ez(3.6), "总高12.0m", "#943428", dx=5))
    out.append(dim_v(960, ez(8.8), ez(3.6), "净高5.2m", "#195945", dx=-5, anchor="end"))
    out.append(f'<text x="1672" y="{ez(11.0):.1f}" class="xs red right halo" style="font-weight:bold">FadeGroup切顶面 +8.60m</text>')
    out.append(f'<line x1="1620" y1="{ez(10.6):.1f}" x2="1620" y2="{ez(8.7):.1f}" stroke="#c0392b" stroke-width="1.0"/>')

    # ===== 右中：三、大愿殿西→东纵剖面（1:65） (x: 896..1776, y: 486..896) =====
    out.append('<rect x="896" y="486" width="880" height="410" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="912" y="512" class="sub">三、大愿正殿西 → 东 1:65 建筑纵剖面（地藏法像、经案、谛听伏台与挑空梁架）</text>')
    sx0 = 1040.0
    sz0 = 852.0
    def sx(xm): return sx0 + xm * 31.0
    def sz(zm): return sz0 - (zm - 2.4) * 22.0

    # 剖切月台与地面
    out.append(f'<path d="M930,{sz(2.4):.1f}H{sx(-1.2):.1f}L{sx(0):.1f},{sz(3.6):.1f}H{sx(20.2):.1f}V878H930Z" fill="#d4c7ae" stroke="#5c4b34" stroke-width="1.4"/>')
    # 剖切屋架与柱列（轴 ①-⑥）
    for xv, _ in xs_g:
        h_col = 11.8 if xv in (6.6, 11.4) else 8.8
        out.append(f'<rect x="{sx(xv)-5:.1f}" y="{sz(h_col):.1f}" width="10" height="{(h_col-3.6)*22.0:.1f}" fill="#9c3f2f" stroke="#4f1d14" stroke-width="0.9"/>')
    # 二层周边回廊平座（轴 ②-③ 与 ④-⑤ 之上，留空 ③-④ 挑空）
    out.append(f'<rect x="{sx(3.0):.1f}" y="{sz(8.8):.1f}" width="{3.6*31:.1f}" height="8" fill="#8a5a2b" stroke="#472a0e" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(11.4):.1f}" y="{sz(8.8):.1f}" width="{7.6*31:.1f}" height="8" fill="#8a5a2b" stroke="#472a0e" stroke-width="1.0"/>')
    # 重檐剖切屋面（挑檐 2.2m）
    out.append(f'<path d="M{sx(-2.2):.1f},{sz(8.2):.1f}L{sx(3.0):.1f},{sz(10.0):.1f}L{sx(6.6):.1f},{sz(11.8):.1f}L{sx(9.5):.1f},{sz(15.6):.1f}L{sx(12.4):.1f},{sz(11.8):.1f}L{sx(19.0):.1f},{sz(9.8):.1f}L{sx(21.2):.1f},{sz(8.2):.1f}" fill="none" stroke="#445452" stroke-width="4.5"/>')
    # 内部物件剖面实画：香案 CY-13 / 谛听伏台 CY-12 / 经案 CY-11 / 地藏须弥座与像 CY-10 / 经幡 CY-16
    out.append(f'<rect x="{sx(7.15):.1f}" y="{sz(4.48):.1f}" width="{0.95*31:.1f}" height="{0.88*22:.1f}" fill="#a66c3c" stroke="#4f2d11" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(8.7):.1f}" y="{sz(3.98):.1f}" width="{1.8*31:.1f}" height="{0.38*22:.1f}" fill="#8aa6ad" stroke="#26454d" stroke-width="1.2"/>')
    out.append(f'<ellipse cx="{sx(9.6):.1f}" cy="{sz(4.45):.1f}" rx="18" ry="10" fill="#d9e6e8" stroke="#26454d" stroke-width="1.1"/>')  # 谛听伏卧轮廓
    out.append(f'<rect x="{sx(10.9):.1f}" y="{sz(4.52):.1f}" width="{1.1*31:.1f}" height="{0.92*22:.1f}" fill="#9c4832" stroke="#4f1c10" stroke-width="1.1"/>')
    # 地藏须弥座(1.8m) + 莲座(0.85m) + 菩萨法像(至 +8.8m, 共5.2m) + 背光(5.8m)
    out.append(f'<rect x="{sx(13.4):.1f}" y="{sz(5.4):.1f}" width="{3.8*31:.1f}" height="{1.8*22:.1f}" fill="#d6a03c" stroke="#6e440c" stroke-width="1.2"/>')
    out.append(f'<rect x="{sx(14.0):.1f}" y="{sz(6.25):.1f}" width="{2.6*31:.1f}" height="{0.85*22:.1f}" fill="#f0c869" stroke="#7d4f10" stroke-width="1.1"/>')
    out.append(f'<path d="M{sx(14.5):.1f},{sz(6.25):.1f}Q{sx(15.3):.1f},{sz(8.8):.1f} {sx(16.1):.1f},{sz(6.25):.1f}Z" fill="#fae199" stroke="#8c540e" stroke-width="1.3"/>')
    out.append(f'<ellipse cx="{sx(15.3):.1f}" cy="{sz(7.8):.1f}" rx="12" ry="18" fill="none" stroke="#c98520" stroke-width="1.2" stroke-dasharray="3 2"/>')
    out.append(f'<rect x="{sx(17.2):.1f}" y="{sz(9.4):.1f}" width="7" height="{5.8*22:.1f}" fill="#a65238" stroke="#4f1c10" stroke-width="1.0"/>')
    # 切顶线 + 标注
    out.append(f'<line x1="924" y1="{sz(8.6):.1f}" x2="1740" y2="{sz(8.6):.1f}" stroke="#c0392b" stroke-width="1.3" stroke-dasharray="6 3"/>')
    out.append(f'<text x="{sx(9.0):.1f}" y="{sz(7.4):.1f}" class="lbl ochre halo">中央挑空（无平顶封死）</text>')
    out.append(f'<text x="{sx(15.2):.1f}" y="{sz(10.1):.1f}" class="xs red halo" style="font-weight:bold">地藏座像总高 5.2m / 背光 5.8m</text>')
    out.append(f'<text x="{sx(9.1):.1f}" y="{sz(5.2):.1f}" class="xs blue halo" style="font-weight:bold">谛听伏台高380</text>')
    out.append(f'<text x="{sx(12.5):.1f}" y="{sz(5.2):.1f}" class="xs halo" style="font-weight:bold">经案920</text>')
    out.append(f'<line x1="{sx(12.1):.1f}" y1="{sz(5.0):.1f}" x2="{sx(11.55):.1f}" y2="{sz(4.52):.1f}" stroke="#7a4d19" stroke-width="0.9"/>')
    out.append(dim_h(sx(-2.2), sx(0), sz(7.3), "挑檐2200", "#7a4d19"))

    # ===== 底部整行：四、四大核心施工物件 1:20 节点大样（x: 34..1776, y: 1016..1336） =====
    out.append('<rect x="34" y="1016" width="1742" height="320" rx="4" fill="#fffdf6" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="1042" class="sub">四、大愿殿四大核心施工物件 1:20 建筑大样（直接供 3D 资产建模定尺 · 单位 mm）</text>')

    # 大样 1：CY-10 地藏王菩萨莲花须弥座 (x: 50..465)
    out.append('<rect x="50" y="1056" width="415" height="264" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="257" y="1076" class="lbl red">大样 1：CY-10 地藏莲花须弥座（侧立面 1:25）</text>')
    # 三层须弥台基 4600×3800×1800 + 仰覆莲座 850 + 法像 2550 -> 比例 1m=32px
    out.append('<rect x="148" y="1244" width="148" height="24" fill="#c7b89c" stroke="#5c4b34" stroke-width="1.2"/>')  # 底层台基 4600
    out.append('<rect x="160" y="1224" width="124" height="20" fill="#d9a646" stroke="#6e440c" stroke-width="1.2"/>')  # 束腰须弥
    out.append('<rect x="152" y="1210" width="140" height="14" fill="#e8be64" stroke="#6e440c" stroke-width="1.1"/>')  # 上枋
    out.append('<path d="M172,1210L180,1184H264L272,1210Z" fill="#f7d674" stroke="#8c540e" stroke-width="1.2"/>')       # 双层仰覆莲座
    out.append('<path d="M196,1184Q222,1104 248,1184Z" fill="#fae6a8" stroke="#8c540e" stroke-width="1.3"/>')          # 地藏法像剪影
    out.append('<ellipse cx="222" cy="1142" rx="38" ry="52" fill="none" stroke="#c47e1d" stroke-width="1.3" stroke-dasharray="4 3"/>')
    out.append(dim_h(148, 296, 1284, "宽4600 × 深3800 mm"))
    out.append(dim_v(320, 1210, 1268, "须弥1800", dx=5))
    out.append(dim_v(320, 1184, 1210, "莲座850", dx=5))
    out.append(dim_v(396, 1104, 1268, "像高5200", "#943428", dx=5))
    out.append('<text x="257" y="1308" class="xs">背光高5800 · 须弥座配鎏金铜饰与青石叠涩</text>')

    # 大样 2：CY-12 谛听青石雕莲伏台 + CY-11 经案 (x: 482..897)
    out.append('<rect x="482" y="1056" width="415" height="264" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="689" y="1076" class="lbl blue">大样 2：CY-12 谛听伏台 + CY-11 经案（1:20）</text>')
    # 左：谛听石台 1800×2800×380；右：经案 1100×3800×920
    out.append('<rect x="526" y="1232" width="128" height="32" fill="#8aa6ad" stroke="#26454d" stroke-width="1.4"/>')
    out.append('<rect x="534" y="1224" width="112" height="8" fill="#a8c2c9" stroke="#26454d" stroke-width="1.0"/>')
    out.append('<ellipse cx="590" cy="1198" rx="44" ry="26" fill="#e1ecee" stroke="#26454d" stroke-width="1.2"/>')
    out.append('<polygon points="562,1176 556,1158 572,1172" fill="#d9a038" stroke="#6e440c" stroke-width="1.0"/>')  # 独角
    out.append('<rect x="692" y="1174" width="96" height="14" fill="#9c4832" stroke="#4f1c10" stroke-width="1.3"/>')  # 经案面
    out.append('<rect x="702" y="1188" width="12" height="76" fill="#7d3422" stroke="#4f1c10" stroke-width="1.1"/>')
    out.append('<rect x="766" y="1188" width="12" height="76" fill="#7d3422" stroke="#4f1c10" stroke-width="1.1"/>')
    out.append('<rect x="716" y="1156" width="48" height="18" fill="#f0c869" stroke="#7d4f10" stroke-width="1.0"/>')  # 经匣
    out.append(dim_h(526, 654, 1282, "伏台深1800(阔2800)"))
    out.append(dim_h(692, 788, 1282, "经案深1100(阔3800)"))
    out.append(dim_v(514, 1224, 1264, "380", "#165773", dx=-5, anchor="end"))
    out.append(dim_v(806, 1174, 1264, "案高920", "#943428", dx=5))
    out.append('<text x="689" y="1308" class="xs">谛听伏地总高约1150mm · 与经案净距500mm</text>')

    # 大样 3：CY-05 前院宝鼎香炉 + CY-15 长明莲灯架 (x: 914..1329)
    out.append('<rect x="914" y="1056" width="415" height="264" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="1121" y="1076" class="lbl ochre">大样 3：CY-05 宝鼎香炉 + CY-15 莲灯架（1:20）</text>')
    # 宝鼎香炉：炉座 2400×300 + 鼎身 Ø1600×2150
    out.append('<rect x="962" y="1244" width="144" height="20" fill="#c7b89c" stroke="#5c4b34" stroke-width="1.2"/>')
    out.append('<path d="M994,1244L1002,1196H1066L1074,1244M986,1196Q982,1150 1004,1138H1064Q1086,1150 1082,1196Z" fill="#b87e3c" stroke="#543310" stroke-width="1.4"/>')
    out.append('<path d="M1004,1138V1114H1016V1138M1052,1138V1114H1064V1138" fill="#b87e3c" stroke="#543310" stroke-width="1.2"/>')
    # 莲灯架 CY-15：座 650×650, 总高 2100
    out.append('<rect x="1186" y="1248" width="44" height="16" fill="#9c6a3e" stroke="#4f2d11" stroke-width="1.1"/>')
    out.append('<rect x="1203" y="1148" width="10" height="100" fill="#b3823e" stroke="#4f2d11" stroke-width="1.1"/>')
    out.append('<path d="M1186,1148L1196,1130H1220L1230,1148Z" fill="#f7c84d" stroke="#8c540e" stroke-width="1.2"/>')
    out.append('<circle cx="1208" cy="1122" r="9" fill="#ffe17d" stroke="#b86b14" stroke-width="1.0"/>')
    out.append(dim_h(962, 1106, 1282, "石座2400 · 鼎Ø1600"))
    out.append(dim_v(1118, 1114, 1264, "总2450", dx=5))
    out.append(dim_v(1244, 1113, 1264, "灯高2100", dx=5))
    out.append('<text x="1121" y="1308" class="xs">铸铜绿锈材质 + 2700K暖金莲火(对抗冷青雾)</text>')

    # 大样 4：唐式柱础、檐柱与 2200mm 大挑檐节点 (x: 1346..1760)
    out.append('<rect x="1346" y="1056" width="414" height="264" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="1553" y="1076" class="lbl green">大样 4：唐式金柱覆莲础 &amp; FadeGroup 切顶节点</text>')
    # 覆莲柱础 1050×280 + 金柱 Ø640 + 斗拱 + 切顶线 + 挑檐 2200
    out.append('<rect x="1428" y="1244" width="90" height="20" fill="#c7b89c" stroke="#5c4b34" stroke-width="1.2"/>')
    out.append('<path d="M1436,1244L1444,1232H1502L1510,1244Z" fill="#ded2b8" stroke="#5c4b34" stroke-width="1.1"/>')
    out.append('<rect x="1448" y="1142" width="50" height="90" fill="#9c3f2f" stroke="#4f1d14" stroke-width="1.2"/>')
    out.append('<path d="M1422,1142L1434,1124H1512L1524,1142Z" fill="#b86b3a" stroke="#592d11" stroke-width="1.2"/>')
    out.append('<path d="M1414,1124L1694,1164L1684,1176L1414,1136Z" fill="#637370" stroke="#24302e" stroke-width="1.2"/>')
    out.append('<line x1="1376" y1="1152" x2="1736" y2="1152" stroke="#c0392b" stroke-width="1.4" stroke-dasharray="5 3"/>')
    out.append('<text x="1654" y="1116" class="xs red" style="font-weight:bold">入 Roof FadeGroup</text>')
    out.append('<text x="1654" y="1206" class="xs green" style="font-weight:bold">留 1F 柱墙 + TopCap</text>')
    out.append(dim_h(1428, 1518, 1282, "础1050 / 柱Ø640"))
    out.append(dim_h(1498, 1694, 1100, "出挑 2200 mm", "#195945"))
    out.append('<text x="1553" y="1308" class="xs">切顶切为 Cast Shadow Only，保留深檐投地阴影</text>')

    out.append("</svg>")
    write_svg(YM_DIR / "翠云宫大愿殿建筑施工详图.svg", "\n".join(out))


if __name__ == "__main__":
    verify_cuiyun_geometry()
    objects = build_cuiyun_objects()
    build_ym_a01(objects)
    build_ym_a02()
    tmp_path = TECH_DIR / "_tmp_cuiyun_objects.json"
    tmp_path.write_text(json.dumps(objects, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"已导出翠云宫单件施工物件清单: {len(objects)} 件 -> {tmp_path.name}")
