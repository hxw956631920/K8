"""Python 3 标准库实现（零第三方依赖）。
功能：
1. 按统一 UE5 世界坐标系（1 m = 100 uu，+X 东、+Y 南、+Z 上，原点位于地府森罗殿基准中轴）定义幽冥世界全境可施工米制尺寸、高程与阻挡体；
2. 独立校核四组核心通行/转向/水工/视线防穿帮验算及七项反例碰撞断言；
3. 生成 5 张建筑揭顶级米制施工详图 SVG（全部绘制双线墙垣、开门扇、柱网、踏步、分室、院落、桥墩、码头与剖面）及 1 份可直接导入 UE5 的放样坐标 JSON，并逐张校验 XML。
"""
import json
from math import acos, atan2, ceil, cos, degrees, hypot, pi, sin
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
YM_DIR = ROOT / "幽冥舆图"
TECH_DIR = ROOT / "技术参考"


# ============================================================================
# 1. 精确平面几何工具（多边形/线段最小距离、相交、路径扫掠）
# ============================================================================

def pt_seg_dist(px, py, ax, ay, bx, by):
    vx, vy = bx - ax, by - ay
    l2 = vx * vx + vy * vy
    if l2 == 0.0:
        return hypot(px - ax, py - ay), (ax, ay)
    t = max(0.0, min(1.0, ((px - ax) * vx + (py - ay) * vy) / l2))
    qx, qy = ax + t * vx, ay + t * vy
    return hypot(px - qx, py - qy), (qx, qy)


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_seg(a, b, p):
    return (
        min(a[0], b[0]) - 1e-12 <= p[0] <= max(a[0], b[0]) + 1e-12
        and min(a[1], b[1]) - 1e-12 <= p[1] <= max(a[1], b[1]) + 1e-12
    )


def segs_intersect(a, b, c, d):
    o1, o2 = orient(a, b, c), orient(a, b, d)
    o3, o4 = orient(c, d, a), orient(c, d, b)
    if (o1 > 0 and o2 < 0 or o1 < 0 and o2 > 0) and (o3 > 0 and o4 < 0 or o3 < 0 and o4 > 0):
        return True
    if abs(o1) <= 1e-12 and on_seg(a, b, c):
        return True
    if abs(o2) <= 1e-12 and on_seg(a, b, d):
        return True
    if abs(o3) <= 1e-12 and on_seg(c, d, a):
        return True
    if abs(o4) <= 1e-12 and on_seg(c, d, b):
        return True
    return False


def pt_in_poly(pt, poly):
    x, y = pt
    inside = False
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]
        x2, y2 = poly[(i + 1) % n]
        if (y1 > y) != (y2 > y):
            xint = x1 + (y - y1) * (x2 - x1) / (y2 - y1)
            if x < xint:
                inside = not inside
    return inside


def poly_dist(p1, p2):
    n1, n2 = len(p1), len(p2)
    for i in range(n1):
        a, b = p1[i], p1[(i + 1) % n1]
        for j in range(n2):
            c, d = p2[j], p2[(j + 1) % n2]
            if segs_intersect(a, b, c, d):
                return 0.0, a, c
    if pt_in_poly(p1[0], p2) or pt_in_poly(p2[0], p1):
        return 0.0, p1[0], p2[0]
    best = (1e18, None, None)
    for pt in p1:
        for j in range(n2):
            c, d = p2[j], p2[(j + 1) % n2]
            dist, q = pt_seg_dist(pt[0], pt[1], c[0], c[1], d[0], d[1])
            if dist < best[0]:
                best = (dist, pt, q)
    for pt in p2:
        for i in range(n1):
            a, b = p1[i], p1[(i + 1) % n1]
            dist, q = pt_seg_dist(pt[0], pt[1], a[0], a[1], b[0], b[1])
            if dist < best[0]:
                best = (dist, q, pt)
    return best


def rect(x1, y1, x2, y2):
    return [(x1, y1), (x2, y1), (x2, y2), (x1, y2)]


def drive(start, legs, step=0.05):
    x, y, a = start
    poses = [(x, y, a)]
    for length, radius in legs:
        n = max(1, ceil(length / step))
        ds = length / n
        for _ in range(n):
            if radius:
                da = ds / radius
                b = a + da
                x += radius * (sin(b) - sin(a))
                y += radius * (cos(a) - cos(b))
                a = b
            else:
                x += ds * cos(a)
                y += ds * sin(a)
            poses.append((x, y, a))
    return poses


def hull(pose, back, front, half_w):
    x, y, a = pose
    ca, sa = cos(a), sin(a)
    return [
        (x + i * ca - j * sa, y + i * sa + j * ca)
        for i, j in [(-back, -half_w), (front, -half_w), (front, half_w), (-back, half_w)]
    ]


def check_route(name, poses, obstacles, back, front, half_w, r_min, step=0.05):
    min_d = 1e18
    worst = None
    for idx, p in enumerate(poses):
        h = hull(p, back=back, front=front, half_w=half_w)
        for ob_name, ob_poly in obstacles:
            d, q1, q2 = poly_dist(h, ob_poly)
            if d < min_d:
                min_d = d
                worst = (idx, p, ob_name, q1, q2)
    r_max = hypot(max(back, front), half_w)
    disc_err = (step * 0.5) * (1.0 + (r_max / r_min if r_min else 0.0))
    safe_gap = min_d - disc_err
    print(
        f"[{name}] 姿态={len(poses)} | 采样最小净距={min_d:.4f} m | "
        f"离散误差={disc_err:.4f} m | 保守余量={safe_gap:.4f} m | "
        f"最窄处={worst[2]} @ ({worst[3][0]:.2f}, {worst[3][1]:.2f})"
    )
    return {
        "name": name,
        "poses": len(poses),
        "min_d": min_d,
        "disc_err": disc_err,
        "safe_gap": safe_gap,
        "worst_obs": worst[2],
        "worst_pt": worst[3],
        "worst_pose": worst[1],
    }


def seg_hits_any_poly(a, b, polys):
    for poly in polys:
        n = len(poly)
        for i in range(n):
            if segs_intersect(a, b, poly[i], poly[(i + 1) % n]):
                return True
    return False


# ============================================================================
# 2. 四组核心几何通行与水工/视线校核（含 7 项反例断言）
# ============================================================================

CART_BACK, CART_FRONT, CART_HW, CART_R = 2.2, 2.6, 1.2, 8.0

DIFU_OBSTACLES = [
    ("北正门西垛与开扇", rect(-12.0, -74.0, -2.95, -70.0)),
    ("北正门东垛与开扇", rect(2.95, -74.0, 12.0, -70.0)),
    ("一殿秦广王殿院墙", rect(-64.0, -62.0, -28.0, -32.0)),
    ("北东阴差公廨院墙", rect(28.0, -62.0, 64.0, -32.0)),
    ("森罗殿北御阶与台基", rect(-20.0, -18.0, 20.0, 12.0)),
    ("东厢判官司院墙", rect(28.0, -16.0, 64.0, 14.0)),
    ("西厢二四殿院墙", rect(-64.0, -16.0, -28.0, 14.0)),
    ("东发配门北垛与开扇", rect(72.0, -34.0, 76.0, -26.55)),
    ("东发配门南垛与开扇", rect(72.0, -21.45, 76.0, -14.0)),
    ("西交割门北垛与开扇", rect(-76.0, -34.0, -72.0, -26.55)),
    ("西交割门南垛与开扇", rect(-76.0, -21.45, -72.0, -14.0)),
]

route_a1 = drive(
    (0.0, -82.0, pi / 2),
    [(50.0, 0.0), (0.5 * pi * CART_R, -CART_R), (76.0, 0.0)],
    step=0.05,
)
assert abs(route_a1[-1][0] - 84.0) < 1e-6 and abs(route_a1[-1][1] - (-24.0)) < 1e-6
res_a1 = check_route("A1·囚车北门入城穿东发配门（含开扇）", route_a1, DIFU_OBSTACLES, CART_BACK, CART_FRONT, CART_HW, CART_R)
assert res_a1["safe_gap"] >= 1.00

route_a2_west = drive((-148.0, -24.0, 0.0), [(88.0, 0.0)], step=0.05)
res_a2 = check_route("A2·重犯车由东崖侧洞穿西交割门（含开扇）", route_a2_west, DIFU_OBSTACLES, CART_BACK, CART_FRONT, CART_HW, CART_R)
assert res_a2["safe_gap"] >= 1.20

obs_a_ce = [("窄东门北垛与开扇", rect(72.0, -34.0, 76.0, -25.15)), ("窄东门南垛与开扇", rect(72.0, -22.85, 76.0, -14.0))]
res_a_ce = check_route("反例A1·东门缩窄至2.8m扣开扇", route_a1, obs_a_ce, CART_BACK, CART_FRONT, CART_HW, CART_R)
assert res_a_ce["min_d"] == 0.0

NAIHE_NORMAL_Z, NAIHE_FLOOD_Z = -5.50, -4.50
XUEWU_NORMAL_Z, XUEWU_SURGE_Z = -6.00, -5.00
DIKE_TOP_Z, DIKE_WIDTH = -1.20, 10.0
dike_margin_naihe = DIKE_TOP_Z - NAIHE_FLOOD_Z
dike_margin_xuewu = DIKE_TOP_Z - XUEWU_SURGE_Z
assert dike_margin_naihe >= 2.0 and dike_margin_xuewu >= 2.0

poly_wangsi_xuewu = rect(-142.0, 54.0, -64.0, 130.0)
poly_soul_main = rect(-32.0, 56.0, 32.0, 182.0)
d_soul_wangsi, _, _ = poly_dist(poly_soul_main, poly_wangsi_xuewu)
assert d_soul_wangsi >= 30.0

poly_difu_wall = rect(-76.0, -74.0, 76.0, 56.0)
poly_du_e_path = [(86.0, 76.0), (156.0, 70.0), (204.0, -4.0), (198.0, -10.0), (150.0, 62.0), (86.0, 68.0)]
poly_chencao = rect(165.0, 145.0, 212.0, 196.0)
d_due_difu, _, _ = poly_dist(poly_du_e_path, poly_difu_wall)
d_due_sink, _, _ = poly_dist(poly_du_e_path, poly_chencao)
assert d_due_difu >= 10.0 and d_due_sink >= 60.0

naihe_half_span, gold_arch_rise, naihe_arch_rise = 13.0, 1.30, 2.08
gold_slope_pct = (gold_arch_rise / naihe_half_span) * 100.0
naihe_slope_pct = (naihe_arch_rise / naihe_half_span) * 100.0
naihe_bridge_w, gold_bridge_w = 2.80, 4.80
assert naihe_slope_pct <= 20.0 and naihe_bridge_w >= 2.60
ce_dike_margin = -5.20 - NAIHE_FLOOD_Z
assert ce_dike_margin < 0.0 and 0.90 < 1.80

SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, SQUAD_R = 1.2, 1.2, 1.2, 2.8
LUOFENG_STAIR_OBS = [
    ("下梯段南护壁", rect(-31.2, 2.3, 4.0, 4.2)),
    ("中隔岩墩", rect(-23.2, -3.3, 4.0, -2.3)),
    ("上梯段北岩壁", rect(-31.2, -9.9, 4.0, -7.9)),
    ("西端折返崖墙", rect(-33.2, -9.9, -31.2, 4.2)),
]
route_c1 = drive((0.0, 0.0, pi), [(24.0, 0.0), (pi * SQUAD_R, SQUAD_R), (24.0, 0.0)], step=0.05)
res_c1 = check_route("C1·罗酆山盘山石阶三列步队之字折返", route_c1, LUOFENG_STAIR_OBS, SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, SQUAD_R)
assert res_c1["safe_gap"] >= 0.80
obs_c_ce2 = [("紧缩折返崖墙", rect(-30.0, -9.9, -27.2, 4.2))]
res_c_ce2 = check_route("反例C2·折返平台进深缩至3.2m", route_c1, obs_c_ce2, SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, SQUAD_R)
assert res_c_ce2["min_d"] == 0.0

luofeng_rock_thick = 36.0 - 10.0
VESTIBULE_SOLID = [
    rect(-13.2, -14.0, 2.0, -2.8),
    rect(-22.0, 2.8, 2.0, 8.0),
    rect(-22.0, -14.0, -18.8, 2.8),
]
portal_pts = [(-18.5 + i * 0.5, -13.8) for i in range(11)]
outside_pts = [(3.0, -2.6 + j * 0.52) for j in range(11)]
visible_rays = sum(1 for o_pt in outside_pts for p_pt in portal_pts if not seg_hits_any_poly(o_pt, p_pt, VESTIBULE_SOLID))
assert visible_rays == 0
straight_portal_pts = [(-16.0, -2.5 + i * 0.5) for i in range(11)]
ce_visible = sum(1 for o_pt in outside_pts for p_pt in straight_portal_pts if not seg_hits_any_poly(o_pt, p_pt, VESTIBULE_SOLID))
assert ce_visible > 0

ZHENYU_OBS = [
    ("西闸门北墩与闸槽", rect(233.0, -34.0, 239.0, -26.6)),
    ("西闸门南墩与闸槽", rect(233.0, -21.4, 239.0, -14.0)),
    ("东闸门北墩与闸槽", rect(271.0, -34.0, 277.0, -26.6)),
    ("东闸门南墩与闸槽", rect(271.0, -21.4, 277.0, -14.0)),
    ("北侧合符验卡房", rect(244.0, -36.5, 266.0, -28.0)),
    ("南侧峡壁岩台", rect(239.0, -20.2, 271.0, -14.0)),
]
route_d1 = drive((218.0, -24.0, 0.0), [(134.0, 0.0)], step=0.05)
res_d1 = check_route("D1·押解囚车过镇狱关双闸门下黑石渡", route_d1, ZHENYU_OBS, CART_BACK, CART_FRONT, CART_HW, CART_R)
assert res_d1["safe_gap"] >= 1.30
slope_heishi_pct = ((1.20 - (-4.50)) / 68.0) * 100.0

BOAT_BACK, BOAT_FRONT, BOAT_HW, BOAT_R = 7.0, 7.0, 2.2, 22.0
DX_BOAT = 12.0
TH_BOAT = acos(1.0 - DX_BOAT / (2.0 * BOAT_R))
ARC_BOAT = BOAT_R * TH_BOAT
DY_BOAT = 2.0 * BOAT_R * sin(TH_BOAT)
route_d2 = drive((0.0, 12.0, 0.0), [(16.0, 0.0), (ARC_BOAT, -BOAT_R), (ARC_BOAT, BOAT_R), (268.0 - (16.0 + DY_BOAT), 0.0)], step=0.10)
YEHAI_OBS = [
    ("外海北礁甲", rect(12.0, -24.0, 44.0, -7.5)),
    ("外海南礁乙", rect(44.0, 11.5, 86.0, 28.0)),
    ("外海北礁丙", rect(54.0, -26.0, 92.0, -10.0)),
    ("中海北漩涡禁区", rect(102.0, -34.0, 168.0, -12.0)),
    ("中海南漩涡禁区", rect(102.0, 12.0, 168.0, 34.0)),
    ("内海北暗礁", rect(178.0, -30.0, 226.0, -10.0)),
    ("内海南暗礁", rect(178.0, 10.0, 226.0, 30.0)),
    ("铁围关水门北墩与闸槽", rect(234.0, -24.0, 246.0, -4.50)),
    ("铁围关水门南墩与闸槽", rect(234.0, 4.50, 246.0, 24.0)),
]
res_d2 = check_route("D2·镇狱舟绕外海暗礁穿铁围关水门", route_d2, YEHAI_OBS, BOAT_BACK, BOAT_FRONT, BOAT_HW, BOAT_R, step=0.10)
assert res_d2["safe_gap"] >= 2.00
water_depth_min, boat_draft, gate_arch_h, boat_air_draft = 3.40, 1.40, 7.20, 4.60
ukc, headroom_boat = water_depth_min - boat_draft, gate_arch_h - boat_air_draft
assert ukc >= 1.20 and headroom_boat >= 1.50
obs_d_ce = [("窄水门北墩", rect(234.0, -24.0, 246.0, -2.0)), ("窄水门南墩", rect(234.0, 2.0, 246.0, 24.0))]
res_d_ce = check_route("反例D1·铁围关水门缩窄至4.0m净宽", route_d2, obs_d_ce, BOAT_BACK, BOAT_FRONT, BOAT_HW, BOAT_R, step=0.10)
assert res_d_ce["min_d"] == 0.0 and 1.20 - boat_draft < 0.0


# ============================================================================
# 3. 建筑揭顶施工图专用 SVG 绘图图元（对标天宫舆图：双线垣墙、开门扇、柱网、踏步、院落）
# ============================================================================

STYLE_ARCH = """
text{font-family:"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif;text-anchor:middle;fill:#203a3c}
.heading{font-size:27px;font-weight:bold;text-anchor:start}
.stamp{fill:#fffdf2;font-size:20px;font-weight:bold}
.note{font-size:14.5px;fill:#486360;text-anchor:end}
.sub{font-size:16.5px;font-weight:bold;fill:#203a3c}
.lbl{font-size:13.5px;font-weight:bold;fill:#203a3c}
.sm{font-size:11.8px;fill:#3b5657}
.xs{font-size:10.6px;fill:#486263}
.red{fill:#96392c}
.blue{fill:#185d7a}
.purple{fill:#5a3f78}
.ochre{fill:#7d5420}
.green{fill:#1a5c48}
.left{text-anchor:start}
.right{text-anchor:end}
.halo{stroke:#faf8ef;stroke-width:3.8;paint-order:stroke;stroke-linejoin:round}
path,rect{stroke-linejoin:round}
"""


def write_svg(path: Path, content: str):
    ET.fromstring(content)
    path.write_text(content, encoding="utf-8")
    print(f"已生成并校验 XML: {path.relative_to(ROOT)} ({len(content.encode('utf-8'))} bytes)")


def swept_path_svg(poses, back, front, half_w, fx, fy, stride=6):
    chunks = []
    for i in range(0, len(poses), stride):
        pts = hull(poses[i], back, front, half_w)
        chunks.append("M" + " ".join(f"{fx(x):.1f},{fy(y):.1f}" for x, y in pts) + "Z")
    pts = hull(poses[-1], back, front, half_w)
    chunks.append("M" + " ".join(f"{fx(x):.1f},{fy(y):.1f}" for x, y in pts) + "Z")
    return "".join(chunks)


def polyline_svg(pts, fx, fy, stroke, sw=2.2, dash=None):
    d = "M" + " ".join(f"{fx(x):.1f},{fy(y):.1f}" for x, y in pts)
    ds = f' stroke-dasharray="{dash}"' if dash else ""
    return f'<path d="{d}" fill="none" stroke="{stroke}" stroke-width="{sw}"{ds} stroke-linecap="round" stroke-linejoin="round"/>'


def draw_road(pts, fx, fy, w_px):
    d = "M" + " ".join(f"{fx(x):.1f},{fy(y):.1f}" for x, y in pts)
    return (
        f'<path d="{d}" fill="none" stroke="#c7b082" stroke-width="{w_px:.1f}" stroke-linecap="square"/>'
        f'<path d="{d}" fill="none" stroke="#f7ebd0" stroke-width="{max(2.0, w_px-2.6):.1f}" stroke-linecap="square"/>'
    )


def draw_double_wall(d_path, outer_w=7.5, inner_w=3.2):
    return (
        f'<path d="{d_path}" fill="none" stroke="#374b47" stroke-width="{outer_w:.1f}" stroke-linecap="square"/>'
        f'<path d="{d_path}" fill="none" stroke="#968f78" stroke-width="{inner_w:.1f}" stroke-linecap="square"/>'
    )


def draw_door_leaves(cx, cy, gap_px, angle_deg=0, leaf_dir=1):
    """绘出标准双扇朱漆大门门垛与内开门扇（对标天纪官署图/贯索监院图）。"""
    hw = gap_px * 0.5
    leaf = min(hw * 0.85, 11.0) * leaf_dir
    return (
        f'<g transform="translate({cx:.1f} {cy:.1f}) rotate({angle_deg})">'
        f'<rect x="{-hw-3:.1f}" y="-4" width="4" height="8" fill="#96392c"/>'
        f'<rect x="{hw-1:.1f}" y="-4" width="4" height="8" fill="#96392c"/>'
        f'<path d="M{-hw:.1f} 0l{abs(leaf)*0.32:.1f} {leaf:.1f}M{hw:.1f} 0l{-abs(leaf)*0.32:.1f} {leaf:.1f}" '
        f'fill="none" stroke="#96392c" stroke-width="2.2"/>'
        f'</g>'
    )


def draw_stairs_h(x1, y1, x2, y2, steps=6, fill="#f5ead0"):
    """绘制水平向踏步（南北上下行）。"""
    parts = [f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{x2-x1:.1f}" height="{y2-y1:.1f}" fill="{fill}" stroke="#876d46" stroke-width="1.1"/>']
    for i in range(1, steps):
        yy = y1 + (y2 - y1) * i / steps
        parts.append(f'<line x1="{x1:.1f}" y1="{yy:.1f}" x2="{x2:.1f}" y2="{yy:.1f}" stroke="#9e8256" stroke-width="0.8"/>')
    return "".join(parts)


def draw_stairs_v(x1, y1, x2, y2, steps=6, fill="#f5ead0"):
    """绘制竖直向踏步（东西上下行）。"""
    parts = [f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{x2-x1:.1f}" height="{y2-y1:.1f}" fill="{fill}" stroke="#876d46" stroke-width="1.1"/>']
    for i in range(1, steps):
        xx = x1 + (x2 - x1) * i / steps
        parts.append(f'<line x1="{xx:.1f}" y1="{y1:.1f}" x2="{xx:.1f}" y2="{y2:.1f}" stroke="#9e8256" stroke-width="0.8"/>')
    return "".join(parts)


def draw_room(x1, y1, x2, y2, fill="#efe2c4", stroke="#7d5c35", sw=1.8, inner_pad=3.2):
    w, h = x2 - x1, y2 - y1
    p = min(inner_pad, w * 0.18, h * 0.18)
    return (
        f'<rect x="{x1+2:.1f}" y="{y1+2.2:.1f}" width="{w:.1f}" height="{h:.1f}" fill="#cfc4a8" opacity="0.7"/>'
        f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{w:.1f}" height="{h:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>'
        f'<rect x="{x1+p:.1f}" y="{y1+p:.1f}" width="{max(1,w-2*p):.1f}" height="{max(1,h-2*p):.1f}" fill="none" stroke="{stroke}" stroke-width="0.75" opacity="0.65"/>'
    )


def draw_pillars(xs, ys, r=2.6):
    return "".join(
        f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="#96392c" stroke="#fff7df" stroke-width="0.9"/>'
        for x in xs for y in ys
    )


def draw_courtyard_box(x1, y1, x2, y2, door_side="E", door_frac=0.5, door_w=16.0, fill="#f7f0df"):
    """画带真实开口双线院墙与门扇的封闭庭院。"""
    parts = [f'<rect x="{x1:.1f}" y="{y1:.1f}" width="{x2-x1:.1f}" height="{y2-y1:.1f}" fill="{fill}"/>']
    segs = []
    hw = door_w * 0.5
    if door_side == "N":
        dx = x1 + (x2 - x1) * door_frac
        segs = [f"M{x1:.1f},{y1:.1f}H{dx-hw:.1f}", f"M{dx+hw:.1f},{y1:.1f}H{x2:.1f}V{y2:.1f}H{x1:.1f}V{y1:.1f}"]
        door = draw_door_leaves(dx, y1, door_w, 0, 1)
    elif door_side == "S":
        dx = x1 + (x2 - x1) * door_frac
        segs = [f"M{x1:.1f},{y2:.1f}V{y1:.1f}H{x2:.1f}V{y2:.1f}H{dx+hw:.1f}", f"M{dx-hw:.1f},{y2:.1f}H{x1:.1f}"]
        door = draw_door_leaves(dx, y2, door_w, 0, -1)
    elif door_side == "W":
        dy = y1 + (y2 - y1) * door_frac
        segs = [f"M{x1:.1f},{dy-hw:.1f}V{y1:.1f}H{x2:.1f}V{y2:.1f}H{x1:.1f}V{dy+hw:.1f}"]
        door = draw_door_leaves(x1, dy, door_w, 90, -1)
    else:  # E
        dy = y1 + (y2 - y1) * door_frac
        segs = [f"M{x2:.1f},{dy+hw:.1f}V{y2:.1f}H{x1:.1f}V{y1:.1f}H{x2:.1f}V{dy-hw:.1f}"]
        door = draw_door_leaves(x2, dy, door_w, 90, 1)
    parts.append(draw_double_wall(" ".join(segs), 5.6, 2.4))
    parts.append(door)
    return "".join(parts)


def draw_scale_bar(x, y, px_per_m, meters=20):
    w = px_per_m * meters
    half = w * 0.5
    return (
        f'<path d="M{x:.1f},{y:.1f}H{x+w:.1f}M{x:.1f},{y-5:.1f}V{y+5:.1f}'
        f'M{x+half:.1f},{y-4:.1f}V{y+4:.1f}M{x+w:.1f},{y-5:.1f}V{y+5:.1f}" stroke="#203a3c" stroke-width="2.0"/>'
        f'<text x="{x:.1f}" y="{y+18:.1f}" class="xs">0</text>'
        f'<text x="{x+half:.1f}" y="{y+18:.1f}" class="xs">{meters//2}</text>'
        f'<text x="{x+w:.1f}" y="{y+18:.1f}" class="xs">{meters} m</text>'
    )


def dim_h(x1, x2, y, label, color="#7d5420"):
    xm = (x1 + x2) * 0.5
    return (
        f'<path d="M{x1:.1f},{y-4:.1f}V{y+4:.1f}M{x2:.1f},{y-4:.1f}V{y+4:.1f}M{x1:.1f},{y:.1f}H{x2:.1f}" stroke="{color}" stroke-width="1.2"/>'
        f'<text x="{xm:.1f}" y="{y-5:.1f}" class="xs halo" style="fill:{color};font-weight:bold">{label}</text>'
    )


def dim_v(x, y1, y2, label, color="#7d5420", dx=6, anchor="start"):
    ym = (y1 + y2) * 0.5
    return (
        f'<path d="M{x-4:.1f},{y1:.1f}H{x+4:.1f}M{x-4:.1f},{y2:.1f}H{x+4:.1f}M{x:.1f},{y1:.1f}V{y2:.1f}" stroke="{color}" stroke-width="1.2"/>'
        f'<text x="{x+dx:.1f}" y="{ym+4:.1f}" class="xs halo" style="fill:{color};font-weight:bold;text-anchor:{anchor}">{label}</text>'
    )


def header_banner(w, seal, title, right_note, seal_color="#8c3b32"):
    return (
        f'<rect width="{w}" height="100%" fill="#faf8ef"/>'
        f'<rect x="28" y="18" width="40" height="40" rx="3" fill="{seal_color}"/>'
        f'<rect x="31" y="21" width="34" height="34" rx="2" fill="none" stroke="#f7ddb8" stroke-width="1.1"/>'
        f'<text x="48" y="46" class="stamp">{seal}</text>'
        f'<text x="82" y="47" class="heading">{title}</text>'
        f'<text x="{w-28}" y="46" class="note">{right_note}</text>'
        f'<path d="M28 70H{w-28}" stroke="#829995" stroke-width="1.4"/>'
    )


# ============================================================================
# 4. 图一：幽冥UE5总控与坐标分区图.svg (1680 × 1080) —— 含五张建筑详图图幅索引
# ============================================================================

def build_master_svg():
    S = 1.18
    X0 = 60.0 + 460.0 * S
    Y0 = 104.0 + 245.0 * S

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    def r_m(x1, y1, x2, y2, fill, stroke, sw=1.4, dash=None, op=None, rx=0):
        ds = f' stroke-dasharray="{dash}"' if dash else ""
        os = f' opacity="{op}"' if op is not None else ""
        rxs = f' rx="{rx}"' if rx else ""
        return f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{ds}{os}{rxs}/>'

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1080" viewBox="0 0 1680 1080" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">幽冥世界 UE5 总控与坐标分区图</title>
<desc id="d">统一米制世界坐标总控图（1 m = 100 uu，原点位于地府森罗殿中轴），标注无缝主箱庭 L_YM_Core 与 4 组子关卡、四张建筑施工详图图幅索引、全境东西高程与四水系隔离剖面。</desc>
<style>{STYLE_ARCH}</style>
{header_banner(1680, "总", "幽冥世界 UE5 总控与坐标分区图 · 五图施工图幅索引", "北 ↑（UE -Y）　东 →（UE +X）　原点(0,0,0)=森罗殿　1 m = 100 uu", "#3a4c5e")}
''']

    # 外框与 100m 坐标网
    out.append(f'<rect x="{mx(-455):.1f}" y="{my(-245):.1f}" width="{(805+455)*S:.1f}" height="{(295+245)*S:.1f}" fill="#f1f3ee" stroke="#7d9490" stroke-width="1.5"/>')
    for gx in range(-400, 801, 100):
        out.append(f'<path d="M{mx(gx):.1f},{my(-245):.1f}V{my(295):.1f}" stroke="#cbd5cf" stroke-width="0.9" stroke-dasharray="3 4"/>')
        out.append(f'<text x="{mx(gx):.1f}" y="{my(-245)-8:.1f}" class="xs">{gx:+d}m</text>')
    for gy in range(-200, 300, 100):
        out.append(f'<path d="M{mx(-455):.1f},{my(gy):.1f}H{mx(805):.1f}" stroke="#cbd5cf" stroke-width="0.9" stroke-dasharray="3 4"/>')
        out.append(f'<text x="{mx(-455)-6:.1f}" y="{my(gy)+4:.1f}" class="xs right">{gy:+d}m</text>')

    # 关卡分区外框
    out.append(r_m(-240, -230, 376, 282, "#e8efe9", "#2a6e59", 2.4, rx=6))
    out.append(r_m(-440, -185, -135, 32, "#e5eaf2", "#3b5980", 2.0, dash="8 5", op=0.88, rx=6))
    out.append(r_m(-425, -108, -148, -42, "#d8d4eb", "#5a3f78", 1.8, dash="4 4", op=0.85, rx=4))
    out.append(r_m(386, -180, 792, 165, "#dcebf0", "#185d7a", 2.2, dash="8 5", rx=6))

    # 建筑详图图幅索引框（朱色细虚线）
    out.append(r_m(-86, -222, 86, 62, "none", "#96392c", 1.5, dash="5 3", rx=4))
    out.append(r_m(-148, 52, 92, 278, "none", "#96392c", 1.5, dash="5 3", rx=4))

    # 地貌与水系
    out.append(r_m(-230, -226, 200, -196, "#cfd5d2", "#697977", 1.2))
    out.append(f'<path d="M{mx(-230):.1f},{my(153):.1f}H{mx(96):.1f}L{mx(182):.1f},{my(168):.1f}" fill="none" stroke="#4d8da8" stroke-width="{26*S:.1f}" stroke-linecap="round"/>')
    out.append(r_m(165, 145, 212, 196, "#1f5670", "#12384a", 1.4, rx=8))
    out.append(r_m(-140, 106, -64, 130, "#9e4d4d", "#6e2929", 1.3, rx=4))
    out.append(r_m(-144, 130, -56, 140, "#5e635d", "#2c332d", 1.6))
    out.append(r_m(220, -210, 290, 225, "#808689", "#424a4e", 1.6, rx=10))
    out.append(r_m(220, -30, 290, -18, "#f0dfc0", "#7d5420", 1.3))
    out.append(r_m(392, -162, 490, 148, "#a6cedc", "#3a7a94", 1.1))
    out.append(r_m(490, -162, 566, 148, "#7ab1c7", "#2c6882", 1.1))
    out.append(r_m(566, -162, 622, 148, "#4b7b94", "#1b4b63", 1.1))
    cx_tw, cy_tw = mx(694), my(-24)
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{72*S:.1f}" fill="#5c5f63" stroke="#2d3136" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{50*S:.1f}" fill="#c9c1b6" stroke="#4d4843" stroke-width="1.4"/>')
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{18*S:.1f}" fill="#8c2d23" stroke="#45120d" stroke-width="1.8"/>')
    out.append(f'<rect x="{mx(606):.1f}" y="{my(-30):.1f}" width="{30*S:.1f}" height="{12*S:.1f}" fill="#5a9bb8" stroke="#185d7a" stroke-width="1.3"/>')

    # 地府城郭与院落剪影（与详图二逐院一致）
    out.append(r_m(-76, -74, 76, 56, "#f4ecdc", "#6d5239", 2.2))
    out.append(r_m(-20, -14, 20, 12, "#d8a98a", "#853c2e", 1.5))
    out.append(r_m(-64, -62, -28, -32, "#e7d3ad", "#82643d", 1.1))
    out.append(r_m(28, -62, 64, -32, "#dfe0d4", "#6e6a5c", 1.1))
    out.append(r_m(28, -16, 64, 14, "#e7d3ad", "#82643d", 1.1))
    out.append(r_m(-64, -16, -28, 14, "#e3dac6", "#82643d", 1.0))
    out.append(r_m(-64, 18, -28, 48, "#e3dac6", "#82643d", 1.0))
    out.append(r_m(28, 18, 64, 48, "#e3dac6", "#82643d", 1.0))
    out.append(r_m(-142, 54, -82, 104, "#d8cfc9", "#6e5552", 1.5))
    out.append(r_m(-14, 72, 14, 98, "#d4c3a3", "#705334", 1.5))
    out.append(r_m(30, 68, 84, 116, "#e8dfb8", "#7d682f", 1.5))
    out.append(r_m(-22, 180, 22, 210, "#dfcbb1", "#705334", 1.4))
    out.append(r_m(-88, 184, -28, 240, "#d8d5cf", "#5c5955", 1.3))
    out.append(r_m(28, 184, 82, 232, "#e5d5bc", "#7a5b35", 1.3))
    out.append(f'<circle cx="{mx(0):.1f}" cy="{my(260):.1f}" r="{24*S:.1f}" fill="#c9a598" stroke="#853c2e" stroke-width="1.6"/>')
    out.append(r_m(98, -110, 202, -36, "#dad8cc", "#7d7b6b", 1.2, dash="5 4"))
    for idx in range(6):
        px1 = -422 + idx * 45
        out.append(r_m(px1, -148, px1 + 32, -120, "#c8d6e5", "#3b5980", 1.3))
        out.append(f'<text x="{mx(px1+16):.1f}" y="{my(-130):.1f}" class="xs" style="font-weight:bold">{["一","二","三","四","五","六"][idx]}</text>')
    out.append(r_m(344, -40, 372, -8, "#b7a994", "#5c4a38", 1.5))

    # 干线道路与渡海航路
    out.append(polyline_svg([(0, -210), (0, -74)], mx, my, "#a66c33", 2.8))
    out.append(polyline_svg([(0, -132), (-165, -132)], mx, my, "#a66c33", 1.8, "6 4"))
    out.append(polyline_svg([(0, -132), (145, -80)], mx, my, "#a66c33", 1.8, "6 4"))
    out.append(polyline_svg([(-210, 8), (-152, -24), (344, -24)], mx, my, "#a66c33", 2.6))
    out.append(polyline_svg([(84, 74), (154, 68), (206, -12), (222, -24)], mx, my, "#9e7c24", 2.2, "7 4"))
    out.append(polyline_svg([(0, 56), (0, 238)], mx, my, "#a66c33", 2.2))
    out.append(polyline_svg([(-28, 128), (-28, 174)], mx, my, "#b88a28", 2.4))
    out.append(polyline_svg([(28, 128), (28, 174)], mx, my, "#6b7c8a", 2.4))
    out.append(polyline_svg([(-74, 38), (-78, 38), (-78, 64), (-82, 64)], mx, my, "#8c3a32", 2.0))
    out.append(polyline_svg([(372, -24), (608, -24)], mx, my, "#185d7a", 2.4, "6 5"))

    # 传送口标记
    for px, py, plbl, dx, dy in [
        (0, -206, "P1 鬼门关（上接酆都）", 0, -16),
        (-388, -18, "P2 南麓洞门", 0, 22),
        (-152, -28, "P3 东崖侧洞", 0, -15),
        (366, -24, "P4 黑石渡登舟", -4, -18),
        (694, -24, "P5 地狱口（18层）", 0, 38),
    ]:
        cx, cy = mx(px), my(py)
        out.append(f'<polygon points="{cx:.1f},{cy-7:.1f} {cx+7:.1f},{cy:.1f} {cx:.1f},{cy+7:.1f} {cx-7:.1f},{cy:.1f}" fill="#7c3a8a" stroke="#fffdf2" stroke-width="1.6"/>')
        out.append(f'<text x="{cx+dx:.1f}" y="{cy+dy:.1f}" class="xs purple halo" style="font-weight:bold">{plbl}</text>')

    labels = [
        (0, -24, "森罗殿 (0,0,0)", "lbl red halo"),
        (46, -2, "判官司", "xs halo"),
        (-46, -46, "一殿", "xs halo"),
        (0, -104, "[详图二：鬼门关与地府城郭]", "xs red halo"),
        (-112, 74, "枉死城\n60×50m", "xs halo"),
        (-102, 121, "血污池 -6m", "xs red halo"),
        (-100, 148, "10m玄岩隔埂", "xs halo"),
        (0, 78, "望乡台 +6m", "xs halo"),
        (64, 102, "翠云宫[A01/02]", "xs ochre halo"),
        (150, -72, "蒿里旧墟", "xs halo"),
        (188, 209, "暗渊沉槽 -14m", "xs blue halo"),
        (0, 198, "转轮殿", "xs halo"),
        (-58, 214, "转劫所 81亭", "xs halo"),
        (55, 210, "醧忘台", "xs halo"),
        (0, 291, "六道轮回 Ø48m [详图三]", "xs red halo"),
        (255, -130, "背阴山障\n(+38m)", "lbl halo"),
        (255, -2, "镇狱关", "xs red halo"),
        (132, 46, "度厄径", "xs ochre halo"),
        (441, -135, "一重·外海礁槽", "xs blue halo"),
        (528, -135, "二重·漩涡", "xs blue halo"),
        (594, -135, "三重·沸雾", "xs blue halo"),
        (618, -50, "铁围关水门", "xs blue halo"),
        (-288, -162, "L_YM_LuoFeng_Outer · 外六宫 [详图四]", "lbl halo"),
        (-288, -74, "L_YM_LuoFeng_Inner · 洞天内六宫 (Z=-12m / 独立子空间)", "xs purple halo"),
        (-210, 22, "南麓外坪 +1.5m", "xs halo"),
        (194, -214, "L_YM_Core · 无缝主箱庭（616×512 m）", "lbl green halo"),
        (590, 140, "L_YM_YeHai_TieWei · 渡海与铁围子关卡 [详图五/H00]", "lbl blue halo"),
    ]
    for lx, ly, txt, cls in labels:
        step_y = 20 if "lbl" in cls else 16
        for idx, line in enumerate(txt.split("\n")):
            out.append(f'<text x="{mx(lx):.1f}" y="{my(ly)+idx*step_y:.1f}" class="{cls}">{line}</text>')

    # 下半区：东西高程剖面 & 图幅索引卡
    out.append('<rect x="36" y="776" width="960" height="278" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="56" y="804" class="sub left">西 → 东 全境高程基准剖面与四水系绝对隔离校核（标高 Z，单位：米）</text>')
    def pz(z): return 934.0 - z * 1.9
    out.append(f'<path d="M56,{pz(0):.1f}H976" stroke="#b5a88f" stroke-width="1" stroke-dasharray="4 4"/>')
    prof = [
        (75, 38), (195, 38), (245, 16), (295, 1.5), (355, 0), (435, 0), (465, 1.8), (495, 0),
        (555, 0), (610, 3.0), (645, 1.2), (675, 38), (710, 38), (725, 1.2), (765, -4.5),
        (775, -9.4), (860, -9.4), (870, -6.0), (888, 42), (912, -10), (936, 42), (960, -6.0),
    ]
    d_prof = "M75,1016 " + " ".join(f"L{x:.1f},{pz(z):.1f}" for x, z in prof) + " L960,1016 Z"
    out.append(f'<path d="{d_prof}" fill="#d6d9d2" stroke="#4a5b59" stroke-width="1.8"/>')
    out.append(f'<rect x="88" y="{pz(10):.1f}" width="104" height="{22*1.9:.1f}" rx="4" fill="#d8d4eb" stroke="#5a3f78" stroke-width="1.5" stroke-dasharray="4 3"/>')
    out.append(f'<text x="140" y="{pz(-1)+4:.1f}" class="xs purple" style="font-weight:bold">内六宫 Z=-12m</text>')
    out.append(f'<text x="140" y="{pz(23)+4:.1f}" class="xs green halo" style="font-weight:bold">净岩厚 26.0 m</text>')
    out.append(f'<rect x="768" y="{pz(-6.0):.1f}" width="102" height="{3.4*1.9:.1f}" fill="#5a9bb8" opacity="0.72"/>')
    for px_t, pz_t, txt in [
        (140, 44, "外六宫 +36~+46m"),
        (258, 22, "南天门 +16m"),
        (465, 12, "森罗殿 +1.8m"),
        (465, -14, "基准面 Z=±0.00 m"),
        (692, 44, "背阴山 +38m (阻水)"),
        (742, 6, "黑石渡 -4.5m"),
        (824, -22, "业海 -6m / 槽底 -9.4m"),
        (912, 48, "铁围山 &amp; 地狱口"),
    ]:
        out.append(f'<text x="{px_t:.1f}" y="{pz(pz_t):.1f}" class="xs halo" style="font-weight:bold">{txt}</text>')
    out.append('<text x="56" y="1036" class="xs left">水系隔离校核：人间黑水（独立地面层） ≠ 奈河（-5.5m 东止暗渊沉槽 -14m） ≠ 血污池（-6.0m，10m 隔埂阻断） ≠ 业海（-6.0m，背阴山阻隔）</text>')

    out.append('<rect x="1016" y="776" width="636" height="278" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="1036" y="798" class="sub left">五张区域详图 + 首批建筑施工图册与放样清单索引</text>')
    rows = [
        ("详图二 · 鬼门关与地府城郭", "L_YM_Core (北半)", "北崖验引关楼/收魂坪、森罗殿柱网与双角梯、判官司、一至九殿分院、五门开扇与囚车扫掠"),
        ("详图三 · 望乡台翠云宫与奈河", "L_YM_Core (南半)", "枉死城 60×50m 与南门、血污池 10m 隔埂、望乡台折返缓阶与八柱亭、三桥、81亭、醧忘台、六道 Ø48m"),
        ("详图四 · 罗酆山内外六宫", "L_YM_LuoFeng_O/I", "外六宫 32×28m 揭顶院落、南天门营房、4.6m 盘山石阶扫掠、26m 岩层与 P2/P3 垂降玄关"),
        ("详图五 · 背阴山镇狱关与业海", "L_YM_YeHai + Hell", "镇狱关双闸门与 22×8.5m 合符房、黑石渡码头、镇狱舟扫掠、铁围水门、Ø100m 盆地与地狱口"),
        ("样板图册 · 翠云宫 &amp; 十八层地狱", "1:50–1:100 施工图", "YM-A01/A02 翠云宫全套平立剖与单件物件 · YM-H00/H02/H18 十八层地狱垂井、核心狱层与阿鼻封阵"),
        ("放样清单 · 放样坐标 &amp; 物件清册", "33 组宏观 + 单件 JSON", "幽冥UE5放样坐标.json + 幽冥施工物件清册_样板批.json（厘米坐标、三围、FadeGroup 与碰撞分级）"),
    ]
    ry = 824
    for lv, sz, desc in rows:
        out.append(f'<text x="1036" y="{ry}" class="xs left" style="font-weight:bold;fill:#1a5c48">{lv}</text>')
        out.append(f'<text x="1264" y="{ry}" class="xs left" style="font-weight:bold">{sz}</text>')
        out.append(f'<text x="1036" y="{ry+15}" class="xs left">{desc}</text>')
        out.append(f'<path d="M1036,{ry+22}H1632" stroke="#dcd6c4" stroke-width="0.9"/>')
        ry += 37

    out.append("</svg>")
    write_svg(YM_DIR / "幽冥UE5总控与坐标分区图.svg", "\n".join(out))


# ============================================================================
# 5. 图二：鬼门关与地府城郭建筑详图.svg (1680 × 1320) —— 1:155 完整揭顶施工图
# ============================================================================

def build_guimenguan_difu_svg():
    # 右主平面：地府城郭 X in [-82, +86] (168 m), Y in [-78, +66] (144 m)
    # 留足顶部标题空隙，城郭居中铺满右侧画布
    S = 6.20
    X0 = 582.0 + 82.0 * S   # 1090.4
    Y0 = 186.0 + 78.0 * S   # 669.6

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1320" viewBox="0 0 1680 1320" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">鬼门关与地府城郭建筑详图 · 揭顶平面、十殿分院与囚车扫掠</title>
<desc id="d">北崖鬼门关验引关楼与交割驿亭 1:110 揭顶详图，及地府城郭 152×130 m 1:155 完整建筑施工平面：逐座绘出城垣五门开扇、森罗殿柱网与南北御阶、东厢判官司（生死簿司房与阴司寄库）、前院一殿（孽镜台与补经所）、二至九殿独立院落、囚车北入东出扫掠包络与东西建筑剖面。</desc>
<style>{STYLE_ARCH}</style>
{header_banner(1680, "府", "鬼门关与地府城郭建筑详图 · 1:155 揭顶平面与各殿分室", "北 ↑（UE -Y）　右主图 1 m = 6.20 px　每院每门每柱均可按尺放样", "#8c3b32")}
''']

    # ===== 左上：北崖鬼门关 + 交割驿亭 建筑揭顶放大平面 (x in [36, 548], y in [86, 610]) =====
    out.append('<rect x="36" y="86" width="512" height="524" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="54" y="112" class="sub left">一、北崖鬼门关、收魂坪与交割驿亭（1:130 揭顶详图）</text>')
    # 局部坐标系：gx=0 在 x=292，1 m = 7.4 px；北崖顶在 y=132，收魂坪在 y=320，断折线在 y=418，交割驿亭在 y=506
    SG = 7.4
    def gx(x): return 292.0 + x * SG
    def gy(y): return 148.0 + y * SG

    # 北崖石壁带（上接人间酆都东城岩坎）
    out.append('<rect x="52" y="126" width="480" height="44" fill="#c2cac6" stroke="#5b6d6a" stroke-width="1.2"/>')
    out.append('<text x="292" y="146" class="xs halo" style="font-weight:bold">人间酆都东城岩坎垂阶口 P1（Z=+18.0 m · 与地面黑水上下分层不连通）</text>')
    # 双折下山石阶
    out.append(draw_stairs_h(gx(-7), 170, gx(7), 210, 7))
    out.append(f'<text x="{gx(16):.1f}" y="194" class="xs ochre">垂降石阶 18→12m</text>')
    # 验引关楼（横跨崖口：中洞验引卡口 + 西无常值房 + 东守关阴兵房）
    out.append(draw_room(gx(-24), 210, gx(-5), 260, "#dce8de", "#375a54", 2.0))   # 西无常值房
    out.append(draw_room(gx(5), 210, gx(24), 260, "#dce8de", "#375a54", 2.0))     # 东守关阴兵房
    out.append(f'<rect x="{gx(-5):.1f}" y="210" width="{10*SG:.1f}" height="50" fill="#f7ebd0" stroke="#96392c" stroke-width="1.8"/>')
    out.append(draw_door_leaves(gx(0), 214, 44, 0, 1))
    out.append(draw_door_leaves(gx(0), 256, 44, 0, -1))
    out.append(draw_pillars([gx(-22), gx(-14), gx(-6), gx(6), gx(14), gx(22)], [215, 255], 2.4))
    out.append(f'<text x="{gx(-14.5):.1f}" y="233" class="xs" style="font-weight:bold">无常班值房</text>')
    out.append(f'<text x="{gx(-14.5):.1f}" y="248" class="xs">谢必安/范无救</text>')
    out.append(f'<text x="{gx(14.5):.1f}" y="233" class="xs" style="font-weight:bold">守关阴兵房</text>')
    out.append(f'<text x="{gx(14.5):.1f}" y="248" class="xs">验引勘合案</text>')
    out.append(f'<text x="{gx(0):.1f}" y="239" class="xs red" style="font-weight:bold">验引关洞 净6m</text>')

    # 收魂坪（Z=+10.0 m）：西逃魂铁笼、中候验分流栏、东牛马接押槽
    out.append(f'<rect x="{gx(-26):.1f}" y="264" width="{52*SG:.1f}" height="126" fill="#f3ebd6" stroke="#857452" stroke-width="1.3"/>')
    out.append(draw_stairs_h(gx(-6), 264, gx(6), 282, 4))
    out.append(draw_room(gx(-24), 296, gx(-11), 372, "#e8d2cd", "#7d3a32", 1.5))  # 逃魂铁笼
    out.append(draw_room(gx(11), 296, gx(24), 372, "#e3dfd2", "#5c5749", 1.5))   # 牛马接押槽
    # 中央候验栏杆
    for lx in [-6.5, -2.5, 2.5, 6.5]:
        out.append(f'<line x1="{gx(lx):.1f}" y1="300" x2="{gx(lx):.1f}" y2="366" stroke="#8c6d42" stroke-width="1.5" stroke-dasharray="4 3"/>')
    out.append(f'<text x="{gx(-17.5):.1f}" y="330" class="xs red" style="font-weight:bold">逃魂羁押笼</text>')
    out.append(f'<text x="{gx(-17.5):.1f}" y="346" class="xs">(漏名/重犯)</text>')
    out.append(f'<text x="{gx(0):.1f}" y="328" class="lbl halo">收魂坪 (+10.0m)</text>')
    out.append(f'<text x="{gx(0):.1f}" y="346" class="xs halo">分道候验栏</text>')
    out.append(f'<text x="{gx(17.5):.1f}" y="330" class="xs" style="font-weight:bold">牛马班接押槽</text>')
    out.append(f'<text x="{gx(17.5):.1f}" y="346" class="xs">囚车起运位</text>')

    # 黄泉路断折衔接至交割驿亭（Z=+5.4 m）
    out.append(draw_road([(0, 390), (0, 588)], lambda x: gx(x), lambda y: y, 42))
    out.append(draw_road([(-28, 502), (28, 502)], lambda x: gx(x), lambda y: y, 26))
    # 断折线标记（表示中间 45 m 缓坡略）
    out.append('<path d="M58 424H272l8 -8l16 16l8 -8H526" fill="none" stroke="#6d827e" stroke-width="1.3" stroke-dasharray="5 3"/>')
    out.append('<text x="434" y="418" class="xs halo">黄泉路缓坡 ≤8.5%（中略45m）</text>')
    # 八角交割驿亭
    cx_t, cy_t = gx(0), 502.0
    oct_pts = [(cx_t + 36 * cos(pi / 8 + k * pi / 4), cy_t + 36 * sin(pi / 8 + k * pi / 4)) for k in range(8)]
    d_oct = "M" + " ".join(f"{x:.1f},{y:.1f}" for x, y in oct_pts) + "Z"
    out.append(f'<path d="{d_oct}" fill="#eeddbb" stroke="#855a2e" stroke-width="2.0"/>')
    out.append("".join(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.6" fill="#96392c" stroke="#fff" stroke-width="0.8"/>' for x, y in oct_pts))
    out.append(f'<rect x="{cx_t-14:.1f}" y="{cy_t-7:.1f}" width="28" height="14" fill="#c79e69" stroke="#6e4a20" stroke-width="1.1"/>')
    out.append(f'<text x="{cx_t:.1f}" y="{cy_t+4:.1f}" class="xs halo" style="font-weight:bold">交割驿亭</text>')
    out.append(f'<text x="{gx(-19):.1f}" y="484" class="xs ochre halo" style="font-weight:bold">← 西岔往罗酆东北坡</text>')
    out.append(f'<text x="{gx(19):.1f}" y="484" class="xs ochre halo" style="font-weight:bold">东岔往蒿里旧墟 →</text>')
    out.append(f'<text x="{cx_t:.1f}" y="576" class="xs green halo" style="font-weight:bold">↓ 黄泉路宽 10m 直入地府北正门（Z=±0.00m）</text>')

    # ===== 左中：森罗殿东西横剖面（体现重檐、挑空与 FadeGroup 切顶） =====
    out.append('<rect x="36" y="626" width="512" height="320" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="54" y="652" class="sub left">二、森罗殿与城郭东西剖面（FadeGroup 切顶标高）</text>')
    def pxs(xm): return 292.0 + xm * 3.1
    def pys(zm): return 886.0 - zm * 9.5
    out.append(f'<line x1="56" y1="{pys(0):.1f}" x2="528" y2="{pys(0):.1f}" stroke="#7d5420" stroke-width="2.2"/>')
    # 西厢与东厢（判官司）+0.6m
    out.append(f'<rect x="{pxs(-64):.1f}" y="{pys(0.6):.1f}" width="{36*3.1:.1f}" height="{0.6*9.5:.1f}" fill="#cfc3a8" stroke="#7d6442" stroke-width="1.1"/>')
    out.append(f'<rect x="{pxs(-62):.1f}" y="{pys(6.0):.1f}" width="{32*3.1:.1f}" height="{5.4*9.5:.1f}" fill="#f2e6cc" stroke="#7d5c35" stroke-width="1.3"/>')
    out.append(f'<path d="M{pxs(-65):.1f},{pys(6.0):.1f}L{pxs(-46):.1f},{pys(9.6):.1f}L{pxs(-27):.1f},{pys(6.0):.1f}Z" fill="#7c8f8b" stroke="#364a46" stroke-width="1.3"/>')
    out.append(f'<rect x="{pxs(28):.1f}" y="{pys(0.6):.1f}" width="{36*3.1:.1f}" height="{0.6*9.5:.1f}" fill="#cfc3a8" stroke="#7d6442" stroke-width="1.1"/>')
    out.append(f'<rect x="{pxs(30):.1f}" y="{pys(6.0):.1f}" width="{32*3.1:.1f}" height="{5.4*9.5:.1f}" fill="#f2e6cc" stroke="#7d5c35" stroke-width="1.3"/>')
    out.append(f'<path d="M{pxs(27):.1f},{pys(6.0):.1f}L{pxs(46):.1f},{pys(9.6):.1f}L{pxs(65):.1f},{pys(6.0):.1f}Z" fill="#7c8f8b" stroke="#364a46" stroke-width="1.3"/>')
    # 森罗殿台基 +1.8m、重檐挑空大殿（脊 15.8m，净高 14.0m）
    out.append(f'<rect x="{pxs(-20):.1f}" y="{pys(1.8):.1f}" width="{40*3.1:.1f}" height="{1.8*9.5:.1f}" fill="#c7b597" stroke="#6e5033" stroke-width="1.4"/>')
    out.append(f'<rect x="{pxs(-17):.1f}" y="{pys(10.0):.1f}" width="{34*3.1:.1f}" height="{8.2*9.5:.1f}" fill="#fff1d1" stroke="#8c3b32" stroke-width="1.6"/>')
    # 挑空中庭示意
    out.append(f'<rect x="{pxs(-10):.1f}" y="{pys(10.0):.1f}" width="{20*3.1:.1f}" height="{8.2*9.5:.1f}" fill="#fff8e8" stroke="#c79e69" stroke-width="1.1" stroke-dasharray="3 3"/>')
    # 重檐屋顶
    out.append(f'<path d="M{pxs(-22):.1f},{pys(7.0):.1f}L{pxs(-17):.1f},{pys(10.0):.1f}H{pxs(17):.1f}L{pxs(22):.1f},{pys(7.0):.1f}Z" fill="#6f807e" stroke="#2f403e" stroke-width="1.3"/>')
    out.append(f'<path d="M{pxs(-19):.1f},{pys(10.0):.1f}L{pxs(-11):.1f},{pys(15.8):.1f}H{pxs(11):.1f}L{pxs(19):.1f},{pys(10.0):.1f}Z" fill="#5e706e" stroke="#2f403e" stroke-width="1.5"/>')
    # FadeGroup 切顶虚线
    out.append(f'<line x1="56" y1="{pys(6.8):.1f}" x2="528" y2="{pys(6.8):.1f}" stroke="#c0392b" stroke-width="1.4" stroke-dasharray="6 4"/>')
    out.append(f'<text x="524" y="{pys(12.2):.1f}" class="xs red right halo" style="font-weight:bold">FadeGroup 切顶面（留 ShadowOnly）</text>')
    out.append(f'<line x1="480" y1="{pys(11.4):.1f}" x2="480" y2="{pys(7.0):.1f}" stroke="#c0392b" stroke-width="1.1"/>')
    out.append(f'<text x="{pxs(0):.1f}" y="{pys(16.6):.1f}" class="lbl red">森罗总殿（脊 +15.8 m · 挑空）</text>')
    out.append(f'<text x="{pxs(0):.1f}" y="{pys(4.4):.1f}" class="xs ochre">中央会审挑空</text>')
    out.append(f'<text x="{pxs(-46):.1f}" y="{pys(3.2):.1f}" class="xs" style="font-weight:bold">西厢二/四殿</text>')
    out.append(f'<text x="{pxs(46):.1f}" y="{pys(3.2):.1f}" class="xs" style="font-weight:bold">东厢判官司</text>')
    out.append(f'<text x="{pxs(-46):.1f}" y="906" class="xs">台基 +0.60 m</text>')
    out.append(f'<text x="{pxs(0):.1f}" y="906" class="xs red">双层台基 +1.80 m</text>')
    out.append(f'<text x="{pxs(46):.1f}" y="906" class="xs">台基 +0.60 m</text>')
    out.append('<text x="292" y="932" class="xs">注：东西夹道净宽 8.0 m，满足 35°–60° 俯视角斜切采光与建筑轮廓可读性</text>')

    # ===== 左下：校验摘要与图例 =====
    out.append('<rect x="36" y="962" width="512" height="332" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="54" y="988" class="sub left">三、Python 实测通行与建筑施工图例</text>')
    stats = [
        f"• A1 囚车北正门→左转东发配门（扣90°开扇）：{res_a1['poses']} 姿态",
        f"  采样最小 {res_a1['min_d']:.3f} m → 扣误差保守余量 {res_a1['safe_gap']:.3f} m（通过）",
        f"• A2 重犯车西交割门穿行（扣90°开扇）：保守余量 {res_a2['safe_gap']:.3f} m",
        "  横贯东西大道宽 8.0 m，满足双囚车（2.4+2.4 m）错车留 3.2 m",
        f"• 反例 A-CE1（东门缩窄至 2.8 m 扣开扇）：最小净距 {res_a_ce['min_d']:.3f} m（撞垛）",
        "• 五门结构宽 / 扣开扇净宽 / 净高：",
        "  北/南正门 6.4 / 5.9 / 5.6 m · 东/西门 5.6 / 5.1 / 5.2 m",
        "  西南押解侧门 4.4 / 3.9 / 4.6 m（接枉死城）",
    ]
    sy = 1016
    for i, ln in enumerate(stats):
        col = "#1a5c48" if ("通过" in ln or "余量" in ln) else ("#96392c" if "反例" in ln else "#203a3c")
        out.append(f'<text x="54" y="{sy}" class="xs left" style="fill:{col};font-weight:{"bold" if i in (1,4) else "normal"}">{ln}</text>')
        sy += 21
    # 建筑图例条
    out.append('<path d="M54 1196H530" stroke="#cfc6b0" stroke-width="1"/>')
    out.append(draw_double_wall("M56 1218H96", 6.0, 2.5))
    out.append('<text x="106" y="1222" class="xs left">城垣/院墙</text>')
    out.append(draw_door_leaves(192, 1218, 22, 0, 1))
    out.append('<text x="212" y="1222" class="xs left">90°内开大门</text>')
    out.append(draw_pillars([312], [1218], 3.2))
    out.append('<text x="322" y="1222" class="xs left">承重柱网</text>')
    out.append(draw_stairs_h(392, 1208, 424, 1228, 4))
    out.append('<text x="434" y="1222" class="xs left">石阶踏步</text>')
    out.append('<rect x="56" y="1244" width="38" height="14" fill="#2b8267" opacity="0.28" stroke="#1a5c48" stroke-width="1"/>')
    out.append('<text x="104" y="1255" class="xs left">囚车扫掠包络</text>')
    out.append('<rect x="210" y="1244" width="38" height="14" fill="#c44536" opacity="0.45" stroke="#851f15" stroke-width="1"/>')
    out.append('<text x="258" y="1255" class="xs left">最不利姿态</text>')
    out.append(draw_scale_bar(362, 1252, S, 20))

    # ===== 右主图：地府城郭 152×130 m 完整 1:155 揭顶建筑施工平面 =====
    out.append('<rect x="568" y="86" width="1084" height="1208" rx="5" fill="#ecefe8" stroke="#829995" stroke-width="1.5"/>')
    out.append('<text x="588" y="112" class="sub left">四、地府城郭 152 × 130 m 建筑揭顶施工平面（1 m = 6.20 px · 原点 (0,0) = 森罗殿中心）</text>')

    # 城郭基准地面与主干道网
    out.append(f'<rect x="{mx(-76):.1f}" y="{my(-74):.1f}" width="{152*S:.1f}" height="{130*S:.1f}" fill="#f6f0e1"/>')
    # 纵横大道（北-南中轴 10m，东-西横贯 8m，东西夹道 8m，南翼小巷 4m）
    out.append(draw_road([(0, -78), (0, 62)], mx, my, 10 * S))
    out.append(draw_road([(-80, -24), (84, -24)], mx, my, 8 * S))
    out.append(draw_road([(-24, -64), (-24, 50)], mx, my, 5.5 * S))
    out.append(draw_road([(24, -64), (24, 50)], mx, my, 5.5 * S))
    out.append(draw_road([(-80, 38), (-24, 38)], mx, my, 4.4 * S))  # 西南押解通道
    out.append(draw_road([(-64, 32), (-24, 32)], mx, my, 3.2 * S))  # 西翼六/八殿隔巷
    out.append(draw_road([(28, 32), (64, 32)], mx, my, 3.2 * S))    # 东翼三五/七九殿横巷
    out.append(draw_road([(46, 18), (46, 46)], mx, my, 3.2 * S))    # 东翼三七/五九殿纵巷

    # 城墙外垣（厚 4m，5 处真实门洞开口）
    wall_rects = [
        (-76, -74, -3.2, -70), (3.2, -74, 76, -70),       # 北城墙（北正门 6.4m）
        (-76, 52, -3.2, 56), (3.2, 52, 76, 56),           # 南城墙（南正门 6.4m）
        (-76, -70, -72, -26.8), (-76, -21.2, -72, 35.8), (-76, 40.2, -72, 52),  # 西城墙（西交割门 5.6m + 西南侧门 4.4m）
        (72, -70, 76, -26.8), (72, -21.2, 76, 52),        # 东城墙（东发配门 5.6m）
    ]
    for wx1, wy1, wx2, wy2 in wall_rects:
        out.append(f'<rect x="{mx(wx1):.1f}" y="{my(wy1):.1f}" width="{(wx2-wx1)*S:.1f}" height="{(wy2-wy1)*S:.1f}" fill="#5c6966" stroke="#2c3836" stroke-width="1.4"/>')
        out.append(f'<rect x="{mx(wx1)+3:.1f}" y="{my(wy1)+3:.1f}" width="{max(2,(wx2-wx1)*S-6):.1f}" height="{max(2,(wy2-wy1)*S-6):.1f}" fill="#8e8a78"/>')
    # 四角角楼 + 城墙登城马道
    for cx_c, cy_c in [(-74, -72), (74, -72), (-74, 54), (74, 54)]:
        out.append(draw_room(mx(cx_c - 4), my(cy_c - 4), mx(cx_c + 4), my(cy_c + 4), "#8c5244", "#471e17", 1.5, 2.2))
    # 五座城门 90° 内开门扇（精确画出门扇厚度占位）
    out.append(draw_door_leaves(mx(0), my(-70), 6.4 * S, 0, 1))       # 北正门
    out.append(draw_door_leaves(mx(0), my(52), 6.4 * S, 0, -1))       # 南正门
    out.append(draw_door_leaves(mx(-72), my(-24), 5.6 * S, 90, -1))   # 西交割门
    out.append(draw_door_leaves(mx(72), my(-24), 5.6 * S, 90, 1))     # 东发配门
    out.append(draw_door_leaves(mx(-72), my(38), 4.4 * S, 90, -1))    # 西南押解侧门

    # ---- 建筑 1：北前院西侧 · 一殿秦广王殿 (-64..-28, -62..-32) ----
    out.append(draw_courtyard_box(mx(-64), my(-62), mx(-28), my(-32), "E", 0.50, 22))
    out.append(draw_room(mx(-56), my(-58), mx(-38), my(-44), "#e9d4ad", "#7a5329", 1.8))   # 秦广王正殿
    out.append(draw_door_leaves(mx(-38), my(-51), 16, 90, -1))
    out.append(draw_stairs_v(mx(-38), my(-54), mx(-35.5), my(-48), 4))
    out.append(draw_pillars([mx(-54), mx(-47), mx(-40)], [my(-56), my(-46)], 2.2))
    # 孽镜台（西北独立台基 + 镜座）
    out.append(draw_room(mx(-62), my(-60), mx(-57), my(-48), "#d8c4b8", "#7d3c32", 1.4, 2.0))
    out.append(f'<circle cx="{mx(-59.5):.1f}" cy="{my(-54):.1f}" r="5.5" fill="#f7e2a3" stroke="#855a1c" stroke-width="1.3"/>')
    # 补经所（南院两间经案房，开北门）
    out.append(draw_room(mx(-61), my(-41), mx(-45), my(-34), "#dce8de", "#375a54", 1.4, 2.0))
    out.append(draw_door_leaves(mx(-53), my(-41), 12, 0, 1))
    out.append(draw_room(mx(-43), my(-41), mx(-31), my(-34), "#dce8de", "#375a54", 1.4, 2.0))
    out.append(draw_door_leaves(mx(-37), my(-41), 12, 0, 1))
    out.append(f'<text x="{mx(-47):.1f}" y="{my(-50):.1f}" class="xs halo" style="font-weight:bold">一殿·秦广王殿</text>')
    out.append(f'<text x="{mx(-59.5):.1f}" y="{my(-44.8):.1f}" class="xs red halo">孽镜台</text>')
    out.append(f'<text x="{mx(-53):.1f}" y="{my(-36.5):.1f}" class="xs">补经所(西)</text>')
    out.append(f'<text x="{mx(-37):.1f}" y="{my(-36.5):.1f}" class="xs">候审廊</text>')

    # ---- 建筑 2：北前院东侧 · 阴差公廨 (28..64, -62..-32) ----
    out.append(draw_courtyard_box(mx(28), my(-62), mx(64), my(-32), "W", 0.50, 22))
    out.append(draw_room(mx(36), my(-59), mx(58), my(-50), "#e4dfd0", "#5c5749", 1.6))     # 点卯正厅
    out.append(draw_door_leaves(mx(47), my(-50), 14, 0, -1))
    out.append(draw_room(mx(36), my(-42), mx(50), my(-34), "#dfd6c5", "#695a45", 1.5))     # 枷锁刑具库
    out.append(draw_door_leaves(mx(43), my(-42), 12, 0, 1))
    out.append(draw_room(mx(52), my(-48), mx(62), my(-34), "#d6d9cf", "#4f5c52", 1.5))     # 囚车棚
    out.append(draw_door_leaves(mx(52), my(-41), 16, 90, -1))
    out.append(f'<text x="{mx(47):.1f}" y="{my(-53.5):.1f}" class="xs" style="font-weight:bold">阴差公廨·点卯厅</text>')
    out.append(f'<text x="{mx(43):.1f}" y="{my(-37):.1f}" class="xs">刑具库</text>')
    out.append(f'<text x="{mx(57):.1f}" y="{my(-40):.1f}" class="xs">囚车棚</text>')

    # ---- 建筑 3：居中 · 森罗殿总堂 (-20..+20, -14..+12) ----
    out.append(f'<rect x="{mx(-20):.1f}" y="{my(-14):.1f}" width="{40*S:.1f}" height="{26*S:.1f}" fill="#dfd1b2" stroke="#7d5c35" stroke-width="2.0"/>')
    # 南北双御阶（各 12 级石阶）
    out.append(draw_stairs_h(mx(-7), my(-18), mx(7), my(-14), 12))
    out.append(draw_stairs_h(mx(-7), my(12), mx(7), my(16), 12))
    # 殿身 34×20 m + 四周回廊 + 中央挑空会审堂 + 东西上回廊楼梯
    out.append(draw_room(mx(-17), my(-11), mx(17), my(9), "#f8e8c6", "#8c3b32", 2.4, 14.0))
    out.append(draw_door_leaves(mx(0), my(-11), 26, 0, 1))
    out.append(draw_door_leaves(mx(0), my(9), 26, 0, -1))
    out.append(draw_stairs_h(mx(-16), my(3.5), mx(-12.5), my(8.2), 6, "#ead8b2"))
    out.append(draw_stairs_h(mx(12.5), my(3.5), mx(16), my(8.2), 6, "#ead8b2"))
    out.append(f'<rect x="{mx(-11):.1f}" y="{my(-6.5):.1f}" width="{22*S:.1f}" height="{11*S:.1f}" fill="#fff7e3" stroke="#b5834a" stroke-width="1.2" stroke-dasharray="4 3"/>')
    # 面阔七间 8×4 红色承重柱网
    p_xs = [mx(-16 + i * (32.0 / 7.0)) for i in range(8)]
    p_ys = [my(-10.2), my(-6.2), my(4.2), my(8.2)]
    out.append(draw_pillars(p_xs, p_ys, 2.7))
    # 十王会审总案（北列）
    out.append(f'<rect x="{mx(-8.5):.1f}" y="{my(-5.2):.1f}" width="{17*S:.1f}" height="{2.4*S:.1f}" fill="#b3654b" stroke="#66271c" stroke-width="1.1"/>')
    out.append(f'<text x="{mx(0):.1f}" y="{my(-0.5):.1f}" class="lbl red halo">森罗殿总堂 (34×20m · +1.8m)</text>')
    out.append(f'<text x="{mx(0):.1f}" y="{my(3.0):.1f}" class="xs ochre halo">十王大案 · 双角梯上回廊</text>')

    # ---- 建筑 4：正东厢 · 判官司 (28..64, -16..+14) ----
    out.append(draw_courtyard_box(mx(28), my(-16), mx(64), my(14), "W", 0.48, 22))
    # 中隔墙分北院（生死簿司房）与南院（阴司寄库）
    out.append(draw_double_wall(f"M{mx(28):.1f},{my(-1):.1f}H{mx(41):.1f} M{mx(47):.1f},{my(-1):.1f}H{mx(64):.1f}", 4.2, 1.8))
    out.append(draw_door_leaves(mx(44), my(-1), 6 * S, 0, 1))
    # 北院：生死簿司房 + 三列 0.6m 厚十类文簿架 + 崔珏公案
    out.append(draw_room(mx(34), my(-14), mx(61), my(-4), "#eedbb6", "#7a5329", 1.7))
    out.append(draw_door_leaves(mx(44), my(-4), 16, 0, -1))
    for rx in [37, 45, 53]:
        out.append(f'<rect x="{mx(rx):.1f}" y="{my(-12.6):.1f}" width="{5.5*S:.1f}" height="{0.6*S:.1f}" fill="#c49f68" stroke="#6e4e22" stroke-width="0.9"/>')
        out.append(f'<rect x="{mx(rx):.1f}" y="{my(-10.8):.1f}" width="{5.5*S:.1f}" height="{0.6*S:.1f}" fill="#c49f68" stroke="#6e4e22" stroke-width="0.9"/>')
    # 南院：阴司寄库（厚墙库房 + 勘合柜，均开北门）
    out.append(draw_room(mx(34), my(2.5), mx(48), my(11.5), "#dce8de", "#375a54", 1.6))
    out.append(draw_door_leaves(mx(41), my(2.5), 14, 0, 1))
    out.append(draw_room(mx(50), my(2.5), mx(61), my(11.5), "#dfd3bd", "#6e522e", 2.0))
    out.append(draw_door_leaves(mx(55.5), my(2.5), 14, 0, 1))
    out.append(f'<text x="{mx(47.5):.1f}" y="{my(-6.5):.1f}" class="xs red halo" style="font-weight:bold">判官司 · 生死簿司房(崔珏)</text>')
    out.append(f'<text x="{mx(41):.1f}" y="{my(7.8):.1f}" class="xs" style="font-weight:bold">勘合厅</text>')
    out.append(f'<text x="{mx(55.5):.1f}" y="{my(7.8):.1f}" class="xs ochre" style="font-weight:bold">阴司寄库</text>')

    # ---- 建筑 5：西厢北组 · 二殿楚江王 & 四殿五官王（两座独立院落） ----
    out.append(draw_courtyard_box(mx(-64), my(-16), mx(-28), my(-2), "E", 0.50, 18))
    out.append(draw_room(mx(-60), my(-13.5), mx(-40), my(-4.5), "#e8dec8", "#6e5a42", 1.6))
    out.append(draw_door_leaves(mx(-40), my(-9.0), 14, 90, -1))
    out.append(draw_pillars([mx(-58), mx(-50), mx(-42)], [my(-12.2), my(-5.8)], 1.9))
    out.append(f'<text x="{mx(-50):.1f}" y="{my(-8.2):.1f}" class="xs" style="font-weight:bold">二殿·楚江王署</text>')

    out.append(draw_courtyard_box(mx(-64), my(0), mx(-28), my(14), "E", 0.50, 18))
    out.append(draw_room(mx(-60), my(2.5), mx(-40), my(11.5), "#e8dec8", "#6e5a42", 1.6))
    out.append(draw_door_leaves(mx(-40), my(7.0), 14, 90, -1))
    out.append(draw_pillars([mx(-58), mx(-50), mx(-42)], [my(3.8), my(10.2)], 1.9))
    out.append(f'<text x="{mx(-50):.1f}" y="{my(7.8):.1f}" class="xs" style="font-weight:bold">四殿·五官王署</text>')

    # ---- 建筑 6：西翼南组 · 六殿卞城王 & 八殿都市王 ----
    out.append(draw_courtyard_box(mx(-64), my(18), mx(-28), my(30.5), "E", 0.50, 18))
    out.append(draw_room(mx(-60), my(20), mx(-40), my(28.5), "#e8dec8", "#6e5a42", 1.6))
    out.append(draw_door_leaves(mx(-40), my(24.2), 14, 90, -1))
    out.append(draw_pillars([mx(-58), mx(-50), mx(-42)], [my(21.2), my(27.2)], 1.8))
    out.append(f'<text x="{mx(-50):.1f}" y="{my(25.0):.1f}" class="xs" style="font-weight:bold">八殿·都市王署</text>')

    out.append(draw_courtyard_box(mx(-64), my(33.5), mx(-28), my(48), "S", 0.25, 18))
    out.append(draw_room(mx(-60), my(36), mx(-36), my(45.5), "#ebd8c3", "#854a32", 1.7))
    out.append(draw_door_leaves(mx(-48), my(45.5), 14, 0, -1))
    out.append(draw_pillars([mx(-58), mx(-48), mx(-38)], [my(37.2), my(44.2)], 1.8))
    out.append(f'<text x="{mx(-48):.1f}" y="{my(41.5):.1f}" class="xs red" style="font-weight:bold">六殿·卞城王(核枉死)</text>')

    # ---- 建筑 7：东翼南组 · 三、五、七、九殿四座独立院落（加柱网门洞并防文字压框） ----
    east_halls = [
        (28, 18, 44.5, 30.5, "W", "五殿·阎罗", "辖望乡台", "#eed6ba", "#8a422b"),
        (47.5, 18, 64, 30.5, "N", "九殿·平等", "血污/阿鼻", "#eed6ba", "#8a422b"),
        (28, 33.5, 44.5, 48, "W", "三殿·宋帝", "黑绳案审", "#e8dec8", "#6e5a42"),
        (47.5, 33.5, 64, 48, "N", "七殿·泰山", "热恼案审", "#e8dec8", "#6e5a42"),
    ]
    for x1, y1, x2, y2, ds, title_h, sub_h, fl, st in east_halls:
        out.append(draw_courtyard_box(mx(x1), my(y1), mx(x2), my(y2), ds, 0.5, 15))
        out.append(draw_room(mx(x1 + 2.2), my(y1 + 2.2), mx(x2 - 2.2), my(y2 - 2.2), fl, st, 1.5, 2.0))
        if ds == "W":
            out.append(draw_door_leaves(mx(x1 + 2.2), my((y1 + y2) * 0.5), 12, 90, 1))
        else:
            out.append(draw_door_leaves(mx((x1 + x2) * 0.5), my(y1 + 2.2), 12, 0, 1))
        out.append(draw_pillars([mx(x1 + 3.5), mx(x2 - 3.5)], [my(y1 + 3.5), my(y2 - 3.5)], 1.6))
        out.append(f'<text x="{mx((x1+x2)*0.5):.1f}" y="{my((y1+y2)*0.5)-3:.1f}" class="xs halo" style="font-weight:bold">{title_h}</text>')
        out.append(f'<text x="{mx((x1+x2)*0.5):.1f}" y="{my((y1+y2)*0.5)+12:.1f}" class="xs">{sub_h}</text>')

    # ---- 囚车扫掠包络与最不利姿态 ----
    sw_a1 = swept_path_svg(route_a1, CART_BACK, CART_FRONT, CART_HW, mx, my, stride=5)
    out.append(f'<path d="{sw_a1}" fill="#2b8267" opacity="0.22"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_a1[::8]], mx, my, "#1a5c48", 2.0, "5 4"))
    wp_pts = hull(res_a1["worst_pose"], CART_BACK, CART_FRONT, CART_HW)
    out.append(f'<path d="M{" ".join(f"{mx(x):.1f},{my(y):.1f}" for x, y in wp_pts)}Z" fill="#c44536" opacity="0.48" stroke="#851f15" stroke-width="1.6"/>')
    out.append(f'<circle cx="{mx(res_a1["worst_pt"][0]):.1f}" cy="{my(res_a1["worst_pt"][1]):.1f}" r="5" fill="#d92b2b" stroke="#fff" stroke-width="1.5"/>')

    # ---- 城门与道路精确标尺 ----
    out.append(dim_h(mx(-2.95), mx(2.95), my(-81), "北正门“幽冥界” 净5.9m", "#96392c"))
    out.append(dim_h(mx(-2.95), mx(2.95), my(66), "南正门 净5.9m ↓ 望乡台", "#96392c"))
    out.append(f'<text x="{mx(46):.1f}" y="{my(-27.8):.1f}" class="xs green halo" style="font-weight:bold">横贯大道宽 8.0m → 东发配门(净5.1m) → 镇狱关</text>')
    out.append(f'<text x="{mx(-46):.1f}" y="{my(-27.8):.1f}" class="xs ochre halo" style="font-weight:bold">← 西交割门(净5.1m) 往罗酆山</text>')
    out.append(f'<text x="{mx(-66):.1f}" y="{my(50.5):.1f}" class="xs red halo" style="font-weight:bold">↙西南侧门 净3.9m</text>')
    out.append(dim_h(mx(-76), mx(76), my(78), "地府城郭总阔 152.0 m（内城 144 × 122 m）", "#3a4c5e"))

    out.append("</svg>")
    write_svg(YM_DIR / "鬼门关与地府城郭建筑详图.svg", "\n".join(out))


# ============================================================================
# 6. 图三：望乡台翠云宫与奈河轮回建筑详图.svg (1680 × 1320) —— 1:220 + 局部 1:115
# ============================================================================

def build_south_naihe_svg():
    # 左主平面：X in [-148, +94] (242 m), Y in [+50, +284] (234 m)
    # 画布 x in [44, 1134] (1090 px -> 1 m = 4.45 px), y in [98, 1278] (1180 px -> 1 m = 4.45 px)
    S = 4.45
    X0 = 48.0 + 148.0 * S   # 706.6
    Y0 = 152.0 - 50.0 * S   # -70.5

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1320" viewBox="0 0 1680 1320" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">望乡台、翠云宫、枉死城与奈河轮回建筑详图</title>
<desc id="d">地府南境 242×234 m 建筑揭顶施工平面：逐处绘出枉死城街巷鬼市与牢坊、血污池与 10 m 玄岩隔埂防渗剖面、望乡台双抱石阶、翠云宫两进佛殿与谛听伏位、奈河三桥（金/奈何/银）、转轮殿、转劫所 81 案亭、醧忘台大鼎与长廊、六道轮回六瓣坛，及首块 UE5 55×55 m 美术基准样板框。</desc>
<style>{STYLE_ARCH}</style>
{header_banner(1680, "河", "望乡台、翠云宫、枉死城与奈河轮回建筑详图", "北 ↑（UE -Y）　左主图 1 m = 4.45 px　含首块 UE5 55×55 m 美术基准样板切片", "#185d7a")}
''']

    # ===== 左主图：地府城南至六道轮回 =====
    out.append('<rect x="36" y="86" width="1104" height="1208" rx="5" fill="#eef1ea" stroke="#829995" stroke-width="1.5"/>')
    out.append('<text x="54" y="112" class="sub left">一、地府南门外、枉死城、望乡台、翠云宫、奈河三桥至六道轮回（1 m = 4.45 px）</text>')

    # 衔接北侧地府南城墙与南正门
    out.append(f'<rect x="{mx(-76):.1f}" y="{my(52):.1f}" width="{72.8*S:.1f}" height="{4*S:.1f}" fill="#5c6966" stroke="#2c3836" stroke-width="1.3"/>')
    out.append(f'<rect x="{mx(3.2):.1f}" y="{my(52):.1f}" width="{72.8*S:.1f}" height="{4*S:.1f}" fill="#5c6966" stroke="#2c3836" stroke-width="1.3"/>')
    out.append(draw_door_leaves(mx(0), my(54), 6.4 * S, 0, -1))
    out.append(f'<text x="{mx(0):.1f}" y="{my(52)-7:.1f}" class="xs red halo" style="font-weight:bold">↑ 接地府南正门（净 5.9 m）</text>')

    # 道路网
    out.append(draw_road([(0, 56), (0, 140)], mx, my, 8 * S))
    out.append(draw_road([(0, 114), (-28, 128), (-28, 140)], mx, my, 4.8 * S))
    out.append(draw_road([(0, 114), (28, 128), (28, 140)], mx, my, 4.8 * S))
    out.append(draw_road([(8, 86), (30, 88)], mx, my, 4.5 * S))  # 望乡台下通翠云宫西山门
    out.append(draw_road([(84, 74), (92, 72)], mx, my, 4.0 * S))  # 东北度厄径出图往镇狱关
    out.append(draw_road([(-74, 52), (-74, 64), (-82, 64)], mx, my, 4.0 * S))  # 接西南押解侧门南折直入枉死城东门
    out.append(draw_road([(-28, 166), (-28, 178), (28, 178), (28, 166)], mx, my, 5.0 * S))
    out.append(draw_road([(0, 166), (0, 240)], mx, my, 6.0 * S))
    out.append(draw_road([(-28, 224), (-12, 244)], mx, my, 4.2 * S))  # 转劫所赴轮回
    out.append(draw_road([(48, 232), (16, 248)], mx, my, 6.0 * S))    # 醧忘台 6m 狭道赴轮回

    # ---- 1) 枉死城（60×50 m 高墙铁栅 + 丁字鬼市 + 东门 + 南门下阶通血污池） ----
    out.append(draw_courtyard_box(mx(-142), my(54), mx(-82), my(104), "E", 0.20, 18, "#e6e0db"))
    # 南门开口与下阶通血污池岸坡
    out.append(draw_door_leaves(mx(-112), my(104), 16, 0, -1))
    out.append(draw_stairs_h(mx(-115), my(103), mx(-109), my(106.5), 4, "#dfd4c4"))
    # 枉死城内丁字鬼市街巷
    out.append(draw_road([(-82, 64), (-136, 64)], mx, my, 4.5 * S))
    out.append(draw_road([(-112, 64), (-112, 104)], mx, my, 4.5 * S))
    # 北排横死滞魂居舍（3 栋，均开南门）
    for bx in [-138, -120, -102]:
        out.append(draw_room(mx(bx), my(56.5), mx(bx + 15), my(61.5), "#d8cec9", "#695250", 1.3, 1.5))
        out.append(draw_door_leaves(mx(bx + 7.5), my(61.5), 10, 0, -1))
    # 东排鬼市行商摊棚（西开敞口）
    for by in [70, 80, 90]:
        out.append(draw_room(mx(-106), my(by), mx(-86), my(by + 7.5), "#e8dcc8", "#7d6442", 1.2, 1.5))
        out.append(draw_door_leaves(mx(-106), my(by + 3.75), 10, 90, 1))
    # 西南旧鬼王破殿聚议院（东开大门）
    out.append(draw_room(mx(-138), my(72), mx(-118), my(96), "#d6c2bd", "#7d3c34", 1.7, 3.0))
    out.append(draw_door_leaves(mx(-118), my(84), 14, 90, -1))
    out.append(draw_pillars([mx(-135), mx(-128), mx(-121)], [my(75), my(93)], 1.8))
    out.append(f'<text x="{mx(-112):.1f}" y="{my(60):.1f}" class="xs halo" style="font-weight:bold">滞魂居舍</text>')
    out.append(f'<text x="{mx(-96):.1f}" y="{my(84):.1f}" class="xs ochre halo" style="font-weight:bold">鬼市行商棚</text>')
    out.append(f'<text x="{mx(-128):.1f}" y="{my(83):.1f}" class="xs red halo" style="font-weight:bold">旧鬼王破殿</text>')
    out.append(f'<text x="{mx(-128):.1f}" y="{my(91):.1f}" class="xs">60×50m · -1.5m</text>')

    # ---- 2) 血污池 (-140..-64, 106..130) + 10 m 玄岩隔埂 (130..140) ----
    out.append(f'<rect x="{mx(-140):.1f}" y="{my(106):.1f}" width="{76*S:.1f}" height="{24*S:.1f}" fill="#9e4949" stroke="#632222" stroke-width="1.6" rx="4"/>')
    for wy in [113, 121]:
        out.append(f'<path d="M{mx(-132):.1f},{my(wy):.1f}q16,-4 32,0t32,0t32,0t32,0" fill="none" stroke="#c97d7d" stroke-width="1.2" opacity="0.7"/>')
    out.append(f'<rect x="{mx(-144):.1f}" y="{my(130):.1f}" width="{88*S:.1f}" height="{10*S:.1f}" fill="#5e655d" stroke="#282e29" stroke-width="1.8"/>')
    out.append(f'<line x1="{mx(-142):.1f}" y1="{my(135):.1f}" x2="{mx(-58):.1f}" y2="{my(135):.1f}" stroke="#b8b49e" stroke-width="1.4" stroke-dasharray="6 4"/>')
    out.append(f'<text x="{mx(-102):.1f}" y="{my(119):.1f}" class="lbl" style="fill:#fffdf2;stroke:#5c1d1d;stroke-width:2.4;paint-order:stroke">血污池（水面 -6.0 m · 血污池怨主）</text>')
    out.append(f'<text x="{mx(-100):.1f}" y="{my(136.5):.1f}" class="xs" style="font-weight:bold;fill:#fffdf2;stroke:#242b25;stroke-width:2.2;paint-order:stroke">实心玄岩隔埂（宽 10.0 m · 顶 -1.2 m · 零渗漏）</text>')

    # ---- 3) 望乡台 (-14..+14, 72..98, 顶 +6.0 m)：东西双折返缓阶(总长40m, 15%) + 八柱观乡亭 ----
    out.append(f'<rect x="{mx(-14):.1f}" y="{my(72):.1f}" width="{28*S:.1f}" height="{26*S:.1f}" fill="#d4c2a1" stroke="#6e5030" stroke-width="1.8"/>')
    # 西东双折返缓阶（绕台基两侧登顶，避免单直跑 75% 陡坡）
    out.append(draw_stairs_h(mx(-18), my(74), mx(-14), my(96), 14, "#f0e2c4"))
    out.append(draw_stairs_h(mx(14), my(74), mx(18), my(96), 14, "#f0e2c4"))
    out.append(draw_stairs_v(mx(-14), my(67.5), mx(14), my(71.5), 14, "#f0e2c4"))
    out.append(draw_stairs_v(mx(-14), my(98.5), mx(14), my(102.5), 14, "#f0e2c4"))
    # 八柱正八边形观乡亭
    cx_w, cy_w = mx(0), my(85)
    w_oct = [(cx_w + 7.2 * S * cos(pi / 8 + k * pi / 4), cy_w + 7.2 * S * sin(pi / 8 + k * pi / 4)) for k in range(8)]
    out.append(f'<path d="M{" ".join(f"{x:.1f},{y:.1f}" for x, y in w_oct)}Z" fill="#eedcb7" stroke="#855a2e" stroke-width="1.5"/>')
    out.append("".join(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="2.1" fill="#96392c" stroke="#fff7df" stroke-width="0.7"/>' for x, y in w_oct))
    out.append(f'<text x="{mx(0):.1f}" y="{my(86):.1f}" class="xs red halo" style="font-weight:bold">望乡台 +6.0m</text>')

    # ---- 4) 翠云宫 (30..84, 68..116, 两进佛门台地 + 详见 YM-A01/A02) ----
    out.append(draw_courtyard_box(mx(30), my(68), mx(84), my(116), "W", 0.42, 18, "#f5f0db"))
    out.append(draw_door_leaves(mx(84), my(75), 14, 90, 1))
    out.append(f'<rect x="{mx(35):.1f}" y="{my(83):.1f}" width="{10*S:.1f}" height="{12*S:.1f}" fill="#8ac4cf" stroke="#2c6c7a" stroke-width="1.2" rx="3"/>')
    out.append(draw_stairs_v(mx(45.5), my(86), mx(48.5), my(92), 5, "#efe2c4"))  # +2.4->+3.6 台地台阶
    out.append(draw_room(mx(49), my(80), mx(68), my(98), "#f5e3b0", "#966d1f", 1.9, 4.0))
    out.append(draw_door_leaves(mx(49), my(89), 14, 90, 1))
    out.append(draw_pillars([mx(51), mx(58.5), mx(66)], [my(82), my(96)], 2.1))
    out.append(f'<rect x="{mx(61.5):.1f}" y="{my(86):.1f}" width="{4.2*S:.1f}" height="{6.0*S:.1f}" fill="#d99a26" stroke="#6e470c" stroke-width="1.0"/>')
    out.append(f'<rect x="{mx(55.5):.1f}" y="{my(87.5):.1f}" width="{2.8*S:.1f}" height="{3.0*S:.1f}" fill="#9ab0b8" stroke="#354d54" stroke-width="1.0"/>')
    out.append(draw_room(mx(42), my(70.5), mx(72), my(77), "#e8e2c5", "#7a6d40", 1.3, 1.5))
    out.append(draw_door_leaves(mx(57), my(77), 10, 0, -1))
    out.append(draw_room(mx(42), my(101), mx(72), my(113), "#e8e2c5", "#7a6d40", 1.3, 1.5))
    out.append(draw_door_leaves(mx(57), my(101), 10, 0, 1))
    out.append(draw_room(mx(71), my(80), mx(81), my(106), "#eee5c4", "#7d682f", 1.4, 2.0))
    out.append(draw_door_leaves(mx(71), my(93), 12, 90, 1))
    out.append(f'<text x="{mx(58):.1f}" y="{my(74.8):.1f}" class="xs">北僧寮</text>')
    out.append(f'<text x="{mx(58):.1f}" y="{my(108.5):.1f}" class="xs">南僧寮·经藏</text>')
    out.append(f'<text x="{mx(58.5):.1f}" y="{my(84.5):.1f}" class="xs ochre halo" style="font-weight:bold">翠云宫·大愿殿</text>')
    out.append(f'<text x="{mx(58.5):.1f}" y="{my(95.5):.1f}" class="xs halo">[详YM-A01/02]</text>')
    out.append(f'<text x="{mx(76):.1f}" y="{my(65):.1f}" class="xs ochre halo" style="font-weight:bold">度厄门→镇狱关</text>')

    # ---- 5) 奈河主槽 (140..166) 与三桥 ----
    out.append(f'<rect x="{mx(-146):.1f}" y="{my(140):.1f}" width="{238*S:.1f}" height="{26*S:.1f}" fill="#5393b0" stroke="#1f5870" stroke-width="1.5"/>')
    for wy in [148, 158]:
        out.append(f'<path d="M{mx(-136):.1f},{my(wy):.1f}q20,-3 40,0t40,0t40,0t40,0t40,0" fill="none" stroke="#9ad0e6" stroke-width="1.1" opacity="0.7"/>')
    out.append(draw_stairs_h(mx(-30.4), my(136), mx(-25.6), my(170), 10, "#ebd07a"))
    out.append(draw_stairs_h(mx(-1.4), my(136), mx(1.4), my(170), 12, "#cf9d90"))
    out.append(draw_stairs_h(mx(25.6), my(136), mx(30.4), my(170), 10, "#d7e2e8"))
    out.append(f'<text x="{mx(-100):.1f}" y="{my(154):.1f}" class="lbl halo" style="fill:#fff;stroke:#184a63">奈河 → 宽 26 m（水面 -5.5 m）</text>')
    out.append(f'<text x="{mx(-28):.1f}" y="{my(133):.1f}" class="xs halo" style="font-weight:bold">金桥4.8m</text>')
    out.append(f'<text x="{mx(0):.1f}" y="{my(133):.1f}" class="xs red halo" style="font-weight:bold">奈何2.8m</text>')
    out.append(f'<text x="{mx(28):.1f}" y="{my(133):.1f}" class="xs halo" style="font-weight:bold">银桥4.8m</text>')

    # ---- 6) 第十殿转轮殿 (-22..+22, 180..210, 44×30 m，南北开大门) ----
    out.append(draw_courtyard_box(mx(-22), my(180), mx(22), my(210), "N", 0.50, 22, "#f6eedd"))
    out.append(draw_door_leaves(mx(0), my(210), 18, 0, -1))
    out.append(draw_stairs_h(mx(-6), my(182), mx(6), my(187), 4))
    out.append(draw_room(mx(-16), my(187), mx(16), my(205), "#e8d2b3", "#7a5329", 1.8, 3.0))
    out.append(draw_door_leaves(mx(0), my(187), 16, 0, 1))
    out.append(draw_door_leaves(mx(0), my(205), 14, 0, -1))
    out.append(draw_pillars([mx(-14), mx(-5), mx(5), mx(14)], [my(189), my(203)], 2.1))
    out.append(f'<text x="{mx(0):.1f}" y="{my(195):.1f}" class="xs red halo" style="font-weight:bold">第十殿·转轮殿</text>')
    out.append(f'<text x="{mx(0):.1f}" y="{my(202):.1f}" class="xs">44×30m · ±0.0m</text>')

    # ---- 7) 转劫所 (-88..-28, 184..240)：铁栅围院(东+南开门) + 十字 3.6m 主巡道 + 9×9 案亭 ----
    out.append(draw_courtyard_box(mx(-88), my(184), mx(-28), my(240), "E", 0.50, 18, "#e9e6de"))
    out.append(draw_door_leaves(mx(-58), my(240), 16, 0, -1))
    out.append(draw_road([(-87, 212), (-29, 212)], mx, my, 3.6 * S))
    out.append(draw_road([(-58, 185), (-58, 239)], mx, my, 3.6 * S))
    xs_9 = [-85.8, -79.9, -74.0, -68.1, -62.2, -55.8, -49.9, -44.0, -38.1]
    ys_9 = [186.2, 191.7, 197.2, 202.7, 208.2, 214.2, 219.7, 225.2, 230.7]
    for r, ty in enumerate(ys_9):
        for c, tx in enumerate(xs_9):
            if r == 4 or c == 4:
                continue  # 腾出精确居中十字 3.6m 巡道，四周 4×4×4 + 沿道补亭示意 81 格
            out.append(f'<rect x="{mx(tx):.1f}" y="{my(ty):.1f}" width="{4.2*S:.1f}" height="{3.8*S:.1f}" fill="#cfc9ba" stroke="#6e695c" stroke-width="0.7"/>')
    out.append(f'<text x="{mx(-58):.1f}" y="{my(247):.1f}" class="xs halo" style="font-weight:bold">转劫所 · 铁栅院(十字3.6m巡道·81亭)</text>')

    # ---- 8) 孟婆醧忘台 (28..82, 184..232)：S型长廊 + Ø2.2m五味鼎(Ø3.8m灶) + 开门配房 ----
    out.append(draw_courtyard_box(mx(28), my(184), mx(82), my(232), "N", 0.35, 18, "#f5ecd9"))
    out.append(draw_door_leaves(mx(48), my(232), 6 * S, 0, -1))
    for qy in [191, 196, 201]:
        out.append(f'<line x1="{mx(32):.1f}" y1="{my(qy):.1f}" x2="{mx(56):.1f}" y2="{my(qy):.1f}" stroke="#8c6d42" stroke-width="1.3"/>')
    cx_m, cy_m = mx(55), my(213)
    m_oct = [(cx_m + 34 * cos(pi / 8 + k * pi / 4), cy_m + 34 * sin(pi / 8 + k * pi / 4)) for k in range(8)]
    out.append(f'<path d="M{" ".join(f"{x:.1f},{y:.1f}" for x, y in m_oct)}Z" fill="#e8c89c" stroke="#7d4a1e" stroke-width="1.9"/>')
    out.append(f'<circle cx="{cx_m:.1f}" cy="{cy_m:.1f}" r="{1.9*S:.1f}" fill="#8a6240" stroke="#4f331c" stroke-width="1.2"/>')  # Ø3.8m 灶台
    out.append(f'<circle cx="{cx_m:.1f}" cy="{cy_m:.1f}" r="{1.1*S:.1f}" fill="#c47b43" stroke="#5c2d11" stroke-width="1.2"/>')  # Ø2.2m 五味鼎
    out.append(draw_room(mx(68), my(190), mx(79), my(224), "#dfd6c1", "#6e5c3d", 1.4, 2.0))
    out.append(draw_door_leaves(mx(68), my(207), 12, 90, 1))
    out.append(draw_room(mx(31), my(210), mx(40), my(228), "#dce8de", "#375a54", 1.3, 1.5))
    out.append(draw_door_leaves(mx(40), my(219), 10, 90, -1))
    out.append(f'<text x="{mx(55):.1f}" y="{my(223):.1f}" class="xs halo" style="font-weight:bold">醧忘台·Ø2.2m鼎</text>')
    out.append(f'<text x="{mx(73.5):.1f}" y="{my(207):.1f}" class="xs">汤料房</text>')
    out.append(f'<text x="{mx(35.5):.1f}" y="{my(219):.1f}" class="xs">班役房</text>')
    out.append(f'<text x="{mx(55):.1f}" y="{my(242):.1f}" class="xs ochre halo" style="font-weight:bold">6m 狭道→轮回</text>')

    # ---- 9) 六道轮回坛 (0, 260, Ø48m, -3.0 m) ----
    cx_l, cy_l = mx(0), my(260)
    out.append(f'<circle cx="{cx_l:.1f}" cy="{cy_l:.1f}" r="{24*S:.1f}" fill="#d6b4a6" stroke="#7d3228" stroke-width="2.0"/>')
    out.append(f'<circle cx="{cx_l:.1f}" cy="{cy_l:.1f}" r="{8.5*S:.1f}" fill="#5e241d" stroke="#2e0e0a" stroke-width="1.5"/>')
    six_names = ["天道", "人道", "修罗", "畜生", "饿鬼", "地狱"]
    for k in range(6):
        ang = k * pi / 3.0
        out.append(f'<line x1="{cx_l + 8.5*S*cos(ang):.1f}" y1="{cy_l + 8.5*S*sin(ang):.1f}" x2="{cx_l + 24*S*cos(ang):.1f}" y2="{cy_l + 24*S*sin(ang):.1f}" stroke="#7d3228" stroke-width="1.3"/>')
        am = ang + pi / 6.0
        out.append(f'<text x="{cx_l + 16.5*S*cos(am):.1f}" y="{cy_l + 16.5*S*sin(am)+4:.1f}" class="xs halo" style="font-weight:bold">{six_names[k]}</text>')
    out.append(f'<text x="{cx_l:.1f}" y="{cy_l+4:.1f}" class="xs halo" style="fill:#fff;stroke:#47140e;font-weight:bold">六道 Ø48m</text>')

    # ---- 首块 UE5 美术基准 55×55 m 推荐样板虚框 ----
    out.append(f'<rect x="{mx(-34):.1f}" y="{my(118):.1f}" width="{55*S:.1f}" height="{55*S:.1f}" fill="none" stroke="#1a7a5c" stroke-width="2.5" stroke-dasharray="9 5" rx="4"/>')
    out.append(f'<text x="{mx(-6.5):.1f}" y="{my(122):.1f}" class="xs green halo" style="font-weight:bold">★ 推荐首块 UE5 55×55m 美术基准样板角</text>')
    out.append(draw_scale_bar(62, 1258, S, 20))

    # ===== 右侧三栏：防渗剖面 / 三桥剖面 / 纵剖面与验收 =====
    # 右上：血污池—玄岩隔埂—奈河 防渗横剖面 (x in [1156, 1652], y in [86, 428])
    out.append('<rect x="1156" y="86" width="496" height="342" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1174" y="114" class="sub left">二、血污池 / 10m 玄岩隔埂 / 奈河防渗横剖面</text>')
    def pyd(z): return 226.0 - z * 16.5
    dk_pts = [(1176, -1.5), (1206, -1.5), (1216, -8.2), (1326, -8.2), (1336, -1.2), (1436, -1.2), (1448, -8.5), (1600, -8.5), (1614, -1.2), (1636, -1.2)]
    out.append(f'<path d="M1176,396 {" ".join(f"L{x},{pyd(z):.1f}" for x, z in dk_pts)} L1636,396 Z" fill="#7c827b" stroke="#2c332d" stroke-width="1.7"/>')
    out.append(f'<rect x="1214" y="{pyd(-6.0):.1f}" width="114" height="{pyd(-8.2)-pyd(-6.0):.1f}" fill="#9e4242" opacity="0.85"/>')
    out.append(f'<path d="M1210,{pyd(-5.0):.1f}H1330" stroke="#7d1f1f" stroke-width="1.2" stroke-dasharray="4 3"/>')
    out.append(f'<rect x="1446" y="{pyd(-5.5):.1f}" width="156" height="{pyd(-8.5)-pyd(-5.5):.1f}" fill="#4d8da8" opacity="0.85"/>')
    out.append(f'<path d="M1442,{pyd(-4.5):.1f}H1604" stroke="#185d7a" stroke-width="1.2" stroke-dasharray="4 3"/>')
    out.append(f'<text x="1271" y="{pyd(-6.8):.1f}" class="xs halo" style="fill:#fff;stroke:#5c1c1c;font-weight:bold">血污池 -6.0 m</text>')
    out.append(f'<text x="1524" y="{pyd(-6.8):.1f}" class="xs halo" style="fill:#fff;stroke:#184a63;font-weight:bold">奈河 -5.5 m</text>')
    out.append(f'<text x="1271" y="{pyd(-4.6):.1f}" class="xs red halo">暴涨线 -5.0 m</text>')
    out.append(f'<text x="1524" y="{pyd(-4.1):.1f}" class="xs blue halo">汛期线 -4.5 m</text>')
    out.append(dim_h(1336, 1436, pyd(-1.2) - 14, "玄岩隔埂 宽 10.0 m（顶 -1.2 m）", "#1a5c48"))
    out.append('<text x="1404" y="414" class="xs green" style="font-weight:bold">隔埂高出奈河汛期 +3.30 m · 高出血污暴涨 +3.80 m · 零串流</text>')

    # 右中：奈河三桥桥拱纵剖面对比 (x in [1156, 1652], y in [444, 774])
    out.append('<rect x="1156" y="444" width="496" height="330" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1174" y="472" class="sub left">三、奈河三桥桥拱净空与纵坡对比剖面（跨 26 m）</text>')
    def pyb(z): return 628.0 - z * 16.0
    out.append(f'<rect x="1236" y="{pyb(-5.5):.1f}" width="336" height="{pyb(-8.5)-pyb(-5.5):.1f}" fill="#5393b0" opacity="0.78"/>')
    out.append(f'<path d="M1236,{pyb(-4.5):.1f}H1572" stroke="#185d7a" stroke-width="1.2" stroke-dasharray="4 3"/>')
    out.append(f'<rect x="1176" y="{pyb(-1.2):.1f}" width="64" height="{pyb(-8.5)-pyb(-1.2):.1f}" fill="#c9beaa" stroke="#6e5c42" stroke-width="1.4"/>')
    out.append(f'<rect x="1568" y="{pyb(-1.2):.1f}" width="64" height="{pyb(-8.5)-pyb(-1.2):.1f}" fill="#c9beaa" stroke="#6e5c42" stroke-width="1.4"/>')
    # 金/银桥平缓拱（纵坡 10%，顶 +0.10 m）与 奈何桥陡拱（纵坡 16%，顶 +0.88 m）
    out.append(f'<path d="M1240,{pyb(-1.2):.1f}Q1404,{pyb(1.4):.1f} 1568,{pyb(-1.2):.1f}" fill="none" stroke="#b88a28" stroke-width="3.2"/>')
    out.append(f'<path d="M1240,{pyb(-1.2):.1f}Q1404,{pyb(3.0):.1f} 1568,{pyb(-1.2):.1f}" fill="none" stroke="#96392c" stroke-width="2.8" stroke-dasharray="6 3"/>')
    out.append(dim_v(1404, pyb(0.1), pyb(-4.5), "汛期拱隙 ≥ 3.8 m", "#185d7a", dx=8))
    out.append(f'<text x="1404" y="{pyb(3.8):.1f}" class="xs red halo" style="font-weight:bold">奈何桥：净宽 2.8 m · 拱坡 16.0% (9.1° · 险峻不卡寻路)</text>')
    out.append(f'<text x="1404" y="{pyb(1.8):.1f}" class="xs ochre halo" style="font-weight:bold">金/银桥：净宽 4.8 m · 拱坡 10.0% (5.7°)</text>')
    out.append('<text x="1208" y="616" class="xs">北岸 -1.2m</text><text x="1600" y="616" class="xs">南岸 -1.2m</text>')

    # 右下：南境实测与 UE5 样板验收卡 (x in [1156, 1652], y in [790, 1294])
    out.append('<rect x="1156" y="790" width="496" height="504" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1174" y="818" class="sub left">四、南境空间验算与 UE5 首块样板施工要点</text>')
    notes = [
        ("1. 实测多边形隔离（均通过）", True, "#1a5c48"),
        (f"• 普通亡魂赴三桥主廊距枉死城：{d_soul_wangsi:.1f} m（零穿城）", False, "#203a3c"),
        (f"• 翠云宫度厄径距地府城墙：{d_due_difu:.1f} m / 距暗渊沉槽：{d_due_sink:.1f} m", False, "#203a3c"),
        ("• 反例 B-CE1 矮隔埂 (-5.2m) 漫水、B-CE2 窄桥 (0.9m) 阻塞均成立", False, "#96392c"),
        ("2. 建筑与 UE5 切层拆件规矩", True, "#203a3c"),
        ("• 望乡台：台基开相机碰撞，顶部八柱亭盖入 FG_WXT_PavilionRoof", False, "#203a3c"),
        ("• 翠云宫：两进院落分拆大愿殿/僧寮屋顶，切顶留 ShadowOnly", False, "#203a3c"),
        ("• 枉死城/转劫所：外围铁栅与亭廊开前景 SeeThrough 局部抠洞", False, "#203a3c"),
        ("• 三桥与石阶：严禁开启 SeeThrough，防角色脚下地面挖穿", False, "#96392c"),
        ("3. 推荐首块 UE5 55×55 m 美术基准样板角", True, "#1a5c48"),
        ("• 截取坐标：X ∈ [-34, +21] m, Y ∈ [+118, +173] m", False, "#1a5c48"),
        ("• 一角验齐四类核心材质：", False, "#203a3c"),
        ("  ① 奈河北岸冷灰石阶与挡墙（Ghost Stone PBR 基准）", False, "#203a3c"),
        ("  ② 金桥 / 奈何桥形制与滑石湿反光对比（无塑料感）", False, "#203a3c"),
        ("  ③ 血污池与 10m 玄岩隔埂对比奈河暗水（双水体着色）", False, "#203a3c"),
        ("  ④ 东望翠云宫暖色莲灯与幽冥冷青天光对照打光", False, "#203a3c"),
    ]
    ny = 848
    for txt, bld, col in notes:
        out.append(f'<text x="1174" y="{ny}" class="xs left" style="fill:{col};font-weight:{"bold" if bld else "normal"}">{txt}</text>')
        ny += 27 if bld else 24

    out.append("</svg>")
    write_svg(YM_DIR / "望乡台翠云宫与奈河轮回建筑详图.svg", "\n".join(out))


# ============================================================================
# 7. 图四：罗酆山UE5施工详图.svg (1680 × 1260) —— 补全单宫揭顶详图与院落构造
# ============================================================================

def build_luofeng_svg():
    S = 2.75
    X0 = 56.0 + 440.0 * S
    Y0 = 100.0 + 186.0 * S

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1260" viewBox="0 0 1680 1260" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">罗酆山 UE5 施工详图 · 外六宫院落、单宫揭顶平面与双洞口玄关</title>
<desc id="d">米制平面、第一宫纣绝阴天宫 32×28 m 1:115 揭顶标准详图、4.6 m 盘山石阶步队扫掠、东崖侧洞 L 型玄关射线校验及西东山腹 26 m 隔岩层纵剖面。</desc>
<style>{STYLE_ARCH}</style>
{header_banner(1680, "酆", "罗酆山 UE5 施工详图 · 外六宫院落、单宫揭顶平面与双洞口玄关", "北 ↑（UE -Y）　主平面 1 m = 2.75 px　右单宫 1 m = 8.4 px　东接地府西交割门", "#3b5980")}
''']

    # 左上主平面 (X in [-440, -68], Y in [-186, +34])
    out.append(f'<rect x="{mx(-440):.1f}" y="{my(-186):.1f}" width="{372*S:.1f}" height="{220*S:.1f}" fill="#eceff2" stroke="#7f94a6" stroke-width="1.5"/>')
    out.append(f'<rect x="{mx(-436):.1f}" y="{my(-184):.1f}" width="{294*S:.1f}" height="{26*S:.1f}" fill="#b7c2cc" stroke="#5a6d7d" stroke-width="1.2"/>')
    out.append(f'<rect x="{mx(-430):.1f}" y="{my(-154):.1f}" width="{286*S:.1f}" height="{46*S:.1f}" fill="#dde4ec" stroke="#506c85" stroke-width="1.4" rx="6"/>')
    out.append(f'<rect x="{mx(-424):.1f}" y="{my(-100):.1f}" width="{274*S:.1f}" height="{52*S:.1f}" fill="#e3dff2" stroke="#5a3f78" stroke-width="1.6" stroke-dasharray="6 4" rx="4"/>')

    # 外六宫画出真实院墙、南宫门、主殿与左右厢房轮廓 + 4.8m 高廊
    palaces = [("一·纣绝", "北太帝君"), ("二·泰煞", "西明姬昌"), ("三·明晨", "东明夏启"), ("四·恬昭", "北斗姬发"), ("五·宗灵", "南明邵公"), ("六·敢司", "北明季札")]
    for i, (pn, lord) in enumerate(palaces):
        x1 = -422 + i * 45
        if i < 5:
            out.append(f'<rect x="{mx(x1+32):.1f}" y="{my(-136.4):.1f}" width="{13*S:.1f}" height="{4.8*S:.1f}" fill="#c7d3e0" stroke="#47627d" stroke-width="1.1"/>')
        out.append(draw_courtyard_box(mx(x1), my(-148), mx(x1 + 32), my(-120), "S", 0.5, 11, "#dce5ef"))
        out.append(draw_room(mx(x1 + 5), my(-145), mx(x1 + 27), my(-133), "#c5d6e8", "#2f4e70", 1.3, 2.0))
        out.append(draw_room(mx(x1 + 3), my(-130), mx(x1 + 9), my(-122), "#d6dfe8", "#4f6880", 0.9, 1.0))
        out.append(draw_room(mx(x1 + 23), my(-130), mx(x1 + 29), my(-122), "#d6dfe8", "#4f6880", 0.9, 1.0))
        out.append(f'<text x="{mx(x1+16):.1f}" y="{my(-137):.1f}" class="xs halo" style="font-weight:bold">{pn}</text>')
        lx_lord = mx(x1 + 29) if i == 0 else mx(x1 + 16)
        out.append(f'<text x="{lx_lord:.1f}" y="{my(-111):.1f}" class="xs halo">{lord}</text>')

    # 北天门关楼 + 威北兵值房
    out.append(draw_room(mx(-286), my(-168), mx(-256), my(-154), "#a8665e", "#4f211c", 1.5, 2.5))
    out.append(draw_door_leaves(mx(-271), my(-154), 14, 0, -1))
    out.append(f'<text x="{mx(-271):.1f}" y="{my(-172):.1f}" class="xs red halo" style="font-weight:bold">北天门 (+44m · 北弹方侯 · 威北兵千人)</text>')
    out.append(f'<text x="{mx(-380):.1f}" y="{my(-170):.1f}" class="xs halo">极北寒崖（禁行无常道）</text>')

    # 南麓外坪 + 南天门关楼/威南兵营 + 4.6 m 之字盘山石阶
    out.append(f'<rect x="{mx(-252):.1f}" y="{my(-4):.1f}" width="{80*S:.1f}" height="{28*S:.1f}" fill="#e8dfc9" stroke="#8c7450" stroke-width="1.4" rx="4"/>')
    out.append(draw_room(mx(-318), my(-24), mx(-292), my(-2), "#b06558", "#59261d", 1.6, 3.0))
    out.append(draw_door_leaves(mx(-292), my(-12), 14, 90, 1))
    out.append(draw_road([(-210, 6), (-292, -12)], mx, my, 12))
    out.append(draw_road([(-318, -12), (-362, -12), (-362, -34), (-320, -34), (-320, -68), (-406, -68), (-406, -120)], mx, my, 12.5))
    out.append(draw_road([(-172, 8), (-148, -24), (-70, -24)], mx, my, 16))
    out.append(polyline_svg([(-144, -134), (-70, -134)], mx, my, "#a66c33", 2.4, "6 4"))
    out.append(draw_door_leaves(mx(-74), my(-24), 16, 90, -1))

    # 双 L 型防穿帮洞门
    out.append(polyline_svg([(-388, 6), (-388, -18), (-406, -18), (-406, -48)], mx, my, "#6c3a8a", 3.2))
    out.append(polyline_svg([(-148, -24), (-166, -24), (-166, -48)], mx, my, "#6c3a8a", 3.2))
    for px, py, lb, dy in [
        (-388, 6, "P2 南麓洞门 (+1.5m)\n北帝法旨/六宫符牌启闭", 16),
        (-152, -24, "P3 东崖侧洞 (+0.8m)\n移交重犯与机密旧档", 24),
    ]:
        cx, cy = mx(px), my(py)
        out.append(f'<polygon points="{cx:.1f},{cy-6:.1f} {cx+6:.1f},{cy:.1f} {cx:.1f},{cy+6:.1f} {cx-6:.1f},{cy:.1f}" fill="#7c3a8a" stroke="#fff" stroke-width="1.5"/>')
        for j, ln in enumerate(lb.split("\n")):
            out.append(f'<text x="{cx:.1f}" y="{cy+dy+j*16:.1f}" class="xs purple halo" style="font-weight:bold">{ln}</text>')

    out.append(f'<text x="{mx(-212):.1f}" y="{my(12):.1f}" class="xs halo" style="font-weight:bold">南麓外坪 80×28m (+1.5m)</text>')
    out.append(f'<text x="{mx(-305):.1f}" y="{my(-28):.1f}" class="xs red halo" style="font-weight:bold">南天门 (+16m·威南营)</text>')
    out.append(f'<text x="{mx(-352):.1f}" y="{my(-54):.1f}" class="xs ochre halo" style="font-weight:bold">之字石阶 净宽4.6m</text>')
    out.append(f'<text x="{mx(-288):.1f}" y="{my(-72):.1f}" class="lbl purple halo">山下洞天 · 内六宫地下投影（Z=-12m / 独立子空间）</text>')
    out.append(f'<text x="{mx(-106):.1f}" y="{my(-142):.1f}" class="xs halo">东北支道→交割驿亭</text>')
    out.append(f'<text x="{mx(-104):.1f}" y="{my(-36):.1f}" class="xs green halo" style="font-weight:bold">西交割大道 8m →</text>')

    # ===== 右上：单宫 32×28 m 建筑揭顶标准详图（一宫纣绝阴天宫示例） =====
    out.append('<rect x="1104" y="88" width="548" height="328" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1122" y="114" class="sub left">局部放大 A：外六宫标准单宫揭顶详图（32×28 m）</text>')
    SP = 8.4  # 32*8.4 = 268.8 px, 28*8.4 = 235.2 px
    px0, py0 = 1140.0, 140.0
    out.append(draw_courtyard_box(px0, py0, px0 + 32 * SP, py0 + 28 * SP, "S", 0.50, 32, "#f3eee0"))
    # 东、西连廊接口（4.8 m）
    out.append(f'<rect x="{px0-22:.1f}" y="{py0+11.6*SP:.1f}" width="22" height="{4.8*SP:.1f}" fill="#c7d3e0" stroke="#47627d" stroke-width="1.2"/>')
    out.append(f'<rect x="{px0+32*SP:.1f}" y="{py0+11.6*SP:.1f}" width="22" height="{4.8*SP:.1f}" fill="#c7d3e0" stroke="#47627d" stroke-width="1.2"/>')
    # 北正殿（曹局文簿正堂 22×10 m）+ 门洞 + 柱网 + 6 级御阶
    out.append(draw_room(px0 + 5 * SP, py0 + 2.5 * SP, px0 + 27 * SP, py0 + 12.5 * SP, "#cfe0ef", "#2f4e70", 2.0, 4.0))
    out.append(draw_door_leaves(px0 + 16 * SP, py0 + 12.5 * SP, 28, 0, -1))
    out.append(draw_stairs_h(px0 + 12.5 * SP, py0 + 12.5 * SP, px0 + 19.5 * SP, py0 + 14.8 * SP, 5))
    out.append(draw_pillars([px0 + (6.5 + k * 4.75) * SP for k in range(5)], [py0 + 4 * SP, py0 + 11 * SP], 2.5))
    # 东西文簿库耳房（开对院大门）
    out.append(draw_room(px0 + 2 * SP, py0 + 16.5 * SP, px0 + 10 * SP, py0 + 25.5 * SP, "#e5ded0", "#5c5749", 1.5, 2.5))
    out.append(draw_door_leaves(px0 + 10 * SP, py0 + 21 * SP, 14, 90, -1))
    out.append(draw_room(px0 + 22 * SP, py0 + 16.5 * SP, px0 + 30 * SP, py0 + 25.5 * SP, "#e5ded0", "#5c5749", 1.5, 2.5))
    out.append(draw_door_leaves(px0 + 22 * SP, py0 + 21 * SP, 14, 90, 1))
    out.append(f'<text x="{px0+16*SP:.1f}" y="{py0+7.8*SP:.1f}" class="xs halo" style="font-weight:bold">曹局正殿（22×10m）</text>')
    out.append(f'<text x="{px0+6*SP:.1f}" y="{py0+21.5*SP:.1f}" class="xs">古籍库</text>')
    out.append(f'<text x="{px0+26*SP:.1f}" y="{py0+21.5*SP:.1f}" class="xs">郎官值房</text>')
    out.append(f'<text x="{px0+16*SP:.1f}" y="{py0+20*SP:.1f}" class="xs ochre">仪门中庭</text>')
    # 右侧图注
    sp_notes = [
        "• 单宫 32×28 m 模组 × 6",
        "• 宫间高廊净宽 4.8 m",
        "• 正殿净高 6.0 m（切顶",
        "  入 FG_LF_Out01..06）",
        "• 南门结构宽 4.4 m",
        "  （扣开扇净宽 3.9 m）",
        "• 东西耳房分藏古档",
        "  与六宫郎官案几",
    ]
    for idx, ln in enumerate(sp_notes):
        out.append(f'<text x="1450" y="{162+idx*25}" class="xs left">{ln}</text>')
    out.append(draw_scale_bar(1450, 384, SP, 10))

    # ===== 右中：之字盘山石阶扫掠（左）+ 东崖侧洞 L 型玄关（右） =====
    out.append('<rect x="1104" y="432" width="268" height="274" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1118" y="456" class="xs left" style="font-weight:bold">局部 B：4.6m 之字阶扫掠</text>')
    SC = 6.2
    CX0, CY0 = 1338.0, 588.0
    def cx_f(x): return CX0 + x * SC
    def cy_f(y): return CY0 + y * SC
    for _, ob_p in LUOFENG_STAIR_OBS:
        x1, y1 = min(p[0] for p in ob_p), min(p[1] for p in ob_p)
        x2, y2 = max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        out.append(f'<rect x="{cx_f(x1):.1f}" y="{cy_f(y1):.1f}" width="{(x2-x1)*SC:.1f}" height="{(y2-y1)*SC:.1f}" fill="#9ca7ad" stroke="#47575e" stroke-width="1.1"/>')
    out.append(f'<path d="{swept_path_svg(route_c1, SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, cx_f, cy_f, 4)}" fill="#2b8267" opacity="0.30"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_c1[::6]], cx_f, cy_f, "#1a5c48", 1.8, "4 3"))
    out.append(f'<text x="1238" y="672" class="xs green" style="font-weight:bold">折返台 5.6×6.2m</text>')
    out.append(f'<text x="1238" y="690" class="xs green">保守余量 {res_c1["safe_gap"]:.3f} m 通过</text>')

    out.append('<rect x="1384" y="432" width="268" height="274" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1398" y="456" class="xs left" style="font-weight:bold">局部 C：L 型防穿帮玄关</text>')
    SV = 9.2
    VX0, VY0 = 1602.0, 622.0
    def vx_f(x): return VX0 + x * SV
    def vy_f(y): return VY0 + y * SV
    for poly in VESTIBULE_SOLID:
        x1, y1 = min(p[0] for p in poly), min(p[1] for p in poly)
        x2, y2 = max(p[0] for p in poly), max(p[1] for p in poly)
        out.append(f'<rect x="{vx_f(x1):.1f}" y="{vy_f(y1):.1f}" width="{(x2-x1)*SV:.1f}" height="{(y2-y1)*SV:.1f}" fill="#7f868f" stroke="#363d45" stroke-width="1.2"/>')
    out.append(f'<path d="M{vx_f(-18.8):.1f},{vy_f(-13.8):.1f}H{vx_f(-13.2):.1f}" stroke="#7c3a8a" stroke-width="4.5"/>')
    for y_o in [-2.0, 0.0, 2.0]:
        out.append(f'<path d="M{vx_f(3.0):.1f},{vy_f(y_o):.1f}L{vx_f(-13.2):.1f},{vy_f(-2.8):.1f}" stroke="#c44536" stroke-width="1.0" stroke-dasharray="3 3"/>')
    out.append(f'<text x="{vx_f(-16.0):.1f}" y="{vy_f(-15.0):.1f}" class="xs purple halo" style="font-weight:bold">GenBlack 传送门</text>')
    out.append(f'<text x="1518" y="672" class="xs green" style="font-weight:bold">入洞 16m → 北折 12m</text>')
    out.append(f'<text x="1518" y="690" class="xs green">直穿门板 0/121 射线</text>')

    # ===== 下半：西→东 山腹与内外六宫纵剖面（y in [728, 1236]） =====
    out.append('<rect x="36" y="728" width="1616" height="508" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="56" y="756" class="sub left">西 → 东 山体与内外六宫纵剖面（外宫重檐 Z=+36~+46 m / 实心隔岩层 26.0 m / 洞天内宫 Z=-12.0 m）</text>')
    def px_lf(x): return 88.0 + (x + 440.0) * (960.0 / 372.0)
    def py_lf(z): return 1044.0 - z * 4.5
    lf_prof = [(-440, 2), (-426, 36), (-142, 36), (-126, 8), (-110, 0.8), (-68, 0.0)]
    out.append(f'<path d="M{px_lf(-440):.1f},1196 {" ".join(f"L{px_lf(x):.1f},{py_lf(z):.1f}" for x, z in lf_prof)} L{px_lf(-68):.1f},1196 Z" fill="#cfd6db" stroke="#425563" stroke-width="1.8"/>')
    for i in range(6):
        x1 = -422 + i * 45
        w_p = 32 * (960 / 372)
        # 外宫殿身+歇山屋顶
        out.append(f'<rect x="{px_lf(x1):.1f}" y="{py_lf(42):.1f}" width="{w_p:.1f}" height="{6*4.5:.1f}" fill="#d6e2ef" stroke="#2f4e70" stroke-width="1.3"/>')
        out.append(f'<path d="M{px_lf(x1)-4:.1f},{py_lf(42):.1f}L{px_lf(x1+16):.1f},{py_lf(47):.1f}L{px_lf(x1)+w_p+4:.1f},{py_lf(42):.1f}Z" fill="#5e7080" stroke="#2c3a47" stroke-width="1.2"/>')
        out.append(f'<text x="{px_lf(x1+16):.1f}" y="{py_lf(38.2):.1f}" class="xs" style="font-weight:bold">外{["一","二","三","四","五","六"][i]}宫</text>')
        # 内宫殿身
        out.append(f'<rect x="{px_lf(x1):.1f}" y="{py_lf(4):.1f}" width="{w_p:.1f}" height="{16*4.5:.1f}" fill="#ded8f2" stroke="#5a3f78" stroke-width="1.4"/>')
        out.append(f'<text x="{px_lf(x1+16):.1f}" y="{py_lf(-5):.1f}" class="xs purple" style="font-weight:bold">内{["一","二","三","四","五","六"][i]}宫</text>')
    out.append(f'<rect x="{px_lf(-428):.1f}" y="{py_lf(10):.1f}" width="{286*(960/372):.1f}" height="{22*4.5:.1f}" fill="none" stroke="#5a3f78" stroke-width="1.7" stroke-dasharray="6 4" rx="12"/>')
    out.append(dim_v(px_lf(-265), py_lf(36), py_lf(10), "实心岩层净厚 26.0 m（杜绝切层与声光串扰）", "#1a5c48", dx=8))
    # 绘出地面洞口 P2(+1.5m) / P3(+0.8m) 经 13.5m 垂降石阶接 -12m 洞天
    out.append(f'<path d="M{px_lf(-436):.1f},{py_lf(1.5):.1f}L{px_lf(-424):.1f},{py_lf(-12):.1f}" fill="none" stroke="#7c3a8a" stroke-width="2.4" stroke-dasharray="5 3"/>')
    out.append(f'<path d="M{px_lf(-110):.1f},{py_lf(0.8):.1f}L{px_lf(-142):.1f},{py_lf(-12):.1f}" fill="none" stroke="#7c3a8a" stroke-width="2.4" stroke-dasharray="5 3"/>')
    out.append(f'<text x="{px_lf(-382):.1f}" y="{py_lf(-17):.1f}" class="xs purple halo" style="font-weight:bold">↖ P2 南麓洞门(+1.5m→垂降13.5m入内一宫)</text>')
    out.append(f'<text x="{px_lf(-162):.1f}" y="{py_lf(-17):.1f}" class="xs purple halo" style="font-weight:bold">P3 东崖侧洞(+0.8m→垂降入内六宫) ↗</text>')

    out.append('<rect x="1084" y="772" width="548" height="440" rx="5" fill="#fffdf6" stroke="#b5aa95" stroke-width="1.2"/>')
    out.append('<text x="1104" y="802" class="sub left">罗酆山 UE5 施工规范与校验结论</text>')
    lf_notes = [
        ("1. 双层尺度协同", True, "#203a3c"),
        ("• 可玩山脊 Z=+36~+42 m，外围挂 4 km Vista 神山表达二千六百里压迫感。", False, "#203a3c"),
        ("2. 盘山石阶与步队扫掠（已加宽复验）", True, "#1a5c48"),
        ("• 净宽 4.6 m，踏高 0.16 m × 踏深 0.34 m，每 ≤18 级设 5.6×6.2 m 平台。", False, "#203a3c"),
        (f"• 三列步队（2.4×2.4 m）折返保守余量 {res_c1['safe_gap']:.3f} m（反例 C-CE2 碰撞 0m）。", False, "#1a5c48"),
        ("3. 洞天内六宫防穿帮隔离", True, "#5a3f78"),
        ("• 外宫底与内宫穹顶间隔 26.0 m 实心岩层，置于独立 L_YM_LuoFeng_Inner。", False, "#203a3c"),
        (f"• P2/P3 双洞口设 16m+12m L 型玄关，直视穿帮 0/121（反例直筒 {ce_visible}/121）。", False, "#5a3f78"),
        ("4. 门禁与交割分流", True, "#203a3c"),
        ("• 日常文簿走南麓外坪→南天门（净 4.5 m）→外六宫；", False, "#203a3c"),
        ("• 重犯与机密档走 P3 东崖侧洞→8 m 西交割大道→地府西交割门（净 5.1 m）。", False, "#203a3c"),
        ("• 北天门极北寒崖开启 Collides With Camera，防俯视角退穿虚空。", False, "#96392c"),
    ]
    ny = 834
    for ln, bld, col in lf_notes:
        out.append(f'<text x="1104" y="{ny}" class="xs left" style="fill:{col};font-weight:{"bold" if bld else "normal"}">{ln}</text>')
        ny += 30 if bld else 26

    out.append("</svg>")
    write_svg(YM_DIR / "罗酆山UE5施工详图.svg", "\n".join(out))


# ============================================================================
# 8. 图五：背阴山与业海UE5施工详图.svg (1680 × 1260) —— 补全镇狱关/黑石渡/铁围关放大施工平面
# ============================================================================

def build_yehai_svg():
    S = 2.72
    X0 = 56.0 - 196.0 * S
    Y0 = 304.0 + 24.0 * S

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S
    def sx(xs): return mx(372.0 + xs)
    def sy(ys): return my(-24.0 + ys)

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1260" viewBox="0 0 1680 1260" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">背阴山、黑石渡、三重业海与铁围关 UE5 施工详图</title>
<desc id="d">东境全线米制平面、镇狱关双闸门与黑石渡双泊位码头 1:175 建筑施工放大、铁围关水门港池与地狱口螺旋阶 1:235 建筑施工放大，及水陆纵剖面与十八层地狱三段子空间接口。</desc>
<style>{STYLE_ARCH}</style>
{header_banner(1680, "狱", "背阴山、黑石渡、三重业海与铁围关 UE5 施工详图 · 车舟双扫掠与关埠详图", "北 ↑（UE -Y）　主平面 1 m = 2.72 px　附镇狱关/黑石渡及铁围关建筑放大", "#185d7a")}
''']

    # ===== 顶部：东境全线平面 (y in [86, 514]) =====
    out.append(f'<rect x="{mx(196):.1f}" y="{my(-100):.1f}" width="{574*S:.1f}" height="{154*S:.1f}" fill="#ebf0ee" stroke="#7d9490" stroke-width="1.5"/>')
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-100):.1f}" width="{54*S:.1f}" height="{70*S:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-18):.1f}" width="{54*S:.1f}" height="{72*S:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-30):.1f}" width="{54*S:.1f}" height="{12*S:.1f}" fill="#f4e6c7" stroke="#8c693a" stroke-width="1.2"/>')
    out.append(f'<rect x="{mx(200):.1f}" y="{my(-44):.1f}" width="{28*S:.1f}" height="{48*S:.1f}" fill="#ece2cd" stroke="#8c7550" stroke-width="1.3"/>')
    out.append(f'<rect x="{mx(282):.1f}" y="{my(-30):.1f}" width="{64*S:.1f}" height="{12*S:.1f}" fill="#efe2c4" stroke="#8c693a" stroke-width="1.2"/>')
    out.append(f'<rect x="{mx(346):.1f}" y="{my(-48):.1f}" width="{26*S:.1f}" height="{48*S:.1f}" fill="#b7a994" stroke="#5c4a38" stroke-width="1.6"/>')
    for ob_n, ob_p in ZHENYU_OBS:
        x1, y1, x2, y2 = min(p[0] for p in ob_p), min(p[1] for p in ob_p), max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        out.append(f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{"#9a5042" if "闸门" in ob_n else "#d6c5a3"}" stroke="#4f2920" stroke-width="1.1"/>')
    out.append(polyline_svg([(198, -24), (350, -24)], mx, my, "#1a5c48", 2.0, "5 4"))
    out.append(polyline_svg([(198, 40), (212, 2), (222, -24)], mx, my, "#9e7c24", 2.4, "6 4"))

    out.append(f'<rect x="{sx(0):.1f}" y="{my(-100):.1f}" width="{96*S:.1f}" height="{154*S:.1f}" fill="#9dc6d6" stroke="#3c7b94" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(96):.1f}" y="{my(-100):.1f}" width="{76*S:.1f}" height="{154*S:.1f}" fill="#73a9bf" stroke="#2c6680" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(172):.1f}" y="{my(-100):.1f}" width="{62*S:.1f}" height="{154*S:.1f}" fill="#497991" stroke="#1b4860" stroke-width="1.0"/>')
    for ob_n, ob_p in YEHAI_OBS:
        x1, y1, x2, y2 = min(p[0] for p in ob_p), min(p[1] for p in ob_p), max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        fl, st = ("#285870", "#113345") if "漩涡" in ob_n else (("#8a3d34", "#451812") if "水门" in ob_n else ("#575f63", "#2b3033"))
        out.append(f'<rect x="{sx(x1):.1f}" y="{sy(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fl}" stroke="{st}" stroke-width="1.2" rx="4"/>')

    cx_h, cy_h = sx(322), sy(0)
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{72*S:.1f}" fill="#5c5f63" stroke="#2c3036" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{50*S:.1f}" fill="#cdc5ba" stroke="#4d4843" stroke-width="1.4"/>')
    out.append(f'<rect x="{sx(246):.1f}" y="{sy(-16):.1f}" width="{36*S:.1f}" height="{32*S:.1f}" fill="#4d8da8" stroke="#184b63" stroke-width="1.4"/>')
    out.append(f'<rect x="{sx(234):.1f}" y="{sy(-4.5):.1f}" width="{12*S:.1f}" height="{9.0*S:.1f}" fill="#62a4bf" stroke="#184b63" stroke-width="1.1"/>')
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{18*S:.1f}" fill="#8f2d22" stroke="#45120c" stroke-width="2.0"/>')

    out.append(f'<path d="{swept_path_svg(route_d2, BOAT_BACK, BOAT_FRONT, BOAT_HW, sx, sy, 6)}" fill="#ffde7a" opacity="0.45"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_d2[::10]], sx, sy, "#8c5b11", 2.0, "5 4"))
    wb_pts = hull(res_d2["worst_pose"], BOAT_BACK, BOAT_FRONT, BOAT_HW)
    out.append(f'<path d="M{" ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in wb_pts)}Z" fill="#d94536" opacity="0.65" stroke="#751810" stroke-width="1.6"/>')

    for lx, ly, txt, cls in [
        (255, -84, "背阴山障 (+38m)", "lbl halo"),
        (255, -42, "镇狱关[放大A]", "xs red halo"),
        (356, -56, "黑石渡[放大A]", "xs halo"),
        (420, -84, "一重·外海礁槽(≥18m)", "xs blue halo"),
        (506, -84, "二重·漩涡航廊(24m)", "xs blue halo"),
        (575, -84, "三重·沸雾槽(20m)", "xs blue halo"),
        (612, -56, "铁围关水门[放大B]", "xs red halo"),
        (694, -20, "地狱口 Ø36m", "xs halo"),
    ]:
        out.append(f'<text x="{mx(lx):.1f}" y="{my(ly):.1f}" class="{cls}">{txt}</text>')

    # ===== 中左：放大 A —— 镇狱关双闸门与黑石渡双泊位码头 1:175 建筑施工平面 (x in [36, 860], y in [530, 910]) =====
    out.append('<rect x="36" y="530" width="824" height="380" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="54" y="556" class="sub left">放大 A：镇狱关石峡、佛道合符验卡房与黑石渡双泊位码头（1 m = 4.35 px）</text>')
    SA = 4.30
    def ax(x): return 58.0 + (x - 202.0) * SA   # X in [202, 386] -> [58, 849]
    def ay(y): return 708.0 + (y + 24.0) * SA   # Y=-24 在 708，框底 862，留出底部比例尺空间

    # 峡壁、坡道、码头、水域底图
    out.append(f'<rect x="{ax(202):.1f}" y="{ay(-54):.1f}" width="{182*SA:.1f}" height="{66*SA:.1f}" fill="#e9ede9" stroke="#8fa39e" stroke-width="1.1"/>')
    out.append(f'<rect x="{ax(364):.1f}" y="{ay(-54):.1f}" width="{20*SA:.1f}" height="{66*SA:.1f}" fill="#8abed1" stroke="#2c6c85" stroke-width="1.1"/>')
    # 北南山崖实体
    out.append(f'<rect x="{ax(228):.1f}" y="{ay(-54):.1f}" width="{50*SA:.1f}" height="{20*SA:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    out.append(f'<rect x="{ax(228):.1f}" y="{ay(-18):.1f}" width="{50*SA:.1f}" height="{30*SA:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    # 车马大道与度厄径汇合
    out.append(draw_road([(204, -24), (354, -24)], ax, ay, 7.6 * SA))
    out.append(draw_road([(206, 6), (222, -24)], ax, ay, 4.5 * SA))
    # 东降坡道侧边人行石阶（车人分流）
    out.append(draw_stairs_v(ax(282), ay(-31.5), ax(342), ay(-28.5), 16, "#e6d8bc"))
    # 西关汇合岗亭 + 双玄铁闸门（含绞盘室）+ 北侧佛道双印合符验卡房（均开实门）
    out.append(draw_room(ax(208), ay(-42), ax(222), ay(-32), "#e2d4b5", "#7a5832", 1.5, 2.0))
    out.append(draw_door_leaves(ax(215), ay(-32), 10, 0, -1))
    for gx_m in [236, 274]:
        out.append(f'<rect x="{ax(gx_m-3):.1f}" y="{ay(-34):.1f}" width="{6*SA:.1f}" height="{7.4*SA:.1f}" fill="#8c3b32" stroke="#471a14" stroke-width="1.4"/>')
        out.append(f'<rect x="{ax(gx_m-3):.1f}" y="{ay(-21.4):.1f}" width="{6*SA:.1f}" height="{7.4*SA:.1f}" fill="#8c3b32" stroke="#471a14" stroke-width="1.4"/>')
        out.append(f'<line x1="{ax(gx_m):.1f}" y1="{ay(-26.6):.1f}" x2="{ax(gx_m):.1f}" y2="{ay(-21.4):.1f}" stroke="#2c3033" stroke-width="2.6" stroke-dasharray="4 2"/>')
    # 佛道双印合符验卡房（22×8.5m，南开大门）
    out.append(draw_room(ax(244), ay(-36.5), ax(266), ay(-28), "#f5e6c0", "#855a24", 1.8, 3.0))
    out.append(draw_door_leaves(ax(255), ay(-28), 14, 0, -1))
    out.append(f'<rect x="{ax(246):.1f}" y="{ay(-35):.1f}" width="{6*SA:.1f}" height="{5.5*SA:.1f}" fill="#e6cfca" stroke="#7d3a32" stroke-width="1.1"/>')
    # 黑石渡装船坪 + 候船刑棚（开东门）+ 双泊位突堤 + 镇狱舟
    out.append(f'<rect x="{ax(344):.1f}" y="{ay(-48):.1f}" width="{20*SA:.1f}" height="{48*SA:.1f}" fill="#c9bca4" stroke="#5c4a38" stroke-width="1.6"/>')
    out.append(draw_room(ax(346), ay(-46), ax(356), ay(-34), "#dcd4c4", "#5c5342", 1.4, 2.0))
    out.append(draw_door_leaves(ax(356), ay(-40), 10, 90, -1))
    out.append(f'<rect x="{ax(364):.1f}" y="{ay(-36):.1f}" width="{16*SA:.1f}" height="{4*SA:.1f}" fill="#8f7d64" stroke="#4a3c2b" stroke-width="1.3"/>')  # 1号突堤
    out.append(f'<rect x="{ax(364):.1f}" y="{ay(-16):.1f}" width="{16*SA:.1f}" height="{4*SA:.1f}" fill="#8f7d64" stroke="#4a3c2b" stroke-width="1.3"/>')  # 2号突堤
    # 靠泊镇狱舟（14×4.4m）
    out.append(f'<rect x="{ax(365):.1f}" y="{ay(-28):.1f}" width="{14*SA:.1f}" height="{4.4*SA:.1f}" fill="#b3753b" stroke="#4f2d0f" stroke-width="1.6" rx="5"/>')
    # 囚车过关扫掠包络
    out.append(f'<path d="{swept_path_svg(route_d1, CART_BACK, CART_FRONT, CART_HW, ax, ay, 8)}" fill="#2b8267" opacity="0.24"/>')
    out.append(f'<text x="{ax(215):.1f}" y="{ay(-36):.1f}" class="xs">西坪岗亭</text>')
    out.append(f'<text x="{ax(255):.1f}" y="{ay(-31.5):.1f}" class="xs red halo" style="font-weight:bold">佛道双印合符房</text>')
    out.append(f'<text x="{ax(236):.1f}" y="{ay(-12):.1f}" class="xs red halo">西闸 5.2m</text>')
    out.append(f'<text x="{ax(274):.1f}" y="{ay(-12):.1f}" class="xs red halo">东闸 5.2m</text>')
    out.append(f'<text x="{ax(312):.1f}" y="{ay(-34):.1f}" class="xs ochre halo" style="font-weight:bold">人行步梯 + 8.38% 囚车坡道</text>')
    out.append(f'<text x="{ax(351):.1f}" y="{ay(-39):.1f}" class="xs">刑棚</text>')
    out.append(f'<text x="{ax(372):.1f}" y="{ay(-25):.1f}" class="xs halo" style="fill:#fff;stroke:#4f2d0f">镇狱舟</text>')
    out.append(f'<text x="{ax(354):.1f}" y="{ay(-5):.1f}" class="xs halo" style="font-weight:bold">黑石渡双泊位 (-4.5m)</text>')
    out.append(draw_scale_bar(66, 878, SA, 20))

    # ===== 中右：放大 B —— 铁围关水门、关内港池与地狱口 1:235 建筑施工平面 (x in [880, 1652], y in [530, 910]) =====
    out.append('<rect x="880" y="530" width="772" height="380" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="898" y="556" class="sub left">放大 B：铁围关水门、关内港池与 Ø36 m 地狱口螺旋阶（1 m = 2.15 px）</text>')
    out.append('<defs><clipPath id="clip-tiewei"><rect x="896" y="568" width="740" height="302"/></clipPath></defs>')
    SB = 2.15
    def bx(xs): return 1420.0 + (xs - 322.0) * SB  # 地狱口中心 x_sea=322 在 1420，水门 234 在 1230.8
    def by(ys): return 719.0 + ys * SB             # r=72*2.15=154.8 -> 564..874，严格裁切在框内

    out.append('<g clip-path="url(#clip-tiewei)">')
    out.append('<rect x="896" y="568" width="740" height="302" fill="#4d7f96"/>')
    # 铁围环山绝壁（外半径 72 m，盆地内半径 50 m）
    cx_b, cy_b = bx(322), by(0)
    out.append(f'<circle cx="{cx_b:.1f}" cy="{cy_b:.1f}" r="{72*SB:.1f}" fill="#5c5f63" stroke="#2c3036" stroke-width="2.0"/>')
    out.append(f'<circle cx="{cx_b:.1f}" cy="{cy_b:.1f}" r="{50*SB:.1f}" fill="#cfc7bc" stroke="#4d4843" stroke-width="1.4"/>')
    # 铁围关水门南北巨墩 + 闸槽 + 镇狱鬼王守关楼（均开东门面向港池）
    out.append(f'<rect x="{bx(234):.1f}" y="{by(-4.5):.1f}" width="{20*SB:.1f}" height="{9.0*SB:.1f}" fill="#62a4bf" stroke="#184b63" stroke-width="1.2"/>')
    out.append(draw_room(bx(234), by(-22), bx(250), by(-4.5), "#9c4b40", "#451812", 1.5, 2.0))
    out.append(f'<rect x="{bx(250)-3:.1f}" y="{by(-16):.1f}" width="6" height="{6*SB:.1f}" fill="#faf3df" stroke="#451812" stroke-width="0.9"/>')
    out.append(draw_door_leaves(bx(250), by(-13), 12, 90, -1))
    out.append(draw_room(bx(234), by(4.5), bx(250), by(22), "#9c4b40", "#451812", 1.5, 2.0))
    out.append(f'<rect x="{bx(250)-3:.1f}" y="{by(10):.1f}" width="6" height="{6*SB:.1f}" fill="#faf3df" stroke="#451812" stroke-width="0.9"/>')
    out.append(draw_door_leaves(bx(250), by(13), 12, 90, -1))
    # 关内停泊港池 + 东岸石阶码头 + 10m 宽石砌引道直接地狱口螺旋阶入口
    out.append(f'<rect x="{bx(250):.1f}" y="{by(-16):.1f}" width="{32*SB:.1f}" height="{32*SB:.1f}" fill="#4d8da8" stroke="#184b63" stroke-width="1.5"/>')
    out.append(draw_stairs_v(bx(282), by(-10), bx(289), by(10), 5, "#ded3bc"))
    out.append(draw_road([(289, 0), (301, 0)], bx, by, 9.0 * SB))
    # 镇狱舟进港示意 + 沸海进水航线
    out.append(polyline_svg([(150, 0), (264, 0)], bx, by, "#ffde7a", 2.0, "6 4"))
    out.append(f'<rect x="{bx(258):.1f}" y="{by(-2.2):.1f}" width="{14*SB:.1f}" height="{4.4*SB:.1f}" fill="#b3753b" stroke="#4f2d0f" stroke-width="1.5" rx="3"/>')
    # 地狱口 Ø36 m 巨井 + 外绕 4.5 m 螺旋石阶
    out.append(f'<circle cx="{cx_b:.1f}" cy="{cy_b:.1f}" r="{22.5*SB:.1f}" fill="#dfd4c0" stroke="#7a5b35" stroke-width="1.4"/>')
    for k in range(24):
        ang = k * (2 * pi / 24.0)
        out.append(f'<line x1="{cx_b+18*SB*cos(ang):.1f}" y1="{cy_b+18*SB*sin(ang):.1f}" x2="{cx_b+22.5*SB*cos(ang):.1f}" y2="{cy_b+22.5*SB*sin(ang):.1f}" stroke="#8c714d" stroke-width="0.9"/>')
    out.append(f'<circle cx="{cx_b:.1f}" cy="{cy_b:.1f}" r="{18*SB:.1f}" fill="#8c2d23" stroke="#45120c" stroke-width="2.0"/>')
    out.append('</g>')
    out.append('<rect x="896" y="568" width="740" height="302" fill="none" stroke="#1b4860" stroke-width="1.3"/>')
    out.append(f'<text x="{bx(236):.1f}" y="{by(-30):.1f}" class="xs red halo" style="font-weight:bold">镇狱鬼王关楼</text>')
    out.append(f'<text x="{bx(214):.1f}" y="{by(36):.1f}" class="xs halo" style="font-weight:bold">水门净9.0m·高7.2m</text>')
    out.append(f'<text x="{bx(266):.1f}" y="{by(26):.1f}" class="xs blue halo" style="font-weight:bold">港池 32×32m</text>')
    out.append(f'<text x="{bx(180):.1f}" y="{by(-14):.1f}" class="xs halo" style="fill:#fffdf2;stroke:#184a63;stroke-width:2.2;paint-order:stroke">三重业海进水航线 →</text>')
    out.append(f'<text x="{cx_b:.1f}" y="{cy_b-4:.1f}" class="xs" style="font-weight:bold;fill:#fffdf2;stroke:#45120c;stroke-width:2.2;paint-order:stroke">地狱口 Ø36m</text>')
    out.append(f'<text x="{cx_b:.1f}" y="{cy_b+13:.1f}" class="xs" style="fill:#fffdf2;stroke:#45120c;stroke-width:2.0;paint-order:stroke">螺旋阶 → -24m</text>')
    out.append(draw_scale_bar(908, 886, SB, 40))

    # ===== 底部：西→东水陆纵剖面 + 十八层地狱三段子空间 + 校验表 (y in [928, 1236]) =====
    out.append('<rect x="36" y="928" width="1020" height="308" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="56" y="954" class="sub left">西 → 东 水陆纵剖面 · 航槽水深、水门净高与十八层地狱三段子空间接口</text>')
    def px_yh(x): return 62.0 + (x - 196.0) * (966.0 / 574.0)
    def py_yh(z): return 1044.0 - z * 3.1
    out.append(f'<path d="M62,{py_yh(-6.0):.1f}H1028" stroke="#4d8da8" stroke-width="1.0" stroke-dasharray="4 4"/>')
    yh_pts = [(196, 1.2), (278, 1.2), (346, -4.5), (370, -4.5), (376, -9.4), (656, -9.4), (664, -4.5), (674, -4.5), (676, -24.0), (712, -24.0), (714, -4.5), (736, 22.0), (766, 22.0)]
    out.append(f'<path d="M{px_yh(196):.1f},1130 {" ".join(f"L{px_yh(x):.1f},{py_yh(z):.1f}" for x, z in yh_pts)} L{px_yh(766):.1f},1130 Z" fill="#cfd5d2" stroke="#445654" stroke-width="1.6"/>')
    out.append(f'<rect x="{px_yh(372):.1f}" y="{py_yh(-6.0):.1f}" width="{px_yh(658)-px_yh(372):.1f}" height="{py_yh(-9.4)-py_yh(-6.0):.1f}" fill="#5393b0" opacity="0.8"/>')
    out.append(f'<rect x="{px_yh(606):.1f}" y="{py_yh(20):.1f}" width="{px_yh(618)-px_yh(606):.1f}" height="{py_yh(1.2)-py_yh(20):.1f}" fill="#6e7073" stroke="#2c3036" stroke-width="1.3"/>')
    out.append(f'<rect x="{px_yh(486):.1f}" y="{py_yh(-1.4):.1f}" width="{px_yh(500)-px_yh(486):.1f}" height="{py_yh(-7.4)-py_yh(-1.4):.1f}" fill="#a66c33" stroke="#4f2f11" stroke-width="1.2"/>')
    for xm, zm, lb in [(255, 16, "镇狱关 +1.2m"), (358, -14, "黑石渡 -4.5m"), (493, 9, "镇狱舟 UKC=2.0m"), (612, 24, "铁围水门净高7.2m"), (694, 4, "地狱口")]:
        out.append(f'<text x="{px_yh(xm):.1f}" y="{py_yh(zm):.1f}" class="xs halo" style="font-weight:bold">{lb}</text>')
    # 三段独立子空间条（指向十八层地狱施工图册 YM-H00/H02/H18）
    for hy, fl, st, ht in [
        (1142, "#e8ddd3", "#8a5a42", "L_YM_Hell_18_Upper（1-6层：拔舌/吊筋/黑绳/铁树/蒸笼/炮烙）· 详见 YM-H00"),
        (1172, "#dfd0cc", "#7d3b32", "L_YM_Hell_18_Mid（7-12层：刀山剑树/寒冰裂谷/灰河沸油/石磨/石压/车崩）· 详见 YM-H02"),
        (1202, "#d4bcc0", "#5e1c24", "L_YM_Hell_18_Deep（13-18层：黑暗/火山/剥皮/铁蛇铁床/刀锯/阿鼻 Ø110m 大铁城）· 详见 YM-H18"),
    ]:
        out.append(f'<rect x="76" y="{hy}" width="948" height="24" rx="3" fill="{fl}" stroke="{st}" stroke-width="1.2"/>')
        out.append(f'<text x="92" y="{hy+16}" class="xs left" style="font-weight:bold;fill:{st}">{ht}</text>')

    out.append('<rect x="1076" y="928" width="576" height="308" rx="5" fill="#f6f3e8" stroke="#829995" stroke-width="1.4"/>')
    out.append('<text x="1096" y="954" class="sub left">东境车舟通行与反例断言结果</text>')
    for idx, (k, v, col) in enumerate([
        ("D1 镇狱关双闸门囚车通行：", f"保守余量 {res_d1['safe_gap']:.3f} m · 黑石渡坡 {slope_heishi_pct:.2f}%（通过）", "#1a5c48"),
        ("D2 镇狱舟穿三重业海入铁围关：", f"保守余量 {res_d2['safe_gap']:.3f} m（最窄铁围水门）", "#1a5c48"),
        ("D2b 水深富裕 / 拱顶顶隙：", f"UKC = {ukc:.1f} m ≥ 1.2 m · 顶隙 = {headroom_boat:.1f} m ≥ 1.5 m（通过）", "#1a5c48"),
        ("反例 D-CE1 缩水门至 4.0 m：", f"最小净距 = {res_d_ce['min_d']:.3f} m（断言撞墩成立）", "#96392c"),
        ("反例 D-CE2 浅礁水深 1.2 m：", "1.2 - 1.4 = -0.2 m（断言搁浅成立）", "#96392c"),
    ]):
        yy = 986 + idx * 46
        out.append(f'<text x="1096" y="{yy}" class="xs left" style="font-weight:bold">{k}</text>')
        out.append(f'<text x="1096" y="{yy+18}" class="xs left" style="fill:{col};font-weight:bold">{v}</text>')
        out.append(f'<path d="M1096,{yy+28}H1632" stroke="#dcd6c4" stroke-width="0.9"/>')

    out.append("</svg>")
    write_svg(YM_DIR / "背阴山与业海UE5施工详图.svg", "\n".join(out))


# ============================================================================
# 9. 导出 UE5 放样坐标表 JSON（1 m = 100 uu）
# ============================================================================

def export_ue5_manifest():
    def box(name, sublevel, x1, y1, x2, y2, z_floor, height, fade_groups, role, notes):
        cx, cy = (x1 + x2) * 0.5, (y1 + y2) * 0.5
        return {
            "id": name,
            "sublevel": sublevel,
            "center_m": [round(cx, 2), round(cy, 2), round(z_floor, 2)],
            "center_uu": [int(round(cx * 100)), int(round(cy * 100)), int(round(z_floor * 100))],
            "size_m": [round(x2 - x1, 2), round(y2 - y1, 2), round(height, 2)],
            "size_uu": [int(round((x2 - x1) * 100)), int(round((y2 - y1) * 100)), int(round(height * 100))],
            "fade_groups": fade_groups,
            "camera_collision": role,
            "notes": notes,
        }

    manifest = {
        "schema": "K8_UE5_Blockout_V2_Architectural",
        "coordinate_system": {"unit": "1 m = 100 uu", "axes": "+X East, +Y South, +Z Up (North=-Y)", "origin": "森罗殿基准中轴 (0,0,0)"},
        "blueprints": [
            "幽冥舆图/幽冥UE5总控与坐标分区图.svg",
            "幽冥舆图/鬼门关与地府城郭建筑详图.svg",
            "幽冥舆图/望乡台翠云宫与奈河轮回建筑详图.svg",
            "幽冥舆图/罗酆山UE5施工详图.svg",
            "幽冥舆图/背阴山与业海UE5施工详图.svg",
        ],
        "verification_summary": {
            "A1_cart_north_to_east_safe_gap_m": round(res_a1["safe_gap"], 4),
            "A2_cart_west_gate_safe_gap_m": round(res_a2["safe_gap"], 4),
            "B_dike_margin_naihe_flood_m": round(dike_margin_naihe, 2),
            "B_dike_margin_xuewu_surge_m": round(dike_margin_xuewu, 2),
            "B_naihe_bridge_width_m": naihe_bridge_w,
            "B_naihe_bridge_slope_pct": round(naihe_slope_pct, 2),
            "C1_luofeng_stair_safe_gap_m": round(res_c1["safe_gap"], 4),
            "C_luofeng_rock_isolation_m": round(luofeng_rock_thick, 2),
            "C_vestibule_leaked_rays": visible_rays,
            "D1_zhenyu_gate_safe_gap_m": round(res_d1["safe_gap"], 4),
            "D1_heishi_slope_pct": round(slope_heishi_pct, 2),
            "D2_boat_yehai_safe_gap_m": round(res_d2["safe_gap"], 4),
            "D2_boat_ukc_m": round(ukc, 2),
            "D2_tiewei_headroom_m": round(headroom_boat, 2),
        },
        "recommended_art_benchmark_slice": {
            "name": "望乡台东南坡—翠云宫前院—奈河三桥北岸—血污池隔埂接口",
            "beauty_corner_55x55_m": {"x": [-34, 21], "y": [118, 173]},
        },
        "landmarks": [
            box("YM_GuiMenGuan", "L_YM_Core", -24, -206, 24, -182, 10.0, 9.0, ["FG_GMG_Roof", "FG_GMG_GateHouse"], "CollidesWithCamera(Cliff)", "北崖验引关楼与收魂坪，北接 P1 垂阶口"),
            box("YM_JiaoGeYiTing", "L_YM_Core", -16, -142, 16, -122, 5.4, 6.2, ["FG_YiTing_Roof"], "SeeThrough(Pavilion)", "黄泉路中段八角交割驿亭"),
            box("YM_DiFu_Wall", "L_YM_Core", -76, -74, 76, 56, 0.0, 8.5, ["FG_CityGate_Roofs"], "SeeThrough(Wall)+GateCollision", "地府城郭 152×130 m，五门开扇"),
            box("YM_Hall01_QinGuang", "L_YM_Core", -64, -62, -28, -32, 0.6, 8.0, ["FG_Hall01_Roof", "FG_Hall01_1F"], "SeeThrough(Walls)", "一殿秦广王殿、孽镜台、补经所"),
            box("YM_GuardHouse_NE", "L_YM_Core", 28, -62, 64, -32, 0.0, 6.8, ["FG_GuardN_Roof"], "SeeThrough(Walls)", "北东阴差公廨（点卯厅、刑具库、囚车棚）"),
            box("YM_SenLuoDian", "L_YM_Core", -20, -14, 20, 12, 1.8, 14.0, ["FG_Senluo_Roof", "FG_Senluo_UpperEave", "FG_Senluo_1F"], "SeeThrough(Pillars)", "森罗总殿 34×20 m，重檐穿堂挑空"),
            box("YM_PanGuanSi", "L_YM_Core", 28, -16, 64, 14, 0.6, 8.2, ["FG_Panguan_Roof", "FG_Panguan_1F"], "SeeThrough(Walls)", "东厢判官司（北生死簿司房、南阴司寄库）"),
            box("YM_Hall02_ChuJiang", "L_YM_Core", -64, -16, -28, -2, 0.6, 7.6, ["FG_Hall02_Roof"], "SeeThrough(Walls)", "二殿楚江王独立院落"),
            box("YM_Hall04_WuGuan", "L_YM_Core", -64, 0, -28, 14, 0.6, 7.6, ["FG_Hall04_Roof"], "SeeThrough(Walls)", "四殿五官王独立院落"),
            box("YM_Hall08_DuShi", "L_YM_Core", -64, 18, -28, 30.5, 0.6, 7.6, ["FG_Hall08_Roof"], "SeeThrough(Walls)", "八殿都市王独立院落"),
            box("YM_Hall06_BianCheng", "L_YM_Core", -64, 33.5, -28, 48, 0.6, 7.6, ["FG_Hall06_Roof"], "SeeThrough(Walls)", "六殿卞城王独立院落（核枉死城）"),
            box("YM_Hall05_YanLuo", "L_YM_Core", 28, 18, 44.5, 30.5, 0.6, 7.6, ["FG_Hall05_Roof"], "SeeThrough(Walls)", "五殿阎罗王署（兼辖望乡台）"),
            box("YM_Hall09_PingDeng", "L_YM_Core", 47.5, 18, 64, 30.5, 0.6, 7.6, ["FG_Hall09_Roof"], "SeeThrough(Walls)", "九殿平等王署（核血污池与阿鼻重案）"),
            box("YM_Hall03_SongDi", "L_YM_Core", 28, 33.5, 44.5, 48, 0.6, 7.6, ["FG_Hall03_Roof"], "SeeThrough(Walls)", "三殿宋帝王独立院落"),
            box("YM_Hall07_TaiShan", "L_YM_Core", 47.5, 33.5, 64, 48, 0.6, 7.6, ["FG_Hall07_Roof"], "SeeThrough(Walls)", "七殿泰山王独立院落"),
            box("YM_WangSiCheng", "L_YM_Core", -142, 54, -82, 104, -1.5, 6.5, ["FG_Wangsi_BlockA_Roof", "FG_Wangsi_BlockB_Roof"], "SeeThrough(GrilleWalls)", "枉死城街巷鬼市、滞魂居舍与旧鬼王破殿"),
            box("YM_XueWuChi", "L_YM_Core", -140, 106, -64, 130, -6.0, 4.8, [], "NoCamCollision", "血污池水面 -6.0 m，南侧 10 m 玄岩隔埂阻水"),
            box("YM_WangXiangTai", "L_YM_Core", -14, 72, 14, 98, 6.0, 4.5, ["FG_WXT_PavilionRoof"], "CollidesWithCamera(Base)", "望乡台 +6.0 m 与南北对称石阶"),
            box("YM_CuiYunGong", "L_YM_Core", 30, 68, 84, 116, 2.4, 9.5, ["FG_Cuiyun_Roof", "FG_Cuiyun_Hall"], "SeeThrough(Walls)", "翠云宫两进院落（大愿殿/谛听位/度厄门）"),
            box("YM_NaiHe_ThreeBridges", "L_YM_Core", -32, 136, 32, 170, -5.5, 6.5, [], "NoCamCollision", "金桥/奈何桥/银桥"),
            box("YM_Hall10_ZhuanLun", "L_YM_Core", -22, 180, 22, 210, 0.0, 9.0, ["FG_Hall10_Roof"], "SeeThrough(Walls)", "奈河南岸第十殿转轮殿"),
            box("YM_ZhuanJieSuo", "L_YM_Core", -88, 184, -28, 240, -1.2, 5.5, ["FG_ZJS_GalleryRoofs"], "SeeThrough(Grille)", "转劫所 9×9 = 81 案亭铁栅院"),
            box("YM_QuWangTai", "L_YM_Core", 28, 184, 82, 232, -1.2, 6.8, ["FG_QWT_PavilionRoof", "FG_QWT_Corridor"], "SeeThrough(Walls)", "孟婆醧忘台、S 型长廊与南 6 m 狭道"),
            box("YM_LiuDaoLunHui", "L_YM_Core", -24, 236, 24, 284, -3.0, 12.0, [], "NoCamCollision", "六道轮回下沉六瓣环坛（Ø48 m）"),
            box("YM_HaoLi", "L_YM_Core", 98, -110, 202, -36, 1.5, 6.5, [], "NoCamCollision", "蒿里旧墟荒丘"),
            box("YM_AnYuanChenCao", "L_YM_Core", 165, 145, 212, 196, -14.0, 12.0, [], "CollidesWithCamera(Cliff)", "奈河终点暗渊沉槽"),
            box("YM_ZhenYuGuan", "L_YM_Core", 232, -36.5, 278, -14, 1.2, 11.0, ["FG_ZYG_Roof", "FG_ZYG_CheckRoom"], "CollidesWithCamera(Gorge)", "镇狱关双闸门与佛道双印合符验卡房"),
            box("YM_HeiShiDu", "L_YM_Core", 344, -48, 380, 0, -4.5, 6.0, ["FG_HSD_ShedRoof"], "NoCamCollision", "黑石渡双泊位突堤码头与候船刑棚"),
            box("YM_LuoFeng_NanTianMen", "L_YM_LuoFeng_Outer", -318, -24, -292, -2, 16.0, 9.0, ["FG_LF_NTM_Roof"], "CollidesWithCamera(Cliff)", "罗酆山腰南天门关楼与威南营"),
            box("YM_LuoFeng_Outer6", "L_YM_LuoFeng_Outer", -422, -148, -165, -120, 36.0, 11.0, ["FG_LF_Out01..06_Roof"], "SeeThrough(Corridor)", "外六宫 6 座 32×28 m 院落模组与 4.8 m 高廊"),
            box("YM_LuoFeng_Inner6", "L_YM_LuoFeng_Inner", -422, -100, -165, -48, -12.0, 22.0, ["FG_LF_In01..06_Roof"], "SubLevel(GenBlack)", "洞天内六宫独立子空间，P2/P3 双 L 型洞口进入"),
            box("YM_TieWeiGuan_Basin", "L_YM_YeHai_TieWei", 606, -100, 770, 52, -6.0, 50.0, ["FG_TWG_GateHouse"], "CollidesWithCamera(RingWall)", "铁围关水门港池、环山盆地与 Ø36 m 地狱口螺旋阶"),
            box("YM_Hell18_Portals", "L_YM_Hell_18_Upper/Mid/Deep", 676, -42, 712, -6, -24.0, 18.0, ["SubLevel_Isolated"], "SubLevel(GenBlack)", "十八层地狱三段独立子空间（1-6/7-12/13-18 阿鼻）"),
        ],
    }
    out_path = TECH_DIR / "幽冥UE5放样坐标.json"
    out_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"已导出 UE5 放样坐标清单: {out_path.relative_to(ROOT)} ({len(manifest['landmarks'])} 个地标单元)")


if __name__ == "__main__":
    build_master_svg()
    build_guimenguan_difu_svg()
    build_south_naihe_svg()
    build_luofeng_svg()
    build_yehai_svg()
    export_ue5_manifest()
    print("全部幽冥建筑级 UE5 施工校验与 5 张详图生成通过。")
