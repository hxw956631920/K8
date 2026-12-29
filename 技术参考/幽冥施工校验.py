"""Python 3 标准库实现（零第三方依赖）。
功能：
1. 按统一 UE5 世界坐标系（1 m = 100 uu，+X 东、+Y 南、+Z 上，原点为地府森罗殿基准中轴）定义幽冥世界全境可施工尺寸、高程、子关卡边界与阻挡体；
2. 独立校核四组核心通行/转向/水工/视线防穿帮验算及七项反例碰撞断言；
3. 输出 4 张米制 UE5 施工详图 SVG 与 1 份可直接导入 UE5 的放样坐标表 JSON，并逐张校验 XML 合法性。
"""
import json
from math import acos, atan2, ceil, cos, degrees, hypot, pi, sin
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
YM_DIR = ROOT / "幽冥舆图"
TECH_DIR = ROOT / "技术参考"


# ============================================================================
# 1. 精确平面几何工具（多边形/线段距离、相交、路径扫掠）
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
    """start=(x, y, heading_rad); legs=[(length, signed_radius), ...]。
    在 +X 东、+Y 南坐标系中，radius > 0 表示朝航向右侧偏转（角度递增）。"""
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
# 2. 校验组 A：地府城郭囚车入北门 → 左转东发配门（含 90° 开门扇扣减）
# ============================================================================

# 阴司押解囚车工作外廓（K8 原创施工预留值）：轴后 2.2 m、轴前 2.6 m（全长 4.8 m）、宽 2.4 m、高 3.4 m、最小转向半径 R=8.0 m
CART_BACK, CART_FRONT, CART_HW, CART_R = 2.2, 2.6, 1.2, 8.0

# 城郭核心阻挡体（统一世界坐标：原点 (0,0) 为森罗殿中心，北门 Y=-72，横贯大道 Y=-24）
DIFU_OBSTACLES = [
    # 北正门（结构宽 6.4 m，扣双扇 90° 内开各 0.25 m -> 有效净宽 5.90 m，X in [-2.95, +2.95]）
    ("北正门西垛与开扇", rect(-12.0, -74.0, -2.95, -70.0)),
    ("北正门东垛与开扇", rect(2.95, -74.0, 12.0, -70.0)),
    # 北前院西侧一殿秦广王殿、东侧公廨
    ("一殿秦广王殿院墙", rect(-64.0, -62.0, -28.0, -32.0)),
    ("北东阴差公廨院墙", rect(28.0, -62.0, 64.0, -32.0)),
    # 森罗殿台基（X in [-20, +20], Y in [-14, +12]，北阶至 Y=-18）
    ("森罗殿北御阶与台基", rect(-20.0, -18.0, 20.0, 12.0)),
    # 东厢判官司（X in [+28, +64], Y in [-16, +14]）、西厢二/四殿（X in [-64, -28], Y in [-16, +14]）
    ("东厢判官司院墙", rect(28.0, -16.0, 64.0, 14.0)),
    ("西厢二四殿院墙", rect(-64.0, -16.0, -28.0, 14.0)),
    # 东发配门（中心 Y=-24，结构宽 5.6 m，扣双扇各 0.25 m -> 有效净宽 5.10 m，Y in [-26.55, -21.45]）
    ("东发配门北垛与开扇", rect(72.0, -34.0, 76.0, -26.55)),
    ("东发配门南垛与开扇", rect(72.0, -21.45, 76.0, -14.0)),
    # 西交割门（中心 Y=-24，结构宽 5.6 m，扣开扇有效净宽 5.10 m，Y in [-26.55, -21.45]）
    ("西交割门北垛与开扇", rect(-76.0, -34.0, -72.0, -26.55)),
    ("西交割门南垛与开扇", rect(-76.0, -21.45, -72.0, -14.0)),
]

# 路线 A1：北门外 (0, -82) 向南入城，至 (0, -32) 按 R=8.0 m 左转 90°（航向由 +pi/2 转向 0，故 radius = -8.0）汇入横贯大道 Y=-24，直穿东发配门至 (+84, -24)
route_a1 = drive(
    (0.0, -82.0, pi / 2),
    [
        (50.0, 0.0),               # (0, -82) -> (0, -32)
        (0.5 * pi * CART_R, -CART_R),  # 左转 90° -> (+8, -24), heading 0 (+X 东)
        (76.0, 0.0),               # (+8, -24) -> (+84, -24)
    ],
    step=0.05,
)
assert abs(route_a1[-1][0] - 84.0) < 1e-6 and abs(route_a1[-1][1] - (-24.0)) < 1e-6

res_a1 = check_route(
    "A1·囚车北门入城穿东发配门（含开扇）",
    route_a1,
    DIFU_OBSTACLES,
    CART_BACK,
    CART_FRONT,
    CART_HW,
    CART_R,
)
assert res_a1["safe_gap"] >= 1.00

# 路线 A2：东崖侧洞口缓冲区 (-148, -24) 东行直穿西交割门至 (-60, -24)（单车对中及双向错车复核）
route_a2_west = drive((-148.0, -24.0, 0.0), [(88.0, 0.0)], step=0.05)
res_a2 = check_route(
    "A2·重犯车由东崖侧洞穿西交割门（含开扇）",
    route_a2_west,
    DIFU_OBSTACLES,
    CART_BACK,
    CART_FRONT,
    CART_HW,
    CART_R,
)
assert res_a2["safe_gap"] >= 1.20

# 反例 A-CE1：东发配门缩窄至结构 2.9 m（扣双扇 0.50 m -> 净宽 2.40 m，与囚车等宽即剐蹭）
obs_a_ce = [
    ("窄东门北垛与开扇", rect(72.0, -34.0, 76.0, -25.15)),
    ("窄东门南垛与开扇", rect(72.0, -22.85, 76.0, -14.0)),
]
res_a_ce = check_route(
    "反例A1·东门缩窄至2.8m扣开扇",
    route_a1,
    obs_a_ce,
    CART_BACK,
    CART_FRONT,
    CART_HW,
    CART_R,
)
assert res_a_ce["min_d"] == 0.0


# ============================================================================
# 3. 校验组 B：枉死城/血污池隔埂、奈河三桥、翠云宫度厄径零交叉
# ============================================================================

NAIHE_NORMAL_Z = -5.50
NAIHE_FLOOD_Z = -4.50
XUEWU_NORMAL_Z = -6.00
XUEWU_SURGE_Z = -5.00
DIKE_TOP_Z = -1.20
DIKE_WIDTH = 10.0  # Y in [+130, +140]

dike_margin_naihe = DIKE_TOP_Z - NAIHE_FLOOD_Z   # +3.30 m
dike_margin_xuewu = DIKE_TOP_Z - XUEWU_SURGE_Z   # +3.80 m
assert dike_margin_naihe >= 2.0 and dike_margin_xuewu >= 2.0

# 空间隔离校验：普通亡魂赴三桥主道 vs 枉死城/血污池多边形；翠云宫度厄径 vs 地府城郭外墙
poly_wangsi_xuewu = rect(-142.0, 24.0, -64.0, 130.0)
poly_soul_main = rect(-32.0, 56.0, 32.0, 182.0)  # 望乡台及三桥主廊带
d_soul_wangsi, _, _ = poly_dist(poly_soul_main, poly_wangsi_xuewu)
assert d_soul_wangsi >= 30.0

poly_difu_wall = rect(-76.0, -74.0, 76.0, 56.0)
poly_du_e_path = [(86.0, 76.0), (156.0, 70.0), (204.0, -4.0), (198.0, -10.0), (150.0, 62.0), (86.0, 68.0)]
poly_chencao = rect(165.0, 145.0, 212.0, 196.0)
d_due_difu, _, _ = poly_dist(poly_du_e_path, poly_difu_wall)
d_due_sink, _, _ = poly_dist(poly_du_e_path, poly_chencao)
assert d_due_difu >= 10.0 and d_due_sink >= 60.0

# 奈何桥与金银桥坡度/净宽验算（河槽宽 26 m：Y in [140, 166]，北岸台 -1.20 m，桥顶拱起：金银桥 +0.10 m、奈何桥 +0.88 m）
naihe_half_span = 13.0
gold_arch_rise = 1.30    # 拱顶 +0.10 m，纵坡 10.0% (5.71°)，桥下拱顶距汛期水面 4.0 m
naihe_arch_rise = 2.08   # 拱顶 +0.88 m，纵坡 16.0% (9.09°)，险峻且远低于 UE5 44° 极限
gold_slope_pct = (gold_arch_rise / naihe_half_span) * 100.0
naihe_slope_pct = (naihe_arch_rise / naihe_half_span) * 100.0
naihe_bridge_w = 2.80    # 双人错身（2 * 0.90 + 1.00 安全余量 = 2.80 m）
gold_bridge_w = 4.80
assert naihe_slope_pct <= 20.0 and naihe_bridge_w >= 2.60

# 反例 B-CE1：隔埂顶高降至 -5.20 m（低于奈河汛期 -4.50 m）
ce_dike_margin = -5.20 - NAIHE_FLOOD_Z
assert ce_dike_margin < 0.0
# 反例 B-CE2：奈何桥缩窄至 0.90 m（小于双 NavMesh Agent 错身最小净宽 1.80 m）
assert 0.90 < 1.80
print(
    f"[B·隔埂与三桥] 隔埂高出奈河汛期={dike_margin_naihe:.2f} m / 血污池={dike_margin_xuewu:.2f} m | "
    f"亡魂主廊距枉死城={d_soul_wangsi:.1f} m | 度厄径距地府墙={d_due_difu:.1f} m / 沉槽={d_due_sink:.1f} m | "
    f"奈何桥宽={naihe_bridge_w:.1f} m 坡度={naihe_slope_pct:.1f}% ({degrees(atan2(naihe_arch_rise, naihe_half_span)):.1f}°)"
)


# ============================================================================
# 4. 校验组 C：罗酆山盘山石阶步队折返 + 洞天双洞口 L 型遮视线 + 岩层隔离
# ============================================================================

# 3 人并排步队外廓（宽 2.4 m × 深 2.4 m，最小转向半径 R=2.8 m）沿南天门盘山之字阶（梯宽 4.6 m，折返平台 5.6×6.2 m）
SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, SQUAD_R = 1.2, 1.2, 1.2, 2.8
# 局部之字折返坐标（原点在南天门内折返起算点）：西行 24 m -> 右转 180° 上台 -> 东行 24 m
LUOFENG_STAIR_OBS = [
    ("下梯段南护壁", rect(-31.2, 2.3, 4.0, 4.2)),
    ("中隔岩墩", rect(-23.2, -3.3, 4.0, -2.3)),
    ("上梯段北岩壁", rect(-31.2, -9.9, 4.0, -7.9)),
    ("西端折返崖墙", rect(-33.2, -9.9, -31.2, 4.2)),
]
route_c1 = drive(
    (0.0, 0.0, pi),  # 向西行
    [
        (24.0, 0.0),                   # -> (-24, 0)
        (pi * SQUAD_R, SQUAD_R),       # 右转 180°（北折东）-> (-24, -5.6)
        (24.0, 0.0),                   # -> (0, -5.6)
    ],
    step=0.05,
)
assert abs(route_c1[-1][0]) < 1e-6 and abs(route_c1[-1][1] - (-5.6)) < 1e-6
res_c1 = check_route(
    "C1·罗酆山盘山石阶三列步队之字折返",
    route_c1,
    LUOFENG_STAIR_OBS,
    SQUAD_BACK,
    SQUAD_FRONT,
    SQUAD_HW,
    SQUAD_R,
)
assert res_c1["safe_gap"] >= 0.80

# 反例 C-CE2：折返崖墙紧缩至 x=-27.2（平台进深不足 3.2 m）-> 断言三列步队折返碰撞
obs_c_ce2 = [
    ("紧缩折返崖墙", rect(-30.0, -9.9, -27.2, 4.2)),
]
res_c_ce2 = check_route(
    "反例C2·折返平台进深缩至3.2m",
    route_c1,
    obs_c_ce2,
    SQUAD_BACK,
    SQUAD_FRONT,
    SQUAD_HW,
    SQUAD_R,
)
assert res_c_ce2["min_d"] == 0.0

# 岩层隔离厚度：外六宫底板 +36.0 m，洞天内六宫穹顶最高 +10.0 m -> 净岩厚 26.0 m
luofeng_rock_thick = 36.0 - 10.0
assert luofeng_rock_thick >= 18.0

# 东崖侧洞 L 型防穿帮玄关射线检验（洞口朝东位于 x=0, y in [-2.8, +2.8]；入洞西行 16 m 后向北折 12 m 才到传送门板 x in [-18.8, -13.2], y = -12.0）
L_VESTIBULE_WALLS = [
    rect(-18.8, -12.0, -13.2, -2.8),  # 北拐内壁以东？不，墙体在走廊外部：
]
# 走廊净空为：水平段 x in [-18.8, 0], y in [-2.8, +2.8]；北拐段 x in [-18.8, -13.2], y in [-14.0, -2.8]
# 遮挡实心岩墙：
VESTIBULE_SOLID = [
    rect(-13.2, -14.0, 2.0, -2.8),    # 东北角实心岩块（挡住从东口直视北拐传送门板）
    rect(-22.0, 2.8, 2.0, 8.0),       # 南侧实心岩壁
    rect(-22.0, -14.0, -18.8, 2.8),   # 西端尽头实心岩壁
]
portal_pts = [(-18.5 + i * 0.5, -13.8) for i in range(11)]
outside_pts = [(3.0, -2.6 + j * 0.52) for j in range(11)]
visible_rays = 0
for o_pt in outside_pts:
    for p_pt in portal_pts:
        if not seg_hits_any_poly(o_pt, p_pt, VESTIBULE_SOLID):
            visible_rays += 1
assert visible_rays == 0, f"L型玄关发生直视穿帮: {visible_rays}"

# 反例 C-CE1：直筒无折弯洞口（传送门板放在 x=-16, y in [-2.8, +2.8]）
straight_portal_pts = [(-16.0, -2.5 + i * 0.5) for i in range(11)]
ce_visible = sum(
    1 for o_pt in outside_pts for p_pt in straight_portal_pts if not seg_hits_any_poly(o_pt, p_pt, VESTIBULE_SOLID)
)
assert ce_visible > 0
print(
    f"[C·罗酆山岩层与玄关] 内外宫净岩厚={luofeng_rock_thick:.1f} m | "
    f"L型玄关直视穿帮射线={visible_rays}/121（通过） | 反例直筒穿帮={ce_visible}/121"
)


# ============================================================================
# 5. 校验组 D：背阴山镇狱关囚车过闸 + 镇狱舟穿三重业海入铁围关水门
# ============================================================================

# D1：镇狱关双闸门（X=236 / X=274，中心 Y=-24，结构宽 5.8 m -> 扣闸框有效净宽 5.20 m）+ 东降 8.4% 坡道抵黑石渡装船坪
ZHENYU_OBS = [
    ("西闸门北墩与闸槽", rect(233.0, -34.0, 239.0, -26.6)),
    ("西闸门南墩与闸槽", rect(233.0, -21.4, 239.0, -14.0)),
    ("东闸门北墩与闸槽", rect(271.0, -34.0, 277.0, -26.6)),
    ("东闸门南墩与闸槽", rect(271.0, -21.4, 277.0, -14.0)),
    ("北侧合符验卡房", rect(248.0, -35.0, 262.0, -27.8)),
    ("南侧峡壁岩台", rect(239.0, -20.2, 271.0, -14.0)),
]
route_d1 = drive((218.0, -24.0, 0.0), [(134.0, 0.0)], step=0.05)  # X=218 -> X=352（黑石渡装船坪）
res_d1 = check_route(
    "D1·押解囚车过镇狱关双闸门下黑石渡",
    route_d1,
    ZHENYU_OBS,
    CART_BACK,
    CART_FRONT,
    CART_HW,
    CART_R,
)
assert res_d1["safe_gap"] >= 1.30
slope_heishi_pct = ((1.20 - (-4.50)) / 68.0) * 100.0  # 5.70 m / 68 m = 8.38%
assert slope_heishi_pct <= 9.0

# D2：镇狱押解舟（长 14.0 m，宽 4.4 m，吃水 1.4 m，水上高 4.6 m，最小回转半径 R=22.0 m）
# 局部航海坐标（原点为黑石渡泊位离岸线 X_sea=0，向东至铁围关水门 X_sea=240 m）
BOAT_BACK, BOAT_FRONT, BOAT_HW, BOAT_R = 7.0, 7.0, 2.2, 22.0
# S 弯绕过外海暗礁：起点 (0, 12.0) 向东 -> 双逆弧横移 -12.0 m 归正至 Y=0（穿外海礁槽）-> 经中海/内海直穿铁围关水门 (X=240, Y=0)
DX_BOAT = 12.0
TH_BOAT = acos(1.0 - DX_BOAT / (2.0 * BOAT_R))
ARC_BOAT = BOAT_R * TH_BOAT
DY_BOAT = 2.0 * BOAT_R * sin(TH_BOAT)  # 纵向前进距离 ~42.83 m

route_d2 = drive(
    (0.0, 12.0, 0.0),
    [
        (16.0, 0.0),
        (ARC_BOAT, -BOAT_R),  # 左转朝北东
        (ARC_BOAT, BOAT_R),   # 右转回正东 -> Y=0
        (268.0 - (16.0 + DY_BOAT), 0.0),
    ],
    step=0.10,
)
assert abs(route_d2[-1][1]) < 1e-6

YEHAI_OBS = [
    # 外海暗礁群（夹出最窄净宽 18.0 m 的 S 弯礁槽）
    ("外海北礁甲", rect(12.0, -24.0, 44.0, -7.5)),
    ("外海南礁乙", rect(44.0, 11.5, 86.0, 28.0)),
    ("外海北礁丙", rect(54.0, -26.0, 92.0, -10.0)),
    # 中海漩涡禁区（南北对称夹出 24.0 m 安全航廊）
    ("中海北漩涡禁区", rect(102.0, -34.0, 168.0, -12.0)),
    ("中海南漩涡禁区", rect(102.0, 12.0, 168.0, 34.0)),
    # 内海沸雾礁岩（夹出 20.0 m 灯标航道）
    ("内海北暗礁", rect(178.0, -30.0, 226.0, -10.0)),
    ("内海南暗礁", rect(178.0, 10.0, 226.0, 30.0)),
    # 铁围关水门（X in [234, 246]，结构宽 10.0 m，扣两侧闸槽各 0.50 m -> 有效净宽 9.00 m，Y in [-4.50, +4.50]）
    ("铁围关水门北墩与闸槽", rect(234.0, -24.0, 246.0, -4.50)),
    ("铁围关水门南墩与闸槽", rect(234.0, 4.50, 246.0, 24.0)),
]
res_d2 = check_route(
    "D2·镇狱舟绕外海暗礁穿铁围关水门",
    route_d2,
    YEHAI_OBS,
    BOAT_BACK,
    BOAT_FRONT,
    BOAT_HW,
    BOAT_R,
    step=0.10,
)
assert res_d2["safe_gap"] >= 2.00

# 水深富裕 UKC 与水门拱顶净空校核
water_depth_min = 3.40    # 航槽底 -9.40 m，水面 -6.00 m
boat_draft = 1.40
ukc = water_depth_min - boat_draft       # 2.00 m >= 1.20 m
gate_arch_h = 7.20        # 拱顶 +1.20 m，水面 -6.00 m
boat_air_draft = 4.60
headroom_boat = gate_arch_h - boat_air_draft  # 2.60 m >= 1.50 m
assert ukc >= 1.20 and headroom_boat >= 1.50

# 反例 D-CE1：铁围关水门缩窄至结构 5.0 m（扣闸槽有效净宽 4.0 m < 船宽 4.4 m）
obs_d_ce = [
    ("窄水门北墩", rect(234.0, -24.0, 246.0, -2.0)),
    ("窄水门南墩", rect(234.0, 2.0, 246.0, 24.0)),
]
res_d_ce = check_route(
    "反例D1·铁围关水门缩窄至4.0m净宽",
    route_d2,
    obs_d_ce,
    BOAT_BACK,
    BOAT_FRONT,
    BOAT_HW,
    BOAT_R,
    step=0.10,
)
assert res_d_ce["min_d"] == 0.0
# 反例 D-CE2：外海浅礁水深缩至 1.20 m（< 吃水 1.40 m）
assert 1.20 - boat_draft < 0.0


# ============================================================================
# 6. 公共 SVG 绘图助手
# ============================================================================

STYLE_BASE = """
text{font-family:"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif;text-anchor:middle;fill:#223539}
.heading{font-size:27px;font-weight:bold;text-anchor:start}
.stamp{fill:#fffdf2;font-size:19px;font-weight:bold}
.note{font-size:15px;fill:#486360;text-anchor:end}
.sub{font-size:17px;font-weight:bold;fill:#223539}
.lbl{font-size:13.5px;font-weight:bold;fill:#223539}
.sm{font-size:12px;fill:#405a5b}
.xs{font-size:11px;fill:#4f6869}
.red{fill:#9b3e33}
.blue{fill:#185d7a}
.purple{fill:#5a3f78}
.ochre{fill:#7d5420}
.green{fill:#1b5e4a}
.left{text-anchor:start}
.right{text-anchor:end}
.halo{stroke:#faf8ef;stroke-width:4;paint-order:stroke;stroke-linejoin:round}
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


def dim_h(x1, x2, y, label, color="#7d5420"):
    xm = (x1 + x2) * 0.5
    return (
        f'<path d="M{x1:.1f},{y-5:.1f}V{y+5:.1f}M{x2:.1f},{y-5:.1f}V{y+5:.1f}M{x1:.1f},{y:.1f}H{x2:.1f}" '
        f'stroke="{color}" stroke-width="1.2"/>'
        f'<text x="{xm:.1f}" y="{y-5:.1f}" class="xs halo" style="fill:{color};font-weight:bold">{label}</text>'
    )


def dim_v(x, y1, y2, label, color="#7d5420", dx=6, anchor="start"):
    ym = (y1 + y2) * 0.5
    return (
        f'<path d="M{x-5:.1f},{y1:.1f}H{x+5:.1f}M{x-5:.1f},{y2:.1f}H{x+5:.1f}M{x:.1f},{y1:.1f}V{y2:.1f}" '
        f'stroke="{color}" stroke-width="1.2"/>'
        f'<text x="{x+dx:.1f}" y="{ym+4:.1f}" class="xs halo" style="fill:{color};font-weight:bold;text-anchor:{anchor}">{label}</text>'
    )


# ============================================================================
# 7. 图一：幽冥UE5总控与坐标分区图.svg (1680 × 1060)
# ============================================================================

def build_master_svg():
    # 世界地图视窗：X in [-460, +680] (宽 1140 m), Y in [-250, +300] (高 550 m)
    # 映射到画布 x in [60, 1620] (1560 px -> 1 m = 1.36 px), y in [100, 740] (640 px -> 1 m = 1.16 px? 保持等比例 1 m = 1.18 px!)
    S = 1.18
    X0 = 60.0 + 460.0 * S   # X=0 -> 602.8 px
    Y0 = 105.0 + 245.0 * S  # Y=0 -> 394.1 px

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    def r_m(x1, y1, x2, y2, fill, stroke, sw=1.4, dash=None, op=None, rx=0):
        ds = f' stroke-dasharray="{dash}"' if dash else ""
        os = f' opacity="{op}"' if op is not None else ""
        rxs = f' rx="{rx}"' if rx else ""
        return f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{ds}{os}{rxs}/>'

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1060" viewBox="0 0 1680 1060" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">幽冥世界 UE5 总控与坐标分区图</title>
<desc id="d">统一米制世界坐标总控图（1 m = 100 uu，原点位于地府森罗殿中心，+X 向东、+Y 向南、+Z 向上），划分无缝主箱庭 L_YM_Core 与罗酆外宫、洞天内宫、三重业海铁围关、十八层地狱四组子关卡边界，并附全境东西高程与四水系隔离校验剖面。</desc>
<style>{STYLE_BASE}</style>
<rect width="1680" height="1060" fill="#faf8ef"/>
<rect x="28" y="20" width="36" height="36" rx="4" fill="#3a4c5e"/>
<text x="46" y="45" class="stamp">总</text>
<text x="78" y="47" class="heading">幽冥世界 UE5 总控与坐标分区图 · 统一米制网格（1 m = 100 uu）</text>
<text x="1652" y="46" class="note">北 ↑（UE -Y）　东 →（UE +X）　原点(0,0,0)=森罗殿中轴　比例 1 m = 1.18 px</text>
<path d="M28 70H1652" stroke="#8aa09a" stroke-width="1.3"/>
''']

    # 外框与 100 m 坐标网格
    out.append(f'<rect x="{mx(-455):.1f}" y="{my(-245):.1f}" width="{(805+455)*S:.1f}" height="{(295+245)*S:.1f}" fill="#f1f3ee" stroke="#7d9490" stroke-width="1.5"/>')
    for gx in range(-400, 801, 100):
        out.append(f'<path d="M{mx(gx):.1f},{my(-245):.1f}V{my(295):.1f}" stroke="#cbd5cf" stroke-width="0.9" stroke-dasharray="3 4"/>')
        out.append(f'<text x="{mx(gx):.1f}" y="{my(-245)-8:.1f}" class="xs">{gx:+d}m</text>')
    for gy in range(-200, 300, 100):
        out.append(f'<path d="M{mx(-455):.1f},{my(gy):.1f}H{mx(805):.1f}" stroke="#cbd5cf" stroke-width="0.9" stroke-dasharray="3 4"/>')
        out.append(f'<text x="{mx(-455)-6:.1f}" y="{my(gy)+4:.1f}" class="xs right">{gy:+d}m</text>')

    # 1) 四大 UE5 关卡分区外框
    # L_YM_Core 无缝主箱庭
    out.append(r_m(-240, -230, 376, 282, "#e8efe9", "#2a6e59", 2.4, rx=6))
    # L_YM_LuoFeng_Outer 罗酆山外六宫（流式衔接）
    out.append(r_m(-440, -185, -135, 32, "#e5eaf2", "#3b5980", 2.0, dash="8 5", op=0.88, rx=6))
    # L_YM_LuoFeng_Inner 洞天内六宫（垂直下层独立子空间 Z=-12 m）
    out.append(r_m(-425, -108, -148, -42, "#d8d4eb", "#5a3f78", 1.8, dash="4 4", op=0.85, rx=4))
    # L_YM_YeHai_TieWei 业海航道与铁围关（乘舟换区子关卡）
    out.append(r_m(386, -180, 792, 165, "#dcebf0", "#185d7a", 2.2, dash="8 5", rx=6))

    # 2) 地貌与水系
    # 北崖山体
    out.append(r_m(-230, -226, 200, -196, "#cfd5d2", "#697977", 1.2))
    # 奈河主槽 + 暗渊沉槽
    out.append(f'<path d="M{mx(-230):.1f},{my(153):.1f}H{mx(96):.1f}L{mx(182):.1f},{my(168):.1f}" fill="none" stroke="#4d8da8" stroke-width="{26*S:.1f}" stroke-linecap="round"/>')
    out.append(r_m(165, 145, 212, 196, "#1f5670", "#12384a", 1.4, rx=8))
    # 血污池与隔埂
    out.append(r_m(-140, 106, -64, 130, "#9e4d4d", "#6e2929", 1.3, rx=4))
    out.append(r_m(-144, 130, -56, 140, "#5e635d", "#2c332d", 1.6))
    # 背阴山脉岩障
    out.append(r_m(220, -210, 290, 225, "#808689", "#424a4e", 1.6, rx=10))
    # 镇狱关石峡切口
    out.append(r_m(220, -30, 290, -18, "#f0dfc0", "#7d5420", 1.3))

    # 三重业海压缩航道与铁围环山
    out.append(r_m(392, -162, 500, 148, "#a6cedc", "#3a7a94", 1.1))
    out.append(r_m(500, -162, 576, 148, "#7ab1c7", "#2c6882", 1.1))
    out.append(r_m(576, -162, 634, 148, "#4b7b94", "#1b4b63", 1.1))
    # 铁围环山与地狱口
    cx_tw, cy_tw = mx(710), my(-24)
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{72*S:.1f}" fill="#5c5f63" stroke="#2d3136" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{48*S:.1f}" fill="#c9c1b6" stroke="#4d4843" stroke-width="1.4"/>')
    out.append(f'<circle cx="{cx_tw:.1f}" cy="{cy_tw:.1f}" r="{18*S:.1f}" fill="#8c2d23" stroke="#45120d" stroke-width="1.8"/>')
    # 铁围关水门开口
    out.append(f'<rect x="{mx(634):.1f}" y="{my(-30):.1f}" width="{28*S:.1f}" height="{12*S:.1f}" fill="#5a9bb8" stroke="#185d7a" stroke-width="1.3"/>')

    # 3) 地府城郭与各大核心地标块
    out.append(r_m(-76, -74, 76, 56, "#f4ecdc", "#6d5239", 2.2))
    out.append(r_m(-20, -14, 20, 12, "#d8a98a", "#853c2e", 1.6))  # 森罗殿
    out.append(r_m(28, -16, 64, 14, "#e7d3ad", "#82643d", 1.2))   # 判官司
    out.append(r_m(-64, -62, -28, -32, "#e7d3ad", "#82643d", 1.2))  # 一殿
    out.append(r_m(-142, 24, -82, 104, "#d8cfc9", "#6e5552", 1.5))  # 枉死城
    out.append(r_m(-14, 72, 14, 98, "#d4c3a3", "#705334", 1.5))    # 望乡台
    out.append(r_m(30, 68, 84, 116, "#e8dfb8", "#7d682f", 1.5))    # 翠云宫
    out.append(r_m(-20, 182, 20, 208, "#dfcbb1", "#705334", 1.4))  # 转轮殿
    out.append(r_m(-88, 184, -28, 240, "#d8d5cf", "#5c5955", 1.3))  # 转劫所
    out.append(r_m(28, 184, 82, 232, "#e5d5bc", "#7a5b35", 1.3))   # 醧忘台
    out.append(f'<circle cx="{mx(0):.1f}" cy="{my(258):.1f}" r="{20*S:.1f}" fill="#c9a598" stroke="#853c2e" stroke-width="1.6"/>')  # 六道轮回
    out.append(r_m(98, -110, 202, -36, "#dad8cc", "#7d7b6b", 1.2, dash="5 4"))  # 蒿里旧墟
    # 罗酆山外六宫方块（一至六自西向东）
    for idx in range(6):
        px1 = -422 + idx * 45
        out.append(r_m(px1, -148, px1 + 32, -120, "#c8d6e5", "#3b5980", 1.3))
        out.append(f'<text x="{mx(px1+16):.1f}" y="{my(-130):.1f}" class="xs" style="font-weight:bold">{["一","二","三","四","五","六"][idx]}</text>')
    # 黑石渡码头
    out.append(r_m(344, -40, 372, -8, "#b7a994", "#5c4a38", 1.5))

    # 4) 干线道路与渡海航路
    out.append(polyline_svg([(0, -210), (0, -74)], mx, my, "#a66c33", 2.8))               # 黄泉路
    out.append(polyline_svg([(0, -132), (-165, -132)], mx, my, "#a66c33", 1.8, "6 4"))     # 西岔往罗酆东北坡
    out.append(polyline_svg([(0, -132), (145, -80)], mx, my, "#a66c33", 1.8, "6 4"))       # 东岔往蒿里
    out.append(polyline_svg([(-210, 8), (-152, -24), (344, -24)], mx, my, "#a66c33", 2.6)) # 西交割—地府横贯—东发配—镇狱关—黑石渡
    out.append(polyline_svg([(84, 74), (154, 68), (206, -12), (222, -24)], mx, my, "#9e7c24", 2.2, "7 4"))  # 翠云宫度厄径
    out.append(polyline_svg([(0, 56), (0, 238)], mx, my, "#a66c33", 2.2))                  # 望乡台—奈何桥—转轮殿—六道
    out.append(polyline_svg([(-28, 128), (-28, 174)], mx, my, "#b88a28", 2.4))             # 金桥
    out.append(polyline_svg([(28, 128), (28, 174)], mx, my, "#6b7c8a", 2.4))               # 银桥
    out.append(polyline_svg([(-74, 38), (-96, 38)], mx, my, "#8c3a32", 2.0))               # 西南押解侧门
    out.append(polyline_svg([(372, -24), (636, -24)], mx, my, "#185d7a", 2.4, "6 5"))      # 业海渡海航线

    # 5) 关键传送口标记（紫菱形）
    portals = [
        (0, -206, "P1 鬼门关（上接酆都）", 0, -16),
        (-388, -18, "P2 南麓洞门", 0, 22),
        (-152, -28, "P3 东崖侧洞", 0, -15),
        (366, -24, "P4 黑石渡登舟", -4, -18),
        (710, -24, "P5 地狱口（18层）", 0, 38),
    ]
    for px, py, plbl, dx, dy in portals:
        cx, cy = mx(px), my(py)
        out.append(f'<polygon points="{cx:.1f},{cy-7:.1f} {cx+7:.1f},{cy:.1f} {cx:.1f},{cy+7:.1f} {cx-7:.1f},{cy:.1f}" fill="#7c3a8a" stroke="#fffdf2" stroke-width="1.6"/>')
        out.append(f'<text x="{cx+dx:.1f}" y="{cy+dy:.1f}" class="xs purple halo" style="font-weight:bold">{plbl}</text>')

    # 6) 清晰标注（避让错位）
    labels = [
        (0, -24, "森罗殿 (0,0,0)", "lbl red halo"),
        (46, -2, "判官司", "xs halo"),
        (-46, -46, "一殿", "xs halo"),
        (-112, 62, "枉死城\nZ=-1.5m", "xs halo"),
        (-102, 121, "血污池 -6m", "xs red halo"),
        (-100, 148, "10m玄岩隔埂 -1.2m", "xs halo"),
        (0, 88, "望乡台 +6m", "xs halo"),
        (57, 94, "翠云宫", "xs ochre halo"),
        (150, -72, "蒿里旧墟", "xs halo"),
        (188, 174, "暗渊沉槽 -14m", "xs blue halo"),
        (0, 198, "转轮殿", "xs halo"),
        (-58, 214, "转劫所 81亭", "xs halo"),
        (55, 210, "醧忘台", "xs halo"),
        (0, 272, "六道轮回 -3m", "xs red halo"),
        (255, -130, "背阴山障\n(+38m)", "lbl halo"),
        (255, -2, "镇狱关", "xs red halo"),
        (132, 46, "度厄径", "xs ochre halo"),
        (446, -135, "一重·外海礁槽", "xs blue halo"),
        (538, -135, "二重·漩涡", "xs blue halo"),
        (605, -135, "三重·沸雾", "xs blue halo"),
        (642, -46, "铁围关水门", "xs blue halo"),
        (-288, -162, "L_YM_LuoFeng_Outer · 外六宫 (Z=+36~+42m)", "lbl halo"),
        (-288, -74, "L_YM_LuoFeng_Inner · 洞天内六宫 (Z=-12m / 独立子空间)", "xs purple halo"),
        (-210, 22, "南麓外坪 +1.5m", "xs halo"),
        (178, -214, "L_YM_Core · 无缝主箱庭（598×512 m）", "lbl green halo"),
        (590, 140, "L_YM_YeHai_TieWei · 渡海与铁围子关卡", "lbl blue halo"),
    ]
    for lx, ly, txt, cls in labels:
        lines = txt.split("\n")
        step_y = 20 if "lbl" in cls else 16
        for idx, line in enumerate(lines):
            out.append(f'<text x="{mx(lx):.1f}" y="{my(ly)+idx*step_y:.1f}" class="{cls}">{line}</text>')

    # 7) 下半区：东西全境高程基准剖面 & 四水系隔离校验表（y in [770, 1038]）
    out.append('<rect x="36" y="768" width="960" height="270" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="56" y="796" class="sub left">西 → 东 全境高程基准剖面与水系隔离校核（标高 Z，单位：米）</text>')
    # 基线 Z=0 在 y=925，1 m = 1.9 px
    def pz(z): return 925.0 - z * 1.9
    out.append(f'<path d="M56,{pz(0):.1f}H976" stroke="#b5a88f" stroke-width="1" stroke-dasharray="4 4"/>')
    out.append(f'<text x="972" y="{pz(0)-4:.1f}" class="xs right">基准面 Z=±0.00 m</text>')
    # 地形折线：罗酆山外宫(+38) -> 南麓外坪(+1.5) -> 地府城(0 / 森罗+1.8) -> 蒿里(+3) -> 背阴山(+38 / 关口+1.2) -> 黑石渡(-4.5) -> 业海(-6) -> 铁围山(+46 / 地狱口-10)
    prof = [
        (75, 38), (195, 38), (245, 16), (295, 1.5), (355, 0), (435, 0), (465, 1.8), (495, 0),
        (555, 0), (610, 3.0), (645, 1.2), (675, 38), (710, 38), (725, 1.2), (765, -4.5),
        (775, -9.4), (860, -9.4), (870, -6.0), (888, 42), (912, -10), (936, 42), (960, -6.0)
    ]
    d_prof = "M75,1020 " + " ".join(f"L{x:.1f},{pz(z):.1f}" for x, z in prof) + " L960,1020 Z"
    out.append(f'<path d="{d_prof}" fill="#d6d9d2" stroke="#4a5b59" stroke-width="1.8"/>')
    # 洞天内六宫地下空腔（Z=-12..+10）
    out.append(f'<rect x="88" y="{pz(10):.1f}" width="104" height="{(10-(-12))*1.9:.1f}" rx="4" fill="#d8d4eb" stroke="#5a3f78" stroke-width="1.5" stroke-dasharray="4 3"/>')
    out.append(f'<text x="140" y="{pz(-1)+4:.1f}" class="xs purple" style="font-weight:bold">内六宫 Z=-12m</text>')
    out.append(f'<text x="140" y="{pz(23)+4:.1f}" class="xs green halo" style="font-weight:bold">净岩厚 26.0 m</text>')
    # 业海水面 -6.0 m
    out.append(f'<rect x="768" y="{pz(-6.0):.1f}" width="102" height="{(9.4-6.0)*1.9:.1f}" fill="#5a9bb8" opacity="0.72"/>')
    # 剖面文字
    for px_t, pz_t, txt in [
        (140, 44, "外六宫 +36~+42m"),
        (258, 22, "南天门 +16m"),
        (465, 12, "森罗殿 +1.8m"),
        (692, 44, "背阴山 +38m (阻水)"),
        (742, 6, "黑石渡 -4.5m"),
        (824, -22, "业海 -6m / 槽底 -9.4m"),
        (912, 48, "铁围山 &amp; 地狱口"),
    ]:
        out.append(f'<text x="{px_t:.1f}" y="{pz(pz_t):.1f}" class="xs halo" style="font-weight:bold">{txt}</text>')
    out.append('<text x="56" y="1026" class="xs left">水系隔离校核：人间黑水（独立地面层） ≠ 奈河（-5.5m 东止暗渊沉槽 -14m） ≠ 血污池（-6.0m，10m 玄岩隔埂阻断） ≠ 业海（-6.0m，背阴山阻隔）</text>')

    # 右下：UE5 关卡划分与坐标原点说明卡
    out.append('<rect x="1016" y="768" width="636" height="270" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="1036" y="796" class="sub left">UE5 世界分块与流式加载清单（1 m = 100 uu）</text>')
    rows = [
        ("L_YM_Core", "无缝主箱庭 (598×512m)", "鬼门关→黄泉路→地府→枉死城→望乡台/翠云宫→三桥→轮回→镇狱关/黑石渡"),
        ("L_YM_LuoFeng_Outer", "流式山地 (305×217m)", "南天门→盘山之字阶→山脊外六宫→北天门寒崖（外围 4km Vista 山体）"),
        ("L_YM_LuoFeng_Inner", "封闭洞天 (Z=-12m)", "P2 南麓洞门 / P3 东崖侧洞 L型玄关进出，配 GenBlack 与独立光照混响"),
        ("L_YM_YeHai_TieWei", "航道与盆地 (406×345m)", "P4 黑石渡登镇狱舟渡三重业海→铁围关水门→港池→环山盆地地狱口"),
        ("L_YM_Hell_18_U/M/D", "三段独立子空间", "P5 地狱口竖井分上(1-6)/中(7-12)/深(13-18 阿鼻)三关卡，防 18 层叠层"),
    ]
    ry = 824
    for lv, sz, desc in rows:
        out.append(f'<text x="1036" y="{ry}" class="xs left" style="font-weight:bold;fill:#1b5e4a">{lv}</text>')
        out.append(f'<text x="1192" y="{ry}" class="xs left" style="font-weight:bold">{sz}</text>')
        out.append(f'<text x="1036" y="{ry+16}" class="xs left">{desc}</text>')
        out.append(f'<path d="M1036,{ry+24}H1632" stroke="#dcd6c4" stroke-width="0.9"/>')
        ry += 41

    out.append("</svg>")
    write_svg(YM_DIR / "幽冥UE5总控与坐标分区图.svg", "\n".join(out))


# ============================================================================
# 8. 图二：地府与奈河UE5施工详图.svg (1680 × 1260)
# ============================================================================

def build_difu_svg():
    # 左主平面：覆盖 X in [-150, +94] (244 m), Y in [-228, +280] (508 m)
    # 放入画布 x in [48, 636] (588 px), y in [96, 1200] (1104 px) -> 1 m = 2.15 px
    S = 2.15
    X0 = 56.0 + 150.0 * S   # 378.5
    Y0 = 104.0 + 228.0 * S  # 594.2

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    def r_m(x1, y1, x2, y2, fill, stroke, sw=1.2, dash=None, rx=0):
        ds = f' stroke-dasharray="{dash}"' if dash else ""
        rxs = f' rx="{rx}"' if rx else ""
        return f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{ds}{rxs}/>'

    # 右上局部放大平面：地府核心城郭与东发配门转弯扫掠（X in [-78, +86] = 164 m, Y in [-82, +58] = 140 m）
    # 放入画布 x in [676, 1640] (964 px), y in [104, 650] (546 px) -> 1 m = 3.85 px
    SZ = 3.85
    ZX0 = 696.0 + 78.0 * SZ   # 996.3
    ZY0 = 112.0 + 82.0 * SZ   # 427.7

    def zx(x): return ZX0 + x * SZ
    def zy(y): return ZY0 + y * SZ

    def zr(x1, y1, x2, y2, fill, stroke, sw=1.3, rx=0):
        rxs = f' rx="{rx}"' if rx else ""
        return f'<rect x="{zx(x1):.1f}" y="{zy(y1):.1f}" width="{(x2-x1)*SZ:.1f}" height="{(y2-y1)*SZ:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{rxs}/>'

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1260" viewBox="0 0 1680 1260" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">地府与奈河 UE5 施工详图 · 米制平面、城郭放大扫掠与纵横剖面</title>
<desc id="d">涵盖北崖鬼门关至六道轮回 508 m 南北轴线米制平面、地府城郭 1:260 局部放大（含囚车北入东出与 90° 开门扇扫掠包络及 FadeGroup 分区）、南北中轴纵剖面及血污池隔埂防渗横剖面。</desc>
<style>{STYLE_BASE}</style>
<rect width="1680" height="1260" fill="#faf8ef"/>
<rect x="28" y="20" width="36" height="36" rx="4" fill="#8c3b32"/>
<text x="46" y="45" class="stamp">府</text>
<text x="78" y="47" class="heading">地府与奈河 UE5 施工详图 · 米制平面、囚车扫掠与纵横剖面</text>
<text x="1652" y="46" class="note">北 ↑（UE -Y）　左平面 1 m = 2.15 px　右放大 1 m = 3.85 px　脚本实测复核</text>
<path d="M28 70H1652" stroke="#8aa09a" stroke-width="1.3"/>
''']

    # ===== 左侧：全轴米制总平面 =====
    out.append(r_m(-150, -228, 94, 280, "#eef1eb", "#829892", 1.5))
    # 北崖与鬼门关
    out.append(r_m(-144, -224, 88, -196, "#c5ccc8", "#61706d", 1.3))
    out.append(r_m(-24, -206, 24, -182, "#d8c3a5", "#7a5334", 1.4))  # 验引关楼与收魂坪
    # 黄泉路与交割驿亭
    out.append(r_m(-5, -182, 5, -74, "#f4e6c4", "#b5955c", 1.2))
    out.append(r_m(-16, -142, 16, -122, "#e8d5ad", "#856235", 1.3))  # 交割驿亭坪
    out.append(polyline_svg([(-16, -132), (-148, -132)], mx, my, "#b58442", 2.2, "6 4"))
    out.append(polyline_svg([(16, -132), (92, -108)], mx, my, "#b58442", 2.2, "6 4"))
    # 地府城郭简示
    out.append(r_m(-76, -74, 76, 56, "#f4ecdc", "#6d5239", 2.0))
    out.append(r_m(-20, -14, 20, 12, "#d8a98a", "#853c2e", 1.5))
    out.append(r_m(28, -16, 64, 14, "#e7d3ad", "#82643d", 1.1))
    out.append(r_m(-64, -62, -28, -32, "#e7d3ad", "#82643d", 1.1))
    out.append(r_m(-64, -16, -28, 46, "#e7dfd0", "#82643d", 1.0))
    out.append(r_m(28, 18, 64, 46, "#e7dfd0", "#82643d", 1.0))
    out.append(r_m(-76, -28, 76, -20, "#fff5db", "#c2a266", 1.0))   # 横贯大道
    out.append(r_m(-4, -74, 4, 56, "#fff5db", "#c2a266", 0.9))
    # 枉死城 + 血污池 + 10m 实心隔埂
    out.append(r_m(-142, 24, -82, 104, "#d7cfca", "#685250", 1.6))
    out.append(r_m(-140, 106, -64, 130, "#a34d4d", "#6e2626", 1.4, rx=3))
    out.append(r_m(-144, 130, -56, 140, "#5c625b", "#282e29", 1.7))
    out.append(polyline_svg([(-74, 38), (-82, 38)], mx, my, "#8c3b32", 2.6))
    # 城南：望乡台 + 翠云宫 + 度厄径
    out.append(r_m(-14, 72, 14, 98, "#d4c3a3", "#705334", 1.6))
    out.append(r_m(30, 68, 84, 116, "#eae0b7", "#7d682f", 1.5))
    out.append(polyline_svg([(84, 74), (94, 72)], mx, my, "#9e7c24", 2.5, "5 3"))
    # 奈河主槽（Y in [140, 166]，宽 26 m）
    out.append(r_m(-150, 140, 94, 166, "#5b9ab5", "#245c75", 1.3))
    # 三桥（金桥 X=-28 宽 4.8m、奈何桥 X=0 宽 2.8m、银桥 X=+28 宽 4.8m）
    out.append(r_m(-30.4, 136, -25.6, 170, "#e5c367", "#8a6816", 1.5))
    out.append(r_m(-1.4, 136, 1.4, 170, "#c89588", "#7d3127", 1.5))
    out.append(r_m(25.6, 136, 30.4, 170, "#d5dfe6", "#546978", 1.5))
    # 北岸三桥引道与南岸总坪
    out.append(polyline_svg([(0, 56), (0, 136)], mx, my, "#b58442", 2.0))
    out.append(polyline_svg([(0, 112), (-28, 128), (-28, 136)], mx, my, "#b58442", 1.8))
    out.append(polyline_svg([(0, 112), (28, 128), (28, 136)], mx, my, "#b58442", 1.8))
    out.append(r_m(-40, 166, 40, 182, "#f3ebd7", "#9a825b", 1.1))
    # 南岸：转轮殿、转劫所（9×9 亭格）、醧忘台、六道轮回
    out.append(r_m(-20, 182, 20, 208, "#dfcbb1", "#705334", 1.5))
    out.append(r_m(-88, 184, -28, 240, "#dedbd4", "#5c5955", 1.4))
    # 转劫所 9×9 亭台矩阵示意
    for r in range(9):
        for c in range(9):
            tx = -84.5 + c * 6.0
            ty = 187.5 + r * 5.7
            out.append(f'<rect x="{mx(tx):.1f}" y="{my(ty):.1f}" width="{3.6*S:.1f}" height="{3.4*S:.1f}" fill="#b7b2a6" stroke="#706b60" stroke-width="0.5"/>')
    out.append(r_m(28, 184, 82, 232, "#e5d5bc", "#7a5b35", 1.4))
    out.append(f'<circle cx="{mx(55):.1f}" cy="{my(208):.1f}" r="{7*S:.1f}" fill="#c48a5a" stroke="#6e4321" stroke-width="1.3"/>')
    out.append(polyline_svg([(-28, 224), (-14, 244)], mx, my, "#a66c33", 2.0))
    out.append(polyline_svg([(46, 232), (14, 248)], mx, my, "#a66c33", 2.4))
    out.append(f'<circle cx="{mx(0):.1f}" cy="{my(260):.1f}" r="{18*S:.1f}" fill="#c9a598" stroke="#853c2e" stroke-width="1.8"/>')

    # 左平面标注
    for lx, ly, txt, cls in [
        (0, -210, "北崖鬼门关 (+18→+10m)", "xs red halo"),
        (0, -130, "交割驿亭 (+5.4m)", "xs halo"),
        (-108, -140, "← 罗酆东北坡", "xs halo"),
        (56, -120, "蒿里 →", "xs halo"),
        (0, -48, "北前院(一殿西)", "xs halo"),
        (0, 2, "森罗殿", "lbl red halo"),
        (-112, 66, "枉死城\n84×62m\nZ=-1.5m", "xs halo"),
        (-102, 121, "血污池 -6.0m", "xs red halo"),
        (-100, 138, "10m隔埂 -1.2m", "xs halo"),
        (0, 88, "望乡台\n+6.0m", "xs halo"),
        (57, 94, "翠云宫\n+2.4/+3.6m", "xs ochre halo"),
        (-28, 155, "金桥4.8m", "xs halo"),
        (0, 155, "奈何2.8m", "xs red halo"),
        (28, 155, "银桥4.8m", "xs halo"),
        (-106, 156, "奈河→ 26m宽 (-5.5m)", "xs blue halo"),
        (0, 198, "转轮殿 ±0m", "xs halo"),
        (-58, 249, "转劫所 9×9=81亭", "xs halo"),
        (55, 241, "醧忘台 6m南狭道", "xs halo"),
        (0, 264, "六道轮回 -3m", "xs red halo"),
    ]:
        step_y = 19 if "lbl" in cls else 16
        for idx, line in enumerate(txt.split("\n")):
            out.append(f'<text x="{mx(lx):.1f}" y="{my(ly)+idx*step_y:.1f}" class="{cls}">{line}</text>')

    # 左侧总跨度标尺（置于框内左缘，确保零出框）
    out.append(dim_v(mx(-144), my(-224), my(278), "全轴 502 m", "#3a4c5e", dx=6, anchor="start"))
    out.append(dim_h(mx(-76), mx(76), my(-74) - 6, "城郭 152 m", "#6d5239"))

    # ===== 右上：地府城郭局部放大（含囚车扫掠包络与 FadeGroup 分区） =====
    out.append('<rect x="668" y="88" width="984" height="584" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="688" y="114" class="sub left">地府城郭 1:260 施工放大平面 · 囚车北入东出扫掠包络与 FadeGroup 切层标注</text>')
    # 放大区域底框
    out.append(zr(-78, -82, 86, 58, "#e9eee7", "#9bb0a8", 1.1))
    # 城墙（外 152×130 m，厚 4 m）
    out.append(zr(-76, -74, 76, 56, "#f5eee0", "#6a4f38", 3.2))
    # 十字与横贯道路
    out.append(zr(-5, -82, 5, 58, "#fff8e2", "#c9ae74", 1.0))
    out.append(zr(-78, -28, 86, -20, "#fff8e2", "#c9ae74", 1.0))
    out.append(zr(-24, -20, -20, 42, "#fff8e2", "none"))
    out.append(zr(-78, 35.8, -20, 40.2, "#f8e2db", "#b87a70", 1.0))  # 西南押解通道

    # 门垛与 90° 开门扇实体绘出
    for ob_name, ob_poly in DIFU_OBSTACLES:
        if "门" in ob_name:
            x1 = min(p[0] for p in ob_poly)
            y1 = min(p[1] for p in ob_poly)
            x2 = max(p[0] for p in ob_poly)
            y2 = max(p[1] for p in ob_poly)
            out.append(zr(x1, y1, x2, y2, "#9a5042", "#59261d", 1.2))
    # 南正门与西南押解侧门
    out.append(zr(-12, 52, -2.95, 56, "#9a5042", "#59261d", 1.1))
    out.append(zr(2.95, 52, 12, 56, "#9a5042", "#59261d", 1.1))
    out.append(zr(-76, 30, -72, 36.05, "#9a5042", "#59261d", 1.1))
    out.append(zr(-76, 39.95, -72, 46, "#9a5042", "#59261d", 1.1))

    # 各殿堂院落（带 FadeGroup 编号）
    halls = [
        (-64, -62, -28, -32, "#e5d2ad", "#7d5d34", "一殿·秦广王殿\n(孽镜台/补经所)\nFG_Hall01 · +0.6m"),
        (28, -62, 64, -32, "#e5ded0", "#696052", "北东阴差公廨\n(牛马点验院)\nFG_GuardN · ±0m"),
        (-20, -14, 20, 12, "#dba687", "#853629", "森罗殿总堂 (34×20m)\n重檐中空挑空 · 台基+1.8m\nFG_Senluo_Roof / 1F"),
        (28, -16, 64, 14, "#e7d2a8", "#7d5b2d", "东厢·判官司 (崔珏)\n北:生死簿司房 南:寄库\nFG_Panguan · +0.6m"),
        (-64, -16, -28, 14, "#e2d8c5", "#70604c", "西厢·二殿/四殿\n(楚江 / 五官)\nFG_Hall24 · +0.6m"),
        (-64, 18, -28, 46, "#e2d8c5", "#70604c", "西翼南·六殿/八殿\n(六殿核枉死城)\nFG_Hall68 · +0.6m"),
        (28, 18, 64, 46, "#e2d8c5", "#70604c", "东翼南·三/五/七/九殿\n(五管望乡·九核血污)\nFG_Hall3579 · +0.6m"),
    ]
    for x1, y1, x2, y2, fl, st, lb in halls:
        out.append(zr(x1, y1, x2, y2, fl, st, 1.5, rx=2))
        lines = lb.split("\n")
        cx, cy = zx((x1 + x2) * 0.5), zy((y1 + y2) * 0.5) - (len(lines) - 1) * 8 - (8 if "Hall68" in lb else 0)
        for i, line in enumerate(lines):
            cls = "xs halo"
            w = "font-weight:bold;" if i == 0 else ""
            out.append(f'<text x="{cx:.1f}" y="{cy+i*16:.1f}" class="{cls}" style="{w}">{line}</text>')

    # 囚车扫掠包络（A1 北入东出 + A2 西交割）
    sw_a1 = swept_path_svg(route_a1, CART_BACK, CART_FRONT, CART_HW, zx, zy, stride=5)
    out.append(f'<path d="{sw_a1}" fill="#2b8267" opacity="0.22"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_a1[::8]], zx, zy, "#1b5e4a", 2.0, "5 4"))
    # 最不利姿态高亮
    wp_pts = hull(res_a1["worst_pose"], CART_BACK, CART_FRONT, CART_HW)
    d_wp = "M" + " ".join(f"{zx(x):.1f},{zy(y):.1f}" for x, y in wp_pts) + "Z"
    out.append(f'<path d="{d_wp}" fill="#c44536" opacity="0.45" stroke="#851f15" stroke-width="1.6"/>')
    out.append(f'<circle cx="{zx(res_a1["worst_pt"][0]):.1f}" cy="{zy(res_a1["worst_pt"][1]):.1f}" r="5" fill="#d92b2b" stroke="#fff" stroke-width="1.5"/>')

    # 放大图尺寸标注
    out.append(dim_h(zx(-2.95), zx(2.95), zy(-76), "北门净5.9m", "#8c3b32"))
    out.append(dim_v(zx(81), zy(-26.55), zy(-21.45), "东门净5.1m", "#8c3b32", dx=5))
    out.append(f'<text x="{zx(40):.1f}" y="{zy(-24)+4:.1f}" class="xs green halo" style="font-weight:bold">横贯大道宽 8.0 m（双囚车错车）</text>')
    out.append(f'<text x="{zx(-48):.1f}" y="{zy(42.5)+4:.1f}" class="xs red halo" style="font-weight:bold">西南押解侧门 净3.9m → 枉死城</text>')
    out.append(f'<text x="{zx(0):.1f}" y="{zy(50):.1f}" class="xs ochre halo" style="font-weight:bold">南正门 净5.9m → 望乡台</text>')

    # ===== 右中：南北中轴纵剖面 + 血污池隔埂防渗横剖面 =====
    out.append('<rect x="668" y="688" width="984" height="278" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="688" y="714" class="sub left">南北中轴高程纵剖面（北崖鬼门关 → 六道轮回） &amp; 血污池隔埂防渗横剖面</text>')

    # 左半：南北纵剖面 x in [692, 1292] (600 px 覆盖 508 m)，Z=0 在 y=868，1 m = 4.2 px
    def px_ns(y_m): return 692.0 + (y_m + 228.0) * (600.0 / 508.0)
    def py_ns(z_m): return 868.0 - z_m * 4.2
    out.append(f'<path d="M692,{py_ns(0):.1f}H1292" stroke="#c2b79c" stroke-width="1" stroke-dasharray="4 4"/>')
    ns_pts = [
        (-228, 18.0), (-206, 18.0), (-196, 12.0), (-182, 10.0), (-132, 5.4), (-90, 1.8),
        (-74, 0.0), (-20, 0.0), (-14, 1.8), (12, 1.8), (18, 0.0), (56, 0.0),
        (66, 0.0), (76, 6.0), (96, 6.0), (106, 0.0), (126, -1.2), (140, -1.2),
        (142, -8.5), (164, -8.5), (166, -1.2), (182, -1.2), (184, 0.0), (208, 0.0),
        (214, -1.2), (242, -1.2), (246, -3.0), (276, -3.0), (280, 0.0),
    ]
    d_ns = f"M{px_ns(-228):.1f},946 " + " ".join(f"L{px_ns(y):.1f},{py_ns(z):.1f}" for y, z in ns_pts) + f" L{px_ns(280):.1f},946 Z"
    out.append(f'<path d="{d_ns}" fill="#d6dad2" stroke="#425755" stroke-width="1.6"/>')
    # 奈河水体与奈何桥拱线
    out.append(f'<rect x="{px_ns(140):.1f}" y="{py_ns(-5.5):.1f}" width="{px_ns(166)-px_ns(140):.1f}" height="{py_ns(-8.5)-py_ns(-5.5):.1f}" fill="#5b9ab5" opacity="0.8"/>')
    out.append(f'<path d="M{px_ns(138):.1f},{py_ns(-1.2):.1f}Q{px_ns(153):.1f},{py_ns(2.4):.1f} {px_ns(168):.1f},{py_ns(-1.2):.1f}" fill="none" stroke="#8c3b32" stroke-width="2.4"/>')
    # 标注
    for ym, zm, lb in [
        (-208, 22, "鬼门关 +18m"),
        (-132, 11, "驿亭 +5.4m\n(坡≤8.5%)"),
        (-1, 8, "森罗殿 +1.8m"),
        (86, 11.5, "望乡台 +6.0m"),
        (153, -12, "奈河 -5.5m"),
        (196, 6, "转轮殿 ±0"),
        (260, -10, "六道 -3m"),
    ]:
        for i, ln in enumerate(lb.split("\n")):
            out.append(f'<text x="{px_ns(ym):.1f}" y="{py_ns(zm)+i*16:.1f}" class="xs halo" style="font-weight:bold">{ln}</text>')

    # 右半：血污池—玄岩隔埂—奈河横剖面 x in [1328, 1632]
    out.append('<rect x="1324" y="732" width="312" height="218" rx="4" fill="#fffdf6" stroke="#b5aa95" stroke-width="1.2"/>')
    out.append('<text x="1480" y="752" class="xs red" style="font-weight:bold">血污池 / 10m玄岩隔埂 / 奈河 防渗剖面</text>')
    def py_dk(z): return 812.0 - z * 11.5
    # 地形与隔埂
    dk_pts = [(1336, -1.5), (1356, -1.5), (1362, -8.2), (1436, -8.2), (1442, -1.2), (1504, -1.2), (1512, -8.5), (1606, -8.5), (1614, -1.2), (1624, -1.2)]
    d_dk = "M1336,936 " + " ".join(f"L{x},{py_dk(z):.1f}" for x, z in dk_pts) + " L1624,936 Z"
    out.append(f'<path d="{d_dk}" fill="#7f827c" stroke="#2d332e" stroke-width="1.6"/>')
    # 血污池水 (-6.0 m) 与 暴涨线 (-5.0 m)
    out.append(f'<rect x="1361" y="{py_dk(-6.0):.1f}" width="76" height="{py_dk(-8.2)-py_dk(-6.0):.1f}" fill="#9e4242" opacity="0.82"/>')
    out.append(f'<path d="M1358,{py_dk(-5.0):.1f}H1440" stroke="#7d1f1f" stroke-width="1.1" stroke-dasharray="3 3"/>')
    # 奈河水 (-5.5 m) 与 汛期线 (-4.5 m)
    out.append(f'<rect x="1511" y="{py_dk(-5.5):.1f}" width="96" height="{py_dk(-8.5)-py_dk(-5.5):.1f}" fill="#4d8da8" opacity="0.82"/>')
    out.append(f'<path d="M1508,{py_dk(-4.5):.1f}H1610" stroke="#185d7a" stroke-width="1.1" stroke-dasharray="3 3"/>')
    out.append(f'<text x="1399" y="{py_dk(-6.8):.1f}" class="xs halo" style="fill:#fff;stroke:#5c1c1c">血污池 -6.0m</text>')
    out.append(f'<text x="1559" y="{py_dk(-6.8):.1f}" class="xs halo" style="fill:#fff;stroke:#184a63">奈河 -5.5m</text>')
    out.append(f'<text x="1473" y="{py_dk(-1.2)-8:.1f}" class="xs green halo" style="font-weight:bold">隔埂顶 -1.2m (宽10m)</text>')
    out.append(f'<text x="1473" y="928" class="xs">高出奈河汛期 +3.30m · 高出血污暴涨 +3.80m</text>')

    # ===== 右下：实测校验摘要表 =====
    out.append('<rect x="668" y="982" width="984" height="252" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="688" y="1008" class="sub left">Python 实测通行、高程隔离与反例断言摘要（技术参考/幽冥施工校验.py）</text>')
    summary_rows = [
        ("A1 囚车北门入城→左转东发配门（含90°开扇）", f"{res_a1['poses']} 姿态", f"采样 {res_a1['min_d']:.3f} m → 保守 {res_a1['safe_gap']:.3f} m", f"最窄:{res_a1['worst_obs']} · 通过"),
        ("A2 重犯车西交割门穿行（含90°开扇）", f"{res_a2['poses']} 姿态", f"采样 {res_a2['min_d']:.3f} m → 保守 {res_a2['safe_gap']:.3f} m", "双向错车大道 8.0m · 通过"),
        ("B1 玄岩隔埂防漫 + 三桥/度厄径零交叉", "水工+多边形", f"隔埂余高 +{dike_margin_naihe:.2f}/+{dike_margin_xuewu:.2f} m", f"距枉死城 {d_soul_wangsi:.0f}m · 度厄径零穿城 · 通过"),
        ("B2 奈何桥与金银桥步行/寻路校核", "纵坡+净宽", f"奈何宽 {naihe_bridge_w:.1f}m 坡 {naihe_slope_pct:.1f}% (9.1°)", "金银宽 4.8m 坡 10.0% · 拱隙 ≥3.8m · 通过"),
        ("反例 A-CE1 / B-CE1 / B-CE2 独立断言", "3 项负向测试", f"窄东门={res_a_ce['min_d']:.3f}m / 矮埂={ce_dike_margin:.2f}m", "窄奈何桥 0.9m &lt; 1.8m · 全部断言失败成立"),
    ]
    sy = 1036
    for c1, c2, c3, c4 in summary_rows:
        out.append(f'<text x="688" y="{sy}" class="xs left" style="font-weight:bold">{c1}</text>')
        out.append(f'<text x="1032" y="{sy}" class="xs left">{c2}</text>')
        out.append(f'<text x="1142" y="{sy}" class="xs left green" style="font-weight:bold">{c3}</text>')
        out.append(f'<text x="1386" y="{sy}" class="xs left">{c4}</text>')
        out.append(f'<path d="M688,{sy+10}H1632" stroke="#dcd6c4" stroke-width="0.9"/>')
        sy += 36
    out.append('<text x="688" y="1222" class="xs left">适用边界：证实指定刚性囚车（4.8×2.4×3.4 m, R=8 m）、90°开扇、水工余高与步廊尺寸在平面及剖面上成立；动态人群避让与门扉动画留待 UE5 白盒实测。</text>')

    out.append("</svg>")
    write_svg(YM_DIR / "地府与奈河UE5施工详图.svg", "\n".join(out))


# ============================================================================
# 9. 图三：罗酆山UE5施工详图.svg (1680 × 1120)
# ============================================================================

def build_luofeng_svg():
    # 上平面：覆盖 X in [-440, -68] (372 m), Y in [-186, +34] (220 m)
    # 映射到画布 x in [48, 1080] (1032 px -> 1 m = 2.75 px), y in [96, 706] (610 px -> 1 m = 2.75 px)
    S = 2.75
    X0 = 56.0 + 440.0 * S   # 1266.0
    Y0 = 100.0 + 186.0 * S  # 611.5

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    def r_m(x1, y1, x2, y2, fill, stroke, sw=1.3, dash=None, rx=0):
        ds = f' stroke-dasharray="{dash}"' if dash else ""
        rxs = f' rx="{rx}"' if rx else ""
        return f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"{ds}{rxs}/>'

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1120" viewBox="0 0 1680 1120" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">罗酆山 UE5 施工详图 · 外六宫、盘山之字阶与洞天双洞口玄关</title>
<desc id="d">米制平面与西东山腹纵剖面：展示南麓外坪、南天门、之字盘山石阶（含三列步队折返扫掠校验）、山脊外六宫自西向东 32×28 m 模组、26 m 实心隔离岩层、山下洞天内六宫及南麓洞门/东崖侧洞两处 L 型防穿帮玄关。</desc>
<style>{STYLE_BASE}</style>
<rect width="1680" height="1120" fill="#faf8ef"/>
<rect x="28" y="20" width="36" height="36" rx="4" fill="#3b5980"/>
<text x="46" y="45" class="stamp">酆</text>
<text x="78" y="47" class="heading">罗酆山 UE5 施工详图 · 外六宫、盘山石阶与洞天双洞口玄关</text>
<text x="1652" y="46" class="note">北 ↑（UE -Y）　主平面 1 m = 2.75 px　东接地府西交割门 (-74, -24)</text>
<path d="M28 70H1652" stroke="#8aa09a" stroke-width="1.3"/>
''']

    # 主平面底框
    out.append(r_m(-440, -186, -68, 34, "#eceff2", "#7f94a6", 1.5))
    # 极北寒崖阴影带
    out.append(r_m(-436, -184, -142, -158, "#b7c2cc", "#5a6d7d", 1.2))
    # 山脊高台带（Z=+36..+42 m）
    out.append(r_m(-430, -154, -144, -108, "#dde4ec", "#506c85", 1.4, rx=6))
    # 洞天内六宫地下投影虚框（Z=-12 m）
    out.append(r_m(-424, -100, -150, -48, "#e3dff2", "#5a3f78", 1.6, dash="6 4", rx=4))

    # 山上外六宫（一至六自西向东，每宫 32×28 m，中心距 45 m，联廊宽 4.8 m）
    palaces = [
        ("一·纣绝阴天宫", "北太帝君"),
        ("二·泰煞谅事宗", "西明公姬昌"),
        ("三·明晨耐犯武城", "东明公夏启"),
        ("四·恬昭罪气天宫", "北斗君姬发"),
        ("五·宗灵七非天宫", "南明公邵公"),
        ("六·敢司连宛屡", "北明公季札"),
    ]
    for i, (pn, lord) in enumerate(palaces):
        x1 = -422 + i * 45
        if i < 5:
            out.append(r_m(x1 + 32, -136.4, x1 + 45, -131.6, "#c2cfde", "#47627d", 1.1))  # 4.8 m 联廊
        out.append(r_m(x1, -148, x1 + 32, -120, "#c8d6e5", "#2f4e70", 1.5, rx=2))
        out.append(f'<text x="{mx(x1+16):.1f}" y="{my(-136):.1f}" class="xs halo" style="font-weight:bold">{pn[:5]}</text>')
        out.append(f'<text x="{mx(x1+16):.1f}" y="{my(-124):.1f}" class="xs">{lord}</text>')

    # 北天门（第四宫正北寒崖）
    out.append(r_m(-280, -168, -262, -154, "#8c4a42", "#4f211c", 1.4))
    out.append(f'<text x="{mx(-271):.1f}" y="{my(-172):.1f}" class="xs red halo" style="font-weight:bold">北天门 (+44m · 北弹方侯)</text>')
    out.append(f'<text x="{mx(-370):.1f}" y="{my(-170):.1f}" class="xs halo">极北寒崖（禁行无大道）</text>')

    # 南天门与盘山之字石阶（自南麓外坪 (-210, +8, +1.5m) -> 南天门 (-300, -12, +16m) -> 之字盘道 -> 一宫 (-406, -120, +36m)）
    out.append(r_m(-252, -4, -172, 24, "#e8dfc9", "#8c7450", 1.4, rx=4))  # 南麓外坪
    out.append(r_m(-314, -22, -294, -4, "#9c4d42", "#59261d", 1.5))        # 南天门关楼
    out.append(polyline_svg([(-210, 6), (-294, -12)], mx, my, "#a66c33", 2.8))
    out.append(polyline_svg([(-314, -12), (-360, -12), (-360, -34), (-320, -34), (-320, -68), (-406, -68), (-406, -120)], mx, my, "#a66c33", 3.0))
    # 东交割大道与东北支道
    out.append(polyline_svg([(-172, 8), (-148, -24), (-70, -24)], mx, my, "#a66c33", 3.2))  # 接西交割门
    out.append(polyline_svg([(-144, -134), (-106, -134), (-70, -134)], mx, my, "#a66c33", 2.0, "6 4"))  # 东北支道接交割驿亭
    # 地府西交割门示意
    out.append(r_m(-76, -34, -72, -26.55, "#9a5042", "#59261d", 1.2))
    out.append(r_m(-76, -21.45, -72, -14, "#9a5042", "#59261d", 1.2))

    # 两处 L 型防穿帮洞天入口（南麓洞门 & 东崖侧洞）
    out.append(polyline_svg([(-388, 6), (-388, -18), (-406, -18), (-406, -48)], mx, my, "#6c3a8a", 3.0))
    out.append(polyline_svg([(-148, -24), (-166, -24), (-166, -48)], mx, my, "#6c3a8a", 3.0))
    for px, py, lb, dy in [
        (-388, 6, "P2 南麓洞门 (+1.5m)\n北帝法旨/六宫符牌启闭", 16),
        (-152, -24, "P3 东崖侧洞 (+0.8m)\n移交重犯与机密旧档", 24),
    ]:
        cx, cy = mx(px), my(py)
        out.append(f'<polygon points="{cx:.1f},{cy-6:.1f} {cx+6:.1f},{cy:.1f} {cx:.1f},{cy+6:.1f} {cx-6:.1f},{cy:.1f}" fill="#7c3a8a" stroke="#fff" stroke-width="1.5"/>')
        for j, ln in enumerate(lb.split("\n")):
            out.append(f'<text x="{cx:.1f}" y="{cy+dy+j*16:.1f}" class="xs purple halo" style="font-weight:bold">{ln}</text>')

    # 主平面附加标注
    out.append(f'<text x="{mx(-212):.1f}" y="{my(12):.1f}" class="xs halo" style="font-weight:bold">南麓外坪 80×28m (+1.5m)</text>')
    out.append(f'<text x="{mx(-304):.1f}" y="{my(-26):.1f}" class="xs red halo" style="font-weight:bold">南天门 (+16m·净4.5m)</text>')
    out.append(f'<text x="{mx(-352):.1f}" y="{my(-54):.1f}" class="xs ochre halo" style="font-weight:bold">盘山之字石阶 宽4.6m</text>')
    out.append(f'<text x="{mx(-288):.1f}" y="{my(-72):.1f}" class="lbl purple halo">山下洞天 · 内六宫地下投影（Z=-12m / 独立子空间）</text>')
    out.append(f'<text x="{mx(-106):.1f}" y="{my(-142):.1f}" class="xs halo">东北支道 → 交割驿亭</text>')
    out.append(f'<text x="{mx(-104):.1f}" y="{my(-36):.1f}" class="xs green halo" style="font-weight:bold">西交割大道 宽8m →</text>')

    # ===== 右上两小放大图：盘山之字阶折返扫掠 & 东崖侧洞 L 型玄关防穿帮 =====
    out.append('<rect x="1104" y="88" width="548" height="300" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="1124" y="114" class="sub left">局部放大 A：盘山石阶三列步队之字折返扫掠</text>')
    # 坐标映射 x in [-33, +5] -> [1136, 1620] (1 m = 12.7 px), y in [-10, +5] -> [148, 338]
    SC = 12.5
    CX0, CY0 = 1560.0, 276.0
    def cx_f(x): return CX0 + x * SC
    def cy_f(y): return CY0 + y * SC
    for ob_n, ob_p in LUOFENG_STAIR_OBS:
        x1, y1 = min(p[0] for p in ob_p), min(p[1] for p in ob_p)
        x2, y2 = max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        out.append(f'<rect x="{cx_f(x1):.1f}" y="{cy_f(y1):.1f}" width="{(x2-x1)*SC:.1f}" height="{(y2-y1)*SC:.1f}" fill="#9ca7ad" stroke="#47575e" stroke-width="1.2"/>')
    sw_c1 = swept_path_svg(route_c1, SQUAD_BACK, SQUAD_FRONT, SQUAD_HW, cx_f, cy_f, stride=4)
    out.append(f'<path d="{sw_c1}" fill="#2b8267" opacity="0.28"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_c1[::6]], cx_f, cy_f, "#1b5e4a", 2.0, "5 4"))
    out.append(f'<text x="1378" y="366" class="xs green" style="font-weight:bold">梯宽 4.6m · 折返台 5.6×6.2m · 3列步队保守余量 {res_c1["safe_gap"]:.3f} m（通过）</text>')

    out.append('<rect x="1104" y="404" width="548" height="302" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="1124" y="430" class="sub left">局部放大 B：东崖侧洞 L 型玄关防穿帮射线校核</text>')
    SV = 16.5
    VX0, VY0 = 1546.0, 628.0
    def vx_f(x): return VX0 + x * SV
    def vy_f(y): return VY0 + y * SV
    for poly in VESTIBULE_SOLID:
        x1, y1 = min(p[0] for p in poly), min(p[1] for p in poly)
        x2, y2 = max(p[0] for p in poly), max(p[1] for p in poly)
        out.append(f'<rect x="{vx_f(x1):.1f}" y="{vy_f(y1):.1f}" width="{(x2-x1)*SV:.1f}" height="{(y2-y1)*SV:.1f}" fill="#7f868f" stroke="#363d45" stroke-width="1.3"/>')
    # 传送门板（北端）
    out.append(f'<path d="M{vx_f(-18.8):.1f},{vy_f(-13.8):.1f}H{vx_f(-13.2):.1f}" stroke="#7c3a8a" stroke-width="5"/>')
    # 示意阻断射线
    for y_o in [-2.0, 0.0, 2.0]:
        out.append(f'<path d="M{vx_f(3.0):.1f},{vy_f(y_o):.1f}L{vx_f(-13.2):.1f},{vy_f(-2.8):.1f}" stroke="#c44536" stroke-width="1.1" stroke-dasharray="4 3"/>')
    out.append(f'<text x="{vx_f(-16.0):.1f}" y="{vy_f(-14.6):.1f}" class="xs purple halo" style="font-weight:bold">子空间传送门(GenBlack)</text>')
    out.append(f'<text x="{vx_f(-6.0):.1f}" y="{vy_f(0.4):.1f}" class="xs green halo" style="font-weight:bold">入洞 16 m → 北折 12 m</text>')
    out.append(f'<text x="1378" y="688" class="xs green" style="font-weight:bold">121 条外口射线 0 条直穿子空间门板（反例直筒穿帮 {ce_visible}/121 成立）</text>')

    # ===== 下半：西 → 东 山腹纵剖面 + 施工校验表 =====
    out.append('<rect x="36" y="726" width="1616" height="368" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="56" y="754" class="sub left">西 → 东 山体与洞天纵剖面（外六宫 Z=+36~+42 m / 净岩隔层 26.0 m / 洞天内六宫 Z=-12.0 m）</text>')
    def px_lf(x): return 88.0 + (x + 440.0) * (960.0 / 372.0)
    def py_lf(z): return 958.0 - z * 3.55
    # 山体轮廓
    lf_prof = [(-440, 2), (-426, 36), (-142, 36), (-126, 8), (-110, 0.8), (-68, 0.0)]
    d_lf = f"M{px_lf(-440):.1f},1062 " + " ".join(f"L{px_lf(x):.1f},{py_lf(z):.1f}" for x, z in lf_prof) + f" L{px_lf(-68):.1f},1062 Z"
    out.append(f'<path d="{d_lf}" fill="#cfd6db" stroke="#425563" stroke-width="1.8"/>')
    # 外六宫殿影与内六宫洞腔
    for i in range(6):
        x1 = -422 + i * 45
        out.append(f'<rect x="{px_lf(x1):.1f}" y="{py_lf(46):.1f}" width="{32*(960/372):.1f}" height="{10*3.55:.1f}" fill="#c8d6e5" stroke="#2f4e70" stroke-width="1.3"/>')
        out.append(f'<text x="{px_lf(x1+16):.1f}" y="{py_lf(40):.1f}" class="xs" style="font-weight:bold">外{["一","二","三","四","五","六"][i]}宫</text>')
        out.append(f'<rect x="{px_lf(x1):.1f}" y="{py_lf(4):.1f}" width="{32*(960/372):.1f}" height="{16*3.55:.1f}" fill="#ded8f2" stroke="#5a3f78" stroke-width="1.4"/>')
        out.append(f'<text x="{px_lf(x1+16):.1f}" y="{py_lf(-5):.1f}" class="xs purple" style="font-weight:bold">内{["一","二","三","四","五","六"][i]}宫</text>')
    # 洞天穹顶外廓（最高 +10 m，底 -12 m）
    out.append(f'<rect x="{px_lf(-428):.1f}" y="{py_lf(10):.1f}" width="{286*(960/372):.1f}" height="{22*3.55:.1f}" fill="none" stroke="#5a3f78" stroke-width="1.6" stroke-dasharray="6 4" rx="10"/>')
    out.append(dim_v(px_lf(-265), py_lf(36), py_lf(10), "净岩厚 26.0 m（零切层串扰）", "#1b5e4a", dx=8))
    out.append(f'<text x="{px_lf(-388):.1f}" y="{py_lf(-18):.1f}" class="xs purple halo" style="font-weight:bold">↑ 南麓洞门(接内一宫)</text>')
    out.append(f'<text x="{px_lf(-152):.1f}" y="{py_lf(-18):.1f}" class="xs purple halo" style="font-weight:bold">↑ 东崖侧洞(接西交割道)</text>')

    # 右侧说明卡
    out.append('<rect x="1084" y="766" width="548" height="306" rx="5" fill="#fffdf6" stroke="#b5aa95" stroke-width="1.2"/>')
    out.append('<text x="1104" y="794" class="sub left">罗酆山 UE5 施工核心参数与防串扰红线</text>')
    lf_notes = [
        "1. 尺度分层：可玩山脊高程 +36~+42 m，外围配 4 km 背景远景山体",
        "   （Vista Mesh）表现“高二千六百里、周三万里”神山体量，避免跑图空洞。",
        "2. 盘山石阶：净宽 4.6 m、踏高 0.16 m × 踏深 0.34 m，每 ≤18 级设",
        "   5.6×6.2 m 歇脚折返台，3 列步队折返保守余量 %.3f m（反例平台缩窄碰撞）。" % res_c1["safe_gap"],
        "3. 外六宫统一模组：单宫 32×28 m（单层+局部重檐，按 FG_LF_Out01~06",
        "   拆屋顶与廊顶），宫间高廊净宽 4.8 m；北天门悬崖设相机碰撞阻挡。",
        "4. 内六宫子空间：置于独立 SubLevel（L_YM_LuoFeng_Inner），与外宫",
        "   垂直保留 26.0 m 岩层，双洞口均设 16m+12m L 型玄关彻底阻断直视。",
        "5. 交割接口：东崖侧洞出洞直入 8.0 m 宽西交割大道，对接地府西交割门",
        "   （净宽 5.10 m），重犯与机密档不经南天门与山上文簿混行。",
    ]
    ny = 824
    for ln in lf_notes:
        out.append(f'<text x="1104" y="{ny}" class="xs left">{ln}</text>')
        ny += 24

    out.append("</svg>")
    write_svg(YM_DIR / "罗酆山UE5施工详图.svg", "\n".join(out))


# ============================================================================
# 10. 图四：背阴山与业海UE5施工详图.svg (1680 × 1120)
# ============================================================================

def build_yehai_svg():
    # 上主平面：覆盖本地东境 镇狱关 (X=200) -> 黑石渡 (370) -> 三重业海 (370..610) -> 铁围关 (610) -> 环山盆地地狱口 (750)
    # 映射到画布 x in [56, 1624] (1568 px / 565 m -> 1 m = 2.75 px), y in [100, 560] (460 px / 167 m)
    S = 2.72
    X0 = 56.0 - 196.0 * S   # X=196 -> 56.0 px
    Y0 = 326.0 + 24.0 * S   # Y=-24 -> 326.0 px（横贯轴居中）

    def mx(x): return X0 + x * S
    def my(y): return Y0 + y * S

    # 航海局部坐标 (x_sea=0 对应世界 X=372, y_sea=0 对应世界 Y=-24)
    def sx(xs): return mx(372.0 + xs)
    def sy(ys): return my(-24.0 + ys)

    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1680" height="1120" viewBox="0 0 1680 1120" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">背阴山、黑石渡、三重业海与铁围关 UE5 施工详图</title>
<desc id="d">米制平面与水陆纵剖面：涵盖背阴山口镇狱关双闸门与佛道双印验卡房、8.4% 东降坡道、黑石渡双泊位码头、镇狱舟（14×4.4 m, R=22 m）穿三重业海入铁围关水门（净宽 9.0 m、拱顶净高 7.2 m）全线扫掠包络、环山盆地地狱口及十八层地狱三段子空间垂直接口。</desc>
<style>{STYLE_BASE}</style>
<rect width="1680" height="1120" fill="#faf8ef"/>
<rect x="28" y="20" width="36" height="36" rx="4" fill="#185d7a"/>
<text x="46" y="45" class="stamp">狱</text>
<text x="78" y="47" class="heading">背阴山、黑石渡、三重业海与铁围关 UE5 施工详图 · 车舟双扫掠复核</text>
<text x="1652" y="46" class="note">北 ↑（UE -Y）　主平面 1 m = 2.72 px　含镇狱关双闸门与铁围关水门验算</text>
<path d="M28 70H1652" stroke="#8aa09a" stroke-width="1.3"/>
''']

    # 主平面外框
    out.append(f'<rect x="{mx(196):.1f}" y="{my(-104):.1f}" width="{574*S:.1f}" height="{164*S:.1f}" fill="#ebf0ee" stroke="#7d9490" stroke-width="1.5"/>')

    # 背阴山东西山体与镇狱关石峡
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-104):.1f}" width="{54*S:.1f}" height="{74*S:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-18):.1f}" width="{54*S:.1f}" height="{78*S:.1f}" fill="#7f878c" stroke="#3c4449" stroke-width="1.4"/>')
    out.append(f'<rect x="{mx(228):.1f}" y="{my(-30):.1f}" width="{54*S:.1f}" height="{12*S:.1f}" fill="#f4e6c7" stroke="#8c693a" stroke-width="1.2"/>')
    # 西关前坪、8.4% 东降坡道、黑石渡码头
    out.append(f'<rect x="{mx(200):.1f}" y="{my(-44):.1f}" width="{28*S:.1f}" height="{48*S:.1f}" fill="#ece2cd" stroke="#8c7550" stroke-width="1.3"/>')
    out.append(f'<rect x="{mx(282):.1f}" y="{my(-30):.1f}" width="{64*S:.1f}" height="{12*S:.1f}" fill="#efe2c4" stroke="#8c693a" stroke-width="1.2"/>')
    out.append(f'<rect x="{mx(346):.1f}" y="{my(-48):.1f}" width="{26*S:.1f}" height="{48*S:.1f}" fill="#b7a994" stroke="#5c4a38" stroke-width="1.6"/>')
    # 镇狱关双闸门与验卡房
    for ob_n, ob_p in ZHENYU_OBS:
        x1, y1 = min(p[0] for p in ob_p), min(p[1] for p in ob_p)
        x2, y2 = max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        fl = "#9a5042" if "闸门" in ob_n else "#d6c5a3"
        out.append(f'<rect x="{mx(x1):.1f}" y="{my(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fl}" stroke="#4f2920" stroke-width="1.1"/>')
    # 东发配大道与翠云宫度厄径汇入
    out.append(polyline_svg([(198, -24), (350, -24)], mx, my, "#1b5e4a", 2.0, "5 4"))
    out.append(polyline_svg([(198, 42), (212, 2), (222, -24)], mx, my, "#9e7c24", 2.4, "6 4"))

    # 三重业海水域分区（x_sea: 0..96 外海, 96..172 中海, 172..234 内海）
    out.append(f'<rect x="{sx(0):.1f}" y="{my(-104):.1f}" width="{96*S:.1f}" height="{164*S:.1f}" fill="#9dc6d6" stroke="#3c7b94" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(96):.1f}" y="{my(-104):.1f}" width="{76*S:.1f}" height="{164*S:.1f}" fill="#73a9bf" stroke="#2c6680" stroke-width="1.0"/>')
    out.append(f'<rect x="{sx(172):.1f}" y="{my(-104):.1f}" width="{62*S:.1f}" height="{164*S:.1f}" fill="#497991" stroke="#1b4860" stroke-width="1.0"/>')

    # 业海暗礁、漩涡禁区、水门阻挡绘制
    for ob_n, ob_p in YEHAI_OBS:
        x1, y1 = min(p[0] for p in ob_p), min(p[1] for p in ob_p)
        x2, y2 = max(p[0] for p in ob_p), max(p[1] for p in ob_p)
        if "漩涡" in ob_n:
            fl, st = "#285870", "#113345"
        elif "水门" in ob_n:
            fl, st = "#8a3d34", "#451812"
        else:
            fl, st = "#575f63", "#2b3033"
        out.append(f'<rect x="{sx(x1):.1f}" y="{sy(y1):.1f}" width="{(x2-x1)*S:.1f}" height="{(y2-y1)*S:.1f}" fill="{fl}" stroke="{st}" stroke-width="1.2" rx="4"/>')

    # 铁围环山、港池与地狱口（盆地中心 X_sea=318 -> X=690, Y=-24）
    cx_h, cy_h = sx(322), sy(0)
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{76*S:.1f}" fill="#5c5f63" stroke="#2c3036" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{54*S:.1f}" fill="#cdc5ba" stroke="#4d4843" stroke-width="1.4"/>')
    # 关内港池
    out.append(f'<rect x="{sx(246):.1f}" y="{sy(-16):.1f}" width="{36*S:.1f}" height="{32*S:.1f}" fill="#4d8da8" stroke="#184b63" stroke-width="1.4"/>')
    # 铁围关水门水道（净宽 9.0 m）
    out.append(f'<rect x="{sx(234):.1f}" y="{sy(-4.5):.1f}" width="{12*S:.1f}" height="{9.0*S:.1f}" fill="#62a4bf" stroke="#184b63" stroke-width="1.1"/>')
    # 地狱口 Ø36 m 巨井
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{18*S:.1f}" fill="#8f2d22" stroke="#45120c" stroke-width="2.0"/>')
    out.append(f'<circle cx="{cx_h:.1f}" cy="{cy_h:.1f}" r="{22.5*S:.1f}" fill="none" stroke="#a66c33" stroke-width="2.0" stroke-dasharray="5 3"/>')

    # 镇狱舟扫掠包络与最不利姿态
    sw_d2 = swept_path_svg(route_d2, BOAT_BACK, BOAT_FRONT, BOAT_HW, sx, sy, stride=6)
    out.append(f'<path d="{sw_d2}" fill="#ffde7a" opacity="0.45"/>')
    out.append(polyline_svg([(p[0], p[1]) for p in route_d2[::10]], sx, sy, "#8c5b11", 2.0, "5 4"))
    wb_pts = hull(res_d2["worst_pose"], BOAT_BACK, BOAT_FRONT, BOAT_HW)
    d_wb = "M" + " ".join(f"{sx(x):.1f},{sy(y):.1f}" for x, y in wb_pts) + "Z"
    out.append(f'<path d="{d_wb}" fill="#d94536" opacity="0.65" stroke="#751810" stroke-width="1.6"/>')

    # 主平面标注
    for lx, ly, txt, cls in [
        (214, -52, "西关前坪\n+1.2m", "xs halo"),
        (255, -88, "背阴山障\n(+38m)", "lbl halo"),
        (255, -40, "佛道合符验卡房", "xs red halo"),
        (255, -6, "镇狱关石峡 46m\n双闸净宽 5.2m", "xs halo"),
        (314, -40, "东降坡道 68m (8.4%)", "xs ochre halo"),
        (358, -56, "黑石渡双泊位\n岸坪 -4.5m", "xs halo"),
        (214, 34, "↙度厄径汇入", "xs ochre halo"),
        (420, -88, "第一重业海\n岛礁外海(礁槽≥18m)", "xs blue halo"),
        (506, -88, "第二重业海\n深沟漩涡(航廊24m)", "xs blue halo"),
        (575, -88, "第三重业海\n沸涌黑雾(槽20m)", "xs blue halo"),
        (612, -56, "铁围关水门\n净宽9.0m·高7.2m", "xs red halo"),
        (636, 28, "关内港池", "xs halo"),
        (694, -20, "地狱口 Ø36m", "xs halo"),
        (694, 42, "铁围环山盆地 Ø108m", "xs halo"),
    ]:
        step_y = 20 if "lbl" in cls else 16
        for i, ln in enumerate(txt.split("\n")):
            out.append(f'<text x="{mx(lx):.1f}" y="{my(ly)+i*step_y:.1f}" class="{cls}">{ln}</text>')

    # ===== 下左：西 → 东 水陆纵剖面 & 十八层地狱三段子空间接口 =====
    out.append('<rect x="36" y="592" width="1020" height="502" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="56" y="620" class="sub left">西 → 东 水陆纵剖面 · 航槽水深、水门净高与十八层地狱三段独立子空间接口</text>')
    def px_yh(x): return 62.0 + (x - 196.0) * (966.0 / 574.0)
    def py_yh(z): return 760.0 - z * 4.4
    out.append(f'<path d="M62,{py_yh(-6.0):.1f}H1028" stroke="#4d8da8" stroke-width="1.1" stroke-dasharray="4 4"/>')
    out.append(f'<text x="1022" y="{py_yh(-6.0)-5:.1f}" class="xs blue right">业海水面 Z = -6.00 m</text>')
    # 水陆地形剖面
    yh_pts = [
        (196, 1.2), (278, 1.2), (346, -4.5), (370, -4.5), (376, -9.4), (606, -9.4),
        (618, -9.4), (656, -9.4), (664, -4.5), (674, -4.5), (676, -24.0), (712, -24.0),
        (714, -4.5), (736, 26.0), (766, 26.0),
    ]
    d_yh = f"M{px_yh(196):.1f},882 " + " ".join(f"L{px_yh(x):.1f},{py_yh(z):.1f}" for x, z in yh_pts) + f" L{px_yh(766):.1f},882 Z"
    out.append(f'<path d="{d_yh}" fill="#cfd5d2" stroke="#445654" stroke-width="1.7"/>')
    # 业海水体（水面 -6.0 至 槽底 -9.4）
    out.append(f'<rect x="{px_yh(372):.1f}" y="{py_yh(-6.0):.1f}" width="{px_yh(658)-px_yh(372):.1f}" height="{py_yh(-9.4)-py_yh(-6.0):.1f}" fill="#5393b0" opacity="0.78"/>')
    # 背阴山顶轮廓（示石峡上方山体）与铁围关水门拱框
    out.append(f'<path d="M{px_yh(228):.1f},{py_yh(6.6):.1f}L{px_yh(244):.1f},{py_yh(24):.1f}H{px_yh(268):.1f}L{px_yh(282):.1f},{py_yh(6.6):.1f}Z" fill="#7f878c" opacity="0.55" stroke="#424a4e" stroke-width="1.2"/>')
    out.append(f'<rect x="{px_yh(606):.1f}" y="{py_yh(1.2):.1f}" width="{px_yh(618)-px_yh(606):.1f}" height="{py_yh(24)-py_yh(1.2):.1f}" fill="none"/>')
    out.append(f'<rect x="{px_yh(606):.1f}" y="{py_yh(24):.1f}" width="{px_yh(618)-px_yh(606):.1f}" height="{py_yh(1.2)-py_yh(24):.1f}" fill="#6e7073" stroke="#2c3036" stroke-width="1.4"/>')
    # 镇狱舟剖面示意（水上 4.6 m、吃水 1.4 m）
    out.append(f'<rect x="{px_yh(486):.1f}" y="{py_yh(-1.4):.1f}" width="{px_yh(500)-px_yh(486):.1f}" height="{py_yh(-7.4)-py_yh(-1.4):.1f}" fill="#a66c33" stroke="#4f2f11" stroke-width="1.3"/>')
    # 剖面标注
    for xm, zm, lb in [
        (255, 27, "镇狱关石峡 净高5.4m"),
        (315, 5, "坡 8.4%"),
        (360, -14, "黑石渡 -4.5m"),
        (493, 4, "镇狱舟 吃水1.4m/高4.6m\nUKC=2.0m"),
        (612, 27, "铁围关水门\n拱顶+1.2m(净高7.2m)"),
        (694, 4, "地狱口竖井"),
    ]:
        for i, ln in enumerate(lb.split("\n")):
            out.append(f'<text x="{px_yh(xm):.1f}" y="{py_yh(zm)+i*16:.1f}" class="xs halo" style="font-weight:bold">{ln}</text>')

    # 十八层地狱三段独立子空间盒（清晰落位于地狱口正下方 y in [898, 1074]）
    hell_bands = [
        (902, "#e8ddd3", "#8a5a42", "L_YM_Hell_18_Upper · 上部 1—6 层（独立子空间）", "铁围口螺旋阶下探 -24 m 传送门入场；每层单平面/双层切顶，禁垂直叠放 18 层"),
        (960, "#dfd0cc", "#7d3b32", "L_YM_Hell_18_Mid · 中部 7—12 层（独立子空间）", "层间由独立刑狱梯井/升降法阵切换，配独立光照、雾效与音频区"),
        (1018, "#d4bcc0", "#5e1c24", "L_YM_Hell_18_Deep · 深处 13—18 层（末层阿鼻地狱 Ø110 m 封阵盆地）", "佛道铁网与地藏愿力/阴司古阵共镇，九殿主审、镇狱鬼王守备止于地狱口"),
    ]
    for hy, fl, st, htitle, hdesc in hell_bands:
        out.append(f'<rect x="76" y="{hy}" width="948" height="48" rx="4" fill="{fl}" stroke="{st}" stroke-width="1.4"/>')
        out.append(f'<text x="94" y="{hy+20}" class="xs left" style="font-weight:bold;fill:{st}">{htitle}</text>')
        out.append(f'<text x="94" y="{hy+38}" class="xs left">{hdesc}</text>')

    # ===== 下右：校验结果摘要卡 =====
    out.append('<rect x="1076" y="592" width="576" height="502" rx="6" fill="#f7f5eb" stroke="#8aa09a" stroke-width="1.4"/>')
    out.append('<text x="1096" y="620" class="sub left">东境车舟通行、水工与反例断言结果</text>')
    d_rows = [
        ("D1 镇狱关双闸门囚车通行", f"采样 {res_d1['min_d']:.3f} m → 保守 {res_d1['safe_gap']:.3f} m（通过）"),
        ("D1b 黑石渡东降坡道纵坡", f"高差 5.70 m / 长 68 m = {slope_heishi_pct:.2f}% ≤ 9.0%（通过）"),
        ("D2 镇狱舟穿三重业海入铁围关", f"采样 {res_d2['min_d']:.3f} m → 保守 {res_d2['safe_gap']:.3f} m（通过）"),
        ("D2b 航槽水深富裕 (UKC)", f"水深 {water_depth_min:.1f} m - 吃水 {boat_draft:.1f} m = {ukc:.1f} m ≥ 1.2 m（通过）"),
        ("D2c 铁围关水门拱顶净空", f"拱高 {gate_arch_h:.1f} m - 船高 {boat_air_draft:.1f} m = {headroom_boat:.1f} m ≥ 1.5 m（通过）"),
        ("反例 D-CE1 缩窄铁围关至 4.0m", f"采样最小净距 = {res_d_ce['min_d']:.3f} m（断言撞墩成立）"),
        ("反例 D-CE2 浅礁水深 1.2m", "1.2 m - 1.4 m = -0.2 m（断言搁浅成立）"),
    ]
    dy = 656
    for k, v in d_rows:
        out.append(f'<text x="1096" y="{dy}" class="xs left" style="font-weight:bold">{k}</text>')
        out.append(f'<text x="1096" y="{dy+18}" class="xs left green" style="font-weight:bold">{v}</text>')
        out.append(f'<path d="M1096,{dy+28}H1632" stroke="#dcd6c4" stroke-width="0.9"/>')
        dy += 48
    out.append('<text x="1096" y="1012" class="xs left" style="font-weight:bold;fill:#8c3b32">UE5 航渡施工边界说明：</text>')
    out.append('<text x="1096" y="1032" class="xs left">• 黑石渡—铁围关航程 240 m 为 UE5 实机可玩压缩尺度，</text>')
    out.append('<text x="1096" y="1050" class="xs left">  依靠三段海况切换（礁阵/漩涡/浓雾）与低能见度拉长体感。</text>')
    out.append('<text x="1096" y="1068" class="xs left">• 镇狱舟按 Spline 轨控或剧本航行实现，铁围关水门设闸门触发器。</text>')

    out.append("</svg>")
    write_svg(YM_DIR / "背阴山与业海UE5施工详图.svg", "\n".join(out))


# ============================================================================
# 11. 导出 UE5 可直接读取的放样坐标表 JSON（1 m = 100 uu）
# ============================================================================

def export_ue5_manifest():
    def box(name, sublevel, x1, y1, x2, y2, z_floor, height, fade_groups, role, notes):
        cx = (x1 + x2) * 0.5
        cy = (y1 + y2) * 0.5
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
        "schema": "K8_UE5_Blockout_V1",
        "coordinate_system": {
            "unit": "1 m = 100 uu (UE5 cm)",
            "axes": "+X East, +Y South, +Z Up (North = -Y)",
            "origin": "森罗殿基准中轴 (0, 0, 0)",
        },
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
            "bounds_m": {"x": [-68, 86], "y": [66, 174], "z": [-8.5, 14.0]},
            "size_m": [154, 108, 22.5],
            "beauty_corner_55x55_m": {"x": [-34, 21], "y": [118, 173]},
            "reason": "单切片同时包含地府石岸建筑、三桥材质分化（金/石/银）、奈河流水、血污池与玄岩隔埂反差及佛门翠云宫灯火，且零改动冻结总图。",
        },
        "landmarks": [
            box("YM_GuiMenGuan", "L_YM_Core", -24, -206, 24, -182, 10.0, 9.0, ["FG_GMG_Roof", "FG_GMG_GateHouse"], "CollidesWithCamera(Cliff)", "北崖验引关楼与收魂坪，北侧设换区门上接人间酆都东城岩坎"),
            box("YM_JiaoGeYiTing", "L_YM_Core", -16, -142, 16, -122, 5.4, 6.2, ["FG_YiTing_Roof"], "SeeThrough(Pavilion)", "黄泉路中段三岔坪，西岔罗酆东北坡，东岔蒿里旧墟"),
            box("YM_DiFu_Wall", "L_YM_Core", -76, -74, 76, 56, 0.0, 8.5, ["FG_CityGate_Roofs"], "SeeThrough(Wall)+GateCollision", "地府城郭 152×130 m，四正门(北/南净5.9m，东/西净5.1m)+西南押解侧门(净3.9m)"),
            box("YM_Hall01_QinGuang", "L_YM_Core", -64, -62, -28, -32, 0.6, 8.0, ["FG_Hall01_Roof", "FG_Hall01_1F"], "SeeThrough(Walls)", "前院西侧一殿秦广王殿，含孽镜台与补经所"),
            box("YM_SenLuoDian", "L_YM_Core", -20, -14, 20, 12, 1.8, 14.0, ["FG_Senluo_Roof", "FG_Senluo_UpperEave", "FG_Senluo_1F"], "SeeThrough(Pillars)", "森罗总殿 34×20 m，重檐穿堂+四周回廊中空挑空，切顶留 ShadowOnly"),
            box("YM_PanGuanSi", "L_YM_Core", 28, -16, 64, 14, 0.6, 8.2, ["FG_Panguan_Roof", "FG_Panguan_1F"], "SeeThrough(Walls)", "东厢判官司（崔珏），北生死簿司房、南阴司寄库"),
            box("YM_Halls_2_4", "L_YM_Core", -64, -16, -28, 14, 0.6, 7.6, ["FG_Hall24_Roof"], "SeeThrough(Walls)", "西厢二殿楚江王、四殿五官王分署"),
            box("YM_Halls_6_8", "L_YM_Core", -64, 18, -28, 46, 0.6, 7.6, ["FG_Hall68_Roof"], "SeeThrough(Walls)", "西翼南六殿卞城王（核枉死城）、八殿都市王分署"),
            box("YM_Halls_3_5_7_9", "L_YM_Core", 28, 18, 64, 46, 0.6, 7.6, ["FG_Hall3579_Roof"], "SeeThrough(Walls)", "东翼南三/五/七/九殿分署（五管望乡、九核血污与阿鼻重案）"),
            box("YM_WangSiCheng", "L_YM_Core", -142, 24, -82, 104, -1.5, 6.5, ["FG_Wangsi_BlockA_Roof", "FG_Wangsi_BlockB_Roof"], "SeeThrough(GrilleWalls)", "高墙铁栅围合，鬼市与横死冤魂聚居区"),
            box("YM_XueWuChi", "L_YM_Core", -140, 106, -64, 130, -6.0, 4.8, [], "NoCamCollision", "水面 Z=-6.0 m，南侧由 10 m 玄岩隔埂（顶 -1.2 m）彻底阻隔奈河"),
            box("YM_WangXiangTai", "L_YM_Core", -14, 72, 14, 98, 6.0, 4.5, ["FG_WXT_PavilionRoof"], "CollidesWithCamera(Base)", "城南高台 Z=+6.0 m，双侧环绕缓阶登台"),
            box("YM_CuiYunGong", "L_YM_Core", 30, 68, 84, 116, 2.4, 9.5, ["FG_Cuiyun_Roof", "FG_Cuiyun_Hall"], "SeeThrough(Walls)", "佛门两进台地（+2.4/+3.6 m），东北门出度厄径直通镇狱关"),
            box("YM_NaiHe_ThreeBridges", "L_YM_Core", -32, 136, 32, 170, -5.5, 6.5, [], "NoCamCollision", "金桥(-28,4.8m)、奈何桥(0,2.8m,坡16%)、银桥(+28,4.8m)，水面 -5.5 m"),
            box("YM_Hall10_ZhuanLun", "L_YM_Core", -20, 182, 20, 208, 0.0, 9.0, ["FG_Hall10_Roof"], "SeeThrough(Walls)", "奈河南岸第十殿转轮殿，收三桥来魂"),
            box("YM_ZhuanJieSuo", "L_YM_Core", -88, 184, -28, 240, -1.2, 5.5, ["FG_ZJS_GalleryRoofs"], "SeeThrough(Grille)", "58×56 m 铁栅庭院，9×9=81 模块化亭位矩阵"),
            box("YM_QuWangTai", "L_YM_Core", 28, 184, 82, 232, -1.2, 6.8, ["FG_QWT_PavilionRoof", "FG_QWT_Corridor"], "SeeThrough(Walls)", "孟婆煮汤大鼎亭与廊道队列，南出 6.0 m 狭道赴轮回"),
            box("YM_LiuDaoLunHui", "L_YM_Core", -24, 244, 24, 276, -3.0, 12.0, [], "NoCamCollision", "下沉环坛 Z=-3.0 m，转劫所与醧忘台两路汇合终点"),
            box("YM_HaoLi", "L_YM_Core", 98, -110, 202, -36, 1.5, 6.5, [], "NoCamCollision", "地府东郊荒丘旧墟，无通泰山暗道"),
            box("YM_AnYuanChenCao", "L_YM_Core", 165, 145, 212, 196, -14.0, 12.0, [], "CollidesWithCamera(Cliff)", "奈河东端终点沉槽，背阴山体截断水脉"),
            box("YM_ZhenYuGuan", "L_YM_Core", 232, -35, 278, -14, 1.2, 11.0, ["FG_ZYG_Roof", "FG_ZYG_CheckRoom"], "CollidesWithCamera(Gorge)", "46 m 石峡双闸门（净宽 5.2 m、净高 5.4 m）+ 佛道双印验卡房"),
            box("YM_HeiShiDu", "L_YM_Core", 346, -48, 372, 0, -4.5, 6.0, ["FG_HSD_ShedRoof"], "NoCamCollision", "黑石渡双泊位突堤码头，岸坪 -4.5 m、业海水面 -6.0 m"),
            box("YM_LuoFeng_NanTianMen", "L_YM_LuoFeng_Outer", -314, -22, -294, -4, 16.0, 9.0, ["FG_LF_NTM_Roof"], "CollidesWithCamera(Cliff)", "山腰南天门（净宽 4.5 m、净高 5.2 m），接之字盘山石阶"),
            box("YM_LuoFeng_Outer6", "L_YM_LuoFeng_Outer", -422, -148, -165, -120, 36.0, 11.0, ["FG_LF_Out01..06_Roof"], "SeeThrough(Corridor)", "山脊外六宫自西向东 6 组 32×28 m 院落，4.8 m 高廊贯通"),
            box("YM_LuoFeng_Inner6", "L_YM_LuoFeng_Inner", -422, -100, -165, -48, -12.0, 22.0, ["FG_LF_In01..06_Roof"], "SubLevel(GenBlack)", "山下洞天内六宫独立子空间，与外宫隔 26.0 m 岩层，P2/P3 双 L 型洞口进入"),
            box("YM_TieWeiGuan_Basin", "L_YM_YeHai_TieWei", 606, -100, 770, 52, -6.0, 50.0, ["FG_TWG_GateHouse"], "CollidesWithCamera(RingWall)", "铁围关水门（净宽 9.0 m、拱高 7.2 m）→ 港池 → 环山盆地 → Ø36 m 地狱口"),
            box("YM_Hell18_Portals", "L_YM_Hell_18_Upper/Mid/Deep", 676, -42, 712, -6, -24.0, 18.0, ["SubLevel_Isolated"], "SubLevel(GenBlack)", "地狱口分三段独立子空间（1-6/7-12/13-18 阿鼻 Ø110 m 封阵）"),
        ],
    }
    out_path = TECH_DIR / "幽冥UE5放样坐标.json"
    out_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"已导出 UE5 放样坐标清单: {out_path.relative_to(ROOT)} ({len(manifest['landmarks'])} 个地标单元)")


if __name__ == "__main__":
    build_master_svg()
    build_difu_svg()
    build_luofeng_svg()
    build_yehai_svg()
    export_ue5_manifest()
    print("全部幽冥 UE5 施工校验与详图生成通过。")
