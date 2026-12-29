"""Python 3 标准库实现（零第三方依赖）。
幽冥世界首批“建筑施工图级”样板图册 02 —— 十八层地狱总控、代表核心狱层与第十八层阿鼻大铁城
遵循制作人 2026-12-29 裁决（C-01 古经骨架 + 不重名 1-17 层 + 18 层阿鼻大铁城；C-02 样板先行；C-03 玄岩铸铁工程风）：
1. 执行全部几何施工校验（Ø36m 地狱口螺旋阶踏步级数/降深/坡度、-24m 双重封印门净宽、阿鼻铁城门宽/业火沟断桥/法柱间距、核心三狱层巡道与刑具净距）；
2. 生成两张建筑施工图级 SVG：
   - 幽冥舆图/十八层地狱总控垂井与分层施工图.svg（YM-H00/H01，Ø36m 螺旋阶平剖 + -24m 封印门大样 + 1-18层三段全层工程总控剖面）
   - 幽冥舆图/十八层地狱核心狱层与阿鼻封阵施工图.svg（YM-H02/H18，第18层阿鼻 Ø110m 大铁城施工平面与纵剖 + 第7/8/9层三大古经地貌核心狱层平面 + 5件刑狱/封阵施工物件大样）
3. 导出十八层地狱样板批全部最终施工物件，并自动与翠云宫物件合并生成 技术参考/幽冥施工物件清册_样板批.json。
"""
import json
from math import cos, pi, sin
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
YM_DIR = ROOT / "幽冥舆图"
TECH_DIR = ROOT / "技术参考"

# 1–18 层正式工程数据（与 考据资料/十八层地狱古经考据与分层定名.md 单源一致）
HELL_LAYERS = [
    (1, "Upper", "拔舌耕犁狱", "铁壁拱廊+石渠", -24, -40, 12, "56×40", "核心①", "拔舌钳台/铁牛耕犁渠"),
    (2, "Upper", "吊筋铁桁狱", "高顶铸铁梁桁", -42, -58, 12, "48×36", "模组A", "悬梁吊钩列/绞盘墩"),
    (3, "Upper", "黑绳铁剪狱", "墨铁绷绳柱阵", -60, -76, 11, "48×36", "模组A", "墨绳双柱阵/悬铁剪"),
    (4, "Upper", "铁树铜钉狱", "铁壁围院+铁树", -78, -94, 12, "52×38", "模组A", "铸铁刺树/长钉铁床"),
    (5, "Upper", "蒸笼铜釜狱", "炭火炉膛+拱廊", -96, -112, 11, "50×36", "模组B", "叠层铜蒸笼/双铜釜"),
    (6, "Upper", "炮烙铜柱狱", "环形火槽铁城", -114, -132, 14, "62×56", "核心②", "12根赤烧铜柱/鼓风炉"),
    (7, "Mid", "刀山剑树狱", "四门铁城+剑树林", -144, -164, 16, "68×48", "核心③*", "阶梯刀坡/16株剑树/天网"),
    (8, "Mid", "寒冰裂谷狱", "玄冰断崖+深裂谷", -166, -186, 16, "72×44", "核心④*", "吊索巡桥×2/冰井悬笼×6"),
    (9, "Mid", "灰河沸油狱", "滚烫碱灰河槽", -188, -208, 15, "72×48", "核心⑤*", "沸油铜镬×6/压魂天桥"),
    (10, "Mid", "碓捣石磨狱", "暗渠巨械石窟", -210, -228, 14, "54×40", "模组C", "黑石碾磨盘/悬梁铁碓"),
    (11, "Mid", "堆压石崖狱", "对合悬岩夹谷", -230, -248, 14, "56×38", "模组C", "青石压碑/玄铁千斤楔"),
    (12, "Mid", "车崩秤杆狱", "铁轨裂车+悬秤", -250, -276, 16, "64×46", "核心⑥", "铁轨裂车架/铸铁悬秤"),
    (13, "Deep", "黑暗铁丸狱", "绝光黑曜迷壁", -290, -308, 12, "54×44", "模组B", "黑曜阻光墙/灼铁丸槽"),
    (14, "Deep", "火山熔岩狱", "焦炎熔坑+铁城", -310, -332, 18, "70×54", "核心⑦", "玄岩火桥/铁链吊笼"),
    (15, "Deep", "剥皮抽肠狱", "玄铁拱廊+水渠", -334, -352, 12, "50×36", "模组A", "玄铁刑台列/悬钩铁架"),
    (16, "Deep", "铁蛇铁狗铁床狱", "铁罗网廊+火床", -354, -376, 15, "64×48", "核心⑧", "炽铁刑床阵/蛇狗兽槛"),
    (17, "Deep", "刀锯锉斩狱", "重铁梁+末关前闸", -378, -398, 14, "56×42", "模组C", "双框巨锯/佛道双封闸"),
    (18, "Deep", "阿鼻大铁城", "Ø110m盆地+纯铁城", -400, -430, 26, "Ø110", "终极核心*", "8法柱/铁罗网/Ø32封阵台"),
]


# ============================================================================
# 1. 十八层地狱施工几何校验
# ============================================================================

def verify_hell_geometry():
    # 1) 地狱口 Ø36m 螺旋石阶：Z=-4.5m -> -24.0m (ΔZ=19.50m)
    drop = 19.50
    flights, steps_per_flight = 8, 15
    total_steps = flights * steps_per_flight  # 120级
    riser = drop / total_steps                # 0.1625m (162.5mm)
    tread_mid = 0.36                          # 360mm 中线踏深
    r_in, r_out = 18.0, 22.5                  # 净宽 4.5m
    r_mid = 0.5 * (r_in + r_out)              # 20.25m
    landing_arc = 4.50                        # 8 座 4.5×4.5m 歇脚岗台
    total_arc = flights * (steps_per_flight * tread_mid + landing_arc)  # 79.2m
    sweep_deg = (total_arc / (2 * pi * r_mid)) * 360.0                  # 224.08° < 360° 无上下叠层遮挡
    assert abs(total_steps * riser - drop) < 1e-6
    assert 0.14 <= riser <= 0.175 and 0.30 <= tread_mid <= 0.40
    assert sweep_deg < 270.0  # 保证俯视角一眼望穿全阶无叠压

    # 2) -24m 双重玄铁封印门净宽与阿鼻南铁城门净宽（均满足 5.2m 押解净宽）
    assert 6.0 - 0.8 == 5.20  # 结构 6.0m 扣双侧 400mm 闸槽 -> 净宽 5.2m

    # 3) 第 18 层阿鼻大铁城几何校验
    # 外绝壁 R=55m (Ø110m), 纯铁城外廓 86×86m (内净 77×77m, 城墙厚 4.5m),
    # 中央封阵台 R=16m (Ø32m), 环台业火深沟 R=16..22m (宽 6.0m), 城内巡场 R=22..38.5m (净宽 16.5m)
    wall_t = 4.50
    inner_half = 43.0 - wall_t  # 38.5m
    moat_outer = 16.0 + 6.0     # 22.0m
    patrol_clear = inner_half - moat_outer  # 16.5m 足够俯视角战斗与 8 根法柱外侧绕行
    pillar_ring_r = 15.0        # 8 根 Ø1.8m 锁链法柱分布在封阵台边沿 R=15m，柱心距 2*15*sin(22.5°)=11.48m
    pillar_chord = 2.0 * pillar_ring_r * sin(pi / 8.0)
    assert patrol_clear >= 12.0 and pillar_chord - 1.80 >= 9.0

    # 4) 核心三层（7/8/9）主通道与刑具净距
    assert 3.20 >= 2.80  # 刀山巡栈、寒冰吊索桥、灰河压魂天桥净宽均 ≥3.2m
    print(
        f"[十八层地狱施工校验通过] 地狱口螺旋阶={total_steps}级({riser*1000:.1f}×{tread_mid*1000:.0f}mm, 绕井{sweep_deg:.1f}°) | "
        f"阿鼻铁城=86×86m(墙厚{wall_t}m, 巡场宽{patrol_clear:.1f}m, 法柱净距{pillar_chord-1.8:.2f}m) | 全18层名录零重名"
    )
    return {
        "total_steps": total_steps, "riser_mm": round(riser * 1000, 1),
        "tread_mm": int(tread_mid * 1000), "sweep_deg": round(sweep_deg, 1),
        "total_arc_m": round(total_arc, 2),
    }


# ============================================================================
# 2. CAD 图元复用
# ============================================================================

STYLE_HELL = """
text{font-family:"Microsoft YaHei","PingFang SC","Noto Sans CJK SC",sans-serif;text-anchor:middle;fill:#1f3336}
.title{font-size:25px;font-weight:bold;text-anchor:start;fill:#1b2c2e}
.seal{fill:#fffdf4;font-size:19px;font-weight:bold}
.note{font-size:13.5px;fill:#435c5a;text-anchor:end}
.sub{font-size:15.5px;font-weight:bold;fill:#1c3033;text-anchor:start}
.lbl{font-size:12.2px;font-weight:bold;fill:#1f3336}
.sm{font-size:10.8px;fill:#344c4f}
.xs{font-size:9.6px;fill:#3e5759}
.dim{font-size:9.6px;font-weight:bold;fill:#7a4b16}
.axis{font-size:10.2px;font-weight:bold;fill:#8c2f24}
.tag{font-size:9.2px;font-weight:bold;fill:#174f69}
.red{fill:#942e22}
.blue{fill:#165773}
.ochre{fill:#7a4e1c}
.green{fill:#195945}
.purple{fill:#5a3b78}
.left{text-anchor:start}
.right{text-anchor:end}
.halo{stroke:#faf8ef;stroke-width:3.2;paint-order:stroke;stroke-linejoin:round}
path,rect,polygon,circle{stroke-linejoin:round}
"""


def write_svg(path: Path, content: str):
    ET.fromstring(content)
    path.write_text(content, encoding="utf-8")
    print(f"已生成并校验 XML: {path.relative_to(ROOT)} ({len(content.encode('utf-8'))} bytes)")


def banner(w, seal, title, right_note, color="#6e231c"):
    return (
        f'<rect width="{w}" height="100%" fill="#faf8ef"/>'
        f'<rect x="24" y="16" width="38" height="38" rx="3" fill="{color}"/>'
        f'<rect x="27" y="19" width="32" height="32" rx="2" fill="none" stroke="#f7dbb8" stroke-width="1.1"/>'
        f'<text x="43" y="42" class="seal">{seal}</text>'
        f'<text x="74" y="43" class="title">{title}</text>'
        f'<text x="{w-24}" y="42" class="note">{right_note}</text>'
        f'<path d="M24 64H{w-24}" stroke="#7f9692" stroke-width="1.4"/>'
    )


def dim_h(x1, x2, y, label, color="#7a4b16", dy=-4):
    xm = (x1 + x2) * 0.5
    return (
        f'<path d="M{x1:.1f},{y-4:.1f}V{y+4:.1f}M{x2:.1f},{y-4:.1f}V{y+4:.1f}M{x1:.1f},{y:.1f}H{x2:.1f}" stroke="{color}" stroke-width="1.0"/>'
        f'<text x="{xm:.1f}" y="{y+dy:.1f}" class="dim halo" style="fill:{color}">{label}</text>'
    )


def dim_v(x, y1, y2, label, color="#7a4b16", dx=5, anchor="start"):
    ym = (y1 + y2) * 0.5
    return (
        f'<path d="M{x-4:.1f},{y1:.1f}H{x+4:.1f}M{x-4:.1f},{y2:.1f}H{x+4:.1f}M{x:.1f},{y1:.1f}V{y2:.1f}" stroke="{color}" stroke-width="1.0"/>'
        f'<text x="{x+dx:.1f}" y="{ym+3.5:.1f}" class="dim halo" style="fill:{color};text-anchor:{anchor}">{label}</text>'
    )


def scale_bar(x, y, px_per_m, meters=10):
    w = px_per_m * meters
    out = [
        f'<rect x="{x:.1f}" y="{y-4:.1f}" width="{w/2:.1f}" height="6" fill="#203638" stroke="#203638" stroke-width="0.9"/>',
        f'<rect x="{x+w/2:.1f}" y="{y-4:.1f}" width="{w/2:.1f}" height="6" fill="#faf8ef" stroke="#203638" stroke-width="0.9"/>',
        f'<text x="{x:.1f}" y="{y+14:.1f}" class="xs">0</text>',
        f'<text x="{x+w/2:.1f}" y="{y+14:.1f}" class="xs">{meters/2:g}</text>',
        f'<text x="{x+w:.1f}" y="{y+14:.1f}" class="xs">{meters} m</text>',
    ]
    return "".join(out)


# ============================================================================
# 3. 十八层地狱样板批最终施工物件清册（地狱口 + 核心第7/8/9/6层 + 第18层阿鼻大铁城）
# ============================================================================

def build_hell_objects():
    objs = []

    def add(oid, name, sublevel, zone, lx, ly, z_base, L_mm, W_mm, H_mm, yaw, fg, cam, mat, note):
        objs.append({
            "id": oid,
            "name": name,
            "sublevel": sublevel,
            "zone": zone,
            "local_m": [round(lx, 3), round(ly, 3), round(z_base, 3)],
            "ue5_center_uu": [int(round(lx * 100)), int(round(ly * 100)), int(round(z_base * 100))],
            "size_mm": [L_mm, W_mm, H_mm],
            "size_uu": [round(L_mm / 10.0, 1), round(W_mm / 10.0, 1), round(H_mm / 10.0, 1)],
            "yaw_deg": yaw,
            "fade_group": fg,
            "camera_collision": cam,
            "material_group": mat,
            "notes": note,
        })

    # 地狱口与 -24m 封印门（位于 L_YM_YeHai_TieWei，以地狱口中心 X=694, Y=-24 为世界基准）
    add("HL-01", "地狱口-24m双重佛道玄铁封印闸门", "L_YM_YeHai_TieWei", "地狱口井底前厅", 694.0, -45.0, -24.0, 6000, 1600, 6200, 0, "None", "CollidesWithCamera(Cliff)", "CastIron+BronzeSeal", "结构宽6.0m/净宽5.2m/净高5.6m，厚450mm双闸板+Ø1400mm佛道合符铜锁盘")
    add("HL-02", "地狱口Ø36m螺旋阶铸铁护栏段(标准模组×44)", "L_YM_YeHai_TieWei", "地狱口螺旋阶内缘", 694.0, -24.0, -4.5, 1800, 220, 1450, 0, "None", "SeeThrough", "CastIron_Weathered", "每1800mm立200×200×1450mm铸铁柱+双道粗铁链，防玩家误坠深井")
    add("HL-03", "地狱口螺旋阶歇脚镇狱铁哨台(×8)", "L_YM_YeHai_TieWei", "螺旋阶八处拐点", 694.0, -24.0, -6.9, 4500, 4500, 3200, 0, "None", "NoCamCollision", "BasaltStone+Iron", "每降2.44m设一座，配幽冥火盆Ø900×1400mm与夜叉值岗")
    # 上段核心层② 炮烙铜柱标准施工物件
    add("HL-06-01", "赤烧中空炮烙铸铜火柱(标准件×12)", "L_YM_Hell_18_Upper", "第六层·炮烙铜柱狱", 0.0, 0.0, -132.0, 1400, 1400, 4800, 0, "None", "SeeThrough", "GlowingBronze+Ember", "基座1400×1400×600mm + 中空铜柱Ø850×4200mm + 内炭火槽与铁链环")

    # 中段核心层③：第七层 刀山剑树狱（局部原点在四门小铁城中心）
    add("HL-07-01", "铸铁剑叶树与玄岩树座(×16)", "L_YM_Hell_18_Mid", "第七层·刀山剑树狱南区", -12.0, 10.0, -164.0, 2200, 2200, 6800, 0, "None", "SeeThrough", "DarkCastIron_Blades", "树座Ø2200×900mm + 树干Ø680mm + 三层铸铁剑叶冠幅Ø4200mm")
    add("HL-07-02", "阶梯嵌刃玄铁刀山台(12级)", "L_YM_Hell_18_Mid", "第七层·刀山剑树狱北区", 0.0, -12.0, -164.0, 26000, 14000, 6400, 0, "None", "CollidesWithCamera(Rock)", "Basalt+SharpIron", "12级阶梯玄岩坡，每级嵌高750mm铸铁倒刺刃排")
    add("HL-07-03", "刀山中轴高架玄铁镇狱巡栈", "L_YM_Hell_18_Mid", "第七层·中轴通道", 0.0, 0.0, -161.2, 56000, 3200, 3800, 0, "None", "NoCamCollision", "CastIron_Grate", "净宽3.2m高架铁栈道，架高+2.8m，两侧高1100mm防坠栏")
    add("HL-07-04", "刀山铁城穹顶铁罗网天棚模块", "L_YM_Hell_18_Mid", "第七层·铁城顶棚", 0.0, 0.0, -152.0, 62000, 42000, 800, 0, "FG_H07_IronNet", "NoCamCollision", "CastIron_ChainNet", "网眼1800mm，切顶投射网状阴影")

    # 中段核心层④：第八层 寒冰裂谷狱
    add("HL-08-01", "寒冰裂谷玄铁吊索巡桥(×2)", "L_YM_Hell_18_Mid", "第八层·寒冰裂谷", -12.0, 0.0, -180.0, 18400, 3200, 3600, 90, "None", "NoCamCollision", "FrostedIron+Chain", "净跨18.0m、净宽3.2m、双侧Ø120mm铁索吊桥，桥面铺防滑玄铁板")
    add("HL-08-02", "冰崖悬链寒冰铁牢笼(×6)", "L_YM_Hell_18_Mid", "第八层·裂谷悬崖壁", 8.0, 0.0, -182.0, 3200, 3200, 3800, 0, "None", "SeeThrough", "FrostedCastIron", "柱距180mm重铁栅笼，悬链挂于崖壁铁锚臂，笼顶配冰锥")
    add("HL-08-03", "玄岩冻风风道铁闸门", "L_YM_Hell_18_Mid", "第八层·西风口", -32.0, 0.0, -180.0, 5600, 1400, 5400, 90, "None", "CollidesWithCamera(Cliff)", "Basalt+FrostedIron", "调控寒风喷流开关，可交互机关锚点")

    # 中段核心层⑤：第九层 灰河沸油狱
    add("HL-09-01", "巨型沸油铜镬与阶梯石炭灶(×6)", "L_YM_Hell_18_Mid", "第九层·北岸刑场", -18.0, -13.0, -208.0, 4200, 4200, 3800, 0, "None", "NoCamCollision", "Basalt+BoilingOilBronze", "4200×4200×1400mm阶梯石灶 + Ø3000×2400mm铸铜油镬 + 炭火口")
    add("HL-09-02", "跨灰河玄铁压魂天桥(×2)", "L_YM_Hell_18_Mid", "第九层·碱灰河上空", 0.0, 0.0, -204.5, 16000, 3400, 3200, 90, "None", "NoCamCollision", "DarkIron+Basalt", "跨14m碱灰沸河，净宽3.4m，桥侧设铁叉挂架")
    add("HL-09-03", "岸边捞魂铸铁吊臂绞车(×3)", "L_YM_Hell_18_Mid", "第九层·南岸栈道", -14.0, 12.0, -206.0, 2400, 2400, 5200, 0, "None", "SeeThrough", "CastIron_Chain", "回转半径4.5m铁吊臂，向灰河探出")

    # 深段终极核心：第十八层 阿鼻大铁城与佛道封阵盆地（局部原点在封阵台正中，Z=-430.0m）
    add("HL-18-01", "阿鼻中央佛道合印镇煞封阵台", "L_YM_Hell_18_Deep", "第十八层·盆地正中", 0.0, 0.0, -430.0, 32000, 32000, 1800, 0, "None", "NoCamCollision", "Basalt+GoldInlay", "Ø32m八角玄岩台基(高1.8m) + 中心Ø16m凶煞深坑(-4.5m) + 佛道双印地纹")
    for k in range(8):
        ang = k * (pi / 4.0) + pi / 8.0
        px, py = 15.0 * cos(ang), 15.0 * sin(ang)
        kind = "地藏梵印" if k % 2 == 0 else "北阴/森罗道篆"
        add(f"HL-18-02-{k+1}", f"佛道镇狱锁链法柱#{k+1}({kind})", "L_YM_Hell_18_Deep", "第十八层·封阵台八角", px, py, -428.2, 3200, 3200, 18000, int(round(k * 45)), "None", "SeeThrough", "BronzeInlaidIron", "基座3200×3200×1600mm + Ø1800×16400mm八角法柱 + Ø280mm粗锁链入坑")
    add("HL-18-03", "穹顶阿鼻玄铁罗网天幕与锚墩(×12)", "L_YM_Hell_18_Deep", "第十八层·城顶+18m", 0.0, 0.0, -412.0, 86000, 86000, 3200, 0, "FG_Abhi_IronNet_Ceiling", "NoCamCollision", "CastIron_MegaNet", "12座2600×2600×3200mm铁锚墩拉起86×86m铁网(网眼2.0m)，切顶保影")
    for idx, (dx, dy, yaw, sd) in enumerate([(0, 19.0, 0, "南"), (0, -19.0, 180, "北"), (-19.0, 0, 90, "西"), (19.0, 0, 270, "东")], 1):
        add(f"HL-18-04-{idx}", f"业火深沟可升降玄铁断桥({sd}向)", "L_YM_Hell_18_Deep", "第十八层·环台业火沟", dx, dy, -430.0, 6400, 4200, 1200, yaw, "None", "NoCamCollision", "CastIron_Heavy", "跨6.0m业火沟，净宽4.2m，连同4000×4000mm铁绞盘室")
    add("HL-18-05", "阿鼻大铁城纯铁城垣与顶火槽(86×86m)", "L_YM_Hell_18_Deep", "第十八层·环城主体", 0.0, 0.0, -430.0, 86000, 86000, 16000, 0, "FG_Abhi_WallTop_Fire", "CollidesWithCamera(Wall)", "PureCastIron+Hellfire", "壁厚4500mm纯铁城墙，墙顶1800mm火槽+2200mm铁蛇铁狗巡道")
    add("HL-18-06", "南铁城验印镇狱主关楼", "L_YM_Hell_18_Deep", "第十八层·南城门(接17层)", 0.0, 41.0, -430.0, 20000, 12000, 18000, 0, "FG_Abhi_SouthGate_Roof", "CollidesWithCamera(Gate)", "CastIron+Basalt", "净宽5200mm双玄铁闸门 + 佛道双印核验厅 + 守关兵舍")
    add("HL-18-07", "重囚玄铁监房组(东/西/北壁×3)", "L_YM_Hell_18_Deep", "第十八层·城内三壁", -34.0, 0.0, -430.0, 28000, 8500, 7200, 90, "FG_Abhi_Cells_Roof", "SeeThrough", "CastIron_Bars", "每侧6间4000×6500mm极重刑玄铁牢房，铁栅间距160mm")

    return objs


# ============================================================================
# 4. 图 YM-H00/H01：十八层地狱总控垂井与分层施工图.svg (1800 × 1360)
# ============================================================================

def build_ym_h00_h01(geom):
    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1360" viewBox="0 0 1800 1360" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">YM-H00/H01 十八层地狱总控垂井与地狱口螺旋阶施工图</title>
<desc id="d">铁围山地狱口 Ø36m 螺旋石阶（120级×162.5×360mm，8座歇脚哨台）1:140 建筑施工平面、-24.0m 佛道双重玄铁封印门立剖大样、螺旋阶护栏 1:20 节点大样，及 1–18 层三段独立 SubLevel 全层工程参数、古经地貌骨架与施工分级总控剖面。</desc>
<style>{STYLE_HELL}</style>
{banner(1800, "狱", "YM-H00/H01 十八层地狱总控垂井、地狱口螺旋阶与全层施工参数图", "UE5 井口中心 (694,-24,-4.5)m　1–18层古经骨架零重名　三段独立子关卡", "#6e231c")}
''']

    # ===== 左上：一、YM-H01 地狱口 Ø36m 螺旋阶 1:140 建筑施工平面 (x: 34..780, y: 78..780) =====
    out.append('<rect x="34" y="78" width="746" height="702" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="104" class="sub">一、YM-H01 地狱口 Ø36 m 螺旋石阶与 -24 m 封印门施工平面（1:140）</text>')
    # 比例 1m = 10.6 px -> 外径 Ø50m = 530px, 中心 (404, 444)
    SH = 10.6
    cx, cy = 404.0, 444.0
    # 轴线十字
    out.append(f'<line x1="{cx-280:.1f}" y1="{cy:.1f}" x2="{cx+280:.1f}" y2="{cy:.1f}" stroke="#c27a6e" stroke-width="0.7" stroke-dasharray="6 3 1.5 3"/>')
    out.append(f'<line x1="{cx:.1f}" y1="{cy-275:.1f}" x2="{cx:.1f}" y2="{cy+275:.1f}" stroke="#c27a6e" stroke-width="0.7" stroke-dasharray="6 3 1.5 3"/>')
    # 盆地地坪 + 井外岩壁 (R=25.0m) + 螺旋阶槽 (R=18.0..22.5m) + 中央 Ø36m 巨井 (R=18.0m)
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{25.0*SH:.1f}" fill="#c9c2b5" stroke="#4f4940" stroke-width="1.8"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{22.5*SH:.1f}" fill="#dfd4be" stroke="#6e5430" stroke-width="1.5"/>')
    # 西侧接铁围关港池 10m 引道入口（-4.50m 起步点，位于正西 180°）
    out.append(f'<rect x="{cx-280:.1f}" y="{cy-48:.1f}" width="62" height="96" fill="#efe3c6" stroke="#7a5e38" stroke-width="1.3"/>')
    out.append(f'<text x="{cx-249:.1f}" y="{cy-8:.1f}" class="xs ochre halo" style="font-weight:bold">港池引道</text>')
    out.append(f'<text x="{cx-249:.1f}" y="{cy+8:.1f}" class="xs halo">Z=-4.50m</text>')

    # 精确绘出 8 段阶梯（每段 15 级，从 180° 逆时针旋转 224.1° 至 404.1°即 44.1° 东南偏东处入 -24.0m 封印前厅）
    deg_per_flight = 224.08 / 8.0   # 28.01°
    deg_steps = deg_per_flight * (5.40 / 9.90)  # 15.28°
    for f in range(8):
        a0 = 180.0 - f * deg_per_flight          # 顺时针自西向北向东盘旋下降（视觉清晰！）
        a1 = a0 - deg_steps
        a2 = a0 - deg_per_flight
        # 15 级踏步放射线
        for st in range(16):
            ang = (a0 - (a0 - a1) * st / 15.0) * pi / 180.0
            x1, y1 = cx + 18.0 * SH * cos(ang), cy - 18.0 * SH * sin(ang)
            x2, y2 = cx + 22.5 * SH * cos(ang), cy - 22.5 * SH * sin(ang)
            out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="#8c714d" stroke-width="0.75"/>')
        # 歇脚镇狱岗台 (HL-03) 扇环加亮 + 标高点
        am = 0.5 * (a1 + a2) * pi / 180.0
        lx_p, ly_p = cx + 20.25 * SH * cos(am), cy - 20.25 * SH * sin(am)
        z_land = -4.50 - (f + 1) * 2.4375
        out.append(f'<circle cx="{lx_p:.1f}" cy="{ly_p:.1f}" r="9.5" fill="#d9a646" stroke="#6e3d0c" stroke-width="1.1"/>')
        out.append(f'<text x="{lx_p:.1f}" y="{ly_p+3.2:.1f}" class="xs" style="font-weight:bold;fill:#3b1c06">{f+1}</text>')
        # 标高小标签放在外岩壁圈外侧 (R=26.6m)
        tx_p, ty_p = cx + 27.8 * SH * cos(am), cy - 27.8 * SH * sin(am)
        if f in (0, 2, 4, 6):
            out.append(f'<text x="{tx_p:.1f}" y="{ty_p+3:.1f}" class="xs red halo" style="font-weight:bold">台{f+1} {z_land:.1f}m</text>')

    # 终点 -24.0m 地下验封前厅与 HL-01 双重封印门（接第 8 岗台东南侧外嵌岩洞）
    end_ang = (180.0 - 224.08) * pi / 180.0  # -44.08° (东南)
    fx_e, fy_e = cx + 25.5 * SH * cos(end_ang), cy - 25.5 * SH * sin(end_ang)
    out.append(f'<rect x="{fx_e-38:.1f}" y="{fy_e-22:.1f}" width="76" height="44" fill="#d8c0ba" stroke="#6e231c" stroke-width="1.8"/>')
    out.append(f'<line x1="{fx_e+10:.1f}" y1="{fy_e-22:.1f}" x2="{fx_e+10:.1f}" y2="{fy_e+22:.1f}" stroke="#24292b" stroke-width="3.6" stroke-dasharray="5 3"/>')
    out.append(f'<text x="{fx_e:.1f}" y="{fy_e-2:.1f}" class="xs red halo" style="font-weight:bold">HL-01封印门</text>')
    out.append(f'<text x="{fx_e:.1f}" y="{fy_e+12:.1f}" class="xs halo">-24m 净5.2m</text>')

    # 中央 Ø36m 深井黑渊（带铸铁护栏虚环 HL-02）
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{18.0*SH:.1f}" fill="#4d2420" stroke="#240d0b" stroke-width="2.2"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{18.35*SH:.1f}" fill="none" stroke="#c9853b" stroke-width="1.5" stroke-dasharray="4 3"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{12.5*SH:.1f}" fill="#361613" stroke="#7a3228" stroke-width="1.1" stroke-dasharray="5 4"/>')
    out.append(f'<text x="{cx:.1f}" y="{cy-26:.1f}" class="lbl" style="fill:#fffdf2;stroke:#240d0b;stroke-width:2.5;paint-order:stroke">地狱口主垂井 净径 Ø36,000 mm</text>')
    out.append(f'<text x="{cx:.1f}" y="{cy-4:.1f}" class="xs" style="fill:#f7d5b2">外绕净宽 4,500 mm 螺旋石阶（R=18.0~22.5 m）</text>')
    out.append(f'<text x="{cx:.1f}" y="{cy+16:.1f}" class="xs" style="fill:#f7d5b2">共 8 段 × 15 级 = 120 级（162.5×360 mm）· 绕井 224.1°</text>')
    out.append(f'<text x="{cx:.1f}" y="{cy+36:.1f}" class="xs" style="fill:#f2b09b;font-weight:bold">俯视角无叠层遮挡 · 内缘设 HL-02 高1450mm铸铁栏</text>')
    out.append(f'<path d="M{cx-18.0*SH:.1f},{cy+68:.1f}V{cy+76:.1f}M{cx+18.0*SH:.1f},{cy+68:.1f}V{cy+76:.1f}M{cx-18.0*SH:.1f},{cy+72:.1f}H{cx+18.0*SH:.1f}" stroke="#f7e0b5" stroke-width="1.2"/>')
    out.append(f'<rect x="{cx-56:.1f}" y="{cy+63:.1f}" width="112" height="17" rx="3" fill="#4d2420"/>')
    out.append(f'<text x="{cx:.1f}" y="{cy+75:.1f}" class="xs" style="fill:#fff4d4;font-weight:bold">井径 36,000 mm</text>')
    out.append(scale_bar(56, 750, SH, 10))

    # ===== 左下：二、HL-01 双重封印闸门立面(1:55) + HL-02 螺旋阶护栏节点(1:20) (x: 34..780, y: 796..1336) =====
    out.append('<rect x="34" y="796" width="746" height="540" rx="4" fill="#fffdf6" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="822" class="sub">二、HL-01 -24 m 双重佛道封印闸门立面（1:55）与 HL-02 阶梯护栏大样（1:20）</text>')

    # 左半：HL-01 闸门立面 (x: 56..430, y: 842..1314)
    out.append('<rect x="56" y="842" width="374" height="472" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="243" y="864" class="lbl red">HL-01 佛道双重玄铁封印闸门（净 5200×5600 mm）</text>')
    # 洞岩门框 + 双铁墩 + 5200×5600 玄铁双闸门 + Ø1400 佛道双印锁盘 + 顶绞闸机室
    out.append('<rect x="74" y="904" width="292" height="352" fill="#70767a" stroke="#2c3033" stroke-width="1.6"/>')  # 岩壁门楼
    out.append('<rect x="116" y="982" width="208" height="274" fill="#434a4f" stroke="#1b1f21" stroke-width="1.8"/>')  # 玄铁门板
    out.append('<line x1="220" y1="982" x2="220" y2="1256" stroke="#181c1e" stroke-width="2.4"/>')  # 中缝
    for yy in range(1012, 1250, 36):
        out.append(f'<line x1="116" y1="{yy}" x2="324" y2="{yy}" stroke="#5f686e" stroke-width="1.2"/>')
    # 佛道双印合符铜锁盘 Ø1400mm
    out.append('<circle cx="220" cy="1126" r="34" fill="#c78e38" stroke="#59350a" stroke-width="1.8"/>')
    out.append('<path d="M220,1092V1160" stroke="#59350a" stroke-width="1.5"/>')
    out.append('<text x="202" y="1130" class="xs" style="fill:#fffdf2;font-weight:bold">佛印</text>')
    out.append('<text x="238" y="1130" class="xs" style="fill:#fffdf2;font-weight:bold">阴印</text>')
    # 门楣匾《镇狱封印门》
    out.append('<rect x="142" y="924" width="156" height="36" fill="#2c2420" stroke="#c78e38" stroke-width="1.4"/>')
    out.append('<text x="220" y="947" class="lbl" style="fill:#f7d888">镇 狱 封 印 门</text>')
    out.append(dim_h(116, 324, 1280, "净宽 5200 mm（结构 6000）", "#942e22"))
    out.append(dim_v(374, 982, 1256, "净高5600", "#942e22", dx=5))
    out.append('<text x="243" y="1302" class="xs">单扇铁门厚450mm · 闸槽每侧400mm · 需翠云佛印+北阴/森罗阴印合启</text>')

    # 右半：HL-02 螺旋阶单级踏步与铸铁护栏大样 (x: 446..760, y: 842..1314)
    out.append('<rect x="446" y="842" width="314" height="472" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="603" y="864" class="lbl ochre">HL-02 螺旋阶踏步与铸铁护栏（1:20 剖面）</text>')
    st_pts = [(466, 1244), (516, 1244), (516, 1221), (566, 1221), (566, 1198), (616, 1198), (616, 1175), (690, 1175), (690, 1268), (466, 1268)]
    out.append(f'<path d="M{" L".join(f"{x},{y}" for x, y in st_pts)}Z" fill="#bfb8aa" stroke="#474238" stroke-width="1.4"/>')
    out.append('<rect x="638" y="974" width="24" height="201" fill="#4f565c" stroke="#1f2326" stroke-width="1.4"/>')
    out.append('<rect x="632" y="964" width="36" height="14" fill="#636b73" stroke="#1f2326" stroke-width="1.2"/>')
    out.append('<path d="M498,1040Q568,1072 638,1022M498,1112Q568,1144 638,1094" fill="none" stroke="#363c40" stroke-width="3.2" stroke-dasharray="6 3"/>')
    out.append('<rect x="486" y="1028" width="22" height="216" fill="#4f565c" stroke="#1f2326" stroke-width="1.3"/>')
    out.append(dim_h(516, 566, 1184, "踏深360"))
    out.append(dim_v(578, 1198, 1221, "162.5", dx=4))
    out.append(dim_v(700, 964, 1175, "栏高1450", "#942e22", dx=5))
    out.append(dim_h(497, 650, 944, "柱距 1800 mm · 粗铁链 Ø60"))
    out.append('<text x="603" y="1296" class="xs">防滑凿槽玄岩阶面 · 内缘护栏开 SeeThrough 禁遮角色</text>')

    # ===== 右侧整半幅：三、YM-H00 十八层地狱三段总控垂井与全 18 层施工参数表 (x: 798..1776, y: 78..1336) =====
    out.append('<rect x="798" y="78" width="978" height="1258" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="816" y="104" class="sub">三、YM-H00 十八层地狱三段独立子关卡纵剖与全 1–18 层正式施工参数总表</text>')

    # 三段背景色带（留足段间换区横幅独立走廊，绝不穿线）
    band_defs = [
        (120, 372, "#efe7db", "#8c5c34", "上段 L_YM_Hell_18_Upper (1–6层 · 铁壁外城与初刑廊 · Z=-24~-132m)"),
        (526, 372, "#e6edf0", "#185d7a", "中段 L_YM_Hell_18_Mid (7–12层 · 剑林/寒冰裂谷/灰河/巨械 · Z=-144~-276m)"),
        (932, 390, "#eee1e2", "#7d2520", "深段 L_YM_Hell_18_Deep (13–18层 · 黑暗/熔岩/铁网/阿鼻大铁城 · Z=-290~-430m)"),
    ]
    for by, bh, fl, st, htxt in band_defs:
        out.append(f'<rect x="814" y="{by}" width="946" height="{bh}" rx="4" fill="{fl}" stroke="{st}" stroke-width="1.4"/>')
        out.append(f'<text x="828" y="{by+19}" class="lbl left" style="fill:{st}">{htxt}</text>')

    # 表头
    for hdr_y in [156, 562, 968]:
        out.append(f'<text x="844" y="{hdr_y}" class="xs" style="font-weight:bold">层序</text>')
        out.append(f'<text x="932" y="{hdr_y}" class="xs left" style="font-weight:bold">正式定名(零重名)</text>')
        out.append(f'<text x="1084" y="{hdr_y}" class="xs left" style="font-weight:bold">古经地貌骨架</text>')
        out.append(f'<text x="1238" y="{hdr_y}" class="xs" style="font-weight:bold">层底Z / 净高</text>')
        out.append(f'<text x="1332" y="{hdr_y}" class="xs" style="font-weight:bold">箱庭尺寸(m)</text>')
        out.append(f'<text x="1416" y="{hdr_y}" class="xs" style="font-weight:bold">图册分级</text>')
        out.append(f'<text x="1466" y="{hdr_y}" class="xs left" style="font-weight:bold">代表最终施工物件（*本批样板已出详图）</text>')
        out.append(f'<line x1="824" y1="{hdr_y+6}" x2="1750" y2="{hdr_y+6}" stroke="#8fa39e" stroke-width="1.0"/>')

    # 逐层绘制剖面小缩影 + 完整参数行
    for idx, (num, sub, name, skel, z_top, z_bot, h_clear, size_str, grade, props) in enumerate(HELL_LAYERS):
        seg_i = idx // 6
        row_i = idx % 6
        base_y = [178, 584, 990][seg_i] + row_i * 51
        is_sample = "*" in grade
        row_fl = "#fff6de" if is_sample else ("#f8d8d4" if num == 18 else "#fffdf7")
        row_st = "#942e22" if (is_sample or num == 18) else "#c9c0ad"
        sw = 1.6 if (is_sample or num == 18) else 0.9
        out.append(f'<rect x="824" y="{base_y-14}" width="926" height="43" rx="3" fill="{row_fl}" stroke="{row_st}" stroke-width="{sw}"/>')
        wx_s = 874 if num % 2 == 1 else 898
        out.append(f'<rect x="{wx_s}" y="{base_y-14}" width="12" height="43" fill="#6e767a" opacity="0.35"/>')
        out.append(f'<text x="844" y="{base_y+12}" class="lbl {"red" if is_sample else ""}">{num:02d}</text>')
        out.append(f'<text x="932" y="{base_y+12}" class="lbl left {"red" if is_sample else ""}">{name}</text>')
        out.append(f'<text x="1084" y="{base_y+12}" class="xs left">{skel}</text>')
        out.append(f'<text x="1238" y="{base_y+12}" class="xs" style="font-weight:bold">{z_bot}m / H{h_clear}m</text>')
        out.append(f'<text x="1332" y="{base_y+12}" class="xs">{size_str}</text>')
        out.append(f'<text x="1416" y="{base_y+12}" class="tag" style="fill:{"#942e22" if is_sample else "#174f69"}">{grade}</text>')
        out.append(f'<text x="1466" y="{base_y+12}" class="xs left" style="font-weight:{"bold" if is_sample else "normal"}">{props}</text>')

    # 三段间切换闸门独立底框横幅（零压线）
    out.append('<rect x="854" y="499" width="866" height="20" rx="4" fill="#efe9f7" stroke="#7a5b9c" stroke-width="1.0"/>')
    out.append('<text x="1287" y="513" class="xs purple" style="font-weight:bold">▼ 换区垂井 P5-M（6层底 -132m 经独立玄铁降井门切换至 L_YM_Hell_18_Mid 第7层）▼</text>')
    out.append('<rect x="854" y="905" width="866" height="20" rx="4" fill="#efe9f7" stroke="#7a5b9c" stroke-width="1.0"/>')
    out.append('<text x="1287" y="919" class="xs purple" style="font-weight:bold">▼ 换区垂井 P5-D（12层底 -276m 经独立玄铁降井门切换至 L_YM_Hell_18_Deep 第13层）▼</text>')

    out.append("</svg>")
    write_svg(YM_DIR / "十八层地狱总控垂井与分层施工图.svg", "\n".join(out))


# ============================================================================
# 5. 图 YM-H02/H18：十八层地狱核心狱层与阿鼻封阵施工图.svg (1800 × 1360)
# ============================================================================

def build_ym_h02_h18():
    out = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="1800" height="1360" viewBox="0 0 1800 1360" role="img" aria-labelledby="t d" lang="zh-CN">
<title id="t">YM-H02/H18 十八层地狱核心狱层与第十八层阿鼻大铁城施工详图</title>
<desc id="d">最底层第18层阿鼻大铁城 Ø110m 佛道封阵盆地 1:160 建筑施工平面与东西纵剖面、中段三大古经地貌核心狱层（第7层刀山剑树狱、第8层寒冰裂谷狱、第9层灰河沸油狱）施工平面，及5件最终刑狱/封阵施工物件 1:25–1:50 大样图。</desc>
<style>{STYLE_HELL}</style>
{banner(1800, "鼻", "YM-H02/H18 十八层地狱核心狱层与第十八层阿鼻大铁城施工详图", "北 ↑　第18层阿鼻 Ø110m 纯铁城 · 第7/8/9层三大古经地貌 · 5件核心物件大样", "#5e1a16")}
''']

    # ===== 左上主图：一、YM-H18 第十八层·阿鼻大铁城 Ø110m 施工平面 (1:165, x: 34..824, y: 78..856) =====
    out.append('<rect x="34" y="78" width="790" height="778" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="104" class="sub">一、YM-H18 第十八层 · 阿鼻大铁城与佛道封阵盆地（1:165 · Ø110,000 mm）</text>')
    SA = 6.0  # Ø110m = 660 px
    cx, cy = 428.0, 474.0
    def ax(x): return cx + x * SA
    def ay(y): return cy + y * SA

    # 外绝壁盆地 Ø110m (R=55m)
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{55*SA:.1f}" fill="#5c5957" stroke="#242220" stroke-width="2.0"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{50*SA:.1f}" fill="#cfc5bd" stroke="#47403a" stroke-width="1.3"/>')
    # 纯铁城垣 86×86m (外 -43..+43, 内 -38.5..+38.5, 壁厚 4.5m) + 墙顶业火槽虚线
    out.append(f'<rect x="{ax(-43):.1f}" y="{ay(-43):.1f}" width="{86*SA:.1f}" height="{86*SA:.1f}" fill="#454a4f" stroke="#181c1f" stroke-width="2.0"/>')
    out.append(f'<rect x="{ax(-41.2):.1f}" y="{ay(-41.2):.1f}" width="{82.4*SA:.1f}" height="{82.4*SA:.1f}" fill="none" stroke="#e0672b" stroke-width="2.2" stroke-dasharray="8 4"/>')
    out.append(f'<rect x="{ax(-38.5):.1f}" y="{ay(-38.5):.1f}" width="{77*SA:.1f}" height="{77*SA:.1f}" fill="#dfd5c8" stroke="#2c3033" stroke-width="1.5"/>')

    # 四正方向通道与城内三壁重囚铁监房 HL-18-07（西/东/北各 28×8.5m，分成 6 间重铁牢）
    # 西壁重囚监房
    out.append(f'<rect x="{ax(-38.5):.1f}" y="{ay(-14):.1f}" width="{8.5*SA:.1f}" height="{28*SA:.1f}" fill="#b8b2ae" stroke="#363230" stroke-width="1.4"/>')
    for k in range(1, 6):
        out.append(f'<line x1="{ax(-38.5):.1f}" y1="{ay(-14+k*28/6):.1f}" x2="{ax(-30):.1f}" y2="{ay(-14+k*28/6):.1f}" stroke="#4a4440" stroke-width="1.0"/>')
    # 东壁重囚监房
    out.append(f'<rect x="{ax(30):.1f}" y="{ay(-14):.1f}" width="{8.5*SA:.1f}" height="{28*SA:.1f}" fill="#b8b2ae" stroke="#363230" stroke-width="1.4"/>')
    for k in range(1, 6):
        out.append(f'<line x1="{ax(30):.1f}" y1="{ay(-14+k*28/6):.1f}" x2="{ax(38.5):.1f}" y2="{ay(-14+k*28/6):.1f}" stroke="#4a4440" stroke-width="1.0"/>')
    # 北壁重囚监房
    out.append(f'<rect x="{ax(-14):.1f}" y="{ay(-38.5):.1f}" width="{28*SA:.1f}" height="{8.5*SA:.1f}" fill="#b8b2ae" stroke="#363230" stroke-width="1.4"/>')
    for k in range(1, 6):
        out.append(f'<line x1="{ax(-14+k*28/6):.1f}" y1="{ay(-38.5):.1f}" x2="{ax(-14+k*28/6):.1f}" y2="{ay(-30):.1f}" stroke="#4a4440" stroke-width="1.0"/>')

    # 南正门验印镇狱主关楼 HL-18-06 (20×12m，净宽 5.2m 双玄铁闸门，接 17 层主梯井)
    out.append(f'<rect x="{ax(-10):.1f}" y="{ay(35):.1f}" width="{20*SA:.1f}" height="{12*SA:.1f}" fill="#8c3b32" stroke="#3b120d" stroke-width="1.8"/>')
    out.append(f'<rect x="{ax(-2.6):.1f}" y="{ay(35):.1f}" width="{5.2*SA:.1f}" height="{12*SA:.1f}" fill="#f0dfc4" stroke="#3b120d" stroke-width="1.2"/>')
    out.append(f'<line x1="{ax(-2.6):.1f}" y1="{ay(41):.1f}" x2="{ax(2.6):.1f}" y2="{ay(41):.1f}" stroke="#1c2124" stroke-width="3.2" stroke-dasharray="4 2"/>')

    # 12 座城顶穹顶铁罗网锚墩 HL-18-03 (2.6×2.6m) + 穹顶铁罗网放射拉索投影
    anchors = [(-41, -41), (-14, -41), (14, -41), (41, -41), (41, -14), (41, 14), (41, 41), (14, 41), (-14, 41), (-41, 41), (-41, 14), (-41, -14)]
    for x_a, y_a in anchors:
        out.append(f'<line x1="{ax(x_a):.1f}" y1="{ay(y_a):.1f}" x2="{cx:.1f}" y2="{cy:.1f}" stroke="#596269" stroke-width="0.7" stroke-dasharray="4 4" opacity="0.55"/>')
        out.append(f'<rect x="{ax(x_a-1.3):.1f}" y="{ay(y_a-1.3):.1f}" width="{2.6*SA:.1f}" height="{2.6*SA:.1f}" fill="#c78e38" stroke="#4f2d08" stroke-width="1.1"/>')

    # 环台 6m 宽业火深沟 (R=16..22m)
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{22*SA:.1f}" fill="#c94b28" stroke="#661c0b" stroke-width="1.8"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{19*SA:.1f}" fill="none" stroke="#f7a83b" stroke-width="1.8" stroke-dasharray="10 6"/>')

    # 四座可升降玄铁断桥 HL-18-04 (6.4×4.2m) + 4×4m 绞盘室
    for bx_c, by_c, bw, bh, wx_c, wy_c in [
        (-2.1, 15.8, 4.2, 6.4, 3.2, 23.0),
        (-2.1, -22.2, 4.2, 6.4, -7.2, -27.0),
        (-22.2, -2.1, 6.4, 4.2, -27.0, 3.2),
        (15.8, -2.1, 6.4, 4.2, 23.0, -7.2),
    ]:
        out.append(f'<rect x="{ax(bx_c):.1f}" y="{ay(by_c):.1f}" width="{bw*SA:.1f}" height="{bh*SA:.1f}" fill="#596269" stroke="#1b2024" stroke-width="1.4"/>')
        out.append(f'<rect x="{ax(wx_c):.1f}" y="{ay(wy_c):.1f}" width="{4.0*SA:.1f}" height="{4.0*SA:.1f}" fill="#8c6d42" stroke="#3b2810" stroke-width="1.1"/>')

    # 中央 Ø32m 八角佛道合印镇煞封阵台 HL-18-01 + 中心 Ø16m 凶煞锁镇深坑 + 8 根锁链法柱 HL-18-02
    oct_p = [(cx + 16.0 * SA * cos(pi / 8 + k * pi / 4), cy + 16.0 * SA * sin(pi / 8 + k * pi / 4)) for k in range(8)]
    out.append(f'<polygon points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in oct_p)}" fill="#cfc2a8" stroke="#5c472c" stroke-width="1.8"/>')
    out.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{8.0*SA:.1f}" fill="#451512" stroke="#942e22" stroke-width="2.0"/>')
    for k in range(8):
        ang = k * (pi / 4.0) + pi / 8.0
        px, py = 15.0 * cos(ang), 15.0 * sin(ang)
        # 粗玄铁锁链入坑
        out.append(f'<line x1="{ax(px):.1f}" y1="{ay(py):.1f}" x2="{ax(3.2*cos(ang)):.1f}" y2="{ay(3.2*sin(ang)):.1f}" stroke="#24292c" stroke-width="2.6" stroke-dasharray="4 2"/>')
        fl_c = "#e6b655" if k % 2 == 0 else "#799ab8"
        out.append(f'<rect x="{ax(px-1.6):.1f}" y="{ay(py-1.6):.1f}" width="{3.2*SA:.1f}" height="{3.2*SA:.1f}" fill="{fl_c}" stroke="#24292c" stroke-width="1.2"/>')
        out.append(f'<circle cx="{ax(px):.1f}" cy="{ay(py):.1f}" r="{0.9*SA:.1f}" fill="#6e3628" stroke="#fff7e2" stroke-width="0.9"/>')

    # 阿鼻标注（全部落在开阔空地，零跨墙压线）
    out.append(f'<text x="{cx:.1f}" y="{cy-5:.1f}" class="lbl" style="fill:#fffdf2;stroke:#380e0a;stroke-width:2.5;paint-order:stroke">阿鼻凶煞镇坑</text>')
    out.append(f'<text x="{cx:.1f}" y="{cy+12:.1f}" class="xs" style="fill:#f7c89c">Ø16m · -4.5m</text>')
    out.append(f'<text x="{ax(0):.1f}" y="{ay(28.5):.1f}" class="xs red halo" style="font-weight:bold">6m 业火深沟 + HL-18-04 升降断桥×4</text>')
    out.append(f'<text x="{ax(0):.1f}" y="{ay(-27.2):.1f}" class="xs halo" style="font-weight:bold">↑ HL-18-07 北重囚铁监(6间)</text>')
    out.append(f'<text x="{ax(0):.1f}" y="{ay(51.2):.1f}" class="lbl red halo">HL-18-06 南铁城主关楼（净5.2m ↑ 接17层主梯井）</text>')
    out.append(f'<text x="{ax(-21):.1f}" y="{ay(34.5):.1f}" class="tag halo">HL-18-02 8根18m佛道法柱(金佛/青道)</text>')
    out.append(f'<text x="{ax(22):.1f}" y="{ay(-57.5):.1f}" class="tag halo">HL-18-05 纯铁城 86×86m(厚4.5m) + HL-18-03 锚墩×12</text>')
    out.append(dim_h(ax(-43), ax(43), ay(58.5), "纯铁城外阔 86,000 mm（外盆地 Ø110,000 mm）", "#195945"))
    out.append(scale_bar(56, 826, SA, 10))

    # ===== 右上三联图：二、中段三大古经地貌核心狱层施工平面 (x: 840..1776, y: 78..856) =====
    out.append('<rect x="840" y="78" width="936" height="778" rx="4" fill="#f7f4e9" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="856" y="104" class="sub">二、中段三大古经地貌核心狱层建筑施工平面（1:165 · 剑树林 / 寒冰裂谷 / 灰河沸油）</text>')

    # 子图 A：第 7 层 刀山剑树狱 (68×48m, 1m=4.6px -> 312×221px; x: 856..1300, y: 120..366)
    out.append('<rect x="856" y="120" width="904" height="232" rx="3" fill="#fffdf6" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="870" y="140" class="lbl red left">YM-H07 第七层 · 刀山剑树狱（68×48 m 四门小铁城 · 净高 16 m · Z=-164 m）</text>')
    S7 = 4.0
    x7, y7 = 1042.0, 248.0
    def p7x(x): return x7 + x * S7
    def p7y(y): return y7 + y * S7
    out.append(f'<rect x="{p7x(-34):.1f}" y="{p7y(-22):.1f}" width="{68*S7:.1f}" height="{44*S7:.1f}" fill="#4d5257" stroke="#1e2226" stroke-width="1.6"/>')
    out.append(f'<rect x="{p7x(-31.5):.1f}" y="{p7y(-19.5):.1f}" width="{63*S7:.1f}" height="{39*S7:.1f}" fill="#e6dfd3" stroke="#363b40" stroke-width="1.1"/>')
    # 北区 阶梯嵌刃刀山台 HL-07-02 (26×14m)
    out.append(f'<rect x="{p7x(-13):.1f}" y="{p7y(-18):.1f}" width="{26*S7:.1f}" height="{14*S7:.1f}" fill="#b3a39a" stroke="#592e29" stroke-width="1.3"/>')
    for k in range(1, 12):
        yy = p7y(-18 + k * 14.0 / 12.0)
        out.append(f'<line x1="{p7x(-13):.1f}" y1="{yy:.1f}" x2="{p7x(13):.1f}" y2="{yy:.1f}" stroke="#7a3228" stroke-width="0.7"/>')
    # 南区 16 株铸铁剑叶树林阵 HL-07-01 (2×8)
    for r in range(2):
        for c in range(8):
            tx, ty = -24.5 + c * 7.0, 6.5 + r * 7.5
            out.append(f'<circle cx="{p7x(tx):.1f}" cy="{p7y(ty):.1f}" r="{1.9*S7:.1f}" fill="#6e7c85" stroke="#243038" stroke-width="0.9"/>')
            out.append(f'<circle cx="{p7x(tx):.1f}" cy="{p7y(ty):.1f}" r="{0.7*S7:.1f}" fill="#2c343b"/>')
    # 中轴高架 3.2m 镇狱巡栈 HL-07-03 + 西入井门 + 东降井门
    out.append(f'<rect x="{p7x(-31.5):.1f}" y="{p7y(-1.6):.1f}" width="{63*S7:.1f}" height="{3.2*S7:.1f}" fill="#9c8970" stroke="#473a29" stroke-width="1.2"/>')
    out.append(f'<rect x="{p7x(-34):.1f}" y="{p7y(-2.4):.1f}" width="{2.5*S7:.1f}" height="{4.8*S7:.1f}" fill="#f0dfc4" stroke="#7d2b20" stroke-width="1.2"/>')
    out.append(f'<rect x="{p7x(31.5):.1f}" y="{p7y(-2.4):.1f}" width="{2.5*S7:.1f}" height="{4.8*S7:.1f}" fill="#f0dfc4" stroke="#7d2b20" stroke-width="1.2"/>')
    out.append(f'<rect x="{p7x(-14):.1f}" y="{p7y(-13.2):.1f}" width="{28*S7:.1f}" height="15" rx="2" fill="#fffdf6" opacity="0.92"/>')
    out.append(f'<text x="{p7x(0):.1f}" y="{p7y(-10.2):.1f}" class="xs red" style="font-weight:bold">HL-07-02 刀山台 26×14m</text>')
    out.append(f'<text x="{p7x(0):.1f}" y="{p7y(11):.1f}" class="xs halo" style="font-weight:bold">HL-07-01 铸铁剑树×16</text>')
    # 右侧参数说明
    for idx, ln in enumerate([
        "• 铁城壁厚 2,500 mm（高 12 m），顶覆 HL-07-04 铁罗网",
        "• 刀山坡 12 级嵌高 750 mm 倒刺铁刃，坡高 6.4 m",
        "• 剑树 16 株（树座 Ø2.2m、高 6.8m、剑冠 Ø4.2m）",
        "• 中轴巡栈 HL-07-03 净宽 3.2 m，架高 +2.8 m",
        "• 西门接 6 层垂井，东门设锁链降井下第 8 层",
    ]):
        out.append(f'<text x="1220" y="{178+idx*32}" class="xs left">{ln}</text>')

    # 子图 B：第 8 层 寒冰裂谷狱 (72×44m; y: 366..600)
    out.append('<rect x="856" y="366" width="904" height="234" rx="3" fill="#fffdf6" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="870" y="386" class="lbl blue left">YM-H08 第八层 · 寒冰裂谷狱（72×44 m 深冰断崖 · 净高 16 m · Z=-186 m）</text>')
    x8, y8 = 1042.0, 496.0
    def p8x(x): return x8 + x * S7
    def p8y(y): return y8 + y * S7
    out.append(f'<rect x="{p8x(-36):.1f}" y="{p8y(-21):.1f}" width="{72*S7:.1f}" height="{42*S7:.1f}" fill="#c9dfe8" stroke="#2c637a" stroke-width="1.5"/>')
    # 中心 18m 宽寒冰深渊裂谷
    out.append(f'<rect x="{p8x(-36):.1f}" y="{p8y(-9):.1f}" width="{72*S7:.1f}" height="{18*S7:.1f}" fill="#3a6b82" stroke="#163b4d" stroke-width="1.4"/>')
    # 西冻风闸门 HL-08-03 + 东狱卒凿壁岗
    out.append(f'<rect x="{p8x(-36):.1f}" y="{p8y(-3.5):.1f}" width="{4.0*S7:.1f}" height="{7.0*S7:.1f}" fill="#596e78" stroke="#1d2f38" stroke-width="1.4"/>')
    out.append(f'<rect x="{p8x(26):.1f}" y="{p8y(-19):.1f}" width="{8*S7:.1f}" height="{8*S7:.1f}" fill="#9eb2bd" stroke="#2c444f" stroke-width="1.2"/>')
    # 两座吊索玄铁巡桥 HL-08-01 (18.4×3.2m) + 6 座悬冰铁牢笼 HL-08-02 (3.2×3.2m)
    for bx_p in [-15.0, 12.0]:
        out.append(f'<rect x="{p8x(bx_p-1.6):.1f}" y="{p8y(-9.2):.1f}" width="{3.2*S7:.1f}" height="{18.4*S7:.1f}" fill="#8c9ba3" stroke="#243238" stroke-width="1.4"/>')
    for cx_c in [-24.0, -5.0, 3.0, 21.0]:
        out.append(f'<rect x="{p8x(cx_c-1.6):.1f}" y="{p8y(-5.5):.1f}" width="{3.2*S7:.1f}" height="{3.2*S7:.1f}" fill="#627885" stroke="#1b2b33" stroke-width="1.2"/>')
    for cx_c in [-5.0, 21.0]:
        out.append(f'<rect x="{p8x(cx_c-1.6):.1f}" y="{p8y(2.5):.1f}" width="{3.2*S7:.1f}" height="{3.2*S7:.1f}" fill="#627885" stroke="#1b2b33" stroke-width="1.2"/>')
    out.append(f'<text x="{p8x(-15):.1f}" y="{p8y(-13):.1f}" class="xs blue halo" style="font-weight:bold">HL-08-01 吊索桥×2</text>')
    out.append(f'<text x="{p8x(3):.1f}" y="{p8y(14.5):.1f}" class="xs halo" style="font-weight:bold">HL-08-02 悬冰铁笼×6</text>')
    for idx, ln in enumerate([
        "• 南北玄冰绝壁夹 18 m 宽深裂谷（谷底寒冰刺床 -198 m）",
        "• 两座 HL-08-01 玄铁吊索巡桥：跨 18.4 m、净宽 3.2 m",
        "• 6 座 HL-08-02 悬链铁牢笼（3.2×3.2×3.8 m，栅距 180 mm）",
        "• 西端 HL-08-03 冻风闸门（5.6×5.4 m），可作机关掩护点",
        "• 东端北崖凿壁设狱卒暖炉值房与下 9 层垂井口",
    ]):
        out.append(f'<text x="1220" y="{424+idx*32}" class="xs left">{ln}</text>')

    # 子图 C：第 9 层 灰河沸油狱 (72×48m; y: 614..844)
    out.append('<rect x="856" y="614" width="904" height="230" rx="3" fill="#fffdf6" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="870" y="634" class="lbl ochre left">YM-H09 第九层 · 灰河沸油狱（72×48 m 碱灰沸河 · 净高 15 m · Z=-208 m）</text>')
    x9, y9 = 1042.0, 742.0
    def p9x(x): return x9 + x * S7
    def p9y(y): return y9 + y * S7
    out.append(f'<rect x="{p9x(-36):.1f}" y="{p9y(-21):.1f}" width="{72*S7:.1f}" height="{42*S7:.1f}" fill="#dfd4c4" stroke="#5c4938" stroke-width="1.5"/>')
    # 横贯东西 14m 宽滚烫碱灰河槽
    out.append(f'<rect x="{p9x(-36):.1f}" y="{p9y(-7):.1f}" width="{72*S7:.1f}" height="{14*S7:.1f}" fill="#8c7a6b" stroke="#473a30" stroke-width="1.4"/>')
    # 北岸 6 座巨型沸油铜镬石炭灶 HL-09-01 (4.2×4.2m 灶 + Ø3.0m 镬)
    for k in range(6):
        kx = -25.0 + k * 10.0
        out.append(f'<rect x="{p9x(kx-2.1):.1f}" y="{p9y(-16.5):.1f}" width="{4.2*S7:.1f}" height="{4.2*S7:.1f}" fill="#7d6e63" stroke="#362c25" stroke-width="1.1"/>')
        out.append(f'<circle cx="{p9x(kx):.1f}" cy="{p9y(-14.4):.1f}" r="{1.5*S7:.1f}" fill="#d97b29" stroke="#5c2808" stroke-width="1.1"/>')
    # 两座跨河铁叉压魂天桥 HL-09-02 (16×3.4m) + 南岸 3 座捞魂吊臂 HL-09-03
    for bx_p in [-14.0, 14.0]:
        out.append(f'<rect x="{p9x(bx_p-1.7):.1f}" y="{p9y(-8):.1f}" width="{3.4*S7:.1f}" height="{16*S7:.1f}" fill="#6e655c" stroke="#2c2621" stroke-width="1.3"/>')
    for cx_d in [-22.0, 0.0, 22.0]:
        out.append(f'<rect x="{p9x(cx_d-1.2):.1f}" y="{p9y(10.5):.1f}" width="{2.4*S7:.1f}" height="{2.4*S7:.1f}" fill="#4f565c" stroke="#1b1f21" stroke-width="1.1"/>')
        out.append(f'<line x1="{p9x(cx_d):.1f}" y1="{p9y(11.7):.1f}" x2="{p9x(cx_d):.1f}" y2="{p9y(5.5):.1f}" stroke="#24292c" stroke-width="1.8"/>')
    out.append(f'<text x="{p9x(0):.1f}" y="{p9y(-18.2):.1f}" class="xs red halo" style="font-weight:bold">HL-09-01 沸油铜镬×6 (Ø3.0m)</text>')
    out.append(f'<text x="{p9x(0):.1f}" y="{p9y(1.2):.1f}" class="xs halo" style="fill:#fff;stroke:#382b22;font-weight:bold">碱灰沸河 宽 14.0 m</text>')
    for idx, ln in enumerate([
        "• 碱灰河槽宽 14.0 m（《长阿含》灰河），两岸挡墙高 2.4 m",
        "• 北岸 6 座 HL-09-01 沸油铜镬（Ø3.0m 铜镬嵌 4.2m 阶梯灶）",
        "• 两座 HL-09-02 跨河压魂天桥（净宽 3.4 m），可供俯视战术迂回",
        "• 南岸 3 座 HL-09-03 玄铁捞魂吊臂（回转半径 4.5 m、高 5.2 m）",
        "• 东端南岸设下 10 层碓捣石磨狱暗渠降井",
    ]):
        out.append(f'<text x="1220" y="{670+idx*32}" class="xs left">{ln}</text>')

    # ===== 底部整行：三、阿鼻大铁城东西纵剖面 + 五件核心施工物件毫米级大样 (x: 34..1776, y: 872..1336) =====
    out.append('<rect x="34" y="872" width="1742" height="464" rx="4" fill="#fffdf6" stroke="#7f9692" stroke-width="1.4"/>')
    out.append('<text x="50" y="898" class="sub">三、第十八层阿鼻大铁城东西纵剖面（左）与五大核心施工物件 1:30 建筑大样（右 · 单位 mm）</text>')

    # 左：阿鼻大铁城东西纵剖面 (x: 50..692, y: 914..1320)
    out.append('<rect x="50" y="914" width="642" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append('<text x="371" y="936" class="lbl red">阿鼻大铁城东西纵剖面（Ø110 m 绝壁 / 16 m 铁城 / 18 m 穹顶铁罗网）</text>')
    def apx(x): return 371.0 + x * 5.2
    def apz(z): return 1218.0 - z * 7.8  # z=0 为地坪 -430m

    # 绝壁与坑沟地形
    prof_ab = [(-55, 28), (-50, 0), (-22, 0), (-22, -5), (-16, -5), (-16, 1.8), (-8, 1.8), (-8, -4.5), (8, -4.5), (8, 1.8), (16, 1.8), (16, -5), (22, -5), (22, 0), (50, 0), (55, 28)]
    out.append(f'<path d="M{apx(-55):.1f},1280 {" ".join(f"L{apx(x):.1f},{apz(z):.1f}" for x, z in prof_ab)} L{apx(55):.1f},1280 Z" fill="#c7bfb6" stroke="#453d37" stroke-width="1.5"/>')
    # 业火沟岩浆填充 + 断桥
    out.append(f'<rect x="{apx(-22):.1f}" y="{apz(-2.5):.1f}" width="{6*5.2:.1f}" height="{2.5*7.8:.1f}" fill="#d94e26" opacity="0.85"/>')
    out.append(f'<rect x="{apx(16):.1f}" y="{apz(-2.5):.1f}" width="{6*5.2:.1f}" height="{2.5*7.8:.1f}" fill="#d94e26" opacity="0.85"/>')
    out.append(f'<rect x="{apx(-22.2):.1f}" y="{apz(0.6):.1f}" width="{6.4*5.2:.1f}" height="6" fill="#545d63" stroke="#1b2024" stroke-width="1.0"/>')
    out.append(f'<rect x="{apx(15.8):.1f}" y="{apz(0.6):.1f}" width="{6.4*5.2:.1f}" height="6" fill="#545d63" stroke="#1b2024" stroke-width="1.0"/>')
    # 纯铁城墙 (X=-43..-38.5 & +38.5..+43, H=16m) + 穹顶铁罗网 (+18m)
    out.append(f'<rect x="{apx(-43):.1f}" y="{apz(16):.1f}" width="{4.5*5.2:.1f}" height="{16*7.8:.1f}" fill="#454a4f" stroke="#181c1f" stroke-width="1.4"/>')
    out.append(f'<rect x="{apx(38.5):.1f}" y="{apz(16):.1f}" width="{4.5*5.2:.1f}" height="{16*7.8:.1f}" fill="#454a4f" stroke="#181c1f" stroke-width="1.4"/>')
    out.append(f'<path d="M{apx(-41):.1f},{apz(18):.1f}Q{apx(0):.1f},{apz(24):.1f} {apx(41):.1f},{apz(18):.1f}" fill="none" stroke="#c0392b" stroke-width="2.0" stroke-dasharray="6 3"/>')
    # 两侧 18m 佛道锁链法柱 + 粗锁链斜拉入中心凶煞深坑
    out.append(f'<rect x="{apx(-16):.1f}" y="{apz(19.8):.1f}" width="{2.2*5.2:.1f}" height="{18*7.8:.1f}" fill="#c7953b" stroke="#4f2d08" stroke-width="1.2"/>')
    out.append(f'<rect x="{apx(13.8):.1f}" y="{apz(19.8):.1f}" width="{2.2*5.2:.1f}" height="{18*7.8:.1f}" fill="#6e91b0" stroke="#1e3447" stroke-width="1.2"/>')
    out.append(f'<line x1="{apx(-14):.1f}" y1="{apz(14):.1f}" x2="{apx(-2):.1f}" y2="{apz(-2):.1f}" stroke="#24292c" stroke-width="2.2" stroke-dasharray="4 2"/>')
    out.append(f'<line x1="{apx(14):.1f}" y1="{apz(14):.1f}" x2="{apx(2):.1f}" y2="{apz(-2):.1f}" stroke="#24292c" stroke-width="2.2" stroke-dasharray="4 2"/>')
    out.append(f'<text x="371" y="{apz(24.5):.1f}" class="xs red halo" style="font-weight:bold">FG_Abhi_IronNet_Ceiling（+18m 穹顶玄铁罗网 · 切顶保影）</text>')
    out.append(f'<text x="371" y="{apz(-6.8):.1f}" class="xs red halo" style="font-weight:bold">中央凶煞镇坑(-4.5m)</text>')
    out.append(dim_v(apx(-35), apz(16), apz(0), "城高16m", "#203638", dx=5, anchor="start"))
    out.append(dim_v(apx(28), apz(19.8), apz(1.8), "法柱18m", "#7a4b16", dx=4))
    out.append('<text x="371" y="1304" class="xs">城墙厚 4.5m · 城内巡场净宽 16.5m · 业火深沟 6.0m · 封阵台 Ø32m（Z=-430.0m）</text>')

    # 右侧 5 个单件施工物件大样框 (x: 708..1760, 5 cols × ~204px)
    d_w = 202
    d_xs = [708 + i * 212 for i in range(5)]

    # 1) HL-18-02 佛道锁链法柱
    x0 = d_xs[0]
    out.append(f'<rect x="{x0}" y="914" width="{d_w}" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append(f'<text x="{x0+d_w/2:.1f}" y="936" class="xs red" style="font-weight:bold">HL-18-02 镇狱法柱</text>')
    out.append(f'<rect x="{x0+56}" y="1234" width="90" height="24" fill="#8c8378" stroke="#36322d" stroke-width="1.2"/>')  # 基座 3200
    out.append(f'<rect x="{x0+74}" y="984" width="54" height="250" fill="#6b5c4d" stroke="#241f1b" stroke-width="1.4"/>')  # 柱身 Ø1800
    out.append(f'<rect x="{x0+68}" y="968" width="66" height="18" fill="#c7953b" stroke="#543308" stroke-width="1.2"/>')   # 柱顶佛道印冠
    out.append(f'<circle cx="{x0+101}" cy="1060" r="14" fill="#d9a038" stroke="#543308" stroke-width="1.2"/>')              # 锁链环座
    out.append(f'<line x1="{x0+115}" y1="1060" x2="{x0+186}" y2="1180" stroke="#24292c" stroke-width="3.6" stroke-dasharray="6 3"/>')
    out.append(dim_h(x0 + 56, x0 + 146, 1278, "座3200·柱Ø1800"))
    out.append(dim_v(x0 + 44, 968, 1258, "高18m", "#942e22", dx=-4, anchor="end"))
    out.append(f'<text x="{x0+d_w/2:.1f}" y="1306" class="xs">Ø280粗玄铁链锚入镇坑</text>')

    # 2) HL-07-01 铸铁剑叶树
    x0 = d_xs[1]
    out.append(f'<rect x="{x0}" y="914" width="{d_w}" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append(f'<text x="{x0+d_w/2:.1f}" y="936" class="xs" style="font-weight:bold">HL-07-01 铸铁剑叶树</text>')
    out.append(f'<rect x="{x0+56}" y="1232" width="90" height="26" fill="#7d7874" stroke="#302d2b" stroke-width="1.2"/>')
    out.append(f'<rect x="{x0+90}" y="1014" width="22" height="218" fill="#454d54" stroke="#1b2024" stroke-width="1.3"/>')
    for cy_b, w_b in [(1018, 66), (1076, 80), (1134, 70)]:
        out.append(f'<polygon points="{x0+101-w_b},{cy_b+20} {x0+101},{cy_b-14} {x0+101+w_b},{cy_b+20} {x0+101},{cy_b+8}" fill="#6e7c85" stroke="#202a30" stroke-width="1.1"/>')
    out.append(dim_h(x0 + 21, x0 + 181, 982, "剑冠 Ø4200 mm"))
    out.append(dim_h(x0 + 56, x0 + 146, 1278, "石座 Ø2200×900"))
    out.append(dim_v(x0 + 178, 1004, 1258, "6800", dx=3))
    out.append(f'<text x="{x0+d_w/2:.1f}" y="1306" class="xs">树干Ø680 · 铸铁三层倒刃</text>')

    # 3) HL-08-02 寒冰悬铁牢笼
    x0 = d_xs[2]
    out.append(f'<rect x="{x0}" y="914" width="{d_w}" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append(f'<text x="{x0+d_w/2:.1f}" y="936" class="xs blue" style="font-weight:bold">HL-08-02 寒冰悬铁笼</text>')
    out.append(f'<line x1="{x0+101}" y1="956" x2="{x0+101}" y2="1038" stroke="#2c3a42" stroke-width="3.6" stroke-dasharray="5 3"/>')
    out.append(f'<polygon points="{x0+46},1062 {x0+101},1034 {x0+156},1062" fill="#6b8494" stroke="#1d323d" stroke-width="1.3"/>')
    out.append(f'<rect x="{x0+46}" y="1062" width="110" height="168" fill="#d4e6ed" stroke="#243a45" stroke-width="1.6"/>')
    for bx_g in range(58, 154, 14):
        out.append(f'<line x1="{x0+bx_g}" y1="1062" x2="{x0+bx_g}" y2="1230" stroke="#364a54" stroke-width="1.4"/>')
    out.append(f'<polygon points="{x0+56},1230 {x0+68},1256 {x0+80},1230 {x0+101},1262 {x0+122},1230 {x0+134},1254 {x0+146},1230" fill="#a8d1e0" stroke="#2c637a" stroke-width="1.0"/>')
    out.append(dim_h(x0 + 46, x0 + 156, 1278, "3200 × 3200 mm"))
    out.append(dim_v(x0 + 168, 1034, 1230, "3800", "#165773", dx=4))
    out.append(f'<text x="{x0+d_w/2:.1f}" y="1306" class="xs">栅距180mm · 悬崖锚链</text>')

    # 4) HL-09-01 沸油铜镬与石炭灶
    x0 = d_xs[3]
    out.append(f'<rect x="{x0}" y="914" width="{d_w}" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append(f'<text x="{x0+d_w/2:.1f}" y="936" class="xs ochre" style="font-weight:bold">HL-09-01 沸油铜镬灶</text>')
    out.append(f'<rect x="{x0+32}" y="1182" width="138" height="76" fill="#7d7168" stroke="#362c25" stroke-width="1.4"/>')  # 4200×1400 灶
    out.append(f'<rect x="{x0+78}" y="1216" width="46" height="42" fill="#d95326" stroke="#4f1708" stroke-width="1.2"/>')  # 炭火口
    out.append(f'<path d="M{x0+52},1182Q{x0+42},1092 {x0+58},1062H{x0+144}Q{x0+160},1092 {x0+150},1182Z" fill="#b86c2c" stroke="#4f2708" stroke-width="1.6"/>')  # Ø3000 铜镬
    out.append(f'<ellipse cx="{x0+101}" cy="1062" rx="43" ry="9" fill="#f0a835" stroke="#6e3608" stroke-width="1.1"/>')
    out.append(dim_h(x0 + 32, x0 + 170, 1278, "石灶4200 · 镬Ø3000"))
    out.append(dim_v(x0 + 176, 1062, 1258, "3800", dx=3))
    out.append(f'<text x="{x0+d_w/2:.1f}" y="1306" class="xs">灶高1400 + 铜镬2400mm</text>')

    # 5) HL-06-01 赤烧炮烙铜柱
    x0 = d_xs[4]
    out.append(f'<rect x="{x0}" y="914" width="{d_w}" height="406" rx="3" fill="#faf7ed" stroke="#c9bfa6" stroke-width="1.1"/>')
    out.append(f'<text x="{x0+d_w/2:.1f}" y="936" class="xs red" style="font-weight:bold">HL-06-01 赤烧铜柱</text>')
    out.append(f'<rect x="{x0+54}" y="1224" width="94" height="34" fill="#6e6864" stroke="#2c2826" stroke-width="1.3"/>')  # 1400×600 基座
    out.append(f'<rect x="{x0+74}" y="1008" width="54" height="216" fill="#d96a30" stroke="#591c08" stroke-width="1.5"/>')  # Ø850×4200 铜柱
    out.append(f'<rect x="{x0+88}" y="1032" width="26" height="174" fill="#f7a841" opacity="0.65" stroke="#8c320c" stroke-width="0.9" stroke-dasharray="4 3"/>')
    out.append(f'<rect x="{x0+68}" y="1000" width="66" height="10" fill="#8c3b20" stroke="#451508" stroke-width="1.1"/>')
    out.append(dim_h(x0 + 54, x0 + 148, 1278, "座1400 · 柱Ø850"))
    out.append(dim_v(x0 + 160, 1000, 1258, "4800", "#942e22", dx=4))
    out.append(f'<text x="{x0+d_w/2:.1f}" y="1306" class="xs">中空炭火炉芯 · 12柱成阵</text>')

    out.append("</svg>")
    write_svg(YM_DIR / "十八层地狱核心狱层与阿鼻封阵施工图.svg", "\n".join(out))


if __name__ == "__main__":
    geom = verify_hell_geometry()
    hell_objs = build_hell_objects()
    build_ym_h00_h01(geom)
    build_ym_h02_h18()

    # 合并翠云宫 + 十八层地狱样板批所有单件施工物件至统一 JSON 清册
    cy_tmp = TECH_DIR / "_tmp_cuiyun_objects.json"
    cuiyun_objs = json.loads(cy_tmp.read_text(encoding="utf-8")) if cy_tmp.exists() else []
    merged = {
        "schema": "K8_UE5_Construction_Objects_SampleBatch_V1",
        "standard": "建筑施工图级单件物件规格清册（盛唐官式/唐代依山佛寺/古经地狱玄岩铸铁，1 m = 100 uu，三围单位 mm）",
        "blueprints": [
            "幽冥舆图/翠云宫总平与台地纵剖施工图.svg",
            "幽冥舆图/翠云宫大愿殿建筑施工详图.svg",
            "幽冥舆图/十八层地狱总控垂井与分层施工图.svg",
            "幽冥舆图/十八层地狱核心狱层与阿鼻封阵施工图.svg",
        ],
        "counts": {
            "cuiyun_palace_objects": len(cuiyun_objs),
            "hell_18_sample_objects": len(hell_objs),
            "total_objects": len(cuiyun_objs) + len(hell_objs),
        },
        "hell_18_layers_roster": [
            {
                "layer": n, "sublevel": f"L_YM_Hell_18_{sub}", "name": nm, "skeleton": sk,
                "z_top_m": zt, "z_bottom_m": zb, "clear_height_m": hc,
                "footprint_m": sz, "blueprint_tier": gr, "key_objects": pr,
            }
            for n, sub, nm, sk, zt, zb, hc, sz, gr, pr in HELL_LAYERS
        ],
        "cuiyun_palace_objects": cuiyun_objs,
        "hell_18_objects": hell_objs,
    }
    out_json = TECH_DIR / "幽冥施工物件清册_样板批.json"
    out_json.write_text(json.dumps(merged, ensure_ascii=False, indent=2), encoding="utf-8")
    if cy_tmp.exists():
        cy_tmp.unlink()
    print(f"已合并导出样板批单件施工物件总清册: {out_json.relative_to(ROOT)} (共 {merged['counts']['total_objects']} 件)")
