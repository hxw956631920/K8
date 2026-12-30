# 幽冥大世界 UE 5.9 实装与 Win64 试玩打包 V1 · 验收审核记录

- **日期**：2026-12-30
- **审核方**：制作人代理（独立二进制 / Khronos / UAT / PIE 指标复核 + 多轮独立 `Model: inherit` 高清视觉审图子代理）
- **施工方**：OpenAI Codex（`gpt-6.3-astra` / `persistent` 档位）调用本地 **Blender 5.3.1**（`D:\blender\blender.exe`）与 **Unreal Engine 5.9.0-61469031**（`C:\Users\huangxw2\Epic Games\UE_5.9`）完成建模精修、全幽都关卡装配、纯蓝图 45° CRPG 系统开发与 Win64 打包。
- **依据与基线**：接续 [幽冥施工图样板批 V3 审核](幽冥地理构造_UE5施工_V3.md)、[幽冥首批施工物件 V2 审核](幽冥首批施工物件_V2审核.md) 与 [翠云宫 Tripo 高模 V1 审核](翠云宫Tripo高模_V1审核.md)，严格遵循制作人定调参考图 [幽冥整体氛围参考_制作人定调.jpg](../../考据资料/施工物件参照图库/幽冥整体氛围参考_制作人定调.jpg) 及古代佛雕与封印台参考 `R29–R34`。
- **仓库完整性**：设计仓 `d:\K-Game\K8`（`HEAD: a9d2d554`）下 `幽冥舆图/`（23 份）与 `技术参考/`（13 份）全部 36 份冻结定稿零改动；保护件 `HL-01.glb`（SHA-256 `02bdbcea...`）零改动；本地无残留 UE / Blender 进程与 GPU 锁。
- **总体裁决**：**修后通过，准予作为制作人明早试玩版正式交付；无需制作人决断。**

---

## 一、全链路核心资产终审闭环

### 1. 翠云宫四件 Tripo 4K 英雄高模（Blender 5.3.1 V2 精修 + UE 5.9 实装）

V1 原始归一化件保留于 `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Tripo\v1_normalized\`，原始未动件保留于 `raw\`。四件高模全部修复 Tripo H3.5 金属度烘为非金属（`Metallic 0.005–0.025`）及几何盲区缺陷，经零光环境 PBR A/B 对比、Khronos `0/0/0` 校验与 UE 5.9 大愿殿实机复查全部通过：

| 资产 | 终模路径 / 面数 | Khronos | 精修闭环与 UE 5.9 实装复查结论 |
|---|---|---:|---|
| **`CY-05` 三足铸铜宝鼎 V2** | `CuiyunPalace/Models/CY-05.glb` · `3,333,262` 面 | `0/0/0` | 纠偏为精确 120° 三足（`0°/+120°/-120°`），12 爪全部 `0.000 mm` 贴合玄武岩方座 `CY-05_Plinth.glb`；烟盖实掏 **224 处真实通孔烟窗**（12/12 方位射线穿透 `13,732/67,860`）；恢复真铸铜金属度（均值 `0.6343`，磨亮凸脊 `0.9182`）。UE 5.9 实机贴地零浮空，224 通孔清晰可见。 |
| **`CY-10` 地藏王菩萨与须弥座 V2** | `CuiyunPalace/Models/CY-10.glb` · `7,627,632` 面 | `0/0/0` | 右手五指彻底分离、宝冠五尊小佛清晰成形、右胫脚面脏斑清零（`4,177 -> 0`）、补全背光铸铜背板与三层环肋；独立拆出非 Nanite 三层半透明琥珀摩尼珠 `CY10_Mani`（`Ø256 mm`，掌心贴合隙 `0.0005 mm`）并保留 `COLOR_0` 顶点色与原法线。金铜 `M=0.89–0.92`、肤/袈裟/石座 `M=0.000` 材质分离准确。 |
| **`CY-12B` 青石雕莲伏台 V2** | `CuiyunPalace/Models/CY-12B.glb` · `1,020,826` 面 | `0/0/0` | 无损压低底脚 `-107.5 mm`（总高 `439.993 mm`、台面 `420.05 mm`，莲瓣变形 `<0.0002 mm`），锐化阴刻沟谷，恢复顶面铜曼陀罗（`M=0.906`）与四角铜包角（`M=0.882`）。 |
| **`CY-12A` 谛听神兽本体 V2** | `CuiyunPalace/Models/CY-12A.glb` · `2,202,320` 面 | `0/0/0` | 切除 V1 背侧多生第 5 腿并重建后臀肌理（实测 `4` 蹄形态），抬升腹底与尾穗；四蹄八瓣全部实踏 `CY-12B` 台面（贴合隙 `0.000–0.281 mm`），盛唐暗金项甲与蹄环 `M=0.89`。 |

### 2. `HL-18-01` 阿鼻中央佛道合印镇煞封阵台（V7.1 终模）

内部驳回 2D 透视偏斜的 V5 图生图方案，转由 Blender 5.3.1 实雕真 3D **520 龛千佛与护法崖壁**（391 尊佛像 + 129 尊护法，100% 沿崖壁法向自然遮挡），并在 V7 / V7.1 完整融合制作人提供的 `R29–R34` 参考：

- 剔除西方八角星纹，盘面升级为粗凿玄武岩同心镇印石环与八组精确先天八卦卦象，中央保留《地藏经》炽热铸铁床与 8 条闭环镇链；
- 8 座承重墩升级为六层叠涩玄岩牛腿，严格对齐 `22.5° + k×45°` 绝对偏航，四向断桥桥头清净无压龛，16 座对称转角补石碑经 `34,816` 组碰撞核查零穿模；
- 终模 `d:\K-Game\K8_UE5\Assets\Underworld\Hell18\Models\HL-18-01.glb`：`3,815,284` Nanite 三角面、`171.70 MB`、Khronos `0/0/0`；UE 5.9 实装于 `(0, 0, -43000) uu`，8 根 `HL-18-02` `3.2 m` 法柱悬空率 **`0.00%`**（最小压边 `151.999 mm`，柱心偏差 `0.000 mm`）。

### 3. 全幽都建筑模组工厂（WorldKit 1 + WorldKit 2）

- **WorldKit 1（幽都核心与罗酆/东境）**：`81` 件 GLB（`4.76M` 三角面，含 `26` 组独立切顶 `*_Roof` 网格，`162` 处放样实例，Khronos `0/0`），覆盖鬼门关、黄泉路、交割驿亭、`152×130 m` 五门地府城郭、森罗总殿、判官司、一至九殿与孽镜台、枉死城、望乡台、金/奈河/银三桥、转轮殿、八十一亭转劫所、孟婆醧忘台、`Ø48 m` 六道轮回巨轮、蒿里废墟、镇狱关、黑石渡与 `14 m` 押解舟、罗酆山南天门与内外六宫。
- **WorldKit 2（业海、铁围关与十八层地狱）**：`27` 件 GLB（`2.56M` 三角面，`83` 处放样实例，Khronos `0/0`），覆盖三重业海、铁围水门与 `Ø100 m` 地狱口、`Ø36 m` 120 级螺旋阶垂井（含 `HL-02 ×44`、`HL-01` 封印闸门接口）、第 6 层炮烙殿（含 `HL-06-01 ×12`）、第 7 层刀山剑树林、第 8 层寒冰裂谷、第 9 层灰河沸油、第 18 层 `86×86×16 m` 阿鼻大铁城与 8 根 `18 m` 佛道法柱、4 座统一铸铁断桥及穹顶铁罗网。

---

## 二、UE 5.9 工程、主关卡氛围与 B2 阻断项修复

### 1. 工程结构与共享母材质

- 工程路径：[K8_UE5.uproject](file:///d:/K-Game/K8_UE5/K8_UE5.uproject)（UE `5.9.0-61469031`，DX12 / SM6 / Nanite / Lumen / VSM）。鉴于本机未安装 Visual Studio C++ 工具链，工程严格保持 **100% 纯蓝图/纯内容结构**（无 `Source/`、无自定义 C++ 模块），直接复用引擎预编译 `UnrealGame.exe`，启用 14 项原生验证插件且启动零报错。
- 建成 `/Game/Underworld/MasterMaterials/` 共享幽冥母材质库（区分室外湿润玄岩与室内微潮青石、做旧暗朱大漆、潮蚀阴墙、湿墨青瓦、幽冥水体、暗黑铸铁、古铜、炭火自发光及寒冰/灰河流体），经翠云宫 V1（4.0/10 过亮驳回）→ V2（7.4/10）→ 全幽都 Mood V3（8.3/10，替换低模悬崖为 4 组高精 Nanite 玄岩崖壁）三轮迭代，确立“冷青幽雾天光 × 暗朱做旧漆木 × 湿润暗玄岩倒影 × 低位暗赤火池”的统一幽都影调。
- 主关卡 `/Game/Maps/Underworld/L_Underworld_Master` 统领 **9 个子关卡**（`L_YM_Core`、`L_YM_LuoFeng_Outer`、`L_YM_LuoFeng_Inner`、`L_YM_YeHai_TieWei`、`L_YM_Hell_18_Upper`、`L_YM_Hell_18_Mid_07`、`L_YM_Hell_18_Mid_08`、`L_YM_Hell_18_Mid_09`、`L_YM_Hell_18_Deep`，并完好保留独立 `L_CuiyunPalace`），全图共 **4,306+ Actor、812+ Nanite 静态网格、7,047+ 实例**；因第 8、9 层外遮蔽壳高度交叠，两层随主关常驻载入并按传送与高程自动互斥显隐。

### 2. Stage B2 视觉与通行阻断项闭环（全部经独立 4K 视觉复审通过）

| 编号 | 修复区域 | 原始缺陷与 B2 落盘修正 | 复验凭证 |
|---|---|---|---|
| **P0-1** | 阿鼻封阵台 | 剔除残留旧灰圈内壁 `1,152` 三角面，彻底亮出 520 龛实雕崖壁与业火沟，增强炽热铸铁床自发光与坑底暖火补光 | [Fix_05_Abhi_NoGrayWall.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Previews/Fix_05_Abhi_NoGrayWall.png) |
| **P0-2** | 奈河南岸三院 | 打通转轮殿南后门、醧忘台西南口、转劫所南/东双门石路，五段石道双向实走零阻挡 | [Fix_02_SouthBank_Walk.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Previews/Fix_02_SouthBank_Walk.png) |
| **P0-3** | 鬼门关 | 清理雾中悬空碎石、加玄岩台阶护边消弭草坪接缝、封堵火盆漏光缝、主匾与厢匾提金（保留已批门柱古字） | [Fix_01_GuiMenGuan.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Previews/Fix_01_GuiMenGuan.png) |
| **P0-4** | 地府城郭与全图灯光 | 调整 32 盏聚光灯散射与锥角，消除生硬白色探照灯柱与地府院面/镇狱关中庭过曝，修复揭顶室内泛光与 Nanite 阴影同步 | [Fix_03_DiFu_NoSearchlight.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Previews/Fix_03_DiFu_NoSearchlight.png) |
| **P1-1~5** | 东境、七九层、罗酆洞天与阿鼻四桥 | 黑石渡登船跳板脱开押解舟护栏；七层右侧封暗铁挡并外移 3 株剑树 `86 uu`；九层清悬空斜板并改为暗红褐沸油流体；罗酆洞天补暗玄岩洞顶并清侵入岩块；统一阿鼻四座铸铁铜箍断桥 | [Fix_04_Hell7_9_Boat.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Previews/Fix_04_Hell7_9_Boat.png) |
| **B2-EDGE** | 六道轮回北缘与罗酆山南天门转角 | 增补 `SM_UW_B2_LotusApron` 同心弧阶与 `SM_UW_B2_GateMasonry` 承托砌石及扇形踏步，打通此前阻塞的 `WestEdgeR` 并消除轮回边缘 `4` 帧离地抖动 | [Arrival_comparison.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Checks/Arrival_comparison.png) |

---

## 三、45° CRPG 玩法系统与 Win64 独立试玩包实机终审

1. **纯蓝图编译与实走验收**：
   - `BP_K8_GameMode`、`BP_K8_HeroCharacter`（175 cm 斗笠行者与足底暗金微光圈）、`BP_K8_CRPG_PlayerController`、`BP_K8_UnderworldHUD` 全部 **0 错误 / 0 警告**；内嵌 SimHei 复合中文字体 `/Game/Underworld/UI/K8_Hei_Font`（145 字符、27 处绘制节点、**0 缺字**）。
   - **PIE 行走验证**：`44 / 44`（41 条指定双向路线 + 3 条补测）**100% 通过**，累计连续真实 CharacterMovement 实走 `1,886.97 m`，**零离地帧（`air_ticks = 0`）、零跌落（`off = 0`）**。
   - **Gameplay 交互验证**：`37 / 37` 项全过（`WASD`/方向键随相机移动、`Shift` 530→1325 uu/s 疾行、`Space` 跳跃、滚轮 600–3200 uu 缩放联动 32°–60° 俯角、`Q/E` 及右键 360° 旋转、`R` 切顶 186 片屋面且保留 162 片暗影、`O` 75° 战术顶视、`F` 自由飞与返航、`H` 藏 HUD、12 组主键区快捷传送覆及 14 个安全落点）。
2. **Win64 独立打包与双轨实机运行核验**：
   - **正式包体**：[K8_UE5.exe](file:///d:/K-Game/K8_UE5/Packaged/Windows/K8_UE5.exe)（Win64 Development，整包 `2.63 GiB` / `2,824,471,330` 字节，EXE SHA-256 `5734e7eec25d7bf7def676ca87866b9f18f37208b65c7095be310dbc8ae91ef0`，整包清单 SHA-256 `70dd21ee6921e04275e71e1368c290057db3e31c24b6542007129ceeb1e6b1bd`）。
   - **UAT 同步校验**：`uat_05`（`RunUAT.bat BuildCookRun`，耗时 `34.28 s`，`ExitCode = 0`，`0` 错误、`0` 警告）；主容器 `K8_UE5-Windows.ucas` 写入时间（`00:31:53`）严格晚于全工程最新关卡 `L_YM_LuoFeng_Outer.umap`（`00:28:55`），11 张地图与全部蓝图/中文字体均已打入 IoStore。
   - **无参双击实测（`direct_verify.json`）**：`pass: true`，`2560×1440` 原生启动，`6.016 s` 完成主关与 9/9 子关卡载入，执行疾行、切顶、四区跨图瞬移与 `Esc` 正常退出（`exit_code = 0`，`alerts = []`）。
   - **全按键客户端实测（`packaged_verify.json`）**：`pass: true`，`1920×1080` 稳定运行 `65.16 s`，跑通全部 12 组快捷键 / 14 处落点、自由飞、顶视、缩放旋转、HUD 显隐及 37 张非黑屏实机截图，`Esc` 正常退出（`exit_code = 0`，`alerts = []`）。
   - **独立视觉复核（`uat_05` 实机片 + 踏步对比图）**：独立 `Model: inherit` 视觉审图子代理确认 [Packaged_Runtime_Proof.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Packaged_Runtime_Proof.png)、[Packaged_Runtime_Abhi.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Packaged_Runtime_Abhi.png) 与 [Arrival_comparison.png](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/Checks/Arrival_comparison.png) 全部 **PASS**——Lumen 光照与湿石反射稳定、角色稳踏地面、朱红竖版“幽都”印章与全套中文 HUD 清晰零豆腐块、两处新补砌石与周边玄岩自然融合零闪面。

---

## 四、后续迭代可优化项（非阻断，留档备查）

1. **底部操作条排布**：当前底栏将 `= 轮切七至九层` 排在 `Esc 退出` 之后，后续迭代可将其前移至 `1–9 0 - = 全区传送` 紧邻处，并将 `Esc 退出` 留在最末位。
2. **森罗殿主匾高檐背光**：远景俯拍下 `森罗殿` 匾额受深挑檐阴影覆盖，上沿笔画略暗，后续可补弱定向洗匾光或略抬匾额倾角。
3. **牌匾读写方向与局部精雕**：`殿愿大`（从右至左）与 `森罗殿`（从左至右）后续可按制作人偏好统一；`CY-10` 摩尼珠芯中心点略亮白、`CY-06` 暗石碑文可读度偏低调、第 8 层寒冰裂谷崖壁偏规整，可在下轮专项美术精修时加装天然岩裙与微调材质。
4. **引擎无关警告**：Win64 Development 打包运行日志保留 1 条引擎内置性能工具注册警告（`PerfToolset.CsvProfilerToolset`），不涉及本项目蓝图或资产且不影响试玩，后续切换 Shipping 发行包时自动消除。

## 五、完整机器凭证索引

- 汇总报告：[release_summary.json](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/release_summary.json)
- 主关卡技术报告：[B1_交付与自审.md](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_Master/B1_交付与自审.md)
- 双击与客户端实测：[direct_verify.json](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/direct_verify.json) · [packaged_verify.json](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/packaged_verify.json) · [gameplay_verify.json](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/gameplay_verify.json) · [pie_walks.json](file:///d:/K-Game/K8_UE5/QA/UE5_Underworld_B2/evidence/pie_walks.json)
