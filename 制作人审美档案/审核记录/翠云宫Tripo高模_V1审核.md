# 翠云宫首批 4 件 Tripo 4K PBR 高模 V1 审核记录

- **日期**：2026-12-29
- **审核方**：制作人代理（独立二进制/Khronos 核查 + 双路高清多视角视觉审图子代理）
- **模型来源**：Tripo H3.5 New（超清几何精度 + 4K PBR + 去光处理，未减面），原始件只读归档于 `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Tripo\raw\`；Blender 5.3.1 定尺归一化与六视图渲染由 Codex（`codex_b87656976b70df97`）完成。
- **工程完整性**：全部 5 件归一化终模（`CY-10 / CY-12A / CY-12B / CY-05 / CY-05_Plinth`）均通过 **Khronos glTF-Validator `0 errors / 0 warnings / 0 infos`**，保留完整 `4096 × 4096` PBR 贴图与 Nanite 级面数；`d:\K-Game\K8\` 定稿文件零篡改。
- **总体裁决**：**`CY-05_Plinth` 通过；`CY-12B` 基本通过（待定 547.5 mm vs 380 mm）；`CY-10`、`CY-12A`、`CY-05` 均因 Tripo 隐蔽盲区缺陷“退回精修”**（严守“终模保留或超过过审示意图效果”判例）。

---

## 逐件审核矩阵

| 资产 | 实测三围 mm（等比缩放） | 面数 / Khronos | 独立审核结论 | 实测硬伤与返修条件 |
|---|---|---:|---|---|
| **`CY-10`** 地藏王菩萨与须弥座 | `2850.6 × 4266.4 × 5800.0`（锁高 `5800`，佛坛余量 `475 / 167 mm`） | 2,746,792 / `0/0/0` | **退回精修** | ① 摩尼宝珠烤成带双黑洞的暗褐泥球；② 右手施印并指粘连；③ 宝冠小佛偏软、右胫脚面脏斑、侧飘带截断、背光背面为平直噪点板。须在 Blender 替换独立半透明琥珀玉珠、分离五指并修补贴图/背面。 |
| **`CY-12A`** 谛听神兽本体 | `2048.5 × 2183.7 × 1150.0` | 2,148,786 / `0/0/0` | **退回精修** | ① **致命解剖错误**：背侧多生出第 5 条后腿与第 5 只蹄（底视 `CY-12A_Tripo_audit.png` 图 07 实锤）；② 腹底与尾穗低于四蹄，落伏台后四蹄全悬空 `34.4–56.7 mm`；③ 腹底毛刺。须切第 5 蹄、清毛刺并调平四蹄贴地 `0 mm`。 |
| **`CY-12B`** 谛听青石雕莲伏台 | `1868.8 × 2800.0 × 547.5`（锁宽 `2800`） | 763,332 / `0/0/0` | **基本通过** | 四面雕莲、铜包角与顶面曼陀罗全部洁净过关；实测高 `547.5 mm` 较蓝图 `380 mm` 偏高 `167.5 mm`，待制作人定夺保留饱满高度或在 Blender 切薄底脚压回 `380 mm`。 |
| **`CY-05`** 三足铸铜宝鼎本体 | `1303.8 × 1337.7 × 2150.0`（锁高 `2150`） | 2,472,476 / `0/0/0` | **退回精修** | ① **三足变四足**（底视 90° 四足且后足悬空 `0.79 mm`）；② **烟盖假镂空**（`CY-05_smoke.json` 射线探针实测 `front_to_back_unobstructed = 0`，中芯封死）。须切回 120° 三足贴地并掏空烟盖真镂空。 |
| **`CY-05_Plinth`** 独立玄武岩方座 | `2400.0 × 2400.0 × 300.0` | 216,800 / `0/0/0` | **通过** | 复用过审哑光粗凿多孔火山玄武岩材质，接口尺寸精确，与铜鼎彻底分件。 |

## 审核凭证路径
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Previews\CY-10_Tripo_audit.png`
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Previews\CY-12A_Tripo_audit.png`
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Previews\CY-12B_Tripo_audit.png`
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Previews\CY-12_Diting_On_Dais_check.png`
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\Previews\CY-05_Tripo_audit.png`
- `d:\K-Game\K8_UE5\Assets\Underworld\CuiyunPalace\QA\TripoAudit\CY-05_Plinth_check.png`
