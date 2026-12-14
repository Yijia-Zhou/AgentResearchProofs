# COMPLETE · PBE 固定梯度径向二阶导数

2026-12-01，原生 Windows x64。对于未截断、未极化的 PBE 关联实数规格，在每个 $r>0$、$s\geq0$ 处，固定 $s$ 所得的 $Q_s=r\,\partial_r^2 F_c+2\,\partial_r F_c$ 同时等于锁定 C++ 检查器和 C 检查器的实数返回值。[顶层定理与边界推论](PBE.lean) · [源码与输入哈希对照](SOURCE_MAP.md)

**为什么覆盖整个半平面。** 证明从嵌套根式和两个每电子能量之商出发，得到 $F_c=Cr\log(1+T)$。在 $x=\log r$ 坐标中，PW 四个幂项的加权均值和方差分别给出 $\log D$ 的一、二阶导数。梯度部分使用 $EY=jY$ 和 $EZ=bZ$，允许 $Y=Z=0$。换回 $r$ 时，在每个正半径的开邻域内先识别一阶导函数，再求第二次普通导数。闭矩形的两个径向端点也由同一证明覆盖。[规格化简](PBE/Spec.lean) · [PW 求导](PBE/PW.lean) · [梯度求导](PBE/Gradient.lean) · [径向坐标换算](PBE/Radial.lean)

在整条 $s=0$ 轴上，`PBE.qSpec_zero` 还给出 $Q_0=C(2P+3P_1+P_2)$。这里 $P=-p/\gamma$，$P_1$、$P_2$ 为 $P$ 对 $\log r$ 的一、二阶导数。

| 验收项 | 主工程 | 新建的 lean-replay 副本 |
|---|---|---|
| `verify.ps1` 运行默认 `lake build` | 退出 0 | 退出 0，全部八个本项目模块由源码构建 |
| `lake env lean Audit.lean` | 退出 0 | 退出 0 |
| 两个定理的传递公理 | `propext, Classical.choice, Quot.sound` | 同一组 |
| 入口脚本最终结果 | PASS，退出 0 | PASS，退出 0 |

副本只复制十份 Lean 源文件（含审计与烟雾测试）、Lake 配置、版本锁及验证脚本。逐文件比较 SHA-256，14 项一致。独立的本地构建目录从空开始，只共享第三方包缓存。[环境验收](environment.log) · [主工程日志](verify.log) · [副本日志](../lean-replay/verify.log)

**本机重放。** 在本目录的 PowerShell 中运行以下命令。第二条每次新建一个带时间戳的同级目录。若在另一台机器上从源码恢复依赖，可以先用 `verify.ps1 -FetchCache` 获取与清单相符的 mathlib 缓存。

```powershell
.\verify.ps1
.\rebuild-copy.ps1
```

本轮使用项目锁定的 Lean `4.37.0-rc1`、Lake `5.0.0-src+0b77e12` 与 mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。复用本机 AstraProof 的第三方缓存，核对了清单中九个依赖的实际 Git 提交。[依赖清单](lake-manifest.json)

**数值下界的依据。** 本轮 Lean 工程交付全半平面的实数恒等式。闭矩形 $[1/10000,5]\times[0,5]$ 上的严格数值下界由前两轮区间证书认证。
