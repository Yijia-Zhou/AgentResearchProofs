# 锁定输入与 Lean 实数转写

全部路径相对于 `[local path]`，Lean 名称均在 `PBE` 命名空间中。2026-12-01 在 Windows PowerShell 环境分别对外层包和内层包运行 `Expand-Archive -LiteralPath`，再对下列原始文件运行 `Get-FileHash -Algorithm SHA256 -LiteralPath`。六项均与委托方锁值相符。

| 文件实际路径 | SHA-256 |
|---|---|
| `round2/dist/pbe_c6_independent_review_B.zip` | `301ca61a9bc99e845b655144e279e27164ad9ac542e267f488466197bb8a3b13` |
| `round3/sources/independent_review/input/pbe_c6_replay_minimal.zip` | `90b47c5b15de05b7f51db1dc2b9d56b3ea412738e8e1538c930c07f845a0f101` |
| `round3/sources/minimal/SPEC.md` | `fb48c51961916f1dbbf91f7e8862b1098748066df50fdb22108b4368d7574931` |
| `round3/sources/independent_review/arith/verify.cpp` | `d76404f87135545e313fa15f65c5a8b611201a5d8d59f4d5a1e43f78a6015086` |
| `round3/sources/independent_review/alternative/check.c` | `40a3fc8c7fb9408453be039fb2430af636b4aa48d6b1471d16255d1e9e10f43f` |
| `round3/sources/independent_review/alternative/derivation.md` | `9b4171b48ffaddb8ffc38af67349d217e122494fafab32116aee6c10c1bd4e15` |

## 从原式到导数

以下两表共用记号 $E=r\partial_r$，即固定 $s$ 后用 $x=\log r$ 求导。表中每一组引理均列出与顶层结论的连接点。

| 锁定来源 | Lean 实数定义 | 证明与去向 |
|---|---|---|
| SPEC 3–16 行，原子单位、PW 参数、嵌套根式及对数 | [Base.lean](PBE/Base.lean) 的 `a alpha b1 b2 b3 b4 beta gamma k`。规格中的 `u` 为 `Real.sqrt r`，正立方根用正底数的实幂 `(9*Real.pi/4)^(1/3 : ℝ)`。所有小数用整数之商。[Spec.lean](PBE/Spec.lean) 的 `dSpec pSpec` 保留嵌套乘法 | `gamma_pos k_pos D_pos P_pos X_pos`。由 `dSpec_eq`、`pSpec_eq` 得到 `p = -γP`，用于 `fcSpec_eq` |
| SPEC 17–26 行，梯度和能量 | `tSquared vSpec ySpec epsC epsX fcSpec`，依次对应 $t^2,v,y,\varepsilon_c,\varepsilon_x,F_c$ | `vSpec_eq ySpec_eq stable_ratio fcSpec_eq` 证明每个正半径的 $F_c=Cr\log(1+T)$。`Y_nonneg Z_nonneg T_pos` 给出分母及对数所需符号 |
| SPEC 28–37 行，固定量与普通径向导数 | `qSpec` 将 `fun x => fcSpec x s` 连续应用两次 `deriv`；`qStable` 为 $C(2F+3F_1+F_2)$ | [Radial.lean](PBE/Radial.lean) 的 `from_log_radius` 合成 log 的导数。`radial_second` 在开邻域识别原式的一阶导函数，再对该函数求导。[PBE.lean](PBE.lean) 的 `qSpec_eq_stable` 连接两条链 |
| derivation.md 5–32 行 | [Terms.lean](PBE/Terms.lean) 的 `j m w b bDot t1 t2 W F1 F2`。$t_1,t_2$ 分别对应 $E\log T,E^2\log T$ | [Gradient.lean](PBE/Gradient.lean) 的 `gradient_derivatives` 在 $r=e^x$ 上逐项证明 $EY=Yj,EZ=Zb,ET=Tt_1$ 及两条 `HasDerivAt`。乘积关系包括零梯度 |
| SPEC 的整条 $s=0$ 边 | `F_zero` 化简出 $F=P$ | `qSpec_zero` 用 `pw_P pw_P1 radial_second` 给出 $C(2P+3P_1+P_2)$，并特化 `qSpec_eq_checkers` 得到两个返回式等式 |

## 从实数程序到两个 return

[Checkers.lean](PBE/Checkers.lean) 中的两个右端均可展开至基本实数运算。表中变量名指锁定源码的局部名。

| 锁定来源 | 实数转写 | 证明与去向 |
|---|---|---|
| verify.cpp 112–121 行，初始化与四个幂项 | Base 的 `ve C pc` 和 `d1 d2 d3 d4 D`，幂次依次为 ½、1、3/2、2 | [PW.lean](PBE/PW.lean) 的四个幂项求导引理及 `pw_D` |
| verify.cpp 122–131 行，移位均值和正项方差 | `mean variance comp weight L L1 L2 P P1 P2 X`。方差分母为 $D^2$，分子逐对使用幂次差的平方 | `pw_logD pw_mean pw_L pw_L1 pw_P pw_P1` 给出一、二阶项，`pw_X pw_g1` 连接 `gradient_derivatives` |
| verify.cpp 131–138 行，指数及梯度各层 | `Cpp.wExp lx jx ly jy lr jr lz jz`。源码 `w=-expm1(-P)`，`uy,cy` 为 `weight Y, comp Y`。源码 `R,T,Tc` 对应 `Z, weight Z, comp Z`。源码 `Z,uz,cz` 对应 `T, weight T, comp T` | `qCppReal_eq_stable` 中证明 `wExp=X/(1+X)`，继而把 `lx/jx`、`lr/jr`、`lz/jz` 逐对化为 `g1/g2`、`b/bDot`、`t1/t2` |
| verify.cpp 139–140 行 | 局部 `H=log1p(Z)` 对应 `qCppReal` 的 `H`，保留 $C(2H+W U)$ 的加法次序 | `qCppReal_eq_stable` → `qSpec_eq_checkers` 的第一个等式 |
| check.c 40–54 行，initialize | `twice_a` 的分子 621814 等于 2×310907。`dcoef` 对应各幂项的 $2ab_i$，`pcoef,vcoef,qcoef` 分别为 `pc,ve,C` | `CChecker.radial` 与 `CChecker.qvalue` 使用这些常量 |
| check.c 57–69 行，radial 的 PW 部分 | `CChecker.den h pairs h1 ell f ell1 ell2 cp cp1 cp2` 保留 C 的括号和 $1-f$。第三项 `a3` 保留 $r\sqrt r$ 的内层乘法 | `radial_eq` 分别证明分组求和、均值、配对方差、对数及 `P1/P2` 的等价性 |
| check.c 70–78 行，radial 返回结构体 | `CChecker.radial` 返回 `X,P1,P2,g1,g2,j1,vr`；用 `1+1/X` 算导数比，用 `ve/r` 算 `vr` | `radial_eq` 把结构体接入 `qCReal_eq_stable` |
| check.c 79–97 行，H、qvalue 及 return | `CChecker.H t = log(1+t)*(1+1/t)`；`qvalue` 直接构造 `m0,mu,w0,wz,W0,wt,B1,B2,t1,t2,B`。其中 `mu,wz` 是从 1 减去相应补权，`B1,B2` 为源码 `b,b2`。最外层是 `C*(wt*B)` | `comp_dual` 核对补权。`qCReal_eq_stable` 核对两阶梯度项并利用 $T>0$ 证明 $W H(T)=F$，导出 `qSpec_eq_checkers` 的第二个等式 |

推导文档的 $Z,T$ 在 C++ 中分别叫 `R,Z`；C++ 的 `T` 本身是 `R` 的权重。C++ 的局部 `H` 是单独的对数。C 的函数 `H` 还乘上 $1+1/T$。

## 实数解释与认证范围

`log1p(z)` 解释为 `Real.log (1+z)`，`expm1(z)` 解释为 `Real.exp z - 1`。`reciprocal`、`inverse`、平方、开方分别解释为实数倒数、平方和非负平方根。对已证非负的量，C++ 的 `nonneg` 在实数转写中保留其原值。权重函数为 $z/(1+z)$，补权为 $1/(1+z)$。C 的 `endpoint` 与 `hull`、C++ 的单调端点计算，在这里取同一个实数输入处的函数值。

本工程证明手工对应后的实数恒等式。前两轮区间证书给出闭矩形上的数值下界。此工程未形式化 MPFR/MPFI 与 binary64 的有向舍入、`nextafter` 外扩、端点选取与比较、单调区间包络、C/C++ 程序语义、编译器、运行时或盒子覆盖。这次 Lean 定理也没有假定 Libxc 的密度阈值或梯度地板。
