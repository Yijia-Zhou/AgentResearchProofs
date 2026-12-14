# PN4 证明审阅说明

## 题面和验收目标

从 `PN4.IsDensity`、`PN4.prob` 和 `PN4.S` 读起。密度矩阵满足半正定和迹一。对计算基及五组二次相位基，`prob` 计算 $b_j^*\rho b_j$ 的实部，`S` 对全部 30 项求和，熵的单位是 bit。在 $p=0$ 处，`eta` 的值为零。候选族 `PN4.family` 以投影 $cc^*$ 表示，整体相位已经消去。[题面](PN4/Statement.lean)

从原件重建的根模块已在 Lean 内核中导出下表四项声明，命名空间为 `PN4.Archive.MergedAll`。另一个模块用半正定、迹一和候选向量的显式公式复核了题面。交付包中的 `generated-tree/MergedAll.lean` 和 `audit/TopAudit.lean` 给出两份源码。[顶层模块生成器](tools/cert_merge.py) · [验收记录](STATUS_ZH.md)

| 声明 | 数学内容 |
|---|---|
| `global_bound` | 每个密度矩阵满足 $S(\rho)\ge V_5$，其中 $V_5=6+5h_2((5+\sqrt5)/10)$。 |
| `equality_iff` | 对密度矩阵，$S(\rho)=V_5$ 当且仅当 $\rho\in\mathrm{family}$。 |
| `equality_count` | 满足 $S(\rho)=V_5$ 的密度矩阵恰有 300 个。 |
| `rank_two_strict` | 秩至少为二的密度矩阵满足 $V_5<S(\rho)$。 |

## 从密度矩阵到一个八维闭盒

**先确定候选。** 从六组基中选一组，选择 $j<k$ 及五次单位根相位 $\omega^\ell$，令 $c=(b_j-\omega^\ell b_k)/\sqrt2$。五次分圆数用 $1,\omega,\omega^2,\omega^3$ 的四个整数系数运算，再求值到 $\mathbb C$。候选在本组基上的熵为 $1$，在其余每组的熵为 $1+h_2((5+\sqrt5)/10)$。`PN4.Equality.all_family_attain` 给出合法性和熵值。`PN4.Equality.state_injective` 用带标签的测量概率区分投影，故 `PN4.Equality.family_card` 的 $6\binom52\cdot5=300$ 计数的是不同矩阵。一个具体达到者是 $(e_0-e_1)/\sqrt2$ 的投影，见 `PN4.reference_attains`。[分圆运算](PN4/Equality.lean) · [候选熵值与计数](PN4/EqualityFamily.lean) · [达到者与秩推论](PN4/Rank.lean)

**再排除其余态。** 六组概率能重建密度矩阵。概率随矩阵线性变化，Shannon 熵严格凹，因此两个不同密度矩阵以正权混合后的熵严格大于各自熵的加权平均。谱分解和 `PN4.globalBound_iff_pure` 将下界归约到纯态，`PN4.pure_of_minimizer` 将取等态归约到纯态。对纯态的 30 项概率，$\sum p_i=6$、$\sum p_i^2=2$。若每项都至少 $1/49$，经认证的熵函数下界给出 `PN4.highMinimum_strict`。所以 `PN4.reduction` 剩下的命题仅涉及候选族外且有一项概率小于 $1/49$ 的纯态。[重建](PN4/Tomography.lean) · [谱分解与严格凹性](PN4/Mixed.lean) · [概率下界分支](PN4/Chart.lean) · [归约等价式](PN4/Reduction.lean)

`PN4.chartRepresentative` 用保持总熵和候选族的对称性把最小测量项移到计算基第 4 项（编号从 0 起），选取非零主坐标，并除以它使 $z_0=1$。其余四个复坐标给出八个实坐标。证书把这些坐标乘以 $J=16384$，以整数端点表示闭盒，盒内仍取全部实数。`PN4.Certificate.Domain.eligible_of_chart` 从真实测量概率导出圆盘、扇区和最小项条件。`PN4.BoxSafe b` 要求盒内每个满足这些条件、且投影不在候选族的点均有严格熵界。[坐标代表](PN4/ChartReduction.lean) · [图域条件](PN4/CertificateEligible.lean) · [闭盒命题](PN4/Checker.lean)

## 三种叶为何足够

1. **严格叶。** 记 $N=\|z\|^2$，$F(z)=N\ln2\,[S(zz^*/N)-V_5]$。在 $z_0=1,u_0=0$ 的坐标图上，`PN4.chart_taylor` 给出 $F(z+u)\ge F(z)+D_uF(z)-13\|u\|^2$。沿线段每个振幅都是复仿射函数。恒为零的振幅不贡献熵，其余振幅至多有一个零点。单项熵在该点的一阶导数存在且连续；在有限个例外点之外估计二阶项，再用 `PN4.Local.taylor_on_segment` 将估计延至整段及端点。由此可以在盒中心估计 $F$ 和八个方向的线性项，为整个闭盒扣除误差。向外取整的振幅、半径和对数权重都进入同一个余量。`PN4.Certificate.strictCheck_sound` 把严格正余量还原成原测量熵的严格下界。[零振幅与线段估计](PN4/Local.lean) · [实际测量的二阶界](PN4/Chart.lean) · [近似权重余项](PN4/WeightedTaylor.lean) · [严格叶可靠性](PN4/EqualityChecker.lean)
2. **图域叶。** 整盒违反坐标模长或扇区约束、指定计算基读数小于 $1/49$ 的约束，或某个竞争测量项在整盒上已小于指定最小项。计算基与其余五组基的竞争项都有对应判据。`PN4.Certificate.Domain.fast_packed_excludes` 证明盒内没有符合 `Eligible` 的点，因而排除了该盒作为剩余纯态的代表。[34 个排除理由](PN4/CertificateDomain.lean) · [整数判据到图域排除](PN4/CertificateDomainIntSound.lean)
3. **局部帽叶。** 对单位态 $z$ 和候选中心 $c$，令 $t=1-|\langle c,z\rangle|^2$。参考中心的切向一阶项消失。若某个测量振幅在中心为零，对切向单位向量 $w$，该项在扰动后的概率恰为 $t|\langle b_j,w\rangle|^2$，可直接估计其熵贡献。其余读数的对数余项与切向二次型合并，给出闭区间 $0\le t\le1/90$ 上的下界。对称性将它搬到全部中心，得到 `PN4.closed_cap` 的 $(S(zz^*)-V_5)\ln2\ge(14/100)t$。`PN4.closed_cap_equality` 在中心及闭帽边界均适用，等号等价于投影相同。整数内积区间把整个盒子绑定到指定中心的帽内，再由 `PN4.capLeaf_strict` 得到候选族外的严格界。[参考帽估计](PN4/LocalReference.lean) · [全部闭帽](PN4/Caps.lean) · [整盒内积证书](PN4/LocalCapInteger.lean) · [帽叶结论](PN4/CapLeaf.lean)

## 从整数批核验到根

严格盒按批储存在大自然数中，每个盒占一个间距为 128 位的槽。核验器在对应槽中计算真实 30 行的量化振幅、对数网格索引、加权能量及八个方向和。$2^{18}$ 个网格点的权重经有理对数上下界校准；`PN4.CrossLeaf.Full.model_calibration` 连接分段校准与单点权重。`PN4.CrossLeaf.Full.margin_signed_range` 证明真实整数余量绝对值小于 $2^{95}$，因而 96 位符号判断与其整数符号一致。`PN4.CrossLeaf.Full.runBatch_safe` 给出通用逐槽结论，`PN4.CrossLeaf.Full.checkModel_safe` 将实际权重和校准表代入，得到每个解码闭盒的 `BoxSafe`。[对数界](PN4/CertificateLog.lean) · [校准合并](PN4/CrossModelCalibration.lean) · [防溢出界](PN4/CrossLeafFinalBounds.lean) · [逐槽可靠性](PN4/CrossLeafBatchSound.lean) · [实际模型接口](PN4/CrossLeafModelBankSound.lean)

整树粘接把八个闭区间的十六个端点各加 $16384$，每端点占 16 位，合成 256 位键。`PN4.Key.half_key` 证明修改轴端点后，解码的左右子盒恰为原盒在该轴上的闭分裂，两子盒共享中点。严格叶的键与槽内盒对应，域叶和帽叶的键与各自证书的端点对应。深度优先遍历按类别消费三个已证明安全的键列表，检查每个叶键相等，并要求遍历结束时三个列表全空。`PN4.Key.cover` 以叶的可靠性为起点，沿真实分裂归纳到子树根。上层合并再用 `PN4.split_safe` 得到 `BoxSafe Certificate.root`；`PN4.safe_global` 将这一项代入前述归约，导出题面的三项结论。[键与闭分裂](PN4/KeyGeometry.lean) · [严格盒的键](PN4/KeyStrict.lean) · [域和帽的键](PN4/KeyRaw.lean) · [树归纳](PN4/KeyScan.lean) · [根到原题](PN4/Global.lean)

对一个具体批次，驱动向 Lean 内核提交证明项 `Eq.refl true`，要求的类型是实际检查器调用等于 `true`。只有该闭调用经内核归约确实得到 `true`，类型才相合。图域的大块使用同样的检查逐段核验，再按列表连接合并各段证明。普通 Lean 导入产物后逐项检查声明类型和公理。原生驱动以及可供普通 Lean 重放的源文件生成器均在项目内。[严格叶驱动](tools/kernel_frames/KernelFrames.lean) · [图域驱动](tools/kernel_domain/DomainKernel.lean) · [图域合并引理](tools/kernel_domain/DomainKernelJoin.lean)

原件 `PN4_global_independent_review.zip` 的 SHA-256 为 `cd563d60ec2f59e06676feca1873a0b31f2bb3032e3d53af53ad212a50b16028`。重放从中读取证书并生成有限证明。验收须查看最终声明的 `#print axioms`，其传递依赖只允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。分块接受、根覆盖和原题声明各有独立的验收记录。[Windows 重放入口](ReplayFull.ps1) · [实际验收记录](STATUS_ZH.md)
