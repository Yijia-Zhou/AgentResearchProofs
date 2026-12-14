# PN4 · Lean 4 原生 Windows 形式化

PN4 全局下界、等号分类和精确计数已经从干净目录在原生 Windows 上经 Lean 内核重放。每个半正定且迹为一的矩阵都有 $S(\rho)\ge V_5$，取等当且仅当它属于题面给出的投影族，恰有 300 个不同的取等矩阵。最终声明位于 `PN4.Archive.MergedAll`，其公理输出为 `[propext, Classical.choice, Quot.sound]`。[Lean 题面](PN4/Statement.lean) · [实际验收记录](STATUS_ZH.md)

首次审阅可沿证明说明中的声明名称，从密度矩阵与测量公式追到每一类闭盒及根定理。[证明审阅说明](PROOF_ZH.md)

重放从原始双层 ZIP 解出证书，从头生成数值证明、沿原树拼接闭盒并核验 `MergedAll`。整树有 5,387,228 个严格叶、1,131,134 个图域叶、66,268 个局部帽叶，共 6,584,630 个。严格叶每 256 盒一帧，8 帧编入一个模块。对数表每块 2,048 个权重。

生产默认使用本机工具链编译的小驱动，将整数定义与闭证明项提交给 Lean 内核。一个进程处理一批，严格叶默认四路，图域叶默认两路，每批另经普通 Lean 导入并检查。两类驱动的默认 Windows Job 提交内存上限为 3 GiB。数学编译和整树合并的内存用量另有实测记录。严格叶和图域叶也可分别用 `-StrictEngine Lean`、`-DomainEngine Lean` 直接编译生成的普通源码。

## 环境和重放

本机使用 Windows 原生 PowerShell 7.6.10、Lean 4.37.0-rc1 和 mathlib 提交 `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`。依赖缓存需要包含锁文件所列的 Git 提交及对应工具链编译的 mathlib 对象。重放用 Git 核对提交，用 Python 3.9.13 和 pywin32 驱动构建并记录 Windows Job Object 的时间与内存。如安装位置不同，可指定 `-ToolchainBin` 和 `-Python`。[工具链](lean-toolchain) · [依赖锁文件](lake-manifest.json)

从解压后的根目录运行以下命令。先把 `$packages` 指向本机第三方 Lake 缓存，选用此前不存在的输出目录。

```powershell
$packages = '[local path]'
.\pn4_lean\ReplayFull.ps1 -Stage Full -Destination '.\pn4-new-run' -Archive '.\pn4_global_review\PN4_global_independent_review.zip' -DependencyCache $packages
.\pn4_lean\VerifyRoot.ps1 -Destination '.\pn4-new-run' -DependencyCache $packages
```

若完整构建中断，可在第一条脚本命令末尾加上 `-Resume`，对同一输出目录续跑。脚本核对原件、固定依赖和分块回执，再编译缺少的模块。数学源码和逐模块计量位于输出目录的 `lean-project`，默认分组的整树源码和回执位于 `tree-key-g32`。根的类型、公理和计量分别见 `tree-key-g32/receipts/MergedAll.log` 和 `MergedAll.json`。第二条命令将半正定、迹一和候选向量公式展开后用普通 Lean 重新导入，并调用工具链自带的 `leanchecker.exe --verbose MergedAll` 重核根模块。输出为 `receipts/TopAudit.log` 与 `receipts/RootRecheck.log` 及相应的计量 JSON。

## 可审阅的证明链

| 模块 | 经过内核检查的内容 |
| --- | --- |
| `Statement` | PSD 和迹一，六组列向量，Born 概率，bit 熵，候选投影族，三个原题命题 |
| `EqualityFamily` | 300 个不同候选投影的合法性及精确熵值。四元分圆整数运算与复数求值相容，9000 个带标签读数得到核验 |
| `Moments`、`Frame`、`Tomography`、`Mixed` | 四阶字符和、两个测量矩、密度矩阵重建、严格凹性、谱分解以及纯态归约 |
| `Local`、`Chart`、`WeightedTaylor` | 零振幅处的一阶可微性、穿过有限零点的闭线段二阶界，从真实测量向量推出曲率常数 13 及整数权重近似需要的方向误差 |
| `LocalCap`、`LocalStationary`、`LocalMatrix`、`LocalReference`、`Caps` | 中心切向平稳性、对数余项估计及实二次型下界，到全部 300 个中心的闭帽定理，含中心和半径端点 |
| `ChartReduction`、`CertificateEligible` | 最小测量项、最大枢轴、相位和共轭的选取，量化八维闭根的代表，实际测量定义下的图域条件 |
| `CertificateAnalytic`、`AnalyticLeaf` | 以经认证的分段下界处理所有概率至少为 1/49 的分支，并处理实际偏移 391 的整盒 |
| `EqualityChecker`、`CertificateDomain`、`LocalCapInteger` | 严格叶、五种图域或解析排除、绑定候选编号的帽叶判据 |
| `Checker`、`Global` | 实数闭分裂的逐盒合并，从整数树接受到原题三个结论的统一可靠性证明 |

## 主要声明

生成的 `MergedAll.lean` 将整树归纳得到的 `safe : BoxSafe Certificate.root` 实例化到题面。以下写法使用 `PN4` 中的定义，最后一项是秩推论。

```lean
global_bound (ρ : Mat) (hρ : IsDensity ρ) : V5 ≤ S ρ
equality_iff (ρ : Mat) (hρ : IsDensity ρ) : S ρ = V5 ↔ ρ ∈ family
equality_count : Set.ncard {ρ : Mat | IsDensity ρ ∧ S ρ = V5} = 300
rank_two_strict (ρ : Mat) (hρ : IsDensity ρ) (hr : 2 ≤ ρ.rank) : V5 < S ρ
```

沿依赖往回检查，可用下列声明定位候选族的计数、熵值和根盒到题面的推理。

```lean
PN4.Equality.family_card : PN4.family.ncard = 300
PN4.Equality.all_family_attain {ρ : PN4.Mat} :
  ρ ∈ PN4.family → PN4.IsDensity ρ ∧ PN4.S ρ = PN4.V5
PN4.checked_global (t : PN4.ProofTree) :
  PN4.verifyBox PN4.Certificate.root t = true →
    PN4.GlobalBound ∧ PN4.EqualityClassification ∧ PN4.EqualityCount
PN4.safe_global :
  PN4.BoxSafe PN4.Certificate.root →
    PN4.GlobalBound ∧ PN4.EqualityClassification ∧ PN4.EqualityCount
```

其中 `PN4.reference_attains` 给出 `projector (candidate none 0 1 0)` 的合法性和熵值。它是 $(e_0-e_1)/\sqrt 2$ 的投影。`Audit.lean` 列出的类型和传递公理均可在回执中逐项查阅。压缩、生成权重、选择分块和整数见证在 Lean 外运行，内核检查这些见证所生成的证明项。

## 查阅原树和样例的实际开销

整树深度优先遍历共 13,169,004 字节，前八层的 256 个子根隐式给出。生产重放分成 12,149 棵至多 1,024 叶的子树，生成 380 个子树组和 441 个父模块。输出目录中，`tree-key-g32/BankGroup000000.lean` 给出第一组的叶键、分裂形状和安全性证明；`tree-key-g32/MergedAll-order.json` 给出全树的编译次序。

在最终的干净数学环境下，首次独立计量的三个子树组及两个父模块覆盖 39,002 个严格叶、15,201 个图域叶和 275 个帽叶。五个模块串行编译耗时 54.798 秒，峰值 Job 提交内存为 5,277,118,464 字节。单个模块的完整命令、对象哈希、时间和内存可在输出目录的 `tree-key-g32/receipts` 中查阅。

