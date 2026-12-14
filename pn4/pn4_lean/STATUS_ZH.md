# PN4 运行记录

## 2026-12-04 · 端到端验收通过

原生 Windows 重放在 `[local path]` 从空目录开始。固定的第三方依赖来自 mathlib 缓存，PN4 数学模块、数值见证及整树证明均在本次重放中构建。顶层声明位于 `PN4.Archive.MergedAll`。交付包的 `generated-tree/MergedAll.lean` 为根源码，`audit/final-root.log` 保存其类型和公理输出。

| 任务书环节 | 内核核验结果 |
|---|---|
| 局部引理 | 205 个项目数学模块编译通过。包括穿过零振幅的线段、闭帽的中心和半径端点、纯态归约，以及 300 个候选投影的熵值与互异性。 |
| 检查器可靠性 | 实际权重表经 `PN4.CrossLeaf.Full.calibrated` 校准。`checkModel_safe` 给出严格叶的实数熵界，图域和局部帽有各自的可靠性引理。`PN4.Key.cover` 沿分裂证明闭盒覆盖，`PN4.safe_global` 将根盒结论传至题面。 |
| 具体全证书 | 262,144 个权重及全部 6,584,630 个原始叶通过。严格叶为 5,387,228 个，图域叶为 1,131,134 个，帽叶为 66,268 个。按原件的分裂和端点合并了 12,149 棵子树，全树 821 个模块全部获得成功回执，导出 `PN4.Archive.MergedAll.safe`。 |
| 原题顶层定理 | `global_bound`、`equality_iff`、`equality_count` 均通过。另有 `rank_two_strict` 和具体达到者 `PN4.reference_attains`。根的七项公理输出均为 `[propext, Classical.choice, Quot.sound]`。 |
| 展开题面与独立重核 | 普通 Lean 重新导入根模块，以半正定和迹一为显式假设复核下界、候选向量公式及精确计数。`PN4.FinalAudit` 的三项定理、秩推论及达到者均只使用上述三个标准公理。随后，工具链的 `leanchecker.exe --verbose MergedAll` 重放了根模块，退出码为 0。 |

### 实测时间和内存

| 成功作业 | 墙钟秒数 | 峰值 Windows Job 提交内存（字节） |
|---|---:|---:|
| 数学阶段 `Math` | 2,218.913 | 9,036,242,944 |
| 实际校准表连接 `Link` | 36.367 | 5,133,262,848 |
| 全树合并阶段 `Join` | 7,970.262 | 6,210,760,704 |
| 其中根模块 `MergedAll` | 10.105 | 6,157,930,496 |
| 展开题面的 `TopAudit` | 4.977 | 6,079,741,952 |
| 工具链重核根模块 `RootRecheck` | 24.437 | 6,029,692,928 |

从最终目录建立到根对象完成独立重核约 7 小时 26 分，含阶段间隔和续跑。各行计时对应具体命令，根模块编译已计入 `Join`。严格叶以 2,631 个模块保存，末块含 988 个叶。图域的 553 块中，前 77 块采用原版驱动，其余 476 块采用分段证明后合并的驱动。两版均由 Lean 内核检查数据及证明，所用源码版本随包保存。数值作业采用 3 GiB 限额的范围为严格叶和图域驱动及其导入审计。

原件 SHA-256 为 `cd563d60ec2f59e06676feca1873a0b31f2bb3032e3d53af53ad212a50b16028`。最终 `MergedAll.olean` 的 SHA-256 为 `7f84a6b9a9b116294ace3898e226117ec8dfc583b10c3619c49a31d7cd0d1abe`。交付包的 `OVERVIEW.json` 汇集原件及源码摘要、分块数量、构建命令和计量。逐模块凭据在 `audit/tree-receipts.jsonl`、`audit/numerical-receipts.jsonl`，两次独立检查在 `audit/TopAudit.log`、`audit/RootRecheck.log`。[从干净目录重放](README_ZH.md) · [数学证明路线](PROOF_ZH.md)

## 开发阶段的历史记录

<details>
<summary>展开早期分块、性能试验和当时的待证项</summary>

以下记录依照检查当时的源码和分块方案撰写。最终批次数、模块名称和完成状态见上表。

## 2026-12-04 · CLI 续跑

原生 Windows 单进程已完成对数表第 098–127 块。清单现为 128/128 块、262,144/262,144 项。全表声明 `PN4.LogGrid.lookup_calibrated` 和权重表严格叶引理 `PN4.LogGrid.strict_from_table` 都已通过 `#print axioms`，输出为 `[propext, Classical.choice, Quot.sound]`。回执在 `../pn4_log_replay/receipt.json` 和 `../pn4_log_replay/logs/LogGridTable.log`。

混合子树的父节点 `PN4.Archive.Merge11181273.safe` 已编译通过，公理为上述三项。它把 7 个严格叶、43 个图域叶和 22 个帽叶合并为一个原树闭盒。成功运行耗时 3.337 秒，进程峰值提交内存 5,042,987,008 字节，见 `certificates/mixed/receipts/Merge11181273-fixed.json`。父盒作为 split_safe 的显式参数，避免在类型推断时展开 BoxSafe。

已从固定 SHA-256 的双层 ZIP 生成顺序严格叶索引 `../pn4_strict_bank/strict-index.bin`，共 5,387,228 条、193,940,208 字节，SHA-256 为 `f8b141dd6e6699bacb73a842d9cdb37e21a3748a600b27ae92be6817140b7776`。前 64 条端点逐项对上既有 Lean 样本。索引是见证生成输入，覆盖结论依赖每批的内核接受证明及其与对应分裂端点的拼接。

标量严格叶批次 `StrictGrid00000`、`StrictGrid00001` 已通过，对应前 128 个严格叶；两次运行耗时 16.180、15.917 秒。在第二种实现中，一个自然数以每 128 位一个槽保存不同盒的同一坐标。原树前 512 个严格叶的 `PN4.CrossLeaf.Archive.CrossStrict0000000.numeric` 已通过，耗时 7.562 秒，峰值提交内存 2,351,378,432 字节。数值回执见 `../pn4_cross_pilot`。从整数结果到每槽 `BoxSafe` 的组合证明仍在构建。

新权重函数按 16 个区间计算三次多项式。已通过 `WordCode.weightWord_pack` 的逐槽等式和 `WordCode.kernelBlock` 的校准转移。第 1 至 512 项已经实际计算并通过有理对数界校验，回执在 `../pn4_cross_calibration`。外部 C++ 使用三次权重重算了全部 5,387,228 个严格叶，最小分子为 359009471718772703232，分母为 56668397794435742564352，出现在原偏移 3968636。此预检记录在 `../pn4_cubic_preflight/result.json`。

数学补充 `PN4.lower_pure_of_rank_ge_two` 和 `PN4.reference_attains` 已经编译。前者为每个秩至少为二的密度矩阵找到比它熵低的纯态，后者给出一个达到 V5 的具体投影。断言每个秩至少为二的态的熵都严格大于 V5，还需全局下界。

图域有限数据的 553/553 块已全部核验，覆盖 1,131,134 条记录。对应回执的模块耗时合计 6,639.585 秒，单模块峰值工作集最高为 2,957,565,952 字节。物理判据可靠性 `fast_packed_excludes` 也已在图域目录再次编译。修复新旧模块格式的导入冲突后，35 组已汇总为 `PN4.Certificate.Domain.Archive.excludes`（三个标准公理）和 `count`（仅 `propext`）。最终模块耗时 3.853 秒，峰值提交内存 7,916,589,056 字节。见 `../pn4_domain_run/receipts/AllDomain.log`。

独立严格叶和图域批次已通过原树偏移 4、11 处的分裂端点核对。较大者 `PN4.BankArchive.Node4.safe` 涵盖 47 个严格叶和 50 个图域叶，耗时 3.504 秒，峰值提交内存 5,094,080,512 字节，公理为三个标准公理。回执位于 `certificates/bank-order-check/receipts`。

`../pn4_clean_full_source` 的数学部分已完成全部 144 个模块的原生构建和 60 条声明的公理审计。续跑核对并复用该干净目录先前的 110 个模块，补建 34 个，耗时 1,056.105 秒，峰值 Job 提交内存 8,995,762,176 字节。公理审计耗时 10.319 秒，峰值 Job 提交内存 6,347,161,600 字节。`receipts/audit.log` 第 229、232 行分别列出 `safe_global`、`checked_global` 的三个标准公理。两条引理的根盒前提仍需由有限证书填入。

最终重放目录 `../pn4_final_replay` 从空目录建立。原 ZIP 在此重新生成了 5,387,228 个严格叶的顺序索引。11 个纯算术模块从源码构建，第一个 2,048 叶计算组通过内核。每帧 256 叶，每组 8 帧，在单个 Lean 进程内使用 4 个线程，实测 9.843 秒、峰值提交内存 1,267,519,488 字节。组内八条证明的公理输出保存在 `perf-async/CrossFrames0000000.log`。直接三次权重函数的逐槽计算定理 `PN4.CrossLeaf.Full.modelWeight_pack` 和分块校准引理 `model_kernelBlock` 已通过内核。预算和耗时按已测分块记录；全树仍以最终模块的成功回执验收。

`PN4.CrossLeaf.Full.runBatch_safe` 的完整证明现已通过。它把批量检查的布尔接受和对数校准接回每个解码闭盒的物理结论。前 8,192 个严格叶及前 32,768 项权重的分块计算均有成功回执，后者已合并成经内核审计的连续区间。紧密保存 16 位坐标的算术模块随后也从源码构建，首组 2,048 叶通过。该组源文件从 1,113,811 降至 145,790 字节，生成的 `.olean` 为 459,248 字节。

最终根证明的源文件已经从原始分裂树生成。`../pn4_final_replay/tree/witness-layout.json` 记录 12,149 个子树、1,519 个子树组和含父节点在内的 1,960 个 Lean 模块。按源码核对，严格叶、图域叶和帽叶的全部区段连续，引用覆盖 2,631 个严格叶模块、553 个图域模块及 65 个帽模块。各模块和最终根的实际内核接受仍以其编译回执为准。

生产用三次权重已完成 128/128 块，共 262,144 项，分块耗时合计 1,976.479 秒、单块最大提交内存 2,511,155,200 字节。`../pn4_final_replay/weights/CrossModelTable.log` 记录了全区间 `PN4.CrossLeaf.Full.calibrated` 的三个标准公理。实际批判据的可靠性 `PN4.CrossLeaf.Full.checkModel_safe` 也仅依赖这三个公理。此版本已将原偏移 11 的六个严格叶和六个域叶，以及偏移 72,496 的严格、域、帽各一叶分别接到真实父盒，见 `../pn4_final_replay/pilot/receipts`。

第一生产树组的八个子树定理均已通过，覆盖 3,753 个严格叶和 2,140 个域叶。`tree/receipts/BankGroup000000.json` 记录 30.342 秒和 5,688,422,400 字节峰值提交内存。相同的数学定义显式标为 `noncomputable` 后，复验用时 30.461 秒，对象由 3,943,536 字节减至 325,376 字节。此改动省去了证明数据的机器码。

严格银行的生产驱动为每帧构造普通的坐标定义和闭证明项 `Eq.refl true`。Lean 的 `Environment.addDeclCore` 逐一检查其类型，运行时明确使用 `doCheck := true`。每个波次还由普通 `lean.exe` 导入所有对象，逐条核对定理类型与公理。在原严格序号 [32768,40960) 的实测中，四个独立内核环境在同一进程里核验 8,192 盒，用时 12.750 秒，峰值提交内存 2,392,223,744 字节；普通导入审计另用 0.728 秒。独立抽样又经工具链附带的 `leanchecker.exe` 核验实际证明项，错误半径的闭证书被内核拒绝。全部分块仍保留可直接交给普通 Lean 编译的 `.lean` 源文件。

最终采用 256 位整数键核对闭端点。`PN4.Key.half_key` 和 `PN4.Key.cover` 已通过。生产目录 `../pn4_final_replay/tree-key-g32` 含 380 个键核验组和 441 个父模块，根为 `MergedAll`。首三组涵盖 39,002 个严格叶、15,201 个图域叶及 275 个帽叶，三组和相应两个父节点均已通过，详见 `sample-first-three-run.json`。本次用时 54.208 秒、峰值提交内存 5,278,642,176 字节。

干净重放的第 77 个域块整块计算时触及 3 GiB 的提交内存上限。改为每 128 条记录出具一项内核检查，再用 `PN4.DomainInt.appendVerified` 合并后，原 2,048 条记录用时 14.561 秒，峰值 1,047,883,776 字节。正式 `DomainBlock00077` 另经普通导入、公理审计及官方 `leanchecker.exe` 重核。否决测试在第 129 条放置错误记录，内核拒绝第二项子证明。先前 0 至 76 块保留原生驱动和独立验算记录。

最终目录 `../pn4_final_replay/domain` 的 553 个对象现已全部完成，精确覆盖 1,131,134 条记录。整套对象共 199,824,120 字节。续跑命令、时间与内存在 `../pn4_final_replay/receipts/DomainData-v2.json` 中，墙钟 875.145 秒，峰值 Job 提交 1,744,867,328 字节。此计时为保留早先成功块后的实际续跑。完成后已从原 ZIP 再次核对全部数据源，同时校验对应的 `.olean`、驱动源码、整数核与导入审计。

最终数学工程 `../pn4_final_replay/lean-project` 从只有冻结源码的目录构建，依赖库由 `lake-manifest.json` 锁定。数学阶段完成前 204 个模块，用时 2,218.913 秒，峰值 Job 提交内存 9,036,242,944 字节；其中原数学入口的 60 条公理审计全部通过。链接实际校准表后共 205 个项目模块。`../pn4_final_replay/receipts/Math.json`、`Domain.json` 和 `Link.json` 保存了三阶段的原生命令与实测值。最终工程中的 `checkModel_safe`、`runBatch_safe` 和域排除定理均只依赖三个标准公理。

## 2026-12-02 · 暂停时的历史断点

用户因内存紧张要求在当前节点暂停。全部本任务 Lean 和 Lake 进程已退出。切到 CLI 后从 `[local path]` 接续，保留同一工作区和已有回执。

### 12 月 2 日的验收状态

| 层级 | 暂停时的结果 |
| --- | --- |
| 局部数学引理 | 已通过。包括原始测量图上的 `chart_taylor`，全部候选中心的 `closed_cap` 和 `closed_cap_equality`，中心及半径 1/90 的闭端点都在定理内 |
| 检查器可靠性 | 已通过。`verifyBox_sound` 从实际判据的布尔值推出实闭盒结论。`checked_global` 从根树接受推出 `GlobalBound ∧ EqualityClassification ∧ EqualityCount` |
| 具体全证书 | 未通过全量核验。分裂骨架和标签计数、全部帽盒、图域盒和严格叶的分批证明处于不同进度，见下表 |
| 原题顶层定理 | 尚未得到无条件的全局下界、等号反向分类及全体等号矩阵计数。已无条件证明候选集合恰有 300 个矩阵、全部合法且熵恰为 V5 |

具体剩余的根命题是 `PN4.BoxSafe PN4.Certificate.root`。已有 `PN4.safe_global` 将它转换成原题三项结论。统一 ProofTree 路线也可提交一个闭项 `t` 并核验 `PN4.verifyBox PN4.Certificate.root t = true`。将生成的分块作为已证叶盒合并时，仍需在内核内将每一块的实际端点和对应父节点接起来。

### 12 月 2 日的分块清单

| 工作 | 已有核验记录 | 恢复位置 |
| --- | --- | --- |
| 66,268 个帽盒 | 65/65 块从新目录通过。`Local.CapBoxData.cap_strict` 已由全部已编码帽盒的几何界推出严格熵界，允许的三个标准公理 | `[local path]`。有限数据干净重放 397.687 秒，Job 峰值提交 6,885,613,568 字节 |
| 1,131,134 个图域叶 | 334/553 批，连续核验第 0–333 批共 684,032 叶。逐批回执已写盘 | `[local path]`。第 334 批起尚余 447,102 叶，全部域叶的汇总证明待编译 |
| 262,144 项对数表 | 98/128 块，连续核验第 000–097 块共 200,704 项 | `[local path]`。先完成 098–127，再编译全表的 `lookup_calibrated` |
| 5,387,228 个严格叶 | 原树前 64 个严格叶的整数判定已过。最弱叶 3,968,636 已证明整个闭盒 F≥1/200，并已推出严格熵界。偏移 11 的真实十二叶子树已经完成语义证明 | 顺序严格叶批次下一字节偏移 282。有限权重表接受、表校准和整个节点覆盖均需组合。64 叶的 Std 显式权重核耗时 21.934 秒，峰值工作集 2,771,263,488 字节。共享表端点方案生成 .olean 的 64 叶样本用时 71.709 秒，峰值提交 3,480,334,336 字节 |
| 原树和跨块合并 | 四位重编码的 46 层和各层统计已由内核核对，生成器逆变换逐字节比对原树。统一检查器对第 2 块给出实际 BoxSafe。原偏移 11,181,273 下两个子块 140366 和 140367 均已获得 BoxSafe | `certificates/mixed/receipts`。这两个子块合计 7 个严格、43 个域、22 个帽叶。父模块 Merge11181273 尚无成功回执 |
| 干净构建 | `[local path]` 的第一阶段已完整重放并检查 38 条声明，构建 131.212 秒，公理审计 5.604 秒。主工作项目之后已通过 `PN4.checked_global` | 增补模块后的 `[local path]` 原生重放已写下 110 条成功模块回执，本次暂停时尚未跑完 `Audit.lean`。保留 `receipts/modules.jsonl`。当前 `Replay.ps1` 默认从全新目录重放 |

外部算术预检实际遍历 13,169,004 个显式记录。所有 5,387,228 个严格叶均通过新整数分子的测试，最小分子为 359209440120260788224，公分母为 56668397794435742564352，偏移仍为 3,968,636。运行用时 57.368 秒。该 C++ 输出用于核对见证和查找失败输入，未作为 Lean 的公理或全树接受证明。回执在 `certificates/strict-preflight.json`。

### 12 月 2 日使用的原生 PowerShell 命令

一次只运行一个作业。以下命令在原生 PowerShell 中使用。

先完成剩余对数表。它会核对源文件和成功回执，跳过已通过的 98 块。

```powershell
Set-Location '[local path]'
$py = '[local path]'
$lean = Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/lean.exe'
& $py 'pn4_lean/tools/cap_clean.py' '[local path]' --lean $lean --kind log --jobs 1 --resume
& './pn4_lean/tools/log_grid_link.ps1' -GridRun 'pn4_log_replay'
```

图域批次按成功回执恢复。并发设为 1。

```powershell
Set-Location '[local path]'
./tools/cert_domain_replay.ps1 -Destination '[local path]' -Workers 1 -Resume
```

对数表及其适配模块已经编译后，生成下一批实际严格叶。

```powershell
Set-Location '[local path]'
$py = '[local path]'
$zip = '../pn4_global_review/PN4_global_independent_review.zip'
& $py tools/strict_batch.py $zip certificates/strict-next.lean --grid --start 282 --count 64
& ./tools/local-lake.ps1 env lean -j 1 -o certificates/strict-next.olean certificates/strict-next.lean
```

混合子树已完成两个子证明，可先做一次小规模父节点拼接。

```powershell
Set-Location '[local path]'
$m = (Resolve-Path 'certificates/mixed').Path
$env:LEAN_PATH = $m
& ./tools/local-lake.ps1 env lean -j 1 "--root=$m" -o "$m/Merge11181273.olean" "$m/Merge11181273.lean"
```

在这一早期检查点，尚待取得成功的根证明及其 `#print axioms`。主源码和生成器在本目录，原始 ZIP 保留于 `../pn4_global_review/PN4_global_independent_review.zip`。

</details>
