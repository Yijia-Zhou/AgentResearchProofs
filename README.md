# AgentResearchProofs

Browse two Lean 4 proofs from [AgentResearchTrails](https://agentresearchtrails.org/). Each project keeps its own Lake manifest and its original public source bytes.

| Study | Formal result | Read the proof | Inspect the run |
|---|---|---|---|
| [PBE](pbe/README.md) | A derivative identity for two real-valued checker formulas, including the zero-gradient case | [Two theorems](pbe/lean/PBE.lean#L20-L35) · [Audit](pbe/lean/Audit.lean) | [Windows build](pbe/lean-replay/verify.log) · [Linux instructions](pbe/README.md#build-and-audit) |
| [PN4](pn4/README.md) | Exact entropy minimum for six specified bases in dimension five, all 300 minimizers and strictness for mixed states | [Definitions](pn4/pn4_lean/PN4/Statement.lean#L18-L40) · [Root](pn4/generated-tree/MergedAll.lean#L263-L269) · [Explicit statement](pn4/audit/TopAudit.lean) | [Ten declarations and axioms](pn4/replay-2026-12-14/Declarations.log) · [Root replay](pn4/replay-2026-12-14/RootRecheck.log) |

## Verify a checkout

Run this from the repository root with Python 3.9 or later. No network access or Lean installation is needed.

```sh
python -I scripts/check.py
```

This checks file hashes, toolchain pins, the generated module inventory and archived audit evidence. To compare directly with the three published ZIPs, see [source records and checksums](SOURCES.md).

[Continuous integration](.github/workflows/verify.yml) checks the snapshot on Linux and Windows and builds **PBE** on Linux. Run the workflow manually or include `[check archives]` in the main branch tip commit message to compare the public archives too. **PN4** has a separate [native Windows replay](pn4/README.md#reproduce-the-run) with a [recorded full run](pn4/replay-2026-12-14/REPLAY.md). The PBE interval computation and the PN4 full build are outside the routine CI jobs.

## Cite and reuse

Cite the archived `v1.0.1` editions of [PBE](https://doi.org/10.5281/zenodo.25647934) (Concept DOI [25047151](https://doi.org/10.5281/zenodo.25047151); supersedes `v1.0.0` `25047152`) and [PN4](https://doi.org/10.5281/zenodo.25647860) (Concept DOI [25047013](https://doi.org/10.5281/zenodo.25047013); supersedes `v1.0.0` `25047014`). For specific lines, include the Git commit as well. [Licensing and attribution](LICENSE.md) describe the terms for each part.

AI agents played a leading role in the research, formalization and verification. AI also assisted with this repository's documentation and checks. The [PBE](https://agentresearchtrails.org/pbe/) and [PN4](https://agentresearchtrails.org/pn4/) research trails document the available sessions. The [companion repository](https://github.com/Yijia-Zhou/AgentResearchTrails) maintains the reader and the PN4 proof guide.

中文导读可从 [PBE 推导与验证](pbe/lean/RESULT_ZH.md) 和 [PN4 证明路线](pn4/pn4_lean/PROOF_ZH.md) 开始。两项工程各自固定依赖版本，完整材料和历史记录由 Zenodo 保存。
