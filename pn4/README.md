# PN4 · The exact entropy minimum in dimension five

For the six bases specified in [Open Quantum Problems PN4](https://openquantumproblems.com/np/PN4), the sum of the six Shannon entropies in bits obeys

$$
S(\rho)\geq V_5=6+5h_2\left(\frac{5+\sqrt 5}{10}\right).
$$

Exactly 300 distinct pure-state projectors attain the bound. Every density matrix of rank at least two gives strict inequality. The theorem uses the six specified bases. Classification of arbitrary complete sets up to equivalence lies outside its scope.

## Read the formal statement

| Question | Source |
|---|---|
| Which bases, states, entropy and minimizers? | [Statement.lean](pn4_lean/PN4/Statement.lean#L18-L40) |
| What are the hypotheses with definitions expanded? | [TopAudit.lean](audit/TopAudit.lean) · [Lean output](replay-2026-12-14/TopAudit.log) |
| How does a safe root imply the result? | [Global.lean](pn4_lean/PN4/Global.lean#L7-L12) · [Checker.lean](pn4_lean/PN4/Checker.lean) |
| Where is the actual root discharged? | [MergedAll.lean](generated-tree/MergedAll.lean#L261-L269) · [821 modules in dependency order](generated-tree/MergedAll-order.json) |
| Where are attainability and rank handled? | [Rank.lean](pn4_lean/PN4/Rank.lean) |
| Which axioms did Lean report? | [Audit queries](replay-2026-12-14/Declarations.lean) · [Ten types and axiom lists](replay-2026-12-14/Declarations.log) |

In `PN4.Archive.MergedAll`, `original` combines the lower bound, equality classification and count. The projections are `global_bound`, `equality_iff` and `equality_count`. The result `rank_two_strict` follows from the bound and the rank reduction.

[English proof](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/PROOF.md) · [Declaration map](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/FORMALIZATION.md) · [中文证明导读](pn4_lean/PROOF_ZH.md) · [Archive errata](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/ERRATA.md)

## Reproduce the run

1. Download the [Zenodo v1.0.1 materials ZIP](https://zenodo.org/records/25647860/files/agentresearchtrails-pn4-materials-2026-12-09.zip?download=1) (byte-identical to the historical `v1.0.0` `25047014` materials archive). From the repository root, give the path of that ZIP to the following command.

```sh
python -I scripts/check.py --pn4 agentresearchtrails-pn4-materials-2026-12-09.zip --prepare-pn4
```

2. The command compares all 1,192 Lean files and the accompanying project inputs with the deposit. It places the verified review ZIP under `pn4/pn4_global_review/`. This local input stays out of Git.
3. In native Windows PowerShell 7, enter `pn4`. Treat this directory as the extracted root in [step 3 of the Windows guide](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/REPRODUCE.md#3-full-native-windows-replay). Use explicit Python, dependency cache and toolchain paths. Run [ReplayFull.ps1](pn4_lean/ReplayFull.ps1) with `-Stage Full`, then [VerifyRoot.ps1](pn4_lean/VerifyRoot.ps1). The assembly of generated certificates requires these additional steps beyond a plain `lake build`.

The [14 December 2026 run](replay-2026-12-14/REPLAY.md) used the deposited ZIP and took about 6 h 15 min. Its full build covered 6,584,630 leaves. [Stock leanchecker](replay-2026-12-14/RootRecheck.log) independently replayed the root module against the freshly built imports. [Receipts and timings](replay-2026-12-14/summary.json) record both stages. The separate [Python structural check](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/REPRODUCE.md#2-recompute-structural-evidence) reconstructs the tree without evaluating the leaf inequalities.

## Research background

The initial sessions drew on the 27 November ququart note from Jean-Philippe Bruneton and collaborators, including its two-component theorem, Proposition 6 and the 10.2205-bit certificate. The final Lean derivation assumes none of those results. The [provenance note](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/README.md#provenance-and-scope) gives the chronology and links to the separate Open Quantum Problems proof. We make no priority claim.

[Research sessions](https://agentresearchtrails.org/pn4/) cover the available work. A separate cloud session outside these logs generated the global certificate.

[Back to the index](../README.md)
