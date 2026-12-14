# PN4 public archive replay on native Windows x64

**The mathematical replay passed.** Both the Full build and the subsequent root check completed successfully.

The exact [Zenodo v1.0.0 materials](https://doi.org/10.5281/zenodo.25047014) supplied the PN4 sources, certificates, audit source and original scripts. The 91,474,024-byte archive has SHA-256 `7c456df7d95bd5e758fdcbbc487186da82884ca29b8a03cd8a2630cecc10c4d5`. The AgentResearchTrails supplement at commit 0267a233b8fd05c1843e957c9fdb5d1522fa71c7 reproduced every field of the structural receipt. Both review copies were byte-identical. All 1,276 manifest entries were checked before and after the run.

## Execution

One fresh destination was used. The controller supplied explicit Python, toolchain, archive and cache paths. It invoked the original `ReplayFull.ps1 -Stage Full` and then `VerifyRoot.ps1` in separate PowerShell processes. Both exited 0. No resume, source patch, range restriction or prior PN4 object or receipt was used. A controller preflight needed the Python DLL directory restored to the process search path before the destination was created.

The environment used PowerShell 7.6.11, Python 3.9.13, pywin32 302 and Lean 4.37.0-rc1. A private copy of nine third-party packages matched the lockfile and had clean tracked files. Object headers matched the Lean commit. This run trusts those dependencies and the toolchain. Full took 22,470.006 seconds and VerifyRoot took 29.383 seconds. The elapsed interval was 22,499.517 seconds. Peak Windows Job commit was 9,053,700,096 bytes.

## Evidence from this run

The build checked 12 arithmetic modules and 205 project modules. The project audit reported 60 declarations. Recomputed intervals and the public verification routines confirmed all 262,144 weights in 128 batches, 5,387,228 strict leaves in 2,631 batches and 1,131,134 domain exclusions in 553 batches. Another 66,268 cap leaves were checked in the tree. The total was 6,584,630 leaves.

The 380 groups and 441 join modules yielded 821 unique completion records. All object hashes, transitive input signatures and compilation exits were checked. The new sources matched the public tree byte for byte. Traversal mapped all 12,149 subtrees to the 13,169,004 certificate bytes.

The standalone `leanchecker --verbose MergedAll` replayed the root against its imports. The fresh Full build supplies the evidence for prerequisites. The recomputed root object hash agrees with the completion record and both audits. The root source SHA-256 is `7051735e4e8c064fecd8a31a85feb9cf8ec11c59d3711b4f5ad6e53362d55abe`. The root object SHA-256 is `7f84a6b9a9b116294ace3898e226117ec8dfc583b10c3619c49a31d7cd0d1abe`.

Read MergedAll.log and TopAudit.log for the original output. The latter expands positivity, trace one and the projector formula for the specified six bases in dimension five. It gives the global lower bound, equality in both directions and exactly 300 distinct minimizing matrices. Declarations.lean imported the new TopAudit to print all ten types together, including safe and original. All ten axiom lists contained exactly propext, Classical.choice and Quot.sound.

The lexical scan covered 1,192 public Lean files, 4,945 replay files and one supplemental Lean file. It excluded third-party dependencies and distinguished axiom reporting commands from declarations. There were no suspect token matches. Review of the logs found 213 linter or deprecation warnings and no unresolved errors or panics.

## Scope and redaction

Only selected audit outputs, small receipts, stage exit codes and the supplemental check are included. In three measurement JSON files the command and working directory use `<LEAN_BIN>` and `<REPLAY>`, normalized separators and new JSON formatting. Mathematical output and axiom reports retain their original bytes. The evidence table in summary.json records both original and candidate SHA-256 values. SHA256SUMS.txt covers all other candidate files. ZIP timestamps and attributes are fixed. The complete local build, caches and historical logs are excluded.

## Source and attribution

Zhou, Y. (2026). [PN4 Five-Dimensional MUB Shannon Entropy Minimum (Proof)](https://doi.org/10.5281/zenodo.25047014), AgentResearchTrails v1.0.0, Zenodo. The DOI record gives the full creator credit and the terms for the source materials.

`TopAudit.lean` is an unchanged copy of `audit/TopAudit.lean` from the Lean archive in that dataset. It is reproduced here under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), including the license's disclaimer of warranties. The source record also offers an MIT option for the study's own verification scripts and Lean code.

`Declarations.lean` was generated for this replay to query the ten declarations. The logs, timings and receipts come from the Windows run described above. The three measurement files have the path substitutions described above. No Lean binaries, dependency sources or session logs are included.

The [PN4 problem](https://openquantumproblems.com/np/PN4) is from *Open Problems in Quantum Mechanics for AI Agents* by J.-P. Bruneton and contributors.
