# PBE · A radial derivative identity

For the unpolarized, untruncated PBE correlation functional, hold the reduced gradient $s$ fixed and form

$$
Q_s(r)=r\,\partial_r^2 F_c(r,s)+2\,\partial_r F_c(r,s).
$$

For every $r>0$ and $s\geq 0$, [`qSpec_eq_checkers`](lean/PBE.lean#L20-L23) identifies this expression with both real-valued formulas transcribed from the C++ and C verifiers. [`qSpec_zero`](lean/PBE.lean#L29-L35) gives the expansion on the entire zero-gradient axis. Claims about positivity on the bounded rectangle rely on the separate interval certificates in the [PBE deposit](https://doi.org/10.5281/zenodo.25047152). The formalization covers the real identities. Execution and rounding of compiled checkers require separate review.

## Read the eight library modules

1. [Base](lean/PBE/Base.lean) and [Terms](lean/PBE/Terms.lean) introduce the quantities and auxiliary terms. [Spec](lean/PBE/Spec.lean) relates the original expression to a stable formula.
2. [Radial](lean/PBE/Radial.lean) converts derivatives in log radius. [PW](lean/PBE/PW.lean) and [Gradient](lean/PBE/Gradient.lean) supply the derivative identities.
3. [Checkers](lean/PBE/Checkers.lean) connects the two verifier formulas. [PBE](lean/PBE.lean) assembles the result.

[Source map](lean/SOURCE_MAP.md) · [中文结项报告](lean/RESULT_ZH.md) · [Windows output](lean/verify.log) · [Second Windows build](lean-replay/verify.log) · [Research sessions](https://agentresearchtrails.org/pbe/)

## Build and audit

Install the toolchain specified by [lean-toolchain](lean/lean-toolchain). From the repository root, on Linux with Bash, Python 3.9+, Git and the pinned Lean and Lake on PATH, run

```sh
bash scripts/build-pbe.sh
```

The script fetches the relevant mathlib cache, runs the library build, then checks both axiom reports. In a fresh checkout the optional `python3 -I scripts/fetch-pbe.py` step used by CI shallow-fetches the nine locked dependencies before the build. Skip that step if the packages directory is populated.

For a direct Lake build from the repository root, including on Windows with elan, run

```sh
cd pbe/lean
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](lean/Audit.lean) prints both types and the expected dependencies `[propext, Classical.choice, Quot.sound]`. [Smoke.lean](lean/Smoke.lean) is an auxiliary import check. The historical `verify.ps1` writes machine-specific information to `verify.log`. Use a disposable copy for that wrapper to preserve the archived log and keep local paths private.

[Back to the index](../README.md)
