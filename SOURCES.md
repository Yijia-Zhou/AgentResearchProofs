# Source records and checksums

This is a curated source snapshot. The original ZIPs remain the archival references. A checkout contains the Lean projects and selected verification evidence, excluding local build products, dependency checkouts, session exports and unrelated scientific data.

## Compare with the published archives (`v1.0.1`)

Use the two `v1.0.1` Zenodo materials archives and the original Windows replay evidence from the pinned GitHub commit. The two Zenodo links will become active when the records are published at P2-D. Save them outside the checkout as `pbe.zip`, `pn4.zip` and `replay.zip`, respectively.

| Download | Bytes | SHA-256 |
|---|---:|---|
| [PBE materials (`v1.0.1`, Zenodo `25647934`)](https://zenodo.org/records/25647934/files/agentresearchtrails-pbe-materials-v1.0.1.zip?download=1) | 424,360,122 | `8f8c0cd1c80350471e1377b1f4e4e41bf55ba1fb75967d8899cfc16046f8879e` |
| [PN4 materials (`v1.0.1`, Zenodo `25647860`)](https://zenodo.org/records/25647860/files/agentresearchtrails-pn4-materials-2026-12-09.zip?download=1) | 91,474,024 | `7c456df7d95bd5e758fdcbbc487186da82884ca29b8a03cd8a2630cecc10c4d5` |
| [Windows replay evidence](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/windows-replay-2026-12-14/PN4-Windows-replay-2026-12-14.zip) | 12,385 | `4760638fecec764218f7f36b1f0685bb404b54273bdb2cfcb1ca5e9182836ab8` |

From the repository root, use any combination of the three flags. The PBE check temporarily joins the five volumes on disk. Pass `--pbe-version v1.0.1` when verifying `v1.0.1` PBE materials (plain `--pbe ZIP` continues to default to the historical `v1.0.0` pair of hashes so cross-version drift is rejected).

```sh
python -I scripts/check.py --pbe ../pbe.zip --pbe-version v1.0.1 --pn4 ../pn4.zip --replay ../replay.zip
```

The checker reads [SHA256SUMS](SHA256SUMS) as a fixed snapshot of 1,295 files from the three archives and one accompanying license notice. The default offline check detects drift relative to that file. Archive comparison also verifies the hashes above and compares the selected members with the snapshot. [Git attributes](.gitattributes) preserve CRLF, LF and mixed line endings in the snapshot.

## PBE `v1.0.1` and historical `v1.0.0` digests

The `v1.0.1` PBE materials archive omits four third-party reference PDFs (`references.json` records their metadata and digests instead). Both `v1.0.1` and historical `v1.0.0` editions must match all **20 PBE files** in the same [snapshot](SHA256SUMS), including the separate Windows replay log. This comparison covers the proof project and its archived evidence. It does not rerun the interval computation.

| Edition / file | Zenodo record | Bytes | SHA-256 |
|---|---|---:|---|
| `v1.0.1` outer `agentresearchtrails-pbe-materials-v1.0.1.zip` | [25647934](https://doi.org/10.5281/zenodo.25647934) | 424,360,122 | `8f8c0cd1c80350471e1377b1f4e4e41bf55ba1fb75967d8899cfc16046f8879e` |
| `v1.0.1` joined `PBE_round3_Windows_full_audited.zip` (`.001`–`.005`) | [25647934](https://doi.org/10.5281/zenodo.25647934) | 419,736,463 | `634a7db2f792c9dd0ab3f46e6e18db774a88aa20c1410ad5ac0a60d84754ea84` |
| `v1.0.0` outer `agentresearchtrails-pbe-materials-2026-12-09.zip` (historical) | [25047152](https://doi.org/10.5281/zenodo.25047152) | 440,732,524 | `80723d2fcfc9282bf69bb01ed77584d4e50b788078403ad836b9c211d3827ba9` |
| `v1.0.0` joined `PBE_round3_Windows_full_audited.zip` (historical) | [25047152](https://doi.org/10.5281/zenodo.25047152) | 436,152,135 | `7f17f760dc242b96d1a907a95cd325722f5daf918089adcb205cd5b2ffa7754c` |
| `v1.0.0` PN4 materials `agentresearchtrails-pn4-materials-2026-12-09.zip` (carried forward unchanged into `25647860`) | [25047014](https://doi.org/10.5281/zenodo.25047014) | 91,474,024 | `7c456df7d95bd5e758fdcbbc487186da82884ca29b8a03cd8a2630cecc10c4d5` |

Run `python -I -m unittest discover -s tests` for offline regression tests using small ZIPs made from the snapshot.

### P2-D public archive verification gate

1. Both this document and [the workflow](.github/workflows/verify.yml) are bound to the assigned `v1.0.1` Zenodo records (`25647934` with `--pbe-version v1.0.1` and `25647860`).
2. At P2-D, once the four Zenodo `v1.0.1` drafts are published and anonymously downloadable, run **Verify proof sources** on this commit via `workflow_dispatch` or include `[check archives]` in the tip commit of a push to `main`.
3. Confirm **Compare with Zenodo and Windows evidence** succeeds on that revision before retiring any previous `v1.0.0` downloads. Ordinary pull request runs skip that job.

## Extraction map

- **PBE** · [Zenodo 25647934](https://doi.org/10.5281/zenodo.25647934) (`v1.0.1`; historical `v1.0.0`: [25047152](https://doi.org/10.5281/zenodo.25047152)). Concatenate `PBE_round3_Windows_full_audited.zip.001` through `.005` in order. The `v1.0.1` result has SHA-256 `634a7db2f792c9dd0ab3f46e6e18db774a88aa20c1410ad5ac0a60d84754ea84` (historical `v1.0.0`: `7f17f760dc242b96d1a907a95cd325722f5daf918089adcb205cd5b2ffa7754c`). Under `PBE_round3_Lean_Windows_2026-12-01/round3/`, copy all 19 files from `lean/` and `lean-replay/verify.log` to [pbe](pbe/README.md) with their relative paths. Archived notes refer to the original working environment and may include pre-redaction digests.
- **PN4** · [Zenodo 25647860](https://doi.org/10.5281/zenodo.25647860) (`v1.0.1`). The PN4 materials ZIP is byte-identical to the one in [Zenodo 25047014](https://doi.org/10.5281/zenodo.25047014) (`v1.0.0`). The session logs were revised separately. Under `02 PN4 五维熵最小值/最终证明/` open `PN4_Lean4_verified_7051735e4e8c.zip`, SHA-256 `b2bdf136e0e4b2bcc5eb787ccd7d58c662d6d283351ca3b9959d32cf37670ed4`. Copy `pn4_lean/`, `generated-tree/`, `audit/driver-sources/` and `audit/TopAudit.lean` to [pn4](pn4/README.md). These 1,257 files include 366 project and tool Lean files, 821 generated Lean modules and five Lean audit and driver sources. The optional `--prepare-pn4` flag restores the review ZIP locally after verifying `e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96`.
- **PN4 replay** · Unpack all 18 members from the [14 December run](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/windows-replay-2026-12-14/REPLAY.md) into [the replay directory](pn4/replay-2026-12-14/REPLAY.md), stripping the enclosing directory. The separate [license notice](pn4/replay-2026-12-14/LICENSE.md) retains the original attribution with its ZIP link redirected to the pinned companion repository.

The archiving date and the verification date are separate. No Lean proof source has been edited here. The [companion structural checker](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/check_pn4_public.py) and its [expected receipt](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/tree-crosscheck.json) provide the additional PN4 certificate comparison.
