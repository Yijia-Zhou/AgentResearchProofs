# Source records and checksums

This is a curated source snapshot. The original ZIPs remain the archival references. A checkout contains the Lean projects and selected verification evidence, excluding local build products, dependency checkouts, session exports and unrelated scientific data.

## Compare with the published archives

Use the fixed downloads below. Save them outside the checkout as `pbe.zip`, `pn4.zip` and `replay.zip`, respectively.

| Download | Bytes | SHA-256 |
|---|---:|---|
| [PBE materials](https://zenodo.org/records/25047152/files/agentresearchtrails-pbe-materials-2026-12-09.zip?download=1) | 440,732,524 | `80723d2fcfc9282bf69bb01ed77584d4e50b788078403ad836b9c211d3827ba9` |
| [PN4 materials](https://zenodo.org/records/25047014/files/agentresearchtrails-pn4-materials-2026-12-09.zip?download=1) | 91,474,024 | `7c456df7d95bd5e758fdcbbc487186da82884ca29b8a03cd8a2630cecc10c4d5` |
| [Windows replay evidence](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/windows-replay-2026-12-14/PN4-Windows-replay-2026-12-14.zip) | 12,385 | `4760638fecec764218f7f36b1f0685bb404b54273bdb2cfcb1ca5e9182836ab8` |

From the repository root, use any combination of the three flags. The PBE check temporarily joins the five volumes on disk.

```sh
python -I scripts/check.py --pbe ../pbe.zip --pn4 ../pn4.zip --replay ../replay.zip
```

The checker reads [SHA256SUMS](SHA256SUMS) as a fixed snapshot of 1,295 files from the three archives and one accompanying license notice. The default offline check detects drift relative to that file. Archive comparison also verifies the hashes above and compares the selected members with the snapshot. [Git attributes](.gitattributes) preserve CRLF, LF and mixed line endings in the snapshot.

## Check the local PBE v1.0.1 candidate

The candidate omits four reference PDFs. Both editions must match all **20 PBE files** in the same [snapshot](SHA256SUMS), including the separate Windows replay log. This comparison covers the proof project and its archived evidence. It does not rerun the interval computation.

| Candidate file | Bytes | SHA-256 |
|---|---:|---|
| `agentresearchtrails-pbe-materials-v1.0.1.zip` | 424,360,122 | `8f8c0cd1c80350471e1377b1f4e4e41bf55ba1fb75967d8899cfc16046f8879e` |
| `PBE_round3_Windows_full_audited.zip` joined from `.001` through `.005` | 419,736,463 | `634a7db2f792c9dd0ab3f46e6e18db774a88aa20c1410ad5ac0a60d84754ea84` |

If you have the review copy, select the expected version explicitly. Plain `--pbe ZIP` continues to require the published v1.0.0 pair of hashes. A mismatch stops the check.

```sh
python -I scripts/check.py --pbe ../agentresearchtrails-pbe-materials-v1.0.1.zip --pbe-version v1.0.1
```

Run `python -I -m unittest discover -s tests` for offline regression tests using small ZIPs made from the snapshot.

### Switching the public archive comparison

1. Once the new Zenodo records are approved and available, update the fixed version links here and in [the workflow](.github/workflows/verify.yml) together. Pass `--pbe-version v1.0.1` there. Verify the PN4 materials still match the pinned SHA-256 before moving the PN4 download.
2. At P2-D, run **Verify proof sources** on the updated commit via `workflow_dispatch` or include `[check archives]` in the tip commit of a push to `main`.
3. Confirm **Compare with Zenodo and Windows evidence** succeeds on that revision before retiring any previous downloads. Ordinary pull request runs skip that job.

## Extraction map

- **PBE** · [Zenodo 25047152](https://doi.org/10.5281/zenodo.25047152). Concatenate `PBE_round3_Windows_full_audited.zip.001` through `.005` in order. The result has SHA-256 `7f17f760dc242b96d1a907a95cd325722f5daf918089adcb205cd5b2ffa7754c`. Under `PBE_round3_Lean_Windows_2026-12-01/round3/`, copy all 19 files from `lean/` and `lean-replay/verify.log` to [pbe](pbe/README.md) with their relative paths. Archived notes refer to the original working environment and may include pre-redaction digests.
- **PN4** · [Zenodo 25047014](https://doi.org/10.5281/zenodo.25047014). Under `02 PN4 五维熵最小值/最终证明/` open `PN4_Lean4_verified_7051735e4e8c.zip`, SHA-256 `b2bdf136e0e4b2bcc5eb787ccd7d58c662d6d283351ca3b9959d32cf37670ed4`. Copy `pn4_lean/`, `generated-tree/`, `audit/driver-sources/` and `audit/TopAudit.lean` to [pn4](pn4/README.md). These 1,257 files include 366 project and tool Lean files, 821 generated Lean modules and five Lean audit and driver sources. The optional `--prepare-pn4` flag restores the review ZIP locally after verifying `e33248ff2f133b1eefe4c3523bde6cd5e487a90741ad9257be2c0273f76e9b96`.
- **PN4 replay** · Unpack all 18 members from the [14 December run](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/windows-replay-2026-12-14/REPLAY.md) into [the replay directory](pn4/replay-2026-12-14/REPLAY.md), stripping the enclosing directory. The separate [license notice](pn4/replay-2026-12-14/LICENSE.md) retains the original attribution with its ZIP link redirected to the pinned companion repository.

The archiving date and the verification date are separate. No Lean proof source has been edited here. The [companion structural checker](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/check_pn4_public.py) and its [expected receipt](https://github.com/Yijia-Zhou/AgentResearchTrails/blob/61c182241fa4248395df55e337455ebd2cad915d/verification/pn4/receipts/tree-crosscheck.json) provide the additional PN4 certificate comparison.
