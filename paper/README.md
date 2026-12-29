# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/certificate.py` | Decode and verify the affine Farkas-BSP identities in the 28 Lean proof trees. | Section 7 | not run for this page; used by `recompute.py` |
| `paper/recompute.py` | Independent numerical corroboration for cheese-cut draft7 (100% pure-kernel Lean 4). | Sections 1, 7; Appendix A | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-27-v12 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. Each listed file is the original the paper was built with.
