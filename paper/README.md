# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic replay of discrete checks, table summaries, and live subset in the companion preprint. | Sections 2, 3, 4, 7 | 8 s |
| `paper/figures/make_discovery_architecture.py` | Generate the compact results-architecture schematic (300 DPI). | not named in the text | 1 s |
| `paper/figures/make_hero.py` | Generate the 300 DPI page-1 hero graphic for free-2-3-6-machines. | not named in the text | 1 s |
| `paper/figures/make_landscape_figure.py` | Generate 300 DPI collision word-length and multiplier landscape figure. | not named in the text | 2 s |
| `paper/figures/make_stick_figure.py` | Generate 300 DPI backward stick-tiling vs overlapping collision figure. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-27-v8 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `eab3cb9905e7f33d4dd5ae7b7e7dec502cf6bdac4527ba1219569737161307e7`; of this copy: `e73f8078ce285301333b07f6d26a53a5495699f6c7db76c6a5d97aa14f70381a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
