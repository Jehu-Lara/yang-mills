# G24 · Does a uniform gap force the finite-box test to pass?

**Preprint, 24 December 2026, version 1.2. Version 1.1 is on Hexagon: [hexagon:2612.07152](https://hexagonmath.org/2612.07152). Lattice models with positive weights. This is not a result about Yang–Mills theory.**

A finite-box ("purity") test turns one inequality between partition functions into a transfer-matrix gap that is uniform in the volume. Such tests are now used for lattice gauge theories. This paper asks the converse for classical nearest-neighbour models with finitely many states: if the gap is uniform, does the test pass in some box? What can prevent it is the *excess*, the finite-size correction to the logarithm of the top eigenvalue.

- [Paper, PDF](paper/uniform-gap-excess.pdf) · [LaTeX source](paper/uniform-gap-excess.tex)
- Numerical checks: [check.py](check/check.py) ([output](check/output.txt)) and [check_cubes.py](check/check_cubes.py) ([output](check/output_cubes.txt))

## Results

| Case | Does a uniform gap force the test to pass? |
|---|---|
| Two dimensions, strictly positive and positive definite weights | Yes, whatever the size of the gap (Theorem 1 and Corollary 2) |
| Dimension 3 or more, same weights, gap on all slices, excess bounded on cubic slices | Yes, in all large boxes of bounded aspect ratio, with exponential decay of the excess (Theorem 4) |
| Dimension 3 or more, without the bound on the excess | **Open** |
| Weights equal to 0 or 1 | No. Known before this paper: SYLforge, 12 December 2026, and Z. He, 13 December 2026. In dimension 3 the excess can even be unbounded (Example 12) |

Theorem 3, used for the second row, says that a bounded excess in a strip cannot stay above half the gap for a very long stretch and then vanish.

## What has and has not been checked

- **No human has reviewed the proofs, and they are not formalized in Lean.** They were written by an AI system (Claude, Anthropic).
- Another AI model (GPT-6.3 Astra, OpenAI) read earlier versions of the proofs of Theorems 1, 3 and 4 and of Corollary 2. It also read the proof of Theorem 4 and Example 12 in version 1.1. It accepted the statements and found errors of detail, which are corrected. It has not read version 1.2.
- The programs test finite identities and inequalities on small systems, and the examples. They do not test the limits, Theorem 3 or Theorem 4.
- We searched and did not find Theorems 1, 3 and 4 elsewhere. That does not show that they are new. The closest work is on quantum chains: D. Goel ([hexagon:2612.05411](https://hexagonmath.org/2612.05411v1)), which is earlier, and S. Teufel ([arXiv:2612.37712](https://arxiv.org/abs/2612.37712)).

The theorems assume a gap. They do not prove one, they do not cover gauge theories, and they say nothing about the continuum limit.

## Changes

- **1.2.** States that Theorem 4 only needs the partition function to be symmetric in the sides, and that the examples with weights 0 and 1 use weights that depend on the direction. Adds a reference for the classical fact quoted next to Step 4 of Theorem 3. No theorem changes.
- **1.1.** Theorem 4 assumes a bounded excess on cubic slices only, and gives exponential decay. **Corrects a false sentence of version 1.0:** the bound on the excess in Theorem 3 does follow from the bound on the partition functions. New Examples 11 and 12.

## Reproduce

Python 3 and NumPy. Each program takes about a minute.

~~~sh
python check/check.py
python check/check_cubes.py
~~~

## Where to look for a mistake

1. Lemma 7: the two cuts of a ring become independent when only that ring is known to have a gap.
2. Lemma 8: the constant when one column is removed.
3. Step 3 of the proof of Theorem 3: the limit of the spectral measures and their negative moments.
4. Step 2 in the proof of Theorem 4: the bound on the strips has to be uniform in the section.

Please open an [issue](https://github.com/Jehu-Lara/yang-mills/issues) with the line, the assumption and a derivation or counterexample. A reference that already contains any of this is equally welcome.
