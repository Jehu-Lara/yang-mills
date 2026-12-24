# Yang–Mills 4D · Wilson correlations and the mass gap

**Open problem · research notes and reproducible checks · updated 24 December 2026**

This repository studies whether the correlations of a renormalized spatial stress tensor in four-dimensional Wilson theory satisfy an infrared overlap estimate. **No proof or disproof of the Yang–Mills mass gap is claimed.** The analytic notes are unrefereed and were developed with AI assistance. The [Clay problem](https://www.claymath.org/millennium/yang-mills-the-maths-gap/) has broader requirements than a bound on one spectral channel.

## Start here

| Question | Manuscript | Status |
|---|---|---|
| Can the bare coefficients shrink enough for fixed local variance controls? | [D21 · Weight four after removing the unit](D21/renormalization.md) | Proposed conditional lower bound using the original RG estimates |
| How far must a collective control reach? Can predictor contraction suffice? | [D21 · Boundary and counterexamples](D21/boundary.md) | Shifted bound, adjacent-time test and a reversible-chain counterexample |
| Which external declarations enter? | [Source revisions and scope](D21/sources.md) | Source-level audit, with external builds excluded |
| What failed in adversarial testing? | [Review and counterexamples](D21/review.md) | A blind plane combination and a borderline spectral tail |
| If a lattice gap is uniform, must a finite-box test detect it? | [G24 · Uniform gap and finite-size excess](G24/README.md) ([PDF](G24/paper/uniform-gap-excess.pdf)) | Preprint on lattice models with positive weights, not on Yang–Mills. Proposed proof that the answer is yes in two dimensions; in higher dimension yes if the excess stays bounded, otherwise open. Not formalized, no human review |
| What does inequality (15) say, and is there a simpler target? | [Q15 · Meaning, scale barrier and a replacement](Q15/README.md) | Complete Lean proofs of the abstract statements: (14) and (15) together are equivalent to a gap plus a regular threshold; no uniform constant can work across scales (conditional for Yang–Mills); a criterion that is shorter to state, comparing the mean energy with a bound on its variance, but asking for more than (15). **(15) stays open** |
| Can a gap of fixed ratio survive in a box of fixed side? | [Y22 · Fixed boxes](Y22/README.md) | No. Complete Lean proof that 1 − r ≤ 4n/β for SU(2), every side n and every β; says nothing about the continuum |
| Can a lattice gap be certified at one size, uniformly in the volume? | [F21 · Strong coupling, 0 < β ≤ 0.64](F21/strong_coupling_gap.md) | Complete Lean proof for 0 < β ≤ 0.20; proposed computer-assisted proof up to 0.64, with a conditional Lean theorem; says nothing about the continuum |
| How do the six local gradient controls behave? | [C21 · Haar quotient and twists](C21/B5.md) | Exact six-control calculation and proposed generalization |
| How can one construct controls at a fixed cutoff? | [C21 · Collective certificates](C21/B7.md) | Polynomial approximation and a one-link test |
| Where did the target come from? | [A21 · Formulation in Spanish](history/FASES_A21.md) · [B21 · Threshold analysis](history/UMBRAL_B21.md) | Spectral assumptions and unresolved steps |

## The unresolved estimate

Let $Q$ be the reflected correlation after the fixed-time cutoff and volume limits, $S,T>0$, $t_j=T2^j$ and
$$
 r_j=\log \frac{Q(S)Q(S+2t_j)}{Q(S+t_j)^2}.
$$
For the specified filters the question is whether, for every finite prefix with one common constant,
$$
 \sum_{j=1}^n \frac{[r_j-qj\log2-\log(j+1)]_+}{j+2}=O(\log(n+2)),\qquad q=10\ \text{or}\ 14.
$$
The full order of limits is in [equation (15)](history/FASES_A21.md). The adjacent-time comparison D5 would suffice. No estimate in this repository establishes D5 for the physical insertion. A finite sequence of successful comparisons, even combined with a gap in an abstract model, does not establish (15). What (15) is equivalent to, and why its constant cannot be uniform in the scale, is in [Q15](Q15/README.md).

## Reproduce

Use **Lean 4.27.0**, Python 3.12 and NumPy (tested with 2.3.5). No model or network service is needed to run the checks once these are installed. Run from the repository root.

~~~sh
python verify.py /path/to/lean
~~~

With the correct Lean available on PATH the argument is optional. The [runner](verify.py) uses temporary directories, checks the declared Lean dependencies and runs the mathematical programs. The individual historical scripts repeat some imports and axiom reports. The number of compiled files is not a measure of how much physics is proved.

## Para leer en español

El [índice histórico](history/INDEX.md) reúne las notas de investigación disponibles desde el 20 de diciembre, las objeciones y los controles matemáticos. La [síntesis de D21](D21/RESUMEN.md) explica los avances y las condiciones que siguen abiertas. Las notas históricas conservan su fecha y sus conclusiones de entonces. La versión pública excluye registros operativos y conversaciones.

## Review requests

Please open a [GitHub issue](https://github.com/Jehu-Lara/yang-mills/issues) with the file, equation, assumptions and a derivation or counterexample. Particularly useful checks are the bare-end application of the filtration estimate, the twisted Hessian symbol for general stencils, the periodic zero-mode comparison, and the distinction between future-only conditioning and two reflection cuts. Please post only material suitable for public discussion.
