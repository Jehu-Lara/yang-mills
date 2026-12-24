# In a fixed box, the SU(2) lattice mass gap is at most 4n/β

**Status: complete Lean 4 proof of Theorem 1; no human has reviewed it.** Written by an AI system. **This is a negative result.** It shows that a gap of fixed ratio cannot survive in a box whose side stays below a multiple of β. It says nothing about infinite volume at fixed β, the continuum limit, the Clay problem or [inequality (15)](../README.md#the-unresolved-estimate) of this repository.

## Statement

Four-dimensional SU(2) lattice gauge theory, Wilson weight `exp(β · ½ Re tr U_p)`, periodic spatial cube of side `n`. `T` is the transfer matrix with the time-like links integrated out. Suppose `T` has a continuous positive eigenvector `φ` with eigenvalue `l > 0`, and `‖T f‖ ≤ r l ‖f‖` for every `f ∈ L²` orthogonal to `φ`, with `0 ≤ r < 1`.

> **Theorem 1.** For every `n ≥ 1` and every `β > 0`:  `1 − r ≤ ½((1 + 4/β)ⁿ − 1)` and `1 − r ≤ 4n/β`.

So a gap of fixed ratio needs a side of at least `(1−r)β/4`. That is necessary, not sufficient.

## Proof

Write `s(g) = ½ Re tr g` and see SU(2) as the unit sphere of `R⁴`. Let `h = s(x₁⋯x_n)` be a straight closed line, and normalise `∫φ² = 1`.

1. **Kernel lemma.** Let `W = ∏ exp(β x_e·y_e)` over the line, `ξ_e` independent centred Gaussians in `R⁴` with covariance `Id/β`, and `P(x,y) = E[h(x+ξ)h(y+ξ)] − h(x)h(y)`, with `h` extended multilinearly. Then `[P − (h(x)−h(y))²]·W` is a positive semidefinite kernel, because it equals `c∫[h(x)−h(2t−x)][h(y)−h(2t−y)] ∏ e^{−β|t_e−x_e|²−β|t_e−y_e|²} dt`. A recursion gives `P ≤ ¼((1+4/β)ⁿ−1)`.
2. **Energy.** Test this kernel against `ψ = m^{1/2}φ ≥ 0`, with `m` the spatial plaquette weight; `h` and `φ` are gauge invariant, so the time-like links drop out. The Dirichlet form of `h` is at most `⅛((1+4/β)ⁿ−1)`.
3. **The line is not small.** `∫h²φ² ≥ ¼`. Read the direction of the line as time. Then `h² − ¼` is a quarter of the spin-1 character of the holonomy, and its expectation is the trace of the `n`-th power of a positive operator on a charged sector. The slice operator must not be projected to gauge-invariant states.
4. **Orthogonality.** Flipping the sign of the links that cross one plane fixes `φ` and reverses `h`, so `∫hφ² = 0`. Hence `(1−r)/4 ≤ ⅛((1+4/β)ⁿ−1)`. This gives the first bound. The second follows from it when `4n/β < 1`, since `e^t − 1 ≤ 2t` on `[0,1]`, and is trivial otherwise. ∎

## What the machine checks

Theorem 1 in Lean 4.27.0 with Mathlib v4.27.0. It depends only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`. [`Statement.lean`](lean/Y22/Statement.lean) imports Mathlib only and spells out SU(2), the slices, `T` and the gap. [`Bridge.lean`](lean/Y22/Bridge.lean) proves it for any left-invariant Borel probability measure on SU(2). A gap `r < 1` exists for every `n` and `β`, because `T` is compact with a continuous, strictly positive kernel (Jentzsch); this remark is not formalised. In Lean the hypothesis is instantiated only for `0 < β ≤ 1/5` and `n = 4·2^k` (`r = 0.885`, [F21](../F21/lean_beta_1_5/README.md)), where the bound of Theorem 1 is trivial.

As a test of the proof itself, 29 copies with one ingredient changed all fail, and the 21 unchanged controls pass ([list](alteradas/)). A failing copy shows that the proof uses that ingredient, not that the altered statement is false.

## On paper only

These are in [PRUEBA.md](PRUEBA.md), in Spanish, and are not formalized.

* **SU(N).** `1 − r ≤ ½((1 + 2N²/β)ⁿ − 1)` and `1 − r ≤ 2N²n/β`.
* **Large β.** `1 − r ≤ 5/(nβ)` when `β ≥ 18n⁴`. Only the bound decreases with `n`.
* **Fixed side.** `c′e^{−C′√β} ≤ 1 − r ≤ Ce^{−c√β}`. **This is not new.** See below.

## What we claim and what we do not

- **That a fixed box fails is not new.** Bhattacharjee and co-authors ([Zenodo 24147967](https://zenodo.org/records/24147967), Theorem 7.59; [preprints 202611.1282 v4](https://www.preprints.org/manuscript/202611.1282), Corollary 12) prove it on paper with base scale of order `(β/log β)^{1/4}`. Rémondière ([Zenodo 24150806](https://zenodo.org/records/24150806), §8) proves that the one-size doubling test fails.
- **At weak coupling and in infinite volume,** two notes announce a different statement, which we have read only in part. Rémondière ([Zenodo 24157182](https://zenodo.org/records/24157182), 12 November 2026): the transfer-matrix gap of SU(2) tends to zero, with `m ≤ 24 β^(−1/120) log β` for `β ≥ 10^228`. Tanaka ([Hexagon 2612.05597](https://hexagonmath.org/2612.05597v1), 21 December 2026): the axial decay rate of the plaquette tends to zero in lattice units, for all SU(N). The statement here is for a finite box and all `β`, with constant 4.
- **At fixed `n` more is expected and proposed.** The gap closes like `exp(−S√β)` by tunnelling between centre vacua (Lüscher 1983; van Baal and Koller 1987). The drafts [SYLforge/yang-mills-spectral-tests](https://github.com/SYLforge/yang-mills-spectral-tests) (`electric.tex`, December 2026) propose the exact exponent for SU(N). Theorem 1 is weaker there. Its point is the explicit constant for all `n` and `β`, and the formal proof.
- **Without spatial plaquettes the gap is known exactly**, with leading term `3n/(2β)` (see [Eriksson](https://airr.science/papers/ARR-2026-0P7ATP57G18YN90M)). Our bound gives `2n/β`.
- **We did not find** the linear bound with spatial plaquettes, or the kernel lemma, elsewhere. That is a search result, not a proof of priority. We read those statements, not every line of their proofs. Please tell us if you know an earlier source.

## Where to look first

1. Does `Statement.lean` say what this page says? Check the plaquette order, the square roots of the spatial weight, and that `T` integrates the time-like links.
2. Step 1, the identity between the kernel and the Gaussian integral. In Lean: `una_linea`.
3. Step 3 for odd `n`. In Lean: `kk_gr` and `lazo_impar`.

Corrections are welcome as [issues](https://github.com/Jehu-Lara/yang-mills/issues).

## Files

[Lean package](lean/README.md) · [Paper proof, in Spanish](PRUEBA.md) · [Altered copies](alteradas/) · [Numerical checks](programas/). The programs need Python 3.12 or later and NumPy; each `.txt` is the output of the program with the same name.

**Authorship.** Jehu Lara directed the work. The proofs and the Lean code were written by an AI system (Claude). Three AI reviewers that did not know its origin attacked the paper proof. No person has reviewed it.
