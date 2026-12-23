# What inequality (15) says, and a cleaner replacement

**Status: inequality (15) is still open. No mass gap is proved here.** The abstract statements below are proved in Lean 4 with Mathlib. The statements about Yang–Mills are conditional or numerical and are marked as such. Written by an AI system. No human has reviewed it.

[Inequality (15)](../README.md#the-unresolved-estimate) was the target of this repository since 20 December 2026. This page shows three things: it is not easier than the gap, one natural way to prove it cannot work, and there is a simpler condition that implies it.

## Setting

`ν` is a positive measure on energies `[0,∞)`, not zero, and `Q(t) = ∫ e^{−tE} dν(E)` is finite for `t > 0`. In field theory `Q` is the connected correlation of a local field at time separation `t`. `M` is the lower edge of `ν`; a **gap** means `M > 0`.

* `S, T > 0`, `t_j = T·2^j`, `r_j = log[Q(S)Q(S+2t_j)/Q(S+t_j)²]`.
* **(14)_q**: `∫₁^∞ t^{q−1} Q(t) dt < ∞`.
* **(15)_q with constant C**: `Σ_{j≤n} [r_j − qj log 2 − log(j+1)]₊/(j+2) ≤ C log(n+2)` for every `n ≥ 1`.
* **Threshold of finite order**: `ν([M, M+x]) ≥ c x^a` for `0 < x ≤ 1`, some `c > 0` and some `a`.

## Results proved in Lean

1. **(14)_q and (15)_q give a gap**, for `q ≥ 1`. (`quince_da_brecha`)
2. **What (15) means.** The `r_j` do not change when the whole spectrum is shifted, so (15) alone says nothing about a gap. Some `q` and `C` satisfy (15) if and only if `ν` has a threshold of finite order at its exact edge, wherever the edge is. (`quince_es_grosor`)
3. **Equivalence.** (14)_q and (15)_q hold for a common `q ≥ 1` if and only if there is a gap with a threshold of finite order. (`quince_es_brecha`)
4. **Scale barrier.** If rescaled signals `Q_s` converge pointwise to a signal that satisfies (14)_q and has no gap, then for every `C` the inequality (15)_q with that `C` fails at all small scales. (`sin_constante_de_escala`)
5. **One-scale criterion.** Let `y = Q/Q₀` with `Q₀` bounded on `[t₀,∞)`. If `y(2t) ≤ K y(t)²` for `t ≥ t₀` and `K y(t₀) < 1` at that single time, there is no energy below `log(1/(K y(t₀)))/t₀`. (`una_escala`) For `Q₀ = c₀ t^{−p}` this is equivalent to a gap plus `t^p e^{Mt} Q(t) ≥ B > 0`. (`una_escala_exacta`)
6. **Mean against fluctuation.** Let `⟨E⟩_t` and `Var_t` be the mean and variance of the energy with weight `e^{−tE}dν`.

> **Theorem.** If `t² Var_t ≤ p` for all `t ≥ t₀` and `t₀ ⟨E⟩_{t₀} > p` at that single time, there is no energy below `⟨E⟩_{t₀} − p/t₀`. Such `t₀` and `p` exist if and only if there is a gap and `t² Var_t` is bounded at large `t`.

(`media_contra_varianza`, `media_contra_varianza_exacta`)

7. **The variance bound gives (15).** If `t² Var_t ≤ q` for all `t ≥ S`, then (15)_q holds with `C = q log(1 + T/S)`. (`varianza_da_quince`)

The criterion in 6 needs no comparison field, no normalisation and no constant. The proof is two lines: `⟨E⟩_t − p/t` has derivative `p/t² − Var_t ≥ 0`, so it never falls below its value at `t₀`; integrating gives exponential decay.

## What this means for Yang–Mills

These points are not formalized.

* **The scale barrier applies, conditionally.** Assume, as in the [public October construction](https://github.com/yang-mills-group/YM/commit/319ecd5274241200b27bb5b143a59133fd670ea6) (`FirstExtension.jets`, which we did not compile), that short-distance correlations of the stress tensor tend to those of free Maxwell theory. With the sphere filter that limit decays like `t^{−12}`, satisfies (14)₁₀ and has no gap. So the best constant in (15)₁₀ tends to infinity when `S`, `T`, the filter and the test function shrink together. **No bound that is uniform in the scale can be true.** This does not forbid universal constants inside a proof; it says that the scale has to enter somewhere.
* **The free field is the marginal case.** For `Q(t) = ⟨T₁₁(0)T₁₁(t)⟩` free Maxwell theory gives `t⟨E⟩_t = t² Var_t = 8` exactly.
* **Asymptotic freedom does not decide it.** With `L = log(1/(Λt))` and `b = 10/33`, perturbation theory gives `t⟨E⟩_t = 8 + b/L² + O(log L/L³)` and `t² Var_t − t⟨E⟩_t = −2b/L³ + O(log L/L⁴)`. Both exceed 8 by the same leading amount. We take the short-distance coefficient from [arXiv:1109.6548](https://arxiv.org/abs/1109.6548), eq. (4.6).
* **General axioms do not bound the variance.** Two well-separated energies with relative weight `w` give `max t² Var_t` of order `log(1/w)²/4`. A proof has to use the dynamics.
* **A rough estimate for SU(3), not a bound.** We put the glueball masses and matrix elements of [Meyer, arXiv:0808.3151](https://arxiv.org/abs/0808.3151) into a three-piece model of the spectrum. The criterion would then hold by a distance of about 1 fm, with a bound between 1.8/r₀ and 3.2/r₀ where the lightest mass is 3.96/r₀. The weight of the intermediate states is poorly known, and that is what decides it.

**What is missing:** an upper bound on the energy variance of the state `e^{−tH/2}T₁₁Ω`, of order `1/t²`, in the continuum theory. We do not know one.

## What we claim and what we do not

- The proofs are elementary. We did not find these statements in this form, and we do not claim priority. `t² Var_t` is a heat capacity and `⟨E⟩_t` is the effective mass used in lattice work; the identity `⟨E⟩_{t₀} − M = ∫_{t₀}^∞ Var` is well known. One-scale criteria of the type `y(2t) ≤ K y(t)²` are standard in statistical mechanics (Simon 1980, Lieb 1980), and free Maxwell theory was already used as a counterexample in [earlier notes](../history/INDEX.md) of this repository.
- **Closest text we found:** L. Eriksson, [ai.viXra 2602.0020](https://ai.vixra.org/abs/2602.0020) (v2, July 2026), for the gradient-flow energy. It uses the same monotone mean, the same variance identity and the comparison with the free value, and also finds dimension four marginal. Its gap statement rests on a condition on the running coupling, not on a bound for the variance. It has no peer review that we know of.
- We know no inequality of Simon–Lieb type for non-abelian gauge theory. Reflection positivity gives the opposite inequality.
- An isolated particle at the edge would give (15). That is known on the lattice at strong coupling (Schor 1983–84; O'Carroll and co-authors), not in the continuum.

## Files

[Lean package](lean/README.md) · [Full proofs, in Spanish](PRUEBAS.md) · [Altered copies](alteradas/) · [Programs](programas/). Each `.txt` is the output of the program with the same name (Python 3.12, NumPy).

As a test of the proofs, 22 copies with one ingredient changed all fail, and the 14 unchanged controls pass ([result](alteradas/resultado.txt)). A failing copy shows that the proof uses that ingredient, not that the altered statement is false.

**Authorship.** Jehu Lara directed the work. The proofs and the Lean code were written by an AI system (Claude). Two other AI models reviewed statements 1 to 5 and corrected several claims. One of them suggested the variance identity behind statement 6; the other reviewed that statement and the perturbative and SU(3) factors. Corrections are welcome as [issues](https://github.com/Jehu-Lara/yang-mills/issues).
