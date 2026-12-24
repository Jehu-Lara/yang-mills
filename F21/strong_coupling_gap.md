# A volume-uniform lattice gap for 4D SU(2) at strong coupling, 0 < β ≤ 0.64

**Status: proposed proof, computer-assisted, unrefereed.** Written by an AI model; no human has checked it. A second AI model found six repairable defects in an earlier draft, all corrected here. **This says nothing about the continuum limit, does not address the Clay problem and does not prove inequality (15) of this repository.**

**For 0 < β ≤ 1/5 there is a separate, complete Lean proof with no hypotheses:** see [lean_beta_1_5](lean_beta_1_5/README.md). It replaces the computation by exact fractions and uses neither the spectral theorem nor character theory. The rest of this note concerns the range up to 0.64, where the numerical part is not in Lean.

## What is borrowed and what is proposed

The idea of checking a gap criterion at one size is **not ours**. It was public before this note: OpenAI (24 September 2026, spin chains and two-dimensional models), Sussman and Alpöge, George (Zenodo 23227070), Lu, Tasaki, Ursachi, Grover (arXiv 2611.07400), Sessford, Rémondière (Zenodo 24150806, SU(2) in dimension four), Bhattacharjee and coauthors, and paper 4 of the rStation Yang–Mills page. The use of twists to remove electric flux before certifying a small size follows Francescato (Hexagon 2612.00919, three dimensions). Twists go back to 't Hooft and to Tomboulis and Yaffe.

**The range is not a record.** Rajabu announces a transfer gap for β ≤ 0.711 (22 November 2026, Zenodo 24436616) and β ≤ 0.81379 (20 December 2026, Zenodo 25434121) in the infinite-volume state with free boundary conditions, with lower bound 2·10⁻⁶. That record states that it gives no periodic-boundary transfer bound; for periodic boxes the same author announced β ≤ 0.45 and then, on 21 December 2026 ([Zenodo 25503120](https://zenodo.org/records/25503120)), β ≤ 0.8123 for untwisted tori with all four periods even and at least 1012, with gap at least 0.000236, and at least 0.029768 up to β = 0.806. So our range in β is superseded for large boxes. Compared with that result, this note covers smaller boxes, from side 4 on, and gives a larger constant, 0.12 up to β = 0.64. For periodic boxes, J. C. da Silva Junior (Zenodo 25303933, 16 December 2026) announces a box test for β ≤ 0.6246, and [arhancanli/yang-mills-mass-gap](https://github.com/arhancanli/yang-mills-mass-gap) announces a gap on every periodic slice with all sides ≥ 4 for β ≤ 0.85. **So the periodic case is not a niche of this note either.** What is proposed here is the periodic cube with every flux sector, up to β = 0.64, with m ≥ 0.12. We have not checked those proofs. Rémondière evaluates the four-dimensional criterion for β ≤ 0.005. **Area laws reach further** and are a different property: Rémondière announces β ≤ 0.81348 (Zenodo 23877371) and credits β < 12/17 to Borgs and Seiler (1983). We read many of these works only in part. Not finding a result is not evidence that it is new.

## Statement

Wilson action: weight exp(β Σ_p ½ tr U_p), G = SU(2). Let T_k be the transfer matrix on the spatial torus of side L_k = 4·2^k, k ≥ 0, on gauge-invariant states, with all electric-flux sectors.

> **Proposed theorem.** For every β in (0, 0.64] and every k ≥ 0 the largest eigenvalue of T_k is simple and the second satisfies λ₁/λ₀ ≤ e^{−m} with m ≥ 0.12 in lattice units, independently of k.

> **Corollary.** On the torus of side L_k in all four directions let A, B be bounded gauge-invariant functions of the spatial links of one time slice each, at distance t ≤ L_k/2. Then |⟨AB⟩ − ⟨A⟩⟨B⟩| ≤ 7‖A‖‖B‖e^{−0.12t}.

Nothing is claimed for other boxes, other boundary conditions or observables extended in time.

## Notation

* w(V) = e^{(β/2) tr V}/c₀ = 1 + Σ_{n≥1}(n+1)u_nχ_n(V), with u_n = I_{n+1}(β)/I₁(β), c₀ = 2I₁(β)/β and χ_n the character of spin n/2. Write u = u₁. Then u_{n+1} ≤ u·u_n. All partition functions use w; normalizations cancel.
* Z(N₁,…,N₄) is the torus with those even sides. Read along direction i, Z = Tr T^{N_i} with T = M^{1/2}EM^{1/2} on the slice, M the product of w over slice plaquettes and E the convolution by w on each link. On a spin network with labels n_l, e_s = Π u_{n_l} ≤ u^{E(s)}, E(s) = Σ n_l.
* κ = c₀(2β)/c₀(β)²; since w_β² = κw_{2β}, the integral of M² is a power of κ times Z of the slice at coupling 2β.

## 1. The recursion uses one defect

Let d_i(n) = 2 log Z(n) − log Z(D_i n) ≥ 0, where D_i doubles side i.

* *Same direction.* d_i(D_i n) ≤ g(d_i(n)), g(s) = −log(1 − ½(e^s − 1)²).
* *Another direction.* d_i(D_j n) = 2d_i(n) + d_j(D_i n) − 2d_j(n) ≤ 2d_i(n) + d_j(D_i n).

Let w_N = 2 log Z(N,2N,2N,2N) − log Z((2N)⁴). Doubling the four sides in turn and using permutation symmetry gives w_{2N} ≤ ρ(w_N) with ρ(w) ≈ 32w² near zero. If w₀ := 2 log Z(4,4,4,2) − log Z(4,4,4,4) < 0.0193, then w_{2^{k+1}} → 0 doubly exponentially, and the purity bound turns this into λ₁/λ₀ ≤ e^{−0.12} on every slice.

## 2. Lower bound for Z(4⁴)

**Lemma 1.** For u ≤ ½ and a slice plaquette q, the integral of χ₁(q)M is at least 2u∫M. *Proof.* Read in a direction contained in q. The insertion replaces E on one link by the convolution with wχ₁, whose coefficients c_n = [n u_{n−1} + (n+2)u_{n+1}]/(n+1) satisfy c_n ≥ 2u·u_n. Hence E⁽ˡ⁾ ≥ 2uE, both commute with gauge transformations, and Tr(XY) ≥ 0 for X, Y ≥ 0. ∎

A trial vector with the vacuum and the plaquette states gives log Z(4⁴) ≥ 16 log(1 + 64u⁶) + 4 log(1 + 768u⁶).

## 3. From Z(4,4,4,2) to the 2⁴ torus through twists

For τ in {0,1}⁶ let Z[τ] flip the sign of U_p on one stack of plaquettes in each plane with τ_ij = 1. Read along i, planes containing i act as a centre transformation and the others twist M. With P_e the projector on electric flux e and W_i(e;m)(n) = Tr(P_eT_m^{n_i}) ≥ 0, Z[τ] = Σ_e(−1)^{e·τ_i}W_i(e;m).

* **(D)** W_i(e;m)(2t) ≤ W_i(e;m)(t)².
* **(C)** Change of direction: W_i(σ_ij,σ_ik,σ_il; τ_jk,τ_jl,τ_kl) = ¼Σ_{τ_ik,τ_il}(−1)^{σ_ikτ_ik+σ_ilτ_il}Σ_{σ_jk,σ_jl}(−1)^{σ_jkτ_jk+σ_jlτ_jl}W_j(σ_ij,σ_jk,σ_jl; τ_ik,τ_il,τ_kl).

Alternating (D) and (C) from 2⁴ to (4,2,2,2), (4,4,2,2) and (4,4,4,2) yields **Z(4,4,4,2) ≤ A₀² + A₁² + 6A_s²**, where A₀, A₁, A_s are explicit in terms of upper bounds for the sectors on 2⁴ and lower bounds for the slice integrals. The exact formulas are the definitions `V`, `S` and the theorem `cota` in [Torsiones.lean](seed/Torsiones.lean).

## 4. Sector bounds on 2⁴

The slice is 2³, with 24 links. In the neutral sector the vacuum and the states with E = 4 (24 plaquettes, 18 pairs of parallel lines, 12 doubly wound lines) are treated explicitly. The rest uses:

* **Lemma 2** (trivial case of Araki–Lieb–Thirring): Tr(ABAB) ≤ Tr(A²B²) for A, B ≥ 0.
* **Lemma 3.** For labels n, Σ_ι|ψ_{n,ι}(U)|² ≤ Π_l(n_l+1)·Π_x(dim Inv_x)^{1/2}. *Proof.* The torus is bipartite; write the left side as Π(n_l+1)⟨Φ_A, ŨΦ_B⟩ with Ũ unitary and ‖Φ_A‖² = Π_{x∈A}dim Inv_x. ∎ With external charges of label j_x the factor is (dim Inv_x/(j_x+1))^{1/2}.
* **Lemma 4** (tail). Σ_nB_ny^{E(n)} ≤ v(y)^{2^{d−1}}, v(y) = ∫(Σ_n(n+1)yⁿχ_n)^{2d}dg.

Sums with E ≤ 10 on 2³ and E ≤ 13 on 2² are counted exactly ([tables](seed/tablas)). Integrals on 2³ are bounded in the same way from 2², where every series is one-dimensional. The complete list of formulas, in Spanish, is in [seed/SEMILLA_4D.md](seed/SEMILLA_4D.md), sections 4 and 5; [seed/semilla4d.py](seed/semilla4d.py) evaluates them.

## 5. Computation

`semilla4d.py` evaluates all bounds with outward-rounded intervals. Logarithm and exponential use series with a bounded remainder. All 1280 cells covering (0, 0.64] give w₀ < 0.0193; the worst is 0.0192620.

## 6. What Lean checks, and what it does not

Lean 4.27.0, no Mathlib, no `sorry`; axioms propext, Classical.choice and Quot.sound.

| Checked | File |
|---|---|
| The recursion for infinitely many eigenvalues, induction on size and λ₁² ≤ 0.783λ₀² on every slice of side 4·2^k | [Brecha.lean](seed/Brecha.lean) |
| Formula (C) with all signs, and Z(4,4,4,2) ≤ A₀² + A₁² + 6A_s² | [Torsiones.lean](seed/Torsiones.lean) |
| Exact integer arithmetic from the sector bounds to Z(4,4,4,2)² ≤ 1.01945·Z(4,4,4,4), on 28 cells covering (0, 0.64] | [Cuenta.lean](seed/Cuenta.lean) |
| One theorem joining the three | [Semilla.lean](seed/Semilla.lean) |

**The final Lean theorem is conditional.** Its hypotheses are: the spectral representation of every Z in every direction; the twisted readings, their positivity and (D); **the numerical sector bounds of section 4**, which come from the Python program; and the lower bound of section 2. The third is where an error would most likely hide.

Outside Lean: the eight counting tables were recomputed by two other programs. The twisted readings were tested on an exactly solvable model, Z₂ gauge theory on 2⁴ with all 64 twists ([lecturas_z2.cpp](seed/lecturas_z2.cpp)), with a control that fails when two twists are misplaced. On the same model [sectores_z2.cpp](seed/sectores_z2.cpp) compares the decomposition of section 4 with exact values: the counts 24, 18 and 4 are reproduced and the bound holds in all 192 cases. This tests the structure of the formula, not its SU(2) numbers. Monte Carlo at β = 0.64 is compatible with the sector bounds; for three units of flux it lacks the resolution to test them.

## 7. Where it breaks

At β = 0.66 the bound gives w₀ ≤ 0.028, above the fixed point 0.0232 of ρ. Removing the main loss on 2⁴ altogether would move the end to β ≈ 0.70. Simulation places the crossing of the criterion with this seed near β = 1.3, so no sharper estimate at this size can pass that point. The continuum is at β → ∞ and needs seeds whose side grows without bound in lattice units. This result does not by itself bring the physical gap closer.

## Reproduce

From `F21/seed`, with Python 3.12 or later and Lean 4.27.0:

~~~sh
python semilla4d.py 0.64 1280 4
python verifica_lean.py /path/to/lean        # add "tablas" to repeat the counts
g++ -O3 -o lecturas_z2 lecturas_z2.cpp && ./lecturas_z2 0.4
~~~

**The most useful review** would be an independent derivation of the sector bounds of section 4 or a counterexample to any of them at β = 0.64.
