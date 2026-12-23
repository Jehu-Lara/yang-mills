# A volume-uniform gap for 4D SU(2) lattice gauge theory at strong coupling, fully checked in Lean

**Scope.** Fixed lattice, strong coupling, periodic cubes of side 4·2^k. **Nothing here concerns the continuum limit, the Clay problem or inequality (15).** The proof was written by an AI model. Lean checks every step; no human has checked that the statement says what is intended.

Wilson weight w(U) = exp(β · ½ Re tr U), G = SU(2), 0 < β ≤ 1/5. T is the transfer matrix on the periodic cube of side n = 4·2^k, with temporal links integrated over Haar measure.

* **`brecha_SU2`.** For every k there are λ > 0 and a continuous φ > 0 with ∫φ² = 1 and Tφ = λφ, such that ‖Tf‖ ≤ 0.885 λ‖f‖ for every f in L² with ∫fφ = 0. The constant does not depend on k.
* **`particion_es_traza`.** The partition function of the n × m³ torus is Tr Tⁿ, for n ≥ 2.
* **`correlaciones_SU2`.** For continuous A, B on single time slices at distance t ≥ 1, the connected correlation, written with φ, is at most 0.885^t ‖A‖₂‖B‖₂, with the same constant in every cube.

`#print axioms` reports propext, Classical.choice and Quot.sound. There is no `sorry`, no `native_decide` and no added axiom.

**Proof in brief.** Cauchy–Schwarz and Cauchy–Binet give two inequalities between traces of powers of a symmetric kernel. Slicing gives Z = Tr Tⁿ. For β ≤ 1/5 a path count and positive type give Z(2·4³)² ≤ 1.01945·Z(4⁴). A recursion in the size, whose idea is not ours (see the [main note](../strong_coupling_gap.md)), carries that to every cube. The dominant eigenvector comes from compactness and positivity, and the gap from a Bessel inequality.

**Range.** Not a record outside proof assistants: see the main note. Among complete formal proofs for the four-dimensional lattice that we found, the largest range for SU(2) was 1/12 on periodic boxes and about 0.108 on open boxes (zxpeng2007/yang-mills-lean4-phase1, which covers every SU(N)). Not finding a larger one is not evidence that none exists.

**Check it.** Lean 4.27.0, Mathlib v4.27.0:

~~~sh
lake exe cache get
lake build
~~~

`Controles.lean` alters the statement: the original passes; β ≤ 2/5, the constant 0.88, and dropping ∫fφ = 0 each fail, as they should.
