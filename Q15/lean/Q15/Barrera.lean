/-
Q15 · Parte 3. Dos consecuencias.
`sin_constante_de_escala`: si el límite a distancia corta no tiene brecha, ninguna constante de (15) sirve a toda escala.
`brecha_da_quince` y `equivalencia`: con un orden de filtro libre, (15) equivale a brecha más umbral de orden finito.
-/
import Q15.Senal

namespace Q15
open Real Filter Topology MeasureTheory Set

/-- **Barrera de escala.** `Qs s` son las señales reescaladas y convergen punto a punto a la de `ν₀`.
Si `ν₀` cumple (14) y no tiene brecha, para cada `C` la desigualdad (15) falla en toda escala bastante pequeña.
No se supone nada sobre el exponente ni sobre la dinámica. -/
theorem sin_constante_de_escala {ι : Type*} {F : Filter ι} {ν₀ : Measure ℝ} (h : Senal ν₀) {q : ℝ} (hq : 1 ≤ q)
    (h14 : Catorce q ν₀) (h0 : ∀ M, 0 < M → ν₀ (Iio M) ≠ 0) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) {Qs : ι → ℝ → ℝ}
    (lim : ∀ t, 0 < t → Tendsto (fun s => Qs s t) F (𝓝 (Q ν₀ t))) (C : ℝ) :
    ∀ᶠ s in F, ¬ Quince q (coste (Qs s) S T) C := by
  by_contra hno
  have hfr : ∃ᶠ s in F, Quince q (coste (Qs s) S T) C := hno
  have hc : ∀ j, Tendsto (fun s => coste (Qs s) S T j) F (𝓝 (coste (Q ν₀) S T j)) := by
    intro j
    have a := h.Q_pos hS
    have b := h.Q_pos (show 0 < S + T * 2 ^ j by positivity)
    have c := h.Q_pos (show 0 < S + 2 * (T * 2 ^ j) by positivity)
    unfold coste
    refine Tendsto.log ?_ (by positivity)
    exact ((lim _ hS).mul (lim _ (by positivity))).div ((lim _ (by positivity)).pow 2) (by positivity)
  have h15 : Quince q (coste (Q ν₀) S T) C := by
    intro n hn
    have ht : Tendsto (fun s => ∑ j ∈ Finset.Icc 1 n, exceso q (coste (Qs s) S T) j / ((j:ℝ) + 2)) F
        (𝓝 (∑ j ∈ Finset.Icc 1 n, exceso q (coste (Q ν₀) S T) j / ((j:ℝ) + 2))) := by
      refine tendsto_finset_sum _ fun j _ => ?_
      unfold exceso
      exact ((((hc j).sub_const _).sub_const _).max tendsto_const_nhds).div_const _
    exact le_of_tendsto_of_frequently ht (hfr.mono fun s hs => hs n hn)
  obtain ⟨M, hM, hz⟩ := quince_da_brecha h hq h14 hS hT h15
  exact h0 M hM hz

/-- Umbral de orden `a`: cerca del borde `M` hay al menos masa `c x^a`. -/
def Umbral (ν : Measure ℝ) (M c a : ℝ) : Prop := ∀ x, 0 < x → x ≤ 1 → c * x ^ a ≤ ν.real (Iic (M + x))

theorem Senal.arriba (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    Q ν (s + u) ≤ exp (-(M * u)) * Q ν s := by
  unfold Q
  rw [← integral_const_mul]
  refine integral_mono_ae (h.fin _ (by linarith)) ((h.fin s hs).const_mul _) ?_
  have : ∀ᵐ E ∂ν, M ≤ E := by rw [ae_iff]; simpa [not_le, Iio] using hM
  filter_upwards [this] with E hE
  rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)

/-- Una brecha con umbral de orden `a` cumple (15) para todo `q ≥ a`, con alguna constante. -/
theorem brecha_da_quince (h : Senal ν) {M c a q : ℝ} (hM : ν (Iio M) = 0) (hc : 0 < c)
    (hu : Umbral ν M c a) (hq : a ≤ q) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    ∃ C, Quince q (coste (Q ν) S T) C := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  -- cota inferior de la señal
  set A := S + T with hA
  have A0 : 0 < A := by positivity
  set B := 1 + A with hB
  have B1 : 1 ≤ B := by linarith
  have low : ∀ j : ℕ, log c - (S + T * 2 ^ j) * M - 1 - a * (log B + j * log 2) ≤ log (Q ν (S + T * 2 ^ j)) := by
    intro j
    set u := S + T * 2 ^ j with hu'
    have p1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have u0 : 0 < u := by positivity
    have uB : u ≤ B * 2 ^ j := by rw [hu', hB, hA]; nlinarith
    have w0 : 0 < B * 2 ^ j := by positivity
    have w1 : 1 ≤ B * 2 ^ j := one_le_mul_of_one_le_of_one_le B1 p1
    set x := 1 / (B * 2 ^ j) with hx
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1 := by rw [hx, div_le_one w0]; exact w1
    have h1 := h.abajo (ε := M + x) u0
    have h2 := hu x x0 x1
    have h3 : exp (-(u * (M + x))) * (c * x ^ a) ≤ Q ν u := (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans h1
    have h4 := log_le_log (by positivity) h3
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_mul hc.ne' (by positivity), log_rpow x0, hx,
      one_div, log_inv, log_mul (by positivity) (by positivity), log_pow] at h4
    have h5 : u * (B * 2 ^ j)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one w0]; exact uB
    nlinarith
  set K := |log (Q ν S) + M * S - log c + 1 + a * log B| with hK
  refine ⟨K, fun n hn => ?_⟩
  have term : ∀ j ∈ Finset.Icc 1 n, exceso q (coste (Q ν) S T) j / ((j:ℝ) + 2) ≤ K * (1 / ((j:ℝ) + 2)) := by
    intro j _
    have h1 := low j
    have Qs := h.Q_pos hS
    have Qt := h.Q_pos (show 0 < S + T * 2 ^ j by positivity)
    have h2 := h.arriba hM (show 0 < S + T * 2 ^ j by positivity) (show 0 ≤ T * 2 ^ j by positivity)
    have es : S + T * 2 ^ j + T * 2 ^ j = S + 2 * (T * 2 ^ j) := by ring
    rw [es] at h2
    have h3 := log_le_log (h.Q_pos (by positivity)) h2
    rw [log_mul (exp_pos _).ne' Qt.ne', log_exp] at h3
    have e := coste_eq (q := Q ν) hS hT (fun t ht => h.Q_pos ht) j
    have e' : S + T * 2 ^ (j + 1) = S + 2 * (T * 2 ^ j) := by ring
    unfold nivelQ at e; rw [e'] at e
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have jl : 0 ≤ (j:ℝ) * log 2 := by positivity
    have h6 : a * (j * log 2) ≤ q * (j * log 2) := mul_le_mul_of_nonneg_right hq jl
    have h7 : exceso q (coste (Q ν) S T) j ≤ K := by
      refine max_le ?_ (abs_nonneg _)
      have := le_abs_self (log (Q ν S) + M * S - log c + 1 + a * log B)
      rw [e, hK]; nlinarith
    calc _ ≤ K / ((j:ℝ) + 2) := div_le_div_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pesos_arriba n) (abs_nonneg _)

end Q15
