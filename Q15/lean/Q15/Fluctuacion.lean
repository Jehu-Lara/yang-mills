/-
Q15 · Parte 8. La versión infinitesimal, sin señal de comparación ni constante de normalización.
`media` es la energía media con peso `e^{-tE}` y `varianza` su varianza. Si `t² Var_t(E) ≤ p` para todo `t ≥ t₀`
y `t₀ ⟨E⟩_{t₀} > p` en ese único tiempo, no hay energías por debajo de `⟨E⟩_{t₀} - p/t₀`.
En el campo de Maxwell libre los dos números valen 8: es el caso marginal.
`varianza_da_quince`: la cota de la varianza, por sí sola, ya da (15).
-/
import Q15.Senal
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Q15
open Real Filter Topology MeasureTheory Set ProbabilityTheory
variable {ν : Measure ℝ}

/-- Energía media con peso `e^{-tE}`. -/
noncomputable def media (ν : Measure ℝ) (t : ℝ) : ℝ := (∫ E, E * exp (-(t * E)) ∂ν) / Q ν t

/-- Varianza de la energía con peso `e^{-tE}`. -/
noncomputable def varianza (ν : Measure ℝ) (t : ℝ) : ℝ := (∫ E, E ^ 2 * exp (-(t * E)) ∂ν) / Q ν t - media ν t ^ 2

/-- Si la señal decae como `e^{-tM}` a lo largo de tiempos que crecen sin límite, no hay energías por debajo de `M`. -/
theorem decae_da_brecha (h : Senal ν) {M A t₀ : ℝ} (ht : 0 < t₀) (dec : ∀ t, t₀ ≤ t → Q ν t ≤ A * exp (-(t * M))) :
    ν (Iio M) = 0 := by
  have cero : ∀ ε, 0 < ε → ν (Iic (M - ε)) = 0 := by
    intro ε he
    have hf := h.finito (M - ε)
    by_contra hne
    set a := ν.real (Iic (M - ε)) with ha
    have a0 : 0 < a := ENNReal.toReal_pos hne hf.ne
    obtain ⟨t, htt, hi⟩ := ((eventually_ge_atTop t₀).and ((tendsto_id.atTop_mul_const he).eventually_gt_atTop (A / a))).exists
    simp only [id] at hi
    have h1 := (h.abajo (ε := M - ε) (ht.trans_le htt)).trans (dec t htt)
    have e : exp (-(t * (M - ε))) = exp (t * ε) * exp (-(t * M)) := by rw [← exp_add]; congr 1; ring
    rw [e] at h1
    have h2 : a * exp (t * ε) ≤ A := by
      refine le_of_mul_le_mul_right ?_ (exp_pos (-(t * M)))
      calc _ = exp (t * ε) * exp (-(t * M)) * a := by ring
        _ ≤ _ := h1
    have h3 := add_one_le_exp (t * ε)
    rw [div_lt_iff₀ a0] at hi
    nlinarith
  have : Iio M = ⋃ n : ℕ, Iic (M - 1 / ((n:ℝ) + 1)) := by
    ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this, measure_iUnion_null_iff]
  exact fun n => cero _ (by positivity)

theorem Q_mgf : Q ν = mgf (fun E => -E) ν := by
  ext t; simp only [Q, mgf, mul_neg]

theorem Senal.dentro (h : Senal ν) {t : ℝ} (ht : 0 < t) : t ∈ interior (integrableExpSet (fun E => -E) ν) := by
  refine interior_maximal (s := integrableExpSet (fun E => -E) ν) (t := Ioi 0) (fun s hs => ?_) isOpen_Ioi ht
  have := h.fin s hs
  simpa only [integrableExpSet, mem_setOf_eq, mul_neg] using this

/-- `(-log Q)' = ⟨E⟩`. -/
theorem deriva_log (h : Senal ν) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => -log (Q ν t)) (media ν t) t := by
  have h1 := hasDerivAt_mgf (h.dentro ht)
  have h2 := (h1.log (by rw [← Q_mgf]; exact (h.Q_pos ht).ne')).neg
  rw [← Q_mgf] at h2
  convert h2 using 1
  unfold media
  rw [← neg_div, ← integral_neg]
  congr 1
  refine integral_congr_ae (.of_forall fun E => ?_)
  simp only [mul_neg]; ring

/-- `⟨E⟩' = -Var`. -/
theorem deriva_media (h : Senal ν) {t : ℝ} (ht : 0 < t) : HasDerivAt (media ν) (-varianza ν t) t := by
  have hq := (h.Q_pos ht).ne'
  have h1 := hasDerivAt_mgf (h.dentro ht)
  have h2 := hasDerivAt_integral_pow_mul_exp_real (h.dentro ht) 1
  rw [← Q_mgf] at h1
  have h3 := (h2.div h1 hq).neg
  have e1 : ∀ s, (∫ E, (-E) ^ 1 * exp (s * -E) ∂ν) = -∫ E, E * exp (-(s * E)) ∂ν := by
    intro s; rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun E => ?_)
    simp only [mul_neg]; ring
  have e2 : (∫ E, (-E) ^ (1 + 1) * exp (t * -E) ∂ν) = ∫ E, E ^ 2 * exp (-(t * E)) ∂ν := by
    refine integral_congr_ae (.of_forall fun E => ?_)
    simp only [mul_neg]; ring
  have e3 : (∫ E, -E * exp (t * -E) ∂ν) = -∫ E, E * exp (-(t * E)) ∂ν := by
    have := e1 t; simpa using this
  simp only [e1, e2, e3] at h3
  convert h3 using 1
  · ext s; simp only [media, Pi.neg_apply, Pi.div_apply]; ring
  · unfold varianza media
    generalize (∫ E, E ^ 2 * exp (-(t * E)) ∂ν) = a
    generalize (∫ E, E * exp (-(t * E)) ∂ν) = b
    field_simp

/-- **Media contra fluctuación.** -/
theorem media_contra_varianza (h : Senal ν) {p t₀ : ℝ} (hp : 0 ≤ p) (ht : 0 < t₀)
    (hv : ∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) : ν (Iio (media ν t₀ - p / t₀)) = 0 := by
  set s := media ν t₀ - p / t₀ with hs
  have pos : ∀ t ∈ Ici t₀, 0 < t := fun t h => ht.trans_le h
  -- `⟨E⟩ - p/t` no decrece
  have d1 : ∀ t ∈ Ici t₀, HasDerivAt (fun t => media ν t - p / t) (-varianza ν t + p / t ^ 2) t := by
    intro t htt
    have := (deriva_media h (pos t htt)).sub ((hasDerivAt_inv (pos t htt).ne').const_mul p)
    convert this using 1
    simp only [div_eq_mul_inv]; ring
  have mono : MonotoneOn (fun t => media ν t - p / t) (Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t htt => (d1 t htt).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t htt => (d1 t (interior_subset htt)).differentiableAt.differentiableWithinAt
    · intro t htt
      have htt' := interior_subset htt
      rw [(d1 t htt').deriv]
      have t2 : 0 < t ^ 2 := pow_pos (pos t htt') 2
      have : varianza ν t ≤ p / t ^ 2 := by rw [le_div_iff₀ t2, mul_comm]; exact hv t htt'
      linarith
  -- `-log Q - p log t` crece al menos con pendiente `s`
  have d2 : ∀ t ∈ Ici t₀, HasDerivAt (fun t => -log (Q ν t) - p * log t) (media ν t - p / t) t := by
    intro t htt
    have := (deriva_log h (pos t htt)).sub ((hasDerivAt_log (pos t htt).ne').const_mul p)
    convert this using 1
  have crece : ∀ t, t₀ ≤ t → s * (t - t₀) ≤ (-log (Q ν t) - p * log t) - (-log (Q ν t₀) - p * log t₀) := by
    intro t htt
    refine (convex_Ici t₀).mul_sub_le_image_sub_of_le_deriv (f := fun t => -log (Q ν t) - p * log t)
      (fun x hx => (d2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      t₀ self_mem_Ici t htt htt
    rw [(d2 x (interior_subset hx)).deriv]
    exact mono self_mem_Ici (interior_subset hx) (interior_subset hx)
  refine decae_da_brecha h (A := Q ν t₀ * exp (t₀ * s)) ht fun t htt => ?_
  have q0 := h.Q_pos ht
  have qt := h.Q_pos (ht.trans_le htt)
  have l : p * log t₀ ≤ p * log t := mul_le_mul_of_nonneg_left (log_le_log ht htt) hp
  have := crece t htt
  rw [← log_le_log_iff qt (by positivity), log_mul (by positivity) (exp_pos _).ne', log_mul q0.ne' (exp_pos _).ne',
    log_exp, log_exp]
  nlinarith

/-- Con un borde `M`, la energía media nunca baja de `M`. -/
theorem media_ge (h : Senal ν) {M t : ℝ} (hM : ν (Iio M) = 0) (ht : 0 < t) : M ≤ media ν t := by
  unfold media
  rw [le_div_iff₀ (h.Q_pos ht), Q, ← integral_const_mul]
  have hi : Integrable (fun E => E * exp (-(t * E))) ν := by
    have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (h.dentro ht) 1
    refine this.neg.congr (.of_forall fun E => ?_)
    simp only [Pi.neg_apply, mul_neg]; ring
  refine integral_mono_ae ((h.fin t ht).const_mul M) hi ?_
  have : ∀ᵐ E ∂ν, M ≤ E := by rw [ae_iff]; simpa [not_le, Iio] using hM
  filter_upwards [this] with E hE
  exact mul_le_mul_of_nonneg_right hE (exp_pos _).le

/-- **Forma exacta.** Que en algún tiempo la media supere a todas las fluctuaciones posteriores equivale a que haya
brecha y la fluctuación quede acotada. -/
theorem media_contra_varianza_exacta (h : Senal ν) :
    (∃ p t₀, 0 ≤ p ∧ 0 < t₀ ∧ (∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) ∧ p < t₀ * media ν t₀) ↔
      (∃ M, 0 < M ∧ ν (Iio M) = 0) ∧ ∃ p t₀, 0 < t₀ ∧ ∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p := by
  constructor
  · rintro ⟨p, t₀, hp, ht, hv, hg⟩
    refine ⟨⟨media ν t₀ - p / t₀, ?_, media_contra_varianza h hp ht hv⟩, p, t₀, ht, hv⟩
    rw [sub_pos, div_lt_iff₀ ht, mul_comm]; exact hg
  · rintro ⟨⟨M, M0, hM⟩, p, t₀, ht, hv⟩
    obtain ⟨t, htt, hi⟩ := ((eventually_ge_atTop t₀).and
      ((tendsto_id.atTop_mul_const M0).eventually_gt_atTop (max p 0))).exists
    simp only [id] at hi
    have t0 := ht.trans_le htt
    exact ⟨max p 0, t, le_max_right _ _, t0, fun u hu => (hv u (htt.trans hu)).trans (le_max_left _ _),
      hi.trans_le (mul_le_mul_of_nonneg_left (media_ge h hM t0) t0.le)⟩

/-- Con `t² Var_t(E) ≤ p` desde `t₀`, la función `-log Q - p log t` es convexa a partir de `t₀`. -/
theorem convexa (h : Senal ν) {p t₀ : ℝ} (ht : 0 < t₀) (hv : ∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) :
    ConvexOn ℝ (Ici t₀) (fun t => -log (Q ν t) - p * log t) := by
  have pos : ∀ t ∈ Ici t₀, 0 < t := fun t h => ht.trans_le h
  have d1 : ∀ t ∈ Ici t₀, HasDerivAt (fun t => media ν t - p / t) (-varianza ν t + p / t ^ 2) t := by
    intro t htt
    have := (deriva_media h (pos t htt)).sub ((hasDerivAt_inv (pos t htt).ne').const_mul p)
    convert this using 1
    simp only [div_eq_mul_inv]; ring
  have d2 : ∀ t ∈ Ici t₀, HasDerivAt (fun t => -log (Q ν t) - p * log t) (media ν t - p / t) t := by
    intro t htt
    have := (deriva_log h (pos t htt)).sub ((hasDerivAt_log (pos t htt).ne').const_mul p)
    convert this using 1
  have mono : MonotoneOn (fun t => media ν t - p / t) (Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t htt => (d1 t htt).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun t htt => (d1 t (interior_subset htt)).differentiableAt.differentiableWithinAt
    · intro t htt
      have htt' := interior_subset htt
      rw [(d1 t htt').deriv]
      have t2 : 0 < t ^ 2 := pow_pos (pos t htt') 2
      have : varianza ν t ≤ p / t ^ 2 := by rw [le_div_iff₀ t2, mul_comm]; exact hv t htt'
      linarith
  refine MonotoneOn.convexOn_of_deriv (convex_Ici _) (fun t htt => (d2 t htt).continuousAt.continuousWithinAt)
    (fun t htt => (d2 t (interior_subset htt)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(d2 x (interior_subset hx)).deriv, (d2 y (interior_subset hy)).deriv]
  exact mono (interior_subset hx) (interior_subset hy) hxy

/-- **Acotar la varianza da (15).** Si `t² Var_t(E) ≤ q` para todo `t ≥ S`, vale (15) con ese `q` y la constante
`q log (1 + T/S)`. -/
theorem varianza_da_quince (h : Senal ν) {q S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (hv : ∀ t, S ≤ t → t ^ 2 * varianza ν t ≤ q) : Quince q (coste (Q ν) S T) (q * log (1 + T / S)) := by
  have K0 : 0 ≤ q * log (1 + T / S) := mul_nonneg hq (log_nonneg (by have := div_pos hT hS; linarith))
  have cx := convexa h hS hv
  intro n _
  have term : ∀ j ∈ Finset.Icc 1 n, exceso q (coste (Q ν) S T) j / ((j:ℝ) + 2) ≤
      q * log (1 + T / S) * (1 / ((j:ℝ) + 2)) := by
    intro j _
    set u := T * 2 ^ j with hu
    have u0 : 0 < u := by positivity
    have c := cx.2 (show S ∈ Ici S from self_mem_Ici) (show S + 2 * u ∈ Ici S by simp only [mem_Ici]; linarith)
      (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at c
    have m : 1 / 2 * S + 1 / 2 * (S + 2 * u) = S + u := by ring
    rw [m] at c
    have a1 := h.Q_pos hS
    have a2 := h.Q_pos (show 0 < S + u by positivity)
    have a3 := h.Q_pos (show 0 < S + 2 * u by positivity)
    have e : coste (Q ν) S T j = log (Q ν S) + log (Q ν (S + 2 * u)) - 2 * log (Q ν (S + u)) := by
      unfold coste; rw [log_div (by positivity) (by positivity), log_mul a1.ne' a3.ne', log_pow]; push_cast; ring
    have l1 : log (S + u) ≤ log (S + 2 * u) := log_le_log (by positivity) (by linarith)
    have l2 : log (S + u) ≤ log S + log (1 + T / S) + j * log 2 := by
      rw [← log_pow, ← log_mul hS.ne' (by positivity), ← log_mul (by positivity) (by positivity)]
      refine log_le_log (by positivity) ?_
      have p1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have : S * (1 + T / S) * 2 ^ j = S * 2 ^ j + u := by rw [hu]; field_simp
      rw [this]; nlinarith
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have b1 := mul_le_mul_of_nonneg_left l1 hq
    have b2 := mul_le_mul_of_nonneg_left l2 hq
    have : exceso q (coste (Q ν) S T) j ≤ q * log (1 + T / S) := by
      refine max_le ?_ K0
      rw [e]; nlinarith
    calc _ ≤ q * log (1 + T / S) / ((j:ℝ) + 2) := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pesos_arriba n) K0

end Q15
