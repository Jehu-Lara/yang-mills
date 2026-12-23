/-
Q15 · Parte 2. La señal como transformada de Laplace de una medida de energías.
`quince_da_brecha`: la integrabilidad (14) y la desigualdad (15) dan un borde positivo.
-/
import Q15.Prefijos
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Layercake

namespace Q15
open Real Filter Topology MeasureTheory Set

/-- Correlación reflejada: `Q(t) = ∫ e^{-tE} dν(E)`. -/
noncomputable def Q (ν : Measure ℝ) (t : ℝ) : ℝ := ∫ E, exp (-(t * E)) ∂ν

/-- El coste de la escala `t_j = T 2^j`: `log [Q(S) Q(S+2t_j) / Q(S+t_j)^2]`. -/
noncomputable def coste (q : ℝ → ℝ) (S T : ℝ) (j : ℕ) : ℝ :=
  log (q S * q (S + 2 * (T * 2 ^ j)) / q (S + T * 2 ^ j) ^ 2)

/-- Una medida de energías: no nula, sin energías negativas y con Laplace finita a todo tiempo positivo.
La masa total puede ser infinita, como en un campo con singularidad a distancia corta. -/
structure Senal (ν : Measure ℝ) : Prop where
  pos : ν (Iio 0) = 0
  fin : ∀ t, 0 < t → Integrable (fun E => exp (-(t * E))) ν
  ne : ν ≠ 0

/-- La integrabilidad (14) con exponente `q`. -/
def Catorce (q : ℝ) (ν : Measure ℝ) : Prop := IntegrableOn (fun t => t ^ (q - 1) * Q ν t) (Ioi 1)

variable {ν : Measure ℝ}

theorem Senal.ae (h : Senal ν) : ∀ᵐ E ∂ν, 0 ≤ E := by
  rw [ae_iff]; simpa [not_le, Iio] using h.pos

theorem Senal.Q_pos (h : Senal ν) {t : ℝ} (ht : 0 < t) : 0 < Q ν t := by
  haveI : NeZero ν := ⟨h.ne⟩
  exact integral_exp_pos (h.fin t ht)

theorem Senal.anti (h : Senal ν) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : Q ν t ≤ Q ν s := by
  refine integral_mono_ae (h.fin t (hs.trans_le hst)) (h.fin s hs) ?_
  filter_upwards [h.ae] with E hE
  exact exp_le_exp.mpr (by nlinarith)

/-- Peso de las energías hasta `ε`, por debajo. -/
theorem Senal.abajo (h : Senal ν) {u ε : ℝ} (hu : 0 < u) :
    exp (-(u * ε)) * ν.real (Iic ε) ≤ Q ν u := by
  have := mul_meas_ge_le_integral_of_nonneg (μ := ν) (f := fun E => exp (-(u * E)))
    (Eventually.of_forall fun E => (exp_pos _).le) (h.fin u hu) (exp (-(u * ε)))
  have e : {x : ℝ | exp (-(u * ε)) ≤ exp (-(u * x))} = Iic ε := by
    ext x; simp only [mem_setOf_eq, exp_le_exp, mem_Iic]
    constructor
    · intro h1; exact le_of_mul_le_mul_left (by linarith) hu
    · intro h1; nlinarith
  rw [e] at this; exact this

theorem Senal.finito (h : Senal ν) (ε : ℝ) : ν (Iic ε) < ⊤ := by
  have := (h.fin 1 one_pos).measure_ge_lt_top (ε := exp (-(1 * ε))) (exp_pos _)
  refine lt_of_le_of_lt (measure_mono ?_) this
  intro x hx
  simp only [mem_setOf_eq, Real.norm_eq_abs, abs_exp, mem_Iic] at hx ⊢
  exact exp_le_exp.mpr (by linarith)

/-- `ℓ_j = log Q(S) - log Q(S+t_j)`. -/
noncomputable def nivelQ (q : ℝ → ℝ) (S T : ℝ) (j : ℕ) : ℝ := log (q S) - log (q (S + T * 2 ^ j))

theorem coste_eq {q : ℝ → ℝ} {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (hq : ∀ t, 0 < t → 0 < q t) (j : ℕ) :
    coste q S T j = 2 * nivelQ q S T j - nivelQ q S T (j + 1) := by
  have a := hq S hS
  have b := hq (S + T * 2 ^ j) (by positivity)
  have c := hq (S + 2 * (T * 2 ^ j)) (by positivity)
  unfold coste nivelQ
  rw [log_div (mul_pos a c).ne' (by positivity), log_mul a.ne' c.ne', log_pow]
  have : S + T * 2 ^ (j + 1) = S + 2 * (T * 2 ^ j) := by ring
  rw [this]; push_cast; ring

/-- Sin borde positivo, el resto del telescopio se hace pequeño. -/
theorem Senal.resto (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (h0 : ∀ M, 0 < M → ν (Iio M) ≠ 0) (n : ℕ) :
    ∃ m : ℕ, ∀ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ m * nivelQ (Q ν) S T (j + m) ≤ 1 := by
  set ε := 1 / (2 * T * 2 ^ n) with hε
  have ε0 : 0 < ε := by positivity
  set a := ν.real (Iic ε) with ha
  have a0 : 0 < a := by
    refine ENNReal.toReal_pos ?_ (h.finito ε).ne
    exact fun hz => h0 ε ε0 (measure_mono_null Iio_subset_Iic_self hz)
  set K := |log (Q ν S) + S * ε - log a| with hK
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m * K ≤ 1 / 2 := by
    have : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * K) atTop (𝓝 (0 * K)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const K
    rw [zero_mul] at this
    exact ((this.eventually_lt_const (show (0:ℝ) < 1 / 2 by norm_num)).exists).imp fun _ h => h.le
  refine ⟨m, fun j hj => ?_⟩
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have u0 : 0 < S + T * 2 ^ (j + m) := by positivity
  have h1 := h.abajo (ε := ε) u0
  have h2 : -((S + T * 2 ^ (j + m)) * ε) + log a ≤ log (Q ν (S + T * 2 ^ (j + m))) := by
    have := log_le_log (by positivity) h1
    rwa [log_mul (exp_pos _).ne' a0.ne', log_exp] at this
  have h3 : nivelQ (Q ν) S T (j + m) ≤ K + T * 2 ^ (j + m) * ε := by
    have := le_abs_self (log (Q ν S) + S * ε - log a)
    unfold nivelQ; rw [hK]; linarith
  have p0 : (0:ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have h4 : (1 / 2 : ℝ) ^ m * (T * 2 ^ (j + m) * ε) ≤ 1 / 2 := by
    have e1 : (1 / 2 : ℝ) ^ m * (T * 2 ^ (j + m) * ε) = T * 2 ^ j * ε := by
      rw [pow_add]
      have : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((1 / 2 : ℝ) ^ m * 2 ^ m) * (T * 2 ^ j * ε) := by ring
        _ = _ := by rw [this, one_mul]
    have e2 : (2:ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hjn
    have e3 : T * 2 ^ n * ε = 1 / 2 := by rw [hε]; field_simp
    rw [e1]
    calc T * 2 ^ j * ε ≤ T * 2 ^ n * ε := by gcongr
      _ = _ := e3
  calc _ ≤ (1 / 2 : ℝ) ^ m * (K + T * 2 ^ (j + m) * ε) := mul_le_mul_of_nonneg_left h3 p0
    _ = (1 / 2 : ℝ) ^ m * K + (1 / 2 : ℝ) ^ m * (T * 2 ^ (j + m) * ε) := by ring
    _ ≤ 1 := by linarith

theorem suma_corrida (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

theorem Senal.catorce_T (h : Senal ν) {q : ℝ} (h14 : Catorce q ν) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => t ^ (q - 1) * Q ν t) (Ioi T) := by
  have h1 : IntegrableOn (fun t => t ^ (q - 1) * Q ν t) (Icc T (max T 1)) := by
    have hQ : IntegrableOn (Q ν) (Icc T (max T 1)) :=
      AntitoneOn.integrableOn_isCompact isCompact_Icc
        (fun s hs t _ hst => h.anti (hT.trans_le hs.1) hst)
    refine hQ.continuousOn_mul ?_ isCompact_Icc
    exact fun t ht => (continuousAt_rpow_const t _ (Or.inl (hT.trans_le ht.1).ne')).continuousWithinAt
  have h2 : IntegrableOn (fun t => t ^ (q - 1) * Q ν t) (Ioi (max T 1)) :=
    IntegrableOn.mono_set h14 (Ioi_subset_Ioi (le_max_right _ _))
  refine (h1.union h2).mono_set fun t ht => ?_
  rcases le_or_gt t (max T 1) with h | h
  · exact Or.inl ⟨(mem_Ioi.mp ht).le, h⟩
  · exact Or.inr h

/-- La integrabilidad (14) acota las sumas diádicas. -/
theorem Senal.sumas (h : Senal ν) {q : ℝ} (hq : 1 ≤ q) (h14 : Catorce q ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    ∃ B : ℝ, ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, exp (-(nivelQ (Q ν) S T j)) * exp (q * j * log 2) ≤ B := by
  have hI := h.catorce_T h14 hT
  set f := fun t => t ^ (q - 1) * Q ν t with hf
  have f0 : ∀ t ∈ Ioi T, 0 ≤ f t := fun t ht =>
    mul_nonneg (rpow_nonneg (hT.trans ht).le _) (h.Q_pos (hT.trans ht)).le
  set c := Q ν S * (T / 2) ^ q with hc
  have c0 : 0 < c := mul_pos (h.Q_pos hS) (rpow_pos_of_pos (by positivity) _)
  refine ⟨(∫ t in Ioi T, f t) / c, fun n => ?_⟩
  rw [le_div_iff₀ c0, suma_corrida, Finset.sum_mul]
  set a : ℕ → ℝ := fun k => T * 2 ^ k with ha
  have a0 : ∀ k, 0 < a k := fun k => by rw [ha]; positivity
  have aT : ∀ k, T ≤ a k := fun k => by
    have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [ha]; dsimp only; nlinarith
  have amono : ∀ k, a k ≤ a (k + 1) := fun k => by
    have := a0 k; have : a (k + 1) = 2 * a k := by rw [ha]; dsimp only; ring
    linarith
  have hint : ∀ k, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (amono k)]
    exact hI.mono_set fun t ht => (aT k).trans_lt ht.1
  have term : ∀ k ∈ Finset.range n, exp (-(nivelQ (Q ν) S T (k + 1))) * exp (q * ((k + 1 : ℕ):ℝ) * log 2) * c
      ≤ ∫ t in (a k)..(a (k + 1)), f t := by
    intro k _
    have hk := a0 k
    have d : a (k + 1) = 2 * a k := by rw [ha]; dsimp only; ring
    have Qp := h.Q_pos (show 0 < S + T * 2 ^ (k + 1) by positivity)
    have e1 : exp (-(nivelQ (Q ν) S T (k + 1))) * Q ν S = Q ν (S + a (k + 1)) := by
      unfold nivelQ
      rw [neg_sub, exp_sub, exp_log Qp, exp_log (h.Q_pos hS)]
      exact div_mul_cancel₀ _ (h.Q_pos hS).ne'
    have e2 : exp (q * ((k + 1 : ℕ):ℝ) * log 2) * (T / 2) ^ q = a k ^ q := by
      have : exp (q * ((k + 1 : ℕ):ℝ) * log 2) = ((2:ℝ) ^ (k + 1)) ^ q := by
        rw [rpow_def_of_pos (by positivity), log_pow]; congr 1; ring
      rw [this, ← mul_rpow (by positivity) (by positivity)]
      congr 1; rw [ha]; dsimp only; rw [pow_succ]; ring
    have e3 : exp (-(nivelQ (Q ν) S T (k + 1))) * exp (q * ((k + 1 : ℕ):ℝ) * log 2) * c = a k ^ q * Q ν (S + a (k + 1)) := by
      rw [hc, ← e1, ← e2]; ring
    rw [e3]
    have low : ∀ t ∈ Icc (a k) (a (k + 1)), a k ^ (q - 1) * Q ν (S + a (k + 1)) ≤ f t := by
      intro t ht
      have t0 : 0 < t := hk.trans_le ht.1
      refine mul_le_mul (rpow_le_rpow hk.le ht.1 (by linarith)) (h.anti t0 (by linarith [ht.2])) ?_ (rpow_nonneg t0.le _)
      exact (h.Q_pos (by have := a0 (k + 1); linarith)).le
    have := intervalIntegral.integral_mono_on (amono k) (by simp) (hint k) low
    rw [intervalIntegral.integral_const, smul_eq_mul, d] at this
    have e4 : a k ^ q = a k * a k ^ (q - 1) := by
      rw [mul_comm, ← rpow_add_one hk.ne']; congr 1; ring
    rw [d, e4]; linarith
  refine (Finset.sum_le_sum term).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint k]
  have a00 : a 0 = T := by simp [ha]
  rw [a00, intervalIntegral.integral_of_le (aT n)]
  exact setIntegral_mono_set hI ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall f0))
    (Eventually.of_forall fun t ht => ht.1)

/-- **De (15) a la brecha.** Si la señal cumple la integrabilidad (14) con exponente `q ≥ 1` y sus costes
cumplen (15) con ese `q` y alguna constante, hay `M > 0` sin energías por debajo de `M`. -/
theorem quince_da_brecha (h : Senal ν) {q : ℝ} (hq : 1 ≤ q) (h14 : Catorce q ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    {C : ℝ} (h15 : Quince q (coste (Q ν) S T) C) : ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  by_contra hno
  push_neg at hno
  obtain ⟨B, hB⟩ := h.sumas hq h14 hS hT
  obtain ⟨n, hn⟩ := nucleo (l := nivelQ (Q ν) S T) (coste_eq hS hT fun t ht => h.Q_pos ht) (by linarith) h15
    (h.resto hS hT hno) B
  exact absurd (hB n) (not_le.mpr hn)

end Q15
