/-
Q15 · Parte 5. Qué dice exactamente (15).
`quince_es_grosor`: con algún `q` y alguna constante, (15) equivale a que la masa junto al borde inferior sea al menos polinómica.
`quince_es_brecha`: junto con la integrabilidad (14) para el mismo `q`, equivale a brecha con ese umbral.
-/
import Q15.Barrera
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Q15
open Real Filter Topology MeasureTheory Set
variable {ν : Measure ℝ}

/-- El espectro trasladado para que `M` quede en el origen. -/
noncomputable def corrida (ν : Measure ℝ) (M : ℝ) : Measure ℝ := ν.map (MeasurableEquiv.subRight M)

theorem Q_corrida (M t : ℝ) : Q (corrida ν M) t = exp (M * t) * Q ν t := by
  unfold Q corrida
  rw [integral_map_equiv, ← integral_const_mul]
  congr 1; ext E
  rw [← exp_add]; congr 1
  simp only [MeasurableEquiv.subRight, MeasurableEquiv.coe_mk, Equiv.subRight_apply]; ring

theorem corrida_Iio (M x : ℝ) : corrida ν M (Iio x) = ν (Iio (M + x)) := by
  unfold corrida
  rw [Measure.map_apply (MeasurableEquiv.measurable _) measurableSet_Iio]
  congr 1; ext E
  simp only [MeasurableEquiv.subRight, MeasurableEquiv.coe_mk, Equiv.subRight_apply, mem_preimage, mem_Iio]
  constructor <;> intro h <;> linarith

theorem corrida_Iic (M x : ℝ) : (corrida ν M).real (Iic x) = ν.real (Iic (M + x)) := by
  unfold corrida Measure.real
  rw [Measure.map_apply (MeasurableEquiv.measurable _) measurableSet_Iic]
  congr 2; ext E
  simp only [MeasurableEquiv.subRight, MeasurableEquiv.coe_mk, Equiv.subRight_apply, mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

theorem Senal.corre (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) : Senal (corrida ν M) where
  pos := by rw [corrida_Iio, add_zero]; exact hM
  fin t ht := by
    unfold corrida
    rw [integrable_map_equiv]
    refine ((h.fin t ht).const_mul (exp (M * t))).congr (Eventually.of_forall fun E => ?_)
    simp only [Function.comp, MeasurableEquiv.subRight, MeasurableEquiv.coe_mk, Equiv.subRight_apply]
    rw [← exp_add]; congr 1; ring
  ne := by
    unfold corrida
    exact (Measure.map_ne_zero_iff (MeasurableEquiv.measurable _).aemeasurable).mpr h.ne

/-- Los costes no ven una traslación del espectro. -/
theorem coste_corrida (h : Senal ν) (M : ℝ) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    coste (Q (corrida ν M)) S T = coste (Q ν) S T := by
  ext j
  have b := h.Q_pos (show 0 < S + T * 2 ^ j by positivity)
  unfold coste
  rw [Q_corrida, Q_corrida, Q_corrida]
  congr 1
  have e : exp (M * S) * exp (M * (S + 2 * (T * 2 ^ j))) = exp (M * (S + T * 2 ^ j)) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, ← e]
  have p := exp_pos (M * S); have p' := exp_pos (M * (S + 2 * (T * 2 ^ j)))
  field_simp

/-- El borde inferior exacto. -/
theorem Senal.borde (h : Senal ν) : ∃ M : ℝ, 0 ≤ M ∧ ν (Iio M) = 0 ∧ ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0 := by
  set s := {M : ℝ | ν (Iio M) = 0} with hs
  have s0 : (0:ℝ) ∈ s := h.pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν (Iio (n:ℝ)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    refine h.ne (Measure.measure_univ_eq_zero.mp ?_)
    have : (univ : Set ℝ) = ⋃ n : ℕ, Iio (n:ℝ) := by
      ext x; simp only [mem_univ, mem_iUnion, mem_Iio, true_iff]; exact exists_nat_gt x
    rw [this, measure_iUnion_null_iff]; exact hno
  have bd : BddAbove s := ⟨n, fun M hM => by
    by_contra hlt
    exact hn (measure_mono_null (Iio_subset_Iio (not_le.mp hlt).le) hM)⟩
  refine ⟨sSup s, le_csSup bd s0, ?_, fun ε he hz => ?_⟩
  · have : Iio (sSup s) = ⋃ n : ℕ, Iio (sSup s - 1 / ((n:ℝ) + 1)) := by
      ext x; simp only [mem_Iio, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : 0 < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    rw [this, measure_iUnion_null_iff]
    intro n
    have : 0 < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨M', hM', hlt⟩ := exists_lt_of_lt_csSup ⟨0, s0⟩ (show sSup s - 1 / ((n:ℝ) + 1) < sSup s by linarith)
    exact measure_mono_null (Iio_subset_Iio hlt.le) hM'
  · have := le_csSup bd (show sSup s + ε ∈ s from hz)
    linarith

/-- La señal a tiempo largo: masa hasta `x`, más una cola. -/
theorem Senal.partida (h : Senal ν) {s u x : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    Q ν (s + u) ≤ ν.real (Iic x) + exp (-(u * x)) * Q ν s := by
  have hf := h.finito x
  have i1 : Integrable ((Iic x).indicator (fun _ => (1:ℝ))) ν :=
    (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const hf.ne)
  have i2 := (h.fin s hs).const_mul (exp (-(u * x)))
  have e : ν.real (Iic x) = ∫ E, (Iic x).indicator (fun _ => (1:ℝ)) E ∂ν := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
  unfold Q
  rw [e, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono_ae (h.fin _ (by linarith)) (i1.add i2) ?_
  filter_upwards [h.ae] with E hE
  show exp (-((s + u) * E)) ≤ (Iic x).indicator (fun _ => (1:ℝ)) E + exp (-(u * x)) * exp (-(s * E))
  by_cases hEx : E ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr hEx)]
    have : exp (-((s + u) * E)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg (add_nonneg hs.le hu) hE])
    have := mul_pos (exp_pos (-(u * x))) (exp_pos (-(s * E)))
    linarith
  · rw [indicator_of_notMem (by simpa using hEx), zero_add, ← exp_add]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hEx).le hu])

/-- Con borde en el origen y (15), los niveles crecen a lo más linealmente en `j`. -/
theorem nivel_lineal (h : Senal ν) (h0 : ∀ ε, 0 < ε → ν (Iio ε) ≠ 0) {q C S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (h15 : Quince q (coste (Q ν) S T) C) (j : ℕ) (hj : 1 ≤ j) :
    nivelQ (Q ν) S T j ≤ (q * log 2 + 3 + 12 * C) + (2 * q * log 2 + 2 + 24 * C) * j := by
  have hC := h15.nonneg
  have l2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m, hm⟩ := h.resto hS hT h0 (2 * j)
  have hD := suma_D h15 m (2 * j) (by omega)
  set L := log (((2 * j : ℕ):ℝ) + 2) with hL
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have L1 : L ≤ 2 * j + 1 := by
    have := log_le_sub_one_of_pos (show 0 < ((2 * j : ℕ):ℝ) + 2 by positivity)
    rw [hL]; push_cast at this ⊢; linarith
  obtain ⟨i, hi, hDi⟩ : ∃ i ∈ Finset.Icc j (2 * j), D q (coste (Q ν) S T) m i ≤ 12 * C * L + 1 := by
    by_contra hno
    push_neg at hno
    have a1 : ∑ i ∈ Finset.Icc j (2 * j), (12 * C * L + 1) * (1 / (2 * ((j:ℝ) + 1)))
        ≤ ∑ i ∈ Finset.Icc j (2 * j), D q (coste (Q ν) S T) m i / ((i:ℝ) + 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi2 := (Finset.mem_Icc.mp hi).2
      have : (i:ℝ) ≤ 2 * j := by exact_mod_cast hi2
      have L0 : 0 ≤ L := log_nonneg (by have : (0:ℝ) ≤ ((2 * j : ℕ):ℝ) := by positivity
                                        linarith)
      rw [mul_one_div]
      exact div_le_div₀ (by have := hno i hi; have : 0 ≤ 12 * C * L := by positivity
                            linarith [hno i hi]) (hno i hi).le (by positivity) (by linarith)
    have a2 : ∑ i ∈ Finset.Icc j (2 * j), D q (coste (Q ν) S T) m i / ((i:ℝ) + 2)
        ≤ ∑ i ∈ Finset.Icc 1 (2 * j), D q (coste (Q ν) S T) m i / ((i:ℝ) + 2) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hj) fun i _ _ => ?_
      unfold D
      exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (exceso_nonneg _ _ _)) (by positivity)
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at a1
    have e : ((2 * j + 1 - j : ℕ):ℝ) = j + 1 := by
      have : 2 * j + 1 - j = j + 1 := by omega
      rw [this]; push_cast; ring
    rw [e] at a1
    have e2 : ((j:ℝ) + 1) * ((12 * C * L + 1) * (1 / (2 * ((j:ℝ) + 1)))) = 6 * C * L + 1 / 2 := by field_simp; ring
    rw [e2] at a1
    linarith
  have hi1 := Finset.mem_Icc.mp hi
  have i2 : (i:ℝ) ≤ 2 * j := by exact_mod_cast hi1.2
  have li : 0 ≤ log ((i:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) i; linarith)
  have li' : log ((i:ℝ) + 1) ≤ 2 * j := by
    have := log_le_sub_one_of_pos (show 0 < (i:ℝ) + 1 by positivity); linarith
  have n1 := nivel (l := nivelQ (Q ν) S T) (coste_eq hS hT fun t ht => h.Q_pos ht) hq i m li
  have n2 := hm i (Finset.mem_Icc.mpr ⟨by omega, hi1.2⟩)
  have mono : nivelQ (Q ν) S T j ≤ nivelQ (Q ν) S T i := by
    have pw : (2:ℝ) ^ j ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hi1.1
    have := h.anti (show 0 < S + T * 2 ^ j by positivity) (show S + T * 2 ^ j ≤ S + T * 2 ^ i by nlinarith)
    have := log_le_log (h.Q_pos (by positivity)) this
    unfold nivelQ; linarith
  have t1 : q * i * log 2 ≤ q * (2 * j) * log 2 := by gcongr
  have t2 : 12 * C * L ≤ 12 * C * (2 * j + 1) := mul_le_mul_of_nonneg_left L1 (by positivity)
  nlinarith

/-- Con borde en el origen, (15) da un umbral de orden finito. -/
theorem umbral_origen (h : Senal ν) (h0 : ∀ ε, 0 < ε → ν (Iio ε) ≠ 0) {q C S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (h15 : Quince q (coste (Q ν) S T) C) : ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ x, 0 < x → x ≤ 1 → c * x ^ a ≤ ν.real (Iic x) := by
  have hC := h15.nonneg
  have l2 : 0 < log 2 := log_pos (by norm_num)
  set K := q * log 2 + 3 + 12 * C with hK
  set A := 2 * q * log 2 + 2 + 24 * C with hA
  have K0 : 0 < K := by positivity
  have A0 : 0 < A := by positivity
  have Qs := h.Q_pos hS
  -- escalas grandes
  obtain ⟨i₀, hi₀1, hi₀⟩ : ∃ i₀ : ℕ, 1 ≤ i₀ ∧ ∀ i, i₀ ≤ i → K + log 2 + A * (2 * i) ≤ T * 2 ^ i := by
    have t1 : Tendsto (fun i : ℕ => (K + log 2) * ((i:ℝ) ^ 0 / 2 ^ i) + 2 * A * ((i:ℝ) ^ 1 / 2 ^ i)) atTop (𝓝 ((K + log 2) * 0 + 2 * A * 0)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num)).const_mul _).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)).const_mul _)
    rw [mul_zero, mul_zero, add_zero] at t1
    obtain ⟨i₀, hi⟩ := eventually_atTop.mp ((t1.eventually_lt_const hT).and (eventually_ge_atTop 1))
    refine ⟨max i₀ 1, le_max_right _ _, fun i hii => ?_⟩
    have := (hi i ((le_max_left _ _).trans hii)).1.le
    have p : (0:ℝ) < 2 ^ i := by positivity
    have e : (K + log 2) * ((i:ℝ) ^ 0 / 2 ^ i) + 2 * A * ((i:ℝ) ^ 1 / 2 ^ i) = (K + log 2 + A * (2 * i)) / 2 ^ i := by
      rw [pow_zero, pow_one]; ring
    rw [e, div_le_iff₀ p] at this; exact this
  -- masa en las escalas diádicas
  have dia : ∀ i, i₀ ≤ i → Q ν S / 2 * exp (-K) * exp (-(A * (2 * i))) ≤ ν.real (Iic ((1 / 2 : ℝ) ^ i)) := by
    intro i hi
    have n1 := nivel_lineal h h0 hq hS hT h15 (2 * i) (by omega)
    have p1 := h.partida (u := T * 2 ^ (2 * i)) (x := (1 / 2 : ℝ) ^ i) hS (by positivity) (by positivity)
    have e1 : T * 2 ^ (2 * i) * (1 / 2 : ℝ) ^ i = T * 2 ^ i := by
      rw [two_mul, pow_add]
      have : (2:ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
      calc _ = T * 2 ^ i * ((2:ℝ) ^ i * (1 / 2 : ℝ) ^ i) := by ring
        _ = _ := by rw [this, mul_one]
    rw [e1] at p1
    have e2 : Q ν (S + T * 2 ^ (2 * i)) = Q ν S * exp (-(nivelQ (Q ν) S T (2 * i))) := by
      unfold nivelQ
      rw [neg_sub, exp_sub, exp_log (h.Q_pos (by positivity)), exp_log Qs]; field_simp
    have e3 : exp (-K) * exp (-(A * (2 * i))) ≤ exp (-(nivelQ (Q ν) S T (2 * i))) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      push_cast at n1; linarith
    have e4 : exp (-(T * 2 ^ i)) ≤ exp (-K) * exp (-(A * (2 * i))) / 2 := by
      have : exp (-K) * exp (-(A * (2 * i))) / 2 = exp (-(K + log 2 + A * (2 * i))) := by
        have h2 : exp (-(log 2)) = 1 / 2 := by rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
        have e : -(K + log 2 + A * (2 * i)) = -K + -(A * (2 * i)) + -(log 2) := by ring
        rw [e, exp_add, exp_add, h2]; ring
      rw [this]; exact exp_le_exp.mpr (by linarith [hi₀ i hi])
    rw [e2] at p1
    nlinarith [mul_le_mul_of_nonneg_left e3 Qs.le, mul_le_mul_of_nonneg_left e4 Qs.le]
  refine ⟨Q ν S / 2 * exp (-K) * exp (-(2 * A * (i₀ + 1))), by positivity, 2 * A / log 2, by positivity, fun x x0 x1 => ?_⟩
  set k := ⌈log (1 / x) / log 2⌉₊ with hk
  have lx : 0 ≤ log (1 / x) := log_nonneg (by rw [le_div_iff₀ x0]; linarith)
  have k1 : log (1 / x) / log 2 ≤ k := Nat.le_ceil _
  have k2 : (k:ℝ) < log (1 / x) / log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  set i := max i₀ k with hi
  have ik : (i:ℝ) ≤ i₀ + 1 + log (1 / x) / log 2 := by
    have : (i:ℝ) ≤ i₀ + k := by exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    linarith
  have small : (1 / 2 : ℝ) ^ i ≤ x := by
    have : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    refine this.trans ?_
    rw [div_le_iff₀ l2] at k1
    have e : (1 / 2 : ℝ) ^ k = exp (-(k * log 2)) := by
      rw [exp_neg, mul_comm, exp_mul, exp_log (by norm_num : (0:ℝ) < 2), rpow_natCast, one_div, inv_pow]
    rw [e, ← exp_log x0]
    refine exp_le_exp.mpr ?_
    rw [one_div, log_inv] at k1; linarith
  have f1 := dia i (le_max_left _ _)
  have f2 : ν.real (Iic ((1 / 2 : ℝ) ^ i)) ≤ ν.real (Iic x) := measureReal_mono (Iic_subset_Iic.mpr small) (h.finito x).ne
  refine le_trans ?_ (f1.trans f2)
  have g : exp (-(2 * A * (i₀ + 1))) * x ^ (2 * A / log 2) ≤ exp (-(A * (2 * i))) := by
    rw [rpow_def_of_pos x0, ← exp_add]
    refine exp_le_exp.mpr ?_
    have : log (1 / x) = - log x := by rw [one_div, log_inv]
    rw [this] at ik
    have := mul_le_mul_of_nonneg_left ik (show 0 ≤ 2 * A by positivity)
    have e : 2 * A * ((i₀:ℝ) + 1 + -log x / log 2) = 2 * A * (i₀ + 1) - log x * (2 * A / log 2) := by ring
    linarith
  have := mul_le_mul_of_nonneg_left g (show 0 ≤ Q ν S / 2 * exp (-K) by positivity)
  linarith

/-- (15), con cualquier `q` y cualquier constante, obliga a un umbral de orden finito en el borde exacto. -/
theorem quince_da_umbral (h : Senal ν) {q C S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (h15 : Quince q (coste (Q ν) S T) C) :
    ∃ M : ℝ, 0 ≤ M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
  obtain ⟨M, M0, hM, hb⟩ := h.borde
  have h' := h.corre hM
  rw [← coste_corrida h M hS hT] at h15
  obtain ⟨c, c0, a, a0, hu⟩ := umbral_origen h' (fun ε he => by rw [corrida_Iio]; exact hb ε he) hq hS hT h15
  exact ⟨M, M0, hM, c, c0, a, a0, fun x x0 x1 => by rw [← corrida_Iic]; exact hu x x0 x1⟩

/-- Una brecha da la integrabilidad (14) con todo exponente. -/
theorem brecha_da_catorce (h : Senal ν) {M : ℝ} (hM0 : 0 < M) (hM : ν (Iio M) = 0) {q : ℝ} (hq : 1 ≤ q) : Catorce q ν := by
  have i1 : IntegrableOn (fun t : ℝ => t ^ (q - 1) * exp (-M * t ^ (1:ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) le_rfl hM0
  have i2 : IntegrableOn (fun t : ℝ => (exp M * Q ν 1) * (t ^ (q - 1) * exp (-M * t ^ (1:ℝ)))) (Ioi 1) :=
    (i1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  have me : AEStronglyMeasurable (fun t => t ^ (q - 1) * Q ν t) (volume.restrict (Ioi 1)) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi)
    · exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
        (fun s hs t _ hst => h.anti (zero_lt_one.trans hs) hst)).aestronglyMeasurable
  refine Integrable.mono' i2 me ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have t1 : (1:ℝ) < t := ht
  have t0 : 0 < t := by linarith
  have p := rpow_nonneg t0.le (q - 1)
  rw [Real.norm_of_nonneg (mul_nonneg p (h.Q_pos t0).le), rpow_one]
  have := h.arriba hM one_pos (show 0 ≤ t - 1 by linarith)
  have e : (1:ℝ) + (t - 1) = t := by ring
  rw [e] at this
  have e2 : exp (-(M * (t - 1))) = exp M * exp (-M * t) := by rw [← exp_add]; congr 1; ring
  rw [e2] at this
  calc _ ≤ t ^ (q - 1) * (exp M * exp (-M * t) * Q ν 1) := mul_le_mul_of_nonneg_left this p
    _ = _ := by ring

/-- **Qué es (15).** Que valga con algún `q` y alguna constante equivale a que, junto al borde inferior del espectro
(esté donde esté, también en cero), la masa sea al menos polinómica. Por sí sola no habla de brecha. -/
theorem quince_es_grosor (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 0 ≤ q ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
  constructor
  · rintro ⟨q, hq, C, h15⟩; exact quince_da_umbral h hq hS hT h15
  · rintro ⟨M, M0, hM, c, c0, a, a0, hu⟩; exact ⟨a, a0, brecha_da_quince h hM c0 hu le_rfl hS hT⟩

/-- **Equivalencia.** (14) y (15) con un mismo `q` y alguna constante equivalen a brecha con umbral de orden finito. -/
theorem quince_es_brecha (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 1 ≤ q ∧ Catorce q ν ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
      ∃ M : ℝ, 0 < M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
  constructor
  · rintro ⟨q, hq, h14, C, h15⟩
    obtain ⟨M₁, M₁0, hM₁⟩ := quince_da_brecha h hq h14 hS hT h15
    obtain ⟨M, M0, hM, c, c0, a, a0, hu⟩ := quince_da_umbral h (by linarith) hS hT h15
    -- el umbral obliga a que `M` sea el borde exacto
    have : 0 < M := by
      by_contra hn
      have hMz : M = 0 := le_antisymm (not_lt.mp hn) M0
      subst hMz
      set x := min 1 (M₁ / 2) with hx
      have x0 : 0 < x := lt_min one_pos (by positivity)
      have h1 := hu x x0 (min_le_left _ _)
      have h2 : ν.real (Iic (0 + x)) = 0 := by
        have : ν (Iic (0 + x)) = 0 := measure_mono_null (fun y hy => by
          have := min_le_right 1 (M₁ / 2)
          simp only [mem_Iic, mem_Iio, zero_add] at hy ⊢; linarith) hM₁
        unfold Measure.real; rw [this]; simp
      have : 0 < c * x ^ a := mul_pos c0 (rpow_pos_of_pos x0 _)
      linarith
    exact ⟨M, this, hM, c, c0, a, a0, hu⟩
  · rintro ⟨M, M0, hM, c, c0, a, a0, hu⟩
    exact ⟨max a 1, le_max_right _ _, brecha_da_catorce h M0 hM (le_max_right _ _),
      brecha_da_quince h hM c0 hu (le_max_left _ _) hS hT⟩

end Q15
