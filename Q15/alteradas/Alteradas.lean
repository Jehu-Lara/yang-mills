import Q15.Exacta
import Q15.Fluctuacion
namespace Q15
namespace Alt
open Real Filter Topology MeasureTheory Set ProbabilityTheory
variable {ν : Measure ℝ}
/- ok1: control sin cambio -/
theorem ok1_nucleo {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) {q C : ℝ} (hq : 0 ≤ q) (h15 : Quince q r C)
    (resto : ∀ n : ℕ, ∃ m : ℕ, ∀ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ m * l (j + m) ≤ 1) (B : ℝ) :
    ∃ n : ℕ, B < ∑ j ∈ Finset.Icc 1 n, exp (-(l j)) * exp (q * j * log 2) := by
  have hC := h15.nonneg
  set K := q * log 2 + 1 + 1 with hK
  set a := 12 * C + 1 with ha
  have a0 : 0 < a := by positivity
  -- elegir n grande
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ exp K * exp a * (|B| + 1) + 2 * (1 + a) * log 3 ≤ log ((n:ℝ) + 2) := by
    have ht : Tendsto (fun n : ℕ => log ((n:ℝ) + 2)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact ((eventually_ge_atTop 1).and (ht.eventually_ge_atTop _)).exists
  refine ⟨n, ?_⟩
  obtain ⟨m, hm⟩ := resto n
  have hD := suma_D h15 m n hn1
  have L0 : 0 ≤ log ((n:ℝ) + 2) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  -- cada término
  have key : ∀ j ∈ Finset.Icc 1 n, exp (-K) * (exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)))
      ≤ exp (-(l j)) * exp (q * j * log 2) := by
    intro j hj
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have h1 := nivel h hq j m lj
    have h2 := hm j hj
    have h3 : l j ≤ q * j * log 2 + log (j + 1) + K + D q r m j := by rw [hK]; linarith
    have h4 : exp (-(D q r m j)) ≥ exp (-a) * (1 + a - D q r m j) := by
      have := add_one_le_exp (a - D q r m j)
      calc exp (-(D q r m j)) = exp (-a) * exp (a - D q r m j) := by rw [← exp_add]; ring_nf
        _ ≥ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h5 : exp (-(l j)) * exp (q * j * log 2) ≥ exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) := by
      have e : exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) = exp (-K - D q r m j - log (j + 1)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_neg (log _), exp_log (by positivity)]; ring
      rw [e, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h6 : exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) (exp_pos _).le
    have h7 : exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 / ((j:ℝ) + 2) by positivity)
      calc _ = exp (-a) * (1 + a - D q r m j) * (1 / ((j:ℝ) + 2)) := by ring
        _ ≤ _ := this
    exact (mul_le_mul_of_nonneg_left (h7.trans h6) (exp_pos _).le).trans h5
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum key)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have W := pesos n
  have W' : log ((n:ℝ) + 2) ≤ log (n + 3) := log_le_log (by positivity) (by linarith)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have h8 : (1 + a) * (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2)) - ∑ j ∈ Finset.Icc 1 n, D q r m j / ((j:ℝ) + 2)
      ≥ exp K * exp a * (|B| + 1) := by
    have : (1 + a) * (log ((n:ℝ) + 2) - log 3) ≤ (1 + a) * ∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (1 + a) * log ((n:ℝ) + 2) - 6 * C * log (n + 2) ≥ log (n + 2) := by rw [ha]; nlinarith
    have : 0 ≤ (1 + a) * log 3 := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (exp_pos (-a)).le) (exp_pos (-K)).le
  have e : exp (-K) * (exp (-a) * (exp K * exp a * (|B| + 1))) = |B| + 1 := by
    rw [exp_neg, exp_neg]; field_simp
  rw [e] at h10
  linarith [le_abs_self B]

/- ok2: control sin cambio -/
theorem ok2_quince_da_brecha (h : Senal ν) {q : ℝ} (hq : 1 ≤ q) (h14 : Catorce q ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    {C : ℝ} (h15 : Quince q (coste (Q ν) S T) C) : ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  by_contra hno
  push_neg at hno
  obtain ⟨B, hB⟩ := h.sumas hq h14 hS hT
  obtain ⟨n, hn⟩ := nucleo (l := nivelQ (Q ν) S T) (coste_eq hS hT fun t ht => h.Q_pos ht) (by linarith) h15
    (h.resto hS hT hno) B
  exact absurd (hB n) (not_le.mpr hn)

/- ok3: control sin cambio -/
theorem ok3_sin_constante_de_escala {ι : Type*} {F : Filter ι} {ν₀ : Measure ℝ} (h : Senal ν₀) {q : ℝ} (hq : 1 ≤ q)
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

/- ok4: control sin cambio -/
theorem ok4_brecha_da_quince (h : Senal ν) {M c a q : ℝ} (hM : ν (Iio M) = 0) (hc : 0 < c)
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

/- ok5: control sin cambio -/
theorem ok5_iterada {y : ℝ → ℝ} {K t₀ : ℝ} (hK : 0 < K) (ht : 0 < t₀) (hy : ∀ t, t₀ ≤ t → 0 ≤ y t)
    (h : ∀ t, t₀ ≤ t → y (2 * t) ≤ K * y t ^ 2) (i : ℕ) : K * y (2 ^ i * t₀) ≤ (K * y t₀) ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have e : (2:ℝ) ^ (i + 1) * t₀ = 2 * (2 ^ i * t₀) := by ring
    have y0 := hy _ hi
    calc K * y (2 ^ (i + 1) * t₀) ≤ K * (K * y (2 ^ i * t₀) ^ 2) := by
          rw [e]; exact mul_le_mul_of_nonneg_left (h _ hi) hK.le
      _ = (K * y (2 ^ i * t₀)) ^ 2 := by ring
      _ ≤ ((K * y t₀) ^ (2 ^ i)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]

/- ok6: control sin cambio -/
theorem ok6_una_escala (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2)
    (peq : K * (Q ν t₀ / Q₀ t₀) < 1) :
    0 < log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀ ∧ ν (Iio (log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀)) = 0 := by
  set z := K * (Q ν t₀ / Q₀ t₀) with hz
  have z0 : 0 < z := mul_pos hK (div_pos (h.Q_pos ht) (h0 _ le_rfl))
  set M := log (1 / z) / t₀ with hM
  have M0 : 0 < M := div_pos (log_pos ((one_lt_div z0).mpr peq)) ht
  refine ⟨M0, ?_⟩
  have A0 : 0 < A := (h0 _ le_rfl).trans_le (hA _ le_rfl)
  -- la señal decae al menos como `exp (-M t)` en los tiempos `2^i t₀`
  have dec : ∀ i : ℕ, Q ν (2 ^ i * t₀) ≤ A / K * exp (-(2 ^ i * t₀ * M)) := by
    intro i
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have h1 := iterada (y := fun t => Q ν t / Q₀ t) hK ht
      (fun t htt => (div_pos (h.Q_pos (ht.trans_le htt)) (h0 t htt)).le) sub i
    have h2 : z ^ (2 ^ i) = exp (-(2 ^ i * t₀ * M)) := by
      have : 2 ^ i * t₀ * M = ((2 ^ i : ℕ):ℝ) * log (1 / z) := by rw [hM]; push_cast; field_simp
      rw [this, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log z0]
    have q0 := h0 _ hi
    have h3 : K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀)) ≤ exp (-(2 ^ i * t₀ * M)) := by rw [← h2]; exact h1
    have h4 : Q ν (2 ^ i * t₀) ≤ Q₀ (2 ^ i * t₀) / K * exp (-(2 ^ i * t₀ * M)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      have := mul_le_mul_of_nonneg_left h3 q0.le
      calc Q ν (2 ^ i * t₀) * K = Q₀ (2 ^ i * t₀) * (K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀))) := by field_simp
        _ ≤ _ := this
    exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hA _ hi) hK.le) (exp_pos _).le)
  -- ninguna masa por debajo de `M`
  have cero : ∀ ε, 0 < ε → ν (Iic (M - ε)) = 0 := by
    intro ε he
    have hf := h.finito (M - ε)
    by_contra hne
    set a := ν.real (Iic (M - ε)) with ha
    have a0 : 0 < a := ENNReal.toReal_pos hne hf.ne
    have ht' : Tendsto (fun i : ℕ => (2:ℝ) ^ i * t₀ * ε) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht).atTop_mul_const he
    obtain ⟨i, hi⟩ := (ht'.eventually_gt_atTop (A / K / a)).exists
    have u0 : 0 < (2:ℝ) ^ i * t₀ := by positivity
    have h1 := (h.abajo (ε := M - ε) u0).trans (dec i)
    have h2 : a * exp (2 ^ i * t₀ * ε) ≤ A / K := by
      have e : exp (-(2 ^ i * t₀ * (M - ε))) = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) := by
        rw [← exp_add]; congr 1; ring
      rw [e] at h1
      have p := exp_pos (-(2 ^ i * t₀ * M))
      refine le_of_mul_le_mul_right ?_ p
      calc _ = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) * a := by ring
        _ ≤ _ := h1
    have h3 := add_one_le_exp (2 ^ i * t₀ * ε)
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

/- ok7: control sin cambio -/
theorem ok7_quince_es_grosor (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 0 ≤ q ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
  constructor
  · rintro ⟨q, hq, C, h15⟩; exact quince_da_umbral h hq hS hT h15
  · rintro ⟨M, M0, hM, c, c0, a, a0, hu⟩; exact ⟨a, a0, brecha_da_quince h hM c0 hu le_rfl hS hT⟩

/- ok8: control sin cambio -/
theorem ok8_quince_es_brecha (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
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

/- ok9: control sin cambio -/
theorem ok9_K_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
    {p c₀ t₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c₀) (ht : 0 < t₀) :
    (∃ K, 0 < K ∧ ∀ t, t₀ ≤ t → cociente ν p c₀ (2 * t) ≤ K * cociente ν p c₀ t ^ 2) ↔
      ∃ B, 0 < B ∧ ∀ t, t₀ ≤ t → B ≤ t ^ p * (exp (M * t) * Q ν t) := by
  constructor
  · rintro ⟨K, K0, hK⟩
    refine ⟨c₀ / K, by positivity, fun t₁ ht₁ => ?_⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    by_contra hlt
    push_neg at hlt
    have h' := h.corre hM
    -- la señal trasladada cumple la misma desigualdad
    have sub : ∀ t, t₁ ≤ t → Q (corrida ν M) (2 * t) / (c₀ * (2 * t) ^ (-p)) ≤ K * (Q (corrida ν M) t / (c₀ * t ^ (-p))) ^ 2 := by
      intro t htt
      have := hK t (ht₁.trans htt)
      unfold cociente at this
      rw [Q_corrida, Q_corrida]
      have e : exp (M * (2 * t)) = exp (M * t) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [e, mul_div_assoc, mul_div_assoc, mul_pow]
      calc _ ≤ exp (M * t) ^ 2 * (K * (Q ν t / (c₀ * t ^ (-p))) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have peq : K * (Q (corrida ν M) t₁ / (c₀ * t₁ ^ (-p))) < 1 := by
      have e := cociente_eq (ν := corrida ν M) (p := p) (c₀ := c₀) t1
      unfold cociente at e
      rw [e, Q_corrida, mul_div_assoc', div_lt_one hc]
      rw [lt_div_iff₀ K0] at hlt; linarith
    obtain ⟨g0, g⟩ := una_escala h' K0 t1 (fun t htt => mul_pos hc (rpow_pos_of_pos (t1.trans_le htt) _))
      (potencia_acotada hp hc t1) sub peq
    rw [corrida_Iio] at g
    exact hb _ g0 g
  · rintro ⟨B, B0, hB⟩
    refine ⟨2 ^ p * c₀ / B, by positivity, fun t htt => ?_⟩
    have t0 : 0 < t := ht.trans_le htt
    have q0 := h.Q_pos t0
    have tp := rpow_pos_of_pos t0 p
    have h1 := h.arriba hM t0 t0.le
    have h2 := hB t htt
    rw [cociente_eq t0, cociente_eq (by positivity : 0 < 2 * t), mul_rpow (by norm_num) t0.le]
    have e2 : (2:ℝ) * t = t + t := by ring
    have h3 : Q ν (2 * t) * B ≤ t ^ p * Q ν t ^ 2 := by
      rw [e2]
      have ee : exp (-(M * t)) * exp (M * t) = 1 := by rw [← exp_add]; simp
      calc Q ν (t + t) * B ≤ (exp (-(M * t)) * Q ν t) * (t ^ p * (exp (M * t) * Q ν t)) :=
            mul_le_mul h1 h2 B0.le (by positivity)
        _ = (exp (-(M * t)) * exp (M * t)) * (t ^ p * Q ν t ^ 2) := by ring
        _ = _ := by rw [ee, one_mul]
    have p2 : (0:ℝ) < 2 ^ p := rpow_pos_of_pos (by norm_num) p
    have e3 : 2 ^ p * c₀ / B * (t ^ p * Q ν t / c₀) ^ 2 = 2 ^ p * t ^ p * (t ^ p * Q ν t ^ 2) / (B * c₀) := by field_simp
    rw [e3, div_le_div_iff₀ hc (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 ^ p * t ^ p * c₀ by positivity)
    linarith

/- ok10: control sin cambio -/
theorem ok10_una_escala_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
    {p c₀ t₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c₀) (ht : 0 < t₀) :
    (∃ K, 0 < K ∧ (∀ t, t₀ ≤ t → cociente ν p c₀ (2 * t) ≤ K * cociente ν p c₀ t ^ 2) ∧
        ∃ t₁, t₀ ≤ t₁ ∧ K * cociente ν p c₀ t₁ < 1) ↔
      0 < M ∧ ∃ B, 0 < B ∧ ∀ t, t₀ ≤ t → B ≤ t ^ p * (exp (M * t) * Q ν t) := by
  constructor
  · rintro ⟨K, K0, hK, t₁, ht₁, peq⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    refine ⟨?_, (K_exacta h hM hb hp hc ht).mp ⟨K, K0, hK⟩⟩
    obtain ⟨g0, g⟩ := una_escala h K0 t1 (fun t htt => mul_pos hc (rpow_pos_of_pos (t1.trans_le htt) _))
      (potencia_acotada hp hc t1) (fun t htt => hK t (ht₁.trans htt)) peq
    unfold cociente at peq
    set L := log (1 / (K * (Q ν t₁ / (c₀ * t₁ ^ (-p))))) / t₁ with hL
    by_contra hn
    refine hb (L - M) (by linarith [not_lt.mp hn]) ?_
    rw [add_sub_cancel]; exact g
  · rintro ⟨M0, hB⟩
    obtain ⟨K, K0, hK⟩ := (K_exacta h hM hb hp hc ht).mpr hB
    refine ⟨K, K0, hK, ?_⟩
    have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p M M0).const_mul (K * (exp (M * t₀) * Q ν t₀) / c₀)
    rw [mul_zero] at lim
    obtain ⟨t₁, hlt, ht₁⟩ := ((lim.eventually_lt_const one_pos).and (eventually_ge_atTop t₀)).exists
    refine ⟨t₁, ht₁, lt_of_le_of_lt ?_ hlt⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    have h1 := h.arriba hM ht (show 0 ≤ t₁ - t₀ by linarith)
    rw [add_sub_cancel] at h1
    have e : exp (-(M * (t₁ - t₀))) = exp (M * t₀) * exp (-M * t₁) := by rw [← exp_add]; congr 1; ring
    rw [e] at h1
    have tp := rpow_pos_of_pos t1 p
    rw [cociente_eq t1]
    calc K * (t₁ ^ p * Q ν t₁ / c₀) ≤ K * (t₁ ^ p * (exp (M * t₀) * exp (-M * t₁) * Q ν t₀) / c₀) := by gcongr
      _ = _ := by ring

/- ok11: control sin cambio -/
theorem ok11_dicotomia (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2) :
    (∀ t, t₀ ≤ t → Q₀ t / K ≤ Q ν t) ∨ ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  by_cases hd : ∀ t, t₀ ≤ t → Q₀ t / K ≤ Q ν t
  · exact Or.inl hd
  · push_neg at hd
    obtain ⟨t₁, ht₁, hlt⟩ := hd
    have q0 := h0 t₁ ht₁
    refine Or.inr ⟨_, una_escala h hK (ht.trans_le ht₁) (fun t htt => h0 t (ht₁.trans htt)) (fun t htt => hA t (ht₁.trans htt))
      (fun t htt => sub t (ht₁.trans htt)) ?_⟩
    rw [lt_div_iff₀ hK] at hlt
    rw [mul_div_assoc', div_lt_one q0]; linarith

/- ok12: control sin cambio -/
theorem ok12_media_contra_varianza (h : Senal ν) {p t₀ : ℝ} (hp : 0 ≤ p) (ht : 0 < t₀)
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

/- ok13: control sin cambio -/
theorem ok13_media_contra_varianza_exacta (h : Senal ν) :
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

/- ok14: control sin cambio -/
theorem ok14_varianza_da_quince (h : Senal ν) {q S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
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

/- m1: conclusion: exponente q -> q-1 -/
theorem m1_nucleo {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) {q C : ℝ} (hq : 0 ≤ q) (h15 : Quince q r C)
    (resto : ∀ n : ℕ, ∃ m : ℕ, ∀ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ m * l (j + m) ≤ 1) (B : ℝ) :
    ∃ n : ℕ, B < ∑ j ∈ Finset.Icc 1 n, exp (-(l j)) * exp ((q - 1) * j * log 2) := by
  have hC := h15.nonneg
  set K := q * log 2 + 1 + 1 with hK
  set a := 12 * C + 1 with ha
  have a0 : 0 < a := by positivity
  -- elegir n grande
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ exp K * exp a * (|B| + 1) + 2 * (1 + a) * log 3 ≤ log ((n:ℝ) + 2) := by
    have ht : Tendsto (fun n : ℕ => log ((n:ℝ) + 2)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact ((eventually_ge_atTop 1).and (ht.eventually_ge_atTop _)).exists
  refine ⟨n, ?_⟩
  obtain ⟨m, hm⟩ := resto n
  have hD := suma_D h15 m n hn1
  have L0 : 0 ≤ log ((n:ℝ) + 2) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  -- cada término
  have key : ∀ j ∈ Finset.Icc 1 n, exp (-K) * (exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)))
      ≤ exp (-(l j)) * exp (q * j * log 2) := by
    intro j hj
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have h1 := nivel h hq j m lj
    have h2 := hm j hj
    have h3 : l j ≤ q * j * log 2 + log (j + 1) + K + D q r m j := by rw [hK]; linarith
    have h4 : exp (-(D q r m j)) ≥ exp (-a) * (1 + a - D q r m j) := by
      have := add_one_le_exp (a - D q r m j)
      calc exp (-(D q r m j)) = exp (-a) * exp (a - D q r m j) := by rw [← exp_add]; ring_nf
        _ ≥ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h5 : exp (-(l j)) * exp (q * j * log 2) ≥ exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) := by
      have e : exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) = exp (-K - D q r m j - log (j + 1)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_neg (log _), exp_log (by positivity)]; ring
      rw [e, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h6 : exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) (exp_pos _).le
    have h7 : exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 / ((j:ℝ) + 2) by positivity)
      calc _ = exp (-a) * (1 + a - D q r m j) * (1 / ((j:ℝ) + 2)) := by ring
        _ ≤ _ := this
    exact (mul_le_mul_of_nonneg_left (h7.trans h6) (exp_pos _).le).trans h5
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum key)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have W := pesos n
  have W' : log ((n:ℝ) + 2) ≤ log (n + 3) := log_le_log (by positivity) (by linarith)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have h8 : (1 + a) * (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2)) - ∑ j ∈ Finset.Icc 1 n, D q r m j / ((j:ℝ) + 2)
      ≥ exp K * exp a * (|B| + 1) := by
    have : (1 + a) * (log ((n:ℝ) + 2) - log 3) ≤ (1 + a) * ∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (1 + a) * log ((n:ℝ) + 2) - 6 * C * log (n + 2) ≥ log (n + 2) := by rw [ha]; nlinarith
    have : 0 ≤ (1 + a) * log 3 := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (exp_pos (-a)).le) (exp_pos (-K)).le
  have e : exp (-K) * (exp (-a) * (exp K * exp a * (|B| + 1))) = |B| + 1 := by
    rw [exp_neg, exp_neg]; field_simp
  rw [e] at h10
  linarith [le_abs_self B]

/- m2: resto: 1 -> j -/
theorem m2_nucleo {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) {q C : ℝ} (hq : 0 ≤ q) (h15 : Quince q r C)
    (resto : ∀ n : ℕ, ∃ m : ℕ, ∀ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ m * l (j + m) ≤ (j:ℝ)) (B : ℝ) :
    ∃ n : ℕ, B < ∑ j ∈ Finset.Icc 1 n, exp (-(l j)) * exp (q * j * log 2) := by
  have hC := h15.nonneg
  set K := q * log 2 + 1 + 1 with hK
  set a := 12 * C + 1 with ha
  have a0 : 0 < a := by positivity
  -- elegir n grande
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧ exp K * exp a * (|B| + 1) + 2 * (1 + a) * log 3 ≤ log ((n:ℝ) + 2) := by
    have ht : Tendsto (fun n : ℕ => log ((n:ℝ) + 2)) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact ((eventually_ge_atTop 1).and (ht.eventually_ge_atTop _)).exists
  refine ⟨n, ?_⟩
  obtain ⟨m, hm⟩ := resto n
  have hD := suma_D h15 m n hn1
  have L0 : 0 ≤ log ((n:ℝ) + 2) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  -- cada término
  have key : ∀ j ∈ Finset.Icc 1 n, exp (-K) * (exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)))
      ≤ exp (-(l j)) * exp (q * j * log 2) := by
    intro j hj
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have h1 := nivel h hq j m lj
    have h2 := hm j hj
    have h3 : l j ≤ q * j * log 2 + log (j + 1) + K + D q r m j := by rw [hK]; linarith
    have h4 : exp (-(D q r m j)) ≥ exp (-a) * (1 + a - D q r m j) := by
      have := add_one_le_exp (a - D q r m j)
      calc exp (-(D q r m j)) = exp (-a) * exp (a - D q r m j) := by rw [← exp_add]; ring_nf
        _ ≥ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h5 : exp (-(l j)) * exp (q * j * log 2) ≥ exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) := by
      have e : exp (-K) * (exp (-(D q r m j)) * (1 / ((j:ℝ) + 1))) = exp (-K - D q r m j - log (j + 1)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_neg (log _), exp_log (by positivity)]; ring
      rw [e, ← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h6 : exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) (exp_pos _).le
    have h7 : exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)) ≤ exp (-(D q r m j)) * (1 / ((j:ℝ) + 2)) := by
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 / ((j:ℝ) + 2) by positivity)
      calc _ = exp (-a) * (1 + a - D q r m j) * (1 / ((j:ℝ) + 2)) := by ring
        _ ≤ _ := this
    exact (mul_le_mul_of_nonneg_left (h7.trans h6) (exp_pos _).le).trans h5
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum key)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have W := pesos n
  have W' : log ((n:ℝ) + 2) ≤ log (n + 3) := log_le_log (by positivity) (by linarith)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have h8 : (1 + a) * (∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2)) - ∑ j ∈ Finset.Icc 1 n, D q r m j / ((j:ℝ) + 2)
      ≥ exp K * exp a * (|B| + 1) := by
    have : (1 + a) * (log ((n:ℝ) + 2) - log 3) ≤ (1 + a) * ∑ j ∈ Finset.Icc 1 n, 1 / ((j:ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (1 + a) * log ((n:ℝ) + 2) - 6 * C * log (n + 2) ≥ log (n + 2) := by rw [ha]; nlinarith
    have : 0 ≤ (1 + a) * log 3 := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (exp_pos (-a)).le) (exp_pos (-K)).le
  have e : exp (-K) * (exp (-a) * (exp K * exp a * (|B| + 1))) = |B| + 1 := by
    rw [exp_neg, exp_neg]; field_simp
  rw [e] at h10
  linarith [le_abs_self B]

/- m3: (14): q -> q-1 -/
theorem m3_quince_da_brecha (h : Senal ν) {q : ℝ} (hq : 1 ≤ q) (h14 : Catorce (q - 1) ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    {C : ℝ} (h15 : Quince q (coste (Q ν) S T) C) : ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  by_contra hno
  push_neg at hno
  obtain ⟨B, hB⟩ := h.sumas hq h14 hS hT
  obtain ⟨n, hn⟩ := nucleo (l := nivelQ (Q ν) S T) (coste_eq hS hT fun t ht => h.Q_pos ht) (by linarith) h15
    (h.resto hS hT hno) B
  exact absurd (hB n) (not_le.mpr hn)

/- m4: (14): q -> q-1 -/
theorem m4_sin_constante_de_escala {ι : Type*} {F : Filter ι} {ν₀ : Measure ℝ} (h : Senal ν₀) {q : ℝ} (hq : 1 ≤ q)
    (h14 : Catorce (q - 1) ν₀) (h0 : ∀ M, 0 < M → ν₀ (Iio M) ≠ 0) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) {Qs : ι → ℝ → ℝ}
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

/- m5: el limite puede tener brecha hasta 1 -/
theorem m5_sin_constante_de_escala {ι : Type*} {F : Filter ι} {ν₀ : Measure ℝ} (h : Senal ν₀) {q : ℝ} (hq : 1 ≤ q)
    (h14 : Catorce q ν₀) (h0 : ∀ M, 1 < M → ν₀ (Iio M) ≠ 0) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) {Qs : ι → ℝ → ℝ}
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

/- m6: q >= a -> q >= a-1 -/
theorem m6_brecha_da_quince (h : Senal ν) {M c a q : ℝ} (hM : ν (Iio M) = 0) (hc : 0 < c)
    (hu : Umbral ν M c a) (hq : a - 1 ≤ q) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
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

/- m7: borde M -> M-1 -/
theorem m7_brecha_da_quince (h : Senal ν) {M c a q : ℝ} (hM : ν (Iio (M - 1)) = 0) (hc : 0 < c)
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

/- m8: exponente 2^i -> 2^(i+1) -/
theorem m8_iterada {y : ℝ → ℝ} {K t₀ : ℝ} (hK : 0 < K) (ht : 0 < t₀) (hy : ∀ t, t₀ ≤ t → 0 ≤ y t)
    (h : ∀ t, t₀ ≤ t → y (2 * t) ≤ K * y t ^ 2) (i : ℕ) : K * y (2 ^ i * t₀) ≤ (K * y t₀) ^ (2 ^ (i + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have e : (2:ℝ) ^ (i + 1) * t₀ = 2 * (2 ^ i * t₀) := by ring
    have y0 := hy _ hi
    calc K * y (2 ^ (i + 1) * t₀) ≤ K * (K * y (2 ^ i * t₀) ^ 2) := by
          rw [e]; exact mul_le_mul_of_nonneg_left (h _ hi) hK.le
      _ = (K * y (2 ^ i * t₀)) ^ 2 := by ring
      _ ≤ ((K * y t₀) ^ (2 ^ i)) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]

/- m9: K y < 1 -> K y <= 1 -/
theorem m9_una_escala (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2)
    (peq : K * (Q ν t₀ / Q₀ t₀) ≤ 1) :
    0 < log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀ ∧ ν (Iio (log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀)) = 0 := by
  set z := K * (Q ν t₀ / Q₀ t₀) with hz
  have z0 : 0 < z := mul_pos hK (div_pos (h.Q_pos ht) (h0 _ le_rfl))
  set M := log (1 / z) / t₀ with hM
  have M0 : 0 < M := div_pos (log_pos ((one_lt_div z0).mpr peq)) ht
  refine ⟨M0, ?_⟩
  have A0 : 0 < A := (h0 _ le_rfl).trans_le (hA _ le_rfl)
  -- la señal decae al menos como `exp (-M t)` en los tiempos `2^i t₀`
  have dec : ∀ i : ℕ, Q ν (2 ^ i * t₀) ≤ A / K * exp (-(2 ^ i * t₀ * M)) := by
    intro i
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have h1 := iterada (y := fun t => Q ν t / Q₀ t) hK ht
      (fun t htt => (div_pos (h.Q_pos (ht.trans_le htt)) (h0 t htt)).le) sub i
    have h2 : z ^ (2 ^ i) = exp (-(2 ^ i * t₀ * M)) := by
      have : 2 ^ i * t₀ * M = ((2 ^ i : ℕ):ℝ) * log (1 / z) := by rw [hM]; push_cast; field_simp
      rw [this, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log z0]
    have q0 := h0 _ hi
    have h3 : K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀)) ≤ exp (-(2 ^ i * t₀ * M)) := by rw [← h2]; exact h1
    have h4 : Q ν (2 ^ i * t₀) ≤ Q₀ (2 ^ i * t₀) / K * exp (-(2 ^ i * t₀ * M)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      have := mul_le_mul_of_nonneg_left h3 q0.le
      calc Q ν (2 ^ i * t₀) * K = Q₀ (2 ^ i * t₀) * (K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀))) := by field_simp
        _ ≤ _ := this
    exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hA _ hi) hK.le) (exp_pos _).le)
  -- ninguna masa por debajo de `M`
  have cero : ∀ ε, 0 < ε → ν (Iic (M - ε)) = 0 := by
    intro ε he
    have hf := h.finito (M - ε)
    by_contra hne
    set a := ν.real (Iic (M - ε)) with ha
    have a0 : 0 < a := ENNReal.toReal_pos hne hf.ne
    have ht' : Tendsto (fun i : ℕ => (2:ℝ) ^ i * t₀ * ε) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht).atTop_mul_const he
    obtain ⟨i, hi⟩ := (ht'.eventually_gt_atTop (A / K / a)).exists
    have u0 : 0 < (2:ℝ) ^ i * t₀ := by positivity
    have h1 := (h.abajo (ε := M - ε) u0).trans (dec i)
    have h2 : a * exp (2 ^ i * t₀ * ε) ≤ A / K := by
      have e : exp (-(2 ^ i * t₀ * (M - ε))) = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) := by
        rw [← exp_add]; congr 1; ring
      rw [e] at h1
      have p := exp_pos (-(2 ^ i * t₀ * M))
      refine le_of_mul_le_mul_right ?_ p
      calc _ = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) * a := by ring
        _ ≤ _ := h1
    have h3 := add_one_le_exp (2 ^ i * t₀ * ε)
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

/- m10: cuadrado -> primera potencia -/
theorem m10_una_escala (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 1)
    (peq : K * (Q ν t₀ / Q₀ t₀) < 1) :
    0 < log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀ ∧ ν (Iio (log (1 / (K * (Q ν t₀ / Q₀ t₀))) / t₀)) = 0 := by
  set z := K * (Q ν t₀ / Q₀ t₀) with hz
  have z0 : 0 < z := mul_pos hK (div_pos (h.Q_pos ht) (h0 _ le_rfl))
  set M := log (1 / z) / t₀ with hM
  have M0 : 0 < M := div_pos (log_pos ((one_lt_div z0).mpr peq)) ht
  refine ⟨M0, ?_⟩
  have A0 : 0 < A := (h0 _ le_rfl).trans_le (hA _ le_rfl)
  -- la señal decae al menos como `exp (-M t)` en los tiempos `2^i t₀`
  have dec : ∀ i : ℕ, Q ν (2 ^ i * t₀) ≤ A / K * exp (-(2 ^ i * t₀ * M)) := by
    intro i
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have h1 := iterada (y := fun t => Q ν t / Q₀ t) hK ht
      (fun t htt => (div_pos (h.Q_pos (ht.trans_le htt)) (h0 t htt)).le) sub i
    have h2 : z ^ (2 ^ i) = exp (-(2 ^ i * t₀ * M)) := by
      have : 2 ^ i * t₀ * M = ((2 ^ i : ℕ):ℝ) * log (1 / z) := by rw [hM]; push_cast; field_simp
      rw [this, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log z0]
    have q0 := h0 _ hi
    have h3 : K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀)) ≤ exp (-(2 ^ i * t₀ * M)) := by rw [← h2]; exact h1
    have h4 : Q ν (2 ^ i * t₀) ≤ Q₀ (2 ^ i * t₀) / K * exp (-(2 ^ i * t₀ * M)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      have := mul_le_mul_of_nonneg_left h3 q0.le
      calc Q ν (2 ^ i * t₀) * K = Q₀ (2 ^ i * t₀) * (K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀))) := by field_simp
        _ ≤ _ := this
    exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hA _ hi) hK.le) (exp_pos _).le)
  -- ninguna masa por debajo de `M`
  have cero : ∀ ε, 0 < ε → ν (Iic (M - ε)) = 0 := by
    intro ε he
    have hf := h.finito (M - ε)
    by_contra hne
    set a := ν.real (Iic (M - ε)) with ha
    have a0 : 0 < a := ENNReal.toReal_pos hne hf.ne
    have ht' : Tendsto (fun i : ℕ => (2:ℝ) ^ i * t₀ * ε) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht).atTop_mul_const he
    obtain ⟨i, hi⟩ := (ht'.eventually_gt_atTop (A / K / a)).exists
    have u0 : 0 < (2:ℝ) ^ i * t₀ := by positivity
    have h1 := (h.abajo (ε := M - ε) u0).trans (dec i)
    have h2 : a * exp (2 ^ i * t₀ * ε) ≤ A / K := by
      have e : exp (-(2 ^ i * t₀ * (M - ε))) = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) := by
        rw [← exp_add]; congr 1; ring
      rw [e] at h1
      have p := exp_pos (-(2 ^ i * t₀ * M))
      refine le_of_mul_le_mul_right ?_ p
      calc _ = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) * a := by ring
        _ ≤ _ := h1
    have h3 := add_one_le_exp (2 ^ i * t₀ * ε)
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

/- m11: cota del borde por 2 -/
theorem m11_una_escala (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2)
    (peq : K * (Q ν t₀ / Q₀ t₀) < 1) :
    0 < log (1 / (K * (Q ν t₀ / Q₀ t₀))) / (t₀ / 2) ∧ ν (Iio (log (1 / (K * (Q ν t₀ / Q₀ t₀))) / (t₀ / 2))) = 0 := by
  set z := K * (Q ν t₀ / Q₀ t₀) with hz
  have z0 : 0 < z := mul_pos hK (div_pos (h.Q_pos ht) (h0 _ le_rfl))
  set M := log (1 / z) / (t₀ / 2) with hM
  have M0 : 0 < M := div_pos (log_pos ((one_lt_div z0).mpr peq)) ht
  refine ⟨M0, ?_⟩
  have A0 : 0 < A := (h0 _ le_rfl).trans_le (hA _ le_rfl)
  -- la señal decae al menos como `exp (-M t)` en los tiempos `2^i t₀`
  have dec : ∀ i : ℕ, Q ν (2 ^ i * t₀) ≤ A / K * exp (-(2 ^ i * t₀ * M)) := by
    intro i
    have hi : t₀ ≤ 2 ^ i * t₀ := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have h1 := iterada (y := fun t => Q ν t / Q₀ t) hK ht
      (fun t htt => (div_pos (h.Q_pos (ht.trans_le htt)) (h0 t htt)).le) sub i
    have h2 : z ^ (2 ^ i) = exp (-(2 ^ i * t₀ * M)) := by
      have : 2 ^ i * t₀ * M = ((2 ^ i : ℕ):ℝ) * log (1 / z) := by rw [hM]; push_cast; field_simp
      rw [this, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log z0]
    have q0 := h0 _ hi
    have h3 : K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀)) ≤ exp (-(2 ^ i * t₀ * M)) := by rw [← h2]; exact h1
    have h4 : Q ν (2 ^ i * t₀) ≤ Q₀ (2 ^ i * t₀) / K * exp (-(2 ^ i * t₀ * M)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK]
      have := mul_le_mul_of_nonneg_left h3 q0.le
      calc Q ν (2 ^ i * t₀) * K = Q₀ (2 ^ i * t₀) * (K * (Q ν (2 ^ i * t₀) / Q₀ (2 ^ i * t₀))) := by field_simp
        _ ≤ _ := this
    exact h4.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hA _ hi) hK.le) (exp_pos _).le)
  -- ninguna masa por debajo de `M`
  have cero : ∀ ε, 0 < ε → ν (Iic (M - ε)) = 0 := by
    intro ε he
    have hf := h.finito (M - ε)
    by_contra hne
    set a := ν.real (Iic (M - ε)) with ha
    have a0 : 0 < a := ENNReal.toReal_pos hne hf.ne
    have ht' : Tendsto (fun i : ℕ => (2:ℝ) ^ i * t₀ * ε) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const ht).atTop_mul_const he
    obtain ⟨i, hi⟩ := (ht'.eventually_gt_atTop (A / K / a)).exists
    have u0 : 0 < (2:ℝ) ^ i * t₀ := by positivity
    have h1 := (h.abajo (ε := M - ε) u0).trans (dec i)
    have h2 : a * exp (2 ^ i * t₀ * ε) ≤ A / K := by
      have e : exp (-(2 ^ i * t₀ * (M - ε))) = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) := by
        rw [← exp_add]; congr 1; ring
      rw [e] at h1
      have p := exp_pos (-(2 ^ i * t₀ * M))
      refine le_of_mul_le_mul_right ?_ p
      calc _ = exp (2 ^ i * t₀ * ε) * exp (-(2 ^ i * t₀ * M)) * a := by ring
        _ ≤ _ := h1
    have h3 := add_one_le_exp (2 ^ i * t₀ * ε)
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

/- m12: borde M >= 0 -> M > 0 -/
theorem m12_quince_es_grosor (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 0 ≤ q ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
      ∃ M : ℝ, 0 < M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
  constructor
  · rintro ⟨q, hq, C, h15⟩; exact quince_da_umbral h hq hS hT h15
  · rintro ⟨M, M0, hM, c, c0, a, a0, hu⟩; exact ⟨a, a0, brecha_da_quince h hM c0 hu le_rfl hS hT⟩

/- m13: (14): q -> q-1 -/
theorem m13_quince_es_brecha (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 1 ≤ q ∧ Catorce (q - 1) ν ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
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

/- m14: umbral con c >= 0 -/
theorem m14_quince_es_brecha (h : Senal ν) {S T : ℝ} (hS : 0 < S) (hT : 0 < T) :
    (∃ q, 1 ≤ q ∧ Catorce q ν ∧ ∃ C, Quince q (coste (Q ν) S T) C) ↔
      ∃ M : ℝ, 0 < M ∧ ν (Iio M) = 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ ∃ a : ℝ, 0 ≤ a ∧ Umbral ν M c a := by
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

/- m15: exponente p -> p-1 -/
theorem m15_K_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
    {p c₀ t₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c₀) (ht : 0 < t₀) :
    (∃ K, 0 < K ∧ ∀ t, t₀ ≤ t → cociente ν p c₀ (2 * t) ≤ K * cociente ν p c₀ t ^ 2) ↔
      ∃ B, 0 < B ∧ ∀ t, t₀ ≤ t → B ≤ t ^ (p - 1) * (exp (M * t) * Q ν t) := by
  constructor
  · rintro ⟨K, K0, hK⟩
    refine ⟨c₀ / K, by positivity, fun t₁ ht₁ => ?_⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    by_contra hlt
    push_neg at hlt
    have h' := h.corre hM
    -- la señal trasladada cumple la misma desigualdad
    have sub : ∀ t, t₁ ≤ t → Q (corrida ν M) (2 * t) / (c₀ * (2 * t) ^ (-p)) ≤ K * (Q (corrida ν M) t / (c₀ * t ^ (-p))) ^ 2 := by
      intro t htt
      have := hK t (ht₁.trans htt)
      unfold cociente at this
      rw [Q_corrida, Q_corrida]
      have e : exp (M * (2 * t)) = exp (M * t) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [e, mul_div_assoc, mul_div_assoc, mul_pow]
      calc _ ≤ exp (M * t) ^ 2 * (K * (Q ν t / (c₀ * t ^ (-p))) ^ 2) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have peq : K * (Q (corrida ν M) t₁ / (c₀ * t₁ ^ (-p))) < 1 := by
      have e := cociente_eq (ν := corrida ν M) (p := p) (c₀ := c₀) t1
      unfold cociente at e
      rw [e, Q_corrida, mul_div_assoc', div_lt_one hc]
      rw [lt_div_iff₀ K0] at hlt; linarith
    obtain ⟨g0, g⟩ := una_escala h' K0 t1 (fun t htt => mul_pos hc (rpow_pos_of_pos (t1.trans_le htt) _))
      (potencia_acotada hp hc t1) sub peq
    rw [corrida_Iio] at g
    exact hb _ g0 g
  · rintro ⟨B, B0, hB⟩
    refine ⟨2 ^ p * c₀ / B, by positivity, fun t htt => ?_⟩
    have t0 : 0 < t := ht.trans_le htt
    have q0 := h.Q_pos t0
    have tp := rpow_pos_of_pos t0 p
    have h1 := h.arriba hM t0 t0.le
    have h2 := hB t htt
    rw [cociente_eq t0, cociente_eq (by positivity : 0 < 2 * t), mul_rpow (by norm_num) t0.le]
    have e2 : (2:ℝ) * t = t + t := by ring
    have h3 : Q ν (2 * t) * B ≤ t ^ p * Q ν t ^ 2 := by
      rw [e2]
      have ee : exp (-(M * t)) * exp (M * t) = 1 := by rw [← exp_add]; simp
      calc Q ν (t + t) * B ≤ (exp (-(M * t)) * Q ν t) * (t ^ p * (exp (M * t) * Q ν t)) :=
            mul_le_mul h1 h2 B0.le (by positivity)
        _ = (exp (-(M * t)) * exp (M * t)) * (t ^ p * Q ν t ^ 2) := by ring
        _ = _ := by rw [ee, one_mul]
    have p2 : (0:ℝ) < 2 ^ p := rpow_pos_of_pos (by norm_num) p
    have e3 : 2 ^ p * c₀ / B * (t ^ p * Q ν t / c₀) ^ 2 = 2 ^ p * t ^ p * (t ^ p * Q ν t ^ 2) / (B * c₀) := by field_simp
    rw [e3, div_le_div_iff₀ hc (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 ^ p * t ^ p * c₀ by positivity)
    linarith

/- m16: borde M > 0 -> M >= 0 -/
theorem m16_una_escala_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
    {p c₀ t₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c₀) (ht : 0 < t₀) :
    (∃ K, 0 < K ∧ (∀ t, t₀ ≤ t → cociente ν p c₀ (2 * t) ≤ K * cociente ν p c₀ t ^ 2) ∧
        ∃ t₁, t₀ ≤ t₁ ∧ K * cociente ν p c₀ t₁ < 1) ↔
      0 ≤ M ∧ ∃ B, 0 < B ∧ ∀ t, t₀ ≤ t → B ≤ t ^ p * (exp (M * t) * Q ν t) := by
  constructor
  · rintro ⟨K, K0, hK, t₁, ht₁, peq⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    refine ⟨?_, (K_exacta h hM hb hp hc ht).mp ⟨K, K0, hK⟩⟩
    obtain ⟨g0, g⟩ := una_escala h K0 t1 (fun t htt => mul_pos hc (rpow_pos_of_pos (t1.trans_le htt) _))
      (potencia_acotada hp hc t1) (fun t htt => hK t (ht₁.trans htt)) peq
    unfold cociente at peq
    set L := log (1 / (K * (Q ν t₁ / (c₀ * t₁ ^ (-p))))) / t₁ with hL
    by_contra hn
    refine hb (L - M) (by linarith [not_lt.mp hn]) ?_
    rw [add_sub_cancel]; exact g
  · rintro ⟨M0, hB⟩
    obtain ⟨K, K0, hK⟩ := (K_exacta h hM hb hp hc ht).mpr hB
    refine ⟨K, K0, hK, ?_⟩
    have lim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p M M0).const_mul (K * (exp (M * t₀) * Q ν t₀) / c₀)
    rw [mul_zero] at lim
    obtain ⟨t₁, hlt, ht₁⟩ := ((lim.eventually_lt_const one_pos).and (eventually_ge_atTop t₀)).exists
    refine ⟨t₁, ht₁, lt_of_le_of_lt ?_ hlt⟩
    have t1 : 0 < t₁ := ht.trans_le ht₁
    have h1 := h.arriba hM ht (show 0 ≤ t₁ - t₀ by linarith)
    rw [add_sub_cancel] at h1
    have e : exp (-(M * (t₁ - t₀))) = exp (M * t₀) * exp (-M * t₁) := by rw [← exp_add]; congr 1; ring
    rw [e] at h1
    have tp := rpow_pos_of_pos t1 p
    rw [cociente_eq t1]
    calc K * (t₁ ^ p * Q ν t₁ / c₀) ≤ K * (t₁ ^ p * (exp (M * t₀) * exp (-M * t₁) * Q ν t₀) / c₀) := by gcongr
      _ = _ := by ring

/- m17: la senal, 1/K -> 2/K -/
theorem m17_dicotomia (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
    (h0 : ∀ t, t₀ ≤ t → 0 < Q₀ t) (hA : ∀ t, t₀ ≤ t → Q₀ t ≤ A)
    (sub : ∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2) :
    (∀ t, t₀ ≤ t → 2 * Q₀ t / K ≤ Q ν t) ∨ ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  by_cases hd : ∀ t, t₀ ≤ t → 2 * Q₀ t / K ≤ Q ν t
  · exact Or.inl hd
  · push_neg at hd
    obtain ⟨t₁, ht₁, hlt⟩ := hd
    have q0 := h0 t₁ ht₁
    refine Or.inr ⟨_, una_escala h hK (ht.trans_le ht₁) (fun t htt => h0 t (ht₁.trans htt)) (fun t htt => hA t (ht₁.trans htt))
      (fun t htt => sub t (ht₁.trans htt)) ?_⟩
    rw [lt_div_iff₀ hK] at hlt
    rw [mul_div_assoc', div_lt_one q0]; linarith

/- m18: fluctuacion t^2 Var -> t Var -/
theorem m18_media_contra_varianza (h : Senal ν) {p t₀ : ℝ} (hp : 0 ≤ p) (ht : 0 < t₀)
    (hv : ∀ t, t₀ ≤ t → t * varianza ν t ≤ p) : ν (Iio (media ν t₀ - p / t₀)) = 0 := by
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

/- m19: media - p/t0 -> media - p/(2 t0) -/
theorem m19_media_contra_varianza (h : Senal ν) {p t₀ : ℝ} (hp : 0 ≤ p) (ht : 0 < t₀)
    (hv : ∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) : ν (Iio (media ν t₀ - p / (2 * t₀))) = 0 := by
  set s := media ν t₀ - p / (2 * t₀) with hs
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

/- m20: (15): q -> q-1 -/
theorem m20_varianza_da_quince (h : Senal ν) {q S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (hv : ∀ t, S ≤ t → t ^ 2 * varianza ν t ≤ q) : Quince (q - 1) (coste (Q ν) S T) (q * log (1 + T / S)) := by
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

/- m21: constante: log(1+T/S) -> log(T/S) -/
theorem m21_varianza_da_quince (h : Senal ν) {q S T : ℝ} (hq : 0 ≤ q) (hS : 0 < S) (hT : 0 < T)
    (hv : ∀ t, S ≤ t → t ^ 2 * varianza ν t ≤ q) : Quince q (coste (Q ν) S T) (q * log (T / S)) := by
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

/- m22: media > p -> media >= p -/
theorem m22_media_contra_varianza_exacta (h : Senal ν) :
    (∃ p t₀, 0 ≤ p ∧ 0 < t₀ ∧ (∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) ∧ p ≤ t₀ * media ν t₀) ↔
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

end Alt
end Q15
