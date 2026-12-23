/-
Q15 · Parte 4. La versión de (15) que la barrera de escala no toca.
Se compara la señal con la del límite libre: `y(t) = Q(t) / Q₀(t)`.
Si `y(2t) ≤ K y(t)²` a toda distancia y `K y(t₀) < 1` en un solo tiempo, hay brecha explícita.
-/
import Q15.Senal

namespace Q15
open Real Filter Topology MeasureTheory Set
variable {ν : Measure ℝ}

/-- Iterar `y(2t) ≤ K y(t)²`. -/
theorem iterada {y : ℝ → ℝ} {K t₀ : ℝ} (hK : 0 < K) (ht : 0 < t₀) (hy : ∀ t, t₀ ≤ t → 0 ≤ y t)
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

/-- **Criterio de una escala.** `Q₀` es la señal de comparación (la libre), acotada por una constante a partir de `t₀`.
Si el cociente `y = Q/Q₀` cumple `y(2t) ≤ K y(t)²` para `t ≥ t₀` y `K y(t₀) < 1`, no hay energías por debajo de
`log (1/(K y(t₀))) / t₀`. -/
theorem una_escala (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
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

/-- El campo libre sin masa es el caso marginal: con `Q₀` él mismo, `y ≡ 1`, y vale con `K = 1` sin que `K y < 1`. -/
theorem marginal (Q₀ : ℝ → ℝ) (h0 : ∀ t, 0 < t → 0 < Q₀ t) :
    (∀ t, 0 < t → Q₀ (2 * t) / Q₀ (2 * t) ≤ 1 * (Q₀ t / Q₀ t) ^ 2) ∧ ∀ t, 0 < t → ¬ (1 * (Q₀ t / Q₀ t) < 1) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [div_self (h0 t ht).ne', div_self (h0 _ (by positivity)).ne']; norm_num
  · rw [div_self (h0 t ht).ne']; norm_num

end Q15
