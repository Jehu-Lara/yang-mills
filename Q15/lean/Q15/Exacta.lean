/-
Q15 · Parte 6. Qué pide exactamente el criterio de una escala cuando la señal de comparación es una potencia `c₀ t^(-p)`.
`K_exacta`: hay una constante `K` si y solo si `t^p e^{Mt} Q(t)` no baja de una cota positiva (`M` es el borde exacto).
`una_escala_exacta`: el criterio completo equivale a brecha más esa misma condición.
-/
import Q15.Umbral
import Q15.Reparada

namespace Q15
open Real Filter Topology MeasureTheory Set
variable {ν : Measure ℝ}

/-- La señal dividida por la potencia `c₀ t^(-p)`. -/
noncomputable def cociente (ν : Measure ℝ) (p c₀ t : ℝ) : ℝ := Q ν t / (c₀ * t ^ (-p))

theorem potencia_acotada {p c₀ t₀ : ℝ} (hp : 0 ≤ p) (hc : 0 < c₀) (ht : 0 < t₀) :
    ∀ t, t₀ ≤ t → c₀ * t ^ (-p) ≤ c₀ * t₀ ^ (-p) := fun t htt =>
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht htt (by linarith)) hc.le

theorem cociente_eq {p c₀ t : ℝ} (ht : 0 < t) : cociente ν p c₀ t = t ^ p * Q ν t / c₀ := by
  unfold cociente
  rw [rpow_neg ht.le]
  have := rpow_pos_of_pos ht p
  field_simp

/-- Existe `K` si y solo si la señal, sin su exponencial, no cae por debajo de `B t^(-p)`. -/
theorem K_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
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

/-- **El criterio de una escala, exacto.** Con comparación `c₀ t^(-p)`, que haya `K` y un tiempo con `K y < 1`
equivale a que el borde `M` sea positivo y que `t^p e^{Mt} Q(t)` no baje de una cota positiva. -/
theorem una_escala_exacta (h : Senal ν) {M : ℝ} (hM : ν (Iio M) = 0) (hb : ∀ ε, 0 < ε → ν (Iio (M + ε)) ≠ 0)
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

/-- **Dicotomía.** Con la desigualdad de duplicación, o la señal nunca baja de `1/K` veces la de comparación, o hay brecha. -/
theorem dicotomia (h : Senal ν) {Q₀ : ℝ → ℝ} {K t₀ A : ℝ} (hK : 0 < K) (ht : 0 < t₀)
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

end Q15
