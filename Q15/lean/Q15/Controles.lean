/-
Q15 · Controles. Vecinos falsos refutados y ejemplos que muestran que las hipótesis no están vacías.
-/
import Q15.Exacta
import Q15.Fluctuacion

namespace Q15
open Real Filter Topology MeasureTheory Set

/-- Una sola energía `m`. -/
theorem senal_dirac {m : ℝ} (hm : 0 ≤ m) : Senal (Measure.dirac m) where
  pos := by rw [Measure.dirac_apply' _ measurableSet_Iio]; simp [hm]
  fin t _ := integrable_dirac (by simp)
  ne := Measure.dirac_ne_zero

theorem Q_dirac (m t : ℝ) : Q (Measure.dirac m) t = exp (-(t * m)) := by unfold Q; exact integral_dirac _ _

/-- Todos los costes de una sola energía son cero, también con `m = 0`: (15) vale con `C = 0`. -/
theorem quince_dirac (m : ℝ) {q S T : ℝ} (hq : 0 ≤ q) : Quince q (coste (Q (Measure.dirac m)) S T) 0 := by
  intro n _
  have c0 : ∀ j, coste (Q (Measure.dirac m)) S T j = 0 := by
    intro j
    unfold coste
    rw [Q_dirac, Q_dirac, Q_dirac, ← exp_add, ← exp_nat_mul, ← exp_sub, log_exp]; push_cast; ring
  have : ∀ j ∈ Finset.Icc 1 n, exceso q (coste (Q (Measure.dirac m)) S T) j / ((j:ℝ) + 2) = 0 := by
    intro j _
    have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have lj : 0 ≤ log ((j:ℝ) + 1) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have : exceso q (coste (Q (Measure.dirac m)) S T) j = 0 := by
      unfold exceso; rw [c0]; refine max_eq_right ?_
      have : 0 ≤ q * j * log 2 := by positivity
      linarith
    rw [this, zero_div]
  rw [Finset.sum_eq_zero this]; simp

/-- **Vecino falso.** (15) sin la integrabilidad (14) no da brecha: una energía cero la cumple con `C = 0`. -/
theorem quince_sola_no_da_brecha : ¬ ∀ ν : Measure ℝ, Senal ν → ∀ q S T C : ℝ, 1 ≤ q → 0 < S → 0 < T →
    Quince q (coste (Q ν) S T) C → ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  intro H
  obtain ⟨M, M0, h⟩ := H _ (senal_dirac le_rfl) 1 1 1 0 le_rfl one_pos one_pos (quince_dirac 0 zero_le_one)
  rw [Measure.dirac_apply' _ measurableSet_Iio] at h
  simp [M0] at h

/-- **Vecino falso.** En el criterio de una escala no basta `K y(t₀) ≤ 1`: el caso marginal no tiene brecha. -/
theorem una_escala_estricta : ¬ ∀ ν : Measure ℝ, Senal ν → ∀ (Q₀ : ℝ → ℝ) (K t₀ A : ℝ), 0 < K → 0 < t₀ →
    (∀ t, t₀ ≤ t → 0 < Q₀ t) → (∀ t, t₀ ≤ t → Q₀ t ≤ A) →
    (∀ t, t₀ ≤ t → Q ν (2 * t) / Q₀ (2 * t) ≤ K * (Q ν t / Q₀ t) ^ 2) →
    K * (Q ν t₀ / Q₀ t₀) ≤ 1 → ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  intro H
  obtain ⟨M, M0, h⟩ := H _ (senal_dirac le_rfl) (fun _ => 1) 1 1 1 one_pos one_pos (fun _ _ => one_pos) (fun _ _ => le_rfl)
    (fun t _ => by simp [Q_dirac]) (by simp [Q_dirac])
  rw [Measure.dirac_apply' _ measurableSet_Iio] at h
  simp [M0] at h

/-- Las hipótesis del criterio de una escala no están vacías: con una sola energía `1` y `Q₀ = 1`, el borde que da es exactamente `1`. -/
theorem una_escala_ejemplo :
    log (1 / (1 * (Q (Measure.dirac (1:ℝ)) 1 / 1))) / 1 = 1 ∧ (Measure.dirac (1:ℝ)) (Iio 1) = 0 := by
  have e : log (1 / (1 * (Q (Measure.dirac (1:ℝ)) 1 / 1))) / 1 = 1 := by
    rw [Q_dirac]; simp
  refine ⟨e, ?_⟩
  have := (una_escala (senal_dirac zero_le_one) (Q₀ := fun _ => 1) (K := 1) (t₀ := 1) (A := 1) one_pos one_pos
    (fun _ _ => one_pos) (fun _ _ => le_rfl)
    (fun t _ => by rw [Q_dirac, Q_dirac, div_one, div_one, one_mul, ← exp_nat_mul]; refine le_of_eq ?_; congr 1; push_cast; ring)
    (by rw [Q_dirac]; simp)).2
  rw [e] at this; exact this

/-- **Vecino falso.** En el criterio de la media tampoco basta la igualdad: una energía cero tiene media y varianza cero. -/
theorem media_estricta : ¬ ∀ ν : Measure ℝ, Senal ν → ∀ p t₀ : ℝ, 0 ≤ p → 0 < t₀ →
    (∀ t, t₀ ≤ t → t ^ 2 * varianza ν t ≤ p) → p ≤ t₀ * media ν t₀ → ∃ M, 0 < M ∧ ν (Iio M) = 0 := by
  intro H
  have m0 : ∀ t, media (Measure.dirac (0:ℝ)) t = 0 := fun t => by unfold media; rw [integral_dirac]; simp
  have v0 : ∀ t, varianza (Measure.dirac (0:ℝ)) t = 0 := fun t => by unfold varianza; rw [m0, integral_dirac]; simp
  obtain ⟨M, M0, h⟩ := H _ (senal_dirac le_rfl) 0 1 le_rfl one_pos (fun t _ => by rw [v0]; simp) (by rw [m0]; simp)
  rw [Measure.dirac_apply' _ measurableSet_Iio] at h
  simp [M0] at h

/-- Con una sola energía `m` la media es `m` y la varianza cero: el criterio da el borde exacto. -/
theorem media_ejemplo {m : ℝ} (hm : 0 ≤ m) : (Measure.dirac m) (Iio (media (Measure.dirac m) 1 - 0 / 1)) = 0 ∧
    media (Measure.dirac m) 1 - 0 / 1 = m := by
  have m0 : ∀ t, media (Measure.dirac m) t = m := fun t => by
    unfold media; rw [integral_dirac, Q_dirac, mul_div_assoc, div_self (exp_pos _).ne', mul_one]
  have v0 : ∀ t, varianza (Measure.dirac m) t = 0 := fun t => by
    unfold varianza; rw [m0, integral_dirac, Q_dirac, mul_div_assoc, div_self (exp_pos _).ne']; ring
  exact ⟨media_contra_varianza (senal_dirac hm) le_rfl one_pos fun t _ => by rw [v0]; simp, by rw [m0]; simp⟩

end Q15
