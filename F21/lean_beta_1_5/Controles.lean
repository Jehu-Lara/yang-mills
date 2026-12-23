import Ym.Teorema
open Function MeasureTheory
namespace Ym
/-! Controles: las tres variantes deben FALLAR; la primera, sin cambios, debe pasar. -/
/-- **Teorema.** Red de Wilson SU(2) en 3+1 dimensiones, 0 < β ≤ 1/5, cubo espacial periodico de lado 4·2^k.
La matriz de transferencia tiene un autovector continuo y positivo φ, con autovalor l > 0, y sobre toda
funcion de L² ortogonal a φ su norma es a lo mas (0.885 l). La constante no depende de k. -/
theorem ctl_bien {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧
      (∀ x, ∫ y, T (4 * 2^k) β x y * φ y ∂(hm _) = l * φ x) ∧
      ∀ f : Conf (4 * 2^k) → ℝ, MemLp f 2 (hm _) → ∫ x, f x * φ x ∂(hm _) = 0 →
        ∫ x, (∫ y, T (4 * 2^k) β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (0.885 * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _) := by
  have aux : ∀ (n : ℕ) [NeZero n], n = 2^(k+1+1) →
      ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T n β) φ x = l * φ x) ∧
      ∀ f : Conf n → ℝ, MemLp f 2 (hm _) → I (fun x => f x * φ x) = 0 →
        nr (op (T n β) f) ≤ (0.885 * l) ^ 2 * nr f := by
    intro n hn e
    subst e
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_gen esc_SU2 h0.le h1 k
    refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have := a_L2 (K_cont (wb_peso esc_SU2 β) _) hφ n1 hs f hf o
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (nr_nn f))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  exact aux _ (by rw [pow_succ, pow_succ]; ring)

/-- **Teorema.** Red de Wilson SU(2) en 3+1 dimensiones, 0 < β ≤ 2/5, cubo espacial periodico de lado 4·2^k.
La matriz de transferencia tiene un autovector continuo y positivo φ, con autovalor l > 0, y sobre toda
funcion de L² ortogonal a φ su norma es a lo mas (0.885 l). La constante no depende de k. -/
theorem ctl_beta {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 2/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧
      (∀ x, ∫ y, T (4 * 2^k) β x y * φ y ∂(hm _) = l * φ x) ∧
      ∀ f : Conf (4 * 2^k) → ℝ, MemLp f 2 (hm _) → ∫ x, f x * φ x ∂(hm _) = 0 →
        ∫ x, (∫ y, T (4 * 2^k) β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (0.885 * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _) := by
  have aux : ∀ (n : ℕ) [NeZero n], n = 2^(k+1+1) →
      ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T n β) φ x = l * φ x) ∧
      ∀ f : Conf n → ℝ, MemLp f 2 (hm _) → I (fun x => f x * φ x) = 0 →
        nr (op (T n β) f) ≤ (0.885 * l) ^ 2 * nr f := by
    intro n hn e
    subst e
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_gen esc_SU2 h0.le h1 k
    refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have := a_L2 (K_cont (wb_peso esc_SU2 β) _) hφ n1 hs f hf o
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (nr_nn f))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  exact aux _ (by rw [pow_succ, pow_succ]; ring)

/-- **Teorema.** Red de Wilson SU(2) en 3+1 dimensiones, 0 < β ≤ 1/5, cubo espacial periodico de lado 4·2^k.
La matriz de transferencia tiene un autovector continuo y positivo φ, con autovalor l > 0, y sobre toda
funcion de L² ortogonal a φ su norma es a lo mas (0.885 l). La constante no depende de k. -/
theorem ctl_cte {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧
      (∀ x, ∫ y, T (4 * 2^k) β x y * φ y ∂(hm _) = l * φ x) ∧
      ∀ f : Conf (4 * 2^k) → ℝ, MemLp f 2 (hm _) → ∫ x, f x * φ x ∂(hm _) = 0 →
        ∫ x, (∫ y, T (4 * 2^k) β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (0.88 * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _) := by
  have aux : ∀ (n : ℕ) [NeZero n], n = 2^(k+1+1) →
      ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T n β) φ x = l * φ x) ∧
      ∀ f : Conf n → ℝ, MemLp f 2 (hm _) → I (fun x => f x * φ x) = 0 →
        nr (op (T n β) f) ≤ (0.88 * l) ^ 2 * nr f := by
    intro n hn e
    subst e
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_gen esc_SU2 h0.le h1 k
    refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have := a_L2 (K_cont (wb_peso esc_SU2 β) _) hφ n1 hs f hf o
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (nr_nn f))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  exact aux _ (by rw [pow_succ, pow_succ]; ring)

/-- **Teorema.** Red de Wilson SU(2) en 3+1 dimensiones, 0 < β ≤ 1/5, cubo espacial periodico de lado 4·2^k.
La matriz de transferencia tiene un autovector continuo y positivo φ, con autovalor l > 0, y sobre toda
funcion de L² ortogonal a φ su norma es a lo mas (0.885 l). La constante no depende de k. -/
theorem ctl_ortog {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧
      (∀ x, ∫ y, T (4 * 2^k) β x y * φ y ∂(hm _) = l * φ x) ∧
      ∀ f : Conf (4 * 2^k) → ℝ, MemLp f 2 (hm _) → True →
        ∫ x, (∫ y, T (4 * 2^k) β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (0.885 * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _) := by
  have aux : ∀ (n : ℕ) [NeZero n], n = 2^(k+1+1) →
      ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T n β) φ x = l * φ x) ∧
      ∀ f : Conf n → ℝ, MemLp f 2 (hm _) → True →
        nr (op (T n β) f) ≤ (0.885 * l) ^ 2 * nr f := by
    intro n hn e
    subst e
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_gen esc_SU2 h0.le h1 k
    refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have := a_L2 (K_cont (wb_peso esc_SU2 β) _) hφ n1 hs f hf o
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (nr_nn f))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  exact aux _ (by rw [pow_succ, pow_succ]; ring)


-- fuera de lo ortogonal la cota es falsa: φ misma la viola
theorem ctl_falso {l : ℝ} {n : ℕ} [NeZero n] {β : ℝ} {φ : Conf n → ℝ} (l0 : 0 < l) (n1 : nr φ = 1)
    (h : ∀ x, op (T n β) φ x = l * φ x) : ¬ nr (op (T n β) φ) ≤ (0.885 * l) ^ 2 * nr φ := by
  have : nr (op (T n β) φ) = l ^ 2 * nr φ := by
    unfold nr; rw [← I_mul]; congr 1; ext x; rw [h x]; ring
  rw [this, n1]; intro h2; nlinarith [pow_pos l0 2]
end Ym
