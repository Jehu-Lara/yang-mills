/-
Q15 · La desigualdad (15): qué implica y por qué.
Parte 1. Solo sucesiones reales: telescopio, sumas y la barrera de escala.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Q15
open Finset Real Filter Topology

/-- Exceso de un coste sobre el presupuesto `q j log 2 + log (j+1)`. -/
noncomputable def exceso (q : ℝ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (r j - q * j * log 2 - log (j + 1)) 0

/-- La desigualdad (15) con constante `C`: una cota para toda lista finita. -/
def Quince (q : ℝ) (r : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Icc 1 n, exceso q r j / (j + 2) ≤ C * log (n + 2)

theorem exceso_nonneg (q : ℝ) (r : ℕ → ℝ) (j : ℕ) : 0 ≤ exceso q r j := le_max_right _ _

theorem coste_le (q : ℝ) (r : ℕ → ℝ) (j : ℕ) :
    r j ≤ q * j * log 2 + log (j + 1) + exceso q r j := by
  have := le_max_left (r j - q * j * log 2 - log (j + 1)) 0
  unfold exceso; linarith

theorem Quince.nonneg {q : ℝ} {r : ℕ → ℝ} {C : ℝ} (h : Quince q r C) : 0 ≤ C := by
  have h1 := h 1 le_rfl
  have h0 : 0 ≤ ∑ j ∈ Icc 1 1, exceso q r j / ((j:ℝ) + 2) :=
    sum_nonneg fun j _ => div_nonneg (exceso_nonneg q r j) (by positivity)
  have hl : 0 < log (((1:ℕ):ℝ) + 2) := log_pos (by norm_num)
  by_contra hc
  exact absurd (h0.trans h1) (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hc) hl))

/-! ### Telescopio -/

/-- Si `r_j = 2 ℓ_j - ℓ_{j+1}`, el valor `ℓ_j` es una media de los costes posteriores más un resto. -/
theorem telescopio {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) (j m : ℕ) :
    l j = ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * r (j + i) + (1 / 2 : ℝ) ^ m * l (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, h (j + m), ← add_assoc j m 1]
    rw [ih]; ring

theorem s0 (m : ℕ) : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
  have : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [this]; linarith [pow_pos (show (0:ℝ) < 1 / 2 by norm_num) m]

theorem s1 (m : ℕ) : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * (i : ℝ) ≤ 1 := by
  have : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * (i : ℝ) = 1 - ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [this]; have := pow_pos (show (0:ℝ) < 1 / 2 by norm_num) m; nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem s2 (m : ℕ) : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * (1 + (i : ℝ)) ^ 2 ≤ 6 := by
  have : ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * (1 + (i : ℝ)) ^ 2 = 6 - ((m : ℝ) ^ 2 + 4 * m + 6) * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [this]
  have := pow_pos (show (0:ℝ) < 1 / 2 by norm_num) m
  have : 0 ≤ ((m:ℝ) ^ 2 + 4 * m + 6) * (1 / 2) ^ m := by positivity
  linarith

/-- Suma ponderada de los excesos posteriores. -/
noncomputable def D (q : ℝ) (r : ℕ → ℝ) (m j : ℕ) : ℝ :=
  ∑ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * exceso q r (j + i)

theorem log_suma (a i : ℕ) (ha : 1 ≤ a) : log ((a:ℝ) + i) ≤ log a + i := by
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ) + i ≤ a * exp i := by
    have := add_one_le_exp (i:ℝ)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  calc log ((a:ℝ) + i) ≤ log (a * exp i) := log_le_log (by positivity) h2
    _ = log a + i := by rw [log_mul (by positivity) (exp_pos _).ne', log_exp]

/-- Cota de `ℓ_j` por el presupuesto, los excesos y el resto. -/
theorem nivel {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) {q : ℝ} (hq : 0 ≤ q) (j m : ℕ) (hl : 0 ≤ log ((j:ℝ) + 1)) :
    l j ≤ q * j * log 2 + log (j + 1) + (q * log 2 + 1) + D q r m j + (1 / 2 : ℝ) ^ m * l (j + m) := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have key : ∀ i ∈ range m, (1 / 2 : ℝ) ^ (i + 1) * r (j + i) ≤
      (1 / 2 : ℝ) ^ (i + 1) * (q * j * log 2 + log (j + 1)) + (1 / 2 : ℝ) ^ (i + 1) * i * (q * log 2 + 1)
        + (1 / 2 : ℝ) ^ (i + 1) * exceso q r (j + i) := by
    intro i _
    have h1 := coste_le q r (j + i)
    have h2 := log_suma (j + 1) i (by omega)
    push_cast at h1 h2
    have h3 : log ((j:ℝ) + i + 1) ≤ log (j + 1) + i := by
      have : (j:ℝ) + i + 1 = j + 1 + i := by ring
      rw [this]; exact h2
    have hp : (0:ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
    have : r (j + i) ≤ (q * j * log 2 + log (j + 1)) + i * (q * log 2 + 1) + exceso q r (j + i) := by nlinarith
    calc _ ≤ (1 / 2 : ℝ) ^ (i + 1) * ((q * j * log 2 + log (j + 1)) + i * (q * log 2 + 1) + exceso q r (j + i)) :=
          mul_le_mul_of_nonneg_left this hp
      _ = _ := by ring
  have hs := sum_le_sum key
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul] at hs
  have hA : 0 ≤ q * j * log 2 + log ((j:ℝ) + 1) := by positivity
  have hB : 0 ≤ q * log 2 + 1 := by positivity
  have e1 := mul_le_mul_of_nonneg_right (s0 m) hA
  have e2 := mul_le_mul_of_nonneg_right (s1 m) hB
  rw [telescopio h j m]
  unfold D
  linarith

/-- La suma ponderada de los `D_j` crece a lo más como el logaritmo. -/
theorem suma_D {q C : ℝ} {r : ℕ → ℝ} (h : Quince q r C) (m n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, D q r m j / (j + 2) ≤ 6 * C * log (n + 2) := by
  have hC := h.nonneg
  have hL : 1 ≤ log ((n:ℝ) + 2) := by
    have h3 : (3:ℝ) ≤ n + 2 := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                                  linarith
    have : exp 1 ≤ (n:ℝ) + 2 := by linarith [exp_one_lt_d9]
    calc (1:ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ _ := log_le_log (exp_pos 1) this
  unfold D
  simp_rw [sum_div]
  rw [sum_comm]
  have key : ∀ i ∈ range m, ∑ j ∈ Icc 1 n, (1 / 2 : ℝ) ^ (i + 1) * exceso q r (j + i) / ((j:ℝ) + 2)
      ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 + i) ^ 2 * (C * log (n + 2)) := by
    intro i _
    have a1 : ∀ j ∈ Icc 1 n, (1 / 2 : ℝ) ^ (i + 1) * exceso q r (j + i) / ((j:ℝ) + 2)
        ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 + i) * (exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2)) := by
      intro j _
      have he := exceso_nonneg q r (j + i)
      have : exceso q r (j + i) / ((j:ℝ) + 2) ≤ (1 + i) * (exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have : (j:ℝ) + i + 2 ≤ (1 + i) * (j + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
        nlinarith
      calc _ = (1 / 2 : ℝ) ^ (i + 1) * (exceso q r (j + i) / ((j:ℝ) + 2)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) * ((1 + i) * (exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have a2 : ∑ j ∈ Icc 1 n, exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2) ≤ C * log (((n + i : ℕ):ℝ) + 2) := by
      refine le_trans ?_ (h (n + i) (by omega))
      rw [← sum_image (s := Icc 1 n) (g := fun j => j + i) (f := fun k => exceso q r k / ((k:ℝ) + 2)) (by intro a _ b _ hab; simpa using hab)]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => div_nonneg (exceso_nonneg q r k) (by positivity)
      intro k hk; simp only [mem_image, mem_Icc] at hk ⊢; omega
    have a3 : log (((n + i : ℕ):ℝ) + 2) ≤ (1 + i) * log (n + 2) := by
      have := log_suma (n + 2) i (by omega)
      push_cast at this ⊢
      have e : (n:ℝ) + i + 2 = n + 2 + i := by ring
      rw [e]; nlinarith [Nat.cast_nonneg (α := ℝ) i]
    calc _ ≤ ∑ j ∈ Icc 1 n, (1 / 2 : ℝ) ^ (i + 1) * (1 + i) * (exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2)) := sum_le_sum a1
      _ = (1 / 2 : ℝ) ^ (i + 1) * (1 + i) * ∑ j ∈ Icc 1 n, (exceso q r (j + i) / (((j + i : ℕ):ℝ) + 2)) := by rw [mul_sum]
      _ ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 + i) * (C * ((1 + i) * log (n + 2))) := by
          refine mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left a3 hC)) (by positivity)
      _ = _ := by ring
  refine (sum_le_sum key).trans ?_
  rw [← sum_mul]
  have := mul_le_mul_of_nonneg_right (s2 m) (show 0 ≤ C * log ((n:ℝ) + 2) by positivity)
  linarith

theorem pesos (n : ℕ) : log ((n:ℝ) + 3) - log 3 ≤ ∑ j ∈ Icc 1 n, 1 / ((j:ℝ) + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : log ((n:ℝ) + 1 + 3) - log (n + 3) ≤ 1 / ((n:ℝ) + 1 + 2) := by
      rw [← log_div (by positivity) (by positivity)]
      have := log_le_sub_one_of_pos (show 0 < ((n:ℝ) + 1 + 3) / (n + 3) by positivity)
      have e : ((n:ℝ) + 1 + 3) / (n + 3) - 1 = 1 / (n + 1 + 2) := by field_simp; ring
      linarith
    push_cast; linarith

theorem pesos_arriba (n : ℕ) : ∑ j ∈ Icc 1 n, 1 / ((j:ℝ) + 2) ≤ log (n + 2) := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : 1 / ((n:ℝ) + 1 + 2) ≤ log ((n:ℝ) + 1 + 2) - log (n + 2) := by
      have := log_le_sub_one_of_pos (show 0 < ((n:ℝ) + 2) / (n + 1 + 2) by positivity)
      rw [log_div (by positivity) (by positivity)] at this
      have e : ((n:ℝ) + 2) / (n + 1 + 2) - 1 = - (1 / (n + 1 + 2)) := by field_simp; ring
      linarith
    push_cast; linarith

/-- **Núcleo de (15).** Con (15), los valores `exp (-ℓ_j) 2^{qj}` no pueden tener suma acotada
si el resto del telescopio se hace pequeño. -/
theorem nucleo {l r : ℕ → ℝ} (h : ∀ j, r j = 2 * l j - l (j + 1)) {q C : ℝ} (hq : 0 ≤ q) (h15 : Quince q r C)
    (resto : ∀ n : ℕ, ∃ m : ℕ, ∀ j ∈ Icc 1 n, (1 / 2 : ℝ) ^ m * l (j + m) ≤ 1) (B : ℝ) :
    ∃ n : ℕ, B < ∑ j ∈ Icc 1 n, exp (-(l j)) * exp (q * j * log 2) := by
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
  have key : ∀ j ∈ Icc 1 n, exp (-K) * (exp (-a) * ((1 + a) * (1 / ((j:ℝ) + 2)) - D q r m j / (j + 2)))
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
  refine lt_of_lt_of_le ?_ (sum_le_sum key)
  rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum]
  have W := pesos n
  have W' : log ((n:ℝ) + 2) ≤ log (n + 3) := log_le_log (by positivity) (by linarith)
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have h8 : (1 + a) * (∑ j ∈ Icc 1 n, 1 / ((j:ℝ) + 2)) - ∑ j ∈ Icc 1 n, D q r m j / ((j:ℝ) + 2)
      ≥ exp K * exp a * (|B| + 1) := by
    have : (1 + a) * (log ((n:ℝ) + 2) - log 3) ≤ (1 + a) * ∑ j ∈ Icc 1 n, 1 / ((j:ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : (1 + a) * log ((n:ℝ) + 2) - 6 * C * log (n + 2) ≥ log (n + 2) := by rw [ha]; nlinarith
    have : 0 ≤ (1 + a) * log 3 := by positivity
    linarith
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (exp_pos (-a)).le) (exp_pos (-K)).le
  have e : exp (-K) * (exp (-a) * (exp K * exp a * (|B| + 1))) = |B| + 1 := by
    rw [exp_neg, exp_neg]; field_simp
  rw [e] at h10
  linarith [le_abs_self B]

/-! ### Barrera de escala -/

/-- Un coste que crece como `p j log 2` con `p > q` no cumple (15) con ninguna constante. -/
theorem potencia_viola {q p c : ℝ} (hp : q < p) {r : ℕ → ℝ} (hr : ∀ j : ℕ, 1 ≤ j → p * j * log 2 - c ≤ r j) (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * log (n + 2) < ∑ j ∈ Icc 1 n, exceso q r j / (j + 2) := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  set δ := (p - q) * log 2 with hδ
  have δ0 : 0 < δ := mul_pos (by linarith) l2
  have logle : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ, 0 < x → log x ≤ ε * x - log ε := by
    intro ε he x hx
    have := log_le_sub_one_of_pos (mul_pos he hx)
    rw [log_mul he.ne' hx.ne'] at this; linarith
  set c' := |c| + |log (δ / 2)| + 3 * δ / 2 with hc'
  have c0 : 0 ≤ c' := by positivity
  have term : ∀ j : ℕ, 1 ≤ j → δ / 2 - c' * (1 / ((j:ℝ) + 2)) ≤ exceso q r j / (j + 2) := by
    intro j hj
    have h1 := hr j hj
    have h2 := logle (δ / 2) (by positivity) ((j:ℝ) + 1) (by positivity)
    have h3 : δ * j - c - log (j + 1) ≤ exceso q r j := by
      refine le_trans ?_ (le_max_left _ _); rw [hδ]; linarith
    have h4 : (δ / 2) * ((j:ℝ) + 2) - c' ≤ exceso q r j := by
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast hj
      have : -|log (δ / 2)| ≤ log (δ / 2) := neg_abs_le _
      have : c ≤ |c| := le_abs_self c
      rw [hc']; nlinarith
    rw [le_div_iff₀ (by positivity)]
    have : (δ / 2 - c' * (1 / ((j:ℝ) + 2))) * (j + 2) = (δ / 2) * ((j:ℝ) + 2) - c' := by field_simp
    linarith
  set A := |C| + c' + 1 with hA
  have A0 : 0 < A := by positivity
  set ε := δ / (4 * A) with hε
  have ε0 : 0 < ε := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((δ / 2 + A * |log ε|) / (δ / 4))
  have hn' : δ / 2 + A * |log ε| < δ / 4 * n := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  have n1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; have : 0 ≤ A * |log ε| := by positivity
      simp at hn'; linarith
    · exact h
  refine ⟨n, n1, ?_⟩
  have hs : ∑ j ∈ Icc 1 n, (δ / 2 - c' * (1 / ((j:ℝ) + 2))) ≤ ∑ j ∈ Icc 1 n, exceso q r j / ((j:ℝ) + 2) :=
    sum_le_sum fun j hj => term j (mem_Icc.mp hj).1
  refine lt_of_lt_of_le ?_ hs
  rw [sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h5 := mul_le_mul_of_nonneg_left (pesos_arriba n) c0
  have L0 : 0 ≤ log ((n:ℝ) + 2) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have h6 := logle ε ε0 ((n:ℝ) + 2) (by positivity)
  have h7 : A * log ((n:ℝ) + 2) ≤ δ / 4 * (n + 2) + A * |log ε| := by
    have : -log ε ≤ |log ε| := neg_le_abs _
    have e : A * (ε * ((n:ℝ) + 2)) = δ / 4 * (n + 2) := by rw [hε]; field_simp
    nlinarith
  have h8 : C * log ((n:ℝ) + 2) + c' * log (n + 2) ≤ A * log (n + 2) := by
    have : C ≤ |C| := le_abs_self C
    rw [hA]; nlinarith
  have e : ((n + 1 - 1 : ℕ):ℝ) = n := by simp
  rw [e]; linarith

/-- **Barrera.** Si los costes a escala `s` tienden, para cada `j`, a un coste con exponente `p > q`,
ninguna constante sirve para todas las escalas: cada `C` falla en toda escala bastante pequeña. -/
theorem barrera {ι : Type*} {F : Filter ι} {q p c : ℝ} (hp : q < p) {R : ι → ℕ → ℝ} {r : ℕ → ℝ}
    (lim : ∀ j, Tendsto (fun s => R s j) F (𝓝 (r j))) (hr : ∀ j : ℕ, 1 ≤ j → p * j * log 2 - c ≤ r j) (C : ℝ) :
    ∀ᶠ s in F, ¬ Quince q (R s) C := by
  obtain ⟨n, hn, h⟩ := potencia_viola hp hr C
  have : Tendsto (fun s => ∑ j ∈ Icc 1 n, exceso q (R s) j / ((j:ℝ) + 2)) F
      (𝓝 (∑ j ∈ Icc 1 n, exceso q r j / ((j:ℝ) + 2))) := by
    refine tendsto_finset_sum _ fun j _ => ?_
    unfold exceso
    exact ((((lim j).sub_const _).sub_const _).max tendsto_const_nhds).div_const _
  filter_upwards [this.eventually_const_lt h] with s hs hq
  exact absurd (hq n hn) (not_le.mpr hs)

end Q15
