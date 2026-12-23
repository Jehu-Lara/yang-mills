import Y22.Impar
import Y22.Criterio
/-! Y22, 11: lo que la cota lineal dice de los tamanos que hacen falta, y vecinos falsos. -/
open Function Ym
namespace Y22

/-- **lado minimo**, sin logaritmo: un hueco de razon r pide n ≥ (1-r) β/4 -/
theorem lado_lineal (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    (1 - r) * β / 4 ≤ n := by
  have a := cota_lineal n b0 r0 r1 h
  rw [le_div_iff₀ b0] at a; linarith

/-- **caja fija**, con β₀ explicito: pasado 4n/(1-r) no hay hueco de razon r -/
theorem caja_fija_lineal (n : ℕ) [NeZero n] {β r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (hb : 4 * n / (1 - r) < β) : ¬ HuecoT n β r := by
  intro h
  have p : 0 < 1 - r := by linarith
  have b0 : 0 < β := lt_of_le_of_lt (by positivity) hb
  have a := lado_lineal n b0 r0 r1 h
  rw [div_lt_iff₀ p] at hb; linarith

/-- **criterio de un solo tamano**: si pasa a acoplamiento β con lado m (par o impar), tiempo τ = 2^(j+1) y umbral e < 1,
entonces (1-e)/τ ≤ 4m/β -/
theorem criterio_lineal (j m : ℕ) [NeZero m] {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m)) :
    (1 - e) / 2^(j+1) ≤ 4 * m / β := by
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have q1 : (1 - e) / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
  have q0 : 0 < (1 - e) / 2^j := div_pos (by linarith) J0
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - (1 - e) / 2^j := ⟨_, rfl⟩
  have r1 : r < 1 := by linarith
  have r0 : 0 ≤ r := by linarith
  have her : e ≤ r ^ (2^j) := by
    have b := one_add_mul_le_pow (a := -((1 - e) / 2^j)) (by linarith) (2^j)
    have : 1 + ((2^j : ℕ) : ℝ) * -((1 - e) / 2^j) = e := by push_cast; field_simp; ring
    rw [this] at b
    exact b.trans (le_of_eq (by rw [hr]; ring))
  have sr0 := Real.sqrt_nonneg r
  have sr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := cota_lineal m b0 sr0 sr1 (pasa_hueco j m r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

/-- vecino falso: la constante 4 no puede bajar a 1/200, porque a β = 1/5 y lado 4 hay hueco de razon 0.885 (F21) -/
theorem c5 : ¬ ∀ β r : ℝ, 0 < β → 0 ≤ r → r < 1 → HuecoT 4 β r → 1 - r ≤ (1/200) * (4:ℕ) / β := fun h =>
  haveI : NeZero (4 * 2^0) := ⟨by norm_num⟩
  absurd (h (1/5) 0.885 (by norm_num) (by norm_num) (by norm_num) (brecha_SU2 (by norm_num) le_rfl 0)) (by norm_num)
#print axioms lado_lineal
#print axioms caja_fija_lineal
#print axioms criterio_lineal
#print axioms c5
end Y22
