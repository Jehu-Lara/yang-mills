import Y22.Par
/-! Y22, 4: lo que el teorema de lado par dice de los tamanos que hacen falta. -/
open Function Ym
namespace Y22

/-- la prueba de un solo tamano, si pasa, da un hueco -/
theorem pasa_hueco (j m : ℕ) [NeZero m] {e r β : ℝ} (r0 : 0 ≤ r) (her : e ≤ r ^ (2^j))
    (hn : Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m)) : HuecoT m β (√r) := by
  have hw : Peso (wW β) := wb_peso esc_SU2 β
  have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
  have z1 : Z (wW β) (Toro (2^(j+1)) m m m) = tr (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1))) := by
    have := Z_cons' hw (Cubo m) (2^(j+1)) (dos_le j)
    rw [show comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)) = Kp (T m β) (2^(j+1)-1) by
      have := kp_add (K_cont hw (Cubo m)) (2^j-1) (2^j-1)
      rw [show 2^j - 1 + (2^j - 1) + 1 = 2^(j+1) - 1 by rw [pow_succ]; omega] at this; exact this]
    exact this
  have z2 : Z (wW β) (Toro (2^(j+2)) m m m) = tr (comp (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)))
      (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)))) := by
    have := Z_cons' hw (Cubo m) (2^(j+2)) (dos_le (j+1))
    rw [show comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)) = Kp (T m β) (2^(j+1)-1) by
      have := kp_add (K_cont hw (Cubo m)) (2^j-1) (2^j-1)
      rw [show 2^j - 1 + (2^j - 1) + 1 = 2^(j+1) - 1 by rw [pow_succ]; omega] at this; exact this,
      show comp (Kp (T m β) (2^(j+1)-1)) (Kp (T m β) (2^(j+1)-1)) = Kp (T m β) (2^(j+2)-1) by
      have h2 : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
      have := kp_add (K_cont hw (Cubo m)) (2^(j+1)-1) (2^(j+1)-1)
      rw [show 2^(j+1) - 1 + (2^(j+1) - 1) + 1 = 2^(j+2) - 1 by rw [pow_succ 2 (j+1)]; omega] at this; exact this]
    exact this
  rw [z1, z2] at hn
  obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := hueco (K_cont hw (Cubo m)) (K_sim hw _) (K_pos hw _) j r0 her hn
  refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
  have a := a_L2 (K_cont hw (Cubo m)) hφ n1 hs f hf o
  rw [mul_pow, Real.sq_sqrt r0]; exact a

/-- **Teorema.** Si la prueba de un solo tamano Z(τ × m³)² ≤ (1+e) Z(2τ × m³), con τ = 2^(j+1), m par y e < 1,
pasa a acoplamiento β, entonces (1-e)/τ ≤ 4 m² (25 + 24 log(2√(7β)+3))/β. O sea: τ m² crece al menos como β/log β. -/
theorem criterio_par (j k : ℕ) {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) (k+k+2) (k+k+2) (k+k+2)) ^ 2
      ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) (k+k+2) (k+k+2) (k+k+2))) :
    (1 - e) / 2^(j+1) ≤ 4 * ((k+k+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β := by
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
  have h := cota_par k b0 sr0 sr1 (pasa_hueco j (k+k+2) r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

/-- **Lado minimo.** Un hueco de razon r a acoplamiento β en un cubo de lado par n pide
n² ≥ (1-r) β / (4 (25 + 24 log(2√(7β)+3))). -/
theorem lado_minimo (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    (1 - r) * β / (4 * (25 + 24 * Real.log (2 * √(7 * β) + 3))) ≤ ((m+m+2 : ℕ) : ℝ) ^ 2 := by
  have a := cota_par m b0 r0 r1 h
  have lg : 0 ≤ Real.log (2 * √(7 * β) + 3) := Real.log_nonneg (by linarith [Real.sqrt_nonneg (7 * β)])
  rw [le_div_iff₀ b0] at a
  rw [div_le_iff₀ (by positivity)]; linarith
#print axioms criterio_par
#print axioms lado_minimo
end Y22
