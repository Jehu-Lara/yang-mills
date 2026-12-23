import Y22.Criterio
/-! Y22, 5: enunciados vecinos que son FALSOS, refutados en Lean, y el control de que 1/4 no se puede subir. -/
open Function Ym
namespace Y22

/-- la negacion no vale para todo β: a β chico si hay hueco (F21) -/
theorem c1 : ¬ ∀ β : ℝ, 0 < β → ¬ HuecoT 4 β 0.885 := fun h =>
  haveI : NeZero (4 * 2^0) := ⟨by norm_num⟩
  h (1/5) (by norm_num) (brecha_SU2 (by norm_num) le_rfl 0)

/-- la cota no puede perder el factor de n y β: con r = 0.885 y β = 1/5, 1 - r ≤ 0 es falso -/
theorem c2 : ¬ ∀ β r : ℝ, 0 < β → 0 ≤ r → r < 1 → HuecoT 4 β r → 1 - r ≤ 0 := fun h =>
  haveI : NeZero (4 * 2^0) := ⟨by norm_num⟩
  absurd (h (1/5) 0.885 (by norm_num) (by norm_num) (by norm_num) (brecha_SU2 (by norm_num) le_rfl 0)) (by norm_num)

/-- el cuaternion (1+i+j+k)/2, de orden 6 -/
noncomputable def w6 : SU2 := mk !![(⟨1/2, 1/2⟩ : ℂ), ⟨-1/2, 1/2⟩; ⟨1/2, 1/2⟩, ⟨1/2, -1/2⟩] (by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> norm_num
  · rw [Matrix.det_fin_two_of]; apply Complex.ext <;> simp <;> norm_num)
theorem w6_s : sU w6 = 1/2 := by rw [sU_eq]; simp [w6, mk, SU2.m]
theorem w6_ss : sU (w6 * w6) = -1/2 := by
  rw [sU_eq, m_mul]; simp [w6, mk, SU2.m, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
/-- `tres` con 1 en lugar de 1/2 es falso -/
theorem c3 : ¬ ∀ a b : SU2, 1 - dd (a * b) (b * a) ^ 2 / 8 ≤ sU a ^ 2 + sU b ^ 2 + sU (a * b) ^ 2 := by
  intro h; have := h w6 w6; rw [dd_self, w6_s, w6_ss] at this; norm_num at this

/-- a β = 0 el nucleo es constante 1 y hay hueco de razon 0 con φ = 1 -/
theorem K_cero {d : ℕ} (R : Ret d) (x y : R.C SU2) : KK R 0 x y = 1 := by
  have e : wb sU 0 = fun _ => (1:ℝ) := by funext u; simp [wb]
  unfold KK; rw [e]; simp [K, M, E, I_const]
theorem hue_cero {d : ℕ} (R : Ret d) : Hue (KK R 0) 0 1 (fun _ => 1) where
  l0 := one_pos
  cont := continuous_const
  pos := fun _ => one_pos
  uno := by unfold nr; simp [I_const]
  ev := fun x => by unfold op; simp only [K_cero, mul_one, I_const]
  gap := fun f _ o => by
    simp only [mul_one] at o
    have : op (KK R 0) f = fun _ => 0 := by funext x; unfold op; simp only [K_cero, one_mul]; exact o
    rw [this]; unfold nr; simp [I_const]
/-- **1/4 es la mejor constante** posible en `lazo_grande`: a β = 0, donde φ = 1, se alcanza -/
theorem c4 (m : ℕ) {d : ℕ} (R' : Ret d) (v : R'.V) :
    I (fun x : (Ret.cons (m+m+2) R').C SU2 => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2) = 1/4 := by
  classical
  let R := Ret.cons (m+m+2) R'
  let u : ZMod (m+m+2) × R'.V := ((0 : ZMod (m+m+2)), v)
  let u1 : ZMod (m+m+2) × R'.V := ((1 : ZMod (m+m+2)), v)
  have su : R.σ 0 u = u1 := by change ((0 : ZMod (m+m+2)) + 1, v) = _; rw [zero_add]
  -- multiplica por g el primer enlace del lazo
  let G : SU2 → R.C SU2 := fun g => fun j w => if j = 0 ∧ w = u then g else 1
  have G0 : ∀ g, G g 0 u = g := fun g => if_pos ⟨rfl, rfl⟩
  have fuera : ∀ g x, ∀ k, k ≤ m+m+1 → P R (G g * x) 0 u1 k = P R x 0 u1 k := by
    intro g x k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hne : (R.σ 0)^[k] u1 ≠ u := by
        intro h
        have e := gira0 (R' := R') (n := m+m+2) k u1
        have e2 : ((1 : ZMod (m+m+2)) + (k : ZMod (m+m+2)), v) = u := e.symm.trans h
        have e3 : ((k+1 : ℕ) : ZMod (m+m+2)) = 0 := by
          have h2 : (1 : ZMod (m+m+2)) + (k : ZMod (m+m+2)) = 0 := congrArg Prod.fst e2
          push_cast; linear_combination h2
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 e3)
        omega
      have e : (G g * x) 0 ((R.σ 0)^[k] u1) = x 0 ((R.σ 0)^[k] u1) := by
        change (if (0 : Fin (d+1)) = 0 ∧ (R.σ 0)^[k] u1 = u then g else 1) * _ = _
        rw [if_neg (fun h => hne h.2), one_mul]
      change P R (G g * x) 0 u1 k * (G g * x) 0 ((R.σ 0)^[k] u1) = P R x 0 u1 k * x 0 ((R.σ 0)^[k] u1)
      rw [ih (by omega), e]
  have mueve : ∀ g x, P R (G g * x) 0 u (m+m+2) = g * P R x 0 u (m+m+2) := by
    intro g x
    rw [← lazo_base R (G g * x) 0 u (m+m+1), ← lazo_base R x 0 u (m+m+1), su, fuera g x _ le_rfl]
    change (G g 0 u * x 0 u) * _ = _
    rw [G0, mul_assoc]
  have cP := P_cont R 0 u (m+m+2)
  have cG : Continuous G := by
    refine continuous_pi (fun j => continuous_pi (fun w => ?_))
    by_cases h : j = 0 ∧ w = u
    · simp only [G, if_pos h]; exact continuous_id
    · simp only [G, if_neg h]; exact continuous_const
  let F : R.C SU2 → ℝ := fun x => sU (P R x 0 u (m+m+2)) ^ 2
  have cF : Continuous F := (s_cont cP).pow 2
  change I F = 1/4
  have a1 : I F = I (fun g : SU2 => I (fun x => F (G g * x))) := by simp only [I_left, I_const]
  have cc : Continuous (fun p : SU2 × R.C SU2 => F (G p.1 * p.2)) := cF.comp ((cG.comp continuous_fst).mul continuous_snd)
  rw [a1, I_swap cc]
  have a2 : ∀ x, I (fun g : SU2 => F (G g * x)) = 1/4 := by
    intro x
    have : (fun g : SU2 => F (G g * x)) = fun g => (fun u => sU u ^ 2) (g * P R x 0 u (m+m+2)) := by
      funext g; simp only [F, mueve]
    rw [this, I_right _ (f := fun u => sU u ^ 2) ((s_cont continuous_id).pow 2)]; exact esc_SU2.seg
  simp only [a2, I_const]
#print axioms c1
#print axioms c2
#print axioms c3
#print axioms c4
#print axioms hue_cero
end Y22
