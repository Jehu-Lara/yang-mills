import Y22.Linea
/-! Y22, 6: induccion en los enlaces de la linea y cota sin logaritmo. -/
open MeasureTheory Function Ym
namespace Y22

/-- base ortonormal de cuaterniones dentro de SU(2) -/
noncomputable def qq : Option (Fin 4) → SU2
  | none => 1
  | some a => ![1, qi, qj, qj * qi] a
theorem xi_qq (a c : Fin 4) : xi c (qq (some a)) = if a = c then 1 else 0 := by
  have h3 : (qj * qi).m 0 0 = 0 ∧ (qj * qi).m 1 0 = Complex.I := by
    rw [m_mul]; constructor <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [qi, qj, mk, SU2.m]
  have h0 : (1 : SU2).m 0 0 = 1 ∧ (1 : SU2).m 1 0 = 0 := by
    constructor
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1; simp
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0; simp
  fin_cases a <;> fin_cases c <;> simp [qq, xi, h3.1, h3.2, h0.1, h0.2] <;> simp [qi, qj, mk, SU2.m]

theorem s_exp (g : SU2) (a : Fin 4) : sU (qq (some a) * g) = xi a g⁻¹ := by
  have := sU_pd g⁻¹ (qq (some a))
  rw [inv_inv] at this; rw [this]; simp only [xi_qq]; simp
theorem s_exp' (A B : SU2) (a : Fin 4) : sU (A * qq (some a) * B) = xi a (B * A)⁻¹ := by
  rw [← s_exp, mul_assoc, esc_SU2.cyc, mul_assoc]
theorem s_lin (A B u : SU2) : ∑ a, xi a u * sU (A * qq (some a) * B) = sU (A * u * B) := by
  simp only [s_exp']
  rw [mul_assoc, esc_SU2.cyc, mul_assoc]
  have := sU_pd (B * A)⁻¹ u
  rw [inv_inv] at this; rw [this]
  exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)

variable {X : Type} [GC X]
/-- coordenadas del enlace p -/
def cx (p : X → SU2) (x : X) : Fin 4 → ℝ := fun c => xi c (p x)
def cc : Bool → Option (Fin 4) → ℝ
  | false, none => 1
  | false, some _ => 0
  | true, none => 0
  | true, some _ => 1
noncomputable def e0 : Bool → SU2 → ℝ
  | false, _ => 1
  | true, A => sU A
/-- forma bilineal de la linea: con indicador `true` lleva la derivada en cada enlace -/
noncomputable def LL (β : ℝ) : List (X → SU2) → Bool → SU2 → Bool → SU2 → X × X → ℝ
  | [], f, A, f', B, _ => e0 f A * e0 f' B
  | p :: l, f, A, f', B, z => ∑ a, ∑ b, cc f a * cc f' b * Mab β (cx p z.1) (cx p z.2) a b * LL β l f (A * qq a) f' (B * qq b) z
noncomputable def WL (β : ℝ) : List (X → SU2) → X × X → ℝ
  | [], _ => 1
  | p :: l, z => Real.exp (β * ∑ c, cx p z.1 c * cx p z.2 c) * WL β l z
noncomputable def XL (l : List (X → SU2)) (x : X) : SU2 := (l.map (fun p => p x)).prod

theorem cx_cont {p : X → SU2} (hp : Continuous p) : Continuous (cx p) := continuous_pi (fun c => (xi_cont c).comp hp)
theorem WL_cont (β : ℝ) {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) : Continuous (WL β l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    have := cx_cont (hl p (by simp))
    have := ih (fun q hq => hl q (by simp [hq]))
    simp only [WL]; fun_prop
theorem WL_pos (β : ℝ) (l : List (X → SU2)) (z : X × X) : 0 < WL β l z := by
  induction l with
  | nil => exact one_pos
  | cons p l ih => exact mul_pos (Real.exp_pos _) ih
theorem Mab_cont (β : ℝ) (a b : Option (Fin 4)) {Y : Type} [TopologicalSpace Y] {f g : Y → Fin 4 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => Mab β (f y) (g y) a b) := by
  cases a <;> cases b <;> simp only [Mab] <;> fun_prop
theorem LL_cont (β : ℝ) {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) (f f' : Bool) :
    ∀ {A B : X × X → SU2}, Continuous A → Continuous B → Continuous (fun z => LL β l f (A z) f' (B z) z) := by
  induction l with
  | nil =>
    intro A B hA hB
    cases f <;> cases f' <;> simp only [LL, e0]
    · exact continuous_const
    · exact continuous_const.mul (s_cont hB)
    · exact (s_cont hA).mul continuous_const
    · exact (s_cont hA).mul (s_cont hB)
  | cons p l ih =>
    intro A B hA hB
    have hp := cx_cont (hl p (by simp))
    simp only [LL]
    exact continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun b _ =>
      (continuous_const.mul (Mab_cont β a b (hp.comp continuous_fst) (hp.comp continuous_snd))).mul
        (ih (fun q hq => hl q (by simp [hq])) (hA.mul continuous_const) (hB.mul continuous_const))))

/-- **la forma de la linea es ≥ 0** -/
theorem lista {β : ℝ} (hb : 0 < β) {N : X × X → ℝ} (cN : Continuous N)
    (hN : ∀ F : X → ℝ, Continuous F → 0 ≤ I (fun z : X × X => F z.1 * F z.2 * N z)) :
    ∀ (l : List (X → SU2)), (∀ p ∈ l, Continuous p) → ∀ {κ : Type} [Fintype κ] (G : κ → X → ℝ) (τ : κ → Bool) (A : κ → X → SU2),
      (∀ k, Continuous (G k)) → (∀ k, Continuous (A k)) →
      0 ≤ I (fun z : X × X => ∑ k, ∑ k', G k z.1 * G k' z.2 * (N z * WL β l z) * LL β l (τ k) (A k z.1) (τ k') (A k' z.2) z) := by
  intro l
  induction l with
  | nil =>
    intro _ κ _ G τ A cG cA
    have c : Continuous (fun x => ∑ k, G k x * e0 (τ k) (A k x)) := continuous_finset_sum _ (fun k _ => (cG k).mul (by
      cases τ k
      · exact continuous_const
      · exact s_cont (cA k)))
    have := hN _ c
    refine this.trans (le_of_eq ?_)
    congr 1; ext z; simp only [WL, LL, mul_one]
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun k' _ => by ring)
  | cons p l ih =>
    intro hl κ _ G τ A cG cA
    have hl' : ∀ q ∈ l, Continuous q := fun q hq => hl q (by simp [hq])
    have hp := cx_cont (hl p (by simp))
    have key := paso (κ := κ × Option (Fin 4)) hb hp (fun x c => xi_abs c (p x)) (fun k => k.2)
      (F := fun k x => G k.1 x * cc (τ k.1) k.2) (fun k => (cG k.1).mul continuous_const)
      (C := fun k k' z => (N z * WL β l z) * LL β l (τ k.1) (A k.1 z.1 * qq k.2) (τ k'.1) (A k'.1 z.2 * qq k'.2) z)
      (fun k k' => (cN.mul (WL_cont β hl')).mul (LL_cont β hl' _ _ (((cA _).comp continuous_fst).mul continuous_const)
        (((cA _).comp continuous_snd).mul continuous_const)))
      (fun t => by
        have := ih hl' (κ := κ × Option (Fin 4)) (fun k x => G k.1 x * cc (τ k.1) k.2 * (opc β k.2 (cx p x) t * P4 β (cx p x) t))
          (fun k => τ k.1) (fun k x => A k.1 x * qq k.2)
          (fun k => ((cG k.1).mul continuous_const).mul (opP_cont β k.2 hp continuous_const))
          (fun k => (cA k.1).mul continuous_const)
        refine this.trans (le_of_eq ?_)
        congr 1; ext z
        exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun k' _ => by ring)))
    refine key.trans (le_of_eq ?_)
    congr 1; ext z
    simp only [Fintype.sum_prod_type, WL, LL]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [← Finset.mul_sum]; ring

/-! ### Valores de la forma -/
theorem LL_ff (β : ℝ) (l : List (X → SU2)) (z : X × X) : ∀ A B, LL β l false A false B z = 1 := by
  induction l with
  | nil => intro A B; simp [LL, e0]
  | cons p l ih => intro A B; simp only [LL, Fintype.sum_option, cc, ih]; simp [Mab]
theorem XL_cons (p : X → SU2) (l : List (X → SU2)) (x : X) : XL (p :: l) x = p x * XL l x := by simp [XL]
theorem LL_ft (β : ℝ) (l : List (X → SU2)) (z : X × X) : ∀ A B, LL β l false A true B z = sU (B * XL l z.1) := by
  induction l with
  | nil => intro A B; simp [LL, e0, XL]
  | cons p l ih =>
    intro A B; simp only [LL, Fintype.sum_option, cc, ih]; simp only [Mab, zero_mul, mul_zero, zero_add, one_mul, Finset.sum_const_zero, add_zero]
    rw [XL_cons, ← mul_assoc, ← s_lin]; rfl
theorem LL_tf (β : ℝ) (l : List (X → SU2)) (z : X × X) : ∀ A B, LL β l true A false B z = sU (A * XL l z.2) := by
  induction l with
  | nil => intro A B; simp [LL, e0, XL]
  | cons p l ih =>
    intro A B; simp only [LL, Fintype.sum_option, cc, ih]; simp only [Mab, zero_mul, mul_zero, zero_add, one_mul, mul_one, Finset.sum_const_zero, add_zero]
    rw [XL_cons, ← mul_assoc, ← s_lin]; rfl
theorem LL_tt (β : ℝ) (p : X → SU2) (l : List (X → SU2)) (z : X × X) (A B : SU2) :
    LL β (p :: l) true A true B z = ∑ a, ∑ b, (cx p z.2 a * cx p z.1 b + if a = b then 1/β else 0)
      * LL β l true (A * qq (some a)) true (B * qq (some b)) z := by
  simp only [LL, Fintype.sum_option, cc]; simp [Mab]
/-- lineal en el primer argumento -/
theorem LL_l1 (β : ℝ) (l : List (X → SU2)) (z : X × X) (v : SU2) : ∀ A C B,
    ∑ a, xi a v * LL β l true (A * qq (some a) * C) true B z = LL β l true (A * v * C) true B z := by
  induction l with
  | nil => intro A C B; simp only [LL, e0]; rw [← s_lin, Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => by ring)
  | cons p l ih =>
    intro A C B; simp only [LL_tt]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_assoc (A * v) C, ← ih, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [mul_assoc (A * qq (some a)) C]; ring)
theorem LL_l2 (β : ℝ) (l : List (X → SU2)) (z : X × X) (v : SU2) : ∀ A B C,
    ∑ a, xi a v * LL β l true A true (B * qq (some a) * C) z = LL β l true A true (B * v * C) z := by
  induction l with
  | nil => intro A B C; simp only [LL, e0]; rw [← s_lin, Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
  | cons p l ih =>
    intro A B C; simp only [LL_tt]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_assoc (B * v) C, ← ih, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [mul_assoc (B * qq (some a)) C]; ring)

/-- (1/4)((1+4/β)^n - 1) -/
noncomputable def Cn (β : ℝ) (n : ℕ) : ℝ := (1/4) * ((1 + 4/β) ^ n - 1)
theorem LL_cota {β : ℝ} (hb : 0 < β) (l : List (X → SU2)) (z : X × X) : ∀ A B,
    |LL β l true A true B z - sU (A * XL l z.2) * sU (B * XL l z.1)| ≤ Cn β l.length := by
  induction l with
  | nil => intro A B; simp [LL, e0, XL, Cn]
  | cons p l ih =>
    intro A B
    have e1 : LL β (p :: l) true A true B z = LL β l true (A * p z.2) true (B * p z.1) z
        + (1/β) * ∑ a, LL β l true (A * qq (some a)) true (B * qq (some a)) z := by
      rw [LL_tt]
      have h1 := LL_l1 β l z (p z.2) A 1 (B * p z.1)
      simp only [mul_one] at h1
      rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have h2 := LL_l2 β l z (p z.1) (A * qq (some a)) B 1
      simp only [mul_one] at h2
      rw [← h2, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => by simp only [cx]; ring)
    have e2 : ∑ a, sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)
        = sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹) := by
      rw [sU_pd]; exact Finset.sum_congr rfl (fun a _ => by rw [s_exp', s_exp'])
    have e3 := esc_SU2.abs ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)
    have e4 : LL β (p :: l) true A true B z - sU (A * XL (p :: l) z.2) * sU (B * XL (p :: l) z.1)
        = (LL β l true (A * p z.2) true (B * p z.1) z - sU (A * p z.2 * XL l z.2) * sU (B * p z.1 * XL l z.1))
          + (1/β) * (∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)) + sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)) := by
      rw [e1, ← e2, ← Finset.sum_add_distrib, XL_cons, XL_cons, mul_assoc A, mul_assoc B]
      simp only [sub_add_cancel]; ring
    rw [e4]
    have s1 : |∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1))| ≤ 4 * Cn β l.length := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun a _ => ih (A * qq (some a)) (B * qq (some a)))).trans ?_)
      simp
    have b0 : 0 < 1/β := by positivity
    calc _ ≤ Cn β l.length + (1/β) * (4 * Cn β l.length + 1) := by
          refine (abs_add_le _ _).trans (add_le_add (ih _ _) ?_)
          rw [abs_mul, abs_of_pos b0]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add s1 e3)) b0.le
      _ = Cn β (p :: l).length := by simp only [Cn, List.length_cons, pow_succ]; ring

/-- **desigualdad de Dirichlet de la linea, sin logaritmo ni volumen** -/
theorem una_linea {β : ℝ} (hb : 0 < β) {N : X × X → ℝ} (cN : Continuous N) (N0 : ∀ z, 0 ≤ N z)
    (hN : ∀ F : X → ℝ, Continuous F → 0 ≤ I (fun z : X × X => F z.1 * F z.2 * N z))
    {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) {ψ : X → ℝ} (cψ : Continuous ψ) (ψ0 : ∀ x, 0 ≤ ψ x) :
    I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2)
      ≤ Cn β l.length * I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by
  have cX : Continuous (XL l) := by
    clear hN
    induction l with
    | nil => exact continuous_const
    | cons p l ih =>
      have e : XL (p :: l) = fun x => p x * XL l x := funext (XL_cons p l)
      rw [e]; exact (hl p (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))
  have cW := WL_cont β hl
  have csx := s_cont cX
  have k := lista hb cN hN l hl (κ := Bool) (fun k x => if k then - ψ x else ψ x * sU (XL l x)) id (fun _ _ => 1)
    (fun k => by cases k <;> simp <;> fun_prop) (fun _ => continuous_const)
  have cM : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by fun_prop
  have cL := LL_cont β hl true true (A := fun _ => 1) (B := fun _ => 1) continuous_const continuous_const
  rw [← I_mul]
  have s1 : Continuous (fun z : X × X => sU (XL l z.1)) := csx.comp continuous_fst
  have s2 : Continuous (fun z : X × X => sU (XL l z.2)) := csx.comp continuous_snd
  have cD : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) :=
    cM.mul ((s1.sub s2).pow 2)
  have e : (fun z : X × X => ∑ k : Bool, ∑ k' : Bool, (if k then - ψ z.1 else ψ z.1 * sU (XL l z.1)) *
      (if k' then - ψ z.2 else ψ z.2 * sU (XL l z.2)) * (N z * WL β l z) * LL β l (id k) 1 (id k') 1 z)
      = fun z => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z) := by
    ext z; simp only [Fintype.sum_bool, id, if_true, Bool.false_eq_true, if_false, LL_ff, LL_ft, LL_tf, one_mul]; ring
  rw [e] at k
  have m : I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z))
      ≤ I (fun z : X × X => Cn β l.length * (ψ z.1 * ψ z.2 * (N z * WL β l z))
          - ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) := by
    refine I_mono (cM.mul ((((s1.mul s2).sub (s1.pow 2)).sub (s2.pow 2)).add cL)) ((cM.const_mul _).sub cD) (fun z => ?_)
    have h1 := (abs_le.1 (LL_cota hb l z 1 1)).2
    simp only [one_mul] at h1
    have h2 : 0 ≤ ψ z.1 * ψ z.2 * (N z * WL β l z) := mul_nonneg (mul_nonneg (ψ0 _) (ψ0 _)) (mul_nonneg (N0 z) (WL_pos β l z).le)
    nlinarith
  rw [I_sub (cM.const_mul _) cD] at m
  linarith
end Y22
