import Y22.Caja
import Y22.Gauss
/-! Y22, 5: la desigualdad de nucleos para el producto de enlaces de una linea. -/
open MeasureTheory Function Ym
namespace Y22

/-- normal estandar en cuatro coordenadas -/
noncomputable def g4 : Measure (Fin 4 → ℝ) := Measure.pi (fun _ => g1)
instance : IsProbabilityMeasure g4 := by unfold g4; infer_instance

noncomputable def P4 (β : ℝ) (u t : Fin 4 → ℝ) : ℝ := ∏ c, ph β (u c) (t c)
/-- operador: nada, o la derivada en la coordenada a -/
noncomputable def opc (β : ℝ) : Option (Fin 4) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  | none, _, _ => 1
  | some a, u, t => de β (u a) (t a)
noncomputable def Mab (β : ℝ) (u v : Fin 4 → ℝ) : Option (Fin 4) → Option (Fin 4) → ℝ
  | none, none => 1
  | none, some b => u b
  | some a, none => v a
  | some a, some b => v a * u b + if a = b then 1/β else 0

theorem opc_prod (β : ℝ) (a : Option (Fin 4)) (u t : Fin 4 → ℝ) :
    opc β a u t = ∏ c, if a = some c then de β (u c) (t c) else 1 := by
  cases a with
  | none => simp [opc]
  | some a => simp [opc, Option.some_inj]

theorem link4 {β : ℝ} (hb : 0 < β) (u v : Fin 4 → ℝ) (a b : Option (Fin 4)) :
    ∫ t, opc β a u t * opc β b v t * (P4 β u t * P4 β v t) ∂g4 = Mab β u v a b * Real.exp (β * ∑ c, u c * v c) := by
  let f : Fin 4 → ℝ → ℝ := fun c t => (if a = some c then de β (u c) t else 1) * (if b = some c then de β (v c) t else 1)
    * (ph β (u c) t * ph β (v c) t)
  let k : Fin 4 → ℝ := fun c => if a = some c then (if b = some c then u c * v c + 1/β else v c) else (if b = some c then u c else 1)
  have e : (fun t => opc β a u t * opc β b v t * (P4 β u t * P4 β v t)) = fun t => ∏ c, f c (t c) := by
    ext t; rw [opc_prod, opc_prod]; simp only [P4, f, Finset.prod_mul_distrib]
  have h : ∀ c, ∫ t, f c t ∂g1 = k c * Real.exp (β * u c * v c) := by
    intro c; simp only [f, k]
    by_cases h1 : a = some c <;> by_cases h2 : b = some c <;> simp only [h1, h2, if_true, if_false, one_mul, mul_one]
    · exact k11 hb _ _
    · exact k10 hb _ _
    · have := k10 hb (v c) (u c)
      rw [show β * u c * v c = β * v c * u c by ring, ← this]; congr 1; ext t; ring
    · exact k00 hb _ _
  rw [e, g4, integral_fintype_prod_eq_prod]
  simp only [h, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  · simp only [k]
    rcases a with _ | a <;> rcases b with _ | b
    · simp [Mab]
    · simp [Mab, Option.some_inj]
    · simp [Mab, Option.some_inj]
    · by_cases h : a = b
      · subst h
        have : (fun c => if some a = some c then (if some a = some c then u c * v c + 1/β else v c) else (if some a = some c then u c else 1))
            = fun c => if a = c then u c * v c + 1/β else 1 := by
          ext c; by_cases q : a = c <;> simp [q]
        rw [this, Finset.prod_ite_eq]; simp only [Finset.mem_univ, if_true, Mab]; ring
      · have : (fun c => if some a = some c then (if some b = some c then u c * v c + 1/β else v c) else (if some b = some c then u c else 1))
            = fun c => (if a = c then v c else 1) * (if b = c then u c else 1) := by
          ext c
          by_cases q : a = c <;> by_cases q' : b = c <;> simp [q, q']
          exact absurd (q.trans q'.symm) h
        rw [this, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
        simp only [Finset.mem_univ, if_true, Mab, if_neg h, add_zero]
  · congr 1; exact Finset.sum_congr rfl (fun c _ => by ring)

/-- cota integrable comun -/
noncomputable def Bd (β : ℝ) (t : Fin 4 → ℝ) : ℝ := ∏ c, Real.exp ((1/√β + √β) * |t c|)

theorem ph_c {β : ℝ} (hb : 0 < β) {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) : |ph β x t| ≤ Real.exp (√β * |t|) := by
  unfold ph; rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.2
  have h1 : √β * x * t ≤ √β * |t| := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc x * t ≤ |x * t| := le_abs_self _
      _ = |x| * |t| := abs_mul _ _
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = |t| := one_mul _
  have : 0 ≤ β * x ^ 2 / 2 := by positivity
  linarith
theorem de_c {β : ℝ} (hb : 0 < β) {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) : |de β x t| ≤ Real.exp (1/√β * |t|) := by
  have sb := Real.sqrt_pos.2 hb
  unfold de
  have h1 : |t / √β - x| ≤ |t| / √β + 1 := (abs_sub _ _).trans (by rw [abs_div, abs_of_pos sb]; linarith)
  have := Real.add_one_le_exp (1/√β * |t|)
  calc _ ≤ |t| / √β + 1 := h1
    _ = 1/√β * |t| + 1 := by ring
    _ ≤ _ := this
theorem opP_c {β : ℝ} (hb : 0 < β) {u : Fin 4 → ℝ} (hu : ∀ c, |u c| ≤ 1) (a : Option (Fin 4)) (t : Fin 4 → ℝ) :
    |opc β a u t * P4 β u t| ≤ Bd β t := by
  rw [opc_prod, P4, ← Finset.prod_mul_distrib, Finset.abs_prod, Bd]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun c _ => ?_)
  rw [abs_mul, add_mul, Real.exp_add]
  refine mul_le_mul ?_ (ph_c hb (hu c) _) (abs_nonneg _) (Real.exp_pos _).le
  split_ifs
  · exact de_c hb (hu c) _
  · rw [abs_one]; exact Real.one_le_exp (by positivity)
theorem Bd_int (β : ℝ) : Integrable (fun t => Bd β t * Bd β t) g4 := by
  have h1 : ∀ K : ℝ, Integrable (fun t : ℝ => Real.exp (K * |t|)) g1 := by
    intro K
    have i1 := g1_int K 0; have i2 := g1_int (-K) 0
    simp only [pow_zero, one_mul] at i1 i2
    refine (i1.add i2).mono' (by fun_prop) (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    change _ ≤ Real.exp (K * t) + Real.exp (-K * t)
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-K * t)]
    · rw [show K * -t = -K * t by ring]; linarith [Real.exp_pos (K * t)]
  have e : (fun t => Bd β t * Bd β t) = fun t => ∏ c, Real.exp ((2 * (1/√β + √β)) * |t c|) := by
    ext t; unfold Bd; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun c _ => by rw [← Real.exp_add]; congr 1; ring)
  rw [e]
  exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => Real.exp ((2 * (1/√β + √β)) * |t|)) (fun _ => h1 _)

section paso
variable {X : Type} [GC X] {κ : Type} [Fintype κ]
theorem Bd_cont (β : ℝ) : Continuous (Bd β) := by unfold Bd; fun_prop
theorem opP_cont (β : ℝ) (a : Option (Fin 4)) {Y : Type} [TopologicalSpace Y] {f g : Y → Fin 4 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => opc β a (f y) (g y) * P4 β (f y) (g y)) := by
  refine Continuous.mul ?_ ?_
  · cases a with
    | none => exact continuous_const
    | some a => simp only [opc, de]; fun_prop
  · simp only [P4, ph]; fun_prop

/-- quitar un enlace: si la forma es ≥ 0 para cada t, tambien lo es la que resulta de integrar en t -/
theorem paso {β : ℝ} (hb : 0 < β) {u : X → Fin 4 → ℝ} (cu : Continuous u) (hu : ∀ x c, |u x c| ≤ 1)
    (a : κ → Option (Fin 4)) {F : κ → X → ℝ} (cF : ∀ k, Continuous (F k)) {C : κ → κ → X × X → ℝ} (cC : ∀ k k', Continuous (C k k'))
    (h : ∀ t, 0 ≤ I (fun z : X × X => ∑ k, ∑ k', (F k z.1 * (opc β (a k) (u z.1) t * P4 β (u z.1) t))
      * (F k' z.2 * (opc β (a k') (u z.2) t * P4 β (u z.2) t)) * C k k' z)) :
    0 ≤ I (fun z : X × X => ∑ k, ∑ k', F k z.1 * F k' z.2 * C k k' z *
      (Mab β (u z.1) (u z.2) (a k) (a k') * Real.exp (β * ∑ c, u z.1 c * u z.2 c))) := by
  let S : κ → κ → X × X → (Fin 4 → ℝ) → ℝ := fun k k' z t => (F k z.1 * (opc β (a k) (u z.1) t * P4 β (u z.1) t))
      * (F k' z.2 * (opc β (a k') (u z.2) t * P4 β (u z.2) t)) * C k k' z
  have cS : ∀ k k', Continuous (fun p : (X × X) × (Fin 4 → ℝ) => S k k' p.1 p.2) := fun k k' =>
    ((((cF k).comp (by fun_prop)).mul (opP_cont β (a k) (cu.comp (by fun_prop)) continuous_snd)).mul
      (((cF k').comp (by fun_prop)).mul (opP_cont β (a k') (cu.comp (by fun_prop)) continuous_snd))).mul ((cC k k').comp continuous_fst)
  -- integrabilidad conjunta
  have iS : ∀ k k', Integrable (fun p : (X × X) × (Fin 4 → ℝ) => S k k' p.1 p.2) ((hm (X × X)).prod g4) := by
    intro k k'
    have cc : Continuous (fun z : X × X => |F k z.1 * F k' z.2 * C k k' z|) :=
      ((((cF k).comp continuous_fst).mul ((cF k').comp continuous_snd)).mul (cC k k')).abs
    refine ((ci cc).mul_prod (Bd_int β)).mono' (cS k k').aestronglyMeasurable (Filter.Eventually.of_forall (fun p => ?_))
    have b1 := opP_c hb (hu p.1.1) (a k) p.2
    have b2 := opP_c hb (hu p.1.2) (a k') p.2
    have B0 : 0 ≤ Bd β p.2 := (abs_nonneg _).trans b1
    rw [Real.norm_eq_abs]
    calc |S k k' p.1 p.2| = |F k p.1.1 * F k' p.1.2 * C k k' p.1| * (|opc β (a k) (u p.1.1) p.2 * P4 β (u p.1.1) p.2|
          * |opc β (a k') (u p.1.2) p.2 * P4 β (u p.1.2) p.2|) := by simp only [S, abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul b1 b2 (abs_nonneg _) B0) (abs_nonneg _)
  have i1 : ∀ k k' z, Integrable (S k k' z) g4 := by
    intro k k' z
    have b1 := fun t => opP_c hb (hu z.1) (a k) t
    have b2 := fun t => opP_c hb (hu z.2) (a k') t
    refine ((Bd_int β).const_mul |F k z.1 * F k' z.2 * C k k' z|).mono' ((cS k k').comp (by fun_prop : Continuous (fun t => (z, t)))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    have B0 : 0 ≤ Bd β t := (abs_nonneg _).trans (b1 t)
    rw [Real.norm_eq_abs]
    calc |S k k' z t| = |F k z.1 * F k' z.2 * C k k' z| * (|opc β (a k) (u z.1) t * P4 β (u z.1) t|
          * |opc β (a k') (u z.2) t * P4 β (u z.2) t|) := by simp only [S, abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (b1 t) (b2 t) (abs_nonneg _) B0) (abs_nonneg _)
  have e : ∀ z : X × X, (∑ k, ∑ k', F k z.1 * F k' z.2 * C k k' z *
      (Mab β (u z.1) (u z.2) (a k) (a k') * Real.exp (β * ∑ c, u z.1 c * u z.2 c))) = ∫ t, ∑ k, ∑ k', S k k' z t ∂g4 := by
    intro z
    rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun k' _ => i1 k k' z))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_finset_sum _ (fun k' _ => i1 k k' z)]
    refine Finset.sum_congr rfl (fun k' _ => ?_)
    rw [← link4 hb, ← integral_const_mul]
    congr 1; ext t; simp only [S]; ring
  simp only [e]
  unfold I
  rw [integral_integral_swap (f := fun (z : X × X) t => ∑ k, ∑ k', S k k' z t)
    (integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun k' _ => iS k k')))]
  exact integral_nonneg (fun t => h t)
end paso
end Y22
