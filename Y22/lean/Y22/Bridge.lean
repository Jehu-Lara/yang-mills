import Y22.Impar
import Y22.Statement
/-! The self-contained statement follows from the development. -/
open Function Ym MeasureTheory
namespace Y22

/-- spectral ratio of a kernel on a measure space -/
def HG {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (K : X → X → ℝ) (r : ℝ) : Prop :=
  ∃ (l : ℝ) (φ : X → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ ∫ x, φ x ^ 2 ∂μ = 1 ∧
    (∀ x, ∫ y, K x y * φ y ∂μ = l * φ x) ∧
    ∀ f : X → ℝ, MemLp f 2 μ → ∫ x, f x * φ x ∂μ = 0 →
      ∫ x, (∫ y, K x y * f y ∂μ) ^ 2 ∂μ ≤ (r * l) ^ 2 * ∫ x, f x ^ 2 ∂μ

theorem HG.mueve {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (S : Y ≃ᵐ X) (cS : Continuous S) (hS : MeasurePreserving S ν μ)
    {K : X → X → ℝ} {K' : Y → Y → ℝ} (hk : ∀ y y', K' y y' = K (S y) (S y')) {r : ℝ} (h : HG μ K r) : HG ν K' r := by
  obtain ⟨l, φ, l0, c, p, u, ev, g⟩ := h
  have t : ∀ F : X → ℝ, ∫ y, F (S y) ∂ν = ∫ x, F x ∂μ := fun F => hS.integral_comp' F
  refine ⟨l, fun y => φ (S y), l0, c.comp cS, fun y => p _, (t (fun x => φ x ^ 2)).trans u, fun y => ?_, fun f hf o => ?_⟩
  · simp only [hk]; exact (t (fun x => K (S y) x * φ x)).trans (ev _)
  · have m : MemLp (fun x => f (S.symm x)) 2 μ := hf.comp_measurePreserving hS.symm
    have a := g _ m (by rw [← t]; simpa using o)
    rw [← t, ← t (fun x => f (S.symm x) ^ 2)] at a
    simp only [hk]
    have b : ∀ y, ∫ x, K (S y) x * f (S.symm x) ∂μ = ∫ y', K (S y) (S y') * f y' ∂ν := by
      intro y; rw [← t]; simp
    simp only [b, MeasurableEquiv.symm_apply_apply] at a; exact a

section
variable (n : ℕ) [NeZero n]
/-- sites: triples against functions on `Fin 3` -/
def sit : (Cubo n).V ≃ Rev.Site n where
  toFun := fun v => ![v.1, v.2.1, v.2.2.1]
  invFun := fun v => (v 0, v 1, v 2, ())
  left_inv := fun _ => rfl
  right_inv := fun v => by ext i; fin_cases i <;> rfl
theorem sit_up (i : Fin 3) (v : (Cubo n).V) : Rev.up i (sit n v) = sit n ((Cubo n).σ i v) := by
  obtain ⟨a, b, c, u⟩ := v
  fin_cases i
  · change Rev.up 0 _ = sit n (a+1, b, c, u)
    funext j; fin_cases j <;> simp [sit, Rev.up, Pi.single_apply]
  · change Rev.up 1 _ = sit n (a, b+1, c, u)
    funext j; fin_cases j <;> simp [sit, Rev.up, Pi.single_apply]
  · change Rev.up 2 _ = sit n (a, b, c+1, u)
    funext j; fin_cases j <;> simp [sit, Rev.up, Pi.single_apply]

noncomputable instance : GC Rev.G := inferInstanceAs (GC SU2)
/-- slices, reindexed -/
def reb : Rev.Slice n ≃ₜ Conf n where
  toFun := fun x i v => x i (sit n v)
  invFun := fun x i v => x i ((sit n).symm v)
  left_inv := fun x => by funext i v; exact congrArg (x i) ((sit n).apply_symm_apply v)
  right_inv := fun x => by funext i v; exact congrArg (x i) ((sit n).symm_apply_apply v)
  continuous_toFun := by
    change Continuous (fun (x : Rev.Slice n) i v => x i (sit n v)); fun_prop
  continuous_invFun := by
    change Continuous (fun (x : Fin 3 → (Cubo n).V → Rev.G) i v => x i ((sit n).symm v)); fun_prop

theorem ms_hm : Rev.ms n (hm Rev.G) = hm (Rev.Slice n) := by
  unfold Rev.ms
  have h : (fun _ : Fin 3 => Measure.pi (fun _ : Rev.Site n => hm Rev.G)) = fun _ => hm (Rev.Site n → Rev.G) := by
    funext _; exact hm_pi
  rw [h]; exact hm_pi

theorem reb_mp : MeasurePreserving (reb n).toMeasurableEquiv (Rev.ms n (hm Rev.G)) (hm (Conf n)) := by
  rw [ms_hm]
  let Φ : Rev.Slice n →* Conf n := { toFun := reb n, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact MonoidHom.measurePreserving (μ := hm (Rev.Slice n)) (ν := hm (Conf n)) (f := Φ) (reb n).continuous (reb n).surjective (by simp)

theorem mag_eq (β : ℝ) (x : Rev.Slice n) : Rev.mag n β x = M (wW β) (Cubo n) (reb n x) := by
  unfold Rev.mag
  rw [← (sit n).prod_comp]
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_)))
  rw [sit_up, sit_up]; rfl

theorem T_eq (β : ℝ) (x y : Rev.Slice n) : Rev.T n (hm Rev.G) β x y = T n β (reb n x) (reb n y) := by
  unfold Rev.T T K
  rw [mag_eq, mag_eq]
  congr 2
  rw [show Measure.pi (fun _ : Rev.Site n => hm Rev.G) = hm (Rev.Site n → Rev.G) from hm_pi]
  let Ψ : (Rev.Site n → Rev.G) →* ((Cubo n).V → SU2) :=
    { toFun := fun g v => g (sit n v), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Ψ := by change Continuous (fun (g : Rev.Site n → Rev.G) v => g (sit n v)); fun_prop
  have hs : Surjective Ψ := fun g => ⟨fun v => g ((sit n).symm v), by
    funext v; exact congrArg g ((sit n).symm_apply_apply v)⟩
  have hw : Peso (wW β) := wb_peso esc_SU2 β
  have k := I_hom Ψ hc hs (f := fun g : (Cubo n).V → SU2 =>
    ∏ v, ∏ i, wW β (g v * reb n y i v * (g ((Cubo n).σ i v))⁻¹ * (reb n x i v)⁻¹))
    (continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => hw.c (by fun_prop))))
  refine Eq.trans ?_ k
  unfold I; congr 1; funext g
  rw [← (sit n).prod_comp]
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [sit_up]; rfl

theorem gap_iff (β r : ℝ) : Rev.Gap n (hm Rev.G) β r ↔ HuecoT n β r := by
  constructor
  · intro h
    exact HG.mueve (reb n).toMeasurableEquiv.symm (reb n).symm.continuous (reb_mp n).symm
      (K := Rev.T n (hm Rev.G) β) (K' := T n β) (fun y y' => by
        rw [T_eq]; congr 1) h
  · intro h
    exact HG.mueve (reb n).toMeasurableEquiv (reb n).continuous (reb_mp n)
      (K := T n β) (K' := Rev.T n (hm Rev.G) β) (fun y y' => T_eq n β y y') h
end

/-- any left invariant Borel probability measure on SU(2) is the one used in the development -/
theorem una (μ : Measure Rev.G) (h1 : IsProbabilityMeasure μ) (h2 : μ.IsMulLeftInvariant) : μ = hm Rev.G := by
  haveI : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
    (by simp) (by simp) (by simp)
  exact hm_unica μ

/-- **The self-contained statement is proved.** -/
theorem statement_holds : Rev.Statement := by
  intro μ h1 h2 n _ β r b0 r0 r1 h
  rw [una μ h1 h2] at h
  have k := (gap_iff _ β r).1 h
  exact ⟨(lineal n b0 r0 r1 k).trans (le_of_eq (by ring)), cota_lineal n b0 r0 r1 k⟩
theorem sanity_holds : Rev.Sanity := by
  intro μ h1 h2 k _ β b0 b1
  rw [una μ h1 h2]
  exact (gap_iff _ β _).2 (brecha_SU2 b0 b1 k)
#print axioms statement_holds
#print axioms sanity_holds
end Y22
