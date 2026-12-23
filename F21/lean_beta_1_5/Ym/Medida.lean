import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! Integrales de funciones continuas sobre grupos compactos, con la medida de Haar de masa 1. -/
open MeasureTheory MeasureTheory.Measure TopologicalSpace Function
namespace Ym

/-- grupo compacto con sus sigma-algebras de Borel -/
class GC (H : Type) extends Group H, TopologicalSpace H, IsTopologicalGroup H, CompactSpace H,
  T2Space H, SecondCountableTopology H, MeasurableSpace H, BorelSpace H

variable {H H' : Type} [GC H] [GC H']

noncomputable instance : GC (H × H') where
instance {ι : Type} [Fintype ι] : GC (ι → H) where

/-- medida de Haar de masa total 1 -/
noncomputable def hm (H : Type) [GC H] : Measure H := haarMeasure (⊤ : PositiveCompacts H)

instance : IsHaarMeasure (hm H) := by unfold hm; infer_instance
instance : IsProbabilityMeasure (hm H) := ⟨by
  have := haarMeasure_self (K₀ := (⊤ : PositiveCompacts H)); simpa [hm] using this⟩

/-- toda medida de Haar de masa 1 es `hm` -/
theorem hm_unica (ν : Measure H) [IsHaarMeasure ν] [IsProbabilityMeasure ν] : ν = hm H :=
  isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- la integral -/
noncomputable def I (f : H → ℝ) : ℝ := ∫ x, f x ∂(hm H)

theorem ci {f : H → ℝ} (h : Continuous f) : Integrable f (hm H) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem I_const (c : ℝ) : I (fun _ : H => c) = c := by simp [I]
theorem I_add {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g) :
    I (fun x => f x + g x) = I f + I g := integral_add (ci hf) (ci hg)
theorem I_sub {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g) :
    I (fun x => f x - g x) = I f - I g := integral_sub (ci hf) (ci hg)
theorem I_mul (c : ℝ) (f : H → ℝ) : I (fun x => c * f x) = c * I f := integral_const_mul c f
theorem I_mul' (c : ℝ) (f : H → ℝ) : I (fun x => f x * c) = I f * c := integral_mul_const c f
theorem I_mono {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    I f ≤ I g := integral_mono (ci hf) (ci hg) h
theorem I_nonneg {f : H → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ I f := integral_nonneg h
theorem I_abs (f : H → ℝ) : |I f| ≤ I (fun x => |f x|) := abs_integral_le_integral_abs
theorem I_pos {f : H → ℝ} (hf : Continuous f) (h : ∀ x, 0 < f x) : 0 < I f := by
  refine (integral_pos_iff_support_of_nonneg (fun x => (h x).le) (ci hf)).2 ?_
  have : support f = Set.univ := by ext x; simp [(h x).ne']
  rw [this]; simp

theorem _root_.Continuous.const_mul {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} (h : Continuous f) (c : ℝ) :
    Continuous (fun y => c * f y) := continuous_const.mul h
theorem _root_.Continuous.mul_const {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} (h : Continuous f) (c : ℝ) :
    Continuous (fun y => f y * c) := h.mul continuous_const

theorem hm_prod : (hm H).prod (hm H') = hm (H × H') := hm_unica _

theorem I_prod {F : H × H' → ℝ} (hF : Continuous F) : I F = I (fun x => I (fun y => F (x, y))) := by
  unfold I; rw [← hm_prod]
  exact integral_prod _ (by rw [hm_prod]; exact ci hF)

/-- continuidad de una integral con parametro -/
theorem cI {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] [LocallyCompactSpace Y]
    {F : Y → H → ℝ} (hF : Continuous (fun p : Y × H => F p.1 p.2)) : Continuous (fun y => I (F y)) := by
  have := continuous_parametric_integral_of_continuous (μ := hm H) (f := F) hF isCompact_univ
  simpa [I] using this

theorem I_swap {F : H → H' → ℝ} (hF : Continuous (fun p : H × H' => F p.1 p.2)) :
    I (fun x => I (fun y => F x y)) = I (fun y => I (fun x => F x y)) := by
  unfold I
  exact integral_integral_swap (f := F) (by rw [hm_prod]; exact ci hF)

theorem I_left (g : H) (f : H → ℝ) : I (fun x => f (g * x)) = I f := integral_mul_left_eq_self f g

/-- cambio de variable por un homomorfismo continuo y sobreyectivo -/
theorem I_hom (φ : H →* H') (hc : Continuous φ) (hs : Surjective φ) {f : H' → ℝ} (hf : Continuous f) :
    I (fun x => f (φ x)) = I f := by
  have h := MonoidHom.measurePreserving (μ := hm H) (ν := hm H') hc hs (by simp)
  unfold I
  rw [← h.map_eq, integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]

theorem I_right (g : H) {f : H → ℝ} (hf : Continuous f) : I (fun x => f (x * g)) = I f := by
  have h := I_hom (MulAut.conj g).toMonoidHom (by
    change Continuous (fun x => g * x * g⁻¹); fun_prop) (MulAut.conj g).surjective
    (f := fun x => f (x * g)) (by fun_prop)
  rw [← h, ← I_left g f]
  congr 1; ext x; simp

theorem I_inv {f : H → ℝ} (hf : Continuous f) : I (fun x => f x⁻¹) = I f := by
  have hl : IsMulLeftInvariant (Measure.map (fun x : H => x⁻¹) (hm H)) := by
    refine ⟨fun g => ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hr : Measure.map (fun x : H => x * g⁻¹) (hm H) = hm H := by
      have hp := MonoidHom.measurePreserving (μ := hm H) (ν := hm H) (f := (MulAut.conj g).toMonoidHom)
        (by change Continuous (fun x => g * x * g⁻¹); fun_prop) (MulAut.conj g).surjective (by simp)
      have hq := (measurePreserving_mul_left (hm H) g⁻¹)
      have := (hp.comp hq).map_eq
      convert this using 2
      ext x; simp
    conv_rhs => rw [← hr, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x; simp
  have hp : IsProbabilityMeasure (Measure.map (fun x : H => x⁻¹) (hm H)) :=
    isProbabilityMeasure_map (by fun_prop)
  have : Measure.map (fun x : H => x⁻¹) (hm H) = hm H := by
    have := isMulInvariant_eq_smul_of_compactSpace (Measure.map (fun x : H => x⁻¹) (hm H)) (hm H)
    have hc : haarScalarFactor (Measure.map (fun x : H => x⁻¹) (hm H)) (hm H) = 1 := by
      have h1 := congrArg (fun m => m Set.univ) this
      simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
      exact_mod_cast h1.symm
    rw [this, hc, one_smul]
  unfold I
  conv_rhs => rw [← this, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- la medida de un producto finito -/
theorem hm_pi {ι : Type} [Fintype ι] : Measure.pi (fun _ : ι => hm H) = hm (ι → H) := hm_unica _

theorem I_pi {ι : Type} [Fintype ι] (f : ι → H → ℝ) :
    I (fun x : ι → H => ∏ i, f i (x i)) = ∏ i, I (f i) := by
  unfold I; rw [← hm_pi]; exact integral_fintype_prod_eq_prod _

/-- Cauchy-Schwarz -/
theorem I_cs {f g : H → ℝ} (hf : Continuous f) (hg : Continuous g) :
    I (fun x => f x * g x) ^ 2 ≤ I (fun x => f x ^ 2) * I (fun x => g x ^ 2) := by
  have key : ∀ t : ℝ, 0 ≤ I (fun x => g x ^ 2) * (t * t) + (2 * I (fun x => f x * g x)) * t
      + I (fun x => f x ^ 2) := by
    intro t
    have h : 0 ≤ I (fun x => (f x + t * g x) ^ 2) := I_nonneg (fun x => sq_nonneg _)
    have e : I (fun x => (f x + t * g x) ^ 2) = I (fun x => g x ^ 2) * (t * t)
        + (2 * I (fun x => f x * g x)) * t + I (fun x => f x ^ 2) := by
      have : (fun x => (f x + t * g x) ^ 2)
          = fun x => ((t * t) * g x ^ 2 + (2 * t) * (f x * g x)) + f x ^ 2 := by ext x; ring
      rw [this, I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop), I_mul, I_mul]; ring
    linarith
  have := discrim_le_zero key
  unfold discrim at this; nlinarith
end Ym
