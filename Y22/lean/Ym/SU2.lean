import Ym.Torre
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
/-! SU(2): grupo compacto, y s(U) = ½ Re tr U cumple todo lo que pide `Esc`. -/
open Function Matrix
namespace Ym

/-- SU(2), el de Mathlib -/
def SU2 : Type := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
/-- la matriz -/
def SU2.m (U : SU2) : Matrix (Fin 2) (Fin 2) ℂ := U.1

noncomputable instance : Group SU2 := inferInstanceAs (Group ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
instance : TopologicalSpace SU2 := inferInstanceAs (TopologicalSpace ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
instance : MeasurableSpace SU2 := borel SU2
instance : BorelSpace SU2 := ⟨rfl⟩

theorem m_mul (U V : SU2) : (U * V).m = U.m * V.m := rfl
theorem m_inv (U : SU2) : (U⁻¹).m = star U.m := rfl
theorem m_cont : Continuous SU2.m := continuous_subtype_val
theorem m_inj : Injective SU2.m := Subtype.val_injective
theorem m_ind : Topology.IsInducing SU2.m := Topology.IsInducing.subtypeVal

instance : T2Space SU2 := inferInstanceAs (T2Space ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
instance : SecondCountableTopology SU2 := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact m_ind.secondCountableTopology
instance : IsTopologicalGroup SU2 where
  continuous_mul := m_ind.continuous_iff.2 (by
    change Continuous (fun p : SU2 × SU2 => p.1.m * p.2.m)
    exact (m_cont.comp continuous_fst).matrix_mul (m_cont.comp continuous_snd))
  continuous_inv := m_ind.continuous_iff.2 (by
    change Continuous (fun p : SU2 => star p.m); exact m_cont.star)

theorem mem_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ A * star A = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]

instance : CompactSpace SU2 := by
  have hK : IsCompact (Set.univ.pi (fun _ : Fin 2 => Set.univ.pi (fun _ : Fin 2 => Metric.closedBall (0:ℂ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hc : IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | A * star A = 1 ∧ A.det = 1} := by
    refine IsClosed.and ?_ ?_
    · exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
    · exact isClosed_eq (continuous_id.matrix_det) continuous_const
  have hs : IsCompact {A : Matrix (Fin 2) (Fin 2) ℂ | A * star A = 1 ∧ A.det = 1} := by
    refine IsCompact.of_isClosed_subset hK hc (fun A hA => ?_)
    have hu : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.mem_unitaryGroup_iff.2 hA.1
    intro i _ j _
    rw [mem_closedBall_zero_iff]
    exact entry_norm_bound_of_unitary hu i j
  have : ((Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)))
      = {A | A * star A = 1 ∧ A.det = 1} := Set.ext mem_iff
  have h2 : IsCompact ((Matrix.specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ))) := by rw [this]; exact hs
  exact isCompact_iff_compactSpace.1 h2

noncomputable instance : GC SU2 where

/-- la segunda columna la fija la primera -/
theorem forma (U : SU2) : U.m 1 1 = star (U.m 0 0) ∧ U.m 0 1 = - star (U.m 1 0) := by
  have h := (mem_iff U.m).1 U.2
  have h1 : star U.m = U.m.adjugate := by
    have h2 : U.m.adjugate * U.m = 1 := by rw [Matrix.adjugate_mul, h.2, one_smul]
    calc star U.m = (U.m.adjugate * U.m) * star U.m := by rw [h2, one_mul]
      _ = U.m.adjugate * (U.m * star U.m) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [h.1, mul_one]
  rw [Matrix.adjugate_fin_two] at h1
  have a := congrFun (congrFun h1 0) 0
  have b := congrFun (congrFun h1 0) 1
  simp [Matrix.star_apply] at a b
  exact ⟨a.symm, by rw [show (star (U.m 1 0)) = (starRingEnd ℂ) (U.m 1 0) from rfl, b]; ring⟩

/-- las cuatro coordenadas de S^3 -/
def xi (i : Fin 4) (U : SU2) : ℝ := ![(U.m 0 0).re, (U.m 0 0).im, (U.m 1 0).re, (U.m 1 0).im] i

theorem ent_cont (i j : Fin 2) : Continuous (fun U : SU2 => U.m i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp m_cont)
theorem xi_cont (i : Fin 4) : Continuous (xi i) := by
  fin_cases i
  · exact Complex.continuous_re.comp (ent_cont 0 0)
  · exact Complex.continuous_im.comp (ent_cont 0 0)
  · exact Complex.continuous_re.comp (ent_cont 1 0)
  · exact Complex.continuous_im.comp (ent_cont 1 0)

/-- s(U) = ½ Re tr U -/
noncomputable def sU (U : SU2) : ℝ := (1/2) * (Matrix.trace U.m).re

theorem sU_eq (U : SU2) : sU U = (U.m 0 0).re := by
  unfold sU; rw [Matrix.trace_fin_two, (forma U).1]; simp; ring

theorem esfera (U : SU2) : ∑ i, xi i U ^ 2 = 1 := by
  have h := ((mem_iff U.m).1 U.2).2
  rw [Matrix.det_fin_two, (forma U).1, (forma U).2] at h
  have := congrArg Complex.re h
  simp [Fin.sum_univ_four, xi] at *
  nlinarith

theorem sU_pd (x y : SU2) : sU (y * x⁻¹) = ∑ i, xi i x * xi i y := by
  rw [sU_eq, m_mul, m_inv, Matrix.mul_apply, Fin.sum_univ_two, (forma y).2]
  simp only [Matrix.star_apply]
  rw [(forma x).2]
  simp [Fin.sum_univ_four, xi]; ring

/-- elementos de SU(2) para mover coordenadas -/
def mk (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A * star A = 1 ∧ A.det = 1) : SU2 := ⟨A, (mem_iff A).2 h⟩
noncomputable def qi : SU2 := mk !![Complex.I, 0; 0, -Complex.I] (by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two])
noncomputable def qj : SU2 := mk !![0, -1; 1, 0] (by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two])
noncomputable def q1 : SU2 := mk !![-1, 0; 0, -1] (by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two])

theorem qi_mul (U : SU2) : ((qi * U).m 0 0) = Complex.I * U.m 0 0 ∧ ((qi * U).m 1 0) = -Complex.I * U.m 1 0 := by
  constructor <;> (rw [m_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [qi, mk, SU2.m])
theorem qj_mul (U : SU2) : ((qj * U).m 0 0) = - U.m 1 0 ∧ ((qj * U).m 1 0) = U.m 0 0 := by
  constructor <;> (rw [m_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [qj, mk, SU2.m])
theorem q1_mul (U : SU2) : ((q1 * U).m 0 0) = - U.m 0 0 := by
  rw [m_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [q1, mk, SU2.m]

theorem seg_todas : ∀ i, I (fun U => xi i U ^ 2) = I (fun U => xi 0 U ^ 2) := by
  have h1 : I (fun U => xi 1 U ^ 2) = I (fun U => xi 0 U ^ 2) := by
    rw [← I_left qi (fun U => xi 0 U ^ 2)]; congr 1; ext U
    simp [xi, (qi_mul U).1]
  have h2 : I (fun U => xi 2 U ^ 2) = I (fun U => xi 0 U ^ 2) := by
    rw [← I_left qj (fun U => xi 0 U ^ 2)]; congr 1; ext U
    simp [xi, (qj_mul U).1]
  have h3 : I (fun U => xi 3 U ^ 2) = I (fun U => xi 2 U ^ 2) := by
    rw [← I_left qi (fun U => xi 2 U ^ 2)]; congr 1; ext U
    simp [xi, (qi_mul U).2]
  intro i; fin_cases i
  · rfl
  · exact h1
  · exact h2
  · exact h3.trans h2

theorem esc_SU2 : Esc sU where
  cont := by
    have : sU = fun U => (U.m 0 0).re := funext sU_eq
    rw [this]; exact Complex.continuous_re.comp (ent_cont 0 0)
  abs := fun U => by
    have h := esfera U
    rw [Fin.sum_univ_four] at h
    have h0 : sU U = xi 0 U := sU_eq U
    rw [h0]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (xi 1 U), sq_nonneg (xi 2 U), sq_nonneg (xi 3 U)])
  cyc := fun a b => by unfold sU; rw [m_mul, m_mul, Matrix.trace_mul_comm]
  inv := fun a => by
    unfold sU; rw [m_inv]
    have : (star a.m) = a.mᴴ := rfl
    rw [this, Matrix.trace_conjTranspose]; simp
  seg := by
    have h0 : (fun U => sU U ^ 2) = fun U => xi 0 U ^ 2 := by ext U; rw [sU_eq]; rfl
    have h : I (fun U : SU2 => ∑ i, xi i U ^ 2) = 1 := by simp only [esfera, I_const]
    have h2 : I (fun U : SU2 => ∑ i, xi i U ^ 2) = ∑ i, I (fun U => xi i U ^ 2) := by
      unfold I; exact MeasureTheory.integral_finset_sum _ (fun i _ => ci ((xi_cont i).pow 2))
    rw [h2] at h
    simp only [seg_todas, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [h0]; push_cast at h; linarith
  imp := ⟨q1, fun U => by rw [sU_eq, sU_eq, q1_mul]; simp⟩
  pd := ⟨4, xi, xi_cont, sU_pd⟩
end Ym
