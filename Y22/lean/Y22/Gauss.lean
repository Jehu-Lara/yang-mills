import Ym.Torre
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Y22, 4: el peso exp(β x·y) como integral gaussiana, con el operador de derivada.
Con t normal estandar, Φ(x,t) = exp(√β x t - β x²/2) y la derivada (1/β)∂ₓ Φ = (t/√β - x) Φ. -/
open MeasureTheory ProbabilityTheory
namespace Y22

/-- normal estandar en una coordenada -/
noncomputable def g1 : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure g1 := by unfold g1; infer_instance

theorem g1_int (s : ℝ) (k : ℕ) : Integrable (fun t : ℝ => t ^ k * Real.exp (s * t)) g1 := by
  have h : s ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet h k
  simpa [g1] using this
theorem g1_der (s : ℝ) (k : ℕ) : ∫ t, t ^ k * Real.exp (s * t) ∂g1 = iteratedDeriv k (fun t => Real.exp (t ^ 2 / 2)) s := by
  have h : s ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  have e := iteratedDeriv_mgf h k
  rw [mgf_id_gaussianReal] at e
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, id] at e
  exact e.symm
theorem d1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) = fun t => t * Real.exp (t ^ 2 / 2) := by
  ext t
  have : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * ((2 * t) / 2)) t := by
    refine HasDerivAt.exp ?_
    have := (hasDerivAt_pow 2 t).div_const 2
    simpa using this
  rw [this.deriv]; ring
theorem m0 (s : ℝ) : ∫ t, Real.exp (s * t) ∂g1 = Real.exp (s ^ 2 / 2) := by
  have := g1_der s 0; simpa using this
theorem m1 (s : ℝ) : ∫ t, t * Real.exp (s * t) ∂g1 = s * Real.exp (s ^ 2 / 2) := by
  have := g1_der s 1; rw [iteratedDeriv_one, d1] at this; simpa using this
theorem m2 (s : ℝ) : ∫ t, t ^ 2 * Real.exp (s * t) ∂g1 = (1 + s ^ 2) * Real.exp (s ^ 2 / 2) := by
  have := g1_der s 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, d1] at this
  rw [this]
  have h : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (s * Real.exp (s ^ 2 / 2)) s := by
    have := congrFun d1 s
    rw [← this]; exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => Real.exp (t ^ 2 / 2)) s).hasDerivAt
  have := (hasDerivAt_id s).mul h
  simp only [id] at this
  have e : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) s = 1 * Real.exp (s ^ 2 / 2) + s * (s * Real.exp (s ^ 2 / 2)) := this.deriv
  rw [e]; ring

/-- onda coherente en una coordenada -/
noncomputable def ph (β x t : ℝ) : ℝ := Real.exp (√β * x * t - β * x ^ 2 / 2)
/-- factor de la derivada -/
noncomputable def de (β x t : ℝ) : ℝ := t / √β - x

section uno
variable {β : ℝ} (hb : 0 < β) (x y : ℝ)
include hb
theorem ph_ph (t : ℝ) : ph β x t * ph β y t = Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) * Real.exp ((√β * (x + y)) * t) := by
  unfold ph; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
theorem cua : Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) * Real.exp ((√β * (x + y)) ^ 2 / 2) = Real.exp (β * x * y) := by
  rw [← Real.exp_add]; congr 1; rw [mul_pow, Real.sq_sqrt hb.le]; ring
theorem k00 : ∫ t, ph β x t * ph β y t ∂g1 = Real.exp (β * x * y) := by
  simp only [ph_ph hb]; rw [integral_const_mul, m0, cua hb]
theorem k10 : ∫ t, de β x t * (ph β x t * ph β y t) ∂g1 = y * Real.exp (β * x * y) := by
  have sb : √β ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have i0 := g1_int (√β * (x + y)) 0
  have i1 := g1_int (√β * (x + y)) 1
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have e : (fun t => de β x t * (ph β x t * ph β y t)) = fun t => Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) *
      ((1/√β) * (t * Real.exp ((√β * (x + y)) * t)) - x * Real.exp ((√β * (x + y)) * t)) := by
    ext t; rw [ph_ph hb]; unfold de; ring
  rw [e, integral_const_mul, integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul, m0, m1,
    ← cua hb x y]
  field_simp; ring
theorem k11 : ∫ t, de β x t * de β y t * (ph β x t * ph β y t) ∂g1 = (x * y + 1/β) * Real.exp (β * x * y) := by
  have sb : √β ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have i0 := g1_int (√β * (x + y)) 0
  have i1 := g1_int (√β * (x + y)) 1
  have i2 := g1_int (√β * (x + y)) 2
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have e : (fun t => de β x t * de β y t * (ph β x t * ph β y t)) = fun t => Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) *
      ((1/β) * (t ^ 2 * Real.exp ((√β * (x + y)) * t)) + (-(x+y)/√β) * (t * Real.exp ((√β * (x + y)) * t))
        + (x * y) * Real.exp ((√β * (x + y)) * t)) := by
    ext t; rw [ph_ph hb]; unfold de
    have : (1/β) = (1/√β) * (1/√β) := by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hb.le]
    rw [this]; ring
  have j2 := i2.const_mul (1/β); have j1 := i1.const_mul (-(x+y)/√β); have j0 := i0.const_mul (x * y)
  have s1 := integral_add (j2.add j1) j0
  have s2 := integral_add j2 j1
  simp only [Pi.add_apply] at s1
  rw [e, integral_const_mul, s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2,
    ← cua hb x y]
  have q : (√β * (x+y))^2 = β * (x+y)^2 := by rw [mul_pow, Real.sq_sqrt hb.le]
  have q2 : (-(x+y)/√β) * (√β * (x+y) * Real.exp ((√β * (x + y)) ^ 2 / 2)) = -(x+y)^2 * Real.exp ((√β * (x + y)) ^ 2 / 2) := by
    field_simp
  rw [q2, q]; field_simp; ring
end uno
end Y22
