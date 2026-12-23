import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-!
# Self-contained statement (Mathlib only)

Four-dimensional SU(2) lattice gauge theory, Wilson action, weight `exp (β · ½ Re tr U)` per plaquette,
periodic spatial cube of side `n`. `T` is the transfer matrix (one time step, gauge links integrated out).

* `Statement` : for every side `n ≥ 1` and every `β > 0`, a spectral ratio `r` forces
  `1 - r ≤ ((1 + 4/β)^n - 1)/2` and `1 - r ≤ 4 n/β`.
* `Sanity`    : the hypothesis `Gap` is not empty: it holds with `r = 0.885` for `0 < β ≤ 1/5`, `n = 4·2^k`.

Nothing here is an axiom; both are proved in `Y22/Bridge.lean`.
-/
open MeasureTheory
namespace Rev

/-- SU(2) as 2 × 2 complex matrices, with its Borel sigma-algebra -/
def G : Type := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)
noncomputable instance : Group G := inferInstanceAs (Group ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
instance : TopologicalSpace G := inferInstanceAs (TopologicalSpace ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ))
instance : MeasurableSpace G := borel G

/-- half the real part of the trace; equal to 1 only at the identity -/
noncomputable def s (U : G) : ℝ := (1/2) * (Matrix.trace U.1).re

/-- sites of the spatial cube -/
abbrev Site (n : ℕ) : Type := Fin 3 → ZMod n
/-- a time slice: `x i v` is the link leaving `v` in direction `i` -/
abbrev Slice (n : ℕ) : Type := Fin 3 → Site n → G
/-- neighbour of `v` in direction `i` -/
def up {n : ℕ} (i : Fin 3) (v : Site n) : Site n := v + Pi.single i 1

variable (n : ℕ) [NeZero n]
/-- product over spatial plaquettes -/
noncomputable def mag (β : ℝ) (x : Slice n) : ℝ := ∏ v : Site n, ∏ i : Fin 3, ∏ j : Fin 3,
  if i < j then Real.exp (β * s (x i v * x j (up i v) * (x i (up j v))⁻¹ * (x j v)⁻¹)) else 1
/-- transfer matrix; `g v` is the time-like link at `v` -/
noncomputable def T (μ : Measure G) (β : ℝ) (x y : Slice n) : ℝ :=
  √(mag n β x)
    * (∫ g : Site n → G, ∏ v : Site n, ∏ i : Fin 3, Real.exp (β * s (g v * y i v * (g (up i v))⁻¹ * (x i v)⁻¹))
        ∂(Measure.pi (fun _ => μ)))
    * √(mag n β y)
/-- product measure on slices -/
noncomputable def ms (μ : Measure G) : Measure (Slice n) := Measure.pi (fun _ => Measure.pi (fun _ => μ))

/-- `T` has a positive ground state `φ` with eigenvalue `l`, and is bounded by `r l` on its orthogonal complement -/
def Gap (μ : Measure G) (β r : ℝ) : Prop :=
  ∃ (l : ℝ) (φ : Slice n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ ∫ x, φ x ^ 2 ∂(ms n μ) = 1 ∧
    (∀ x, ∫ y, T n μ β x y * φ y ∂(ms n μ) = l * φ x) ∧
    ∀ f : Slice n → ℝ, MemLp f 2 (ms n μ) → ∫ x, f x * φ x ∂(ms n μ) = 0 →
      ∫ x, (∫ y, T n μ β x y * f y ∂(ms n μ)) ^ 2 ∂(ms n μ) ≤ (r * l) ^ 2 * ∫ x, f x ^ 2 ∂(ms n μ)

/-- main statement -/
def Statement : Prop :=
  ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ (n : ℕ) [NeZero n], ∀ β r : ℝ, 0 < β → 0 ≤ r → r < 1 → Gap n μ β r →
    1 - r ≤ ((1 + 4 / β) ^ n - 1) / 2 ∧ 1 - r ≤ 4 * n / β

/-- the hypothesis is satisfied at small β -/
def Sanity : Prop :=
  ∀ μ : Measure G, IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
  ∀ (k : ℕ) [NeZero (4 * 2^k)], ∀ β : ℝ, 0 < β → β ≤ 1/5 → Gap (4 * 2^k) μ β 0.885
end Rev
