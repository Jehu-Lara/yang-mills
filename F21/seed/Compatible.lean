import Semilla
namespace Semilla
open Lean.Grind
open Lean.Grind.OrderedRing
open Torsiones Celdas Cuenta
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- Las hipotesis de `semilla` son compatibles: el modelo trivial (beta = 0) las cumple en la primera celda. -/
theorem no_vacio : ∃ c ∈ celdas, ∃ (W : Bool → Bool → Bool → F3 K) (Z1 : Bool → Bool → Bool → Bool → Bool → Bool → K),
    Caja (fun a b d => r K (en c.q0 a b d)) (fun a b d => r K (en c.l a b d)) (r K c.q1) (r K c.q2) (r K c.q3)
      (r K c.z4) W W W W (W false false false) Z1 Z1 1 ∧ r K c.u ≤ 0 := by
  have di := Di (K:=K); have dp := Std.le_of_lt (Dp (K:=K)); have o := zero_lt_one (R:=K)
  have g : ∀ n : Nat, 0 ≤ r K n := fun n => OrderedRing.mul_nonneg natCast_nonneg dp
  have up : ∀ n : Nat, D ≤ n → 1 ≤ r K n := by
    intro n h; have := OrderedRing.mul_nonneg (show 0 ≤ (n:K) - (D:K) by have := lec (K:=K) h; grind) dp
    simp only [r]; grind
  have dn : ∀ n : Nat, n ≤ D → r K n ≤ 1 := by
    intro n h; have := OrderedRing.mul_nonneg (show 0 ≤ (D:K) - (n:K) by have := lec (K:=K) h; grind) dp
    simp only [r]; grind
  refine ⟨celdas.head (by decide), List.head_mem _, fun _ _ _ a b c => if a || b || c then 0 else 1, fun _ _ _ _ _ _ => 1, ?_, ?_⟩
  · have hq : ∀ a b d, D ≤ en (celdas.head (by decide)).q0 a b d := by decide
    have hl : ∀ a b d, en (celdas.head (by decide)).l a b d ≤ D := by decide
    have hz : (celdas.head (by decide)).z4 ≤ D := by decide
    generalize celdas.head (by decide) = c at *
    constructor
    all_goals first
      | (intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [tr, suma3, suma2, sg] <;> grind)
      | (simp [suma3, suma2]; grind)
      | (intro a b c; cases a <;> cases b <;> cases c <;> simp <;> grind)
      | (intro a b c; exact up _ (hq a b c))
      | (intro a b c; exact dn _ (hl a b c))
      | (intro a b c; exact ⟨g _, g _, g _⟩)
      | (intro a b c; exact g _)
      | (intro t; exact dn _ hz)
  · have : (celdas.head (by decide)).u = 0 := by decide
    rw [this]; simp only [r]; rw [Semiring.natCast_zero]; grind
end Semilla
#print axioms Semilla.no_vacio
