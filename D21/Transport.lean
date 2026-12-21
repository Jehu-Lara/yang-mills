import Init
namespace D21
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2500000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- The low-space hypothesis includes transport of the constant line.
theorem quotient {X : Type} (B T hi : X → X) (low : X → Prop)
    (dist : X → X → K) (size : X → K) (fare gap : K) (v : X)
    (inv : ∀ x, B (T x) = x)
    (discount : ∀ x, ∃ y, low (B y) ∧ dist x y ≤ fare * size (B x))
    (sep : ∀ y, low (B y) → gap ≤ dist (T (hi (B v))) y) :
    gap ≤ fare * size (hi (B v)) := by
  obtain ⟨y,hy,h⟩ := discount (T (hi (B v)))
  rw [inv] at h
  have := sep y hy
  grind

theorem rate (gap fare raw scaled bound : K)
    (h : gap ≤ fare*raw) (h0 : 0 ≤ fare) (hn : 0 ≤ scaled)
    (ht : raw ≤ scaled) (hf : fare ≤ bound) :
    gap ≤ bound*scaled := by
  have := mul_le_mul_of_nonneg_left ht h0
  have := mul_le_mul_of_nonneg_right hf hn
  grind

theorem obstruction (gap fare scaled cap : K) (f : 0 ≤ fare)
    (lower : gap ≤ fare*scaled) (small : fare*cap < gap) : cap < scaled := by
  apply Classical.byContradiction
  intro hh
  have := mul_le_mul_of_nonneg_left (show scaled ≤ cap by grind) f
  grind

-- Minimize the original residual after importing a common lower tilt.
theorem shifted (a b c l e z eta : K)
    (ha : 0 ≤ a) (hz : 0 ≤ z)
    (tilt : z * (b-2*l*c+l^2*a) ≤ e)
    (test : e ≤ (1-eta)*b) :
    z*(a*b-c^2) ≤ (1-eta)*a*b := by
  have := mul_le_mul_of_nonneg_left (show z*(b-2*l*c+l^2*a) ≤ (1-eta)*b by grind) ha
  have := mul_le_mul_of_nonneg_left (sq_nonneg (a:=a*l-c)) hz
  grind

theorem collar_width (gain eta z m h : K)
    (hg : gain ≤ 1) (hz : 1+2*m*h ≤ z)
    (cap : z*(1-gain) ≤ 1-eta) :
    2*m*h*(1-gain) ≤ gain-eta := by
  have := mul_le_mul_of_nonneg_right hz (show 0 ≤ 1-gain by grind)
  grind

-- Top weight has zero residual exponent in the fare.
theorem weight_four : (4 : Nat) - (3 + 1) = 0 := by decide

-- Comparing predictor loss with the squared norm of a self-adjoint transfer.
theorem plateau (v w t : K) (hv : 0 < v) (ht : 0 ≤ t) (ht' : t < 1)
    (h : w=v) : (t+t^2)*v < v+w := by
  have := mul_le_mul_of_nonneg_right (show t ≤ 1 by grind) ht
  have := mul_pos (show 0 < 2-(t+t^2) by grind) hv
  grind

theorem ratio_bound (a b c q : K) (ha : 0 ≤ a) (hb : 0 < b)
    (logconvex : b^2 ≤ a*c) (loss : c ≤ q*b) : b ≤ q*a := by
  have := mul_le_mul_of_nonneg_left loss ha
  apply Classical.byContradiction
  intro hn
  have := mul_pos hb (show 0 < b-q*a by grind)
  grind

theorem finite_decay (v : Nat → K) (rho : K) (pos : 0 ≤ rho)
    (one : ∀ n, v (n+1) ≤ rho*v n) (N : Nat) :
    v N ≤ rho^N*v 0 := by
  induction N with
  | zero => grind
  | succ n ih =>
    have := mul_le_mul_of_nonneg_left ih pos
    have := one n
    rw [Semiring.pow_succ]
    grind
end D21
#print axioms D21.quotient
#print axioms D21.rate
#print axioms D21.obstruction
#print axioms D21.shifted
#print axioms D21.collar_width
#print axioms D21.weight_four
#print axioms D21.plateau
#print axioms D21.ratio_bound
#print axioms D21.finite_decay
