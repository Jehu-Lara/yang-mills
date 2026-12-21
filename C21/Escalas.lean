import Init
namespace Escalas
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 3000000
variable {K : Type} [CommRing K]

-- b is the total weight at large coupling in one drift eigenspace.
theorem haar (b c x : K) :
    (36+b)*((c-12*x)^2+4*b*x^2) = b*c^2+4*((36+b)*x-3*c)^2 := by grind

theorem symbol (a b c d : K) :
    (b+c)+(b+d)-(a+c)-(a+d) = 2*(b-a) := by grind

theorem colors (p h : K) : p+h+h-(p+p+p) = 2*(h-p) := by grind

theorem defect (n : K) : 3*(3*n-3)+6-9*n = -3 := by grind

def cost (s x y : K) := 2*x-s-y
def step (x y z w : K) := 2*cost x y z + cost y z w
theorem dyadic (s x y z w : K) :
    cost s y w = cost s x y + step x y z w := by
  unfold step cost
  grind

theorem product (s x y z w : K) :
    (x^2)*(y^2)^2*z^2*(s*w) = y^2*(s*y)*(x*z)^2*(y*w) := by grind

def increments (l m : Nat → K) (j : Nat) : Nat → K
  | 0 => 0
  | n+1 => increments l m j n + step (l (j+n)) (l (j+n+1)) (m (j+n)) (l (j+n+2))

theorem telescope (l m : Nat → K) (s : K) (j n : Nat) :
    cost s (l (j+n)) (l (j+n+1)) = cost s (l j) (l (j+1)) + increments l m j n := by
  induction n with
  | zero => simp only [Nat.add_zero, increments]; grind
  | succ n ih =>
    rw [Nat.add_succ, increments]
    have h := dyadic s (l (j+n)) (l (j+n+1)) (m (j+n)) (l (j+n+2))
    grind

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem prefixStep (s x y z w cap next : K)
    (h : cost s x y ≤ cap) (h' : step x y z w ≤ next-cap) :
    cost s y w ≤ next := by
  rw [dyadic s x y z w]
  grind

theorem witness (u b r : K) (hb : 0 < b)
    (h : b*u ≤ b*r) : u ≤ r := by
  apply Classical.byContradiction
  intro hnot
  have := mul_pos hb (show 0 < u-r by grind)
  grind

theorem twoCertificates (a b eta theta : K)
    (he : 0 ≤ eta) (ht : 0 ≤ theta)
    (ha : eta ≤ a) (hb : theta ≤ b) : eta^2*theta ≤ a^2*b := by
  have hp := mul_le_mul_of_nonneg_left ha he
  have hq := mul_le_mul_of_nonneg_right ha (show 0 ≤ a by grind)
  have h2 : eta^2 ≤ a^2 := by grind
  have := mul_le_mul_of_nonneg_right h2 ht
  have := mul_le_mul_of_nonneg_left hb (sq_nonneg (a:=a))
  grind

theorem margin (err dual a b c eta l : K)
    (ha : 0 < a) (hl : a*l = c)
    (cert : a*((err-(b-2*l*c+l^2*a))+(1-eta)*(b-dual)) < c^2-eta*a*b) :
    err < (1-eta)*dual := by
  have eq : a*(b-2*l*c+l^2*a) = a*b-c^2+(a*l-c)^2 := by grind
  rw [hl] at eq
  apply Classical.byContradiction
  intro hn
  have := mul_le_mul_of_nonneg_left (show (1-eta)*dual ≤ err by grind) (show 0 ≤ a by grind)
  grind

-- Shifted-cut projection, after eliminating the optimal multiple.
theorem collar (a b c l err target eta : K)
    (ha : 0 ≤ a) (lb : b-2*l*c+l^2*a ≤ err)
    (cert : err ≤ (1-eta)*target) :
    a*(b-target)+eta*a*target ≤ c^2 := by
  have h := mul_le_mul_of_nonneg_left (show b-2*l*c+l^2*a ≤ (1-eta)*target by grind) ha
  have := sq_nonneg (a:=a*l-c)
  grind

theorem width (loss gain eta h m factor alpha : K)
    (lo : 2*m*h ≤ loss) (hi : gain ≤ factor*alpha)
    (ok : loss+eta ≤ gain) : 2*m*h+eta ≤ factor*alpha := by grind

-- Both halves of the finite prefix estimate, including strict slack.
theorem slack (a b c d u v : K)
    (e : a < b+u) (f : c < d+v) : 2*a+c < (2*b+d)+(2*u+v) := by grind

end Escalas
#print axioms Escalas.haar
#print axioms Escalas.symbol
#print axioms Escalas.colors
#print axioms Escalas.defect
#print axioms Escalas.dyadic
#print axioms Escalas.telescope
#print axioms Escalas.product
#print axioms Escalas.prefixStep
#print axioms Escalas.witness
#print axioms Escalas.twoCertificates
#print axioms Escalas.margin
#print axioms Escalas.collar
#print axioms Escalas.width
#print axioms Escalas.slack
