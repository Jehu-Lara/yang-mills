import Check
open Lean.Grind
open Lean.Grind.OrderedRing
open Ciclos
namespace Reposo
set_option maxHeartbeats 1500000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem cubic (z : K) (h : 0 ≤ z) (g : z ≤ 1) :
    10*(z-3*z^2+z^3) ≤ 1 := by
  by_cases a : 2*z ≤ 1
  · have b := mul_le_mul_of_nonneg_right a (sq_nonneg (a:=z))
    have c := sq_nonneg (a:=5*z-1)
    grind
  · have b := mul_le_mul_of_nonneg_right g (sq_nonneg (a:=z))
    have c := mul_le_mul_of_nonneg_right (show 1 ≤ 2*z by grind) h
    grind

-- The positive functional can come from a continuous measure.
structure Tail (K : Type) [CommRing K] [LE K] where
  mass : K
  a : K
  b : K
  c : K
  positive : ∀ p q r s : K,
    (∀ z : K, 0 ≤ z → z ≤ 1 → 0 ≤ p+q*z+r*z^2+s*z^3) →
    0 ≤ p*mass+q*a+r*b+s*c

theorem det (a b c : K) (hc : 0 ≤ c) (hcb : c ≤ b)
    (h : a-2*b+c ≤ b) : a*c ≤ 2*b^2 := by
  have aux := mul_le_mul_of_nonneg_right h hc
  have p := mul_le_mul_of_nonneg_right hcb (show 0 ≤ b by grind)
  have hh := sq_nonneg (a:=b-c)
  grind

theorem projected (P : Tail K) (w : K) (h : 0 ≤ w) (cover : P.mass ≤ 10*w) :
    (w+P.a)*(w+P.c) ≤ 2*(w+P.b)^2 := by
  have x := P.positive 1 (-10) 30 (-10) (by
    intro z hz h1
    have := cubic z hz h1
    grind)
  have y := P.positive 0 0 1 (-1) (by
    intro z _ h1
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (a:=z))
    grind)
  have t := P.positive 0 0 0 1 (by
    intro z hz _
    have := mul_nonneg hz (sq_nonneg (a:=z))
    grind)
  exact det _ _ _ (by grind) (by grind) (by grind)

theorem sqmono {x y : K} (p : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have a := mul_le_mul_of_nonneg_left h p
  have b := mul_le_mul_of_nonneg_right h (show 0 ≤ y by grind)
  grind

theorem fourth (e : Expo K) (x : K) (h : 0 ≤ 1+x) :
    (1+x)^4 ≤ e.f (4*x) := by
  have a := sqmono h (e.tan x)
  have b := sqmono (sq_nonneg (a:=1+x)) a
  rw [show 4*x = (x+x)+(x+x) by grind, e.add, e.add]
  grind

theorem large (e : Expo K) (x : K) (h : 1 ≤ x) :
    2+12*x^2 ≤ e.f (4*x) := by
  have a := fourth e x (by grind)
  have b := sq_nonneg (a:=x-1)
  have c := sq_nonneg (a:=(x-1)^2)
  have d := mul_nonneg b (show 0 ≤ x-1 by grind)
  grind

theorem convex (e : Expo K) (x : K) :
    2+12*x^2 ≤ e.f (4*x)+e.f (-(4*x)) := by
  by_cases h : 1 ≤ x
  · have := large e x h
    have := e.pos (-(4*x))
    grind
  by_cases g : 1 ≤ -x
  · have a := large e (-x) g
    rw [show 4*(-x) = -(4*x) by grind] at a
    have := e.pos (4*x)
    grind
  have a := fourth e x (by grind)
  have b := fourth e (-x) (by grind)
  rw [show 4*(-x) = -(4*x) by grind] at b
  have := sq_nonneg (a:=x^2)
  grind

-- x = t(m-m')/8, moments with two independent tilted masses.
-- total = Q(t)^2, either exponential integral = Q(t/2)*Q(3t/2).
structure PairLaw (e : Expo K) where
  total : K
  cross : K
  second : K
  positive : ∀ p q r : K,
    (∀ x : K, 0 ≤ p+q*x^2+r*(e.f (4*x)+e.f (-(4*x)))) →
    0 ≤ p*total+q*second+2*r*cross

theorem pairVariance (e : Expo K) (P : PairLaw e)
    (ratio : P.cross ≤ 2*P.total) : 3*(32*P.second) ≤ 16*P.total := by
  have aux := P.positive (-2) (-12) 1 (by
    intro x
    have := convex e x
    grind)
  grind

theorem strong (e : Expo K) (P : PairLaw e) (D : Tail K) (w : K)
    (hw : 0 ≤ w) (pole : D.mass ≤ 10*w)
    (norm : P.total = (w+D.b)^2)
    (product : P.cross = (w+D.a)*(w+D.c)) :
    3*(32*P.second) ≤ 16*P.total := by
  apply pairVariance
  rw [norm,product]
  exact projected D w hw pole

#print axioms cubic
#print axioms projected
#print axioms convex
#print axioms pairVariance
#print axioms strong
end Reposo

namespace Wilson
open Reposo
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- x=t(m-M)/8. The functional covers the positive-energy tail only.
structure Data (e : Expo K) where
  mass : K
  a : K
  b : K
  c : K
  d : K
  f : K
  pos : ∀ k p q r s l : K,
    (∀ x z : K, 0 ≤ x → z=e.f (-(4*x)) →
      0 ≤ k+p*z+q*z^2+r*z^3+s*x*z^2+l*x^2*z^2) →
      0 ≤ k*mass+p*a+q*b+r*c+s*d+l*f

def tail {e : Expo K} (P : Data e) : Tail K where
  mass := P.mass
  a := P.a
  b := P.b
  c := P.c
  positive := by
    intro p q r s hp
    have h := P.pos p q r s 0 0 (by
      intro x z hx hz
      have a := e.pos (-(4*x))
      have b := bigger e (show -(4*x) ≤ 0 by grind)
      rw [e.zero] at b
      have := hp z (by grind) (by grind)
      grind)
    grind

theorem point (e : Expo K) (x y z v : K) (hx : z=e.f (-(4*x)))
    (hy : v=e.f (-(4*y))) :
    0 ≤ z^3*v-(2+12*x^2)*z^2*v^2+z*v^3+24*x*z^2*y*v^2-12*z^2*y^2*v^2 := by
  have a : z*e.f (4*(x-y)) = v := by
    rw [hx, ← e.add, show -(4*x)+4*(x-y)= -(4*y) by grind,hy]
  have b : v*e.f (-(4*(x-y))) = z := by
    rw [hy, ← e.add, show -(4*y)+ -(4*(x-y))= -(4*x) by grind,hx]
  have m := mul_le_mul_of_nonneg_left (convex e (x-y))
    (mul_nonneg (sq_nonneg (a:=z)) (sq_nonneg (a:=v)))
  rw [show z^2*v^2*(e.f (4*(x-y))+e.f (-(4*(x-y)))) =
      z*v^2*(z*e.f (4*(x-y)))+z^2*v*(v*e.f (-(4*(x-y)))) by grind,a,b] at m
  grind

theorem allPos {e : Expo K} (P : Data e) (w k p q r s l : K) (hw : 0 ≤ w)
    (h : ∀ x z : K, 0 ≤ x → z=e.f (-(4*x)) →
      0 ≤ k+p*z+q*z^2+r*z^3+s*x*z^2+l*x^2*z^2) :
    0 ≤ k*(w+P.mass)+p*(w+P.a)+q*(w+P.b)+r*(w+P.c)+s*P.d+l*P.f := by
  have a := P.pos k p q r s l h
  have b := mul_nonneg hw (h 0 1 (by grind) (by rw [show -(4*(0:K))=0 by grind,e.zero]))
  grind

theorem twoCopies {e : Expo K} (P : Data e) (w : K) (hw : 0 ≤ w) :
    12*((w+P.b)*P.f-P.d^2) ≤ (w+P.a)*(w+P.c)-(w+P.b)^2 := by
  have A := allPos P w 0 (w+P.c) (-2*(w+P.b)-12*P.f) (w+P.a)
    (24*P.d) (-12*(w+P.b)) hw (by
      intro x z _ hx
      have B := allPos P w 0 (z^3) (-(2+12*x^2)*z^2) z (24*x*z^2) (-12*z^2) hw (by
        intro y v _ hy
        have := point e x y z v hx hy
        grind)
      grind)
  grind

theorem variance {e : Expo K} (P : Data e) (w : K) (hw : 0 ≤ w)
    (pole : P.mass ≤ 10*w) :
    3*64*((w+P.b)*P.f-P.d^2) ≤ 16*(w+P.b)^2 := by
  have h := twoCopies P w hw
  have x := projected (tail P) w hw pole
  simp only [tail] at x
  grind

#print axioms Wilson.twoCopies
#print axioms Wilson.variance
end Wilson


namespace Errores
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- x=1/2, epsilon=1/4.  D.49 would require x+epsilon <= x*exp(epsilon).
theorem logStep (e : Expo K) (x u : K) (hx : 2*x=1) (hu : 4*u=1) :
    x*e.f u < x+u := by
  have a := mul_le_mul_of_nonneg_left (e.tan (-u)) (e.pos u)
  rw [← e.add,show u+ -u=0 by grind,e.zero] at a
  have m := congrArg (fun y => y*e.f u) hu
  have n := congrArg (fun y => y*e.f u) hx
  dsimp at m n
  grind

-- A nonnegative row annihilating the constant vector is zero.
theorem zeroRow (xs : List K) (hs : ∀ a ∈ xs, 0 ≤ a)
    (h : xs.sum=0) : ∀ a ∈ xs, a=0 := by
  have aux : ∀ ys : List K, (∀ b ∈ ys, 0 ≤ b) → 0 ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => simp only [List.sum_nil]; grind
    | cons b ys ih =>
      intro hy
      have t := ih (by intro j hj; exact hy j (List.mem_cons_of_mem _ hj))
      have := hy b (by simp)
      rw [List.sum_cons]
      grind
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh : ∀ b ∈ xs, 0 ≤ b := by
      intro j hj
      exact hs j (List.mem_cons_of_mem _ hj)
    have p := aux xs hh
    have q := hs x (by simp)
    rw [List.sum_cons] at h
    have t := ih hh (by grind)
    intro b hb
    rcases List.mem_cons.mp hb with rfl|u
    · grind
    · exact t b u

#print axioms logStep
#print axioms zeroRow
end Errores

namespace Contraste
open Reposo
set_option maxHeartbeats 700000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Along the normalized plaquette eigenvector, successive values are u^4 and u.
theorem direccion (u : K) (hu : 0 < u) (lt : u < 1) :
    u^4 ≤ u ∧ ¬ (u ≤ u^4) := by
  have h := mul_lt_mul_of_pos_left lt hu
  have h2 := mul_lt_mul_of_pos_left lt (mul_pos hu hu)
  have h3 := mul_lt_mul_of_pos_left lt (mul_pos (mul_pos hu hu) hu)
  grind

theorem coeficiente (e : Expo K) (a b c : K) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : b*c = e.f a) : 1 ≤ b*c := by
  have := e.tan a
  have := mul_pos hb hb
  grind

theorem presupuesto (d loss : K) (h : d ≤ loss) :
    ¬ (0 < d-loss) := by grind

-- Sufficient multiplicative comparison at matched physical time
theorem transporte (d old next err : K)
    (he : 0 ≤ err) (ha : err ≤ 1) (hp : 0 ≤ d) (hb : d ≤ old)
    (step : (1-err)*old ≤ next) :
    d-err*d ≤ next := by
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-err by grind)
  have k := mul_nonneg he hp
  grind

#print axioms direccion
#print axioms coeficiente
#print axioms presupuesto
#print axioms transporte
end Contraste

namespace Wilson
set_option maxHeartbeats 1600000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Exact lists, first coordinate x=t(E-M)/8, second weight before time evolution.
def prepend {e : Expo K} (Q : Data e) (x w : K) (u : 0 ≤ x ∧ 0 ≤ w) : Data e :=
    let z := e.f (-(4*x))
    ⟨w+Q.mass,w*z+Q.a,w*z^2+Q.b,w*z^3+Q.c,w*x*z^2+Q.d,w*x^2*z^2+Q.f,by
      intro k p q r s l g
      have t := Q.pos k p q r s l g
      have y := mul_nonneg u.2 (g x z u.1 rfl)
      grind⟩

def finite (e : Expo K) (xs : List (K × K))
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2) : Data e :=
  match xs with
  | [] => ⟨0,0,0,0,0,0,by intro; intros; grind⟩
  | (x,w)::ys =>
    let Q := finite e ys (by intro j hj; exact h j (List.mem_cons_of_mem _ hj))
    prepend Q x w (h (x,w) (by simp))

theorem sample (e : Expo K) (xs : List (K × K))
    (h : ∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2)
    (w : K) (hw : 0 ≤ w) (pole : (finite e xs h).mass ≤ 10*w) :
    let Q := finite e xs h
    3*64*((w+Q.b)*Q.f-Q.d^2) ≤ 16*(w+Q.b)^2 :=
  variance _ _ hw pole

theorem test {e : Expo K} (P : Data e)
    (ratio : P.a*P.c ≤ 2*P.b^2) :
    3*64*(P.b*P.f-P.d^2) ≤ 16*P.b^2 := by
  have h := twoCopies P 0 (by grind)
  grind

-- If scalar weight ≥ 1/11, filtering the upper spectrum with a
-- nondecreasing transfer multiplier cannot increase the relative tail.
theorem filterRatio (w total pole tail k : K)
    (a : total ≤ 11*w) (hk : 0 ≤ k)
    (edge : pole = w*k) (other : tail ≤ (total-w)*k) :
    tail ≤ 10*pole := by
  have t := mul_le_mul_of_nonneg_right a hk
  grind

-- Scalar vector projection for coefficients (-1,1,1), at zero spatial coupling.
theorem cubicSource (w total : K) (h : 3*w = (-1+1+1)^2) (m : total=3) :
    total < 11*w := by
  rw [show ((-1:K)+1+1)^2 = 1 by grind] at h
  grind

-- Difference of the split-sector means, in units of t.
theorem balanced (u v : K) (gap : 6 ≤ v-u) :
    26 < 2*(u^2+v^2)-(u+v)^2 := by
  have := sq_nonneg (a:=v-u-6)
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem sectors (a b c d r s : K) :
    (a+b)*(c+d)-(r+s)^2 =
      (a*c-r^2)+(b*d-s^2)+(a*d+b*c-2*r*s) := by grind

#print axioms Wilson.sample
#print axioms Wilson.test
#print axioms Wilson.filterRatio
#print axioms Wilson.cubicSource
#print axioms Wilson.balanced
#print axioms Wilson.sectors
end Wilson

namespace Cierre
set_option maxHeartbeats 1500000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- t is implicit in x=t*m/8. V is the variance of t*m under the middle tilt.
theorem margin {e : Expo K} (P : Wilson.Data e) (V : K)
    (valid : 0 < P.b) (ratio : P.a*P.c ≤ 2*P.b^2)
    (variance : V*P.b^2=64*(P.b*P.f-P.d^2)) : 2*V < 13 := by
  have a := Wilson.test P ratio
  have h := mul_pos valid valid
  by_cases hz : 2*V < 13
  · exact hz
  · have y := mul_le_mul_of_nonneg_right (show 13 ≤ 2*V by grind) (sq_nonneg (a:=P.b))
    grind

-- p represents pi; the external input is pi <= 22/7.
theorem powerLaw (p mean V : K) (h : 7*p ≤ 22) (m : 0 ≤ mean)
    (a : 16384*mean=3465*p) (b : 13*(V+196*mean^2)=1260) : 10 < V := by
  have bound : 16384*mean ≤ 10890 := by grind
  have t := Reposo.sqmono (mul_nonneg (show (0:K) ≤ 16384 by grind) m) bound
  grind

#print axioms margin
#print axioms powerLaw
end Cierre
