import Check
/- El tipo de la conclusión se escribe de nuevo. No admite conjeturas. -/
open Lean.Grind
open Ciclos
namespace Revision
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

def target (e : Expo K) (l q c d : K) (xs : List (K × K)) : Prop :=
  100000 ≤ l → 4*q=1 → 5*l*c=12 → 0 ≤ c → 2560*d=3 →
  (∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2) →
  2*laplace e (q*l-1) xs ≤ 99*laplace e l xs →
  l^2*(laplace e (l-1) xs * laplace e (l+1) xs - laplace e l xs ^ 2)
    ≤ 10*laplace e l xs ^ 2

theorem accepted (e : Expo K) (l q c d : K) (xs : List (K × K)) :
    target e l q c d xs := Ciclos.heatWilson e l q c d xs

#print Ciclos.Expo
#print Ciclos.laplace
#print target
#print axioms Revision.accepted
theorem physicalBound (P : Moments K) (A B : K) (nonneg : 0 ≤ A)
    (normalized : P.m2 = 1)
    (kinematic : B ≤ 8 + A*(1-P.m1^2))
    (small : A*(-19 + 35*P.m4 - 21*P.m6 + 5*P.m8) < 32) :
    B < 12 :=
  curvatureFromMoments P normalized A B nonneg small kinematic

#print Ciclos.Moments
#print axioms physicalBound
end Revision
