import Init
namespace Triangle
open Lean.Grind
variable {K : Type} [CommRing K]
def count (K : Type) [CommRing K] : Nat → K
  | 0 => 0
  | n+1 => count K n + 1

def slope (f : Nat → K) (i : Nat) := f (i+1)-f i
def diff (f : Nat → K) (i : Nat) := slope f (i+1)-slope f i
def rise (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => rise f n + count K (n+1)*diff f n

-- At length n the falling sum has weights n-1, ..., 1.
def fall (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => count K n*diff f 0 + fall (fun i => f (i+1)) n

theorem count_add (m n : Nat) : count K (m+n) = count K m + count K n := by
  induction n with
  | zero => simp only [Nat.add_zero, count]; grind
  | succ n ih => rw [Nat.add_succ, count, ih, count]; grind

theorem rising (f : Nat → K) (m : Nat) :
    rise f m = count K m*slope f m - f m + f 0 := by
  induction m with
  | zero => simp only [rise,count]; grind
  | succ m ih =>
    rw [rise, ih, count]
    unfold diff slope
    grind

theorem falling (f : Nat → K) (m : Nat) :
    fall f m = f m - f 0 - count K m*slope f 0 := by
  induction m generalizing f with
  | zero => simp only [fall,count]; grind
  | succ m ih =>
    rw [fall, ih, count]
    unfold diff slope
    grind

theorem weighted (L : Nat → K) (m : Nat) :
    2 * rise (fun i => L (m+i)) m + fall (fun i => L ((m+m)+i)) (m+m)
      = 2*L m-3*L (m+m)+L ((m+m)+(m+m)) := by
  rw [rising,falling,count_add]
  unfold slope
  simp only [Nat.add_zero,Nat.add_assoc]
  grind

end Triangle
#print axioms Triangle.count_add
#print axioms Triangle.rising
#print axioms Triangle.falling
#print axioms Triangle.weighted
