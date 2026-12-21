import Init
namespace Colectiva
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Mínimos en el plano generado por las dos respuestas de frontera.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem cuadrado (a b c r : K) :
    a*(b-2*r*c+r^2*a) = (a*b-c^2)+(a*r-c)^2 := by grind

theorem suficiente (a b c r err dual eta : K)
    (ha : 0 ≤ a) (h : eta ≤ 1)
    (p : b-2*r*c+r^2*a ≤ err) (d : dual ≤ b)
    (cert : err ≤ (1-eta)*dual) : eta*a*b ≤ c^2 := by
  have u := mul_le_mul_of_nonneg_left d (show 0 ≤ 1-eta by grind)
  have v := mul_le_mul_of_nonneg_left
    (show b-2*r*c+r^2*a ≤ (1-eta)*b by grind) ha
  have := sq_nonneg (a:=a*r-c)
  grind

theorem optimo (a b c r eta : K) (ha : 0 < a)
    (h : a*r=c) (m : eta*a*b < c^2) :
    b-2*r*c+r^2*a < (1-eta)*b := by
  apply Classical.byContradiction
  intro hn
  have := mul_le_mul_of_nonneg_left
    (show (1-eta)*b ≤ b-2*r*c+r^2*a by grind) (show 0 ≤ a by grind)
  have eq := cuadrado a b c r
  rw [h] at eq
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem dual (b w p : K) : b-(2*p-w) = b-2*p+w := by grind

-- Media sobre dos réplicas independientes con respuestas u,v.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem exterior (u v s t : K) :
    (u*t-v*s)^2 = u^2*t^2+v^2*s^2-2*(u*v)*(s*t) := by grind

-- Identidad de segundo momento para una suma firmada de traslaciones.
def addF {X : Type} (f : X → K) : List X → K
  | [] => 0
  | x::xs => f x + addF f xs

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem desplaza {X : Type} (w f : X → K) (h : K) (xs : List X) :
    addF (fun x => w x*(f x+h)^2) xs =
    addF (fun x => w x*(f x)^2) xs +
    2*h*addF (fun x => w x*f x) xs + h^2*addF w xs := by
  induction xs with
  | nil => simp only [addF]; grind
  | cons x xs ih => simp only [addF]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem preserva {X : Type} (w f : X → K) (h : K) (xs : List X)
    (h0 : addF w xs = 0) (h1 : addF (fun x => w x*f x) xs = 0) :
    addF (fun x => w x*(f x+h)^2) xs = addF (fun x => w x*(f x)^2) xs := by
  rw [desplaza, h0, h1]
  grind

theorem cauchy {X : Type} (f g : X → K) (xs : List X) :
    (addF (fun x => f x*g x) xs)^2 ≤
       addF (fun x => (f x)^2) xs * addF (fun x => (g x)^2) xs := by
  have nn : ∀ (ys : List X) (w : X → K), 0 ≤ addF (fun x => (w x)^2) ys := by
    intro ys w
    induction ys with
    | nil => simp only [addF]; grind
    | cons x ys ih =>
      have := sq_nonneg (a:=w x)
      simp only [addF]
      grind
  have aux : ∀ (ys : List X) (u v : K), addF (fun x => (u*f x - v*g x)^2) ys =
        u^2*addF (fun x => (f x)^2) ys +
        v^2*addF (fun x => (g x)^2) ys -
        2*u*v*addF (fun x => f x*g x) ys := by
    intro ys u v
    induction ys with
    | nil => simp only [addF]; grind
    | cons x ys ih => simp only [addF]; grind
  induction xs with
  | nil => simp only [addF]; grind
  | cons x xs ih =>
    have h := nn xs (fun y => g x*f y-f x*g y)
    rw [aux] at h
    simp only [addF]
    grind

-- Tras la proyección módulo 2, la paridad se propaga por caminos conexos.
theorem plano (N : Nat) (m : Nat → Nat)
    (ho : m 0 % 2 = 1) (h : ∀ n, n+1 < N → (m n + m (n+1))%2=0) :
    ∀ n, n < N → m n % 2 = 1 := by
  intro n
  induction n with
  | zero => intro; exact ho
  | succ n ih =>
    intro hn
    have := h n hn
    have := ih (by omega)
    omega

def conteo (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => conteo m n + m n

theorem superficie (N : Nat) (m : Nat → Nat)
    (ho : m 0 % 2 = 1) (h : ∀ n, n+1 < N → (m n + m (n+1))%2=0) :
    N ≤ conteo m N := by
  have H := plano N m ho h
  clear h
  induction N with
  | zero => omega
  | succ n ih =>
    have := ih (by intro i hi; exact H i (by omega))
    have := H n (by omega)
    rw [conteo]
    omega

#print axioms cuadrado
#print axioms suficiente
#print axioms optimo
#print axioms dual
#print axioms exterior
#print axioms desplaza
#print axioms preserva
#print axioms cauchy
#print axioms plano
#print axioms superficie
end Colectiva

namespace Holonomia
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1500000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Dos cuaterniones unitarios. El conmutador en distancia cordal.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem cruz (x y z a b c : K) :
    (y*c-z*b)^2+(z*a-x*c)^2+(x*b-y*a)^2 =
    (x^2+y^2+z^2)*(a^2+b^2+c^2)-(x*a+y*b+z*c)^2 := by grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem cordal (s x y z : K) (hu : s^2+x^2+y^2+z^2=1) :
    (s-1)^2+x^2+y^2+z^2 = 2*(1-s) := by grind

-- Derivada de 1-P^2 y proyección al tangente.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem tangente (p x y z : K) (hu : p^2+x^2+y^2+z^2=1) :
    (1-p*p)^2+(p*x)^2+(p*y)^2+(p*z)^2=1-p^2 := by grind

theorem centro (p : K) : 4*p^2*(1-p^2) ≤ 4*(1-p^2) := by
  have := sq_nonneg (a:=1-p^2)
  grind

-- Si E[g] ≤ d/n, n=log beta, entonces n ≤ (1+C*L)*d.
theorem poincare (u c L d n : K) (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hn : 0 ≤ n) (h : n*u ≤ d) (hp : 1-u ≤ c*(L*u)) :
    n ≤ (1+c*L)*d := by
  have h1 := mul_le_mul_of_nonneg_left hp hn
  have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg hc hL)
  grind

-- m log(1/m) ≤ (4*C*L+k) E[g], m ≥ E[g]/d.
theorem neutro (m u d z k c L : K)
    (hu : 0 < u) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (h : u ≤ d*m) (he : m*z-k*u ≤ c*(4*L*u)) :
    z ≤ d*(4*c*L+k) := by
  have h1 := mul_le_mul_of_nonneg_right h hz
  have h2 := mul_le_mul_of_nonneg_left he hd
  apply Classical.byContradiction
  intro hn
  have := mul_pos hu (show 0 < z-d*(4*c*L+k) by grind)
  grind

-- La potencia radial crítica en dimensión 4.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem radial (r u beta : K) (h : beta*r*u=1) :
    r^2*u^3*(r*beta^3)=1 := by
  have hh : (beta*r*u)^3 = 1 := by rw [h]; grind
  grind

#print axioms cruz
#print axioms cordal
#print axioms tangente
#print axioms centro
#print axioms poincare
#print axioms neutro
#print axioms radial
end Holonomia
