import Init
/-! Recursion en el tamano, sobre cualquier cuerpo ordenado. Es la de `Brecha.lean`, separada de los
autovalores: aqui las dos desigualdades de trazas son datos, y en `Final.lean` se demuestran. -/
namespace Recursion
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem mn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mp {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb
/-- monotonia del producto entre no negativos -/
theorem mm {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 := mn hc (show 0 ≤ b - a by grind)
  have h2 := mn (show 0 ≤ b by grind) (show 0 ≤ d - c by grind)
  grind
theorem sqle {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := mm ha hab ha hab
/-! ### Un paso de la recursion, con numeros -/
/-- A^2 ≤ (1+p) B y la pureza dan B^2 ≤ (1+g) C -/
theorem mismo {A B C p g : K} (hB : 0 < B) (hAB : B ≤ A*A) (hp : A*A ≤ (1+p)*B)
    (hpu : 2 * (B*B - C) ≤ (A*A - B)*(A*A - B)) (hC : 0 < C)
    (hg0 : 0 ≤ g) (hg : 2 ≤ (1+g)*(2 - p*p)) : B*B ≤ (1+g)*C := by
  have a := sqle (show 0 ≤ A*A - B by grind) (show A*A - B ≤ p*B by grind)
  have b : (2 - p*p) * (B*B) ≤ 2 * C := by grind
  have c := mn (show 0 ≤ 1+g by have o := zero_lt_one (R:=K); grind) (show 0 ≤ 2*C - (2-p*p)*(B*B) by grind)
  have d := mn (show 0 ≤ (1+g)*(2-p*p) - 2 by grind) (show 0 ≤ B*B from Std.le_of_lt (mp hB hB))
  grind
/-- doblar en otra direccion: E ≤ V^2, V^2 ≤ (1+p) Y, Y^2 ≤ (1+g) U dan E^2 ≤ (1+p)^2 (1+g) U -/
theorem otra {E V Y U p g : K} (hE : 0 ≤ E) (hY : 0 ≤ Y) (hEV : E ≤ V*V) (hV : V*V ≤ (1+p)*Y)
    (hYU : Y*Y ≤ (1+g)*U) (_hp : 0 ≤ p) : E*E ≤ ((1+p)*(1+p)*(1+g))*U := by
  have a := sqle hE (show E ≤ (1+p)*Y by grind)
  have q : 0 ≤ (1+p)*(1+p) := by have o := zero_lt_one (R:=K); exact mn (by grind) (by grind)
  have b := mn q (show 0 ≤ (1+g)*U - Y*Y by grind)
  grind
/-- potencia de exponente 2^a: elevar al cuadrado a veces -/
def pot (x : K) : Nat → K
  | 0 => x
  | a+1 => pot x a * pot x a

/-- Lo que usa la recursion: positividad, simetria, y las dos desigualdades de trazas -/
structure Rec (Z : Nat → Nat → Nat → Nat → K) : Prop where
  pos : ∀ a b c d, 0 < Z a b c d
  s12 : ∀ a b c d, Z a b c d = Z b a c d
  s13 : ∀ a b c d, Z a b c d = Z c b a d
  s14 : ∀ a b c d, Z a b c d = Z d b c a
  sub : ∀ a b c d, Z (a+1) b c d ≤ Z a b c d * Z a b c d
  pur : ∀ a b c d, 2 * (Z (a+1) b c d * Z (a+1) b c d - Z (a+2) b c d)
      ≤ (Z a b c d * Z a b c d - Z (a+1) b c d) * (Z a b c d * Z a b c d - Z (a+1) b c d)

/-- la holgura numerica que pide `mismo` con p x y g x^2 -/
theorem num {x X p g : K} (x0 : 0 ≤ x) (hx : x ≤ X) (p0 : 0 ≤ p) (g0 : 0 ≤ g)
    (h : (p*p) * (1 + g*(X*X)) ≤ 2*g) : 2 ≤ (1 + g*(x*x)) * (2 - (p*x)*(p*x)) := by
  have xx : 0 ≤ x*x := mn x0 x0
  have a := sqle x0 hx
  have b := mn (mn (mn p0 p0) g0) (show 0 ≤ X*X - x*x by grind)
  have c := mn xx (show 0 ≤ 2*g - (p*p) * (1 + g*(x*x)) by grind)
  grind
/-- (1+p x)^2 (1+g x^2) ≤ 1 + r x -/
theorem lin {x X p g r : K} (x0 : 0 ≤ x) (hx : x ≤ X) (p0 : 0 ≤ p) (g0 : 0 ≤ g)
    (h : 2*p + p*p*X + g*X*((1+p*X)*(1+p*X)) ≤ r) :
    (1+p*x)*(1+p*x)*(1+g*(x*x)) ≤ 1 + r*x := by
  have X0 : 0 ≤ X := by grind
  have o := zero_lt_one (R:=K)
  have a := mm x0 hx (mn p0 x0) (show p*x ≤ p*X by have := mn p0 (show 0 ≤ X - x by grind); grind)
  have px := mn p0 (show 0 ≤ X - x by grind)
  have px0 := mn p0 x0
  have q := sqle (show 0 ≤ 1 + p*x by grind) (show 1 + p*x ≤ 1 + p*X by grind)
  have q0 : 0 ≤ (1+p*x)*(1+p*x) := mn (by grind) (by grind)
  have b : (g*x)*((1+p*x)*(1+p*x)) ≤ (g*X)*((1+p*X)*(1+p*X)) :=
    mm (mn g0 x0) (show g*x ≤ g*X by have := mn g0 (show 0 ≤ X - x by grind); grind) q0 q
  have c : p*p*x ≤ p*p*X := by have := mn (mn p0 p0) (show 0 ≤ X - x by grind); grind
  have d := mn x0 (show 0 ≤ r - (2*p + p*p*x + (g*x)*((1+p*x)*(1+p*x))) by grind)
  grind

theorem paso {Z : Nat → Nat → Nat → Nat → K} (T : Rec Z)
    (k : Nat) (x : K) (x0 : 0 ≤ x) (x1 : x ≤ 1945/100000)
    (h : Z k (k+1) (k+1) (k+1) * Z k (k+1) (k+1) (k+1)
        ≤ (1 + x) * Z (k+1) (k+1) (k+1) (k+1)) :
    Z (k+1) (k+2) (k+2) (k+2) * Z (k+1) (k+2) (k+2) (k+2)
        ≤ (1 + (40257/1000) * (x*x)) * Z (k+2) (k+2) (k+2) (k+2) := by
  have o := zero_lt_one (R:=K)
  have xx : 0 ≤ x*x := mn x0 x0
  have gn : ∀ g : K, 0 ≤ g → 0 ≤ g*(x*x) := fun g hg => mn hg xx
  -- d1 en (2N)^4
  have A := mismo (p := 1*x) (g := (5001/10000)*(x*x)) (T.pos (k+1) (k+1) (k+1) (k+1)) (T.sub k _ _ _)
    (by grind) (T.pur k (k+1) (k+1) (k+1)) (T.pos _ _ _ _) (gn _ (by grind)) (num x0 x1 (by grind) (by grind) (by grind))
  -- d2 en (4N,N,2N,2N)
  have V1 : Z (k+1) k (k+1) (k+1) = Z k (k+1) (k+1) (k+1) := T.s12 _ _ _ _
  have B0 := otra (p := 1*x) (g := (5001/10000)*(x*x)) (Std.le_of_lt (T.pos (k+2) k (k+1) (k+1))) (Std.le_of_lt (T.pos (k+1) (k+1) (k+1) (k+1)))
    (T.sub (k+1) k (k+1) (k+1)) (by rw [V1]; grind) A (by grind)
  have lB := lin (r := 20296/10000) x0 x1 (show (0:K) ≤ 1 by grind) (show (0:K) ≤ 5001/10000 by grind) (by grind)
  have B : Z (k+2) k (k+1) (k+1) * Z (k+2) k (k+1) (k+1) ≤ (1 + (20296/10000)*x) * Z (k+2) (k+1) (k+1) (k+1) := by
    have := mn (show 0 ≤ (1 + (20296/10000)*x) - (1+1*x)*(1+1*x)*(1+(5001/10000)*(x*x)) by grind) (Std.le_of_lt (T.pos (k+2) (k+1) (k+1) (k+1)))
    grind
  -- d2 en (4N,2N,2N,2N)
  have b := mismo (p := (20296/10000)*x) (g := (20613/10000)*(x*x)) (T.pos (k+2) (k+1) (k+1) (k+1))
    (by have := T.sub k (k+2) (k+1) (k+1); rw [T.s12 (k+1) (k+2), T.s12 k (k+2)] at this; exact this) B
    (by have := T.pur k (k+2) (k+1) (k+1); rw [T.s12 (k+1) (k+2), T.s12 k (k+2), T.s12 (k+2) (k+2)] at this; exact this)
    (T.pos (k+2) (k+2) (k+1) (k+1)) (gn _ (by grind)) (num x0 x1 (by grind) (by grind) (by grind))
  -- d3 en (4N,4N,N,2N)
  have V2 : Z (k+2) (k+1) k (k+1) = Z (k+2) k (k+1) (k+1) := by
    rw [T.s12 (k+2) (k+1) k (k+1), T.s13 (k+1) (k+2) k (k+1), T.s12 k (k+2) (k+1) (k+1)]
  have C0 := otra (p := (20296/10000)*x) (g := (20613/10000)*(x*x)) (Std.le_of_lt (T.pos (k+2) (k+2) k (k+1))) (Std.le_of_lt (T.pos (k+2) (k+1) (k+1) (k+1)))
    (by have := T.sub (k+1) (k+2) k (k+1); rw [T.s12 (k+1) (k+2)] at this; exact this) (by rw [V2]; exact B) b (mn (by grind) x0)
  have lC := lin (r := 41827/10000) x0 x1 (show (0:K) ≤ 20296/10000 by grind) (show (0:K) ≤ 20613/10000 by grind) (by grind)
  have C : Z (k+2) (k+2) k (k+1) * Z (k+2) (k+2) k (k+1) ≤ (1 + (41827/10000)*x) * Z (k+2) (k+2) (k+1) (k+1) := by
    have := mn (show 0 ≤ (1 + (41827/10000)*x) - (1+(20296/10000)*x)*(1+(20296/10000)*x)*(1+(20613/10000)*(x*x)) by grind) (Std.le_of_lt (T.pos (k+2) (k+2) (k+1) (k+1)))
    grind
  -- d3 en (4N,4N,2N,2N)
  have c := mismo (p := (41827/10000)*x) (g := (87766/10000)*(x*x)) (T.pos (k+2) (k+2) (k+1) (k+1))
    (by have := T.sub k (k+2) (k+2) (k+1); rw [T.s13 (k+1) (k+2) (k+2), T.s13 k (k+2) (k+2)] at this; exact this) C
    (by have := T.pur k (k+2) (k+2) (k+1); rw [T.s13 (k+1) (k+2) (k+2), T.s13 k (k+2) (k+2)] at this; exact this)
    (T.pos (k+2) (k+2) (k+2) (k+1)) (gn _ (by grind)) (num x0 x1 (by grind) (by grind) (by grind))
  -- d4 en (4N,4N,4N,N)
  have V3 : Z (k+2) (k+2) (k+1) k = Z (k+2) (k+2) k (k+1) := by
    rw [T.s13 (k+2) (k+2) (k+1) k, T.s14 (k+1) (k+2) (k+2) k, T.s13 k (k+2) (k+2) (k+1)]
  have D0 := otra (p := (41827/10000)*x) (g := (87766/10000)*(x*x)) (Std.le_of_lt (T.pos (k+2) (k+2) (k+2) k)) (Std.le_of_lt (T.pos (k+2) (k+2) (k+1) (k+1)))
    (by have := T.sub (k+1) (k+2) (k+2) k; rw [T.s13 (k+1) (k+2) (k+2)] at this; exact this) (by rw [V3]; exact C) c (mn (by grind) x0)
  have lD := lin (r := 89053/10000) x0 x1 (show (0:K) ≤ 41827/10000 by grind) (show (0:K) ≤ 87766/10000 by grind) (by grind)
  have D : Z (k+2) (k+2) (k+2) k * Z (k+2) (k+2) (k+2) k ≤ (1 + (89053/10000)*x) * Z (k+2) (k+2) (k+2) (k+1) := by
    have := mn (show 0 ≤ (1 + (89053/10000)*x) - (1+(41827/10000)*x)*(1+(41827/10000)*x)*(1+(87766/10000)*(x*x)) by grind) (Std.le_of_lt (T.pos (k+2) (k+2) (k+2) (k+1)))
    grind
  -- d4 en (4N,4N,4N,2N)
  have f := mismo (p := (89053/10000)*x) (g := (40257/1000)*(x*x)) (T.pos (k+2) (k+2) (k+2) (k+1))
    (by have := T.sub k (k+2) (k+2) (k+2); rw [T.s14 (k+1) (k+2) (k+2) (k+2), T.s14 k (k+2) (k+2) (k+2)] at this; exact this) D
    (by have := T.pur k (k+2) (k+2) (k+2); rw [T.s14 (k+1) (k+2) (k+2) (k+2), T.s14 k (k+2) (k+2) (k+2)] at this; exact this)
    (T.pos (k+2) (k+2) (k+2) (k+2)) (gn _ (by grind)) (num x0 x1 (by grind) (by grind) (by grind))
  rw [T.s14 (k+1) (k+2) (k+2) (k+2)]; exact f
/-- El defecto en todos los tamanos. -/
theorem defecto {Z : Nat → Nat → Nat → Nat → K} (T : Rec Z)
    (semilla : Z 0 1 1 1 * Z 0 1 1 1 ≤ (1 + 1945/100000) * Z 1 1 1 1) (k : Nat) :
    ∃ x : K, 0 ≤ x ∧ x ≤ 1945/100000 ∧ (40257/1000) * x ≤ pot (783/1000) k ∧
      Z k (k+1) (k+1) (k+1) * Z k (k+1) (k+1) (k+1) ≤ (1 + x) * Z (k+1) (k+1) (k+1) (k+1) := by
  induction k with
  | zero => exact ⟨1945/100000, by grind, by grind, by simp only [pot]; grind, semilla⟩
  | succ k ih =>
    obtain ⟨x, x0, x1, hx, h⟩ := ih
    have p := paso T k x x0 x1 h
    have xx : 0 ≤ x*x := mn x0 x0
    have y := mn x0 (show 0 ≤ 1 - (40257/1000)*x by grind)
    have z := sqle (show 0 ≤ (40257/1000)*x by grind) hx
    refine ⟨(40257/1000)*(x*x), by grind, by grind, ?_, p⟩
    simp only [pot]; grind
end Recursion
