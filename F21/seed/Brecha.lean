import Init
/-! Semilla 4D, seccion 1 completa: una caja pequena implica brecha en todos los volumenes.

`Z a b c d` es la funcion de particion del toro de lados 2^(a+1), 2^(b+1), 2^(c+1), 2^(d+1).
Lo unico que se supone de ella (`Toros`):
 * es positiva y simetrica en los cuatro lados;
 * leida en la primera direccion es la traza de potencias de un operador positivo: hay autovalores
   lam 0 ≥ lam 1 ≥ ... ≥ 0, que dependen solo de la rebanada, y Z es la suma de lam j ^ (lado).
La suma puede ser infinita. No se usan logaritmos ni numeros reales: vale en todo cuerpo ordenado.
Conclusion (`brecha`): si Z(2,4,4,4)^2 ≤ 1.01945 Z(4,4,4,4), entonces en la rebanada de lado
4*2^k se cumple (lam 1)^2 ≤ 0.783 (lam 0)^2 para todo k. Es decir, lam 1/lam 0 ≤ e^{-0.122}. -/
namespace Brecha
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
theorem lesq {a b : K} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases c : a ≤ b
  · exact c
  · have h1 : b < a := by grind
    have h2 := mp (show 0 < a - b by grind) (show 0 < a by grind)
    have h3 := mn (show 0 ≤ a - b by grind) hb
    grind

/-! ### Sumas de terminos no negativos -/
def P (t : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => P t n + t n
/-- S es la suma de t: el supremo de las sumas parciales -/
def Suma (t : Nat → K) (S : K) := (∀ n, P t n ≤ S) ∧ ∀ b, (∀ n, P t n ≤ b) → S ≤ b

variable {t : Nat → K}
theorem P_nonneg (h : ∀ j, 0 ≤ t j) (n : Nat) : 0 ≤ P t n := by
  induction n with
  | zero => simp only [P]; grind
  | succ n ih => have := h n; simp only [P]; grind
theorem P_mono (h : ∀ j, 0 ≤ t j) (n m : Nat) : P t n ≤ P t (n+m) := by
  induction m with
  | zero => grind
  | succ m ih => have := h (n+m); have e : P t (n+(m+1)) = P t (n+m) + t (n+m) := rfl; rw [e]; grind

def sq (t : Nat → K) (j : Nat) := t j * t j
/-- pares: e = suma de t i * t j con i<j -/
def e (t : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => e t n + t n * P t n
theorem e_nonneg (h : ∀ j, 0 ≤ t j) (n : Nat) : 0 ≤ e t n := by
  induction n with
  | zero => simp only [e]; grind
  | succ n ih => have := mn (h n) (P_nonneg h n); simp only [e]; grind
theorem e_mono (h : ∀ j, 0 ≤ t j) (n m : Nat) : e t n ≤ e t (n+m) := by
  induction m with
  | zero => grind
  | succ m ih =>
    have := mn (h (n+m)) (P_nonneg h (n+m))
    have q : e t (n+(m+1)) = e t (n+m) + t (n+m) * P t (n+m) := rfl
    rw [q]; grind
theorem P_sq (t : Nat → K) (n : Nat) : P t n * P t n = P (sq t) n + (e t n + e t n) := by
  induction n with
  | zero => simp only [P, e]; grind
  | succ n ih => simp only [P, e, sq] at *; grind
theorem sq_nonneg (t : Nat → K) (h : ∀ j, 0 ≤ t j) : ∀ j, 0 ≤ sq t j := fun j => mn (h j) (h j)
/-- suma de cuadrados de pares ≤ cuadrado de la suma de pares -/
theorem e_sq_le (h : ∀ j, 0 ≤ t j) (n : Nat) : e (sq t) n ≤ e t n * e t n := by
  induction n with
  | zero => simp only [e]; grind
  | succ n ih =>
    have a := mn (h n) (P_nonneg h n)
    have b := mn a (e_nonneg h n)
    have c := mn (mn (h n) (h n)) (e_nonneg h n)
    have d := P_sq t n
    have f : (t n * P t n) * (t n * P t n)
        = (t n * t n) * P (sq t) n + ((t n * t n) * e t n + (t n * t n) * e t n) := by grind
    have g : sq t n = t n * t n := rfl
    simp only [e]; rw [g]; grind

/-- si todas las sumas parciales al cuadrado son ≤ c, la suma al cuadrado tambien -/
theorem sup_sq (h : ∀ j, 0 ≤ t j) {S c : K} (hS : Suma t S)
    (hc : ∀ n, P t n * P t n ≤ c) : S * S ≤ c := by
  by_cases q : S * S ≤ c
  · exact q
  · exfalso
    have hc0 : 0 ≤ c := by have := hc 0; have p := P_nonneg h 0; have := mn p p; grind
    have hS0 : 0 ≤ S := by have := hS.1 0; have p := P_nonneg h 0; grind
    have hSp : 0 < S := by
      by_cases z : S = 0
      · rw [z] at q; grind
      · grind
    -- b = (S^2+c)/(2S)
    have hi : S * S⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have hip : 0 < S⁻¹ := by
      by_cases z : 0 < S⁻¹
      · exact z
      · have := mn hS0 (show 0 ≤ -S⁻¹ by grind)
        have o := zero_lt_one (R:=K); grind
    have two : (2:K) * 2⁻¹ = 1 := Field.mul_inv_cancel (by have o := zero_lt_one (R:=K); grind)
    have hb : ∃ b : K, 0 ≤ b ∧ b < S ∧ c ≤ b * b := by
      refine ⟨(S + c * S⁻¹) * 2⁻¹, ?_, ?_, ?_⟩
      · have := mn hc0 (show 0 ≤ S⁻¹ by grind); grind
      · have h1 := mp (show 0 < S * S - c by grind) hip
        have h2 : (S * S - c) * S⁻¹ = S - c * S⁻¹ := by grind
        grind
      · have h3 : 0 ≤ (S - c * S⁻¹) * (S - c * S⁻¹) := by
          by_cases z : 0 ≤ S - c * S⁻¹
          · exact mn z z
          · have := mn (show 0 ≤ -(S - c * S⁻¹) by grind) (show 0 ≤ -(S - c * S⁻¹) by grind); grind
        have h4 : S * (c * S⁻¹) = c := by grind
        grind
    obtain ⟨b, b0, b1, b2⟩ := hb
    have : S ≤ b := hS.2 b (fun n => by
      have := hc n
      exact lesq b0 (by grind))
    grind

/-- Doblar en la misma direccion: con x = Tr T^n, y = Tr T^(2n), z = Tr T^(4n),
    2 (y^2 - z) ≤ (x^2 - y)^2. Vale con infinitos autovalores. -/
theorem pureza (h : ∀ j, 0 ≤ t j) {x y z : K}
    (hx : Suma t x) (hy : Suma (sq t) y) (hz : Suma (sq (sq t)) z) :
    2 * (y * y - z) ≤ (x * x - y) * (x * x - y) := by
  have h2 := sq_nonneg t h
  have E : ∀ n, e t n + e t n ≤ x * x - y := by
    intro n
    have : y ≤ x * x - (e t n + e t n) := hy.2 _ (fun m => by
      have a := P_sq t (n+m); have b := e_mono h n m
      have c := sqle (P_nonneg h (n+m)) (hx.1 (n+m))
      have d := P_mono h2 m n; rw [Nat.add_comm m n] at d
      grind)
    grind
  have F : ∀ n, P (sq t) n * P (sq t) n ≤ z + (x*x-y)*(x*x-y) * 2⁻¹ := by
    intro n
    have two : (2:K) * 2⁻¹ = 1 := Field.mul_inv_cancel (by have o := zero_lt_one (R:=K); grind)
    have a := P_sq (sq t) n; have b := e_sq_le h n; have c := hz.1 n
    have p := e_nonneg h n
    have d := sqle (show 0 ≤ e t n + e t n by grind) (E n)
    grind
  have two : (2:K) * 2⁻¹ = 1 := Field.mul_inv_cancel (by have o := zero_lt_one (R:=K); grind)
  have := sup_sq h2 hy F
  grind

/-- Tr T^(2n) ≤ (Tr T^n)^2 -/
theorem submult (h : ∀ j, 0 ≤ t j) {x y : K} (hx : Suma t x) (hy : Suma (sq t) y) : y ≤ x * x :=
  hy.2 _ (fun n => by
    have a := P_sq t n; have b := e_nonneg h n; have c := sqle (P_nonneg h n) (hx.1 n); grind)

/-- Con t0 el mayor: t1 * y ≤ t0 * (x^2 - y) -/
theorem segundo (h : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ t 0) {x y : K}
    (hx : Suma t x) (hy : Suma (sq t) y) : (t 0 + t 1) * y ≤ t 0 * (x * x) := by
  have a : t 0 + t 1 ≤ x := by have := hx.1 2; simp only [P] at this; grind
  have b : y ≤ t 0 * x := hy.2 _ (fun n => by
    have : ∀ n, P (sq t) n ≤ t 0 * P t n := by
      intro n
      induction n with
      | zero => simp only [P]; grind
      | succ n ih => have := mn (h n) (show 0 ≤ t 0 - t n by have := h1 n; grind)
                     simp only [P, sq] at *; grind
    have c := this n
    have d := mn (h 0) (show 0 ≤ x - P t n by have := hx.1 n; grind)
    grind)
  have y0 : 0 ≤ y := by have := hy.1 0; simp only [P] at this; exact this
  have c := mm (show 0 ≤ t 0 + t 1 by have := h 0; have := h 1; grind) a y0 b
  grind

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
/-! ### Toros, recursion y brecha -/
/-- potencia de exponente 2^a: elevar al cuadrado a veces -/
def pot (x : K) : Nat → K
  | 0 => x
  | a+1 => pot x a * pot x a

/-- Lo que se supone de la funcion de particion en toros de lados 2^(a+1), ... -/
structure Toros (Z : Nat → Nat → Nat → Nat → K) (lam : Nat → Nat → Nat → Nat → K) : Prop where
  pos : ∀ a b c d, 0 < Z a b c d
  s12 : ∀ a b c d, Z a b c d = Z b a c d
  s13 : ∀ a b c d, Z a b c d = Z c b a d
  s14 : ∀ a b c d, Z a b c d = Z d b c a
  /-- autovalores de la matriz de transferencia de la rebanada (b,c,d), de mayor a menor -/
  nn : ∀ b c d j, 0 ≤ lam b c d j
  ord : ∀ b c d j, lam b c d (j+1) ≤ lam b c d j
  traza : ∀ a b c d, Suma (fun j => pot (lam b c d j) (a+1)) (Z a b c d)

theorem pot_nn {x : K} (h : 0 ≤ x) (a : Nat) : 0 ≤ pot x a := by
  induction a with
  | zero => exact h
  | succ a ih => exact mn ih ih
theorem pot_mono {x y : K} (h : 0 ≤ x) (hxy : x ≤ y) (a : Nat) : pot x a ≤ pot y a := by
  induction a with
  | zero => exact hxy
  | succ a ih => exact sqle (pot_nn h a) ih
theorem pot_inv {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : Nat) (h : pot x a ≤ pot y a) : x ≤ y := by
  induction a with
  | zero => exact h
  | succ a ih => exact ih (lesq (pot_nn hy a) h)
theorem pot_mul (x y : K) (a : Nat) : pot (x*y) a = pot x a * pot y a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [pot]; rw [ih]; grind
theorem pot_sq (x : K) (a : Nat) : pot (x*x) a = pot x (a+1) := by rw [pot_mul]; rfl

variable {Z : Nat → Nat → Nat → Nat → K} {lam : Nat → Nat → Nat → Nat → K}

/-- pureza en la primera direccion -/
theorem Toros.pur (T : Toros Z lam) (a b c d : Nat) :
    2 * (Z (a+1) b c d * Z (a+1) b c d - Z (a+2) b c d)
      ≤ (Z a b c d * Z a b c d - Z (a+1) b c d) * (Z a b c d * Z a b c d - Z (a+1) b c d) :=
  pureza (t := fun j => pot (lam b c d j) (a+1)) (fun j => pot_nn (T.nn b c d j) _)
    (T.traza a b c d) (T.traza (a+1) b c d) (T.traza (a+2) b c d)
theorem Toros.sub (T : Toros Z lam) (a b c d : Nat) : Z (a+1) b c d ≤ Z a b c d * Z a b c d :=
  submult (t := fun j => pot (lam b c d j) (a+1)) (fun j => pot_nn (T.nn b c d j) _)
    (T.traza a b c d) (T.traza (a+1) b c d)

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

theorem paso {Z : Nat → Nat → Nat → Nat → K} {lam : Nat → Nat → Nat → Nat → K} (T : Toros Z lam)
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
theorem defecto (T : Toros Z lam)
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

/-- **Brecha uniforme en el volumen.** Una sola desigualdad entre el toro 2x4x4x4 y el toro 4x4x4x4
    implica, para la matriz de transferencia de cada rebanada cubica de lado 4*2^k,
    lam0 > 0 y lam1^2 ≤ 0.783 lam0^2. -/
theorem brecha (T : Toros Z lam)
    (semilla : Z 0 1 1 1 * Z 0 1 1 1 ≤ (1 + 1945/100000) * Z 1 1 1 1) (k : Nat) :
    0 < lam (k+1) (k+1) (k+1) 0 ∧
    lam (k+1) (k+1) (k+1) 1 * lam (k+1) (k+1) (k+1) 1
      ≤ (783/1000) * (lam (k+1) (k+1) (k+1) 0 * lam (k+1) (k+1) (k+1) 0) := by
  obtain ⟨x, x0, x1, hx, h⟩ := defecto T semilla k
  generalize hl : lam (k+1) (k+1) (k+1) = l
  have nn : ∀ j, 0 ≤ l j := by intro j; rw [← hl]; exact T.nn _ _ _ j
  have ord : ∀ j, l j ≤ l 0 := by
    intro j
    induction j with
    | zero => grind
    | succ j ih => have := T.ord (k+1) (k+1) (k+1) j; rw [hl] at this; grind
  have S1 := T.traza k (k+1) (k+1) (k+1); have S2 := T.traza (k+1) (k+1) (k+1) (k+1)
  rw [hl] at S1 S2
  have s := segundo (t := fun j => pot (l j) (k+1)) (fun j => pot_nn (nn j) _)
    (fun j => pot_mono (nn j) (ord j) _) S1 S2
  have y0 := T.pos (k+1) (k+1) (k+1) (k+1)
  simp only [] at s
  have t0 := pot_nn (nn 0) (k+1); have t1 := pot_nn (nn 1) (k+1)
  -- t1 ≤ x t0
  have m := mn t0 (show 0 ≤ (1 + x) * Z (k+1) (k+1) (k+1) (k+1) - Z k (k+1) (k+1) (k+1) * Z k (k+1) (k+1) (k+1) by grind)
  have d : pot (l 1) (k+1) ≤ x * pot (l 0) (k+1) := by
    by_cases c : pot (l 1) (k+1) ≤ x * pot (l 0) (k+1)
    · exact c
    · have := mp (show 0 < pot (l 1) (k+1) - x * pot (l 0) (k+1) by grind) y0
      grind
  constructor
  · by_cases z : 0 < l 0
    · exact z
    · exfalso
      have z0 : l 0 = 0 := by have := nn 0; grind
      have zj : ∀ j, l j = 0 := by intro j; have := nn j; have := ord j; grind
      have pz : ∀ a, pot (0:K) a = 0 := by
        intro a
        induction a with
        | zero => rfl
        | succ a ih => simp only [pot]; rw [ih]; grind
      have : Z (k+1) (k+1) (k+1) (k+1) ≤ 0 := S2.2 0 (fun n => by
        induction n with
        | zero => simp only [P]; grind
        | succ n ih => simp only [P]; rw [zj n, pz]; grind)
      grind
  · have q := pot_nn (show (0:K) ≤ 783/1000 by grind) k
    have e1 := mn (show 0 ≤ pot (783/1000 : K) k - x by grind) t0
    have f : pot (l 1 * l 1) k ≤ pot ((783/1000) * (l 0 * l 0)) k := by
      rw [pot_sq, pot_mul, pot_sq]; grind
    exact pot_inv (mn (nn 1) (nn 1)) (mn (by grind) (mn (nn 0) (nn 0))) k f

/-- Las hipotesis no son contradictorias: el modelo con un solo estado las cumple. -/
theorem no_vacio : Toros (K := K) (fun _ _ _ _ => 1) (fun _ _ _ j => if j = 0 then 1 else 0) := by
  have o := zero_lt_one (R:=K)
  have p1 : ∀ a, pot (1:K) a = 1 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => simp only [pot]; rw [ih]; grind
  have p0 : ∀ a, pot (0:K) a = 0 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => simp only [pot]; rw [ih]; grind
  constructor
  · intros; grind
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro b c d j; by_cases h : j = 0 <;> simp [h] <;> grind
  · intro b c d j; by_cases h : j = 0 <;> simp [h] <;> grind
  · intro a b c d
    have q : ∀ n, P (fun j => pot (if j = 0 then (1:K) else 0) (a+1)) (n+1) = 1 := by
      intro n
      induction n with
      | zero => simp only [P]; simp [p1]; grind
      | succ n ih => rw [P, ih]; simp [p0]; grind
    refine ⟨?_, ?_⟩
    · intro n
      cases n with
      | zero => simp only [P]; grind
      | succ n => rw [q]; grind
    · intro b h; have := h 1; rw [q] at this; exact this
end Brecha
#print axioms Brecha.brecha
#print axioms Brecha.no_vacio
