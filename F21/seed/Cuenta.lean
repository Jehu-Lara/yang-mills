import Torsiones
import Celdas
/-! La cuenta numerica de la semilla con enteros exactos, celda por celda. -/
namespace Cuenta
open Lean.Grind
open Lean.Grind.OrderedRing
open Torsiones Celdas
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

def D : Nat := 10^12
def en (L : List Nat) (a b c : Bool) : Nat := L.getD (4*a.toNat + 2*b.toNat + c.toNat) 0
def V1 (c : Celda) : Nat := c.q1 + 2*c.q2 + c.q3
/-- parte positiva y parte negativa de 4V, flujo b12 = 0 -/
def Fp (c : Celda) (b23 b24 t34 : Bool) : Nat :=
  let g := fun x y => if (b23 && x) ^^ (b24 && y) then 0 else en c.q0 x y t34
  g false false + g false true + g true false + g true true + 8*c.q1 + 4*c.q2
def Fm (c : Celda) (b23 b24 t34 : Bool) : Nat :=
  let g := fun x y => if (b23 && x) ^^ (b24 && y) then en c.l x y t34 else 0
  g false false + g false true + g true false + g true true
/-- 16 S -/
def Si (c : Celda) (b23 t34 : Bool) : Nat :=
  32*(V1 c*V1 c) + (Fp c b23 false t34 - Fm c b23 false t34)*(Fp c b23 false t34 - Fm c b23 false t34)
    + (Fp c b23 true t34 - Fm c b23 true t34)*(Fp c b23 true t34 - Fm c b23 true t34)
/-- 32 A0, 32 A1, 32 As -/
def a0 (c : Celda) : Nat := Si c false false + Si c false true
def a1 (c : Celda) : Nat := Si c false false - 16*(D*c.z4)
def as (c : Celda) : Nat := 2 * max (Si c true false) (Si c true true)
/-- 1024 veces la cota de Z(4,4,4,2) -/
def B (c : Celda) : Nat := a0 c*a0 c + a1 c*a1 c + 6*(as c*as c)
def cuad4 (x : Nat) : Nat := ((x^2)^2)^2 * ((x^2)^2)^2
def ok (c : Celda) : Bool :=
  decide (Fm c false false false ≤ Fp c false false false) && decide (Fm c false true false ≤ Fp c false true false) &&
  decide (Fm c true false false ≤ Fp c true false false) && decide (Fm c true true false ≤ Fp c true true false) &&
  decide (Fm c false false true ≤ Fp c false false true) && decide (Fm c false true true ≤ Fp c false true true) &&
  decide (Fm c true false true ≤ Fp c true false true) && decide (Fm c true true true ≤ Fp c true true true) &&
  decide (B c*B c*100000 ≤ 101945*1024*1024*D^7*c.p) &&
  decide (c.p*D^119 ≤ cuad4 (D^6+64*c.u^6) * ((D^6+768*c.u^6)^2)^2)
/-- las celdas cubren [0, N] sin huecos -/
def cubre : Nat → List Celda → Bool
  | a, [] => decide (a = N)
  | a, c :: r => decide (c.i = a) && decide (a < c.j) && cubre c.j r

theorem todas : (cubre 0 celdas && celdas.all ok) = true := by decide +kernel

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
/-- el numero n en unidades de 10^-12 -/
def r (K : Type) [Field K] (n : Nat) : K := (n:K) * (D:K)⁻¹

theorem D0 : (0:K) < (D:K) := pos_natCast_of_pos _ (by decide)
theorem Di : (D:K) * (D:K)⁻¹ = 1 := Field.mul_inv_cancel (by have := D0 (K:=K); grind)
theorem Dp : (0:K) < (D:K)⁻¹ := by
  by_cases z : (0:K) < (D:K)⁻¹
  · exact z
  · have a := OrderedRing.mul_nonneg (Std.le_of_lt (D0 (K:=K))) (show 0 ≤ -(D:K)⁻¹ by grind)
    have := Di (K:=K); have := zero_lt_one (R:=K); grind
theorem cs {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : K) = (a:K) - (b:K) := by
  have : ((a - b + b : Nat) : K) = (a:K) := by rw [Nat.sub_add_cancel h]
  rw [Semiring.natCast_add] at this; grind
theorem cs' (a b : Nat) : (a:K) - (b:K) ≤ ((a - b : Nat) : K) := by
  have : a ≤ a - b + b := by omega
  have := natCast_le_natCast_of_le (R:=K) _ _ this
  rw [Semiring.natCast_add] at this; grind
theorem lec {a b : Nat} (h : a ≤ b) : (a:K) ≤ (b:K) := natCast_le_natCast_of_le _ _ h
theorem ln {n : Nat} : ((OfNat.ofNat n : Nat) : K) = OfNat.ofNat n := (Semiring.ofNat_eq_natCast n).symm

/-- 4 V en unidades enteras -/
theorem v4 (c : Celda) (b23 b24 t34 : Bool) (h : Fm c b23 b24 t34 ≤ Fp c b23 b24 t34) :
    4 * V (fun a b d => r K (en c.q0 a b d)) (fun a b d => r K (en c.l a b d)) (r K c.q1) (r K c.q2) (r K c.q3)
      false b23 b24 t34 = ((Fp c b23 b24 t34 - Fm c b23 b24 t34 : Nat) : K) * (D:K)⁻¹ := by
  rw [cs h]
  have e8 : ((8:Nat):K) = 8 := ln
  have e4 : ((4:Nat):K) = 4 := ln
  have e0 : ((0:Nat):K) = 0 := Semiring.natCast_zero
  cases b23 <;> cases b24 <;>
    simp [V, suma2, Fp, Fm, r, Semiring.natCast_add, Semiring.natCast_mul, e8, e4, e0] <;> grind
theorem v1 (c : Celda) (b23 b24 t34 : Bool) (q l : F3 K) :
    V q l (r K c.q1) (r K c.q2) (r K c.q3) true b23 b24 t34 = ((V1 c : Nat) : K) * (D:K)⁻¹ := by
  have e2 : ((2:Nat):K) = 2 := ln
  simp [V, V1, r, Semiring.natCast_add, Semiring.natCast_mul, e2]; grind
/-- 16 S en unidades enteras -/
theorem s16 (c : Celda) (b23 t34 : Bool) (h : Fm c b23 false t34 ≤ Fp c b23 false t34)
    (h' : Fm c b23 true t34 ≤ Fp c b23 true t34) :
    16 * S (fun a b d => r K (en c.q0 a b d)) (fun a b d => r K (en c.l a b d)) (r K c.q1) (r K c.q2) (r K c.q3)
      b23 t34 = ((Si c b23 t34 : Nat) : K) * ((D:K)⁻¹ * (D:K)⁻¹) := by
  have a := v4 (K:=K) c b23 false t34 h
  have b := v4 (K:=K) c b23 true t34 h'
  have e : ((32:Nat):K) = 32 := ln
  simp only [S, suma2, v1, Si, Semiring.natCast_add, Semiring.natCast_mul, e]
  grind

/-- En una celda aprobada, las cotas por sector dan el criterio sobre los toros 4x4x4x2 y 4x4x4x4. -/
theorem celda {c : Celda} (hc : ok c = true)
    {W11 W12 W22 W23 : Bool → Bool → Bool → F3 K} {W33 : F3 K}
    {Z1 Z2 : Bool → Bool → Bool → Bool → Bool → Bool → K} {Z4442 Z4444 : K}
    (T : Caja (fun a b d => r K (en c.q0 a b d)) (fun a b d => r K (en c.l a b d)) (r K c.q1) (r K c.q2) (r K c.q3)
      (r K c.z4) W11 W12 W22 W23 W33 Z1 Z2 Z4442) (hp : r K c.p ≤ Z4444) :
    Z4442 * Z4442 ≤ (1 + 1945/100000) * Z4444 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hc
  have s00 := s16 (K:=K) c false false h1 h2
  have s10 := s16 (K:=K) c true false h3 h4
  have s01 := s16 (K:=K) c false true h5 h6
  have s11 := s16 (K:=K) c true true h7 h8
  have di := Di (K:=K); have dp := Dp (K:=K); have d0 := D0 (K:=K)
  have e16 : ((16:Nat):K) = 16 := ln
  have e2 : ((2:Nat):K) = 2 := ln
  have e6 : ((6:Nat):K) = 6 := ln
  have ee := OrderedRing.mul_nonneg (Std.le_of_lt dp) (Std.le_of_lt dp)
  have H := Torsiones.cota T (A0 := (a0 c : K) * ((D:K)⁻¹*(D:K)⁻¹) / 32) (A1 := (a1 c : K) * ((D:K)⁻¹*(D:K)⁻¹) / 32)
    (As := (as c : K) * ((D:K)⁻¹*(D:K)⁻¹) / 32)
    (by simp only [a0, Semiring.natCast_add]; grind)
    (by
      have x := OrderedRing.mul_nonneg (show 0 ≤ ((a1 c : Nat):K) - ((Si c false false : Nat):K) + ((16*(D*c.z4) : Nat):K) by
        have := cs' (K:=K) (Si c false false) (16*(D*c.z4)); simp only [a1]; grind) ee
      simp only [Semiring.natCast_mul, e16] at x
      have y : (D:K) * (c.z4:K) * ((D:K)⁻¹*(D:K)⁻¹) = r K c.z4 := by simp only [r]; grind
      grind)
    (by
      have x := OrderedRing.mul_nonneg (show 0 ≤ ((as c : Nat):K) - ((2*Si c true false : Nat):K) by
        have := lec (K:=K) (show 2*Si c true false ≤ as c by simp only [as]; omega); grind) ee
      simp only [Semiring.natCast_mul, e2] at x; grind)
    (by
      have x := OrderedRing.mul_nonneg (show 0 ≤ ((as c : Nat):K) - ((2*Si c true true : Nat):K) by
        have := lec (K:=K) (show 2*Si c true true ≤ as c by simp only [as]; omega); grind) ee
      simp only [Semiring.natCast_mul, e2] at x; grind)
  have zp : 0 ≤ Z4442 := by
    have := T.l33; have n := T.n33; simp only [suma3, suma2] at this
    have := n false false false; have := n false false true; have := n false true false; have := n false true true
    have := n true false false; have := n true false true; have := n true true false; have := n true true true
    grind
  generalize hE : (D:K)⁻¹*(D:K)⁻¹ = E at *
  have H2 : Z4442 ≤ ((B c : Nat):K) * (E*E) / 1024 := by
    simp only [B, Semiring.natCast_add, Semiring.natCast_mul, e6]; grind
  have H3 := cuad zp H2
  -- la desigualdad entera
  have q := lec (K:=K) h9
  have f1 : ((100000:Nat):K) = 100000 := ln
  have f2 : ((101945:Nat):K) = 101945 := ln
  have f3 : ((1024:Nat):K) = 1024 := ln
  simp only [Semiring.natCast_mul, Semiring.natCast_pow, f1, f2, f3] at q
  have E0 : 0 ≤ (E*E)*(E*E) := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ee ee) (OrderedRing.mul_nonneg ee ee)
  have q2 := OrderedRing.mul_nonneg (show 0 ≤ (101945:K)*1024*1024*(D:K)^7*(c.p:K) - (B c:K)*(B c:K)*100000 by grind) E0
  have w : (D:K)^7 * ((E*E)*(E*E)) = (D:K)⁻¹ := by
    rw [← hE]
    have : (D:K)^7 * (((D:K)⁻¹*(D:K)⁻¹)*((D:K)⁻¹*(D:K)⁻¹)*(((D:K)⁻¹*(D:K)⁻¹)*((D:K)⁻¹*(D:K)⁻¹)))
        = ((D:K)*(D:K)⁻¹)^7 * (D:K)⁻¹ := by grind
    rw [this, di]; grind
  have w2 : (D:K)^7 * (c.p:K) * ((E*E)*(E*E)) = r K c.p := by simp only [r]; grind
  grind
end Cuenta
#print axioms Cuenta.todas
#print axioms Cuenta.celda
