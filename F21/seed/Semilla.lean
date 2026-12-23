import Brecha
import Cuenta
/-! # Semilla 4D: union de las piezas

`semilla` parte de tres cosas que Lean NO comprueba aqui y que estan en SEMILLA_4D.md:
* `Toros`: las funciones de particion son positivas, no dependen del orden de los lados y son
  sumas de potencias de los autovalores de la matriz de transferencia (teorema espectral);
* `Caja`: lecturas con torsion en 4x2x2x2 y 4x4x2x2, (D), y las cotas numericas por sector
  de las secciones 4 y 5 en la celda c;
* `hz`: la cota inferior Z(4^4) ≥ (1+64u^6)^16 (1+768u^6)^4 y el valor de u en la celda.
Conclusion: en toda rebanada cubica de lado 4*2^k, lam1^2 ≤ 0.783 lam0^2. -/
namespace Semilla
open Lean.Grind
open Lean.Grind.OrderedRing
open Torsiones Celdas Cuenta
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem prod2 {a b c d : K} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a*c ≤ b*d := by
  have h1 := OrderedRing.mul_nonneg (show 0 ≤ b - a by grind) hc
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ d - c by grind)
  grind
theorem pn {a : K} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a^n := by
  induction n with
  | zero => have := zero_lt_one (R:=K); grind
  | succ n ih => have := OrderedRing.mul_nonneg ih ha; grind
theorem pm {a b : K} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => grind
  | succ n ih => have := prod2 (pn ha n) ih ha h; grind

theorem mulpow (a b : K) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => grind
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; grind
theorem ppos {a : K} (ha : 0 < a) (n : Nat) : 0 < a^n := by
  induction n with
  | zero => have := zero_lt_one (R:=K); grind
  | succ n ih => have := OrderedRing.mul_pos ih ha; rw [Semiring.pow_succ]; exact this

/-- la cota inferior de Z(4^4) en unidades enteras -/
theorem baja {c : Celda} (hc : ok c = true) {u : K} (hu : r K c.u ≤ u) :
    r K c.p ≤ (((1+64*u^6)^2)^2)^2 * (((1+64*u^6)^2)^2)^2 * ((1+768*u^6)^2)^2 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h := lec (K:=K) hc.2
  have di := Di (K:=K); have dp := Std.le_of_lt (Dp (K:=K))
  have n0 : 0 ≤ (c.u:K) := natCast_nonneg
  have z0 : 0 ≤ r K c.u := OrderedRing.mul_nonneg n0 dp
  have Dz := D0 (K:=K)
  have o := zero_lt_one (R:=K)
  have p6 := pm z0 hu 6
  have p0 := pn z0 6
  have x1 := pm (show 0 ≤ 1+64*(r K c.u)^6 by grind) (show 1+64*(r K c.u)^6 ≤ 1+64*u^6 by grind) 16
  have y1 := pm (show 0 ≤ 1+768*(r K c.u)^6 by grind) (show 1+768*(r K c.u)^6 ≤ 1+768*u^6 by grind) 4
  have w1 := prod2 (pn (show 0 ≤ 1+64*(r K c.u)^6 by grind) 16) x1 (pn (show 0 ≤ 1+768*(r K c.u)^6 by grind) 4) y1
  have e64 : ((64:Nat):K) = 64 := ln
  have e768 : ((768:Nat):K) = 768 := ln
  simp only [cuad4, Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_add, e64, e768] at h
  have d6 : (D:K)^6 * ((D:K)⁻¹)^6 = 1 := by
    have : (D:K)^6 * ((D:K)⁻¹)^6 = ((D:K)*(D:K)⁻¹)^6 := by grind
    rw [this, di]; grind
  have a : (D:K)^6 * (1+64*(r K c.u)^6) = (D:K)^6+64*(c.u:K)^6 := by simp only [r]; grind
  have b : (D:K)^6 * (1+768*(r K c.u)^6) = (D:K)^6+768*(c.u:K)^6 := by simp only [r]; grind
  have l : (D:K)^120 * r K c.p = (c.p:K) * (D:K)^119 := by
    simp only [r]
    rw [show (D:K)^120 = (D:K)^119*(D:K) from Semiring.pow_succ _ _]
    generalize (D:K)^119 = x; grind
  rw [← a, ← b, ← l] at h
  generalize 1+64*(r K c.u)^6 = A at *
  generalize 1+768*(r K c.u)^6 = G at *
  generalize 1+64*u^6 = A' at *
  generalize 1+768*u^6 = G' at *
  have R1 : ((((D:K)^6*A)^2)^2)^2 * ((((D:K)^6*A)^2)^2)^2 * (((D:K)^6*G)^2)^2 = (D:K)^120 * (A^16*G^4) := by
    have q : ∀ x : K, ((x^2)^2)^2*((x^2)^2)^2 = x^16 := by intro x; grind
    have q' : ∀ x : K, (x^2)^2 = x^4 := by intro x; grind
    rw [q, q', mulpow, mulpow]; grind
  rw [R1] at h
  have R2 : ((A'^2)^2)^2*((A'^2)^2)^2*(G'^2)^2 = A'^16*G'^4 := by grind
  rw [R2]
  have pos : 0 < (D:K)^120 := ppos Dz 120
  have t : r K c.p ≤ A^16*G^4 := by
    by_cases z : r K c.p ≤ A^16*G^4
    · exact z
    · have := OrderedRing.mul_pos pos (show 0 < r K c.p - A^16*G^4 by grind)
      grind
  grind

/-- **Teorema.** Si en una celda valen las cotas por sector, la brecha es uniforme en el volumen. -/
theorem semilla {c : Celda} (hm : c ∈ celdas)
    {W11 W12 W22 W23 : Bool → Bool → Bool → F3 K} {W33 : F3 K}
    {Z1 Z2 : Bool → Bool → Bool → Bool → Bool → Bool → K}
    {Z : Nat → Nat → Nat → Nat → K} {lam : Nat → Nat → Nat → Nat → K} (To : Brecha.Toros Z lam)
    (T : Caja (fun a b d => r K (en c.q0 a b d)) (fun a b d => r K (en c.l a b d)) (r K c.q1) (r K c.q2) (r K c.q3)
      (r K c.z4) W11 W12 W22 W23 W33 Z1 Z2 (Z 1 1 1 0))
    {u : K} (hu : r K c.u ≤ u)
    (hz : (((1+64*u^6)^2)^2)^2 * (((1+64*u^6)^2)^2)^2 * ((1+768*u^6)^2)^2 ≤ Z 1 1 1 1) (k : Nat) :
    0 < lam (k+1) (k+1) (k+1) 0 ∧
    lam (k+1) (k+1) (k+1) 1 * lam (k+1) (k+1) (k+1) 1
      ≤ (783/1000) * (lam (k+1) (k+1) (k+1) 0 * lam (k+1) (k+1) (k+1) 0) := by
  have al : celdas.all ok = true := by have := todas; simp only [Bool.and_eq_true] at this; exact this.2
  have hc : ok c = true := List.all_eq_true.mp al c hm
  have s := celda hc T (Std.le_trans (baja (K:=K) hc hu) hz)
  rw [To.s14 1 1 1 0] at s
  exact Brecha.brecha To s k
end Semilla
#print axioms Semilla.semilla
