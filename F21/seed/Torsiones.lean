import Init
/-! Semilla 4D, seccion 3: de las cotas por sector en cajas pequenas a Z(4,4,4,2).

Los planos van en el orden 12, 13, 14, 23, 24, 34 y cada torsion es un booleano.
Leida en la direccion i, Z[t] = suma sobre los flujos e de (-1)^(e·t_i) W_i(e; m), con W_i ≥ 0.
`Caja` recoge lo que se supone: esas lecturas, la submultiplicatividad al doblar y las cotas de
las secciones 4 y 5. Conclusion: `cota`, Z(4,4,4,2) ≤ A0^2 + A1^2 + 6 As^2. -/
namespace Torsiones
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

abbrev F3 (K : Type) := Bool → Bool → Bool → K
/-- signo (-1)^(a t) -/
def sg (a t : Bool) (x : K) : K := if a && t then -x else x
def suma2 (f : Bool → Bool → K) : K := f false false + f false true + f true false + f true true
def suma3 (f : F3 K) : K := suma2 (f false) + suma2 (f true)
/-- transformada: suma sobre e de (-1)^(e·t) W e -/
def tr (W : F3 K) (t1 t2 t3 : Bool) : K :=
  suma3 (fun a b c => sg a t1 (sg b t2 (sg c t3 (W a b c))))

/-- Inversion de Fourier en {0,1}^3 -/
theorem inversion (W : F3 K) (a b c : Bool) :
    8 * W a b c = suma3 (fun t1 t2 t3 => sg a t1 (sg b t2 (sg c t3 (tr W t1 t2 t3)))) := by
  cases a <;> cases b <;> cases c <;> simp [suma3, suma2, tr, sg] <;> grind

/-- **(C)** Cambio de direccion. `Wi` lee en i (planos ij, ik, il) y `Wj` en j (planos ij, jk, jl). -/
theorem cambio (Z : Bool → Bool → Bool → Bool → Bool → Bool → K)   -- ij ik il jk jl kl
    (Wi Wj : Bool → Bool → Bool → F3 K)                          -- primero las torsiones, luego e
    (hi : ∀ tij tik til tjk tjl tkl, Z tij tik til tjk tjl tkl = tr (Wi tjk tjl tkl) tij tik til)
    (hj : ∀ tij tik til tjk tjl tkl, Z tij tik til tjk tjl tkl = tr (Wj tik til tkl) tij tjk tjl)
    (sij sik sil tjk tjl tkl : Bool) :
    4 * Wi tjk tjl tkl sij sik sil =
      suma2 (fun tik til => sg sik tik (sg sil til
        (suma2 (fun sjk sjl => sg sjk tjk (sg sjl tjl (Wj tik til tkl sij sjk sjl)))))) := by
  have h := inversion (Wi tjk tjl tkl) sij sik sil
  simp only [← hi] at h
  simp only [hj] at h
  clear hi hj
  cases sij <;> cases sik <;> cases sil <;> cases tjk <;> cases tjl <;>
    simp [suma3, suma2, tr, sg] at h ⊢ <;> grind
theorem cuad {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have h1 := OrderedRing.mul_nonneg ha (show 0 ≤ b - a by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ b - a by grind)
  grind

/-- Lo que se supone. Los nombres de los planos van en cada campo. -/
structure Caja (q0 l : F3 K) (q1 q2 q3 z4 : K)
    (W11 : Bool → Bool → Bool → F3 K)   -- caja 4222, direccion 1: torsiones 23,24,34; flujos 12,13,14
    (W12 : Bool → Bool → Bool → F3 K)   -- caja 4222, direccion 2: torsiones 13,14,34; flujos 12,23,24
    (W22 : Bool → Bool → Bool → F3 K)   -- caja 4422, direccion 2: torsiones 13,14,34; flujos 12,23,24
    (W23 : Bool → Bool → Bool → F3 K)   -- caja 4422, direccion 3: torsiones 12,24,14; flujos 23,13,34
    (W33 : F3 K)                        -- caja 4442, direccion 3 sin torsion: flujos 23,13,34
    (Z1 Z2 : Bool → Bool → Bool → Bool → Bool → Bool → K) (Z4442 : K) : Prop where
  /-- la misma Z leida en dos direcciones, caja 4222 (12,13,14,23,24,34) -/
  l11 : ∀ a b c d e f, Z1 a b c d e f = tr (W11 d e f) a b c
  l12 : ∀ a b c d e f, Z1 a b c d e f = tr (W12 b c f) a d e
  /-- caja 4422 -/
  l22 : ∀ a b c d e f, Z2 a b c d e f = tr (W22 b c f) a d e
  l23 : ∀ a b c d e f, Z2 a b c d e f = tr (W23 a e c) d b f
  l33 : Z4442 = suma3 W33
  /-- trazas de operadores positivos -/
  n11 : ∀ a b c d e f, 0 ≤ W11 a b c d e f
  n12 : ∀ a b c d e f, 0 ≤ W12 a b c d e f
  n22 : ∀ a b c d e f, 0 ≤ W22 a b c d e f
  n23 : ∀ a b c d e f, 0 ≤ W23 a b c d e f
  n33 : ∀ d e f, 0 ≤ W33 d e f
  /-- (D): doblar un lado -/
  d2 : ∀ a b c d e f, W22 a b c d e f ≤ W12 a b c d e f * W12 a b c d e f
  d3 : ∀ d e f, W33 d e f ≤ W23 false false false d e f * W23 false false false d e f
  /-- los lados 1 y 2 de la caja 4422 son iguales -/
  sim : ∀ d e f, W23 false false false d e f = W23 false false false e d f
  /-- cotas de las secciones 4 y 5, ya elevadas al cuadrado -/
  c0 : ∀ m1 m2 m3, W11 m1 m2 m3 false false false ≤ q0 m1 m2 m3
  c1 : ∀ m1 m2 m3, W11 m1 m2 m3 true false false ≤ q1 ∧ W11 m1 m2 m3 false true false ≤ q1
        ∧ W11 m1 m2 m3 false false true ≤ q1
  c2 : ∀ m1 m2 m3, W11 m1 m2 m3 true true false ≤ q2 ∧ W11 m1 m2 m3 true false true ≤ q2
        ∧ W11 m1 m2 m3 false true true ≤ q2
  c3 : ∀ m1 m2 m3, W11 m1 m2 m3 true true true ≤ q3
  /-- cotas inferiores del sector neutro -/
  i0 : ∀ m1 m2 m3, l m1 m2 m3 ≤ W11 m1 m2 m3 false false false
  iz : ∀ t, z4 ≤ W22 t false true false false false

/-- la cota V del punto 2 -/
def V (q0 l : F3 K) (q1 q2 q3 : K) (b12 b23 b24 t34 : Bool) : K :=
  if b12 then q1 + 2*q2 + q3
  else suma2 (fun t23 t24 => if (b23 && t23) ^^ (b24 && t24) then - l t23 t24 t34 else q0 t23 t24 t34) / 4
        + 2*q1 + q2
/-- la suma S del punto 4 -/
def S (q0 l : F3 K) (q1 q2 q3 : K) (b23 t34 : Bool) : K :=
  suma2 (fun b12 b24 => V q0 l q1 q2 q3 b12 b23 b24 t34 * V q0 l q1 q2 q3 b12 b23 b24 t34)

variable {q0 l : F3 K} {q1 q2 q3 z4 : K} {W11 W12 W22 W23 : Bool → Bool → Bool → F3 K} {W33 : F3 K}
  {Z1 Z2 : Bool → Bool → Bool → Bool → Bool → Bool → K} {Z4442 : K}

/-- punto 2, flujo b12 = 0 -/
theorem punto2f (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (t13 t34 b23 b24 : Bool) :
    W12 t13 false t34 false b23 b24 ≤ V q0 l q1 q2 q3 false b23 b24 t34 := by
  have C := cambio (fun tij tik til tjk tjl tkl => Z1 tij tjk tjl tik til tkl) W12 W11
    (fun _ _ _ _ _ _ => T.l12 _ _ _ _ _ _) (fun _ _ _ _ _ _ => T.l11 _ _ _ _ _ _) false b23 b24 t13 false t34
  have p : ∀ a b, 0 ≤ q0 a b t34 - W11 a b t34 false false false := by intro a b; have := T.c0 a b t34; grind
  have m : ∀ a b, 0 ≤ W11 a b t34 false false false - l a b t34 := by intro a b; have := T.i0 a b t34; grind
  have x1 : ∀ a b, 0 ≤ q1 - W11 a b t34 false false true := by intro a b; have := (T.c1 a b t34).2.2; grind
  have x2 : ∀ a b, 0 ≤ q1 - W11 a b t34 false true false := by intro a b; have := (T.c1 a b t34).2.1; grind
  have x3 : ∀ a b, 0 ≤ q2 - W11 a b t34 false true true := by intro a b; have := (T.c2 a b t34).2.2; grind
  have n : ∀ a b c d, 0 ≤ W11 a b t34 false c d := fun a b c d => T.n11 a b t34 false c d
  have p1 := p false false; have p2 := p false true; have p3 := p true false; have p4 := p true true
  have m2 := m false true; have m3 := m true false; have m4 := m true true
  have a1 := x1 false false; have a2 := x1 false true; have a3 := x1 true false; have a4 := x1 true true
  have b1 := x2 false false; have b2 := x2 false true; have b3 := x2 true false; have b4 := x2 true true
  have c1 := x3 false false; have c2 := x3 false true; have c3 := x3 true false; have c4 := x3 true true
  have e1 := n false false false true; have e2 := n false true false true
  have e3 := n true false false true; have e4 := n true true false true
  have f1 := n false false true false; have f2 := n false true true false
  have f3 := n true false true false; have f4 := n true true true false
  have g1 := n false false true true; have g2 := n false true true true
  have g3 := n true false true true; have g4 := n true true true true
  clear T p m x1 x2 x3 n
  cases b23 <;> cases b24 <;> cases t13 <;> simp [suma2, sg] at C <;> simp [V, suma2] <;> grind
/-- punto 2, flujo b12 = 1 -/
theorem punto2t (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (t13 t34 b23 b24 : Bool) :
    W12 t13 false t34 true b23 b24 ≤ V q0 l q1 q2 q3 true b23 b24 t34 := by
  have C := cambio (fun tij tik til tjk tjl tkl => Z1 tij tjk tjl tik til tkl) W12 W11
    (fun _ _ _ _ _ _ => T.l12 _ _ _ _ _ _) (fun _ _ _ _ _ _ => T.l11 _ _ _ _ _ _) true b23 b24 t13 false t34
  have s : ∀ a b, W11 a b t34 true false false + W11 a b t34 true false true + W11 a b t34 true true false
      + W11 a b t34 true true true ≤ q1 + 2*q2 + q3 := by
    intro a b
    have h1 := (T.c1 a b t34).1; have h2 := (T.c2 a b t34).1; have h3 := (T.c2 a b t34).2.1; have h4 := T.c3 a b t34
    grind
  have n : ∀ a b c d, 0 ≤ W11 a b t34 true c d := fun a b c d => T.n11 a b t34 true c d
  -- cada suma interior esta entre -(q1+2q2+q3) y q1+2q2+q3
  have u : ∀ a b, suma2 (fun c d => sg c t13 (sg d false (W11 a b t34 true c d))) ≤ q1 + 2*q2 + q3 ∧
      -(q1 + 2*q2 + q3) ≤ suma2 (fun c d => sg c t13 (sg d false (W11 a b t34 true c d))) := by
    intro a b
    have h := s a b; have h1 := n a b false false; have h2 := n a b false true
    have h3 := n a b true false; have h4 := n a b true true
    clear C s n T
    cases t13 <;> simp [suma2, sg] <;> constructor <;> grind
  generalize hg : (fun a b => suma2 (fun c d => sg c t13 (sg d false (W11 a b t34 true c d)))) = G at *
  have e : ∀ a b, suma2 (fun c d => sg c t13 (sg d false (W11 a b t34 true c d))) = G a b := by intro a b; rw [← hg]
  simp only [e] at C u
  have ⟨a1, a2⟩ := u false false; have ⟨b1, b2⟩ := u false true
  have ⟨c1, c2⟩ := u true false; have ⟨d1, d2⟩ := u true true
  clear u s n T hg e
  cases b23 <;> cases b24 <;> simp [suma2, sg] at C <;> simp [V] <;> grind
theorem punto2 (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (t13 t34 b12 b23 b24 : Bool) :
    W12 t13 false t34 b12 b23 b24 ≤ V q0 l q1 q2 q3 b12 b23 b24 t34 := by
  cases b12
  · exact punto2f T t13 t34 b23 b24
  · exact punto2t T t13 t34 b23 b24

/-- punto 3 -/
theorem punto3 (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (t13 t34 b12 b23 b24 : Bool) :
    W22 t13 false t34 b12 b23 b24 ≤ V q0 l q1 q2 q3 b12 b23 b24 t34 * V q0 l q1 q2 q3 b12 b23 b24 t34 := by
  have a := T.d2 t13 false t34 b12 b23 b24
  have b := cuad (T.n12 t13 false t34 b12 b23 b24) (punto2 T t13 t34 b12 b23 b24)
  grind
/-- suma sobre b12, b24 -/
theorem punto3s (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (t13 t34 b23 : Bool) :
    suma2 (fun b12 b24 => W22 t13 false t34 b12 b23 b24) ≤ S q0 l q1 q2 q3 b23 t34 := by
  have a := punto3 T t13 t34 false b23 false; have b := punto3 T t13 t34 false b23 true
  have c := punto3 T t13 t34 true b23 false; have d := punto3 T t13 t34 true b23 true
  simp only [suma2, S]; grind
/-- cambio de direccion en la caja 4422, sin torsion en 12, 14 y 24 -/
theorem punto4c (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) (s23 s13 s34 : Bool) :
    4 * W23 false false false s23 s13 s34 =
      suma2 (fun t13 t34 => sg s13 t13 (sg s34 t34 (suma2 (fun b12 b24 => W22 t13 false t34 b12 s23 b24)))) := by
  have C := cambio (fun t23 t13 t34 t12 t24 t14 => Z2 t12 t13 t14 t23 t24 t34) W23
    (fun t13 t34 t14 s23 s12 s24 => W22 t13 t14 t34 s12 s23 s24)
    (fun _ _ _ _ _ _ => T.l23 _ _ _ _ _ _)
    (fun a b c d e f => by
      show Z2 d b f a e c = _
      rw [T.l22]; cases a <;> cases d <;> cases e <;> simp [tr, suma3, suma2, sg] <;> grind)
    s23 s13 s34 false false false
  rw [C]; simp [suma2, sg]

/-- puntos 4 y 5: **Z(4,4,4,2) ≤ A0^2 + A1^2 + 6 As^2** -/
theorem cota (T : Caja q0 l q1 q2 q3 z4 W11 W12 W22 W23 W33 Z1 Z2 Z4442) {A0 A1 As : K}
    (h0 : S q0 l q1 q2 q3 false false + S q0 l q1 q2 q3 false true ≤ 2 * A0)
    (h1 : S q0 l q1 q2 q3 false false - z4 ≤ 2 * A1)
    (h2 : S q0 l q1 q2 q3 true false ≤ As) (h3 : S q0 l q1 q2 q3 true true ≤ As) :
    Z4442 ≤ A0*A0 + A1*A1 + 6*(As*As) := by
  -- las sumas de W22 son no negativas; la neutra con torsion es al menos z4
  have p : ∀ t13 t34 b23, 0 ≤ suma2 (fun b12 b24 => W22 t13 false t34 b12 b23 b24) := by
    intro t13 t34 b23
    have a := T.n22 t13 false t34 false b23 false; have b := T.n22 t13 false t34 false b23 true
    have c := T.n22 t13 false t34 true b23 false; have d := T.n22 t13 false t34 true b23 true
    simp only [suma2]; grind
  have pz : ∀ t13, z4 ≤ suma2 (fun b12 b24 => W22 t13 false true b12 false b24) := by
    intro t13
    have a := T.iz t13; have b := T.n22 t13 false true false false true
    have c := T.n22 t13 false true true false false; have d := T.n22 t13 false true true false true
    simp only [suma2]; grind
  have w000 : W23 false false false false false false ≤ A0 := by
    have c := punto4c T false false false
    have a1 := punto3s T false false false; have a2 := punto3s T false true false
    have a3 := punto3s T true false false; have a4 := punto3s T true true false
    generalize hg : (fun t13 t34 => suma2 (fun b12 b24 => W22 t13 false t34 b12 false b24)) = G at *
    have g : ∀ t13 t34, suma2 (fun b12 b24 => W22 t13 false t34 b12 false b24) = G t13 t34 := by
      intro x y; rw [← hg]
    simp only [g] at *; simp [suma2, sg] at c; grind
  have w001 : W23 false false false false false true ≤ A1 := by
    have c := punto4c T false false true
    have a1 := punto3s T false false false; have a3 := punto3s T true false false
    have b1 := pz false; have b2 := pz true
    generalize hg : (fun t13 t34 => suma2 (fun b12 b24 => W22 t13 false t34 b12 false b24)) = G at *
    have g : ∀ t13 t34, suma2 (fun b12 b24 => W22 t13 false t34 b12 false b24) = G t13 t34 := by
      intro x y; rw [← hg]
    simp only [g] at *; simp [suma2, sg] at c; grind
  have w1 : ∀ s13 s34, W23 false false false true s13 s34 ≤ As := by
    intro s13 s34
    have c := punto4c T true s13 s34
    have a1 := punto3s T false false true; have a2 := punto3s T false true true
    have a3 := punto3s T true false true; have a4 := punto3s T true true true
    have b1 := p false false true; have b2 := p false true true
    have b3 := p true false true; have b4 := p true true true
    generalize hg : (fun t13 t34 => suma2 (fun b12 b24 => W22 t13 false t34 b12 true b24)) = G at *
    have g : ∀ t13 t34, suma2 (fun b12 b24 => W22 t13 false t34 b12 true b24) = G t13 t34 := by
      intro x y; rw [← hg]
    simp only [g] at *
    cases s13 <;> cases s34 <;> simp [suma2, sg] at c <;> grind
  have w2 : ∀ s34, W23 false false false false true s34 ≤ As := by
    intro s34; rw [T.sim]; exact w1 false s34
  have f : ∀ a b c B, W23 false false false a b c ≤ B → W33 a b c ≤ B*B := by
    intro a b c B h
    have x := T.d3 a b c; have y := cuad (T.n23 false false false a b c) h; grind
  have r := T.l33
  have r1 := f _ _ _ _ w000; have r2 := f _ _ _ _ w001
  have r3 := f _ _ _ _ (w1 false false); have r4 := f _ _ _ _ (w1 false true)
  have r5 := f _ _ _ _ (w1 true false); have r6 := f _ _ _ _ (w1 true true)
  have r7 := f _ _ _ _ (w2 false); have r8 := f _ _ _ _ (w2 true)
  simp only [suma3, suma2] at r
  grind
end Torsiones
#print axioms Torsiones.cota
