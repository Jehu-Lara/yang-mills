import Init
namespace Presupuesto
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1800000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Un funcional de momentos de la cola en [0,1].
structure Resto (K : Type) [CommRing K] [LE K] where
  peso : K
  a : K
  b : K
  c : K
  pos : ∀ i j k l : K, (∀ z : K, 0 ≤ z → z ≤ 1 →
    0 ≤ i+j*z+k*z^2+l*z^3) → 0 ≤ i*peso+j*a+k*b+l*c

theorem cubo (z : K) (hz : z ≤ 1) : 27*z*(1-z)^2 ≤ 4 := by
  have h := mul_nonneg (sq_nonneg (a:=1-3*z)) (show 0 ≤ 4-3*z by grind)
  grind

theorem momentos (R : Resto K) (w : K) (hw : 0 ≤ w) (h : R.peso ≤ w) :
    27*((w+R.a)*(w+R.c)) ≤ 31*(w+R.b)^2 := by
  have g := R.pos 4 (-27) 54 (-27) (by
    intro z _ h1
    have := cubo z h1
    grind)
  have a := R.pos 0 0 1 (-1) (by
    intro z _ hz
    have := mul_le_mul_of_nonneg_right hz (sq_nonneg (a:=z))
    grind)
  have b := R.pos 0 0 0 1 (by
    intro z hz _
    have := mul_nonneg hz (sq_nonneg (a:=z))
    grind)
  have d := mul_le_mul_of_nonneg_right
    (show 27*(R.a-2*R.b+R.c) ≤ 4*(w+R.b) by grind)
    (show 0 ≤ w+R.c by grind)
  have t := mul_le_mul_of_nonneg_left
    (show w+R.c ≤ w+R.b by grind) (show 0 ≤ w+R.b by grind)
  have u := sq_nonneg (a:=R.b-R.c)
  grind

theorem transporte (R : Resto K) (w A B C : K)
    (hw : 0 ≤ w) (h : R.peso ≤ w) (base : B^2 ≤ A*C) :
    16*((w+R.a)*(w+R.c))*B^2 ≤ 21*(w+R.b)^2*(A*C) := by
  have u := mul_le_mul_of_nonneg_right (momentos R w hw h) (sq_nonneg (a:=B))
  have v := mul_le_mul_of_nonneg_left base (sq_nonneg (a:=w+R.b))
  have t := mul_nonneg (sq_nonneg (a:=w+R.b)) (sq_nonneg (a:=B))
  grind

theorem filtro (resto borde factor final : K)
    (h : resto ≤ borde) (hf : 0 ≤ factor) (he : final ≤ resto*factor) :
    final ≤ borde*factor := by
  have := mul_le_mul_of_nonneg_right h hf
  grind

-- Vector de coeficientes (0,1,1) antes de la media temporal.
theorem fraccion (peso total : K) (h : 3*peso=4) (g : total=2) :
    total < 2*peso := by grind

-- Estabilidad si peso >= 4/3 - 1/8 y total <= 2+1/8.
theorem estable (peso total : K) (h : 29 ≤ 24*peso) (g : 8*total ≤ 17) :
    total-peso ≤ peso := by grind

-- El cociente de los dos niveles para z = 1/6 es 196/121.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem cruce (z : K) (h : 6*z=1) :
    121*(1+8*z)*(1+8*z^3) = 196*(1+8*z^2)^2 := by
  have a := congrArg (fun y => y*z) h
  have b := congrArg (fun y => y*z^2) h
  have c := congrArg (fun y => y*z^3) h
  dsimp at a b c
  grind

theorem testigo (inicio fin : K) (h : 16*inicio ≤ 17)
    (g : 196*31^2 ≤ 121*33^2*fin) : 21*inicio < 16*fin := by grind

-- Cancelación de un cambio afín de logaritmos y del término de vacío.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem cancelar (x y z a b m : K) :
  (x+a+b-m)-2*(y+a+2*b-m)+(z+a+3*b-m)=x-2*y+z := by grind

-- Proyección tangente sobre la esfera del enlace unitario.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem tangente (aa ax xx : K) (hx : xx=1) :
    aa-2*ax*ax+ax^2*xx = aa-ax^2 := by rw [hx]; grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem canales (p q u v : K) (tr : u+v=2*p*q) :
    2*(u-p*q)=u-v := by grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem casimir (p adj : K) (h : adj=4*p^2-1) :
    4*(1-p^2)=3-adj := by grind

-- Las dos integraciones por partes para el observable combinado normalizado.
theorem fuerza (b K1 G H : K) (hb : 0 < b)
    (eigen : b*G = 0) (partes : 12*K1 = G+b*H) :
    12*K1=b*H := by
  have hg : G=0 := by
    by_cases h : G=0
    · exact h
    by_cases hp : 0 < G
    · have := mul_pos hb hp
      grind
    have := mul_pos hb (show 0 < -G by grind)
    grind
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem telescopio (a b c : K) :
    2*a-3*b+c = (c-2*b)-(b-2*a) := by grind

-- Recurrencia de las diferencias logarítmicas en escalas diádicas.
theorem retroceso (u v c : K) (h : 2*u-v ≤ c) (hv : v ≤ c) :
    u ≤ c := by grind

#print axioms cubo
#print axioms momentos
#print axioms transporte
#print axioms filtro
#print axioms fraccion
#print axioms estable
#print axioms cruce
#print axioms testigo
#print axioms cancelar
#print axioms tangente
#print axioms canales
#print axioms casimir
#print axioms fuerza
#print axioms telescopio
#print axioms retroceso
end Presupuesto

namespace Hamilton
open Lean.Grind
open Lean.Grind.OrderedRing
open Presupuesto
set_option maxHeartbeats 2000000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- El doblete o el escalar pueden estar en el borde.
theorem umbral (R : Resto K) (w : K) (hw : 0 ≤ w) (h : 13*R.peso ≤ 27*w) :
    13*((w+R.a)*(w+R.c)) ≤ 17*(w+R.b)^2 := by
  have g := R.pos 4 (-27) 54 (-27) (by
    intro z _ h1
    have := cubo z h1
    grind)
  have a := R.pos 0 0 1 (-1) (by
    intro z _ hz
    have := mul_le_mul_of_nonneg_right hz (sq_nonneg (a:=z))
    grind)
  have b := R.pos 0 0 0 1 (by
    intro z hz _
    have := mul_nonneg hz (sq_nonneg (a:=z))
    grind)
  have d := mul_le_mul_of_nonneg_right
    (show 13*(R.a-2*R.b+R.c) ≤ 4*(w+R.b) by grind)
    (show 0 ≤ w+R.c by grind)
  have t := mul_le_mul_of_nonneg_left
    (show w+R.c ≤ w+R.b by grind) (show 0 ≤ w+R.b by grind)
  have u := sq_nonneg (a:=R.b-R.c)
  grind

theorem presupuesto (R : Resto K) (w A B C : K)
    (hw : 0 ≤ w) (h : 13*R.peso ≤ 27*w) (base : B^2 ≤ A*C) :
    16*((w+R.a)*(w+R.c))*B^2 ≤ 21*(w+R.b)^2*(A*C) := by
  have u := mul_le_mul_of_nonneg_right (umbral R w hw h) (sq_nonneg (a:=B))
  have v := mul_le_mul_of_nonneg_left base (sq_nonneg (a:=w+R.b))
  have t := mul_nonneg (sq_nonneg (a:=w+R.b)) (sq_nonneg (a:=B))
  grind

theorem margen (b w : K) (hb : 300*b ≤ 603) (hw : 197 ≤ 300*w) :
    13*(b-w) ≤ 27*w := by grind

theorem paso (w r s f : K) (h : 13*r ≤ 27*w) (h1 : 0 ≤ f) (h2 : s ≤ f*r) :
    13*s ≤ 27*(f*w) := by
  have := mul_le_mul_of_nonneg_left h h1
  grind

theorem fijo (k x : K) (h0 : 0 ≤ k) (h1 : 4096*k ≤ 1)
    (h2 : 0 ≤ x) (h3 : x ≤ 8*k) : 4*k+8*x^2 ≤ 8*k := by
  have a := mul_le_mul_of_nonneg_left h3 h2
  have b := mul_le_mul_of_nonneg_left h3 h0
  have c := mul_le_mul_of_nonneg_left h1 h0
  grind

theorem contraccion (k x : K) (h : 4096*k ≤ 1) (p : x ≤ 8*k) :
    16*x ≤ 1 ∧ 12*8*x < 1 := by grind

theorem aislado (E r : K) (h : 15 ≤ 2*E) (q : 2*E-13 ≤ 2*r) :
    E ≤ 12*r := by grind

-- Para D=Q(t/2)Q(3t/2)/Q(t)^2 y la base D0>=1.
theorem holgura (d d0 : K) (h : 13*d ≤ 17) (g : 1 ≤ d0) :
    16*d < 21*d0 := by grind

#print axioms umbral
#print axioms presupuesto
#print axioms margen
#print axioms paso
#print axioms fijo
#print axioms contraccion
#print axioms aislado
#print axioms holgura
end Hamilton

namespace Cotas
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1700000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem dosNiveles (z : K) :
    8*(1+8*z)*(1+8*z^3) ≤ 13*(1+8*z^2)^2 := by
  have a := sq_nonneg (a:=40*z^2-4*z)
  have b := sq_nonneg (a:=32*z-5)
  grind

-- Control de la resta en la barrera de tiempo logarítmico.
theorem barrera (u iz de e t : K) (h : 2*u ≤ iz+de)
    (h1 : 2*iz-e*t ≤ 2*(u-e*t)) (h2 : 2*de-3*e*t < 2*(u-e*t)) :
    False := by grind

-- Ganancia al usar dos sectores, independientemente del que esté más bajo.
theorem pesos (p q total : K) (hp : 197 ≤ 300*p) (hq : 197 ≤ 300*q)
    (ht : 300*total ≤ 603) (x : K) (hx : x=p ∨ x=q ∨ x=p+q) :
    13*(total-x) ≤ 27*x := by
  apply Hamilton.margen _ _ ht
  grind

#print axioms dosNiveles
#print axioms barrera
#print axioms pesos
end Cotas

namespace Enlace
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 2600000
variable {K : Type} [CommRing K]

-- Dos vectores imaginarios de cuaterniones, sin asumir una elección de base.
theorem traza (x y a b c d f g : K) :
    (x*y+a*d+b*f+c*g) - (x*y-a*d-b*f-c*g) =
    2*(a*d+b*f+c*g) := by grind

-- Se aplica en cada una de las tres direcciones tangentes.
theorem seis (a b c d f g : K) :
    (a+b+c+d+f+g)^2 =
    a^2+b^2+c^2+d^2+f^2+g^2+
    2*(a*b+a*c+a*d+a*f+a*g+b*c+b*d+b*f+b*g+c*d+c*f+c*g+d*f+d*g+f*g) := by grind

theorem diagonal (x a b c : K) (h : x^2+a^2+b^2+c^2=1) :
    4*(a^2+b^2+c^2)=3-(4*x^2-1) := by grind

-- Reunir las tres inserciones tras las identidades de Haar.
theorem dist3 (a b c d : K) :
    a*(b-2*c+d) = a*b-2*(a*c)+a*d := by grind

theorem combinar (b S1 S2 S3 H1 H2 H3 : K)
    (h1 : 12*b*S1=24+b^2*H1)
    (h2 : 12*b*S2=24+b^2*H2)
    (h3 : 12*b*S3=24+b^2*H3) :
    12*b*(S1-2*S2+S3)=b^2*(H1-2*H2+H3) := by
  rw [dist3,h1,h2,h3,dist3 (b^2)]
  clear h1 h2 h3
  grind

#print axioms traza
#print axioms seis
#print axioms diagonal
#print axioms combinar
end Enlace
