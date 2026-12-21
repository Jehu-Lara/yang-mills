import Init
/- Certificados algebraicos del control de R. Sin bibliotecas externas. -/
namespace Ciclos
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1200000
variable {K : Type} [CommRing K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem potencia : (8 : Nat)^15 * 2^8 < 99^8 := by decide +kernel

-- Los argumentos se aplican con E = exp(3*y/4).
theorem envolvente (y E : K) (hy : 0 ≤ y) (h0 : 1 ≤ E)
    (h1 : 24 ≤ 5*y → 36 ≤ E)
    (h2 : 76 ≤ 15*y → 2420*(20+(15*y-96))+22*(15*y-96)^2 ≤ 400*E) :
    1000*y^2-4800*y ≤ 87*(E-1) := by
  by_cases h : 5*y ≤ 24
  · have m := mul_le_mul_of_nonneg_right h hy
    grind
  have h' := h1 (by grind)
  by_cases k : 15*y ≤ 76
  · have m := mul_le_mul_of_nonneg_right k hy
    grind
  have hn := h2 (by grind)
  have hs := sq_nonneg (a := 2452*(15*y-96)-25140)
  grind

-- Defecto de Cauchy para los dos canales de SU(2).
theorem color (r u : K) (h : 4*r^2 < 1+3*u) (hr : 0 < r) :
    4*r^4 < r^2+3*(r^2*u) := by
  have m := mul_lt_mul_of_pos_left h (mul_pos hr hr)
  grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem gram (a b c z : K) (h : a*z=b) :
    a*(c-2*z*b+z^2*a) = a*c-b^2 := by
  grind

-- El término constante en el criterio de varianza.
theorem varianza (z hot m q : K) (hz : 0 < z) (hh : 2*hot ≤ 99*z)
    (he : 1000*q - 4800*m ≤ 87*(hot-z)) :
    2000*(q*z-m^2) ≤ 19959*z^2 := by
  have hs := sq_nonneg (a:=5*m-12*z)
  have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ z by grind)
  have h2 := mul_le_mul_of_nonneg_right he (show 0 ≤ z by grind)
  grind

theorem margen (z v err : K) (hz : 0 < z) (h : 2000*v ≤ 19959*z)
    (he : 50*err ≤ z) : v+err < 10*z := by grind


/-- Moments for the two neighbouring times, the central time,
    and two earlier auxiliary times. -/
structure Row (K : Type) where
  z : K
  w : K
  hot : K
  plus : K
  minus : K

def sample (l : K) (r : Row K) : Prop :=
  0 ≤ r.w ∧ 0 ≤ r.z ∧ 0 ≤ r.plus ∧ 0 ≤ r.minus ∧
  l*(r.w-r.z) ≤ 2*(r.hot-r.z) ∧
  ∃ y E : K, 0 ≤ y ∧ 1 ≤ E ∧
    (24 ≤ 5*y → 36 ≤ E) ∧
    (76 ≤ 15*y → 2420*(20+(15*y-96))+22*(15*y-96)^2 ≤ 400*E) ∧
    r.hot = r.w*E ∧
    250000*l^2*(r.plus+r.minus-2*r.z) ≤ 10001*r.w*(5*y-12)^2

def good (l : K) (r : Row K) : Prop :=
  0 ≤ r.z ∧ 0 ≤ r.plus ∧ 0 ≤ r.minus ∧
  l*(r.w-r.z) ≤ 2*(r.hot-r.z) ∧
  10000000*l^2*(r.plus+r.minus-2*r.z) ≤ 10001*(5673*r.w+87*r.hot)

theorem one (l : K) (r : Row K) (h : sample l r) : good l r := by
  obtain ⟨hw,hz,hp,hm,ha,y,E,hy,he,ht,hu,eq,hs⟩ := h
  have hh := mul_le_mul_of_nonneg_left (envolvente y E hy he ht hu) hw
  exact ⟨hz,hp,hm,ha, by grind⟩

def total : List (Row K) → Row K
  | [] => ⟨0,0,0,0,0⟩
  | r::rs => let s := total rs
             ⟨r.z+s.z,r.w+s.w,r.hot+s.hot,r.plus+s.plus,r.minus+s.minus⟩

theorem many (l : K) (rs : List (Row K)) (h : ∀ r ∈ rs, sample l r) :
    good l (total rs) := by
  induction rs with
  | nil => simp only [good, total]; grind
  | cons r rs ih =>
    have h1 := one l r (h r (by simp))
    have h2 := ih (by intro x hx; exact h x (by simp [hx]))
    simp only [good,total] at h1 h2 ⊢
    grind

theorem finish (l : K) (r : Row K) (hl : 100000 ≤ l)
    (h : good l r) (ha : 2*r.hot ≤ 99*r.z) :
    l^2*(r.plus*r.minus-r.z^2) ≤ 10*r.z^2 := by
  obtain ⟨hz,hp,hm,h1,h2⟩ := h
  have hw : 1000*r.w ≤ 1001*r.z := by
    by_cases h3 : r.w ≤ r.z
    · grind
    have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ r.w-r.z by grind)
    grind
  have h3 : 100*l^2*(r.plus+r.minus-2*r.z) ≤ 999*r.z := by grind
  have h4 : 10000000000 ≤ l^2 := by
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ l by grind)
    grind
  have h5 : 1000*(r.plus+r.minus) ≤ 2001*r.z := by
    by_cases h6 : r.plus+r.minus ≤ 2*r.z
    · grind
    have hh := mul_le_mul_of_nonneg_right h4 (show 0 ≤ r.plus+r.minus-2*r.z by grind)
    grind
  have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ r.plus+r.minus+2*r.z by grind)
  have h7 := mul_le_mul_of_nonneg_left h5 hz
  have h8 := mul_nonneg (sq_nonneg (a:=l)) (sq_nonneg (a:=r.plus-r.minus))
  have h9 := sq_nonneg (a:=r.z)
  grind

theorem finiteCurvature (l : K) (rs : List (Row K)) (hl : 100000 ≤ l)
    (hs : ∀ r ∈ rs, sample l r) (hhot : 2*(total rs).hot ≤ 99*(total rs).z) :
    l^2*((total rs).plus*(total rs).minus-(total rs).z^2) ≤ 10*(total rs).z^2 :=
  finish l _ hl (many l rs hs) hhot

#print axioms one
#print axioms many
#print axioms finish
#print axioms finiteCurvature

#print axioms potencia
#print axioms envolvente
#print axioms color
#print axioms gram
#print axioms varianza
#print axioms margen

/-- Only the ordinary real exponential's elementary properties are needed. -/
structure Expo (K : Type) [CommRing K] [LE K] where
  f : K → K
  zero : f 0 = 1
  pos : ∀ x, 0 ≤ f x
  add : ∀ x y, f (x+y) = f x * f y
  tan : ∀ x, 1+x ≤ f x

theorem bigger (e : Expo K) {x y : K} (h : x ≤ y) : e.f x ≤ e.f y := by
  have t := mul_le_mul_of_nonneg_left (e.tan (y-x)) (e.pos x)
  have j := mul_le_mul_of_nonneg_left h (e.pos x)
  have a := e.add x (y-x)
  rw [show x+(y-x)=y by grind] at a
  grind

theorem jump (e : Expo K) (x n : K) (hn : 0 ≤ n) (h : n ≤ 1000000000*e.f x) :
    n*n ≤ 1000000000000000000*e.f (x+x) := by
  have p := mul_le_mul_of_nonneg_left h hn
  have q := mul_le_mul_of_nonneg_left h (e.pos x)
  rw [e.add]
  grind

theorem anchor (e : Expo K) (d : K) (hd : 2560*d=3) :
    3317 ≤ 1000*e.f (1024*d) := by
  have a0 : 1001171875 ≤ 1000000000 * e.f (1*d) := by
    have := e.tan (1*d)
    grind
  have a1 : 1002345123 ≤ 1000000000 * e.f (2*d) := by
    have hs := jump e (1*d) 1001171875 (by grind) a0
    rw [show (1:K)*d+1*d=2*d by grind] at hs
    grind
  have a2 : 1004695745 ≤ 1000000000 * e.f (4*d) := by
    have hs := jump e (2*d) 1002345123 (by grind) a1
    rw [show (2:K)*d+2*d=4*d by grind] at hs
    grind
  have a3 : 1009413540 ≤ 1000000000 * e.f (8*d) := by
    have hs := jump e (4*d) 1004695745 (by grind) a2
    rw [show (4:K)*d+4*d=8*d by grind] at hs
    grind
  have a4 : 1018915694 ≤ 1000000000 * e.f (16*d) := by
    have hs := jump e (8*d) 1009413540 (by grind) a3
    rw [show (8:K)*d+8*d=16*d by grind] at hs
    grind
  have a5 : 1038189191 ≤ 1000000000 * e.f (32*d) := by
    have hs := jump e (16*d) 1018915694 (by grind) a4
    rw [show (16:K)*d+16*d=32*d by grind] at hs
    grind
  have a6 : 1077836796 ≤ 1000000000 * e.f (64*d) := by
    have hs := jump e (32*d) 1038189191 (by grind) a5
    rw [show (32:K)*d+32*d=64*d by grind] at hs
    grind
  have a7 : 1161732158 ≤ 1000000000 * e.f (128*d) := by
    have hs := jump e (64*d) 1077836796 (by grind) a6
    rw [show (64:K)*d+64*d=128*d by grind] at hs
    grind
  have a8 : 1349621606 ≤ 1000000000 * e.f (256*d) := by
    have hs := jump e (128*d) 1161732158 (by grind) a7
    rw [show (128:K)*d+128*d=256*d by grind] at hs
    grind
  have a9 : 1821478479 ≤ 1000000000 * e.f (512*d) := by
    have hs := jump e (256*d) 1349621606 (by grind) a8
    rw [show (256:K)*d+256*d=512*d by grind] at hs
    grind
  have a10 : 3317783849 ≤ 1000000000 * e.f (1024*d) := by
    have hs := jump e (512*d) 1821478479 (by grind) a9
    rw [show (512:K)*d+512*d=1024*d by grind] at hs
    grind
  grind

theorem anchor34 (e : Expo K) (d : K) (hd : 2560*d=3) :
    36 ≤ e.f (3072*d) ∧ 121 ≤ e.f (4096*d) := by
  have h := anchor e d hd
  have h2 : 11002 ≤ 1000*e.f (2048*d) := by
    rw [show (2048:K)*d=1024*d+1024*d by grind,e.add]
    have a := mul_le_mul_of_nonneg_left h (e.pos (1024*d))
    grind
  have a := mul_le_mul_of_nonneg_left h (e.pos (2048*d))
  have b := mul_le_mul_of_nonneg_left h2 (e.pos (2048*d))
  rw [show (3072:K)*d=1024*d+2048*d by grind,e.add,
      show (4096:K)*d=2048*d+2048*d by grind,e.add]
  grind

theorem high (e : Expo K) (d x y u : K) (hd : 2560*d=3)
    (hx : 4*x=3*y) (hu : 2*u=x-4096*d) (hb : 76 ≤ 15*y) :
    2420*(20+(15*y-96))+22*(15*y-96)^2 ≤ 400*e.f x := by
  have hh := (anchor34 e d hd).2
  have h := e.tan u
  have a := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+u by grind)
  have b := mul_le_mul_of_nonneg_left h (e.pos u)
  have c := mul_le_mul_of_nonneg_right hh (mul_nonneg (e.pos u) (e.pos u))
  have v := sq_nonneg (a:=u)
  have v1 := congrArg (fun t : K => t*t) (show 15*y-96 = 40*u by grind)
  rw [show x=4096*d+(u+u) by grind, e.add,e.add]
  grind

#print axioms anchor34
#print axioms high

theorem back (e : Expo K) (a : K) : e.f a-1 ≤ a*e.f a := by
  have h := e.add a (-a)
  rw [show a+ -a=0 by grind,e.zero] at h
  have t := mul_le_mul_of_nonneg_left (e.tan (-a)) (e.pos a)
  grind

theorem ch (e : Expo K) (a : K) (ha : 0 ≤ a) :
    e.f a + e.f (-a) - 2 ≤ e.f a * a^2 := by
  have h := e.add a (-a)
  rw [show a+ -a=0 by grind,e.zero] at h
  have t : 1-e.f (-a) ≤ a := by have := e.tan (-a); grind
  have j := bigger e (x:=-a) (y:=0) (by grind)
  rw [e.zero] at j
  have s := mul_le_mul_of_nonneg_left t (show 0 ≤ 1-e.f (-a) by grind)
  have ss := mul_le_mul_of_nonneg_right t ha
  have g := mul_le_mul_of_nonneg_left (show (1-e.f (-a))^2 ≤ a^2 by grind) (e.pos a)
  have aux := congrArg (fun b : K => b * e.f (-a)) h
  grind

theorem ch2 (e : Expo K) (t c : K) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    e.f (t-c) + e.f (c-t) - 2 ≤ e.f t * e.f c * (t-c)^2 := by
  rw [← e.add]
  by_cases b : c ≤ t
  · have h := ch e (t-c) (by grind)
    rw [show -(t-c)=c-t by grind] at h
    have g := mul_le_mul_of_nonneg_right (bigger e (x:=t-c) (y:=t+c) (by grind))
      (sq_nonneg (a:=t-c))
    grind
  · have h := ch e (c-t) (by grind)
    rw [show -(c-t)=t-c by grind] at h
    have g := mul_le_mul_of_nonneg_right (bigger e (x:=c-t) (y:=t+c) (by grind))
      (sq_nonneg (a:=c-t))
    grind

theorem smallc (e : Expo K) (l c : K) (hl : 100000 ≤ l) (hc : 5*l*c=12) (cp : 0 ≤ c) :
    10000*e.f c ≤ 10001 := by
  have a := mul_le_mul_of_nonneg_right hl cp
  have b := mul_le_mul_of_nonneg_right (show 100000*c ≤ 3 by grind) (e.pos c)
  have k := back e c
  grind

theorem low (e : Expo K) (l t x : K) (hl : 100000 ≤ l) (ht : 0 ≤ t)
    (hx : 4*x=3*(l*t)) : l*(e.f t-1) ≤ 2*(e.f t*e.f x-e.f t) := by
  have h := mul_le_mul_of_nonneg_left (back e t) (show 0 ≤ l by grind)
  have a := mul_le_mul_of_nonneg_left (e.tan x) (e.pos t)
  have b := mul_nonneg (mul_nonneg (show 0 ≤ l by grind) ht) (e.pos t)
  have eq := congrArg (fun r : K => r * e.f t) hx
  grind

def lifted (e : Expo K) (c t x z : K) : Row K :=
  ⟨z,z*e.f t,z*e.f t*e.f x,z*e.f (t-c),z*e.f (c-t)⟩

theorem moveBound (e : Expo K) (l t c z : K) (hl : 100000 ≤ l)
    (ht : 0 ≤ t) (hc : 5*l*c=12) (cp : 0 ≤ c) (hz : 0 ≤ z) :
    250000*l^2*(z*e.f (t-c)+z*e.f (c-t)-2*z) ≤ 10001*(z*e.f t)*(5*(l*t)-12)^2 := by
  have a := mul_le_mul_of_nonneg_left (ch2 e t c ht cp) (mul_nonneg hz (sq_nonneg (a:=l)))
  have b := mul_le_mul_of_nonneg_right (smallc e l c hl hc cp)
    (mul_nonneg (mul_nonneg hz (e.pos t)) (mul_nonneg (sq_nonneg (a:=l)) (sq_nonneg (a:=t-c))))
  have eq : 5*(l*t)-12=5*l*(t-c) := by grind
  rw [eq]
  grind

def mode (e : Expo K) (l c : K) (r : Row K) : Prop :=
  ∃ t x z u : K, 0 ≤ t ∧ 0 ≤ z ∧ 4*x=3*(l*t) ∧ 20*u=10*x-48 ∧ r=lifted e c t x z

theorem fromMode (e : Expo K) (l c d : K) (hl : 100000 ≤ l) (hc : 5*l*c=12)
    (cp : 0 ≤ c) (hd : 2560*d=3) (r : Row K) (hr : mode e l c r) : sample l r := by
  obtain ⟨t,x,z,u,ht,hz,hx,hu,rfl⟩ := hr
  have hy := mul_nonneg (show 0 ≤ l by grind) ht
  have h0 := e.tan x
  have h1 := (anchor34 e d hd).1
  have p := mul_le_mul_of_nonneg_left (low e l t x hl ht hx) hz
  refine ⟨mul_nonneg hz (e.pos t),hz,mul_nonneg hz (e.pos _),mul_nonneg hz (e.pos _),
    ?_,l*t,e.f x,hy,?_,?_,?_,rfl,moveBound e l t c z hl ht hc cp hz⟩
  · have m := mul_le_mul_of_nonneg_left (e.tan t) hz
    have n := mul_nonneg hz ht
    simp only [lifted]
    grind
  · grind
  · intro h
    have g := bigger e (x:=3072*d) (y:=x) (by grind)
    grind
  · exact high e d x (l*t) u hd hx (by grind)

theorem heatRatioToCurvature (e : Expo K) (l c d : K) (rs : List (Row K))
    (hl : 100000 ≤ l) (hc : 5*l*c=12) (cp : 0 ≤ c) (hd : 2560*d=3)
    (hm : ∀ r ∈ rs, mode e l c r) (ha : 2*(total rs).hot ≤ 99*(total rs).z) :
    l^2*((total rs).plus*(total rs).minus-(total rs).z^2) ≤ 10*(total rs).z^2 := by
  apply finiteCurvature l rs hl _ ha
  intro r hr
  exact fromMode e l c d hl hc cp hd r (hm r hr)

#print axioms heatRatioToCurvature

-- The two types of microscopic cycles, real quadratic forms.
def norm3 (a b c : K) := a^2+b^2+c^2

theorem graphA (a b c v w u : K) (ha : a^2 ≤ 1) (hb : b^2 ≤ 1) (hc : c^2 ≤ 1) :
    (a*v+b*w+c*u)^2+2*((1-a^2)*v^2+(1-b^2)*w^2+(1-c^2)*u^2) ≤ 3*norm3 v w u := by
  have pa := mul_le_mul_of_nonneg_right ha (sq_nonneg (a:=v))
  have pb := mul_le_mul_of_nonneg_right hb (sq_nonneg (a:=w))
  have pc := mul_le_mul_of_nonneg_right hc (sq_nonneg (a:=u))
  have x := sq_nonneg (a:=a*v-b*w)
  have y := sq_nonneg (a:=b*w-c*u)
  have z := sq_nonneg (a:=c*u-a*v)
  unfold norm3
  grind

theorem graphC (a b c v w u : K) :
    (a*v+b*w+c*u)^2 ≤ (norm3 a b c)*(norm3 v w u) := by
  have x := sq_nonneg (a:=a*w-b*v)
  have y := sq_nonneg (a:=b*u-c*w)
  have z := sq_nonneg (a:=c*v-a*u)
  unfold norm3
  grind

theorem signAverage (a b c : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    36-4*((3-(a+b+c))^2+a*(1-a)+b*(1-b)+c*(1-c))+4*(a+b+c)
       ≤ 24*(a+b+c) := by
  have x := mul_nonneg ha hb
  have y := mul_nonneg hb hc
  have z := mul_nonneg hc ha
  grind

-- At z=25/16 use I₀ terms 0..2 plus a geometric majorant from 3, and I₁ terms 0..2.
theorem besselAt : (5:Nat)*25*(12*1024^2+6*625*1024+625^2)*1024*36*24 >
    3*32*12*(24*36*1024^3+24*36*625*1024^2+24*9*625^2*1024+25*625^3) := by
  decide +kernel

theorem besselTail : (625:Nat)*25 ≤ 1024*4^2 := by decide +kernel

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem riccati (z f d : K) (hf : 8*f=5) (hd : d=z-2*z*f+f^2) :
    64*d=25-16*z := by
  have a := congrArg (fun r:K => r*z) hf
  have b := congrArg (fun r:K => r*f) hf
  grind

#print axioms graphA
#print axioms graphC
#print axioms signAverage
#print axioms besselAt
#print axioms besselTail
#print axioms riccati

-- List of (nonnegative energy, nonnegative original weight).
def laplace (e : Expo K) (s : K) : List (K × K) → K
  | [] => 0
  | (t,w)::xs => w*e.f (-(s*t)) + laplace e s xs

def atom (e : Expo K) (l q c : K) (tw : K × K) : Row K :=
  lifted e c tw.1 (3*q*l*tw.1) (tw.2*e.f (-(l*tw.1)))

omit [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem actualMoments (e : Expo K) (l q c : K) (hq : 4*q=1) (xs : List (K × K)) :
    let r := total (xs.map (atom e l q c))
    r.z=laplace e l xs ∧ r.hot=laplace e (q*l-1) xs ∧
    r.plus=e.f (-c)*laplace e (l-1) xs ∧ r.minus=e.f c*laplace e (l+1) xs := by
  induction xs with
  | nil => simp only [List.map,total,laplace]; grind
  | cons pair xs ih =>
    obtain ⟨t,w⟩ := pair
    have hq' := congrArg (fun a:K => a*l*t) hq
    have a : e.f (-(l*t))*e.f t*e.f (3*q*l*t)=e.f (-((q*l-1)*t)) := by
      rw [← e.add,← e.add]; congr 1; grind
    have b : e.f (-(l*t))*e.f (t-c)=e.f (-c)*e.f (-((l-1)*t)) := by
      rw [← e.add,← e.add]; congr 1; grind
    have h : e.f (-(l*t))*e.f (c-t)=e.f c*e.f (-((l+1)*t)) := by
      rw [← e.add,← e.add]; congr 1; grind
    have aa := congrArg (fun v:K => w*v) a
    have bb := congrArg (fun v:K => w*v) b
    have dd := congrArg (fun v:K => w*v) h
    simp only [List.map,total,atom,lifted,laplace] at ih ⊢
    grind

theorem heatWilson (e : Expo K) (l q c d : K) (xs : List (K × K))
    (hl : 100000 ≤ l) (hq : 4*q=1) (hc : 5*l*c=12) (cp : 0 ≤ c) (hd : 2560*d=3)
    (hx : ∀ a ∈ xs, 0 ≤ a.1 ∧ 0 ≤ a.2)
    (h : 2*laplace e (q*l-1) xs ≤ 99*laplace e l xs) :
    l^2*(laplace e (l-1) xs * laplace e (l+1) xs - (laplace e l xs)^2)
      ≤ 10*(laplace e l xs)^2 := by
  have hm : ∀ r ∈ xs.map (atom e l q c), mode e l c r := by
    intro r hr
    obtain ⟨⟨t,w⟩,htw,rfl⟩ := List.mem_map.mp hr
    have hw := hx (t,w) htw
    have g : ∀ a:K, 4*q*a=a := by intro a; rw [hq]; grind
    refine ⟨t,3*q*l*t,w*e.f (-(l*t)),2*q*(3*q*l*t-4096*d),hw.1,
      mul_nonneg hw.2 (e.pos _),?_,?_,rfl⟩
    · have h1 := g (l*t); grind
    · have h2 := g (3*q*l*t-4096*d); grind
  obtain ⟨a,b,f,g⟩ := actualMoments e l q c hq xs
  have H := heatRatioToCurvature e l c d _ hl hc cp hd hm (by rw [a,b]; exact h)
  rw [a,f,g] at H
  have hc' := e.add (-c) c
  rw [show -c+c=0 by grind,e.zero] at hc'
  have eq : e.f (-c)*laplace e (l-1) xs*(e.f c*laplace e (l+1) xs) =
            laplace e (l-1) xs*laplace e (l+1) xs := by
    have h1 := congrArg (fun v:K => v * laplace e (l-1) xs * laplace e (l+1) xs) hc'
    grind
  rw [eq] at H
  exact H

#print axioms heatWilson

-- En el centro de una traza simétrica un par de niveles ya es suficiente.
theorem twoLevels (a b l p : K) (h : 4*p < l^2*(a-b)^2) :
    4*p < l^2*((a+b)^2-4*a*b) := by grind

-- Una varianza de energías no negativa con media centrada.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem pairGram (u v a b : K) :
    (u+v)*(u*a^2+v*b^2)-(u*a+v*b)^2 = u*v*(a-b)^2 := by grind

#print axioms twoLevels
#print axioms pairGram

-- Termino de movimiento a masa fija. Las integrales y derivadas se justifican aparte.
theorem kineticCS (q r : K) :
    (5*q*(1-q)+4*r*(1-r))^2 ≤
    (5+5*q^2+4*r^2)*(5*(1-q)^2+4*(1-r)^2) := by
  have p := sq_nonneg (a:=1-q)
  have t := sq_nonneg (a:=1-r)
  have s := sq_nonneg (a:=q-r)
  grind

theorem eight (EV ES EV2 EVS ES2 D : K)
    (mean : EV=1+ES) (second : EV2=2*EV+EVS)
    (partialEq : EVS=ES+ES2+7-ES-D) (bl : ES2-ES^2 ≤ D) :
    EV2-EV^2 ≤ 8 := by
  rw [mean] at second ⊢
  grind

theorem unitSlope (x y a b : K)
    (h : x ≤ y) (up : a ≤ b) (down : b-y ≤ a-x) :
    (b-a)^2 ≤ (y-x)^2 := by
  have p := mul_le_mul_of_nonneg_left (show b-a ≤ y-x by grind) (show 0 ≤ b-a by grind)
  have t := mul_le_mul_of_nonneg_right (show b-a ≤ y-x by grind) (show 0 ≤ y-x by grind)
  grind

theorem twelve (kin mass centers : K)
    (h : kin ≤ 8) (h1 : centers ≤ mass) (h2 : mass < 4) :
    kin + centers < 12 := by grind
#print axioms kineticCS
#print axioms eight
#print axioms unitSlope
#print axioms twelve

-- Comparaciones mediante momentos euclídeos de m².
theorem fourthMajorant (x : K) (h : 0 ≤ x) :
    8*(x-1)^2 ≤ (x^2-1)^2*(8-11*x^2+5*x^4) := by
  have v := sq_nonneg (a:=x)
  have j := mul_nonneg h v
  have pos : 0 ≤ 5*x^3+20*x^2+29*x+16 := by grind
  have aux := mul_nonneg (mul_nonneg h (sq_nonneg (a:=(x-1)^2))) pos
  grind

theorem momentsLC (m a b c : K)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (h0 : 0 ≤ a) (h1 : 0 ≤ m)
    (cs1 : a^2 ≤ m*b) (cs2 : b^2 ≤ a*c) :
    a^3 ≤ m^2*c := by
  by_cases hz : a ≤ 0
  · have ha : a=0 := by grind
    have pos := mul_nonneg (sq_nonneg (a:=m)) hc
    rw [ha]; grind
  · have s1 := mul_le_mul_of_nonneg_right cs1 (sq_nonneg (a:=a))
    have s2 := mul_le_mul_of_nonneg_right cs1 (mul_nonneg h1 hb)
    have s3 := mul_le_mul_of_nonneg_left cs2 (sq_nonneg (a:=m))
    have h4 : a*a^3 ≤ a*(m^2*c) := by grind
    by_cases he : a^3 ≤ m^2*c
    · exact he
    · have hh := mul_lt_mul_of_pos_left (show m^2*c < a^3 by grind) (show 0 < a by grind)
      grind

#print axioms fourthMajorant
#print axioms momentsLC

-- Truncated positive moment functional, for arbitrary laws on [0,∞) with 8 moments.
structure Moments (K : Type) [CommRing K] [LE K] where
  m1 : K
  m2 : K
  m4 : K
  m6 : K
  m8 : K
  pos : ∀ a b c d e : K,
    (∀ x, 0 ≤ x → 0 ≤ a*x+b*x^2+c*x^4+d*x^6+e*x^8) →
    0 ≤ a*m1+b*m2+c*m4+d*m6+e*m8

theorem averagedMajorant (P : Moments K) (norm : P.m2=1) :
    8*(1-P.m1^2) ≤ -19+35*P.m4-21*P.m6+5*P.m8 := by
  have h := P.pos 16 (-35) 35 (-21) 5 (by
    intro x hx
    have := fourthMajorant x hx
    grind)
  have hh := sq_nonneg (a:=P.m1-1)
  grind

theorem curvatureFromMoments (P : Moments K) (norm : P.m2=1)
    (scale cost : K) (sc : 0 ≤ scale)
    (budget : scale*(-19+35*P.m4-21*P.m6+5*P.m8) < 32)
    (movement : cost ≤ 8+scale*(1-P.m1^2)) :
    cost < 12 := by
  have h := mul_le_mul_of_nonneg_left (averagedMajorant P norm) sc
  grind

#print axioms averagedMajorant
#print axioms curvatureFromMoments

theorem slopeGain (x y a b : K) (up : a ≤ b) (down : b-y ≤ a-x) :
    (b-a)^2 + ((b-y)-(a-x))^2 ≤ (y-x)^2 := by
  have h := mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ (a-x)-(b-y) by grind)
  grind

theorem wrongMass (a b r v w : K) (ha : a ≤ 9) (hb : 32 ≤ b)
    (ratio : 128*r ≤ 1) (between : (b-a)^2 ≤ 4*v) (prior : w ≤ 961*r) :
    8+w < v := by
  have h := sq_nonneg (a:=b-a-23)
  grind

#print axioms slopeGain
#print axioms wrongMass

-- x = t m, y = t E, u and w are their means.  No assumption on the lower edge.
theorem tangentFraction (x z r : K) (hz : 0 < z) (hr : r*z = x^2)
    (b : K) : 2*b*x-b^2*z ≤ r := by
  by_cases h : 2*b*x-b^2*z ≤ r
  · exact h
  · have hl := mul_lt_mul_of_pos_right (show r < 2*b*x-b^2*z by grind) hz
    have hh := sq_nonneg (a:=x-b*z)
    grind

theorem meanBarrier (u w d f : K)
    (hz : 0 ≤ u) (hu : 2*u ≤ 13)
    (center : w+d+f=8+u)
    (first : 40*u-u*w-u^2-13 ≤ 80*d)
    (second : 52*u-2*u*w-13 ≤ 169*f) :
    20*w < 239 := by
  have q := mul_nonneg hz (show 0 ≤ 13-2*u by grind)
  by_cases h : 20*w < 239
  · exact h
  · have p := mul_nonneg (show 0 ≤ 13-2*u by grind) (show 0 ≤ 20*w-239 by grind)
    grind
#print axioms tangentFraction
#print axioms meanBarrier

end Ciclos
