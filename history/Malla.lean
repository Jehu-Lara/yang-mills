import Init
namespace Malla
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 1400000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- Una sola subsucesión física. Cada prefijo admite un índice de entrada distinto.
theorem prefijos (f : Nat → Nat → K) (F U : Nat → K)
    (paso : ∀ j y, y < F j → ∃ n, ∀ i ≥ n, y < f i j)
    (control : ∀ j n, ∃ i ≥ n, f i j ≤ U j) :
    ∀ j, F j ≤ U j := by
  intro j
  apply Classical.byContradiction
  intro h
  obtain ⟨n, hn⟩ := paso j (U j) (by grind)
  obtain ⟨i, hi, hle⟩ := control j n
  have := hn i hi
  grind

-- Una tabla triangular refuta la sustitución por el último prefijo.
theorem diagonal :
    ∃ f : Nat → Nat → Nat,
      (∀ i, f i i ≤ 7*i) ∧ (∀ j, ∀ i ≥ 2*j, f i j = 9*j) ∧
      (∀ i j k, j ≤ k → f i j ≤ f i k) := by
  refine ⟨fun i j => min (9*j) (7*i), ?_, ?_, ?_⟩
  all_goals intros; dsimp; omega

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem ventanas (a b c d e f : K) :
    (d-a)+3*(f-c)-4*(e-b) =
    ((b-a)-3*(c-b))-((e-d)-3*(f-e)) := by grind

def acum (I : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => acum I n + I n

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem telescopio (J I : Nat → K) (h : ∀ n, I n = J n - J (n+1))
    (N : Nat) : acum I N = J 0 - J N := by
  induction N with
  | zero => rw [acum]; grind
  | succ n ih =>
    rw [acum, ih]
    have := h n
    grind

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem defecto (J Ja M m b I Ia : K)
    (h : J = b*M + I) (ha : Ja = b*m + Ia) :
    Ia - I = b*(M-m) + (Ja-J) := by grind

theorem testigo (m x s perdida coste : K) (hx : s < x)
    (hc : perdida ≤ (x-s)*m + coste) (h : coste < perdida) : 0 < m := by
  apply Classical.byContradiction
  intro hn
  have := mul_nonneg (show 0 ≤ x-s by grind) (show 0 ≤ -m by grind)
  grind

-- Cota de la diferencia de dos transformadas reales sin signo para el núcleo.
theorem fila {α : Type} (xs : List α) (u v w : α → K) (k : K)
    (hh : ∀ i, u i - v i ≤ k * w i) :
    (xs.map u).sum - (xs.map v).sum ≤ k * (xs.map w).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hh x
    grind

theorem cono {α : Type} (xs : List α) (u v w U V W : α → K) (k r err : K)
    (hr : 0 ≤ r) (h : ∀ i, v i - u i ≤ k * w i)
    (H : ∀ i, U i - V i ≤ k * W i)
    (c : (xs.map V).sum ≤ r * (xs.map v).sum + err) :
    (xs.map U).sum - r * (xs.map u).sum ≤
      k * ((xs.map W).sum + r * (xs.map w).sum) + err := by
  have h1 := mul_le_mul_of_nonneg_left (fila xs v u w k h) hr
  have h2 := fila xs U V W k H
  grind

theorem colapso (Q R z B : K) (hq : Q ≤ B) (hz : 0 ≤ z)
    (h : R ≤ z * Q) (hs : z * B < R) : False := by
  have := mul_le_mul_of_nonneg_left hq hz
  grind

-- La integral radial para la prueba local tras r = m*u.
omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem escala (m u : K) :
    m^4 * (m*u)^2 * m * (1+u^2)^3 =
    m * u^2 * (m^2+(m*u)^2)^3 := by grind

#print axioms prefijos
#print axioms diagonal
#print axioms ventanas
#print axioms telescopio
#print axioms defecto
#print axioms testigo
#print axioms fila
#print axioms cono
#print axioms colapso
#print axioms escala
end Malla

namespace Caminata
open Lean.Grind
open Lean.Grind.OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- N pasos de la caminata detenida en un dominio arbitrario.
-- P aplica el núcleo de transición a funciones sobre los sitios.
variable {X : Type} (P : (X → K) → X → K) (interior : X → Bool)
def salida (f : X → K) : Nat → X → K
  | 0, x => f x
  | n+1, x => if interior x then P (salida f n) x else f x

def visita (g : X → K) : Nat → X → K
  | 0, _ => 0
  | n+1, x => if interior x then g x + P (visita g n) x else 0

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem green (add : ∀ (f g : X → K) x,
    P (fun y => f y + g y) x = P f x + P g x)
    (f : X → K) (n : Nat) (x : X) :
    salida P interior f n x =
      f x + visita P interior (fun y => P f y - f y) n x := by
  induction n generalizing x with
  | zero => rw [salida, visita]; grind
  | succ n ih =>
    have eq := funext ih
    rw [salida, visita, eq, add]
    split <;> grind

omit [CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] in
theorem armonica (f : X → K) (h : ∀ x, interior x = true → P f x = f x)
    (n : Nat) (x : X) : salida P interior f n x = f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [salida, funext ih]
    split
    · exact h x (by assumption)
    · rfl

theorem error (mono : ∀ (f g : X → K), (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x)
    (f g : X → K) (h : ∀ x, interior x = true → f x ≤ g x)
    (n : Nat) (x : X) : visita P interior f n x ≤ visita P interior g n x := by
  induction n generalizing x with
  | zero => rw [visita, visita]; grind
  | succ n ih =>
    rw [visita, visita]
    have hp := mono _ _ ih x
    split
    · have hh := h x (by assumption)
      grind
    · grind

#print axioms green
#print axioms armonica
#print axioms error
end Caminata

namespace Angulo
open Lean.Grind
open Lean.Grind.OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

-- f = log H, d1 = t*f'(t), d2 = 2t*f'(2t).
theorem tangentes (f g d1 d2 : K) (h : d1 ≤ g-f) (k : 2*(g-f) ≤ d2) :
    d1-f ≤ g-2*f ∧ g-2*f ≤ d2-g := by grind

-- r_n = 2*l_n-l_{n+1} y p_{n+1}=p_n+B, p_0=A.
theorem propagacion (l p : Nat → K) (B : K)
    (hp : ∀ n, p (n+1) = p n + B)
    (hr : ∀ n, 2*l n - l (n+1) ≤ p n) (n : Nat) :
    2^n * (l 0 - p 0 - B) + p n + B ≤ l n := by
  induction n with
  | zero => grind
  | succ n ih =>
    have h1 := hp n
    have h2 := hr n
    rw [Semiring.pow_succ]
    grind

-- Si l(n)/2^n puede bajar de cualquier cota positiva se excluye un testigo.
theorem sinBorde (l p : Nat → K) (B : K)
    (hp : ∀ n, p (n+1) = p n + B)
    (hr : ∀ n, 2*l n - l (n+1) ≤ p n)
    (hn : ∀ n, 0 ≤ p n + B)
    (h0 : ∀ e : K, 0 < e → ∃ n : Nat, l n < 2^n * e) :
    l 0 ≤ p 0 + B := by
  apply Classical.byContradiction
  intro h
  obtain ⟨n, he⟩ := h0 (l 0 - p 0 - B) (by grind)
  have := propagacion l p B hp hr n
  have := hn n
  grind

#print axioms tangentes
#print axioms propagacion
#print axioms sinBorde
end Angulo

namespace Wilson
open Lean.Grind
open Lean.Grind.OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem noConstante (m inv c cov : K) (h : 1 < m*inv)
    (hc : 0 < c) (hp : 0 ≤ cov) (heq : cov = c * (1 - m*inv)) : False := by
  have := mul_pos hc (show 0 < m*inv-1 by grind)
  grind

theorem cuatro (c D r : K) (hc : 0 < c) (h : D*c^3 < 1)
    (hu : r ≤ D*c^4) : r < c := by
  have := mul_pos hc (show 0 < 1-D*c^3 by grind)
  grind

#print axioms noConstante
#print axioms cuatro
end Wilson

namespace Haar
open Lean.Grind
open Lean.Grind.OrderedRing
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem enlace {X : Type} (I : (X → K) → K) (flip : X → X)
    (inv : ∀ f, I (fun x => f (flip x)) = I f)
    (neg : ∀ f, I (fun x => -f x) = -I f)
    (p q : X → K) (hp : ∀ x, p (flip x) = p x)
    (hq : ∀ x, q (flip x) = -q x) :
    I (fun x => p x * q x) = 0 := by
  have h := inv (fun x => p x * q x)
  have e : (fun x => p (flip x) * q (flip x)) = (fun x => -(p x * q x)) := by
    funext x
    rw [hp, hq]
    grind
  rw [e, neg] at h
  grind

#print axioms enlace
end Haar
