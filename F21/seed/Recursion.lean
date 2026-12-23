import Init
/-! Semilla 4D, seccion 1. Nucleo algebraico de la recursion.
q es la lista (finita) de autovalores normalizados, F = log Z como funcion de los cuatro lados.
No se formalizan la traza, el logaritmo, los operadores ni las cotas de las secciones 2 a 6. -/
namespace Semilla
open Lean.Grind
open Lean.Grind.OrderedRing
set_option maxHeartbeats 4000000
variable {K : Type} [CommRing K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- suma, suma de cuadrados, suma de pares y suma de pares al cuadrado -/
def s1 : List K → K
  | [] => 0
  | a :: l => a + s1 l
def s2 : List K → K
  | [] => 0
  | a :: l => a*a + s2 l
def s4 : List K → K
  | [] => 0
  | a :: l => (a*a)*(a*a) + s4 l
def e : List K → K
  | [] => 0
  | a :: l => a * s1 l + e l
def f : List K → K
  | [] => 0
  | a :: l => (a*a) * s2 l + f l
def Pos : List K → Prop
  | [] => True
  | a :: l => 0 ≤ a ∧ Pos l

theorem s1_nonneg : ∀ l : List K, Pos l → 0 ≤ s1 l
  | [], _ => by simp only [s1]; grind
  | a :: l, h => by have := s1_nonneg l h.2; have := h.1; simp only [s1]; grind

theorem e_nonneg : ∀ l : List K, Pos l → 0 ≤ e l
  | [], _ => by simp only [e]; grind
  | a :: l, h => by
    have h1 := s1_nonneg l h.2; have h2 := e_nonneg l h.2
    have h3 : 0 ≤ a * s1 l := OrderedRing.mul_nonneg h.1 h1
    simp only [e]; grind

/-- (suma)^2 = suma de cuadrados + 2 * suma de pares -/
theorem s1_sq : ∀ l : List K, s1 l * s1 l = s2 l + (e l + e l)
  | [] => by simp only [s1, s2, e]; grind
  | a :: l => by have := s1_sq l; simp only [s1, s2, e]; grind

/-- lo mismo para los cuadrados -/
theorem s2_sq : ∀ l : List K, s2 l * s2 l = s4 l + (f l + f l)
  | [] => by simp only [s2, s4, f]; grind
  | a :: l => by have := s2_sq l; simp only [s2, s4, f]; grind

/-- suma de cuadrados de pares ≤ cuadrado de la suma de pares -/
theorem f_le : ∀ l : List K, Pos l → f l ≤ e l * e l
  | [], _ => by simp only [f, e]; grind
  | a :: l, h => by
    have h1 := s1_nonneg l h.2; have h2 := e_nonneg l h.2; have ih := f_le l h.2
    have h3 : 0 ≤ a * s1 l := OrderedRing.mul_nonneg h.1 h1
    have h4 : 0 ≤ (a * s1 l) * e l := OrderedRing.mul_nonneg h3 h2
    have h5 : 0 ≤ a * a := OrderedRing.mul_nonneg h.1 h.1
    have h6 : 0 ≤ (a * a) * e l := OrderedRing.mul_nonneg h5 h2
    have h7 := s1_sq l
    have h8 : (a * s1 l) * (a * s1 l) = (a*a) * s2 l + ((a*a) * e l + (a*a) * e l) := by grind
    simp only [f, e]; grind

/-- Doblar en la misma direccion, sin division: con suma 1 y P = s2,
    2 (P^2 - s4) ≤ (1 - P)^2, es decir 1 - P' ≤ (1-P)^2 / (2 P^2). -/
theorem doblar (l : List K) (h : Pos l) (h1 : s1 l = 1) :
    (s2 l * s2 l - s4 l) + (s2 l * s2 l - s4 l) ≤ (1 - s2 l) * (1 - s2 l) := by
  have a := s1_sq l; have b := s2_sq l; have c := f_le l h
  rw [h1] at a
  have d : 1 - s2 l = e l + e l := by grind
  rw [d]; grind

/-- Doblar en otra direccion: identidad entre log Z, y la cota que se usa. -/
theorem transversal (F : Nat → Nat → K) (x y : Nat) (h : 0 ≤ F x y + F x y - F x (2*y)) :
    F x (2*y) + F x (2*y) - F (2*x) (2*y)
      ≤ (F x y + F x y - F (2*x) y) + (F x y + F x y - F (2*x) y)
        + (F (2*x) y + F (2*x) y - F (2*x) (2*y)) := by
  grind
end Semilla
#print axioms Semilla.doblar
#print axioms Semilla.transversal
