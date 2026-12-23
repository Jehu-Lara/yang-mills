import Ym.Medida
/-! Nucleos simetricos continuos: composicion, traza y las dos desigualdades de trazas,
por Cauchy-Schwarz y sin teorema espectral. -/
open Function
namespace Ym
variable {X : Type} [GC X]

/-- nucleo continuo -/
def Nu (K : X → X → ℝ) : Prop := Continuous (fun p : X × X => K p.1 p.2)
def Sim (K : X → X → ℝ) : Prop := ∀ x y, K x y = K y x
noncomputable def comp (K L : X → X → ℝ) (x y : X) : ℝ := I (fun z => K x z * L z y)
noncomputable def tr (K : X → X → ℝ) : ℝ := I (fun x => K x x)

theorem Nu.c {K : X → X → ℝ} (h : Nu K) {Y : Type} [TopologicalSpace Y] {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y => K (f y) (g y)) :=
  Continuous.comp (g := fun p : X × X => K p.1 p.2) h (hf.prodMk hg)

theorem Nu.comp {K L : X → X → ℝ} (hK : Nu K) (hL : Nu L) : Nu (comp K L) :=
  cI (F := fun (p : X × X) z => K p.1 z * L z p.2)
    ((hK.c (by fun_prop) (by fun_prop)).mul (hL.c (by fun_prop) (by fun_prop)))

theorem comp_assoc {K L M : X → X → ℝ} (hK : Nu K) (hL : Nu L) (hM : Nu M) :
    comp (comp K L) M = comp K (comp L M) := by
  ext x y
  have e1 : comp (comp K L) M x y = I (fun w => I (fun z => K x z * L z w * M w y)) := by
    unfold Ym.comp; congr 1; ext w; rw [← I_mul']
  have e2 : comp K (comp L M) x y = I (fun z => I (fun w => K x z * L z w * M w y)) := by
    unfold Ym.comp; congr 1; ext z; rw [← I_mul]; congr 1; ext w; ring
  rw [e1, e2]
  exact I_swap (F := fun w z => K x z * L z w * M w y)
    (((hK.c (by fun_prop) (by fun_prop)).mul (hL.c (by fun_prop) (by fun_prop))).mul
      (hM.c (by fun_prop) (by fun_prop)))

/-- `Kp K m` es la potencia m+1 -/
noncomputable def Kp (K : X → X → ℝ) : ℕ → X → X → ℝ
  | 0 => K
  | m+1 => comp K (Kp K m)

theorem Nu.kp {K : X → X → ℝ} (hK : Nu K) : ∀ m, Nu (Kp K m)
  | 0 => hK
  | m+1 => hK.comp (hK.kp m)

theorem kp_add {K : X → X → ℝ} (hK : Nu K) (m n : ℕ) :
    comp (Kp K m) (Kp K n) = Kp K (m+n+1) := by
  induction m with
  | zero => simp [Kp]
  | succ m ih =>
    have : m + 1 + n + 1 = (m + n + 1) + 1 := by ring
    rw [this, show Kp K (m+1) = comp K (Kp K m) from rfl, comp_assoc hK (hK.kp m) (hK.kp n), ih]
    rfl

theorem comp_flip {K L : X → X → ℝ} (hK : Sim K) (hL : Sim L) (x y : X) :
    comp K L x y = comp L K y x := by
  unfold comp; congr 1; ext z; rw [hK x z, hL z y]; ring

theorem Sim.kp {K : X → X → ℝ} (hK : Nu K) (h : Sim K) : ∀ m, Sim (Kp K m)
  | 0 => h
  | m+1 => fun x y => by
    have ih := Sim.kp hK h m
    have e : comp K (Kp K m) = comp (Kp K m) K := by
      have h2 : comp (Kp K m) K = Kp K (m+0+1) := kp_add hK m 0
      rw [h2]; rfl
    change comp K (Kp K m) x y = comp K (Kp K m) y x
    rw [comp_flip h ih x y, ← e]

theorem tr_sq {A : X → X → ℝ} (h : Sim A) : tr (comp A A) = I (fun x => I (fun y => A x y ^ 2)) := by
  unfold tr comp; congr 1; ext x; congr 1; ext y; rw [h y x]; ring

/-- Tr A^2 ≤ (Tr A)^2 si A = B^2 -/
theorem submult {B : X → X → ℝ} (hB : Nu B) (h : Sim B) :
    tr (comp (comp B B) (comp B B)) ≤ tr (comp B B) ^ 2 := by
  have hA := hB.comp hB
  have sA : Sim (comp B B) := fun x y => comp_flip h h x y
  have cs : ∀ x y, comp B B x y ^ 2 ≤ comp B B x x * comp B B y y := by
    intro x y
    have := I_cs (f := fun z => B x z) (g := fun z => B y z) (hB.c (by fun_prop) (by fun_prop))
      (hB.c (by fun_prop) (by fun_prop))
    have e1 : comp B B x y = I (fun z => B x z * B y z) := by
      unfold comp; congr 1; ext z; rw [h z y]
    have e2 : ∀ x, comp B B x x = I (fun z => B x z ^ 2) := by
      intro x; unfold comp; congr 1; ext z; rw [h z x]; ring
    rw [e1, e2, e2]; exact this
  rw [tr_sq sA]
  have e : tr (comp B B) ^ 2 = I (fun x => I (fun y => comp B B x x * comp B B y y)) := by
    simp only [I_mul, I_mul', tr, pow_two]
  rw [e]
  have c1 : Continuous (fun p : X × X => comp B B p.1 p.2 ^ 2) := by have := hA; unfold Nu at this; fun_prop
  have c2 : Continuous (fun p : X × X => comp B B p.1 p.1 * comp B B p.2 p.2) :=
    (hA.c (by fun_prop) (by fun_prop)).mul (hA.c (by fun_prop) (by fun_prop))
  exact I_mono (cI (F := fun x y => comp B B x y ^ 2) c1)
    (cI (F := fun x y => comp B B x x * comp B B y y) c2)
    (fun x => I_mono (c1.comp (by fun_prop : Continuous (fun y => (x, y))))
      (c2.comp (by fun_prop : Continuous (fun y => (x, y)))) (cs x))

/-- determinante 2x2 de un nucleo, como nucleo sobre X × X -/
def D (A : X → X → ℝ) (p q : X × X) : ℝ := A p.1 q.1 * A p.2 q.2 - A p.1 q.2 * A p.2 q.1

theorem Nu.D {A : X → X → ℝ} (h : Nu A) : Nu (D A) := by
  unfold Nu Ym.D
  exact ((h.c (by fun_prop) (by fun_prop)).mul (h.c (by fun_prop) (by fun_prop))).sub
    ((h.c (by fun_prop) (by fun_prop)).mul (h.c (by fun_prop) (by fun_prop)))
theorem Sim.D {A : X → X → ℝ} (h : Sim A) : Sim (D A) := by
  intro p q; unfold Ym.D; rw [h p.1 q.1, h p.2 q.2, h p.1 q.2, h p.2 q.1]; ring

/-- Cauchy-Binet: D A ∘ D A = 2 D (A ∘ A) -/
theorem D_comp {A : X → X → ℝ} (h : Nu A) (p q : X × X) :
    comp (D A) (D A) p q = 2 * D (comp A A) p q := by
  have c : ∀ a b, Continuous (fun x => A a x * A x b) := fun a b =>
    (h.c (by fun_prop) (by fun_prop)).mul (h.c (by fun_prop) (by fun_prop))
  have hD := h.D
  unfold comp
  rw [I_prod ((hD.c (by fun_prop) (by fun_prop)).mul (hD.c (by fun_prop) (by fun_prop)))]
  have e : ∀ x, I (fun y => D A p (x, y) * D A (x, y) q)
      = ((A p.1 x * A x q.1) * comp A A p.2 q.2 + (A p.2 x * A x q.2) * comp A A p.1 q.1)
        - ((A p.1 x * A x q.2) * comp A A p.2 q.1 + (A p.2 x * A x q.1) * comp A A p.1 q.2) := by
    intro x
    unfold comp; rw [← I_mul, ← I_mul, ← I_mul, ← I_mul]
    rw [← I_add ((c _ _).const_mul _) ((c _ _).const_mul _),
      ← I_add ((c _ _).const_mul _) ((c _ _).const_mul _),
      ← I_sub (((c _ _).const_mul _).add ((c _ _).const_mul _))
        (((c _ _).const_mul _).add ((c _ _).const_mul _))]
    congr 1; ext y; simp only [D]; ring
  simp only [e]
  rw [I_sub (((c _ _).mul_const _).add ((c _ _).mul_const _)) (((c _ _).mul_const _).add ((c _ _).mul_const _)),
    I_add ((c _ _).mul_const _) ((c _ _).mul_const _), I_add ((c _ _).mul_const _) ((c _ _).mul_const _),
    I_mul', I_mul', I_mul', I_mul']
  simp only [D, comp]; ring

theorem tr_D {A : X → X → ℝ} (h : Nu A) : tr (D A) = tr A ^ 2 - tr (comp A A) := by
  have hA := h.c (Y := X) (f := fun x => x) (g := fun x => x) (by fun_prop) (by fun_prop)
  have c : Continuous (fun p : X × X => A p.1 p.2 * A p.2 p.1) :=
    (h.c (by fun_prop) (by fun_prop)).mul (h.c (by fun_prop) (by fun_prop))
  unfold tr
  rw [I_prod (h.D.c (by fun_prop) (by fun_prop))]
  have e : ∀ x, I (fun y => D A (x, y) (x, y)) = A x x * I (fun y => A y y) - comp A A x x := by
    intro x
    have c' : Continuous (fun y => A x y * A y x) := c.comp (by fun_prop : Continuous (fun y => (x, y)))
    have hA' : Continuous (fun y => A x x * A y y) := hA.const_mul _
    unfold comp; rw [← I_mul, ← I_sub hA' c']
    rfl
  simp only [e]
  rw [I_sub (hA.mul_const _) ((h.comp h).c (by fun_prop) (by fun_prop)), I_mul']; ring

/-- 2 (y^2 - z) ≤ (x^2 - y)^2 con x = Tr A, y = Tr A^2, z = Tr A^4, A = B^2 -/
theorem pureza {B : X → X → ℝ} (hB : Nu B) (h : Sim B) :
    2 * (tr (comp (comp B B) (comp B B)) ^ 2
        - tr (comp (comp (comp B B) (comp B B)) (comp (comp B B) (comp B B))))
      ≤ (tr (comp B B) ^ 2 - tr (comp (comp B B) (comp B B))) ^ 2 := by
  have hA := hB.comp hB
  have e1 : comp (D B) (D B) = fun p q => 2 * D (comp B B) p q := by ext p q; exact D_comp hB p q
  have e2 : comp (fun p q => 2 * D (comp B B) p q) (fun p q => 2 * D (comp B B) p q)
      = fun p q => 8 * D (comp (comp B B) (comp B B)) p q := by
    ext p q
    have := D_comp hA p q
    have e3 : comp (fun p q => 2 * D (comp B B) p q) (fun p q => 2 * D (comp B B) p q) p q
        = 4 * comp (D (comp B B)) (D (comp B B)) p q := by
      unfold comp; rw [← I_mul]; congr 1; ext z; ring
    rw [e3, this]; ring
  have s := submult hB.D h.D
  rw [e1, e2] at s
  have t1 : tr (fun p q => 8 * D (comp (comp B B) (comp B B)) p q)
      = 8 * tr (D (comp (comp B B) (comp B B))) := I_mul _ _
  have t2 : tr (fun p q => 2 * D (comp B B) p q) = 2 * tr (D (comp B B)) := I_mul _ _
  rw [t1, t2, tr_D (hA.comp hA), tr_D hA] at s
  nlinarith
end Ym
