import Ym.Medida
/-! Cota por caminos: en un grafo sin lazos, aristas dobles ni triangulos, si cada arista lleva un
factor 1+H con |H| ≤ z y promedio cero en cada extremo, la integral del producto es casi 1. -/
open Function
set_option autoImplicit false
namespace Ym
variable {G : Type} [GC G] {V L : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

/-- la arista l une a con b -/
def J (s t : L → V) (l : L) (a b : V) : Prop := (s l = a ∧ t l = b) ∨ (s l = b ∧ t l = a)
/-- v es extremo de l -/
def Ex (s t : L → V) (l : L) (v : V) : Prop := v = s l ∨ v = t l
instance (s t : L → V) (l : L) (v : V) : Decidable (Ex s t l v) := by unfold Ex; infer_instance

/-- mover solo la variable del vertice v -/
def ms (v : V) (a : G) : V → G := Pi.mulSingle v a
theorem ms_self (v : V) (a : G) : ms v a v = a := by simp [ms]
theorem ms_ne {u v : V} (h : u ≠ v) (a : G) : ms v a u = 1 := by simp [ms, h]

structure Grafo (s t : L → V) (D : ℕ) : Prop where
  g0 : ∀ l, s l ≠ t l
  g1 : ∀ l l' a b, J s t l a b → J s t l' a b → l = l'
  g2 : ∀ l l' l'' a b c, J s t l a b → J s t l' b c → J s t l'' c a → False
  deg : ∀ v, (Finset.univ.filter (fun l => Ex s t l v)).card ≤ D + 1

structure Arista (s t : L → V) (H : L → (V → G) → ℝ) (z : ℝ) : Prop where
  cont : ∀ l, Continuous (H l)
  cota : ∀ l g, |H l g| ≤ z
  nn : ∀ l g, 0 ≤ 1 + H l g
  loc : ∀ l v, ¬ Ex s t l v → ∀ g a, H l (g * ms v a) = H l g
  cero : ∀ l v, Ex s t l v → ∀ g, I (fun a => H l (g * ms v a)) = 0

variable {s t : L → V} {H : L → (V → G) → ℝ} {z : ℝ} {D : ℕ}

/-- no depende de la variable en v -/
def Ind (v : V) (ψ : (V → G) → ℝ) : Prop := ∀ g a, ψ (g * ms v a) = ψ g

theorem ms_cont (v : V) : Continuous (fun a : G => ms v a) := continuous_mulSingle (A := fun _ : V => G) v

theorem anula (hA : Arista s t H z) {v : V} {l : L} (hv : Ex s t l v) {ψ : (V → G) → ℝ}
    (hψ : Continuous ψ) (hi : Ind v ψ) : I (fun g => ψ g * H l g) = 0 := by
  have hc := hA.cont l
  have hm := ms_cont (G := G) v
  have e1 : ∀ a : G, I (fun g => ψ (g * ms v a) * H l (g * ms v a))
      = I (fun g => ψ g * H l g) := fun a =>
    I_right (ms v a) (f := fun g => ψ g * H l g) (hψ.mul hc)
  have e2 : I (fun a : G => I (fun g => ψ (g * ms v a) * H l (g * ms v a)))
      = I (fun g => ψ g * H l g) := by simp only [e1, I_const]
  rw [← e2, I_swap (F := fun (a : G) (g : V → G) => ψ (g * ms v a) * H l (g * ms v a))
    (by
      have h1 : Continuous (fun p : G × (V → G) => p.2 * ms v p.1) :=
        continuous_snd.mul (hm.comp continuous_fst)
      exact (hψ.comp h1).mul (hc.comp h1))]
  have e3 : ∀ g, I (fun a : G => ψ (g * ms v a) * H l (g * ms v a)) = 0 := by
    intro g; simp only [hi g, I_mul, hA.cero l v hv g, mul_zero]
  simp only [e3, I_const]

/-- producto de los factores de un conjunto de aristas -/
def Pr (H : L → (V → G) → ℝ) (Λ : Finset L) (g : V → G) : ℝ := ∏ l ∈ Λ, (1 + H l g)

theorem Pr_cont (hA : Arista s t H z) (Λ : Finset L) : Continuous (Pr H Λ) :=
  continuous_finset_prod _ (fun l _ => continuous_const.add (hA.cont l))
theorem Pr_nn (hA : Arista s t H z) (Λ : Finset L) (g : V → G) : 0 ≤ Pr H Λ g :=
  Finset.prod_nonneg (fun l _ => hA.nn l g)

/-- desarrollo en el vertice v -/
theorem desarrollo (hA : Arista s t H z) {v : V} {l : L} (hv : Ex s t l v) {ψ : (V → G) → ℝ}
    (hψ : Continuous ψ) (hi : Ind v ψ) {B : ℝ} : ∀ Λ : Finset L,
    (∀ e ∈ Λ, Ex s t e v → ∀ Λ' ⊆ Λ.erase e, |I (fun g => ψ g * H l g * H e g * Pr H Λ' g)| ≤ B) →
    |I (fun g => ψ g * H l g * Pr H Λ g)| ≤ (Λ.filter (fun e => Ex s t e v)).card * B := by
  intro Λ
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    intro hB
    by_cases hx : ∃ e ∈ Λ, Ex s t e v
    · obtain ⟨e, he, hev⟩ := hx
      have c1 : Continuous (fun g => ψ g * H l g * Pr H (Λ.erase e) g) :=
        (hψ.mul (hA.cont l)).mul (Pr_cont hA _)
      have c2 : Continuous (fun g => ψ g * H l g * H e g * Pr H (Λ.erase e) g) :=
        ((hψ.mul (hA.cont l)).mul (hA.cont e)).mul (Pr_cont hA _)
      have h1 : I (fun g => ψ g * H l g * Pr H Λ g) = I (fun g => ψ g * H l g * Pr H (Λ.erase e) g)
          + I (fun g => ψ g * H l g * H e g * Pr H (Λ.erase e) g) := by
        rw [← I_add c1 c2]; congr 1; ext g
        have : Pr H Λ g = (1 + H e g) * Pr H (Λ.erase e) g := (Finset.mul_prod_erase Λ _ he).symm
        rw [this]; ring
      have h2 := ih (Λ.erase e) (Finset.erase_ssubset he) (fun e' he' hv' Λ' hΛ' =>
        hB e' (Finset.mem_of_mem_erase he') hv' Λ'
          (hΛ'.trans (Finset.erase_subset_erase _ (Finset.erase_subset _ _))))
      have h3 := hB e he hev (Λ.erase e) subset_rfl
      have h4 : ((Λ.filter (fun e => Ex s t e v)).card : ℝ)
          = ((Λ.erase e).filter (fun e => Ex s t e v)).card + 1 := by
        rw [Finset.filter_erase]
        have := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨he, hev⟩ : e ∈ Λ.filter (fun e => Ex s t e v))
        exact_mod_cast this.symm
      rw [h1, h4]
      exact (abs_add_le _ _).trans (by linarith)
    · push_neg at hx
      have h0 : I (fun g => ψ g * H l g * Pr H Λ g) = 0 := by
        have := anula hA hv (ψ := fun g => ψ g * Pr H Λ g) (hψ.mul (Pr_cont hA _)) (by
          intro g a; simp only [hi g a]; congr 1
          exact Finset.prod_congr rfl (fun e he => by rw [hA.loc e v (hx e he)]))
        rw [← this]; congr 1; ext g; ring
      have : Λ.filter (fun e => Ex s t e v) = ∅ := Finset.filter_eq_empty_iff.2 (fun {e} he => hx e he)
      rw [h0, this]; simp

theorem Ex.otro {l : L} {v : V} (h : Ex s t l v) : ∃ u, J s t l v u := by
  rcases h with h | h
  · exact ⟨t l, Or.inl ⟨h.symm, rfl⟩⟩
  · exact ⟨s l, Or.inr ⟨rfl, h.symm⟩⟩
theorem J.der {l : L} {a b : V} (h : J s t l a b) : Ex s t l b := by
  rcases h with h | h
  · exact Or.inr h.2.symm
  · exact Or.inl h.1.symm
theorem J.izq {l : L} {a b : V} (h : J s t l a b) : Ex s t l a := by
  rcases h with h | h
  · exact Or.inl h.1.symm
  · exact Or.inr h.2.symm
theorem J.no {l : L} {a b c : V} (h : J s t l a b) (h1 : c ≠ a) (h2 : c ≠ b) : ¬ Ex s t l c := by
  rintro (q | q) <;> rcases h with h | h <;> simp_all
theorem J.sym {l : L} {a b : V} (h : J s t l a b) : J s t l b a := h.symm
theorem Grafo.ne (hG : Grafo s t D) {l : L} {a b : V} (h : J s t l a b) : a ≠ b := by
  rintro rfl
  rcases h with h | h <;> exact hG.g0 l (h.1.trans h.2.symm)

/-- quitando una arista incidente quedan a lo mas D -/
theorem Grafo.card (hG : Grafo s t D) {Λ : Finset L} {l : L} (hl : l ∉ Λ) {v : V} (hv : Ex s t l v) :
    (Λ.filter (fun e => Ex s t e v)).card ≤ D := by
  have h1 : Λ.filter (fun e => Ex s t e v) ⊆ (Finset.univ.filter (fun e => Ex s t e v)).erase l := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Finset.mem_erase.2 ⟨fun q => hl (q ▸ he.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, he.2⟩⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ l, hv⟩ :
    l ∈ Finset.univ.filter (fun e => Ex s t e v))
  have := hG.deg v
  omega

/-- Un factor suelto cuesta D^3 z^4: hay que recorrer cuatro aristas antes de poder cerrar. -/
theorem suelta (hG : Grafo s t D) (hA : Arista s t H z) (hz : 0 ≤ z) {R : ℝ} (hR : 0 ≤ R)
    (hRm : ∀ Λ, I (Pr H Λ) ≤ R) {l : L} {Λ : Finset L} (hl : l ∉ Λ) :
    |I (fun g => H l g * Pr H Λ g)| ≤ (D:ℝ)^3 * z^4 * R := by
  have hD : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have j1 : J s t l (s l) (t l) := Or.inl ⟨rfl, rfl⟩
  have ciS : ∀ {e a b c} , J s t e a b → c ≠ a → c ≠ b → Ind c (H e) := fun h h1 h2 g a =>
    hA.loc _ _ (h.no h1 h2) g a
  have paso3 : ∀ e2 e3 e4 Λ', |I (fun g => 1 * H l g * H e2 g * H e3 g * H e4 g * Pr H Λ' g)| ≤ z^4 * R := by
    intro e2 e3 e4 Λ'
    have c : Continuous (fun g => 1 * H l g * H e2 g * H e3 g * H e4 g * Pr H Λ' g) :=
      ((((continuous_const.mul (hA.cont l)).mul (hA.cont e2)).mul (hA.cont e3)).mul (hA.cont e4)).mul
        (Pr_cont hA _)
    calc _ ≤ I (fun g => |1 * H l g * H e2 g * H e3 g * H e4 g * Pr H Λ' g|) := I_abs _
      _ ≤ I (fun g => z^4 * Pr H Λ' g) := by
        refine I_mono c.abs ((Pr_cont hA _).const_mul _) (fun g => ?_)
        rw [abs_mul, abs_of_nonneg (Pr_nn hA Λ' g)]
        refine mul_le_mul_of_nonneg_right ?_ (Pr_nn hA Λ' g)
        simp only [abs_mul, abs_one, one_mul]
        have a1 := hA.cota l g; have a2 := hA.cota e2 g; have a3 := hA.cota e3 g; have a4 := hA.cota e4 g
        calc _ ≤ z * z * z * z := by gcongr
          _ = z^4 := by ring
      _ = z^4 * I (Pr H Λ') := I_mul _ _
      _ ≤ _ := by gcongr; exact hRm Λ'
  have paso2 : ∀ e2 ∈ Λ, Ex s t e2 (t l) → ∀ Λ' ⊆ Λ.erase e2,
      |I (fun g => 1 * H l g * H e2 g * Pr H Λ' g)| ≤ D * (D * (z^4 * R)) := by
    intro e2 he2 hv2 Λ' hΛ'
    obtain ⟨v2, j2⟩ := hv2.otro
    have n21 : v2 ≠ t l := (hG.ne j2).symm
    have n20 : v2 ≠ s l := by
      rintro rfl; exact hl (hG.g1 _ _ _ _ j2 j1.sym ▸ he2)
    have e2n : e2 ∉ Λ' := fun h => (Finset.mem_erase.1 (hΛ' h)).1 rfl
    have := desarrollo hA j2.der (ψ := fun g => 1 * H l g) (continuous_const.mul (hA.cont l))
      (fun g a => by simp only [ciS j1 n20 n21 g a]) (B := D * (z^4 * R)) Λ' (by
        intro e3 he3 hv3 Λ3 hΛ3
        obtain ⟨v3, j3⟩ := hv3.otro
        have n32 : v3 ≠ v2 := (hG.ne j3).symm
        have n31 : v3 ≠ t l := by rintro rfl; exact e2n (hG.g1 _ _ _ _ j3 j2.sym ▸ he3)
        have n30 : v3 ≠ s l := by rintro rfl; exact hG.g2 _ _ _ _ _ _ j1 j2 j3
        have e3n : e3 ∉ Λ3 := fun h => (Finset.mem_erase.1 (hΛ3 h)).1 rfl
        have := desarrollo hA j3.der (ψ := fun g => 1 * H l g * H e2 g)
          ((continuous_const.mul (hA.cont l)).mul (hA.cont e2))
          (fun g a => by simp only [ciS j1 n30 n31 g a, ciS j2 n31 n32 g a]) (B := z^4 * R) Λ3
          (fun e4 _ _ Λ4 _ => paso3 e2 e3 e4 Λ4)
        refine this.trans ?_
        have hc := hG.card e3n j3.der
        have : ((Λ3.filter (fun e => Ex s t e v3)).card : ℝ) ≤ D := by exact_mod_cast hc
        gcongr)
    refine this.trans ?_
    have hc := hG.card e2n j2.der
    have : ((Λ'.filter (fun e => Ex s t e v2)).card : ℝ) ≤ D := by exact_mod_cast hc
    gcongr
  have := desarrollo hA j1.der (ψ := fun _ => 1) continuous_const (fun g a => rfl) Λ paso2
  have hc := hG.card hl j1.der
  have hc' : ((Λ.filter (fun e => Ex s t e (t l))).card : ℝ) ≤ D := by exact_mod_cast hc
  simp only [one_mul] at this
  refine this.trans ?_
  calc _ ≤ (D:ℝ) * (D * (D * (z^4 * R))) := by gcongr
    _ = _ := by ring

/-- la integral completa: (1 - |L| D^3 z^4) R ≤ 1 -/
theorem cota_grafo (hG : Grafo s t D) (hA : Arista s t H z) (hz : 0 ≤ z)
    (h1 : (Fintype.card L : ℝ) * ((D:ℝ)^3 * z^4) < 1) (Λ : Finset L) :
    I (Pr H Λ) * (1 - (Fintype.card L : ℝ) * ((D:ℝ)^3 * z^4)) ≤ 1 := by
  obtain ⟨Λ0, -, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset L)) (fun Λ => I (Pr H Λ))
    ⟨∅, Finset.mem_univ _⟩
  set R := I (Pr H Λ0) with hRdef
  have hR : 0 ≤ R := I_nonneg (Pr_nn hA Λ0)
  have hRm : ∀ Λ, I (Pr H Λ) ≤ R := fun Λ => hm Λ (Finset.mem_univ _)
  have key : ∀ Λ : Finset L, I (Pr H Λ) ≤ 1 + Λ.card * ((D:ℝ)^3 * z^4 * R) := by
    intro Λ
    induction Λ using Finset.induction_on with
    | empty =>
      have : Pr H ∅ = fun _ : V → G => (1:ℝ) := by ext g; simp [Pr]
      rw [this, I_const]; simp
    | insert l Λ hl ih =>
      have e : I (Pr H (insert l Λ)) = I (Pr H Λ) + I (fun g => H l g * Pr H Λ g) := by
        rw [← I_add (Pr_cont hA _) ((hA.cont l).mul (Pr_cont hA _))]
        congr 1; ext g; simp only [Pr]; rw [Finset.prod_insert hl]; ring
      have := (abs_le.1 (suelta hG hA hz hR hRm hl)).2
      rw [e, Finset.card_insert_of_notMem hl]; push_cast; linarith
  have h2 := key Λ0
  have h3 : (Λ0.card : ℝ) ≤ Fintype.card L := by exact_mod_cast Finset.card_le_univ Λ0
  have h4 : 0 ≤ (D:ℝ)^3 * z^4 * R := by positivity
  have h5 : R * (1 - (Fintype.card L : ℝ) * ((D:ℝ)^3 * z^4)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h3 h4
    rw [← hRdef] at h2; nlinarith
  exact (mul_le_mul_of_nonneg_right (hRm Λ) (by linarith)).trans h5
end Ym
