import Ym.Semilla
/-! De la cota por caminos a ∫ E(x,y)^2 dy ≤ 1/(1 - |L| (2d-1)^3 z^4), con z = ∫w^2 - 1. -/
open Function
namespace Ym
variable {G : Type} [GC G] {d : ℕ}

/-- red buena: desplazamientos inyectivos que conmutan, sin lazos, bipartita, sin aristas dobles -/
structure Bueno (R : Ret d) : Prop where
  conm : Conm R
  inj : ∀ i, Injective (R.σ i)
  dist : ∀ i j v, R.σ i v = R.σ j v → i = j
  dos : ∀ i j v, R.σ i (R.σ j v) ≠ v
  par : ∃ p : R.V → ZMod 2, ∀ i v, p (R.σ i v) = p v + 1

/-- extremos de un enlace -/
def ini (R : Ret d) (l : Fin d × R.V) : R.V := l.2
def fin (R : Ret d) (l : Fin d × R.V) : R.V := R.σ l.1 l.2

theorem Bueno.nolazo {R : Ret d} (hB : Bueno R) (i : Fin d) (v : R.V) : R.σ i v ≠ v := by
  intro h; have := hB.dos i i v; rw [h, h] at this; exact this rfl

theorem grafo_red [∀ R : Ret d, DecidableEq R.V] (R : Ret d) (hB : Bueno R) :
    Grafo (ini R) (fin R) (2 * d - 1) := by
  constructor
  · intro l h; exact hB.nolazo l.1 l.2 h.symm
  · rintro ⟨i, v⟩ ⟨j, u⟩ a b h h'
    simp only [J, ini, fin] at h h'
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst h1 <;> subst h3
    · rw [hB.dist i j _ (h2.trans h4.symm)]
    · exact absurd (by rw [h2]; exact h4) (hB.dos j i v)
    · exact absurd (by rw [h2]; exact h4) (hB.dos j i v)
    · rw [hB.dist i j _ (h2.trans h4.symm)]
  · intro l l' l'' a b c h1 h2 h3
    obtain ⟨p, hp⟩ := hB.par
    have k : ∀ {l : Fin d × R.V} {a b : R.V}, J (ini R) (fin R) l a b → p b = p a + 1 := by
      rintro ⟨i, v⟩ a b (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp only [ini, fin] at h h' <;> subst h <;> subst h'
      · exact hp i v
      · rw [hp i v, add_assoc, show (1:ZMod 2) + 1 = 0 from rfl, add_zero]
    have e1 := k h1; have e2 := k h2; have e3 := k h3
    rw [e2, e1] at e3
    generalize p a = q at e3; revert q; decide
  · intro v
    classical
    have h : (Finset.univ.filter (fun l => Ex (ini R) (fin R) l v))
        ⊆ (Finset.univ.image (fun i : Fin d => (i, v)))
          ∪ (Finset.univ.filter (fun l : Fin d × R.V => R.σ l.1 l.2 = v)) := by
      rintro ⟨i, u⟩ hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ex, ini, fin] at hl
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      rcases hl with h | h
      · left; exact ⟨i, by rw [h]⟩
      · right; exact h.symm
    have c1 : (Finset.univ.image (fun i : Fin d => (i, v))).card ≤ d :=
      Finset.card_image_le.trans (by simp)
    have c2 : (Finset.univ.filter (fun l : Fin d × R.V => R.σ l.1 l.2 = v)).card ≤ d := by
      have := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun l : Fin d × R.V => R.σ l.1 l.2 = v))
        (t := (Finset.univ : Finset (Fin d))) Prod.fst (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
          rintro ⟨i, u⟩ h1 ⟨j, u'⟩ h2 (rfl : i = j)
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
          rw [hB.inj i (h1.trans h2.symm)])
      simpa using this
    have := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
    omega

variable {w : G → ℝ}
/-- peso de dos pasos en un enlace: ∫ w(g_v u g_v'^{-1} x^{-1}) w(u x^{-1}) du - 1 -/
noncomputable def H2 (w : G → ℝ) (R : Ret d) (x : R.C G) (l : Fin d × R.V) (g : R.V → G) : ℝ :=
  I (fun u => w (g l.2 * u * (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹) * w (u * (x l.1 l.2)⁻¹)) - 1

theorem I_dos {f : G → ℝ} (hf : Continuous f) (a b : G) : I (fun u => f (a * u * b)) = I f := by
  rw [← I_right b hf, ← I_left a (fun u => f (u * b))]

theorem arista_red [∀ R : Ret d, DecidableEq R.V] (h : Peso w) (hn : I w = 1) (R : Ret d) (hB : Bueno R)
    (x : R.C G) : Arista (ini R) (fin R) (H2 w R x) (I (fun u => w u ^ 2) - 1) := by
  have cw := h.cont
  have c0 : ∀ l : Fin d × R.V, Continuous (fun p : (R.V → G) × G =>
      w (p.1 l.2 * p.2 * (p.1 (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹) * w (p.2 * (x l.1 l.2)⁻¹)) := fun l =>
    (h.c (by fun_prop)).mul (h.c (by fun_prop))
  have cA : ∀ a b : G, Continuous (fun u => w (a * u * b)) := fun a b => h.c (by fun_prop)
  have cB : ∀ b : G, Continuous (fun u => w (u * b)) := fun b => h.c (by fun_prop)
  have as : ∀ a u b c : G, a * u * b * c = a * u * (b * c) := fun a u b c => by simp [mul_assoc]
  constructor
  · intro l; exact (cI (F := fun (g : R.V → G) u => _) (c0 l)).sub continuous_const
  · intro l g
    -- H = ∫ (w-1)(w-1)
    set a := g l.2
    set b := (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹
    set c := (x l.1 l.2)⁻¹
    have e : H2 w R x l g = I (fun u => (w (a * u * b) - 1) * (w (u * c) - 1)) := by
      have : (fun u => (w (a * u * b) - 1) * (w (u * c) - 1))
          = fun u => (w (a * u * b) * w (u * c) - w (a * u * b)) - (w (u * c) - 1) := by ext u; ring
      rw [this, I_sub (((cA a b).mul (cB c)).sub (cA a b)) ((cB c).sub continuous_const),
        I_sub ((cA a b).mul (cB c)) (cA a b), I_sub (cB c) continuous_const, I_dos cw, I_right c cw, hn, I_const]
      simp only [H2, as]; ring
    have sq : ∀ f : G → ℝ, Continuous f → I f = 1 → I (fun u => (f u - 1) ^ 2) = I (fun u => f u ^ 2) - 1 := by
      intro f hf h1
      have : (fun u => (f u - 1) ^ 2) = fun u => (f u ^ 2 - 2 * f u) + 1 := by ext u; ring
      rw [this, I_add ((hf.pow 2).sub (hf.const_mul _)) continuous_const, I_sub (hf.pow 2) (hf.const_mul _),
        I_mul, h1, I_const]; ring
    have q1 := sq _ (cA a b) (by rw [I_dos cw, hn])
    have q2 := sq _ (cB c) (by rw [I_right c cw, hn])
    rw [I_dos (f := fun u => w u ^ 2) (cw.pow 2)] at q1
    rw [I_right c (f := fun u => w u ^ 2) (cw.pow 2)] at q2
    rw [e]
    calc _ ≤ I (fun u => |(w (a * u * b) - 1) * (w (u * c) - 1)|) := I_abs _
      _ ≤ I (fun u => (1/2) * (w (a * u * b) - 1) ^ 2 + (1/2) * (w (u * c) - 1) ^ 2) := by
        refine I_mono (((cA a b).sub continuous_const).mul ((cB c).sub continuous_const)).abs
          (((((cA a b).sub continuous_const).pow 2).const_mul _).add ((((cB c).sub continuous_const).pow 2).const_mul _))
          (fun u => ?_)
        rw [abs_mul, ← sq_abs (w (a * u * b) - 1), ← sq_abs (w (u * c) - 1)]
        nlinarith [sq_nonneg (|w (a * u * b) - 1| - |w (u * c) - 1|)]
      _ = _ := by
        rw [I_add ((((cA a b).sub continuous_const).pow 2).const_mul _) ((((cB c).sub continuous_const).pow 2).const_mul _),
          I_mul, I_mul, q1, q2]; ring
  · intro l g
    have : 0 ≤ I (fun u => w (g l.2 * u * (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹) * w (u * (x l.1 l.2)⁻¹)) :=
      I_nonneg (fun u => mul_nonneg (h.pos _).le (h.pos _).le)
    unfold H2; linarith
  · intro l v hv g a
    have h1 : l.2 ≠ v := fun q => hv (Or.inl q.symm)
    have h2 : R.σ l.1 l.2 ≠ v := fun q => hv (Or.inr q.symm)
    unfold H2; simp only [Pi.mul_apply, ms_ne h1, ms_ne h2, mul_one]
  · intro l v hv g
    have hne := hB.nolazo l.1 l.2
    have key : ∀ f : G → G → ℝ, Continuous (fun p : G × G => f p.1 p.2) → (∀ u, I (fun a => f a u) = 1) →
        I (fun a => I (fun u => f a u * w (u * (x l.1 l.2)⁻¹)) - 1) = 0 := by
      intro f hf hf1
      have c1 : Continuous (fun p : G × G => f p.1 p.2 * w (p.2 * (x l.1 l.2)⁻¹)) := hf.mul (h.c (by fun_prop))
      rw [I_sub (cI (F := fun a u => f a u * w (u * (x l.1 l.2)⁻¹)) c1) continuous_const,
        I_swap (F := fun a u => f a u * w (u * (x l.1 l.2)⁻¹)) c1, I_const]
      simp only [I_mul', hf1, one_mul]
      rw [I_right _ cw, hn, sub_self]
    rcases hv with hv | hv
    · have hv' : v = l.2 := hv
      subst hv'
      have := key (fun a u => w (g l.2 * a * u * (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹)) (h.c (by fun_prop)) (fun u => by
        have : ∀ a, g l.2 * a * u * (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹
          = g l.2 * a * (u * (g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹) := fun a => by simp [mul_assoc]
        simp only [this]; rw [I_dos cw, hn])
      rw [← this]; congr 1; ext a
      simp only [H2, Pi.mul_apply, ms_self, ms_ne hne, mul_one]
    · have hv' : v = R.σ l.1 l.2 := hv
      subst hv'
      have := key (fun a u => w (g l.2 * u * (g (R.σ l.1 l.2) * a)⁻¹ * (x l.1 l.2)⁻¹)) (h.c (by fun_prop)) (fun u => by
        have : ∀ a, g l.2 * u * (g (R.σ l.1 l.2) * a)⁻¹ * (x l.1 l.2)⁻¹
          = (fun b => g l.2 * u * b * ((g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹)) a⁻¹ := fun a => by simp [mul_assoc]
        simp only [this]
        rw [I_inv (f := fun b => w (g l.2 * u * b * ((g (R.σ l.1 l.2))⁻¹ * (x l.1 l.2)⁻¹))) (h.c (by fun_prop)),
          I_dos cw, hn])
      rw [← this]; congr 1; ext a
      simp only [H2, Pi.mul_apply, ms_self, ms_ne hne.symm, mul_one]

/-- ∫ E^2 dy = ∫ ∏ (1+H) dg -/
theorem E2_eq (h : Peso w) (R : Ret d) (x : R.C G) :
    I (fun y => E w R x y ^ 2) = I (Pr (H2 w R x) Finset.univ) := by
  have hE := E_cont h R; have hW := W_cont h R
  have e1 : I (fun y => E w R x y ^ 2) = I (fun y => W w R x y * E w R x y) := by
    rw [← E_inv h R x (f := fun y => E w R x y) (hE.c continuous_const continuous_id) (fun g y => E_act h R x y g)]
    congr 1; ext y; ring
  have e2 : (fun y => W w R x y * E w R x y) = fun y => I (fun g => W w R x y * W w R x (act R g y)) := by
    ext y; rw [E_eq, I_mul]
  rw [e1, e2, I_swap (F := fun y g => W w R x y * W w R x (act R g y))
    ((hW.c continuous_const continuous_fst).mul
      (hW.c continuous_const ((act_cont R).comp (continuous_snd.prodMk continuous_fst))))]
  congr 1; ext g
  let F : Fin d → R.V → G → ℝ := fun i v u => w (g v * u * (g (R.σ i v))⁻¹ * (x i v)⁻¹) * w (u * (x i v)⁻¹)
  have e3 : (fun y => W w R x y * W w R x (act R g y)) = fun y : Fin d → R.V → G => ∏ v, ∏ i, F i v (y i v) := by
    ext y; unfold W act
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => mul_comm _ _)
  rw [e3, I_conf F]
  unfold Pr
  rw [Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun v _ => ?_))
  simp only [H2, F]; ring

theorem rho_red (h : Peso w) (hn : I w = 1) (R : Ret d) (hB : Bueno R) {z : ℝ} (hz : I (fun u => w u ^ 2) - 1 ≤ z)
    {A : ℝ} (hA : ((d * Fintype.card R.V : ℕ) : ℝ) * (((2 * d - 1 : ℕ) : ℝ)^3 * z^4) ≤ A) (hA1 : A < 1) :
    Rho w R (1 / (1 - A)) := by
  classical
  intro x
  have z0 : 0 ≤ I (fun u => w u ^ 2) - 1 := by
    have := I_cs (f := w) (g := fun _ => 1) h.cont continuous_const
    simp only [mul_one, hn, one_pow, I_const] at this; linarith
  have card : Fintype.card (Fin d × R.V) = d * Fintype.card R.V := by simp
  set z' := I (fun u => w u ^ 2) - 1
  have h4 : z' ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ z0 hz 4
  have hA' : (Fintype.card (Fin d × R.V) : ℝ) * (((2 * d - 1 : ℕ) : ℝ)^3 * z'^4) ≤ A := by
    rw [card]; refine le_trans ?_ hA; gcongr
  have := cota_grafo (grafo_red R hB) (arista_red h hn R hB x) z0 (lt_of_le_of_lt hA' hA1) Finset.univ
  rw [E2_eq h R x]
  have p : 0 ≤ I (Pr (H2 w R x) Finset.univ) := I_nonneg (Pr_nn (arista_red h hn R hB x) _)
  rw [le_div_iff₀ (by linarith)]
  nlinarith
end Ym
