import Ym.Red
import Ym.Grafo
/-! La semilla: comparacion de Z en lados 2 y 4 de la primera direccion, en cualquier dimension. -/
open Function
namespace Ym
variable {G : Type} [GC G] {d : ℕ}

/-- los desplazamientos conmutan -/
def Conm (R : Ret d) : Prop := ∀ i j v, R.σ i (R.σ j v) = R.σ j (R.σ i v)
/-- nucleo de tipo positivo -/
def Def (w : G → ℝ) : Prop := ∀ (d : ℕ) (R : Ret d) (F : R.C G → ℝ), Continuous F →
  0 ≤ I (fun x => I (fun y => F x * F y * ∏ v, ∏ i, w (y i v * (x i v)⁻¹)))

/-- transformacion gauge -/
def act (R : Ret d) (g : R.V → G) (y : R.C G) : R.C G := fun i v => g v * y i v * (g (R.σ i v))⁻¹

theorem act_cont (R : Ret d) : Continuous (fun p : (R.V → G) × R.C G => act R p.1 p.2) := by
  unfold act; fun_prop
theorem I_act (R : Ret d) (g : R.V → G) {f : R.C G → ℝ} (hf : Continuous f) :
    I (fun y => f (act R g y)) = I f := by
  have h1 := I_left (H := R.C G) (fun _ v => g v) (fun y => f (y * fun i v => (g (R.σ i v))⁻¹))
  have h2 := I_right (H := R.C G) (fun i v => (g (R.σ i v))⁻¹) hf
  rw [← h2, ← h1]; rfl

theorem plaq_act (R : Ret d) (hR : Conm R) (g : R.V → G) (y : R.C G) (v : R.V) (i j : Fin d) :
    plaq R (act R g y) v i j = g v * plaq R y v i j * (g v)⁻¹ := by
  unfold plaq act; rw [hR j i v]; simp [mul_assoc]

theorem M_act {w : G → ℝ} (h : Peso w) (R : Ret d) (hR : Conm R) (g : R.V → G) (y : R.C G) :
    M w R (act R g y) = M w R y := by
  unfold M
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_)))
  rw [plaq_act R hR, h.cyc]; simp

/-- peso temporal sin promediar -/
def W (w : G → ℝ) (R : Ret d) (x y : R.C G) : ℝ := ∏ v, ∏ i, w (y i v * (x i v)⁻¹)
theorem W_cont {w : G → ℝ} (h : Peso w) (R : Ret d) : Nu (W (G := G) w R) :=
  continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => h.c (by fun_prop)))
theorem E_eq (w : G → ℝ) (R : Ret d) (x y : R.C G) : E w R x y = I (fun g => W w R x (act R g y)) := rfl

theorem E_act {w : G → ℝ} (h : Peso w) (R : Ret d) (x y : R.C G) (g : R.V → G) :
    E w R x (act R g y) = E w R x y := by
  rw [E_eq, E_eq, ← I_right g (f := fun k => W w R x (act R k y))
    ((W_cont h R).c continuous_const ((act_cont R).comp (continuous_id.prodMk continuous_const)))]
  congr 1; ext k; congr 1; unfold act; ext i v; simp [mul_assoc]

theorem W_norm {w : G → ℝ} (h : Peso w) (hn : I w = 1) (R : Ret d) (x : R.C G) :
    I (fun y => W w R x y) = 1 := by
  unfold W
  rw [I_conf (fun i v u => w (u * (x i v)⁻¹))]
  exact Finset.prod_eq_one (fun v _ => Finset.prod_eq_one (fun i _ => by rw [I_right _ h.cont, hn]))
theorem W_sim {w : G → ℝ} (h : Peso w) (R : Ret d) : Sim (W (G := G) w R) := by
  intro x y; unfold W
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [← h.inv]; simp

/-- integrar en y contra una funcion invariante gauge quita el promedio -/
theorem E_inv {w : G → ℝ} (h : Peso w) (R : Ret d) (x : R.C G) {f : R.C G → ℝ} (hf : Continuous f)
    (hi : ∀ g y, f (act R g y) = f y) : I (fun y => E w R x y * f y) = I (fun y => W w R x y * f y) := by
  have c : Continuous (fun p : R.C G × (R.V → G) => W w R x (act R p.2 p.1) * f p.1) :=
    ((W_cont h R).c continuous_const ((act_cont R).comp (continuous_snd.prodMk continuous_fst))).mul
      (hf.comp continuous_fst)
  have e1 : (fun y => E w R x y * f y) = fun y => I (fun g => W w R x (act R g y) * f y) := by
    ext y; rw [E_eq, I_mul']
  rw [e1, I_swap (F := fun y g => W w R x (act R g y) * f y) c]
  have e2 : ∀ g, I (fun y => W w R x (act R g y) * f y) = I (fun y => W w R x y * f y) := by
    intro g
    rw [← I_act R g (f := fun y => W w R x y * f y) (((W_cont h R).c continuous_const continuous_id).mul hf)]
    congr 1; ext y; rw [hi g y]
  simp only [e2, I_const]

theorem E_norm {w : G → ℝ} (h : Peso w) (hn : I w = 1) (R : Ret d) (x : R.C G) :
    I (fun y => E w R x y) = 1 := by
  have := E_inv h R x (f := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at this; rw [this, W_norm h hn]

/-- ∫ E(x,y)^2 dy ≤ ρ para todo x -/
def Rho (w : G → ℝ) (R : Ret d) (ρ : ℝ) : Prop := ∀ x : R.C G, I (fun y => E w R x y ^ 2) ≤ ρ

/-- desigualdad de Cauchy-Schwarz para una forma bilineal -/
theorem cs2 {X : Type} [GC X] {A : X → X → ℝ} (hA : Nu A) {v : X → ℝ} (hv : Continuous v) :
    I (fun x => I (fun y => A x y * v y) * v x) ^ 2
      ≤ I (fun x => I (fun y => A x y ^ 2)) * I (fun x => v x ^ 2) ^ 2 := by
  have cu : Continuous (fun x => I (fun y => A x y * v y)) :=
    cI (F := fun x y => A x y * v y) (Continuous.mul hA (hv.comp continuous_snd))
  have c2 : Continuous (fun x => I (fun y => A x y ^ 2)) := cI (F := fun x y => A x y ^ 2) (Continuous.pow hA 2)
  have h1 := I_cs cu hv
  have h2 : I (fun x => I (fun y => A x y * v y) ^ 2) ≤ I (fun x => I (fun y => A x y ^ 2)) * I (fun x => v x ^ 2) := by
    rw [← I_mul']
    exact I_mono (cu.pow 2) (c2.mul_const _) (fun x => I_cs (hA.c continuous_const continuous_id) hv)
  have h3 : 0 ≤ I (fun x => v x ^ 2) := I_nonneg (fun x => sq_nonneg _)
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

/-! ### Un nucleo √M E √M en abstracto -/
section abstracto
variable {X : Type} [GC X] {M : X → ℝ} {E : X → X → ℝ}

noncomputable def KK (M : X → ℝ) (E : X → X → ℝ) (x y : X) : ℝ := √(M x) * E x y * √(M y)

theorem KK_cont (hM : Continuous M) (hE : Nu E) : Nu (KK M E) :=
  ((Real.continuous_sqrt.comp (hM.comp continuous_fst)).mul hE).mul (Real.continuous_sqrt.comp (hM.comp continuous_snd))
theorem KK_sim (sE : Sim E) : Sim (KK M E) := by intro x y; unfold KK; rw [sE x y]; ring

/-- ∫∫ M M F ≤ c ∫ M^2 si ∫ F(x,·) ≤ c, con F ≥ 0 simetrica -/
theorem sim_cota (hM : Continuous M) {F : X → X → ℝ} {c : ℝ} (hF : Nu F) (sF : Sim F)
    (F0 : ∀ x y, 0 ≤ F x y) (hc : ∀ x, I (F x) ≤ c) :
    I (fun x => I (fun y => M x * M y * F x y)) ≤ c * I (fun x => M x ^ 2) := by
  have cMf : Continuous (fun p : X × X => M p.1) := hM.comp continuous_fst
  have cMs : Continuous (fun p : X × X => M p.2) := hM.comp continuous_snd
  have c1 : Nu (fun x y => M x * M y * F x y) := (cMf.mul cMs).mul hF
  have c2 : Nu (fun x y => M x ^ 2 * F x y) := (cMf.pow 2).mul hF
  have c3 : Nu (fun x y => M y ^ 2 * F x y) := (cMs.pow 2).mul hF
  have c4 : Nu (fun x y => (1/2) * (M x ^ 2 * F x y) + (1/2) * (M y ^ 2 * F x y)) :=
    (Continuous.const_mul c2 _).add (Continuous.const_mul c3 _)
  have cF : Continuous (fun x => I (F x)) := cI (F := F) hF
  have cM2 : Continuous (fun x => M x ^ 2) := hM.pow 2
  have h1 : I (fun x => I (fun y => M x * M y * F x y))
      ≤ I (fun x => I (fun y => (1/2) * (M x ^ 2 * F x y) + (1/2) * (M y ^ 2 * F x y))) := by
    refine I_mono (cI (F := fun x y => M x * M y * F x y) c1) (cI (F := fun x y => (1/2) * (M x ^ 2 * F x y) + (1/2) * (M y ^ 2 * F x y)) c4) (fun x => ?_)
    refine I_mono (c1.c continuous_const continuous_id) (c4.c continuous_const continuous_id) (fun y => ?_)
    have := mul_nonneg (sq_nonneg (M x - M y)) (F0 x y)
    nlinarith
  have e2 : ∀ x, I (fun y => M x ^ 2 * F x y) = M x ^ 2 * I (F x) := fun x => I_mul _ _
  have e3 : I (fun x => I (fun y => M y ^ 2 * F x y)) = I (fun x => M x ^ 2 * I (F x)) := by
    rw [I_swap (F := fun x y => M y ^ 2 * F x y) c3]
    congr 1; ext y; rw [I_mul]; congr 1; exact congrArg I (funext (fun x => sF x y))
  have e4 : I (fun x => I (fun y => (1/2) * (M x ^ 2 * F x y) + (1/2) * (M y ^ 2 * F x y)))
      = I (fun x => M x ^ 2 * I (F x)) := by
    have : ∀ x, I (fun y => (1/2) * (M x ^ 2 * F x y) + (1/2) * (M y ^ 2 * F x y))
        = (1/2) * (M x ^ 2 * I (F x)) + (1/2) * I (fun y => M y ^ 2 * F x y) := by
      intro x
      have k2 : Continuous (fun y => (1/2) * (M x ^ 2 * F x y)) := (c2.c continuous_const continuous_id).const_mul _
      have k3 : Continuous (fun y => (1/2) * (M y ^ 2 * F x y)) := (c3.c continuous_const continuous_id).const_mul _
      rw [I_add k2 k3, I_mul, e2, I_mul]
    simp only [this]
    rw [I_add ((cM2.mul cF).const_mul _) ((cI (F := fun x y => M y ^ 2 * F x y) c3).const_mul _), I_mul, I_mul, e3]; ring
  calc _ ≤ _ := h1
    _ = _ := e4
    _ ≤ I (fun x => M x ^ 2 * c) :=
      I_mono (cM2.mul cF) (cM2.mul_const _) (fun x => mul_le_mul_of_nonneg_left (hc x) (sq_nonneg _))
    _ = _ := by rw [I_mul']; ring

/-- la forma a = ∫∫ M E M -/
noncomputable def aa (M : X → ℝ) (E : X → X → ℝ) : ℝ := I (fun x => M x * I (fun y => E x y * M y))

theorem aa_cuatro (hM : Continuous M) (M0 : ∀ x, 0 < M x) (hE : Nu E) (sE : Sim E) :
    aa M E ^ 4 ≤ I (fun x => I (fun y => comp (KK M E) (KK M E) x y ^ 2)) * I M ^ 4 := by
  have hK := KK_cont hM hE
  have sK := KK_sim (M := M) sE
  let v : X → ℝ := fun x => √(M x)
  have hv : Continuous v := Real.continuous_sqrt.comp hM
  have v2 : ∀ x, v x ^ 2 = M x := fun x => Real.sq_sqrt (M0 x).le
  have v2' : I (fun x => v x ^ 2) = I M := congrArg I (funext v2)
  let u : X → ℝ := fun x => I (fun y => KK M E x y * v y)
  have hu : Continuous u := cI (F := fun x y => KK M E x y * v y) (Continuous.mul hK (hv.comp continuous_snd))
  have hu2 : ∀ x, u x = v x * I (fun y => E x y * M y) := by
    intro x; simp only [u]; rw [← I_mul]; congr 1; ext y
    rw [← v2 y]; simp only [v, KK]; ring
  have s1 : aa M E ^ 2 ≤ I M * I (fun x => u x ^ 2) := by
    have := I_cs hv hu
    have e1 : I (fun x => v x * u x) = aa M E := by
      unfold aa; congr 1; ext x; rw [hu2, ← v2 x]; ring
    rwa [e1, v2'] at this
  have s2 : I (fun x => u x ^ 2) ^ 2 ≤ I (fun x => I (fun y => comp (KK M E) (KK M E) x y ^ 2)) * I M ^ 2 := by
    have := cs2 (hK.comp hK) hv
    rw [v2'] at this
    have e4 : ∀ x, I (fun y => comp (KK M E) (KK M E) x y * v y) = I (fun z => KK M E x z * u z) := by
      intro x
      have e : (fun y => comp (KK M E) (KK M E) x y * v y) = fun y => I (fun z => KK M E x z * KK M E z y * v y) := by
        ext y; unfold comp; rw [I_mul']
      rw [e, I_swap (F := fun y z => KK M E x z * KK M E z y * v y)
        (((hK.c continuous_const continuous_snd).mul (hK.c continuous_snd continuous_fst)).mul (hv.comp continuous_fst))]
      congr 1; ext z; simp only [u]; rw [← I_mul]; congr 1; ext y; ring
    have e3 : I (fun x => I (fun y => comp (KK M E) (KK M E) x y * v y) * v x) = I (fun x => u x ^ 2) := by
      have c3 : Nu (fun x z => v x * (KK M E x z * u z)) :=
        (hv.comp continuous_fst).mul (Continuous.mul hK (hu.comp continuous_snd))
      have e5 : (fun x => I (fun y => comp (KK M E) (KK M E) x y * v y) * v x)
          = fun x => I (fun z => v x * (KK M E x z * u z)) := by
        ext x; rw [e4 x, I_mul]; ring
      rw [e5, I_swap (F := fun x z => v x * (KK M E x z * u z)) c3]
      congr 1; ext z
      have : (fun x => v x * (KK M E x z * u z)) = fun x => (KK M E z x * v x) * u z := by
        ext x; rw [sK x z]; ring
      rw [this, I_mul']; simp only [u]; ring
    rwa [e3] at this
  have m0 : 0 ≤ I M := I_nonneg (fun x => (M0 x).le)
  calc aa M E ^ 4 = (aa M E ^ 2) ^ 2 := by ring
    _ ≤ (I M * I (fun x => u x ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) s1 2
    _ = I M ^ 2 * I (fun x => u x ^ 2) ^ 2 := by ring
    _ ≤ I M ^ 2 * _ := mul_le_mul_of_nonneg_left s2 (sq_nonneg _)
    _ = _ := by ring

theorem KK_sq (M0 : ∀ x, 0 < M x) (x y : X) : KK M E x y ^ 2 = M x * M y * E x y ^ 2 := by
  unfold KK; rw [mul_pow, mul_pow, Real.sq_sqrt (M0 x).le, Real.sq_sqrt (M0 y).le]; ring

theorem dos_uno (hM : Continuous M) (M0 : ∀ x, 0 < M x) (hE : Nu E) (sE : Sim E) {ρ : ℝ}
    (hE1 : ∀ x, I (fun y => E x y) = 1) (hρ : ∀ x, I (fun y => E x y ^ 2) ≤ ρ) :
    I (fun x => I (fun y => KK M E x y ^ 2)) ≤ 2 * aa M E - I M ^ 2 + (ρ - 1) * I (fun x => M x ^ 2) := by
  have cMf : Continuous (fun p : X × X => M p.1) := hM.comp continuous_fst
  have cMs : Continuous (fun p : X × X => M p.2) := hM.comp continuous_snd
  have cE : ∀ x, Continuous (fun y => E x y) := fun x => hE.c continuous_const continuous_id
  have cEM : Continuous (fun x => I (fun y => E x y * M y)) := cI (F := fun x y => E x y * M y) (Continuous.mul hE cMs)
  have cq : Nu (fun x y => (E x y - 1) ^ 2) := (Continuous.sub hE continuous_const).pow 2
  have hq := sim_cota hM (F := fun x y => (E x y - 1) ^ 2) (c := ρ - 1) cq (fun x y => by
      simp only []; rw [sE x y]) (fun x y => sq_nonneg _) (fun x => by
    have e : (fun y => (E x y - 1) ^ 2) = fun y => (E x y ^ 2 - 2 * E x y) + 1 := by ext y; ring
    change I (fun y => (E x y - 1) ^ 2) ≤ ρ - 1
    rw [e, I_add (((cE x).pow 2).sub ((cE x).const_mul _)) continuous_const,
      I_sub ((cE x).pow 2) ((cE x).const_mul _), I_mul, hE1 x, I_const]
    linarith [hρ x])
  have e1 : ∀ x, I (fun y => KK M E x y ^ 2)
      = (2 * (M x * I (fun y => E x y * M y)) - M x * I M) + I (fun y => M x * M y * (E x y - 1) ^ 2) := by
    intro x
    have : (fun y => KK M E x y ^ 2) = fun y =>
        ((2 * M x) * (E x y * M y) - M x * M y) + M x * M y * (E x y - 1) ^ 2 := by
      ext y; rw [KK_sq M0]; ring
    rw [this, I_add ((((cE x).mul hM).const_mul _).sub (hM.const_mul _))
        ((hM.const_mul _).mul (((cE x).sub continuous_const).pow 2)),
      I_sub (((cE x).mul hM).const_mul _) (hM.const_mul _), I_mul, I_mul]; ring
  simp only [e1]
  rw [I_add (((hM.mul cEM).const_mul _).sub (hM.mul_const _))
      (cI (F := fun x y => M x * M y * (E x y - 1) ^ 2) ((cMf.mul cMs).mul cq)),
    I_sub ((hM.mul cEM).const_mul _) (hM.mul_const _), I_mul, I_mul']
  unfold aa; linarith

theorem dos_dos (hM : Continuous M) (M0 : ∀ x, 0 < M x) (hE : Nu E) (sE : Sim E) {ρ : ℝ}
    (hρ : ∀ x, I (fun y => E x y ^ 2) ≤ ρ) :
    I (fun x => I (fun y => KK M E x y ^ 2)) ≤ ρ * I (fun x => M x ^ 2) := by
  simp only [KK_sq M0]
  exact sim_cota hM (F := fun x y => E x y ^ 2) (Continuous.pow hE 2) (fun x y => by simp only []; rw [sE x y])
    (fun x y => sq_nonneg _) hρ

/-- a ≥ (∫M)^2 si la forma W es de tipo positivo y esta normalizada -/
theorem aa_inf (hM : Continuous M) {W : X → X → ℝ} (hW : Nu W) (sW : Sim W)
    (hW1 : ∀ x, I (fun y => W x y) = 1)
    (h0 : 0 ≤ I (fun x => I (fun y => (M x - I M) * (M y - I M) * W x y))) : I M ^ 2 ≤ aa M W := by
  have cMs : Continuous (fun p : X × X => M p.2) := hM.comp continuous_snd
  have cW : ∀ x, Continuous (fun y => W x y) := fun x => hW.c continuous_const continuous_id
  have cWM : Continuous (fun x => I (fun y => W x y * M y)) := cI (F := fun x y => W x y * M y) (Continuous.mul hW cMs)
  have hWM : I (fun x => I (fun y => W x y * M y)) = I M := by
    rw [I_swap (F := fun x y => W x y * M y) (Continuous.mul hW cMs)]
    simp only [I_mul']
    have : ∀ y, I (fun x => W x y) = 1 := fun y => by
      rw [← hW1 y]; exact congrArg I (funext (fun x => sW x y))
    simp only [this, one_mul]
  generalize hm : I M = m at *
  have e : ∀ x, I (fun y => (M x - m) * (M y - m) * W x y)
      = M x * I (fun y => W x y * M y) - m * I (fun y => W x y * M y) - (M x * m - m * m) := by
    intro x
    have e1 : (fun y => (M x - m) * (M y - m) * W x y)
        = fun y => (M x - m) * (W x y * M y) - ((M x - m) * m) * W x y := by ext y; ring
    rw [e1, I_sub (((cW x).mul hM).const_mul _) ((cW x).const_mul _), I_mul, I_mul, hW1 x]; ring
  simp only [e] at h0
  rw [I_sub ((hM.mul cWM).sub (cWM.const_mul _)) ((hM.mul_const _).sub continuous_const),
    I_sub (hM.mul cWM) (cWM.const_mul _), I_sub (hM.mul_const _) continuous_const, I_mul, I_mul', I_const,
    hWM, hm] at h0
  unfold aa; linarith
end abstracto

/-- todo lo que hace falta de una rebanada: m = Z(R), a, t2 = Z(2,R), t4 = Z(4,R) -/
theorem rebanada {w : G → ℝ} (h : Peso w) (hn : I w = 1) (hd : Def w) (R : Ret d) (hR : Conm R)
    {ρ : ℝ} (hρ : Rho w R ρ) :
    ∃ a : ℝ, Z w R ^ 2 ≤ a ∧ a ^ 4 ≤ Z w (Ret.cons 4 R) * Z w R ^ 4 ∧
      Z w (Ret.cons 2 R) ≤ 2 * a - Z w R ^ 2 + (ρ - 1) * I (fun x => M w R x ^ 2) ∧
      Z w (Ret.cons 2 R) ≤ ρ * I (fun x => M w R x ^ 2) := by
  have hM := M_cont h R
  have M0 := M_pos h R
  have hE := E_cont h R
  have sE := E_sim h R
  have hK := K_cont h R
  have sK := K_sim h R
  have t2 : Z w (Ret.cons 2 R) = I (fun x => I (fun y => KK (M w R) (E w R) x y ^ 2)) := by
    rw [show Z w (Ret.cons 2 R) = tr (Kp (K w R) 1) from Z_cons h R 0]
    exact tr_sq sK
  have t4 : Z w (Ret.cons 4 R)
      = I (fun x => I (fun y => comp (KK (M w R) (E w R)) (KK (M w R) (E w R)) x y ^ 2)) := by
    rw [show Z w (Ret.cons 4 R) = tr (Kp (K w R) 3) from Z_cons h R 2]
    have e := kp_add hK 1 1
    rw [show Kp (K w R) 3 = comp (Kp (K w R) 1) (Kp (K w R) 1) from e.symm]
    exact tr_sq (fun x y => comp_flip sK sK x y)
  have aW : aa (M w R) (E w R) = aa (M w R) (W w R) := by
    unfold aa; congr 1; ext x; rw [E_inv h R x hM (fun g y => M_act h R hR g y)]
  refine ⟨aa (M w R) (E w R), ?_, ?_, ?_, ?_⟩
  · rw [aW]
    exact aa_inf hM (W_cont h R) (W_sim h R) (W_norm h hn R)
      (hd d R (fun x => M w R x - I (M w R)) (hM.sub continuous_const))
  · rw [t4]; exact aa_cuatro hM M0 hE sE
  · rw [t2]; exact dos_uno hM M0 hE sE (E_norm h hn R) hρ
  · rw [t2]; exact dos_dos hM M0 hE sE hρ

/-- inferior: Z(4,R) ≥ Z(R)^4 -/
theorem inferior {w : G → ℝ} (h : Peso w) (hn : I w = 1) (hd : Def w) (R : Ret d) (hR : Conm R)
    {ρ : ℝ} (hρ : Rho w R ρ) : Z w R ^ 4 ≤ Z w (Ret.cons 4 R) := by
  obtain ⟨a, h1, h2, -⟩ := rebanada h hn hd R hR hρ
  have m0 := Z_pos h R
  have h3 : (Z w R ^ 2) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (sq_nonneg _) h1 4
  have h4 : Z w R ^ 4 * Z w R ^ 4 ≤ Z w (Ret.cons 4 R) * Z w R ^ 4 := by
    calc _ = (Z w R ^ 2) ^ 4 := by ring
      _ ≤ _ := h3.trans h2
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- superior: Z(4,R) ≤ (ρ ∫ M^2)^2 -/
theorem superior {w : G → ℝ} (h : Peso w) (hn : I w = 1) (hd : Def w) (R : Ret d) (hR : Conm R)
    {ρ : ℝ} (hρ : Rho w R ρ) : Z w (Ret.cons 4 R) ≤ (ρ * I (fun x => M w R x ^ 2)) ^ 2 := by
  obtain ⟨a, -, -, -, h1⟩ := rebanada h hn hd R hR hρ
  have hK := K_cont h R
  have s := submult hK (K_sim h R)
  have e4 : tr (comp (comp (K w R) (K w R)) (comp (K w R) (K w R))) = Z w (Ret.cons 4 R) := by
    rw [show Z w (Ret.cons 4 R) = tr (Kp (K w R) 3) from Z_cons h R 2]
    congr 1; exact kp_add hK 1 1
  have e2 : tr (comp (K w R) (K w R)) = Z w (Ret.cons 2 R) := (Z_cons h R 0).symm
  rw [e4, e2] at s
  exact s.trans (pow_le_pow_left₀ (Z_pos h _).le h1 2)

/-- la semilla: si (ρ-1) ∫M^2 ≤ q (∫M)^2 entonces Z(2,R)^2 ≤ (1+q)^2 Z(4,R) -/
theorem semilla_gen {w : G → ℝ} (h : Peso w) (hn : I w = 1) (hd : Def w) (R : Ret d) (hR : Conm R)
    {ρ q : ℝ} (hρ : Rho w R ρ) (hq0 : 0 ≤ q) (hq : (ρ - 1) * I (fun x => M w R x ^ 2) ≤ q * Z w R ^ 2) :
    Z w (Ret.cons 2 R) ^ 2 ≤ (1 + q) ^ 2 * Z w (Ret.cons 4 R) := by
  obtain ⟨a, h1, h2, h3, -⟩ := rebanada h hn hd R hR hρ
  have m0 := Z_pos h R
  have t0 := Z_pos h (Ret.cons 2 R)
  set m := Z w R
  set t2 := Z w (Ret.cons 2 R)
  set t4 := Z w (Ret.cons 4 R)
  have mm : 0 < m ^ 2 := by positivity
  have h4 : t2 * m ^ 2 ≤ a ^ 2 * (1 + q) := by
    have b1 : t2 ≤ 2 * a - m ^ 2 + q * m ^ 2 := by linarith
    have b2 := mul_le_mul_of_nonneg_right b1 mm.le
    have b3 : m ^ 2 * m ^ 2 ≤ a ^ 2 := by nlinarith
    have b4 := mul_le_mul_of_nonneg_left b3 hq0
    nlinarith [sq_nonneg (a - m ^ 2)]
  have h5 : (t2 * m ^ 2) ^ 2 ≤ (a ^ 2 * (1 + q)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 : t2 ^ 2 * m ^ 4 ≤ ((1 + q) ^ 2 * t4) * m ^ 4 := by
    calc _ = (t2 * m ^ 2) ^ 2 := by ring
      _ ≤ _ := h5
      _ = (1 + q) ^ 2 * a ^ 4 := by ring
      _ ≤ (1 + q) ^ 2 * (t4 * m ^ 4) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h6 (by positivity)
end Ym
