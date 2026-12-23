import Ym.Nucleo
/-! La red de Wilson periodica en cualquier dimension, su funcion de particion, la simetria entre
direcciones y el corte en rebanadas (matriz de transferencia). -/
open Function
namespace Ym
variable {G : Type} [GC G]

/-- red periodica: sitios y desplazamiento en cada direccion -/
structure Ret (d : ℕ) where
  V : Type
  [ft : Fintype V]
  σ : Fin d → V → V
attribute [instance] Ret.ft

variable {d : ℕ}
/-- configuracion: un elemento de G por enlace (direccion, sitio) -/
abbrev Ret.C (R : Ret d) (G : Type) := Fin d → R.V → G

/-- producto de enlaces alrededor de la plaqueta (i,j) en v -/
def plaq (R : Ret d) (U : R.C G) (v : R.V) (i j : Fin d) : G :=
  U i v * U j (R.σ i v) * (U i (R.σ j v))⁻¹ * (U j v)⁻¹

/-- peso de Boltzmann de una configuracion: producto sobre plaquetas i<j -/
def M (w : G → ℝ) (R : Ret d) (U : R.C G) : ℝ :=
  ∏ v, ∏ i, ∏ j, if i < j then w (plaq R U v i j) else 1

/-- funcion de particion -/
noncomputable def Z (w : G → ℝ) (R : Ret d) : ℝ := I (M w R)

/-- peso admisible: continuo, positivo, de clase, invariante por inversion -/
structure Peso (w : G → ℝ) : Prop where
  cont : Continuous w
  pos : ∀ x, 0 < w x
  cyc : ∀ a b, w (a * b) = w (b * a)
  inv : ∀ a, w a⁻¹ = w a

theorem Peso.c {w : G → ℝ} (h : Peso w) {Y : Type} [TopologicalSpace Y] {f : Y → G}
    (hf : Continuous f) : Continuous (fun y => w (f y)) := h.cont.comp hf

theorem M_cont {w : G → ℝ} (h : Peso w) (R : Ret d) : Continuous (M (G := G) w R) := by
  unfold M
  refine continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ =>
    continuous_finset_prod _ (fun j _ => ?_)))
  split_ifs
  · exact h.c (by unfold plaq; fun_prop)
  · exact continuous_const

theorem M_pos {w : G → ℝ} (h : Peso w) (R : Ret d) (U : R.C G) : 0 < M w R U := by
  unfold M
  refine Finset.prod_pos (fun v _ => Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => ?_)))
  split_ifs
  · exact h.pos _
  · exact one_pos

theorem Z_pos {w : G → ℝ} (h : Peso w) (R : Ret d) : 0 < Z w R := I_pos (M_cont h R) (M_pos h R)

/-- anade una direccion periodica de lado n -/
@[simps] def Ret.cons (n : ℕ) [NeZero n] (R : Ret d) : Ret (d+1) where
  V := ZMod n × R.V
  σ := Fin.cons (fun p => (p.1 + 1, p.2)) (fun i p => (p.1, R.σ i p.2))

/-- peso entre dos rebanadas, integrado sobre los enlaces temporales -/
noncomputable def E (w : G → ℝ) (R : Ret d) (x y : R.C G) : ℝ :=
  I (fun g : R.V → G => ∏ v, ∏ i, w (g v * y i v * (g (R.σ i v))⁻¹ * (x i v)⁻¹))

/-- nucleo de la matriz de transferencia -/
noncomputable def K (w : G → ℝ) (R : Ret d) (x y : R.C G) : ℝ :=
  √(M w R x) * E w R x y * √(M w R y)

theorem E_cont {w : G → ℝ} (h : Peso w) (R : Ret d) : Nu (E (G := G) w R) := by
  refine cI (F := fun (p : R.C G × R.C G) (g : R.V → G) =>
    ∏ v, ∏ i, w (g v * p.2 i v * (g (R.σ i v))⁻¹ * (p.1 i v)⁻¹)) ?_
  exact continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => h.c (by fun_prop)))

theorem E_pos {w : G → ℝ} (h : Peso w) (R : Ret d) (x y : R.C G) : 0 < E w R x y :=
  I_pos (continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => h.c (by fun_prop))))
    (fun g => Finset.prod_pos (fun v _ => Finset.prod_pos (fun i _ => h.pos _)))

theorem E_sim {w : G → ℝ} (h : Peso w) (R : Ret d) : Sim (E (G := G) w R) := by
  intro x y
  unfold E
  rw [← I_inv (f := fun g : R.V → G => ∏ v, ∏ i, w (g v * y i v * (g (R.σ i v))⁻¹ * (x i v)⁻¹))
    (continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => h.c (by fun_prop))))]
  congr 1; ext g
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [← h.inv (g⁻¹ v * _ * _ * _), h.cyc (g v * x i v * _)]
  have : ((g⁻¹ v * y i v * (g⁻¹ (R.σ i v))⁻¹ * (x i v)⁻¹))⁻¹
      = (x i v * (g (R.σ i v))⁻¹ * (y i v)⁻¹) * g v := by simp [mul_assoc]
  rw [this, h.cyc, h.cyc ((y i v)⁻¹)]
  simp only [mul_assoc]

theorem K_cont {w : G → ℝ} (h : Peso w) (R : Ret d) : Nu (K (G := G) w R) := by
  have := M_cont h R
  exact ((Real.continuous_sqrt.comp (this.comp continuous_fst)).mul (E_cont h R)).mul
    (Real.continuous_sqrt.comp (this.comp continuous_snd))
theorem K_sim {w : G → ℝ} (h : Peso w) (R : Ret d) : Sim (K (G := G) w R) := by
  intro x y; unfold K; rw [E_sim h R x y]; ring
theorem K_pos {w : G → ℝ} (h : Peso w) (R : Ret d) (x y : R.C G) : 0 < K w R x y :=
  mul_pos (mul_pos (Real.sqrt_pos.2 (M_pos h R x)) (E_pos h R x y)) (Real.sqrt_pos.2 (M_pos h R y))

/-! ### Cambio de red -/
theorem Z_iso {w : G → ℝ} (h : Peso w) {R R' : Ret d} (φ : R.V ≃ R'.V) (π : Equiv.Perm (Fin d))
    (hφ : ∀ i v, φ (R.σ i v) = R'.σ (π i) (φ v)) (hπ : ∀ (F : Fin d → Fin d → ℝ),
      (∀ i j, F i j = F j i) → (∏ i, ∏ j, if i < j then F i j else 1)
        = ∏ i, ∏ j, if i < j then F (π i) (π j) else 1) : Z w R = Z w R' := by
  let Φ : R.C G →* R'.C G :=
    { toFun := fun U i v => U (π.symm i) (φ.symm v), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hs : Surjective Φ := fun U => ⟨fun i v => U (π i) (φ v), by ext i v; simp [Φ]⟩
  have hc : Continuous Φ := by change Continuous (fun (U : R.C G) i v => U (π.symm i) (φ.symm v)); fun_prop
  unfold Z
  rw [← I_hom Φ hc hs (M_cont h R')]
  congr 1; ext U
  unfold M
  rw [← Equiv.prod_comp φ]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [hπ (fun i j => w (plaq R' (Φ U) (φ v) i j)) (fun i j => by
    change w _ = w _
    rw [← h.inv]; congr 1; unfold plaq; simp [mul_assoc])]
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  have : plaq R' (Φ U) (φ v) (π i) (π j) = plaq R U v i j := by
    unfold plaq; simp only [← hφ]; simp [Φ]
  rw [this]

/-! ### Corte en rebanadas -/
theorem cons_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {f : Y → X}
    {g : Y → Fin n → X} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => (Fin.cons (f y) (g y) : Fin (n+1) → X)) := by
  refine continuous_pi (fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using (continuous_apply j).comp hg

/-- separar la primera coordenada -/
theorem I_cons {X : Type} [GC X] {n : ℕ} {f : (Fin (n+1) → X) → ℝ} (hf : Continuous f) :
    I f = I (fun a => I (fun y : Fin n → X => f (Fin.cons a y))) := by
  let Φ : X × (Fin n → X) →* (Fin (n+1) → X) :=
    { toFun := fun p => Fin.cons p.1 p.2
      map_one' := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_mul' := fun p q => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  have hc : Continuous Φ := cons_cont continuous_fst continuous_snd
  have hs : Surjective Φ := fun x => ⟨(x 0, fun j => x j.succ), Fin.cons_self_tail x⟩
  have hfΦ : Continuous (fun x => f (Φ x)) := hf.comp hc
  rw [← I_hom Φ hc hs hf, I_prod hfΦ]; rfl

theorem cadena {X : Type} [GC X] {K : X → X → ℝ} (hK : Nu K) (m : ℕ) :
    ∀ F : X → X → ℝ, Nu F →
    I (fun x : Fin (m+2) → X => (∏ i : Fin (m+1), K (x i.castSucc) (x i.succ)) * F (x 0) (x (Fin.last _)))
      = I (fun a => I (fun b => Kp K m a b * F a b)) := by
  have cc : ∀ (m : ℕ) (F : X → X → ℝ), Nu F → Continuous (fun x : Fin (m+2) → X =>
      (∏ i : Fin (m+1), K (x i.castSucc) (x i.succ)) * F (x 0) (x (Fin.last _))) := fun m F hF =>
    (continuous_finset_prod _ (fun i _ => hK.c (continuous_apply _) (continuous_apply _))).mul
      (hF.c (continuous_apply _) (continuous_apply _))
  induction m with
  | zero =>
    intro F hF
    rw [I_cons (cc 0 F hF)]
    congr 1; ext a
    have hc2 : Continuous (fun y : Fin 1 → X => (∏ i : Fin (0+1),
          K ((Fin.cons a y : Fin 2 → X) i.castSucc) ((Fin.cons a y : Fin 2 → X) i.succ))
          * F ((Fin.cons a y : Fin 2 → X) 0) ((Fin.cons a y : Fin 2 → X) (Fin.last _))) :=
      (cc 0 F hF).comp (cons_cont continuous_const continuous_id)
    rw [I_cons hc2]
    congr 1; ext b
    rw [← I_const (H := Fin 0 → X) (Kp K 0 a b * F a b)]
    congr 1; ext y
    simp [Kp, Fin.last]
  | succ m ih =>
    intro F hF
    rw [I_cons (cc (m+1) F hF)]
    congr 1; ext a
    have hF' : Nu (fun c b => K a c * F a b) :=
      (hK.c continuous_const continuous_fst).mul (hF.c continuous_const continuous_snd)
    have e : (fun y : Fin (m+2) → X => (∏ i : Fin (m+2),
          K ((Fin.cons a y : Fin (m+3) → X) i.castSucc) ((Fin.cons a y : Fin (m+3) → X) i.succ))
          * F ((Fin.cons a y : Fin (m+3) → X) 0) ((Fin.cons a y : Fin (m+3) → X) (Fin.last _)))
        = fun y => (∏ i : Fin (m+1), K (y i.castSucc) (y i.succ)) * (K a (y 0) * F a (y (Fin.last _))) := by
      ext y
      rw [Fin.prod_univ_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
      ring
    rw [e, ih _ hF', I_swap (F := fun c b => Kp K m c b * (K a c * F a b))
      ((hK.kp m).mul hF')]
    congr 1; ext b
    simp only [Kp, comp]; rw [← I_mul']
    congr 1; ext c; ring

/-- producto alrededor de un ciclo de lado m+2 = traza de la potencia -/
theorem ciclo {X : Type} [GC X] {K : X → X → ℝ} (hK : Nu K) (m : ℕ) :
    I (fun x : ZMod (m+2) → X => ∏ t, K (x t) (x (t+1))) = tr (Kp K (m+1)) := by
  have h := cadena hK m (fun a b => K b a) (hK.c continuous_snd continuous_fst)
  have e : tr (Kp K (m+1)) = I (fun a => I (fun b => Kp K m a b * K b a)) := by
    have := kp_add hK m 0
    simp only [Kp, add_zero] at this
    simp only [Kp]; rw [← this]; rfl
  rw [e, ← h]
  have key : ∀ x : Fin (m+2) → X, (∏ t : Fin (m+2), K (x t) (x (t+1)))
      = (∏ i : Fin (m+1), K (x i.castSucc) (x i.succ)) * K (x (Fin.last _)) (x 0) := by
    intro x
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Fin.coeSucc_eq_succ]
    · rw [Fin.last_add_one]
  exact congrArg I (funext key)

theorem I_conf {V : Type} [Fintype V] (f : Fin d → V → G → ℝ) :
    I (fun y : Fin d → V → G => ∏ v, ∏ i, f i v (y i v)) = ∏ v, ∏ i, I (f i v) := by
  have : (fun y : Fin d → V → G => ∏ v, ∏ i, f i v (y i v))
      = fun y => ∏ i, (fun z : V → G => ∏ v, f i v (z v)) (y i) := by ext y; exact Finset.prod_comm
  rw [this, I_pi (H := V → G) (fun i (z : V → G) => ∏ v, f i v (z v)), Finset.prod_comm]
  exact Finset.prod_congr rfl (fun i _ => I_pi _)

theorem M_cons (w : G → ℝ) (R : Ret d) (n : ℕ) [NeZero n] (x : ZMod n → R.C G) (g : ZMod n → R.V → G) :
    M w (Ret.cons n R) (Fin.cons (fun p => g p.1 p.2) (fun i p => x p.1 i p.2))
      = ∏ t, (M w R (x t) * ∏ v, ∏ i, w (g t v * x (t+1) i v * (g t (R.σ i v))⁻¹ * (x t i v)⁻¹)) := by
  unfold M
  change (∏ p : ZMod n × R.V, _) = _
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [Fin.prod_univ_succ, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_succ]
    simp [Fin.succ_lt_succ_iff, plaq, Ret.cons]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_pos, plaq, Ret.cons]

/-- **Corte en rebanadas**: Z del toro de lado n en la primera direccion = Tr K^n, n = m+2 -/
theorem Z_cons {w : G → ℝ} (h : Peso w) (R : Ret d) (m : ℕ) :
    Z w (Ret.cons (m+2) R) = tr (Kp (K w R) (m+1)) := by
  let n := m + 2
  let Φ : (ZMod n → R.C G) × (ZMod n → R.V → G) →* (Ret.cons n R).C G :=
    { toFun := fun q => Fin.cons (fun p => q.2 p.1 p.2) (fun i p => q.1 p.1 i p.2)
      map_one' := by ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_mul' := fun q r => by ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  have hc : Continuous Φ := by
    refine cons_cont (n := d) (X := (Ret.cons n R).V → G)
      (f := fun q : (ZMod n → R.C G) × (ZMod n → R.V → G) => fun p => q.2 p.1 p.2)
      (g := fun q => fun i p => q.1 p.1 i p.2) ?_ ?_
    · exact continuous_pi (fun p => by fun_prop)
    · exact continuous_pi (fun i => continuous_pi (fun p => by fun_prop))
  have hs : Surjective Φ := fun U => ⟨(fun t i v => U i.succ (t, v), fun t v => U 0 (t, v)), by
    ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Φ]⟩
  have hM := M_cont h (Ret.cons n R)
  have hMΦ : Continuous (fun q => M w (Ret.cons n R) (Φ q)) := hM.comp hc
  unfold Z
  rw [← I_hom Φ hc hs hM, I_prod hMΦ, ← ciclo (K_cont h R) m]
  congr 1; ext x
  let F : ZMod n → (R.V → G) → ℝ := fun t g => M w R (x t) * ∏ v, ∏ i,
          w (g v * x (t+1) i v * (g (R.σ i v))⁻¹ * (x t i v)⁻¹)
  have e1 : (fun g : ZMod n → R.V → G => M w (Ret.cons n R) (Φ (x, g)))
      = fun g => ∏ t, F t (g t) := funext (fun g => M_cons w R n x g)
  rw [e1, I_pi F]
  simp only [F, I_mul]
  change (∏ t : ZMod n, M w R (x t) * E w R (x t) (x (t+1))) = ∏ t : ZMod n, K w R (x t) (x (t+1))
  unfold K
  simp only [Finset.prod_mul_distrib]
  have e2 : (∏ t : ZMod n, √(M w R (x (t+1)))) = ∏ t : ZMod n, √(M w R (x t)) :=
    Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) (fun t => √(M w R (x t)))
  rw [e2]
  have e3 : (∏ t : ZMod n, M w R (x t)) = (∏ t : ZMod n, √(M w R (x t))) * ∏ t : ZMod n, √(M w R (x t)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun t _ => (Real.mul_self_sqrt (M_pos h R _).le).symm)
  rw [e3]; ring
end Ym
