import Y22.Caja
/-! Y22, 3: positividad por reflexion a mano. En un lado par, el lazo recto cumple ∫ s(Ω)² φ² ≥ 1/4, y con eso
la cota mejora de n⁴ a n². -/
open Function Ym
namespace Y22

/-! ## Cadenas de nucleos con holonomia -/
section cad
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V]

theorem I_snoc {X : Type} [GC X] {n : ℕ} {f : (Fin (n+1) → X) → ℝ} (hf : Continuous f) :
    I f = I (fun y : Fin n → X => I (fun a => f (Fin.snoc (α := fun _ => X) y a))) := by
  let Φ : (Fin n → X) × X →* (Fin (n+1) → X) :=
    { toFun := fun p => Fin.snoc (α := fun _ => X) p.1 p.2
      map_one' := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_mul' := fun p q => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  have hc : Continuous Φ := by
    refine continuous_pi (fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun p : (Fin n → X) × X => Φ p (Fin.last n)) = fun p => p.2 := by ext p; simp [Φ]
      rw [this]; exact continuous_snd
    · have : (fun p : (Fin n → X) × X => Φ p j.castSucc) = fun p => p.1 j := by ext p; simp [Φ]
      rw [this]; exact (continuous_apply j).comp continuous_fst
  have hs : Surjective Φ := fun x => ⟨(fun j => x j.castSucc, x (Fin.last n)), by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Φ]⟩
  have hfΦ : Continuous (fun x => f (Φ x)) := hf.comp hc
  rw [← I_hom Φ hc hs hf, I_prod hfΦ]; rfl

theorem I_upd (v : V) {f : (V → G) → ℝ} (hf : Continuous f) :
    I f = I (fun u => I (fun b => f (update b v u))) := by
  let Φ : G × (V → G) →* (V → G) :=
    { toFun := fun p => update p.2 v p.1
      map_one' := by ext i; by_cases h : i = v <;> simp [h, update_apply]
      map_mul' := fun p q => by ext i; by_cases h : i = v <;> simp [h, update_apply] }
  have hc : Continuous Φ := continuous_snd.update v continuous_fst
  have hs : Surjective Φ := fun b => ⟨(b v, b), update_eq_self v b⟩
  have hfΦ : Continuous (fun x => f (Φ x)) := hf.comp hc
  rw [← I_hom Φ hc hs hf, I_prod hfΦ]; rfl

/-- nucleo de arista: depende de los dos extremos y de los enlaces que los unen; al recorrerlo al reves los
enlaces se invierten -/
structure Ari (κ : P → (V → G) → P → ℝ) : Prop where
  cont : Continuous (fun x : P × (V → G) × P => κ x.1 x.2.1 x.2.2)
  sim : ∀ p b q, κ q b⁻¹ p = κ p b q

variable {κ : P → (V → G) → P → ℝ} (h : Ari κ) (v : V)
include h

omit [DecidableEq V] in
theorem Ari.c {Y : Type} [TopologicalSpace Y] {f g : Y → P} {b : Y → V → G} (hf : Continuous f) (hb : Continuous b)
    (hg : Continuous g) : Continuous (fun y => κ (f y) (b y) (g y)) := h.cont.comp (hf.prodMk (hb.prodMk hg))

omit h in
/-- nucleo sobre P × G: el segundo lugar lleva la holonomia acumulada en v -/
noncomputable def Kh (κ : P → (V → G) → P → ℝ) (v : V) (x y : P × G) : ℝ :=
  I (fun b => κ x.1 (update b v (x.2⁻¹ * y.2)) y.1)

theorem Kh_cont : Nu (Kh κ v) :=
  cI (F := fun (p : (P × G) × (P × G)) b => κ p.1.1 (update b v (p.1.2⁻¹ * p.2.2)) p.2.1)
    (h.c (by fun_prop) (continuous_snd.update v (by fun_prop)) (by fun_prop))

theorem Kh_sim : Sim (Kh κ v) := by
  intro x y; unfold Kh
  rw [← I_inv (f := fun b => κ y.1 (update b v (y.2⁻¹ * x.2)) x.1)
    (h.c (by fun_prop) (continuous_id.update v (by fun_prop)) (by fun_prop))]
  congr 1; ext b
  rw [← h.sim]; congr 1
  ext i; by_cases hi : i = v
  · subst hi; simp
  · simp [hi]

theorem Kh_mueve (j : ℕ) : ∀ (p q : P) (u u' g : G),
    Kp (Kh κ v) j (p, g * u) (q, g * u') = Kp (Kh κ v) j (p, u) (q, u') := by
  have z : ∀ (p q : P) (u u' g : G), Kh κ v (p, g * u) (q, g * u') = Kh κ v (p, u) (q, u') := by
    intro p q u u' g; unfold Kh; simp [mul_assoc]
  induction j with
  | zero => exact z
  | succ j ih =>
    intro p q u u' g
    change I (fun x => Kh κ v (p, g * u) x * Kp (Kh κ v) j x (q, g * u')) = I (fun x => Kh κ v (p, u) x * Kp (Kh κ v) j x (q, u'))
    rw [← I_left ((1 : P), g)]
    congr 1; ext x
    have : ((1 : P), g) * x = (x.1, g * x.2) := by ext <;> simp
    rw [this, z, ih]

omit h in
/-- producto ordenado de los enlaces en v -/
def hol (v : V) {j : ℕ} (b : Fin j → V → G) : G := (List.ofFn (fun i => b i v)).prod
omit h [Fintype V] [DecidableEq V] in
theorem hol_cons {j : ℕ} (b0 : V → G) (b : Fin j → V → G) : hol v (Fin.cons b0 b : Fin (j+1) → V → G) = b0 v * hol v b := by
  unfold hol; rw [List.ofFn_succ, List.prod_cons]; simp
omit h [Fintype V] [DecidableEq V] in
theorem hol_snoc {j : ℕ} (b : Fin j → V → G) (b1 : V → G) :
    hol v (Fin.snoc (α := fun _ => V → G) b b1 : Fin (j+1) → V → G) = hol v b * b1 v := by
  unfold hol; rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]; simp
omit h [Fintype V] [DecidableEq V] in
theorem hol_cont {j : ℕ} : Continuous (fun b : Fin j → V → G => hol v b) := by
  induction j with
  | zero => simp only [hol, List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ j ih =>
    have : (fun b : Fin (j+1) → V → G => hol v b) = fun b => b 0 v * hol v (fun i => b i.succ) := by
      ext b; unfold hol; rw [List.ofFn_succ, List.prod_cons]
    rw [this]; exact (by fun_prop : Continuous (fun b : Fin (j+1) → V → G => b 0 v)).mul (ih.comp (by fun_prop))

/-- integrar un enlace entero = holonomia por K̂ -/
theorem un_paso (p q : P) (u : G) {F : G → ℝ} (hF : Continuous F) :
    I (fun b => κ p b q * F (u * b v)) = I (fun u' => Kh κ v (p, u) (q, u') * F u') := by
  rw [I_upd v (f := fun b => κ p b q * F (u * b v)) ((h.c continuous_const continuous_id continuous_const).mul
    (hF.comp (by fun_prop)))]
  rw [← I_left u⁻¹ (fun u' => I (fun b => κ p (update b v u') q * F (u * update b v u' v)))]
  congr 1; ext u'; unfold Kh; rw [← I_mul']; congr 1; ext b; simp

/-- cadena abierta de j+1 aristas -/
theorem cadena_h (j : ℕ) : ∀ H : P → P → G → ℝ, Continuous (fun x : P × P × G => H x.1 x.2.1 x.2.2) →
    I (fun p : Fin (j+2) → P => I (fun b : Fin (j+1) → V → G =>
        (∏ i : Fin (j+1), κ (p i.castSucc) (b i) (p i.succ)) * H (p 0) (p (Fin.last _)) (hol v b)))
      = I (fun p => I (fun q => I (fun u => Kp (Kh κ v) j (p, 1) (q, u) * H p q u))) := by
  have cH : ∀ {H : P → P → G → ℝ}, Continuous (fun x : P × P × G => H x.1 x.2.1 x.2.2) →
      ∀ {Y : Type} [TopologicalSpace Y] {f g : Y → P} {u : Y → G}, Continuous f → Continuous g → Continuous u →
      Continuous (fun y => H (f y) (g y) (u y)) := fun hH _ _ _ _ _ hf hg hu => hH.comp (hf.prodMk (hg.prodMk hu))
  have ct : ∀ (j : ℕ) {H : P → P → G → ℝ}, Continuous (fun x : P × P × G => H x.1 x.2.1 x.2.2) →
      Continuous (fun x : (Fin (j+2) → P) × (Fin (j+1) → V → G) =>
        (∏ i : Fin (j+1), κ (x.1 i.castSucc) (x.2 i) (x.1 i.succ)) * H (x.1 0) (x.1 (Fin.last _)) (hol v x.2)) :=
    fun j H hH => (continuous_finset_prod _ (fun i _ => h.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
      (cH hH (by fun_prop) (by fun_prop) ((hol_cont v).comp continuous_snd))
  induction j with
  | zero =>
    intro H hH
    rw [I_cons (cI (ct 0 hH))]
    congr 1; ext p
    have g0 : Continuous (fun p : Fin 2 → P => I (fun b : Fin 1 → V → G =>
        (∏ i : Fin (0+1), κ (p i.castSucc) (b i) (p i.succ)) * H (p 0) (p (Fin.last _)) (hol v b))) := cI (ct 0 hH)
    have g1 := g0.comp (cons_cont (f := fun _ : Fin 1 → P => p) (g := fun y => y) continuous_const continuous_id)
    rw [I_cons (f := fun y : Fin 1 → P => I (fun b : Fin 1 → V → G => (∏ i : Fin (0+1),
      κ ((Fin.cons p y : Fin 2 → P) i.castSucc) (b i) ((Fin.cons p y : Fin 2 → P) i.succ))
        * H ((Fin.cons p y : Fin 2 → P) 0) ((Fin.cons p y : Fin 2 → P) (Fin.last _)) (hol v b)))
      g1]
    congr 1; ext q
    have e : ∀ y : Fin 0 → P, I (fun b : Fin 1 → V → G => (∏ i : Fin (0+1),
        κ ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) i.castSucc) (b i) ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) i.succ))
        * H ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) 0) ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) (Fin.last _)) (hol v b))
        = I (fun u => Kp (Kh κ v) 0 (p, 1) (q, u) * H p q u) := by
      intro y
      have e1 : (fun b : Fin 1 → V → G => (∏ i : Fin (0+1),
        κ ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) i.castSucc) (b i) ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) i.succ))
        * H ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) 0) ((Fin.cons p (Fin.cons q y : Fin 1 → P) : Fin 2 → P) (Fin.last _)) (hol v b))
          = fun b => κ p (b 0) q * H p q (1 * b 0 v) := by
        ext b; simp [hol, Fin.last]
      rw [e1, I_cons (f := fun b : Fin 1 → V → G => κ p (b 0) q * H p q (1 * b 0 v))
        ((h.c continuous_const (by fun_prop) continuous_const).mul (cH hH continuous_const continuous_const (by fun_prop)))]
      simp only [Fin.cons_zero, I_const]
      exact un_paso h v p q 1 (F := fun u => H p q u) (cH hH continuous_const continuous_const continuous_id)
    simp only [e, I_const]
  | succ j ih =>
    intro H hH
    rw [I_cons (cI (ct (j+1) hH))]
    congr 1; ext p0
    -- quitar la primera arista
    have s1 : ∀ p : Fin (j+2) → P, I (fun b : Fin (j+2) → V → G => (∏ i : Fin (j+2),
        κ ((Fin.cons p0 p : Fin (j+3) → P) i.castSucc) (b i) ((Fin.cons p0 p : Fin (j+3) → P) i.succ))
        * H ((Fin.cons p0 p : Fin (j+3) → P) 0) ((Fin.cons p0 p : Fin (j+3) → P) (Fin.last _)) (hol v b))
        = I (fun b0 : V → G => I (fun b : Fin (j+1) → V → G => (∏ i : Fin (j+1), κ (p i.castSucc) (b i) (p i.succ))
          * (κ p0 b0 (p 0) * H p0 (p (Fin.last _)) (b0 v * hol v b)))) := by
      intro p
      have g2 := (ct (j+1) hH).comp ((continuous_const (y := (Fin.cons p0 p : Fin (j+3) → P))).prodMk
        (continuous_id (X := Fin (j+2) → V → G)))
      rw [I_cons (f := fun b : Fin (j+2) → V → G => (∏ i : Fin (j+2),
        κ ((Fin.cons p0 p : Fin (j+3) → P) i.castSucc) (b i) ((Fin.cons p0 p : Fin (j+3) → P) i.succ))
        * H ((Fin.cons p0 p : Fin (j+3) → P) 0) ((Fin.cons p0 p : Fin (j+3) → P) (Fin.last _)) (hol v b)) g2]
      congr 1; ext b0; congr 1; ext b
      rw [Fin.prod_univ_succ, hol_cons]
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
      ring
    simp only [s1]
    have cT : Continuous (fun x : ((Fin (j+2) → P) × (V → G)) × (Fin (j+1) → V → G) =>
        (∏ i : Fin (j+1), κ (x.1.1 i.castSucc) (x.2 i) (x.1.1 i.succ))
          * (κ p0 x.1.2 (x.1.1 0) * H p0 (x.1.1 (Fin.last _)) (x.1.2 v * hol v x.2))) :=
      (continuous_finset_prod _ (fun i _ => h.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
        ((h.c continuous_const (by fun_prop) (by fun_prop)).mul (cH hH continuous_const (by fun_prop)
          ((by fun_prop : Continuous (fun x : ((Fin (j+2) → P) × (V → G)) × (Fin (j+1) → V → G) => x.1.2 v)).mul
            ((hol_cont v).comp continuous_snd))))
    rw [I_swap (F := fun (p : Fin (j+2) → P) (b0 : V → G) => I (fun b : Fin (j+1) → V → G =>
      (∏ i : Fin (j+1), κ (p i.castSucc) (b i) (p i.succ)) * (κ p0 b0 (p 0) * H p0 (p (Fin.last _)) (b0 v * hol v b)))) (cI cT)]
    have s2 : ∀ b0 : V → G, I (fun p : Fin (j+2) → P => I (fun b : Fin (j+1) → V → G =>
        (∏ i : Fin (j+1), κ (p i.castSucc) (b i) (p i.succ)) * (κ p0 b0 (p 0) * H p0 (p (Fin.last _)) (b0 v * hol v b))))
        = I (fun p' => I (fun q => I (fun u => Kp (Kh κ v) j (p', b0 v) (q, u) * (κ p0 b0 p' * H p0 q u)))) := by
      intro b0
      rw [ih (fun p' q u => κ p0 b0 p' * H p0 q (b0 v * u))
        ((h.c continuous_const continuous_const (by fun_prop)).mul (cH hH continuous_const (by fun_prop) (by fun_prop)))]
      congr 1; ext p'; congr 1; ext q
      rw [← I_left (b0 v)⁻¹]
      congr 1; ext u
      rw [mul_inv_cancel_left, ← Kh_mueve h v j p' q 1 ((b0 v)⁻¹ * u) (b0 v), mul_one, mul_inv_cancel_left]
    simp only [s2]
    have cK := (Kh_cont h v).kp j
    -- todo es una integral sobre (b0,p') y (q,u)
    have c5 : Continuous (fun x : ((V → G) × P) × (P × G) =>
        Kp (Kh κ v) j (x.1.2, x.1.1 v) x.2 * (κ p0 x.1.1 x.1.2 * H p0 x.2.1 x.2.2)) :=
      (cK.c (by fun_prop) (by fun_prop)).mul ((h.c continuous_const (by fun_prop) (by fun_prop)).mul
        (cH hH continuous_const (by fun_prop) (by fun_prop)))
    have l1 : I (fun b0 : V → G => I (fun p' => I (fun q => I (fun u =>
        Kp (Kh κ v) j (p', b0 v) (q, u) * (κ p0 b0 p' * H p0 q u)))))
        = I (fun x : (V → G) × P => I (fun y : P × G => Kp (Kh κ v) j (x.2, x.1 v) y * (κ p0 x.1 x.2 * H p0 y.1 y.2))) := by
      rw [I_prod (cI c5)]; congr 1; ext b0; congr 1; ext p'
      exact (I_prod (F := fun y : P × G => Kp (Kh κ v) j (p', b0 v) y * (κ p0 b0 p' * H p0 y.1 y.2))
        (c5.comp ((continuous_const (y := (b0, p'))).prodMk continuous_id))).symm
    rw [l1, I_swap c5]
    have cR : Continuous (fun y : P × G => Kp (Kh κ v) (j+1) (p0, 1) y * H p0 y.1 y.2) :=
      (((Kh_cont h v).kp (j+1)).c continuous_const continuous_id).mul (cH hH continuous_const (by fun_prop) (by fun_prop))
    have r1 : I (fun q => I (fun u => Kp (Kh κ v) (j+1) (p0, 1) (q, u) * H p0 q u))
        = I (fun y : P × G => Kp (Kh κ v) (j+1) (p0, 1) y * H p0 y.1 y.2) := (I_prod cR).symm
    rw [r1]
    congr 1; ext y
    have c6 : Continuous (fun x : (V → G) × P => Kp (Kh κ v) j (x.2, x.1 v) y * κ p0 x.1 x.2) :=
      (cK.c (by fun_prop) continuous_const).mul (h.c continuous_const (by fun_prop) (by fun_prop))
    have e1 : (fun x : (V → G) × P => Kp (Kh κ v) j (x.2, x.1 v) y * (κ p0 x.1 x.2 * H p0 y.1 y.2))
        = fun x => (Kp (Kh κ v) j (x.2, x.1 v) y * κ p0 x.1 x.2) * H p0 y.1 y.2 := by ext x; ring
    rw [e1, I_mul']; congr 1
    rw [I_prod c6, I_swap (F := fun (b0 : V → G) p' => Kp (Kh κ v) j (p', b0 v) y * κ p0 b0 p') c6]
    change _ = I (fun z : P × G => Kh κ v (p0, 1) z * Kp (Kh κ v) j z y)
    rw [I_prod (F := fun z : P × G => Kh κ v (p0, 1) z * Kp (Kh κ v) j z y)
      (((Kh_cont h v).c continuous_const continuous_id).mul (cK.c continuous_id continuous_const))]
    congr 1; ext p'
    have := un_paso h v p0 p' 1 (F := fun u => Kp (Kh κ v) j (p', u) y) (cK.c (by fun_prop) continuous_const)
    rw [← this]; congr 1; ext b; rw [one_mul]; ring

/-- cadena cerrada -/
theorem ciclo_h (j : ℕ) {F : G → ℝ} (hF : Continuous F) :
    I (fun p : Fin (j+2) → P => I (fun b : Fin (j+2) → V → G => (∏ i, κ (p i) (b i) (p (i+1))) * F (hol v b)))
      = I (fun p => I (fun u => Kp (Kh κ v) (j+1) (p, 1) (p, u) * F u)) := by
  let H : P → P → G → ℝ := fun p q u => I (fun u' => Kh κ v (q, u) (p, u') * F u')
  have cK := Kh_cont h v
  have hH : Continuous (fun x : P × P × G => H x.1 x.2.1 x.2.2) :=
    cI (F := fun (x : P × P × G) u' => Kh κ v (x.2.1, x.2.2) (x.1, u') * F u')
      ((cK.c (by fun_prop) (by fun_prop)).mul (hF.comp continuous_snd))
  have s1 : ∀ p : Fin (j+2) → P, I (fun b : Fin (j+2) → V → G => (∏ i, κ (p i) (b i) (p (i+1))) * F (hol v b))
      = I (fun b : Fin (j+1) → V → G => (∏ i : Fin (j+1), κ (p i.castSucc) (b i) (p i.succ))
        * H (p 0) (p (Fin.last _)) (hol v b)) := by
    intro p
    rw [I_snoc (f := fun b : Fin (j+2) → V → G => (∏ i, κ (p i) (b i) (p (i+1))) * F (hol v b))
      ((continuous_finset_prod _ (fun i _ => h.c continuous_const (by fun_prop) continuous_const)).mul (hF.comp (hol_cont v)))]
    congr 1; ext b
    simp only [H]
    rw [← un_paso h v (p (Fin.last _)) (p 0) (hol v b) hF, ← I_mul]
    congr 1; ext b1
    rw [Fin.prod_univ_castSucc, hol_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coeSucc_eq_succ, Fin.last_add_one]
    ring
  simp only [s1]
  rw [cadena_h h v j H hH]
  congr 1; ext p
  have c1 : Continuous (fun x : (P × G) × G => Kp (Kh κ v) j (p, 1) x.1 * (Kh κ v x.1 (p, x.2) * F x.2)) :=
    ((cK.kp j).c continuous_const continuous_fst).mul ((cK.c continuous_fst (by fun_prop)).mul (hF.comp continuous_snd))
  have e1 : I (fun q => I (fun u => Kp (Kh κ v) j (p, 1) (q, u) * H p q u))
      = I (fun x : P × G => I (fun u' => Kp (Kh κ v) j (p, 1) x * (Kh κ v x (p, u') * F u'))) := by
    rw [I_prod (cI c1)]; congr 1; ext q; congr 1; ext u; simp only [H]; rw [I_mul]
  rw [e1, I_swap c1]
  congr 1; ext u'
  have := kp_add cK j 0
  rw [add_zero] at this
  rw [← this]; unfold Ym.comp; rw [← I_mul']; congr 1; ext x; simp only [Kp]; ring

/-- **positividad por reflexion**: en una cadena cerrada de longitud par, una funcion de tipo positivo de la
holonomia tiene integral no negativa -/
theorem posi (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ} (hF : Continuous F) (ζ : ι → G → ℝ) (hζ : ∀ a, Continuous (ζ a))
    (hd : ∀ u t, F (u * t⁻¹) = ∑ a, ζ a u * ζ a t) :
    0 ≤ I (fun p => I (fun u => Kp (Kh κ v) (m + m + 1) (p, 1) (p, u) * F u)) := by
  have cK := Kh_cont h v
  have sK := Kh_sim h v
  have ck := cK.kp m
  refine I_nonneg (fun p => ?_)
  have c1 : Continuous (fun x : G × (P × G) => Kp (Kh κ v) m (p, 1) x.2 * Kp (Kh κ v) m x.2 (p, x.1) * F x.1) :=
    ((ck.c continuous_const continuous_snd).mul (ck.c continuous_snd (by fun_prop))).mul (hF.comp continuous_fst)
  have e1 : I (fun u => Kp (Kh κ v) (m + m + 1) (p, 1) (p, u) * F u)
      = I (fun x : P × G => I (fun u' => Kp (Kh κ v) m (p, 1) x * Kp (Kh κ v) m x (p, u') * F u')) := by
    rw [← I_swap (F := fun u' (x : P × G) => Kp (Kh κ v) m (p, 1) x * Kp (Kh κ v) m x (p, u') * F u') c1]
    congr 1; ext u'; rw [← kp_add cK, I_mul']; rfl
  rw [e1]
  let k : P → G → ℝ := fun q u => Kp (Kh κ v) m (p, 1) (q, u)
  have ckk : ∀ q, Continuous (k q) := fun q => ck.c continuous_const (by fun_prop)
  have e2 : ∀ q u, I (fun u' => Kp (Kh κ v) m (p, 1) (q, u) * Kp (Kh κ v) m (q, u) (p, u') * F u')
      = ∑ a, (k q u * ζ a u) * I (fun t => k q t * ζ a t) := by
    intro q u
    have a1 : ∀ u', Kp (Kh κ v) m (q, u) (p, u') = k q (u'⁻¹ * u) := by
      intro u'
      rw [Sim.kp cK sK m (q, u) (p, u')]
      have := Kh_mueve h v m p q 1 (u'⁻¹ * u) u'
      rw [mul_one, mul_inv_cancel_left] at this; exact this
    have a2 : (fun u' => Kp (Kh κ v) m (p, 1) (q, u) * Kp (Kh κ v) m (q, u) (p, u') * F u')
        = fun u' => k q u * (k q (u'⁻¹ * u) * F u') := by ext u'; rw [a1]; ring
    rw [a2, I_mul, ← I_left u, ← I_inv (f := fun t => k q ((u * t)⁻¹ * u) * F (u * t))
      (((ckk q).comp (by fun_prop)).mul (hF.comp (by fun_prop)))]
    have a3 : (fun t => k q ((u * t⁻¹)⁻¹ * u) * F (u * t⁻¹)) = fun t => ∑ a, ζ a u * (k q t * ζ a t) := by
      ext t; rw [hd, Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [show (u * t⁻¹)⁻¹ * u = t by group]; ring
    rw [a3]
    have : I (fun t => ∑ a, ζ a u * (k q t * ζ a t)) = ∑ a, ζ a u * I (fun t => k q t * ζ a t) := by
      unfold I; rw [MeasureTheory.integral_finset_sum _ (fun a _ => ci (((ckk q).mul (hζ a)).const_mul _))]
      exact Finset.sum_congr rfl (fun a _ => MeasureTheory.integral_const_mul _ _)
    rw [this, Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => by ring)
  have c2 : Continuous (fun x : P × G => I (fun u' => Kp (Kh κ v) m (p, 1) x * Kp (Kh κ v) m x (p, u') * F u')) :=
    cI (F := fun (x : P × G) u' => Kp (Kh κ v) m (p, 1) x * Kp (Kh κ v) m x (p, u') * F u')
      (((ck.c continuous_const continuous_fst).mul (ck.c continuous_fst (by fun_prop))).mul (hF.comp continuous_snd))
  rw [I_prod c2]
  refine I_nonneg (fun q => ?_)
  simp only [e2]
  have : I (fun u => ∑ a, (k q u * ζ a u) * I (fun t => k q t * ζ a t)) = ∑ a, I (fun t => k q t * ζ a t) ^ 2 := by
    unfold I; rw [MeasureTheory.integral_finset_sum _ (fun a _ => ci (((ckk q).mul (hζ a)).mul_const _))]
    exact Finset.sum_congr rfl (fun a _ => by rw [MeasureTheory.integral_mul_const]; ring)
  rw [this]; exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
end cad
/-! ## Las potencias de T sobre 1, escritas como cadena en la direccion 0 -/
section cadn
variable {G : Type} [GC G] {w : G → ℝ} {d : ℕ} {R' : Ret d} {n : ℕ} [NeZero n]

/-- configuracion de `Ret.cons n R'` a partir de sus rebanadas a_t y de los enlaces b_t que las unen -/
def jun (R' : Ret d) (n : ℕ) [NeZero n] (a : ZMod n → R'.C G) (b : ZMod n → R'.V → G) : (Ret.cons n R').C G :=
  Fin.cons (fun p => b p.1 p.2) (fun i p => a p.1 i p.2)

theorem jun_cont : Continuous (fun q : (ZMod n → R'.C G) × (ZMod n → R'.V → G) => jun R' n q.1 q.2) := by
  refine cons_cont (n := d) (X := (Ret.cons n R').V → G)
    (f := fun q : (ZMod n → R'.C G) × (ZMod n → R'.V → G) => fun p => q.2 p.1 p.2)
    (g := fun q => fun i p => q.1 p.1 i p.2) ?_ ?_
  · exact continuous_pi (fun p => by fun_prop)
  · exact continuous_pi (fun i => continuous_pi (fun p => by fun_prop))

theorem I_jun {f : (Ret.cons n R').C G → ℝ} (hf : Continuous f) :
    I f = I (fun a => I (fun b => f (jun R' n a b))) := by
  let Φ : (ZMod n → R'.C G) × (ZMod n → R'.V → G) →* (Ret.cons n R').C G :=
    { toFun := fun q => jun R' n q.1 q.2
      map_one' := by ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp [jun]
      map_mul' := fun q r => by ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp [jun] }
  have hs : Surjective Φ := fun U => ⟨(fun t i v => U i.succ (t, v), fun t v => U 0 (t, v)), by
    ext i p; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Φ, jun]⟩
  have hfΦ : Continuous (fun x => f (Φ x)) := hf.comp jun_cont
  rw [← I_hom Φ jun_cont hs hf, I_prod hfΦ]; rfl

/-- peso de los enlaces que cruzan una arista -/
noncomputable def eg (w : G → ℝ) (R' : Ret d) (a : R'.C G) (b : R'.V → G) (a₂ : R'.C G) : ℝ :=
  ∏ v, ∏ i, w (b v * a₂ i v * (b (R'.σ i v))⁻¹ * (a i v)⁻¹)
/-- raiz del peso de una arista -/
noncomputable def ar (w : G → ℝ) (R' : Ret d) (a : R'.C G) (b : R'.V → G) (a₂ : R'.C G) : ℝ :=
  √(√(M w R' a) * eg w R' a b a₂ * √(M w R' a₂))

variable (hw : Peso w)
include hw
theorem eg_pos (a : R'.C G) (b : R'.V → G) (a₂ : R'.C G) : 0 < eg w R' a b a₂ :=
  Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => hw.pos _))
theorem eg_sim (a : R'.C G) (b : R'.V → G) (a₂ : R'.C G) : eg w R' a₂ b⁻¹ a = eg w R' a b a₂ := by
  unfold eg
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => ?_))
  rw [← hw.inv (b⁻¹ v * _ * _ * _), hw.cyc (b v * a₂ i v * _)]
  have : ((b⁻¹ v * a i v * (b⁻¹ (R'.σ i v))⁻¹ * (a₂ i v)⁻¹))⁻¹
      = (a₂ i v * (b (R'.σ i v))⁻¹ * (a i v)⁻¹) * b v := by simp [mul_assoc]
  rw [this, hw.cyc, hw.cyc ((a i v)⁻¹)]
  simp only [mul_assoc]
theorem ar_sim (a : R'.C G) (b : R'.V → G) (a₂ : R'.C G) : ar w R' a₂ b⁻¹ a = ar w R' a b a₂ := by
  unfold ar; rw [eg_sim hw]; congr 1; ring
theorem ar_cont : Continuous (fun x : R'.C G × (R'.V → G) × R'.C G => ar w R' x.1 x.2.1 x.2.2) := by
  have cM := M_cont hw R'
  have ce : Continuous (fun x : R'.C G × (R'.V → G) × R'.C G => eg w R' x.1 x.2.1 x.2.2) :=
    continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ => hw.c (by fun_prop)))
  exact Real.continuous_sqrt.comp (((Real.continuous_sqrt.comp (cM.comp continuous_fst)).mul ce).mul
    (Real.continuous_sqrt.comp (cM.comp (by fun_prop))))
omit hw in
theorem gira (f : ZMod n → ℝ) : ∏ t, f (t+1) = ∏ t, f t := Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) f

/-- la raiz del peso de la rebanada es un producto sobre aristas -/
theorem raiz_jun (a : ZMod n → R'.C G) (b : ZMod n → R'.V → G) :
    √(M w (Ret.cons n R') (jun R' n a b)) = ∏ t, ar w R' (a t) (b t) (a (t+1)) := by
  have e : M w (Ret.cons n R') (jun R' n a b) = (∏ t, ar w R' (a t) (b t) (a (t+1))) ^ 2 := by
    have m := M_cons w R' n a b
    rw [show M w (Ret.cons n R') (jun R' n a b) = _ from m, ← Finset.prod_pow]
    have s : ∀ t, ar w R' (a t) (b t) (a (t+1)) ^ 2 = √(M w R' (a t)) * eg w R' (a t) (b t) (a (t+1)) * √(M w R' (a (t+1))) := by
      intro t; unfold ar
      exact Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eg_pos hw _ _ _).le) (Real.sqrt_nonneg _))
    simp only [s, Finset.prod_mul_distrib]
    rw [gira (fun t => √(M w R' (a t)))]
    have e3 : (∏ t : ZMod n, M w R' (a t)) = (∏ t : ZMod n, √(M w R' (a t))) * ∏ t : ZMod n, √(M w R' (a t)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun t _ => (Real.mul_self_sqrt (M_pos hw R' _).le).symm)
    rw [e3]; unfold eg; ring
  have p0 : 0 ≤ ∏ t, ar w R' (a t) (b t) (a (t+1)) := Finset.prod_nonneg (fun t _ => Real.sqrt_nonneg _)
  rw [e, Real.sqrt_sq p0]

omit hw in
/-- peso temporal de los enlaces b -/
def WB (w : G → ℝ) (b b' : R'.V → G) : ℝ := ∏ v, w (b' v * (b v)⁻¹)
omit hw in
theorem W_jun (a a' : ZMod n → R'.C G) (b b' : ZMod n → R'.V → G) :
    W w (Ret.cons n R') (jun R' n a b) (jun R' n a' b') = ∏ t, (WB w (b t) (b' t) * W w R' (a t) (a' t)) := by
  unfold W
  change (∏ p : ZMod n × R'.V, _) = _
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  unfold WB; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [Fin.prod_univ_succ]; rfl

omit hw in
theorem WB_inv (h : Peso w) (b b' : R'.V → G) : WB (R' := R') w b⁻¹ b'⁻¹ = WB (R' := R') w b b' := by
  unfold WB; refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [← h.inv, h.cyc (b' v)]; simp

omit hw in
/-- una funcion de rebanada que se escribe como integral de un producto de aristas en la direccion 0 -/
def Cad (R' : Ret d) (n : ℕ) [NeZero n] (f : (Ret.cons n R').C G → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : GC Ω) (κ : Ω × R'.C G → (R'.V → G) → Ω × R'.C G → ℝ), Ari κ ∧
    ∀ a b, f (jun R' n a b) = I (fun o : ZMod n → Ω => ∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1)))

omit hw in
theorem cad_uno : Cad (G := G) R' n (fun _ => 1) :=
  ⟨G, inferInstance, fun _ _ _ => 1, ⟨continuous_const, fun _ _ _ => rfl⟩, fun a b => by simp [I_const]⟩

omit hw in
theorem cad_mul {f g : (Ret.cons n R').C G → ℝ} (hf : Cad R' n f) (hg : Cad R' n g) : Cad R' n (fun x => f x * g x) := by
  obtain ⟨Ω, i1, κ, hκ, ef⟩ := hf
  obtain ⟨Ω', i2, κ', hκ', eg⟩ := hg
  refine ⟨Ω × Ω', inferInstance, fun p b q => κ (p.1.1, p.2) b (q.1.1, q.2) * κ' (p.1.2, p.2) b (q.1.2, q.2),
    ⟨(hκ.c (by fun_prop) (by fun_prop) (by fun_prop)).mul (hκ'.c (by fun_prop) (by fun_prop) (by fun_prop)),
      fun p b q => by rw [hκ.sim, hκ'.sim]⟩, fun a b => ?_⟩
  let Φ : (ZMod n → Ω) × (ZMod n → Ω') →* (ZMod n → Ω × Ω') :=
    { toFun := fun q t => (q.1 t, q.2 t), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Φ := by change Continuous (fun (q : (ZMod n → Ω) × (ZMod n → Ω')) t => (q.1 t, q.2 t)); fun_prop
  have hs : Surjective Φ := fun o => ⟨(fun t => (o t).1, fun t => (o t).2), rfl⟩
  have c : Continuous (fun o : ZMod n → Ω × Ω' => ∏ t, κ ((o t).1, a t) (b t) ((o (t+1)).1, a (t+1))
      * κ' ((o t).2, a t) (b t) ((o (t+1)).2, a (t+1))) := continuous_finset_prod _ (fun t _ =>
    (hκ.c (by fun_prop) (by fun_prop) (by fun_prop)).mul (hκ'.c (by fun_prop) (by fun_prop) (by fun_prop)))
  have cΦ := c.comp hc
  rw [← I_hom Φ hc hs c]
  refine Eq.trans ?_ (I_prod cΦ).symm
  change f (jun R' n a b) * g (jun R' n a b) = _
  rw [ef, eg, ← I_mul']
  congr 1; ext o; rw [← I_mul]; congr 1; ext o'
  change _ = ∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1)) * κ' (o' t, a t) (b t) (o' (t+1), a (t+1))
  rw [Finset.prod_mul_distrib]

omit hw in
theorem WB_c {Y : Type} [TopologicalSpace Y] (h : Peso w) {f g : Y → R'.V → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => WB (R' := R') w (f y) (g y)) :=
  continuous_finset_prod _ (fun v _ => h.c (by fun_prop))
theorem ar_c {Y : Type} [TopologicalSpace Y] {f g : Y → R'.C G} {b : Y → R'.V → G} (hf : Continuous f) (hb : Continuous b)
    (hg : Continuous g) : Continuous (fun y => ar w R' (f y) (b y) (g y)) := by
  have h1 : Continuous (fun y => (f y, b y, g y)) := hf.prodMk (hb.prodMk hg)
  have h2 := (ar_cont (R' := R') hw).comp h1
  exact h2

omit hw in
/-- integral de los enlaces de una arista de la rebanada anterior -/
noncomputable def Lk {Ω : Type} (w : G → ℝ) (R' : Ret d) (κ : Ω × R'.C G → (R'.V → G) → Ω × R'.C G → ℝ)
    (p : Ω × R'.C G) (b : R'.V → G) (q : Ω × R'.C G) : ℝ :=
  I (fun b' => WB (R' := R') w b b' * (ar w R' p.2 b' q.2 * κ p b' q))

variable {Ω : Type} [GC Ω] {κ : Ω × R'.C G → (R'.V → G) → Ω × R'.C G → ℝ} (hκ : Ari κ)
include hκ
theorem Lk_cont : Continuous (fun x : (Ω × R'.C G) × (R'.V → G) × (Ω × R'.C G) => Lk w R' κ x.1 x.2.1 x.2.2) :=
  cI (F := fun (x : (Ω × R'.C G) × (R'.V → G) × (Ω × R'.C G)) b' =>
      WB (R' := R') w x.2.1 b' * (ar w R' x.1.2 b' x.2.2.2 * κ x.1 b' x.2.2))
    ((WB_c hw (by fun_prop) (by fun_prop)).mul ((ar_c hw (by fun_prop) (by fun_prop) (by fun_prop)).mul
      (hκ.c (by fun_prop) (by fun_prop) (by fun_prop))))
theorem Lk_sim (p : Ω × R'.C G) (b : R'.V → G) (q : Ω × R'.C G) : Lk w R' κ q b⁻¹ p = Lk w R' κ p b q := by
  unfold Lk
  rw [← I_inv (f := fun b' => WB (R' := R') w b⁻¹ b' * (ar w R' q.2 b' p.2 * κ q b' p))
    ((WB_c hw continuous_const continuous_id).mul ((ar_c hw continuous_const continuous_id continuous_const).mul
      (hκ.c continuous_const continuous_id continuous_const)))]
  congr 1; ext b'; rw [WB_inv hw, ar_sim hw, hκ.sim]

/-- nucleo de arista de la funcion siguiente -/
noncomputable def kk (w : G → ℝ) (R' : Ret d) {Ω : Type} (κ : Ω × R'.C G → (R'.V → G) → Ω × R'.C G → ℝ)
    (p : (Ω × R'.C G) × R'.C G) (b : R'.V → G) (q : (Ω × R'.C G) × R'.C G) : ℝ :=
  ar w R' p.2 b q.2 * (√(W w R' p.2 p.1.2) * √(W w R' q.2 q.1.2)) * Lk w R' κ p.1 b q.1

theorem kk_ari : Ari (kk w R' κ) := by
  have cW := W_cont hw R'
  refine ⟨?_, fun p b q => ?_⟩
  · unfold kk
    exact ((ar_c hw (by fun_prop) (by fun_prop) (by fun_prop)).mul
      ((Real.continuous_sqrt.comp (cW.c (by fun_prop) (by fun_prop))).mul
        (Real.continuous_sqrt.comp (cW.c (by fun_prop) (by fun_prop))))).mul
      ((Lk_cont hw hκ).comp (by fun_prop : Continuous (fun x : ((Ω × R'.C G) × R'.C G) × (R'.V → G) × ((Ω × R'.C G) × R'.C G) =>
        (x.1.1, x.2.1, x.2.2.1))))
  · unfold kk; rw [ar_sim hw, Lk_sim hw hκ]; ring

omit hκ in
/-- T f sin el nucleo integrado sobre calibres -/
theorem op_abre (hR : Conm (Ret.cons n R')) {f : (Ret.cons n R').C G → ℝ} (cf : Continuous f)
    (hi : ∀ g y, f (act (Ret.cons n R') g y) = f y) (x : (Ret.cons n R').C G) :
    op (K w (Ret.cons n R')) f x = √(M w (Ret.cons n R') x) *
      I (fun y => W w (Ret.cons n R') x y * (√(M w (Ret.cons n R') y) * f y)) := by
  have cM := Real.continuous_sqrt.comp (M_cont hw (Ret.cons n R'))
  have e1 : (fun y => K w (Ret.cons n R') x y * f y) = fun y => √(M w (Ret.cons n R') x) *
      (E w (Ret.cons n R') x y * (√(M w (Ret.cons n R') y) * f y)) := by ext y; unfold K; ring
  unfold op
  rw [e1, I_mul, E_inv hw _ _ (f := fun y => √(M w (Ret.cons n R') y) * f y) (cM.mul cf)
    (fun g y => by
      change √(M w (Ret.cons n R') (act _ g y)) * f (act _ g y) = √(M w (Ret.cons n R') y) * f y
      rw [M_act hw _ hR, hi])]

/-- lado izquierdo, en coordenadas -/
theorem op_jun (hR : Conm (Ret.cons n R')) {f : (Ret.cons n R').C G → ℝ} (cf : Continuous f)
    (hi : ∀ g y, f (act (Ret.cons n R') g y) = f y)
    (ef : ∀ a b, f (jun R' n a b) = I (fun o : ZMod n → Ω => ∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1))))
    (a : ZMod n → R'.C G) (b : ZMod n → R'.V → G) :
    op (K w (Ret.cons n R')) f (jun R' n a b) = (∏ t, ar w R' (a t) (b t) (a (t+1))) *
        I (fun a' : ZMod n → R'.C G => I (fun b' : ZMod n → R'.V → G => I (fun o : ZMod n → Ω =>
          (∏ t, W w R' (a t) (a' t)) * ∏ t, (WB (R' := R') w (b t) (b' t) *
            (ar w R' (a' t) (b' t) (a' (t+1)) * κ (o t, a' t) (b' t) (o (t+1), a' (t+1))))))) := by
  have cM := Real.continuous_sqrt.comp (M_cont hw (Ret.cons n R'))
  rw [op_abre hw hR cf hi, raiz_jun hw]
  congr 1
  rw [I_jun (f := fun y => W w (Ret.cons n R') (jun R' n a b) y * (√(M w (Ret.cons n R') y) * f y))
    (((W_cont hw _).c continuous_const continuous_id).mul (cM.mul cf))]
  congr 1; ext a'; congr 1; ext b'
  rw [W_jun, raiz_jun hw, ef, ← I_mul, ← I_mul]
  congr 1; ext o; simp only [Finset.prod_mul_distrib]; ring

/-- lado derecho, con a' fija -/
theorem der_jun (a a' : ZMod n → R'.C G) (b : ZMod n → R'.V → G) :
    (∏ t, ar w R' (a t) (b t) (a (t+1))) * I (fun b' : ZMod n → R'.V → G => I (fun o : ZMod n → Ω =>
          (∏ t, W w R' (a t) (a' t)) * ∏ t, (WB (R' := R') w (b t) (b' t) *
            (ar w R' (a' t) (b' t) (a' (t+1)) * κ (o t, a' t) (b' t) (o (t+1), a' (t+1))))))
      = I (fun o : ZMod n → Ω => ∏ t, kk w R' κ ((o t, a' t), a t) (b t) ((o (t+1), a' (t+1)), a (t+1))) := by
  have W0 : ∀ x y : R'.C G, 0 ≤ W w R' x y := fun x y => (Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => hw.pos _))).le
  have cc : Continuous (fun x : (ZMod n → R'.V → G) × (ZMod n → Ω) =>
        (∏ t, W w R' (a t) (a' t)) * ∏ t, (WB (R' := R') w (b t) (x.1 t) *
          (ar w R' (a' t) (x.1 t) (a' (t+1)) * κ (x.2 t, a' t) (x.1 t) (x.2 (t+1), a' (t+1))))) :=
    continuous_const.mul (continuous_finset_prod _ (fun t _ => (WB_c hw continuous_const (by fun_prop)).mul
      ((ar_c hw continuous_const (by fun_prop) continuous_const).mul (hκ.c (by fun_prop) (by fun_prop) (by fun_prop)))))
  rw [I_swap (F := fun (b' : ZMod n → R'.V → G) (o : ZMod n → Ω) =>
        (∏ t, W w R' (a t) (a' t)) * ∏ t, (WB (R' := R') w (b t) (b' t) *
          (ar w R' (a' t) (b' t) (a' (t+1)) * κ (o t, a' t) (b' t) (o (t+1), a' (t+1))))) cc, ← I_mul]
  congr 1; ext o
  unfold kk
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    gira (fun t => √(W w R' (a t) (a' t))), ← Finset.prod_mul_distrib (f := fun t => √(W w R' (a t) (a' t))), I_mul]
  have e4 : (∏ t : ZMod n, √(W w R' (a t) (a' t)) * √(W w R' (a t) (a' t))) = ∏ t : ZMod n, W w R' (a t) (a' t) :=
    Finset.prod_congr rfl (fun t _ => Real.mul_self_sqrt (W0 _ _))
  rw [e4]
  have e5 := I_pi (ι := ZMod n) (fun t (b' : R'.V → G) => WB (R' := R') w (b t) b' *
          (ar w R' (a' t) b' (a' (t+1)) * κ (o t, a' t) b' (o (t+1), a' (t+1))))
  unfold Lk
  rw [e5]; ring

omit hκ in
/-- **T conserva la clase** -/
theorem cad_op (hR : Conm (Ret.cons n R')) {f : (Ret.cons n R').C G → ℝ} (cf : Continuous f)
    (hi : ∀ g y, f (act (Ret.cons n R') g y) = f y) (hf : Cad R' n f) : Cad R' n (op (K w (Ret.cons n R')) f) := by
  obtain ⟨Ω, i1, κ, hκ, ef⟩ := hf
  refine ⟨Ω × R'.C G, inferInstance, kk w R' κ, kk_ari hw hκ, fun a b => ?_⟩
  rw [op_jun hw hκ hR cf hi ef, ← I_mul]
  simp only [der_jun hw hκ]
  let Φ : (ZMod n → R'.C G) × (ZMod n → Ω) →* (ZMod n → Ω × R'.C G) :=
    { toFun := fun q t => (q.2 t, q.1 t), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Φ := by
    change Continuous (fun (q : (ZMod n → R'.C G) × (ZMod n → Ω)) t => (q.2 t, q.1 t)); fun_prop
  have hs : Surjective Φ := fun o => ⟨(fun t => (o t).2, fun t => (o t).1), rfl⟩
  have c : Continuous (fun o : ZMod n → Ω × R'.C G => ∏ t, kk w R' κ (o t, a t) (b t) (o (t+1), a (t+1))) :=
    continuous_finset_prod _ (fun t _ => (kk_ari hw hκ).c (by fun_prop) continuous_const (by fun_prop))
  have cΦ := c.comp hc
  rw [← I_hom Φ hc hs c]
  exact (I_prod cΦ).symm
end cadn
/-! ## Limite de potencias -/
section lim
variable {X : Type} [GC X] {K : X → X → ℝ}
/-- T^k aplicado a la funcion 1 -/
noncomputable def pw (K : X → X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | k+1 => op K (pw K k)
theorem pw_cont (hK : Nu K) : ∀ k, Continuous (pw K k)
  | 0 => continuous_const
  | k+1 => op_cont hK (pw_cont hK k)

variable {r l : ℝ} {φ : X → ℝ}
/-- si A tiene integral no negativa contra (T^k 1)² para todo k, tambien contra φ² -/
theorem Hue.limite (h : Hue K r l φ) (hK : Nu K) (sK : Sim K) (r0 : 0 ≤ r) (r1 : r < 1) {A : X → ℝ}
    (hA : Continuous A) (A1 : ∀ x, |A x| ≤ 1) (h0 : ∀ k, 0 ≤ I (fun x => A x * pw K k x ^ 2)) :
    0 ≤ I (fun x => A x * φ x ^ 2) := by
  have hφ := h.cont
  have l0 := h.l0
  have n1 : I (fun x => φ x ^ 2) = 1 := h.uno
  set c := I φ
  have c0 : 0 < c := I_pos hφ h.pos
  let g : ℕ → X → ℝ := fun k x => 1 * pw K k x + (-(c * l ^ k)) * φ x
  have cg : ∀ k, Continuous (g k) := fun k => ((pw_cont hK k).const_mul _).add (hφ.const_mul _)
  have gs : ∀ k, g (k+1) = op K (g k) := by
    intro k; ext x
    have := op_lin hK (pw_cont hK k) hφ 1 (-(c * l ^ k)) x
    rw [show op K (g k) x = _ from this, h.ev x]; simp only [g, pw]; ring
  have gb : ∀ k, I (fun x => g k x * φ x) = 0 ∧ nr (g k) ≤ (r ^ k * l ^ k) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have e : (fun x => g 0 x * φ x) = fun x => φ x - c * φ x ^ 2 := by ext x; simp only [g, pw]; ring
      have e2 : (fun x => g 0 x ^ 2) = fun x => (1 - (2*c) * φ x) + c ^ 2 * φ x ^ 2 := by ext x; simp only [g, pw]; ring
      refine ⟨by rw [e, I_sub hφ ((hφ.pow 2).const_mul _), I_mul, n1]; ring, ?_⟩
      unfold nr; rw [e2, I_add (continuous_const.sub (hφ.const_mul _)) ((hφ.pow 2).const_mul _),
        I_sub continuous_const (hφ.const_mul _), I_mul, I_mul, n1, I_const]
      change 1 - 2 * c * c + c ^ 2 * 1 ≤ _
      nlinarith
    | succ k ih =>
      rw [gs]
      have o : I (fun x => op K (g k) x * φ x) = 0 := by
        rw [op_sim hK sK (cg k) hφ]
        have : (fun x => g k x * op K φ x) = fun x => l * (g k x * φ x) := by ext x; rw [h.ev x]; ring
        rw [this, I_mul, ih.1, mul_zero]
      refine ⟨o, (h.gap _ (cg k) ih.1).trans ?_⟩
      calc _ ≤ (r * l) ^ 2 * (r ^ k * l ^ k) ^ 2 := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
        _ = _ := by ring
  set a := I (fun x => A x * φ x ^ 2)
  have cot : ∀ k : ℕ, 0 ≤ c ^ 2 * a + (2 * c * r ^ k + (r ^ k) ^ 2) := by
    intro k
    obtain ⟨-, gk⟩ := gb k
    have e : (fun x => A x * pw K k x ^ 2) = fun x => ((c * l ^ k) ^ 2 * (A x * φ x ^ 2)
        + (2 * (c * l ^ k)) * ((A x * φ x) * g k x)) + A x * g k x ^ 2 := by ext x; simp only [g]; ring
    have p := h0 k
    rw [e, I_add (((hA.mul (hφ.pow 2)).const_mul _).add (((hA.mul hφ).mul (cg k)).const_mul _)) (hA.mul ((cg k).pow 2)),
      I_add ((hA.mul (hφ.pow 2)).const_mul _) (((hA.mul hφ).mul (cg k)).const_mul _), I_mul, I_mul] at p
    have b1 : I (fun x => A x * g k x ^ 2) ≤ nr (g k) := I_mono (hA.mul ((cg k).pow 2)) ((cg k).pow 2)
      (fun x => by have := (abs_le.1 (A1 x)).2; nlinarith [sq_nonneg (g k x)])
    have b2 : I (fun x => (A x * φ x) ^ 2) ≤ 1 := by
      rw [← n1]; refine I_mono ((hA.mul hφ).pow 2) (hφ.pow 2) (fun x => ?_)
      have := abs_le.1 (A1 x)
      have q : A x ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) q
    have b3 := I_cs (hA.mul hφ) (cg k)
    have rl : 0 ≤ r ^ k * l ^ k := by positivity
    have b4 : I (fun x => (A x * φ x) * g k x) ≤ r ^ k * l ^ k := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq (b3.trans ?_) rl)
      calc _ ≤ 1 * nr (g k) := mul_le_mul_of_nonneg_right b2 (nr_nn _)
        _ ≤ _ := by rw [one_mul]; exact gk
    have lk : 0 < l ^ k := pow_pos l0 k
    have b5 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ 2 * (c * l ^ k))
    have : 0 ≤ (l ^ k) ^ 2 * (c ^ 2 * a + (2 * c * r ^ k + (r ^ k) ^ 2)) := by nlinarith
    exact nonneg_of_mul_nonneg_right this (pow_pos lk 2)
  have t1 : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  have t2 : Filter.Tendsto (fun k : ℕ => c ^ 2 * a + (2 * c * r ^ k + (r ^ k) ^ 2)) Filter.atTop
      (nhds (c ^ 2 * a + (2 * c * 0 + 0 ^ 2))) := ((t1.const_mul (2 * c)).add (t1.pow 2)).const_add _
  have := ge_of_tendsto' t2 cot
  have q : 0 ≤ c ^ 2 * a := by linarith
  exact nonneg_of_mul_nonneg_right q (pow_pos c0 2)
end lim

/-! ## Lado par: el lazo recto no puede ser chico en media cuadratica -/
section par
variable {R' : Ret d} {β r l : ℝ}

/-- s(u t⁻¹)² - 1/4 es de tipo positivo -/
noncomputable def zeta (a : Fin 4 × Fin 4) (u : SU2) : ℝ := xi a.1 u * xi a.2 u - if a.1 = a.2 then 1/4 else 0
theorem zeta_pd (u t : SU2) : sU (u * t⁻¹) ^ 2 - 1/4 = ∑ a, zeta a u * zeta a t := by
  have hu := esfera u; have ht := esfera t
  rw [sU_pd, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, zeta] at *
  simp only [show ((0:Fin 4) = 1) = False by decide, show ((0:Fin 4) = 2) = False by decide, show ((0:Fin 4) = 3) = False by decide,
    show ((1:Fin 4) = 0) = False by decide, show ((1:Fin 4) = 2) = False by decide, show ((1:Fin 4) = 3) = False by decide,
    show ((2:Fin 4) = 0) = False by decide, show ((2:Fin 4) = 1) = False by decide, show ((2:Fin 4) = 3) = False by decide,
    show ((3:Fin 4) = 0) = False by decide, show ((3:Fin 4) = 1) = False by decide, show ((3:Fin 4) = 2) = False by decide,
    if_true, if_false]
  linear_combination (1/4) * hu + (1/4) * ht

theorem P_jun {n : ℕ} [NeZero n] (a : ZMod n → R'.C SU2) (b : ZMod n → R'.V → SU2) (v : R'.V) (k : ℕ) :
    P (Ret.cons n R') (jun R' n a b) 0 ((0 : ZMod n), v) k = (List.ofFn (fun i : Fin k => b ((i:ℕ) : ZMod n) v)).prod := by
  have it : ∀ k : ℕ, ((Ret.cons n R').σ 0)^[k] ((0 : ZMod n), v) = ((k : ZMod n), v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih]; change (((k:ZMod n) + 1), v) = _; push_cast; rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [P]; rw [ih, it, List.ofFn_succ', List.concat_eq_append, List.prod_append]; simp [jun]

/-- positividad por reflexion para funciones de la clase -/
theorem cad_pos (m : ℕ) {f : (Ret.cons (m+m+2) R').C SU2 → ℝ} (cf : Continuous f) (hf : Cad R' (m+m+2) f) (v : R'.V)
    {ι : Type} [Fintype ι] {F : SU2 → ℝ} (hF : Continuous F) (ζ : ι → SU2 → ℝ) (hζ : ∀ a, Continuous (ζ a))
    (hd : ∀ u t, F (u * t⁻¹) = ∑ a, ζ a u * ζ a t) :
    0 ≤ I (fun x => F (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) * f x) := by
  classical
  obtain ⟨Ω, i1, κ, hκ, ef⟩ := hf
  have q := posi hκ v m hF ζ hζ hd
  rw [← ciclo_h hκ v (m+m) hF] at q
  have hh : ∀ (a : ZMod (m+m+2) → R'.C SU2) (b : ZMod (m+m+2) → R'.V → SU2),
      P (Ret.cons (m+m+2) R') (jun R' (m+m+2) a b) 0 ((0 : ZMod (m+m+2)), v) (m+m+2)
        = hol (j := m+m+2) v b := by
    intro a b; rw [P_jun]; unfold hol; congr 2; ext i
    exact congrArg (fun t => b t v) (ZMod.natCast_zmod_val (n := m+m+2) i)
  have cP := P_cont (Ret.cons (m+m+2) R') 0 ((0 : ZMod (m+m+2)), v) (m+m+2)
  have c0 : Continuous (fun x => F (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) * f x) := (hF.comp cP).mul cf
  rw [I_jun c0]
  let Φ : (ZMod (m+m+2) → R'.C SU2) × (ZMod (m+m+2) → Ω) →* (ZMod (m+m+2) → Ω × R'.C SU2) :=
    { toFun := fun q t => (q.2 t, q.1 t), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Φ := by
    change Continuous (fun (q : (ZMod (m+m+2) → R'.C SU2) × (ZMod (m+m+2) → Ω)) t => (q.2 t, q.1 t)); fun_prop
  have hs : Surjective Φ := fun o => ⟨(fun t => (o t).2, fun t => (o t).1), rfl⟩
  have cc : Continuous (fun x : (ZMod (m+m+2) → Ω × R'.C SU2) × (ZMod (m+m+2) → R'.V → SU2) =>
      (∏ t, κ (x.1 t) (x.2 t) (x.1 (t+1))) * F (hol (j := m+m+2) v x.2)) :=
    (continuous_finset_prod _ (fun t _ => hκ.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
      (hF.comp ((hol_cont (j := m+m+2) v).comp continuous_snd))
  have e : I (fun a : ZMod (m+m+2) → R'.C SU2 => I (fun b : ZMod (m+m+2) → R'.V → SU2 =>
      F (P (Ret.cons (m+m+2) R') (jun R' (m+m+2) a b) 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) * f (jun R' (m+m+2) a b)))
      = I (fun p : ZMod (m+m+2) → Ω × R'.C SU2 => I (fun b : ZMod (m+m+2) → R'.V → SU2 =>
        (∏ t, κ (p t) (b t) (p (t+1))) * F (hol (j := m+m+2) v b))) := by
    have cI1 := cI (F := fun (p : ZMod (m+m+2) → Ω × R'.C SU2) (b : ZMod (m+m+2) → R'.V → SU2) =>
      (∏ t, κ (p t) (b t) (p (t+1))) * F (hol (j := m+m+2) v b)) cc
    have cI2 := cI1.comp hc
    rw [← I_hom Φ hc hs cI1]
    refine Eq.trans ?_ (I_prod cI2).symm
    congr 1; ext a
    have c3 : Continuous (fun x : (ZMod (m+m+2) → R'.V → SU2) × (ZMod (m+m+2) → Ω) =>
        (∏ t, κ (x.2 t, a t) (x.1 t) (x.2 (t+1), a (t+1))) * F (hol (j := m+m+2) v x.1)) :=
      (continuous_finset_prod _ (fun t _ => hκ.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
        (hF.comp ((hol_cont (j := m+m+2) v).comp continuous_fst))
    refine Eq.trans ?_ (I_swap c3)
    congr 1; ext b
    rw [hh, ef, ← I_mul]; congr 1; ext o
    change _ = (∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1))) * F (hol (j := m+m+2) v b); ring
  rw [e]; exact q

/-- las potencias de T sobre 1 son invariantes y de la clase -/
theorem pw_cad {n : ℕ} [NeZero n] (hR : Conm (Ret.cons n R')) (k : ℕ) :
    (∀ g y, pw (KK (Ret.cons n R') β) k (act (Ret.cons n R') g y) = pw (KK (Ret.cons n R') β) k y)
      ∧ Cad R' n (pw (KK (Ret.cons n R') β) k) := by
  have hw := wb_peso esc_SU2 β
  induction k with
  | zero => exact ⟨fun _ _ => rfl, cad_uno⟩
  | succ k ih =>
    exact ⟨fun g y => congrArg I (funext (fun z => congrArg (fun s => s * pw (KK (Ret.cons n R') β) k z) (KK_act hR g y z))),
      cad_op hw hR (pw_cont (K_cont hw _) k) ih.1 ih.2⟩

/-- **el lazo recto no es chico**: con lado par, ∫ s(Ω)² φ² ≥ 1/4 -/
theorem lazo_grande (m : ℕ) (hR : Conm (Ret.cons (m+m+2) R')) {φ : (Ret.cons (m+m+2) R').C SU2 → ℝ}
    (h : Hue (KK (Ret.cons (m+m+2) R') β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (v : R'.V) :
    1/4 ≤ I (fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2 * φ x ^ 2) := by
  have hw := wb_peso esc_SU2 β
  have cs : Continuous (fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2) :=
    (s_cont (P_cont _ _ _ _)).pow 2
  have hφ := h.cont
  have key := h.limite (K_cont hw _) (K_sim hw _) r0 r1
    (A := fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2 - 1/4)
    (cs.sub continuous_const)
    (fun x => by
      have a := abs_le.1 (esc_SU2.abs (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)))
      rw [abs_le]; constructor <;> nlinarith)
    (fun k => by
      obtain ⟨-, c⟩ := pw_cad (β := β) hR k
      have cc : Cad R' (m+m+2) (fun x => pw (KK (Ret.cons (m+m+2) R') β) k x ^ 2) := by
        have := cad_mul c c; simp only [← pow_two] at this; exact this
      exact cad_pos m ((pw_cont (K_cont hw _) k).pow 2) cc v (F := fun u => sU u ^ 2 - 1/4)
        (((s_cont continuous_id).pow 2).sub continuous_const) zeta
        (fun a => ((xi_cont a.1).mul (xi_cont a.2)).sub continuous_const) zeta_pd)
  have e : (fun x => (sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2 - 1/4) * φ x ^ 2)
      = fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2 * φ x ^ 2 - (1/4) * φ x ^ 2 := by
    ext x; ring
  rw [e, I_sub (cs.mul (hφ.pow 2)) ((hφ.pow 2).const_mul _), I_mul] at key
  have : I (fun x => φ x ^ 2) = 1 := h.uno
  rw [this] at key; linarith

/-- la traza del lazo no depende del punto base -/
theorem lazo_base {d : ℕ} (R : Ret d) (x : R.C SU2) (i : Fin d) (v : R.V) (k : ℕ) :
    x i v * P R x i (R.σ i v) k = P R x i v (k+1) := by
  induction k with
  | zero => simp [P]
  | succ k ih => 
    change x i v * (P R x i (R.σ i v) k * x i ((R.σ i)^[k] (R.σ i v))) = P R x i v (k+1) * x i ((R.σ i)^[k+1] v)
    rw [← mul_assoc, ih, iterate_succ_apply]
theorem lazo_base' {d : ℕ} (R : Ret d) (x : R.C SU2) (i : Fin d) (v : R.V) {n : ℕ} (hv : (R.σ i)^[n] v = v) :
    sU (P R x i (R.σ i v) n) = sU (P R x i v n) := by
  have a := lazo_base R x i v n
  have b : P R x i v (n+1) = P R x i v n * x i v := by change _ * x i ((R.σ i)^[n] v) = _; rw [hv]
  rw [b] at a
  rw [show P R x i (R.σ i v) n = (x i v)⁻¹ * (P R x i v n * x i v) by rw [← a, inv_mul_cancel_left], esc_SU2.cyc]
  congr 1; group

/-- si el lazo en la direccion i no es chico en media cuadratica, el hueco obliga a 1 - r ≤ 4 n² ε(β) -/
theorem no_hueco_lazo {d : ℕ} {R : Ret d} [Nonempty R.V] {n : ℕ} [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c)
    (hR : Conm R) (hb : ∀ a, Bijective (R.σ a)) (pi : ∀ v, (R.σ i)^[n] v = v)
    {φ : R.C SU2 → ℝ} (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β)
    (tam : ∀ v, 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ 4 * (n:ℝ) ^ 2 * eps d β := by
  let f : R.V → R.C SU2 → ℝ := fun v x => sU (P R x i v n)
  have cf : ∀ v, Continuous (f v) := fun v => s_cont (P_cont R i v n)
  have inv : ∀ v g x, f v (act R g x) = f v x := by
    intro v g x; change sU (P R (act R g x) i v n) = sU (P R x i v n)
    rw [P_act, pi, esc_SU2.cyc]; congr 1; group
  have med : ∀ v, I (fun x => f v x * φ x ^ 2) = 0 := by
    intro v
    refine impar h r0 r1 (cz R i c (c v)) (KK_cz hc _) (fun x => ?_)
    change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hc, s_q1]
  have tamJ : ∀ v, l * (1/4) ≤ J R β φ (fun p => f v p.1 ^ 2) := by
    intro v
    have := J_K h hR (a := fun x => f v x ^ 2) (b := fun _ => 1) ((cf v).pow 2) continuous_const (fun _ _ => rfl)
    simp only [mul_one, one_mul] at this
    rw [this]
    have e : (fun x => f v x ^ 2 * φ x * op (KK R β) (fun y => φ y) x) = fun x => l * (f v x ^ 2 * φ x ^ 2) := by
      ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
    rw [e, I_mul]; exact mul_le_mul_of_nonneg_left (tam v) h.l0.le
  have dir : ∀ v, 2 * (1 - r) * (l * (1/4)) ≤ J R β φ (fun p => (f v p.1 - f v p.2) ^ 2) := fun v =>
    (mul_le_mul_of_nonneg_left (tamJ v) (by linarith)).trans (dirichlet h hR r0 (cf v) (inv v) (med v))
  have cd : ∀ v, Continuous (fun p : R.C SU2 × R.C SU2 => (f v p.1 - f v p.2) ^ 2) := fun v =>
    (((cf v).comp continuous_fst).sub ((cf v).comp continuous_snd)).pow 2
  have s1 := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset R.V)) => dir v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← J_sum h cd] at s1
  have s2 := J_mono h (continuous_finset_sum _ (fun v _ => cd v)) ((S_cont R).const_mul (2 * (n:ℝ) ^ 2)) (fun p => by
    refine (Finset.sum_le_sum (fun v _ => s_dif (P R p.1 i v n) (P R p.2 i v n))).trans ((lazo_suma hb i p).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Finset.single_le_sum (f := fun a => Se R a p) (fun a _ => Se_nn R a p) (Finset.mem_univ i)
    unfold S; linarith [Sm_nn R p.1, Sm_nn R p.2])
  have e1 : J R β φ (fun p => (2 * (n:ℝ) ^ 2) * S R p) = 2 * n ^ 2 * J R β φ (S R) := by
    unfold J; rw [← I_mul]; congr 1; ext p; ring
  rw [e1] at s2
  have en := energia h hR hb r0 r1.le b0
  have V1 : (1:ℝ) ≤ Fintype.card R.V := by exact_mod_cast Fintype.card_pos
  set c := (Fintype.card R.V : ℝ)
  have l0 := h.l0
  have lg : 0 ≤ Real.log (2 * √(β * (2 * d + 1)) + 3) := Real.log_nonneg (by linarith [Real.sqrt_nonneg (β * (2 * d + 1))])
  have Je : J R β φ (S R) ≤ (l * c) * eps d β := by
    unfold eps; rw [← mul_div_assoc, le_div_iff₀ b0]
    have : l * (1 + 8 * (c * d) * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3)))
        ≤ l * c * (1 + 8 * d * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3))) := by nlinarith
    linarith
  have lc : 0 < l * c := mul_pos l0 (by linarith)
  have k1 := mul_le_mul_of_nonneg_left Je (by positivity : 0 ≤ 2 * (n:ℝ) ^ 2)
  have k2 : (l * c) * (1 - r) ≤ (l * c) * (4 * (n:ℝ) ^ 2 * eps d β) := by linarith
  exact le_of_mul_le_mul_left k2 lc

theorem gira0 {n : ℕ} [NeZero n] (k : ℕ) (v : ZMod n × R'.V) :
    ((Ret.cons n R').σ 0)^[k] v = (v.1 + (k : ZMod n), v.2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih]; change (v.1 + (k : ZMod n) + 1, v.2) = _; push_cast; rw [add_assoc]
theorem gira0n {n : ℕ} [NeZero n] (v : (Ret.cons n R').V) : ((Ret.cons n R').σ 0)^[n] v = v := by
  refine (gira0 (R' := R') n v).trans ?_; simp
theorem coord0 {n : ℕ} [NeZero n] : Coord (Ret.cons n R') 0 n (fun v : ZMod n × R'.V => v.1) := by
  refine ⟨fun _ => rfl, fun j hj v => ?_⟩
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj; rfl
theorem base0 {n : ℕ} [NeZero n] (x : (Ret.cons n R').C SU2) (w : R'.V) (t : ZMod n) :
    sU (P (Ret.cons n R') x 0 (t, w) n) = sU (P (Ret.cons n R') x 0 ((0 : ZMod n), w) n) := by
  have b : ∀ k : ℕ, sU (P (Ret.cons n R') x 0 ((k : ZMod n), w) n) = sU (P (Ret.cons n R') x 0 ((0 : ZMod n), w) n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := lazo_base' (Ret.cons n R') x 0 ((k : ZMod n), w) (gira0n _)
      have e : (Ret.cons n R').σ 0 ((k : ZMod n), w) = (((k+1 : ℕ) : ZMod n), w) := by
        change ((k : ZMod n) + 1, w) = _; push_cast; rfl
      rw [e] at this; exact this
  have := b (ZMod.val t)
  rwa [ZMod.natCast_zmod_val] at this

/-- **Teorema (lado par).** Si la direccion 0 tiene lado par n = 2m+2, un hueco de razon r obliga a
1 - r ≤ 4 n² ε(β), sin restriccion alguna sobre n y β. -/
theorem no_hueco_par [Nonempty R'.V] (m : ℕ) (hR : Conm (Ret.cons (m+m+2) R')) (hb : ∀ a, Bijective ((Ret.cons (m+m+2) R').σ a))
    {φ : (Ret.cons (m+m+2) R').C SU2 → ℝ} (h : Hue (KK (Ret.cons (m+m+2) R') β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) :
    1 - r ≤ 4 * ((m+m+2 : ℕ) : ℝ) ^ 2 * eps (d+1) β := by
  haveI : Nonempty (Ret.cons (m+m+2) R').V := by change Nonempty (ZMod (m+m+2) × R'.V); infer_instance
  refine no_hueco_lazo coord0 hR hb gira0n h r0 r1 b0 ?_
  rintro ⟨t, w⟩
  have e : (fun x => sU (P (Ret.cons (m+m+2) R') x 0 (t, w) (m+m+2)) ^ 2 * φ x ^ 2)
      = fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), w) (m+m+2)) ^ 2 * φ x ^ 2 := by
    ext x; rw [base0]
  rw [e]; exact lazo_grande m hR h r0 r1 w
end par

/-! ## Los cubos de lado par -/
/-- **Teorema.** Matriz de transferencia de SU(2) en el cubo periodico de lado par n, en 3+1 dimensiones y para
todo β > 0: un hueco de razon r obliga a 1 - r ≤ 4 n² (25 + 24 log(2√(7β)+3)) / β. -/
theorem cota_par (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    1 - r ≤ 4 * ((m+m+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+2)
  haveI : Nonempty (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)).V :=
    ⟨((0, 0, ()) : ZMod (m+m+2) × ZMod (m+m+2) × Unit)⟩
  have a := no_hueco_par (R' := Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)) m D.conm D.bij hh r0 r1 b0
  refine a.trans (le_of_eq ?_)
  unfold eps; push_cast
  rw [show β * (2 * 3 + 1) = 7 * β by ring]; ring
#print axioms no_hueco_par
#print axioms cota_par
end Y22
