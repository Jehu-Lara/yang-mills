import Y22.Tipo
import Y22.Lineal
/-! Y22, 9: la clase de cadenas con nucleo de tipo positivo, para lado impar. -/
open MeasureTheory Function Ym
namespace Y22

section hat
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V]
/-- nucleo de arista visto en P × (V → G) -/
def hat (κ : P → (V → G) → P → ℝ) (x y : P × (V → G)) : ℝ := κ x.1 (x.2⁻¹ * y.2) y.1
omit [DecidableEq V] in
theorem hat_nu {κ : P → (V → G) → P → ℝ} (h : Ari κ) : Nu (hat κ) := h.c (by fun_prop) (by fun_prop) (by fun_prop)

/-- ∫∫ f(u⁻¹u') = ∫ f -/
theorem I_dos {H : Type} [GC H] {f : H → ℝ} (hf : Continuous f) : I (fun w : H × H => f (w.1⁻¹ * w.2)) = I f := by
  have c : Continuous (fun w : H × H => f (w.1⁻¹ * w.2)) := hf.comp (by fun_prop)
  rw [I_prod c]; simp only [I_left]; exact I_const _

theorem Kh_gr {κ : P → (V → G) → P → ℝ} (h : Ari κ) (g : Gr (hat κ)) (v : V) : Gr (Kh κ v) := by
  have c : Continuous (fun x : (P × G) × (V → G) => (x.1.1, update x.2 v x.1.2)) :=
    (by fun_prop : Continuous (fun x : (P × G) × (V → G) => x.1.1)).prodMk (continuous_snd.update v (by fun_prop))
  have k := Gr.int (Y := P × G) (Ω := V → G) g (hat_nu h) c
  have e : Kh κ v = fun x y => I (fun w : (V → G) × (V → G) => hat κ (x.1, update w.1 v x.2) (y.1, update w.2 v y.2)) := by
    ext x y
    have : ∀ w : (V → G) × (V → G), hat κ (x.1, update w.1 v x.2) (y.1, update w.2 v y.2) = κ x.1 (update (w.1⁻¹ * w.2) v (x.2⁻¹ * y.2)) y.1 := by
      intro w; unfold hat; congr 1; ext i; by_cases q : i = v
      · subst q; simp
      · simp [q]
    simp only [this]
    exact (I_dos (f := fun b => κ x.1 (update b v (x.2⁻¹ * y.2)) y.1)
      (h.c continuous_const (continuous_id.update v continuous_const) continuous_const)).symm
  rw [e]; exact k

/-- **positividad con largo impar**: no hace falta reflejar, basta que el nucleo sea de tipo positivo -/
theorem posi_impar {κ : P → (V → G) → P → ℝ} (h : Ari κ) (g : Gr (hat κ)) (v : V) (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ}
    (hF : Continuous F) (ζ : ι → G → ℝ) (hζ : ∀ a, Continuous (ζ a)) (hd : ∀ u t, F (u * t⁻¹) = ∑ a, ζ a u * ζ a t) :
    0 ≤ I (fun p => I (fun u => Kp (Kh κ v) (m + m) (p, 1) (p, u) * F u)) := by
  have cK := (Kh_cont h v).kp (m+m)
  have gK := (Kh_gr h g v).impar (Kh_cont h v) (Kh_sim h v) m
  refine I_nonneg (fun p => ?_)
  have c0 : Continuous (fun u => Kp (Kh κ v) (m+m) (p, 1) (p, u) * F u) := (cK.c continuous_const (by fun_prop)).mul hF
  rw [← I_dos c0]
  have e : (fun w : G × G => Kp (Kh κ v) (m+m) (p, 1) (p, w.1⁻¹ * w.2) * F (w.1⁻¹ * w.2))
      = fun w => Kp (Kh κ v) (m+m) (p, w.1) (p, w.2) * ∑ a, ζ a w.1⁻¹ * ζ a w.2⁻¹ := by
    ext w
    have a := Kh_mueve h v (m+m) p p 1 (w.1⁻¹ * w.2) w.1
    rw [mul_one, mul_inv_cancel_left] at a
    rw [a, ← hd, inv_inv]
  rw [e]
  have cz : ∀ a, Continuous (fun u => ζ a u⁻¹) := fun a => (hζ a).comp continuous_inv
  exact Gr.pos (K := fun x y => Kp (Kh κ v) (m+m) (p, x) (p, y) * ∑ a, ζ a x⁻¹ * ζ a y⁻¹)
    ((gK.pull (f := fun u => (p, u)) (by fun_prop)).mul (cK.c (by fun_prop) (by fun_prop)) (Gr.sum cz)
      (continuous_finset_sum _ (fun a _ => ((cz a).comp continuous_fst).mul ((cz a).comp continuous_snd))))
    ((cK.c (by fun_prop) (by fun_prop)).mul
      (continuous_finset_sum _ (fun a _ => ((cz a).comp continuous_fst).mul ((cz a).comp continuous_snd))))

/-- la cadena cerrada, tambien con una sola arista -/
theorem ciclo_t {κ : P → (V → G) → P → ℝ} (h : Ari κ) (v : V) (j : ℕ) {F : G → ℝ} (hF : Continuous F) :
    I (fun p : Fin (j+1) → P => I (fun b : Fin (j+1) → V → G => (∏ i, κ (p i) (b i) (p (i+1))) * F (hol v b)))
      = I (fun p => I (fun u => Kp (Kh κ v) j (p, 1) (p, u) * F u)) := by
  cases j with
  | succ j => exact ciclo_h h v j hF
  | zero =>
    have un : ∀ {H : Type} [GC H] {f : H → ℝ}, Continuous f → I (fun p : Fin 1 → H => f (p 0)) = I f := by
      intro H _ f hf
      let Φ : (Fin 1 → H) →* H := { toFun := fun p => p 0, map_one' := rfl, map_mul' := fun _ _ => rfl }
      exact I_hom Φ (by change Continuous (fun p : Fin 1 → H => p 0); fun_prop) (fun x => ⟨fun _ => x, rfl⟩) hf
    have s1 : ∀ p : Fin 1 → P, I (fun b : Fin 1 → V → G => (∏ i, κ (p i) (b i) (p (i+1))) * F (hol v b))
        = I (fun u => Kh κ v (p 0, 1) (p 0, u) * F u) := by
      intro p
      rw [← un_paso h v (p 0) (p 0) 1 hF, ← un (f := fun b : V → G => κ (p 0) b (p 0) * F (1 * b v))
        ((h.c continuous_const continuous_id continuous_const).mul (hF.comp (by fun_prop)))]
      congr 1; ext b; simp [hol]
    simp only [zero_add] at s1 ⊢
    simp only [s1]
    exact un (f := fun p => I (fun u => Kh κ v (p, 1) (p, u) * F u))
      (cI (F := fun p u => Kh κ v (p, 1) (p, u) * F u) (((Kh_cont h v).c (by fun_prop) (by fun_prop)).mul (hF.comp continuous_snd)))
end hat

section cadp
variable {d : ℕ} {R' : Ret d} {n : ℕ} [NeZero n] {β : ℝ}
/-- la clase de cadenas, con nucleo de tipo positivo -/
def CadP (R' : Ret d) (n : ℕ) [NeZero n] (f : (Ret.cons n R').C SU2 → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : GC Ω) (κ : Ω × R'.C SU2 → (R'.V → SU2) → Ω × R'.C SU2 → ℝ), Ari κ ∧ Gr (hat κ) ∧
    ∀ a b, f (jun R' n a b) = I (fun o : ZMod n → Ω => ∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1)))

theorem cadp_uno : CadP R' n (fun _ => 1) :=
  ⟨SU2, inferInstance, fun _ _ _ => 1, ⟨continuous_const, fun _ _ _ => rfl⟩, Gr.uno, fun a b => by simp [I_const]⟩

theorem cadp_mul {f g : (Ret.cons n R').C SU2 → ℝ} (hf : CadP R' n f) (hg : CadP R' n g) : CadP R' n (fun x => f x * g x) := by
  obtain ⟨Ω, i1, κ, hκ, pκ, ef⟩ := hf
  obtain ⟨Ω', i2, κ', hκ', pκ', eg⟩ := hg
  refine ⟨Ω × Ω', inferInstance, fun p b q => κ (p.1.1, p.2) b (q.1.1, q.2) * κ' (p.1.2, p.2) b (q.1.2, q.2),
    ⟨(hκ.c (by fun_prop) (by fun_prop) (by fun_prop)).mul (hκ'.c (by fun_prop) (by fun_prop) (by fun_prop)),
      fun p b q => by rw [hκ.sim, hκ'.sim]⟩, ?_, fun a b => ?_⟩
  · have n1 : Nu (fun x y : ((Ω × Ω') × R'.C SU2) × (R'.V → SU2) => hat κ ((x.1.1.1, x.1.2), x.2) ((y.1.1.1, y.1.2), y.2)) :=
      (hat_nu hκ).c (by fun_prop) (by fun_prop)
    have n2 : Nu (fun x y : ((Ω × Ω') × R'.C SU2) × (R'.V → SU2) => hat κ' ((x.1.1.2, x.1.2), x.2) ((y.1.1.2, y.1.2), y.2)) :=
      (hat_nu hκ').c (by fun_prop) (by fun_prop)
    exact (pκ.pull (f := fun x : ((Ω × Ω') × R'.C SU2) × (R'.V → SU2) => ((x.1.1.1, x.1.2), x.2)) (by fun_prop)).mul n1
      (pκ'.pull (f := fun x : ((Ω × Ω') × R'.C SU2) × (R'.V → SU2) => ((x.1.1.2, x.1.2), x.2)) (by fun_prop)) n2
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

/-- el peso de arista es de tipo positivo despues de repartir el calibre -/
theorem ar_gr (b0 : 0 ≤ β) : Gr (hat (V := R'.V) (G := SU2) (ar (wb sU β) R')) := by
  have hw := wb_peso esc_SU2 β
  let η : (R'.V × Fin d) × Fin 4 → R'.C SU2 × (R'.V → SU2) → ℝ := fun t x =>
    √(β/2) * xi t.2 (x.2 t.1.1 * x.1 t.1.2 t.1.1 * (x.2 (R'.σ t.1.2 t.1.1))⁻¹)
  have cη : ∀ t, Continuous (η t) := fun t => ((xi_cont t.2).comp (by fun_prop)).const_mul _
  have cM := Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (M_cont hw R'))
  have e : hat (V := R'.V) (G := SU2) (ar (wb sU β) R') = fun x y => (√(√(M (wb sU β) R' x.1)) * √(√(M (wb sU β) R' y.1)))
      * Real.exp (∑ t, η t x * η t y) := by
    ext x y
    unfold hat ar
    rw [Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) (eg_pos hw _ _ _).le), Real.sqrt_mul (Real.sqrt_nonneg _)]
    have : eg (wb sU β) R' x.1 (x.2⁻¹ * y.2) y.1 = Real.exp (2 * ∑ t, η t x * η t y) := by
      unfold eg wb
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      congr 1
      have s : sU ((x.2⁻¹ * y.2) v * y.1 i v * ((x.2⁻¹ * y.2) (R'.σ i v))⁻¹ * (x.1 i v)⁻¹)
          = sU ((y.2 v * y.1 i v * (y.2 (R'.σ i v))⁻¹) * (x.2 v * x.1 i v * (x.2 (R'.σ i v))⁻¹)⁻¹) := by
        have : (x.2⁻¹ * y.2) v * y.1 i v * ((x.2⁻¹ * y.2) (R'.σ i v))⁻¹ * (x.1 i v)⁻¹
            = (x.2 v)⁻¹ * ((y.2 v * y.1 i v * (y.2 (R'.σ i v))⁻¹) * (x.2 (R'.σ i v) * (x.1 i v)⁻¹)) := by
          simp only [Pi.mul_apply, Pi.inv_apply]; group
        rw [this, esc_SU2.cyc]; congr 1; group
      rw [s, sU_pd, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have := Real.mul_self_sqrt (by linarith : 0 ≤ β/2)
      simp only [η]
      linear_combination (-2 * (xi c (x.2 v * x.1 i v * (x.2 (R'.σ i v))⁻¹) * xi c (y.2 v * y.1 i v * (y.2 (R'.σ i v))⁻¹))) * this
    rw [this, ← Real.exp_half]
    rw [show 2 * (∑ t, η t x * η t y) / 2 = ∑ t, η t x * η t y by ring]; ring
  rw [e]
  have nS : Nu (fun x y => ∑ t, η t x * η t y) :=
    continuous_finset_sum _ (fun t _ => ((cη t).comp continuous_fst).mul ((cη t).comp continuous_snd))
  have cF : Continuous (fun x : R'.C SU2 × (R'.V → SU2) => √(√(M (wb sU β) R' x.1))) := cM.comp continuous_fst
  exact (Gr.fac cF).mul ((cF.comp continuous_fst).mul (cF.comp continuous_snd)) ((Gr.sum cη).exp nS) (Real.continuous_exp.comp nS)

/-- el peso temporal de los enlaces de arista, igual -/
theorem WB_gr (b0 : 0 ≤ β) : Gr (fun x y : (R'.V → SU2) × (R'.V → SU2) => WB (R' := R') (wb sU β) (x.1⁻¹ * y.1) (x.2⁻¹ * y.2)) := by
  let η : R'.V × Fin 4 → (R'.V → SU2) × (R'.V → SU2) → ℝ := fun t x => √β * xi t.2 (x.2 t.1 * (x.1 t.1)⁻¹)
  have cη : ∀ t, Continuous (η t) := fun t => ((xi_cont t.2).comp (by fun_prop)).const_mul _
  have e : (fun x y : (R'.V → SU2) × (R'.V → SU2) => WB (R' := R') (wb sU β) (x.1⁻¹ * y.1) (x.2⁻¹ * y.2))
      = fun x y => Real.exp (∑ t, η t x * η t y) := by
    ext x y
    unfold WB wb
    rw [Fintype.sum_prod_type, Real.exp_sum]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    congr 1
    have s : sU ((x.2⁻¹ * y.2) v * ((x.1⁻¹ * y.1) v)⁻¹) = sU ((y.2 v * (y.1 v)⁻¹) * (x.2 v * (x.1 v)⁻¹)⁻¹) := by
      have : (x.2⁻¹ * y.2) v * ((x.1⁻¹ * y.1) v)⁻¹ = (x.2 v)⁻¹ * ((y.2 v * (y.1 v)⁻¹) * x.1 v) := by
        simp only [Pi.mul_apply, Pi.inv_apply]; group
      rw [this, esc_SU2.cyc]; congr 1; group
    rw [s, sU_pd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have := Real.mul_self_sqrt b0
    simp only [η]
    linear_combination (-(xi c (x.2 v * (x.1 v)⁻¹) * xi c (y.2 v * (y.1 v)⁻¹))) * this
  rw [e]
  exact (Gr.sum cη).exp (continuous_finset_sum _ (fun t _ => ((cη t).comp continuous_fst).mul ((cη t).comp continuous_snd)))

end cadp
end Y22
