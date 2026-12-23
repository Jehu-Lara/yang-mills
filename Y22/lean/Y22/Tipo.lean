import Y22.Par
/-! Y22, 8: nucleos que son limite uniforme de sumas finitas Σ η_t(x) η_t(y) con η_t continuas.
La clase es cerrada bajo producto, exponencial, cambio de variable e integral. -/
open MeasureTheory Function Ym
namespace Y22

section gr
variable {X Y Ω : Type} [GC X] [GC Y] [GC Ω]
/-- limite uniforme de sumas finitas de cuadrados -/
def Gr (K : X → X → ℝ) : Prop := ∀ ε > 0, ∃ (T : Type) (_ : Fintype T) (η : T → X → ℝ), (∀ t, Continuous (η t)) ∧
  ∀ x y, |K x y - ∑ t, η t x * η t y| ≤ ε

theorem Gr.sum {T : Type} [Fintype T] {η : T → X → ℝ} (h : ∀ t, Continuous (η t)) : Gr (fun x y => ∑ t, η t x * η t y) :=
  fun ε e => ⟨T, inferInstance, η, h, fun x y => by simp [e.le]⟩
theorem Gr.fac {f : X → ℝ} (h : Continuous f) : Gr (fun x y => f x * f y) :=
  fun ε e => ⟨Unit, inferInstance, fun _ => f, fun _ => h, fun x y => by simp [e.le]⟩
theorem Gr.lim {K : X → X → ℝ} (h : ∀ ε > 0, ∃ K', Gr K' ∧ ∀ x y, |K x y - K' x y| ≤ ε) : Gr K := by
  intro ε e
  obtain ⟨K', g, b⟩ := h (ε/2) (by linarith)
  obtain ⟨T, i, η, c, b'⟩ := g (ε/2) (by linarith)
  exact ⟨T, i, η, c, fun x y => (abs_sub_le _ (K' x y) _).trans (by linarith [b x y, b' x y])⟩
theorem Gr.pull {K : X → X → ℝ} (h : Gr K) {f : Y → X} (hf : Continuous f) : Gr (fun x y => K (f x) (f y)) := by
  intro ε e; obtain ⟨T, i, η, c, b⟩ := h ε e
  exact ⟨T, i, fun t y => η t (f y), fun t => (c t).comp hf, fun x y => b _ _⟩
theorem Gr.add {K L : X → X → ℝ} (h : Gr K) (h' : Gr L) : Gr (fun x y => K x y + L x y) := by
  intro ε e
  obtain ⟨T, i, η, c, b⟩ := h (ε/2) (by linarith)
  obtain ⟨T', i', η', c', b'⟩ := h' (ε/2) (by linarith)
  refine ⟨T ⊕ T', inferInstance, Sum.elim η η', fun t => by cases t <;> simp [c, c'], fun x y => ?_⟩
  rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have := abs_add_le (K x y - ∑ t, η t x * η t y) (L x y - ∑ t, η' t x * η' t y)
  calc _ = |(K x y - ∑ t, η t x * η t y) + (L x y - ∑ t, η' t x * η' t y)| := by congr 1; ring
    _ ≤ _ := by linarith [b x y, b' x y]
theorem Nu.cota {K : X → X → ℝ} (h : Nu K) : ∃ B, 1 ≤ B ∧ ∀ x y, |K x y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range (h.abs)).bddAbove
  exact ⟨max B 1, le_max_right _ _, fun x y => (hB ⟨(x, y), rfl⟩).trans (le_max_left _ _)⟩
theorem Gr.mul {K L : X → X → ℝ} (h : Gr K) (nK : Nu K) (h' : Gr L) (nL : Nu L) : Gr (fun x y => K x y * L x y) := by
  intro ε e
  obtain ⟨B, B1, hB⟩ := Nu.cota nK
  obtain ⟨C, C1, hC⟩ := Nu.cota nL
  let δ := min 1 (ε / (B + C + 1))
  have d0 : 0 < δ := lt_min one_pos (by positivity)
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ * (B + C + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨T, i, η, c, b⟩ := h δ d0
  obtain ⟨T', i', η', c', b'⟩ := h' δ d0
  refine ⟨T × T', inferInstance, fun t x => η t.1 x * η' t.2 x, fun t => (c _).mul (c' _), fun x y => ?_⟩
  have s : ∑ t : T × T', η t.1 x * η' t.2 x * (η t.1 y * η' t.2 y) = (∑ t, η t x * η t y) * ∑ t, η' t x * η' t y := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [s]
  set S := ∑ t, η t x * η t y
  set S' := ∑ t, η' t x * η' t y
  have hS : |S| ≤ B + 1 := by
    have := abs_sub_abs_le_abs_sub S (K x y); rw [abs_sub_comm] at this; linarith [b x y, hB x y]
  calc |K x y * L x y - S * S'| = |(K x y - S) * L x y + S * (L x y - S')| := by congr 1; ring
    _ ≤ |K x y - S| * |L x y| + |S| * |L x y - S'| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ δ * C + (B + 1) * δ := add_le_add (mul_le_mul (b x y) (hC x y) (abs_nonneg _) d0.le)
        (mul_le_mul hS (b' x y) (abs_nonneg _) (by linarith))
    _ ≤ ε := by linarith
theorem Gr.uno : Gr (fun _ _ : X => (1:ℝ)) := by simpa using Gr.fac (X := X) (f := fun _ => 1) continuous_const
theorem Gr.pow {K : X → X → ℝ} (h : Gr K) (nK : Nu K) (n : ℕ) : Gr (fun x y => K x y ^ n) := by
  induction n with
  | zero => simpa using Gr.uno
  | succ n ih => simp only [pow_succ]; exact ih.mul (nK.pow n) h nK
theorem Gr.parc {K : X → X → ℝ} (h : Gr K) (nK : Nu K) (N : ℕ) :
    Gr (fun x y => ∑ n ∈ Finset.range N, K x y ^ n / n.factorial) := by
  induction N with
  | zero =>
    have := Gr.fac (X := X) (f := fun _ => 0) continuous_const
    simpa using this
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    refine Gr.add ih ?_
    have g := (h.pow nK N).mul (nK.pow N) (Gr.fac (X := X) (f := fun _ => √(1 / N.factorial)) continuous_const)
      (by unfold Nu; fun_prop)
    simp only [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 1 / N.factorial)] at g
    simpa [div_eq_mul_inv] using g
theorem Gr.exp {K : X → X → ℝ} (h : Gr K) (nK : Nu K) : Gr (fun x y => Real.exp (K x y)) := by
  obtain ⟨B, B1, hB⟩ := Nu.cota nK
  refine Gr.lim (fun ε e => ?_)
  have hs : ∀ u : ℝ, HasSum (fun n : ℕ => u ^ n / n.factorial) (Real.exp u) := fun u => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hs B).tendsto_sum_nat) ε e
  have hN := hN N le_rfl
  refine ⟨fun x y => ∑ n ∈ Finset.range N, K x y ^ n / n.factorial, h.parc nK N, fun x y => ?_⟩
  · skip
    have t1 : ∀ u : ℝ, Real.exp u - ∑ n ∈ Finset.range N, u ^ n / n.factorial = ∑' n, u ^ (n + N) / (n + N).factorial := by
      intro u
      have := (hs u).summable.sum_add_tsum_nat_add N
      rw [(hs u).tsum_eq] at this; linarith
    have sB := (summable_nat_add_iff N).2 (hs B).summable
    have cc : ∀ n : ℕ, ‖K x y ^ (n + N) / (n + N).factorial‖ ≤ B ^ (n + N) / (n + N).factorial := by
      intro n; rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
      gcongr; exact hB x y
    rw [t1, ← Real.norm_eq_abs]
    refine (tsum_of_norm_bounded sB.hasSum cc).trans ?_
    rw [← t1]; rw [Real.dist_eq, abs_sub_comm] at hN; exact (le_abs_self _).trans hN.le

theorem I_sumf {T : Type} [Fintype T] {f : T → X → ℝ} (h : ∀ t, Continuous (f t)) : I (fun x => ∑ t, f t x) = ∑ t, I (f t) := by
  unfold I; exact integral_finset_sum _ (fun t _ => ci (h t))
theorem I_sep {a b : Ω → ℝ} (ha : Continuous a) (hb : Continuous b) : I (fun w : Ω × Ω => a w.1 * b w.2) = I a * I b := by
  rw [I_prod (by fun_prop)]; simp only [I_mul, I_mul']
/-- integrar variables auxiliares conserva la clase -/
theorem Gr.int {K : X → X → ℝ} (h : Gr K) (nK : Nu K) {f : Y × Ω → X} (hf : Continuous f) :
    Gr (fun x y => I (fun w : Ω × Ω => K (f (x, w.1)) (f (y, w.2)))) := by
  intro ε e; obtain ⟨T, i, η, c, b⟩ := h ε e
  refine ⟨T, i, fun t x => I (fun w => η t (f (x, w))), fun t => cI (F := fun x w => η t (f (x, w))) ((c t).comp hf), fun x y => ?_⟩
  have s : ∑ t, I (fun w => η t (f (x, w))) * I (fun w => η t (f (y, w))) = I (fun w : Ω × Ω => ∑ t, η t (f (x, w.1)) * η t (f (y, w.2))) := by
    rw [I_sumf (f := fun t (w : Ω × Ω) => η t (f (x, w.1)) * η t (f (y, w.2)))
      (fun t => ((c t).comp (by fun_prop)).mul ((c t).comp (by fun_prop)))]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    exact (I_sep (a := fun w => η t (f (x, w))) (b := fun w => η t (f (y, w))) ((c t).comp (by fun_prop)) ((c t).comp (by fun_prop))).symm
  have c1 : Continuous (fun w : Ω × Ω => K (f (x, w.1)) (f (y, w.2))) := nK.c (by fun_prop) (by fun_prop)
  have c2 : Continuous (fun w : Ω × Ω => ∑ t, η t (f (x, w.1)) * η t (f (y, w.2))) :=
    continuous_finset_sum _ (fun t _ => ((c t).comp (by fun_prop)).mul ((c t).comp (by fun_prop)))
  rw [s, ← I_sub c1 c2]
  refine (I_abs _).trans ((I_mono (c1.sub c2).abs continuous_const (fun w => b _ _)).trans (le_of_eq (I_const _)))
theorem Gr.pos {K : X → X → ℝ} (h : Gr K) (nK : Nu K) : 0 ≤ I (fun z : X × X => K z.1 z.2) := by
  refine le_of_forall_pos_le_add (fun ε e => ?_)
  obtain ⟨T, i, η, c, b⟩ := h ε e
  have c2 : Continuous (fun w : X × X => ∑ t, η t w.1 * η t w.2) :=
    continuous_finset_sum _ (fun t _ => ((c t).comp (by fun_prop)).mul ((c t).comp (by fun_prop)))
  have s : 0 ≤ I (fun w : X × X => ∑ t, η t w.1 * η t w.2) := by
    rw [I_sumf (f := fun t (w : X × X) => η t w.1 * η t w.2)
      (fun t => ((c t).comp (by fun_prop)).mul ((c t).comp (by fun_prop)))]
    exact Finset.sum_nonneg (fun t _ => by rw [I_sep (c t) (c t)]; exact mul_self_nonneg _)
  have k := I_mono c2 ((Continuous.add nK continuous_const : Continuous (fun z : X × X => K z.1 z.2 + ε)))
    (fun z => by linarith [(abs_le.1 (b z.1 z.2)).1])
  rw [I_add nK continuous_const, I_const] at k; linarith

/-- A K A es de la clase si K lo es y A es simetrico -/
theorem Gr.conj {A K : X → X → ℝ} (h : Gr K) (nK : Nu K) (nA : Nu A) (sA : Sim A) : Gr (Ym.comp A (comp K A)) := by
  have e : Ym.comp A (comp K A) = fun x y => I (fun w : X × X => (A x w.1 * A y w.2) * K w.1 w.2) := by
    ext x y
    rw [I_prod ((((nA.c continuous_const continuous_fst).mul (nA.c continuous_const continuous_snd)).mul nK))]
    unfold Ym.comp; congr 1; ext z; rw [← I_mul]; congr 1; ext w; rw [sA w y]; ring
  rw [e]
  exact Gr.int (K := fun p q : X × X => (A p.1 p.2 * A q.1 q.2) * K p.2 q.2) (f := id)
    ((Gr.fac (f := fun p : X × X => A p.1 p.2) nA).mul ((nA.c (by fun_prop) (by fun_prop)).mul (nA.c (by fun_prop) (by fun_prop)))
      (h.pull (f := fun p : X × X => p.2) continuous_snd) (nK.c (by fun_prop) (by fun_prop)))
    (((nA.c (by fun_prop) (by fun_prop)).mul (nA.c (by fun_prop) (by fun_prop))).mul (nK.c (by fun_prop) (by fun_prop))) continuous_id
/-- las potencias impares de K son de la clase -/
theorem Gr.impar {K : X → X → ℝ} (h : Gr K) (nK : Nu K) (sK : Sim K) (m : ℕ) : Gr (Kp K (m + m)) := by
  cases m with
  | zero => exact h
  | succ m =>
    have := h.conj nK (nK.kp m) (Sim.kp nK sK m)
    have e : Ym.comp (Kp K m) (comp K (Kp K m)) = Kp K (m + 1 + (m + 1)) := by
      change Ym.comp (Kp K m) (Kp K (m+1)) = _
      rw [kp_add nK]; congr 1; ring
    rwa [e] at this
end gr
end Y22
