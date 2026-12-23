import Ym.Autovector
/-! De una desigualdad de trazas a la brecha. -/
open Function Filter Topology
namespace Ym
variable {X : Type} [GC X] {K : X → X → ℝ}

theorem nr_op2 (hK : Nu K) (sK : Sim K) {f : X → ℝ} (hf : Continuous f) :
    nr (op K f) = I (fun x => op K (op K f) x * f x) := by
  rw [op_sim hK sK (op_cont hK hf) hf]; unfold nr; congr 1; ext x; ring

/-- desarrollo de ‖a - ν b‖^2 -/
theorem nr_dif {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ν : ℝ) :
    nr (fun x => a x - ν * b x) = nr a - 2 * ν * I (fun x => a x * b x) + ν ^ 2 * nr b := by
  have e : (fun x => (a x - ν * b x) ^ 2) = fun x => (a x ^ 2 - (2 * ν) * (a x * b x)) + ν ^ 2 * b x ^ 2 := by
    ext x; ring
  unfold nr
  rw [e, I_add ((ha.pow 2).sub ((ha.mul hb).const_mul _)) ((hb.pow 2).const_mul _),
    I_sub (ha.pow 2) ((ha.mul hb).const_mul _), I_mul, I_mul]

/-- **Autovector dominante** de un nucleo continuo, simetrico y estrictamente positivo -/
theorem autovector (hK : Nu K) (sK : Sim K) (K0 : ∀ x y, 0 < K x y) :
    ∃ (l : ℝ) (φ : X → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧ (∀ x, op K φ x = l * φ x) ∧
      ∀ f : X → ℝ, Continuous f → nr (op K f) ≤ l ^ 2 * nr f := by
  obtain ⟨ν, hν, hsup, happ⟩ := existe_nu hK K0
  choose f hf hf1 hfn using fun n : ℕ => happ (1 / ((n:ℝ) + 1)) (by positivity)
  obtain ⟨χ, φ, hφ, ht⟩ := compacto hK f hf hf1
  let T := opC hK
  let kf : ℕ → C(X, ℝ) := fun n => ⟨op K (f (φ n)), op_cont hK (hf _)⟩
  have ht' : Tendsto kf atTop (𝓝 χ) := ht
  -- ‖K f_n‖^2 → ν
  have hn : Tendsto (fun n => nr (kf n)) atTop (𝓝 ν) := by
    have h1 : Tendsto (fun n : ℕ => ν - 1 / (((φ n : ℕ):ℝ) + 1)) atTop (𝓝 ν) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa using this.const_sub ν
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => (hfn (φ n)).le) (fun n => ?_)
    have := hsup _ (hf (φ n)); rwa [hf1, mul_one] at this
  have nχ : nr χ = ν := tendsto_nhds_unique ((nr_continua.tendsto χ).comp ht') hn
  -- G F = K K (K F) - ν K F
  let G : C(X, ℝ) → C(X, ℝ) := fun F => T (T (T F)) - ν • T F
  have hG : Continuous G := by fun_prop
  have dos : ∀ n, nr (G (kf n)) ≤ ν ^ 2 * (ν ^ 2 - ν * nr (kf n)) := by
    intro n
    have cf := hf (φ n)
    have ck := op_cont hK cf
    have ckk := op_cont hK ck
    let g : X → ℝ := fun x => op K (op K (f (φ n))) x - ν * f (φ n) x
    have cg : Continuous g := ckk.sub (cf.const_mul ν)
    have e : ∀ x, G (kf n) x = op K (op K g) x := by
      intro x
      have e1 : op K g = fun x => op K (op K (op K (f (φ n)))) x - ν * op K (f (φ n)) x := by
        ext x; have := op_lin hK ckk cf 1 (-ν) x
        simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this; exact this
      have := op_lin hK (op_cont hK ckk) ck 1 (-ν) x
      simp only [one_mul, neg_mul, ← sub_eq_add_neg] at this
      rw [e1, this]; rfl
    have e' : nr (G (kf n)) = nr (op K (op K g)) := by unfold nr; congr 1; ext x; rw [e x]
    have b1 := hsup _ (op_cont hK cg); have b2 := hsup _ cg
    have b3 : nr g ≤ ν ^ 2 - ν * nr (kf n) := by
      rw [nr_dif ckk cf ν, ← nr_op2 hK sK cf, hf1]
      have := hsup _ ck; have h2 := hsup _ cf; rw [hf1, mul_one] at h2
      have h3 : nr (kf n) = nr (op K (f (φ n))) := rfl
      rw [h3]; nlinarith
    rw [e']
    calc _ ≤ ν * nr (op K g) := b1
      _ ≤ ν * (ν * nr g) := mul_le_mul_of_nonneg_left b2 hν.le
      _ = ν ^ 2 * nr g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b3 (sq_nonneg _)
  have G0 : nr (G χ) ≤ 0 := by
    have l1 : Tendsto (fun n => nr (G (kf n))) atTop (𝓝 (nr (G χ))) :=
      ((nr_continua.comp hG).tendsto χ).comp ht'
    have l2 : Tendsto (fun n => ν ^ 2 * (ν ^ 2 - ν * nr (kf n))) atTop (𝓝 (ν ^ 2 * (ν ^ 2 - ν * ν))) :=
      ((hn.const_mul ν).const_sub _).const_mul _
    have := le_of_tendsto_of_tendsto' l1 l2 dos
    linarith [show ν ^ 2 * (ν ^ 2 - ν * ν) = 0 by ring]
  -- φ0 = K χ, K K φ0 = ν φ0, φ0 ≠ 0
  let p : X → ℝ := op K χ
  have cp : Continuous p := op_cont hK χ.continuous
  have pe : ∀ x, op K (op K p) x = ν * p x := by
    intro x
    have := nr_cero (G χ).continuous G0 x
    have h2 : G χ x = op K (op K p) x - ν * p x := rfl
    rw [h2] at this; linarith
  have np : 0 < nr p := by
    rcases (nr_nn p).eq_or_lt with h | h
    · exfalso
      have z := nr_cero cp h.symm.le
      have ort : ∀ n, I (fun x => χ x * kf n x) = 0 := by
        intro n
        have := op_sim hK sK χ.continuous (hf (φ n))
        have h3 : I (fun x => op K χ x * f (φ n) x) = 0 := by
          have : (fun x => op K χ x * f (φ n) x) = fun _ => 0 := by ext x; rw [show op K χ x = p x from rfl, z x, zero_mul]
          rw [this, I_const]
        rw [h3] at this; exact this.symm
      -- ‖χ - K f_n‖^2 = ν + ‖K f_n‖^2 → 2ν, pero tiende a 0
      have l1 : Tendsto (fun n => nr (χ - kf n)) atTop (𝓝 (nr (χ - χ))) :=
        (nr_continua.tendsto (χ - χ)).comp (ht'.const_sub χ)
      have e0 : nr (χ - χ : C(X, ℝ)) = 0 := by unfold nr; simp [I_const]
      have e1 : ∀ n, nr (χ - kf n) = ν + nr (kf n) := by
        intro n
        have := nr_dif χ.continuous (kf n).continuous 1
        rw [show nr (χ - kf n : C(X, ℝ)) = nr (fun x => χ x - 1 * kf n x) by unfold nr; congr 1; ext x; simp, this,
          ort n, nχ]; ring
      simp only [e1] at l1
      have := tendsto_nhds_unique l1 (hn.const_add ν)
      rw [e0] at this; linarith
    · exact h
  -- |φ0| tambien
  let q : X → ℝ := fun x => |p x|
  have cq : Continuous q := cp.abs
  have nq : nr q = nr p := by unfold nr; congr 1; ext x; exact sq_abs _
  have mono : ∀ {a b : X → ℝ}, Continuous a → Continuous b → (∀ x, a x ≤ b x) → ∀ x, op K a x ≤ op K b x := by
    intro a b ha hb hab x
    exact I_mono ((hK.c continuous_const continuous_id).mul ha) ((hK.c continuous_const continuous_id).mul hb)
      (fun y => mul_le_mul_of_nonneg_left (hab y) (K0 x y).le)
  have abs1 : ∀ {a : X → ℝ}, Continuous a → ∀ x, |op K a x| ≤ op K (fun y => |a y|) x := by
    intro a ha x
    refine (I_abs _).trans (le_of_eq ?_)
    unfold op; congr 1; ext y; rw [abs_mul, abs_of_pos (K0 x y)]
  have qe : ∀ x, ν * q x ≤ op K (op K q) x := by
    intro x
    calc ν * q x = |op K (op K p) x| := by rw [pe x, abs_mul, abs_of_pos hν]
      _ ≤ op K (fun y => |op K p y|) x := abs1 (op_cont hK cp) x
      _ ≤ op K (op K q) x := mono (op_cont hK cp).abs (op_cont hK cq) (abs1 cp) x
  have ckq := op_cont hK cq
  have ckkq := op_cont hK ckq
  have qeq : ∀ x, op K (op K q) x - ν * q x = 0 := by
    refine nr_cero (ckkq.sub (cq.const_mul ν)) ?_
    rw [nr_dif ckkq cq ν]
    have b1 := hsup _ ckq; have b2 := hsup _ cq
    have b3 : ν * nr q ≤ I (fun x => op K (op K q) x * q x) := by
      unfold nr; rw [← I_mul]
      exact I_mono ((cq.pow 2).const_mul _) (ckkq.mul cq) (fun x => by
        have := mul_le_mul_of_nonneg_right (qe x) (abs_nonneg (p x) : 0 ≤ q x); nlinarith)
    have b4 : nr (op K (op K q)) ≤ ν ^ 2 * nr q := by nlinarith
    nlinarith
  -- φ = K q + √ν q
  set l := √ν with hl
  have l0 : 0 < l := Real.sqrt_pos.2 hν
  have l2 : l ^ 2 = ν := Real.sq_sqrt hν.le
  let r : X → ℝ := fun x => 1 * op K q x + l * q x
  have cr : Continuous r := (ckq.const_mul 1).add (cq.const_mul l)
  have re : ∀ x, op K r x = l * r x := by
    intro x
    rw [op_lin hK ckq cq 1 l x]
    have := qeq x; simp only [r]; rw [one_mul, one_mul, mul_add, ← mul_assoc, ← pow_two, l2]; linarith
  have q0 : ∀ x, 0 ≤ q x := fun x => abs_nonneg _
  have kq0 : ∀ x, 0 ≤ op K q x := fun x => I_nonneg (fun y => mul_nonneg (K0 x y).le (q0 y))
  have rq : ∀ x, l * q x ≤ r x := fun x => by simp only [r]; linarith [kq0 x]
  have nr0 : 0 < nr r := by
    have : l ^ 2 * nr q ≤ nr r := by
      unfold nr; rw [← I_mul]
      refine I_mono ((cq.pow 2).const_mul _) (cr.pow 2) (fun x => ?_)
      have := pow_le_pow_left₀ (mul_nonneg l0.le (q0 x)) (rq x) 2; rwa [mul_pow] at this
    rw [nq] at this
    exact lt_of_lt_of_le (mul_pos (pow_pos l0 2) np) this
  have r0 : ∀ x, 0 ≤ r x := fun x => le_trans (mul_nonneg l0.le (q0 x)) (rq x)
  -- estrictamente positiva
  have rpos : ∀ x, 0 < r x := by
    intro x
    have h1 : 0 < op K r x := by
      have hc : Continuous (fun y => K x y * r y) := (hK.c continuous_const continuous_id).mul cr
      rcases (I_nonneg (fun y => mul_nonneg (K0 x y).le (r0 y)) : 0 ≤ op K r x).eq_or_lt with h | h
      · exfalso
        obtain ⟨y, hy⟩ : ∃ y, r y ≠ 0 := by
          by_contra hh; push_neg at hh
          have : nr r = 0 := by unfold nr; simp [hh, I_const]
          linarith
        have := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := hm X) (f := fun y => K x y * r y)
          (x := y) hc (HasCompactSupport.of_compactSpace _) (fun y => mul_nonneg (K0 x y).le (r0 y))
          (mul_ne_zero (K0 x y).ne' hy)
        have h' : ∫ y, K x y * r y ∂(hm X) = 0 := h.symm
        linarith
      · exact h
    rw [re x] at h1
    exact (mul_pos_iff_of_pos_left l0).1 h1
  -- normalizar
  let c := (√(nr r))⁻¹
  have c0 : 0 < c := inv_pos.2 (Real.sqrt_pos.2 nr0)
  refine ⟨l, fun x => c * r x, l0, cr.const_mul c, fun x => mul_pos c0 (rpos x), ?_, fun x => ?_, fun f hf => ?_⟩
  · have : nr (fun x => c * r x) = c ^ 2 * nr r := by unfold nr; rw [← I_mul]; congr 1; ext x; ring
    rw [this]; simp only [c]; rw [inv_pow, Real.sq_sqrt nr0.le]; exact inv_mul_cancel₀ nr0.ne'
  · have : op K (fun x => c * r x) x = c * op K r x := by unfold op; rw [← I_mul]; congr 1; ext y; ring
    rw [this, re x]; ring
  · rw [l2]; exact hsup f hf
end Ym
