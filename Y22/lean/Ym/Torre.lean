import Ym.Rho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
/-! Numeros: pesos exp(β s), cotas de la integral de un enlace, y la semilla en dimension 4
para 0 ≤ β ≤ 1/5. -/
open Function
namespace Ym
variable {G : Type} [GC G] {d : ℕ}

/-- lo que se usa de s(U) = ½ Re tr U en SU(2) -/
structure Esc (s : G → ℝ) : Prop where
  cont : Continuous s
  abs : ∀ x, |s x| ≤ 1
  cyc : ∀ a b, s (a * b) = s (b * a)
  inv : ∀ a, s a⁻¹ = s a
  seg : I (fun x => s x ^ 2) = 1/4
  imp : ∃ c : G, ∀ x, s (c * x) = - s x
  pd : ∃ (N : ℕ) (ξ : Fin N → G → ℝ), (∀ i, Continuous (ξ i)) ∧ ∀ x y, s (y * x⁻¹) = ∑ i, ξ i x * ξ i y

variable {s : G → ℝ}
/-- peso de Wilson -/
noncomputable def wb (s : G → ℝ) (β : ℝ) (x : G) : ℝ := Real.exp (β * s x)
noncomputable def nI (s : G → ℝ) (β : ℝ) : ℝ := I (wb s β)
/-- peso normalizado -/
noncomputable def wn (s : G → ℝ) (β : ℝ) (x : G) : ℝ := (nI s β)⁻¹ * wb s β x

theorem wb_peso (hs : Esc s) (β : ℝ) : Peso (wb s β) :=
  ⟨Real.continuous_exp.comp (hs.cont.const_mul β), fun x => Real.exp_pos _,
    fun a b => by unfold wb; rw [hs.cyc], fun a => by unfold wb; rw [hs.inv]⟩
theorem nI_pos (hs : Esc s) (β : ℝ) : 0 < nI s β := I_pos (wb_peso hs β).cont (wb_peso hs β).pos
theorem wn_peso (hs : Esc s) (β : ℝ) : Peso (wn s β) := by
  have h := wb_peso hs β; have p := inv_pos.2 (nI_pos hs β)
  exact ⟨h.cont.const_mul _, fun x => mul_pos p (h.pos x), fun a b => by unfold wn; rw [h.cyc],
    fun a => by unfold wn; rw [h.inv]⟩
theorem wn_norm (hs : Esc s) (β : ℝ) : I (wn s β) = 1 := by
  unfold wn; rw [I_mul]; exact inv_mul_cancel₀ (nI_pos hs β).ne'

/-! ### Cotas de la integral de un enlace -/
theorem fac_cota (n : ℕ) : 24 * 30 ^ n ≤ (2 * (n + 2)).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : 2 * (n + 1 + 2) = (2 * (n + 2)) + 1 + 1 := by ring
    rw [e, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h1 : 5 ≤ 2 * (n + 2) + 1 := by omega
    have h2 : 6 ≤ 2 * (n + 2) + 1 + 1 := by omega
    calc 24 * (30 ^ n * 30) = 6 * (5 * (24 * 30 ^ n)) := by ring
      _ ≤ _ := Nat.mul_le_mul h2 (Nat.mul_le_mul h1 ih)

theorem cosh_sup {x : ℝ} (hx : x ^ 2 ≤ 64/25) : Real.cosh x ≤ 1 + x ^ 2 / 2 + (57/1250) * x ^ 4 := by
  have h := Real.hasSum_cosh x
  have h2 := (hasSum_nat_add_iff' 2).2 h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  have r0 : 0 ≤ x ^ 2 / 30 := by positivity
  have r1 : x ^ 2 / 30 < 1 := by linarith
  have g := (hasSum_geometric_of_lt_one r0 r1).mul_left (x ^ 4 / 24)
  have le := hasSum_le (fun n => ?_) h2 g
  · have b : (1 - x ^ 2 / 30)⁻¹ ≤ 1368/1250 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have x4 : 0 ≤ x ^ 4 / 24 := by positivity
    have := mul_le_mul_of_nonneg_left b x4
    norm_num at le; linarith
  · have f := fac_cota n
    have f' : (24:ℝ) * 30 ^ n ≤ ((2 * (n + 2)).factorial : ℝ) := by exact_mod_cast f
    have e : x ^ 4 / 24 * (x ^ 2 / 30) ^ n = x ^ (2 * (n + 2)) / (24 * 30 ^ n) := by
      rw [div_pow, ← pow_mul]; field_simp; ring
    rw [e]
    have : 0 ≤ x ^ (2 * (n + 2)) := by rw [pow_mul]; positivity
    gcongr

theorem cosh_inf (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := Real.hasSum_cosh x
  have := sum_le_hasSum (Finset.range 2) (fun n _ => by
    rw [pow_mul]; positivity) h
  simpa [Finset.sum_range_succ] using this

theorem nI_cosh (hs : Esc s) (t : ℝ) : nI s t = I (fun x => Real.cosh (t * s x)) := by
  obtain ⟨c, hc⟩ := hs.imp
  have c1 : Continuous (fun x => Real.exp (t * s x)) := Real.continuous_exp.comp (hs.cont.const_mul t)
  have c2 : Continuous (fun x => Real.exp (-(t * s x))) := Real.continuous_exp.comp (hs.cont.const_mul t).neg
  have e1 : I (fun x => Real.exp (-(t * s x))) = I (fun x => Real.exp (t * s x)) := by
    rw [← I_left c (fun x => Real.exp (t * s x))]; congr 1; ext x; rw [hc]; congr 1; ring
  have : (fun x => Real.cosh (t * s x)) = fun x => (1/2) * Real.exp (t * s x) + (1/2) * Real.exp (-(t * s x)) := by
    ext x; rw [Real.cosh_eq]; ring
  rw [this, I_add (c1.const_mul _) (c2.const_mul _), I_mul, I_mul, e1]
  unfold nI wb; ring

theorem nI_inf (hs : Esc s) (t : ℝ) : 1 + t ^ 2 / 8 ≤ nI s t := by
  rw [nI_cosh hs]
  have e : I (fun x => 1 + (t ^ 2 / 2) * s x ^ 2) = 1 + t ^ 2 / 8 := by
    rw [I_add continuous_const ((hs.cont.pow 2).const_mul _), I_const, I_mul, hs.seg]; ring
  rw [← e]
  refine I_mono (continuous_const.add ((hs.cont.pow 2).const_mul _))
    (Real.continuous_cosh.comp (hs.cont.const_mul t)) (fun x => ?_)
  have := cosh_inf (t * s x); rw [mul_pow] at this; linarith

theorem nI_sup (hs : Esc s) {t : ℝ} (ht : t ^ 2 ≤ 64/25) : nI s t ≤ 1 + t ^ 2 / 8 + (57/5000) * t ^ 4 := by
  rw [nI_cosh hs]
  have e : I (fun x => 1 + (t ^ 2 / 2 + (57/1250) * t ^ 4) * s x ^ 2) = 1 + t ^ 2 / 8 + (57/5000) * t ^ 4 := by
    rw [I_add continuous_const ((hs.cont.pow 2).const_mul _), I_const, I_mul, hs.seg]; ring
  rw [← e]
  refine I_mono (Real.continuous_cosh.comp (hs.cont.const_mul t))
    (continuous_const.add ((hs.cont.pow 2).const_mul _)) (fun x => ?_)
  have s1 : s x ^ 2 ≤ 1 := by have := hs.abs x; rw [← sq_abs]; nlinarith [abs_nonneg (s x)]
  have s0 := sq_nonneg (s x)
  have h1 : (t * s x) ^ 2 ≤ 64/25 := by rw [mul_pow]; nlinarith [sq_nonneg t]
  have h2 := cosh_sup h1
  have h3 : (t * s x) ^ 4 ≤ t ^ 4 * s x ^ 2 := by
    have t4 : 0 ≤ t ^ 4 := by positivity
    have : (t * s x) ^ 4 = t ^ 4 * (s x ^ 2 * s x ^ 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by nlinarith) t4
  rw [mul_pow] at h2; nlinarith

/-- κ(t) = ∫ w^2 = nI(2t)/nI(t)^2 -/
theorem kap_eq (hs : Esc s) (t : ℝ) : I (fun x => wn s t x ^ 2) = nI s (2*t) / nI s t ^ 2 := by
  have : (fun x => wn s t x ^ 2) = fun x => (nI s t ^ 2)⁻¹ * wb s (2*t) x := by
    ext x; unfold wn wb; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rw [inv_pow]; congr 2; ring
  rw [this, I_mul]; unfold nI; rw [div_eq_inv_mul]

/-- el cuadrado del peso es κ veces el peso a 2β -/
theorem wn_sq (hs : Esc s) (t : ℝ) (x : G) :
    wn s t x ^ 2 = (nI s (2*t) / nI s t ^ 2) * wn s (2*t) x := by
  have h1 := (nI_pos hs t).ne'; have h2 := (nI_pos hs (2*t)).ne'
  have e : wb s t x ^ 2 = wb s (2*t) x := by
    unfold wb; rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
  unfold wn; rw [mul_pow, e]; field_simp

theorem kap_sup (hs : Esc s) {t T ζ : ℝ} (h0 : 0 ≤ t) (hT : t ≤ T) (hT1 : T ≤ 4/5) (hζ : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1)
    (hnum : 1 + T^2 / 2 + (114/625) * T^4 ≤ (1 + ζ) * (1 + T^2/8)^2) :
    nI s (2*t) / nI s t ^ 2 ≤ 1 + ζ := by
  have p := nI_pos hs t
  have a1 := nI_inf hs t
  have hy : t ^ 2 ≤ T ^ 2 := by gcongr
  have hY : T ^ 2 ≤ 16/25 := by nlinarith
  have a2 := nI_sup hs (t := 2*t) (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  have b1 : (1 + t^2/8)^2 ≤ nI s t ^ 2 := by gcongr
  have b2 : 1 + t^2 / 2 + (114/625) * t^4 ≤ (1 + ζ) * (1 + t^2/8)^2 := by
    have e4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
    have E4 : T ^ 4 = T ^ 2 * T ^ 2 := by ring
    rw [e4]; rw [E4] at hnum
    have y0 := sq_nonneg t
    have Y0 := sq_nonneg T
    generalize t ^ 2 = y at *
    generalize T ^ 2 = Y at *
    rcases Y0.eq_or_lt with q | q
    · have : y = 0 := le_antisymm (hy.trans q.symm.le) y0
      subst this; nlinarith
    · have a0 : 0 ≤ 114/625 - (1 + ζ)/64 := by linarith
      have k1 := mul_nonneg (sub_nonneg.2 hy) hζ
      have k2 := mul_nonneg y0 (sub_nonneg.2 hnum)
      have k3 := mul_nonneg (mul_nonneg a0 q.le) (mul_nonneg y0 (sub_nonneg.2 hy))
      have k4 : 0 ≤ Y * ((1 + ζ) * (1 + y / 8) ^ 2 - (1 + y / 2 + 114 / 625 * (y * y))) := by
        have : Y * ((1 + ζ) * (1 + y / 8) ^ 2 - (1 + y / 2 + 114 / 625 * (y * y)))
          = (Y - y) * ζ + y * ((1 + ζ) * (1 + Y / 8) ^ 2 - (1 + Y / 2 + 114 / 625 * (Y * Y)))
            + (114/625 - (1 + ζ)/64) * Y * (y * (Y - y)) := by ring
        rw [this]; positivity
      have := nonneg_of_mul_nonneg_right k4 q
      linarith
  calc nI s (2*t) ≤ 1 + (2*t)^2/8 + (57/5000) * (2*t)^4 := a2
    _ = 1 + t^2 / 2 + (114/625) * t^4 := by ring
    _ ≤ _ := b2
    _ ≤ _ := by gcongr

/-! ### Tipo positivo -/
theorem pot_pd {X T : Type} [GC X] [Fintype T] (η : T → X → ℝ) (hη : ∀ t, Continuous (η t)) (n : ℕ) :
    ∀ F : X → ℝ, Continuous F → 0 ≤ I (fun p : X × X => F p.1 * F p.2 * (∑ t, η t p.1 * η t p.2) ^ n) := by
  induction n with
  | zero =>
    intro F hF
    have e : I (fun p : X × X => F p.1 * F p.2 * (∑ t, η t p.1 * η t p.2) ^ 0) = I F * I F := by
      rw [I_prod (by fun_prop)]; simp only [pow_zero, mul_one, I_mul, I_mul']
    rw [e]; exact mul_self_nonneg _
  | succ n ih =>
    intro F hF
    have e : (fun p : X × X => F p.1 * F p.2 * (∑ t, η t p.1 * η t p.2) ^ (n+1))
        = fun p => ∑ t, (F p.1 * η t p.1) * (F p.2 * η t p.2) * (∑ t, η t p.1 * η t p.2) ^ n := by
      ext p; rw [← Finset.sum_mul, pow_succ, ← mul_assoc, mul_right_comm]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => by ring)
    have e2 : I (fun p : X × X => ∑ t, (F p.1 * η t p.1) * (F p.2 * η t p.2) * (∑ t, η t p.1 * η t p.2) ^ n)
        = ∑ t, I (fun p : X × X => (F p.1 * η t p.1) * (F p.2 * η t p.2) * (∑ t, η t p.1 * η t p.2) ^ n) := by
      unfold I; exact MeasureTheory.integral_finset_sum _ (fun t _ => ci (by fun_prop))
    rw [e, e2]
    exact Finset.sum_nonneg (fun t _ => ih (fun x => F x * η t x) (hF.mul (hη t)))

theorem exp_pd {X T : Type} [GC X] [Fintype T] (η : T → X → ℝ) (hη : ∀ t, Continuous (η t))
    {F : X → ℝ} (hF : Continuous F) :
    0 ≤ I (fun p : X × X => F p.1 * F p.2 * Real.exp (∑ t, η t p.1 * η t p.2)) := by
  let u : X × X → ℝ := fun p => ∑ t, η t p.1 * η t p.2
  have hu : Continuous u := by fun_prop
  let S : ℕ → X × X → ℝ := fun N p => F p.1 * F p.2 * ∑ n ∈ Finset.range N, u p ^ n / n.factorial
  have h0 : ∀ N, 0 ≤ I (S N) := by
    intro N
    have e : S N = fun p => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (F p.1 * F p.2 * u p ^ n) := by
      ext p; simp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring)
    have e2 : I (S N) = ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * I (fun p => F p.1 * F p.2 * u p ^ n) := by
      rw [e]; unfold I
      rw [MeasureTheory.integral_finset_sum _ (fun n _ => ci (by fun_prop))]
      exact Finset.sum_congr rfl (fun n _ => MeasureTheory.integral_const_mul _ _)
    rw [e2]
    exact Finset.sum_nonneg (fun n _ => mul_nonneg (by positivity) (pot_pd η hη n F hF))
  have lim : Filter.Tendsto (fun N => I (S N)) Filter.atTop
      (nhds (I (fun p : X × X => F p.1 * F p.2 * Real.exp (u p)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun p => |F p.1 * F p.2| * Real.exp |u p|) (fun N => ?_) (ci (by fun_prop)) (fun N => ?_) ?_
    · exact (by fun_prop : Continuous (S N)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun p => ?_)
      simp only [S, Real.norm_eq_abs]; rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have := Real.sum_le_exp_of_nonneg (abs_nonneg (u p)) N
      refine le_trans (le_of_eq ?_) this
      exact Finset.sum_congr rfl (fun n _ => by rw [abs_div, abs_pow, Nat.abs_cast])
    · refine Filter.Eventually.of_forall (fun p => ?_)
      have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (u p)).tendsto_sum_nat
      rw [← Real.exp_eq_exp_ℝ] at h
      exact h.const_mul _
  exact ge_of_tendsto' lim h0

theorem wn_def (hs : Esc s) {β : ℝ} (hβ : 0 ≤ β) : Def (wn s β) := by
  intro d R F hF
  obtain ⟨N, ξ, hξ, hx⟩ := hs.pd
  let η : (R.V × Fin d) × Fin N → R.C G → ℝ := fun t x => √β * ξ t.2 (x t.1.2 t.1.1)
  have hη : ∀ t, Continuous (η t) := fun t => ((hξ t.2).comp (by fun_prop)).const_mul _
  let c : ℝ := ∏ _v : R.V, ∏ _i : Fin d, (nI s β)⁻¹
  have c0 : 0 ≤ c := Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => (inv_pos.2 (nI_pos hs β)).le))
  have e : ∀ x y : R.C G, F x * F y * ∏ v, ∏ i, wn s β (y i v * (x i v)⁻¹)
      = c * (F x * F y * Real.exp (∑ t, η t x * η t y)) := by
    intro x y
    have e1 : (∑ t, η t x * η t y) = ∑ v, ∑ i, β * s (y i v * (x i v)⁻¹) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => ?_))
      rw [hx, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [η]
      calc _ = (√β * √β) * (ξ k (x i v) * ξ k (y i v)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hβ]
    rw [e1, Real.exp_sum]
    simp only [Real.exp_sum, wn, wb, Finset.prod_mul_distrib, c]; ring
  have h := exp_pd η hη hF
  have cc : Continuous (fun p : R.C G × R.C G => F p.1 * F p.2 * Real.exp (∑ t, η t p.1 * η t p.2)) := by fun_prop
  rw [I_prod cc] at h
  simp only [e, I_mul]
  exact mul_nonneg c0 h

/-! ### Escala -/
/-- numero de plaquetas -/
def Ret.P (R : Ret d) : ℕ := ∑ _v : R.V, ∑ i : Fin d, ∑ j : Fin d, if i < j then 1 else 0

theorem M_esc (c : ℝ) (w : G → ℝ) (R : Ret d) (U : R.C G) :
    M (fun x => c * w x) R U = c ^ R.P * M w R U := by
  unfold M Ret.P
  have : ∀ (v : R.V) (i j : Fin d), (if i < j then c * w (plaq R U v i j) else 1)
      = c ^ (if i < j then 1 else 0) * (if i < j then w (plaq R U v i j) else 1) := by
    intro v i j; split_ifs <;> simp
  simp only [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem Z_esc (c : ℝ) (w : G → ℝ) (R : Ret d) : Z (fun x => c * w x) R = c ^ R.P * Z w R := by
  unfold Z; rw [← I_mul]; congr 1; ext U; exact M_esc c w R U

/-- ∫ M^2 a β es κ^P veces Z a 2β -/
theorem M_cuad (hs : Esc s) (β : ℝ) (R : Ret d) :
    I (fun U : R.C G => M (wn s β) R U ^ 2) = (nI s (2*β) / nI s β ^ 2) ^ R.P * Z (wn s (2*β)) R := by
  rw [← Z_esc]; unfold Z; congr 1; ext U
  unfold M; rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs
  · exact wn_sq hs β _
  · simp

/-! ### Los toros de lado 4 -/
/-- un punto -/
def T0 : Ret 0 := { V := Unit, σ := fun i => i.elim0 }

theorem bueno_T0 : Bueno T0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => 0, fun i => i.elim0⟩

theorem conm_cons (n : ℕ) [NeZero n] {R : Ret d} (h : Conm R) : Conm (Ret.cons n R) := by
  intro i j p
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · exact Prod.ext rfl (h i j p.2)

theorem bueno_cons {R : Ret d} (hB : Bueno R) : Bueno (Ret.cons 4 R) := by
  have s0 : ∀ p : ZMod 4 × R.V, (Ret.cons 4 R).σ 0 p = (p.1 + 1, p.2) := fun p => rfl
  have sS : ∀ (i : Fin d) (p : ZMod 4 × R.V), (Ret.cons 4 R).σ i.succ p = (p.1, R.σ i p.2) := fun i p => rfl
  have n1 : ∀ a : ZMod 4, a + 1 ≠ a := by decide
  have n2 : ∀ a : ZMod 4, a + 1 + 1 ≠ a := by decide
  constructor
  · exact conm_cons 4 hB.conm
  · intro i; refine Fin.cases ?_ (fun i => ?_) i
    · rintro ⟨a, v⟩ ⟨b, u⟩ h
      rw [s0, s0] at h
      have e1 : a + 1 = b + 1 := congrArg Prod.fst h
      have e2 : v = u := congrArg Prod.snd h
      rw [add_right_cancel e1, e2]
    · rintro ⟨a, v⟩ ⟨b, u⟩ h
      rw [sS, sS] at h
      have e1 : a = b := congrArg Prod.fst h
      have e2 : R.σ i v = R.σ i u := congrArg Prod.snd h
      rw [e1, hB.inj i e2]
  · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _ _; rfl
    · rintro ⟨a, v⟩ h; rw [s0, sS] at h; exact absurd (congrArg Prod.fst h) (n1 a)
    · rintro ⟨a, v⟩ h; rw [s0, sS] at h; exact absurd (congrArg Prod.fst h).symm (n1 a)
    · rintro ⟨a, v⟩ h; rw [sS, sS] at h; rw [hB.dist i j v (congrArg Prod.snd h)]
  · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rintro ⟨a, v⟩ h; rw [s0, s0] at h; exact n2 a (congrArg Prod.fst h)
    · rintro ⟨a, v⟩ h; rw [s0, sS] at h; exact n1 a (congrArg Prod.fst h)
    · rintro ⟨a, v⟩ h; rw [s0, sS] at h; exact n1 a (congrArg Prod.fst h)
    · rintro ⟨a, v⟩ h; rw [sS, sS] at h; exact hB.dos i j v (congrArg Prod.snd h)
  · obtain ⟨p, hp⟩ := hB.par
    let c : ZMod 4 → ZMod 2 := fun a => (ZMod.val a : ZMod 2)
    have hc : ∀ a, c (a + 1) = c a + 1 := by decide
    refine ⟨fun q => c q.1 + p q.2, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rintro ⟨a, v⟩; rw [s0]; change c (a+1) + p v = c a + p v + 1; rw [hc]; ring
    · rintro ⟨a, v⟩; rw [sS]; change c a + p (R.σ i v) = c a + p v + 1; rw [hp]; ring

def T1 : Ret 1 := Ret.cons 4 T0
def T2 : Ret 2 := Ret.cons 4 T1
def T3 : Ret 3 := Ret.cons 4 T2
theorem bT1 : Bueno T1 := bueno_cons bueno_T0
theorem bT2 : Bueno T2 := bueno_cons bT1
theorem bT3 : Bueno T3 := bueno_cons bT2
theorem c0 : Fintype.card T0.V = 1 := rfl
theorem card_cons (n : ℕ) [NeZero n] (R : Ret d) : Fintype.card (Ret.cons n R).V = n * Fintype.card R.V := by
  change Fintype.card (ZMod n × R.V) = _
  rw [Fintype.card_prod, ZMod.card]
theorem c1 : Fintype.card T1.V = 4 := by unfold T1; rw [card_cons, c0]
theorem c2 : Fintype.card T2.V = 16 := by unfold T2; rw [card_cons, c1]
theorem c3 : Fintype.card T3.V = 64 := by unfold T3; rw [card_cons, c2]
theorem P_card (R : Ret d) : R.P = Fintype.card R.V * ∑ i : Fin d, ∑ j : Fin d, if i < j then 1 else 0 := by
  unfold Ret.P; rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
theorem P1 : T1.P = 0 := by rw [P_card, c1]; decide
theorem P2 : T2.P = 16 := by rw [P_card, c2]; decide
theorem P3 : T3.P = 192 := by rw [P_card, c3]; decide

theorem Z_T1 (w : G → ℝ) : Z w T1 = 1 := by
  have : M (G := G) w T1 = fun _ => 1 := by
    ext U; unfold M; exact Finset.prod_eq_one (fun v _ => by simp)
  unfold Z; rw [this, I_const]

set_option maxHeartbeats 1000000 in
/-- **La semilla en 4D**, para 0 ≤ β ≤ 1/5: Z(2·4·4·4)^2 ≤ 1.01945 Z(4·4·4·4), pesos normalizados -/
theorem semilla_beta (hs : Esc s) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1/5) :
    Z (wn s β) (Ret.cons 2 T3) ^ 2 ≤ (1 + 1945/100000) * Z (wn s β) (Ret.cons 4 T3) := by
  -- κ a β, 2β y 4β
  have k1 := kap_sup hs (t := β) (T := 1/5) (ζ := 102/10000) h0 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k2 := kap_sup hs (t := 2*β) (T := 2/5) (ζ := 426/10000) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k3 := kap_sup hs (t := 2*(2*β)) (T := 4/5) (ζ := 196/1000) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pos : ∀ t, 0 < nI s (2*t) / nI s t ^ 2 := fun t => div_pos (nI_pos hs _) (pow_pos (nI_pos hs _) 2)
  have r3 := rho_red (wn_peso hs β) (wn_norm hs β) T3 bT3 (z := 102/10000) (by rw [kap_eq hs]; linarith)
    (A := 24000 * (102/10000)^4) (by rw [c3]; norm_num) (by norm_num)
  have r3' := rho_red (wn_peso hs β) (wn_norm hs β) T2 bT2 (z := 102/10000) (by rw [kap_eq hs]; linarith)
    (A := 1/2) (by rw [c2]; norm_num) (by norm_num)
  have r3'' := rho_red (wn_peso hs β) (wn_norm hs β) T1 bT1 (z := 102/10000) (by rw [kap_eq hs]; linarith)
    (A := 1/2) (by rw [c1]; norm_num) (by norm_num)
  have r2 := rho_red (wn_peso hs (2*β)) (wn_norm hs (2*β)) T2 bT2 (z := 426/10000) (by rw [kap_eq hs]; linarith)
    (A := 864 * (426/10000)^4) (by rw [c2]; norm_num) (by norm_num)
  have r1 := rho_red (wn_peso hs (2*(2*β))) (wn_norm hs (2*(2*β))) T1 bT1 (z := 196/1000) (by rw [kap_eq hs]; linarith)
    (A := 4 * (196/1000)^4) (by rw [c1]; norm_num) (by norm_num)
  -- m ≥ 1
  have l2 := inferior (wn_peso hs β) (wn_norm hs β) (wn_def hs h0) T1 bT1.conm r3''
  have l3 := inferior (wn_peso hs β) (wn_norm hs β) (wn_def hs h0) T2 bT2.conm r3'
  rw [Z_T1, one_pow] at l2
  have m1 : 1 ≤ Z (wn s β) T3 := (one_le_pow₀ l2).trans l3
  -- cotas superiores
  have u2 := superior (wn_peso hs (2*(2*β))) (wn_norm hs _) (wn_def hs (by linarith)) T1 bT1.conm r1
  rw [M_cuad hs, P1, pow_zero, Z_T1] at u2
  have u3 := superior (wn_peso hs (2*β)) (wn_norm hs _) (wn_def hs (by linarith)) T2 bT2.conm r2
  rw [M_cuad hs, P2] at u3
  have z2 : 0 < Z (wn s (2*(2*β))) T2 := Z_pos (wn_peso hs _) _
  have z3 : 0 < Z (wn s (2*β)) T3 := Z_pos (wn_peso hs _) _
  have v2 : Z (wn s (2*(2*β))) T2 ≤ (1 / (1 - 4 * (196/1000)^4 : ℝ) * (1 * 1)) ^ 2 := u2
  have k2p : (nI s (2*(2*β)) / nI s (2*β) ^ 2) ^ 16 ≤ (1 + 426/10000 : ℝ) ^ 16 := pow_le_pow_left₀ (pos _).le k2 16
  have k1p : (nI s (2*β) / nI s β ^ 2) ^ 192 ≤ (1 + 102/10000 : ℝ) ^ 192 := pow_le_pow_left₀ (pos _).le k1 192
  have v3 : Z (wn s (2*β)) T3 ≤ (1 / (1 - 864 * (426/10000)^4 : ℝ) * ((1 + 426/10000 : ℝ) ^ 16
      * (1 / (1 - 4 * (196/1000)^4 : ℝ) * (1 * 1)) ^ 2)) ^ 2 := by
    refine le_trans u3 (pow_le_pow_left₀ ?_ ?_ 2)
    · have := pow_pos (pos (2*β)) 16
      exact mul_nonneg (by norm_num) (mul_nonneg this.le z2.le)
    · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul k2p v2 z2.le (by positivity)
  have hM : I (fun U : T3.C G => M (wn s β) T3 U ^ 2) ≤ (1 + 102/10000 : ℝ) ^ 192 *
      (1 / (1 - 864 * (426/10000)^4 : ℝ) * ((1 + 426/10000 : ℝ) ^ 16
      * (1 / (1 - 4 * (196/1000)^4 : ℝ) * (1 * 1)) ^ 2)) ^ 2 := by
    rw [M_cuad hs, P3]
    exact mul_le_mul k1p v3 z3.le (by positivity)
  have hq : (1 / (1 - 24000 * (102/10000)^4 : ℝ) - 1) * I (fun U : T3.C G => M (wn s β) T3 U ^ 2)
      ≤ (96/10000) * Z (wn s β) T3 ^ 2 := by
    have m2 : 1 ≤ Z (wn s β) T3 ^ 2 := one_le_pow₀ m1
    refine le_trans (mul_le_mul_of_nonneg_left hM (by norm_num)) (le_trans ?_ (le_mul_of_one_le_right (by norm_num) m2))
    norm_num
  have := semilla_gen (wn_peso hs β) (wn_norm hs β) (wn_def hs h0) T3 bT3.conm r3 (by norm_num) hq
  refine this.trans (mul_le_mul_of_nonneg_right (by norm_num) (Z_pos (wn_peso hs β) _).le)
end Ym
