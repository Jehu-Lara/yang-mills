import Ym.Nucleo
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
/-! Un nucleo simetrico continuo y positivo tiene un autovector dominante; y una sola desigualdad
de trazas da la brecha. Sin teorema espectral. -/
open Function Filter Topology
namespace Ym
variable {X : Type} [GC X] {K : X → X → ℝ}

noncomputable def op (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := I (fun y => K x y * f y)
noncomputable def nr (f : X → ℝ) : ℝ := I (fun x => f x ^ 2)

theorem op_cont (hK : Nu K) {f : X → ℝ} (hf : Continuous f) : Continuous (op K f) :=
  cI (F := fun x y => K x y * f y) (Continuous.mul hK (hf.comp continuous_snd))

theorem op_sim (hK : Nu K) (sK : Sim K) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    I (fun x => op K f x * g x) = I (fun x => f x * op K g x) := by
  have c : Nu (fun x y => K x y * f y * g x) :=
    (Continuous.mul hK (hf.comp continuous_snd)).mul (hg.comp continuous_fst)
  have e1 : (fun x => op K f x * g x) = fun x => I (fun y => K x y * f y * g x) := by
    ext x; unfold op; rw [I_mul']
  rw [e1, I_swap (F := fun x y => K x y * f y * g x) c]
  congr 1; ext y; unfold op; rw [← I_mul]; congr 1; ext x; rw [sK x y]; ring

theorem op_lin (hK : Nu K) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) (x : X) :
    op K (fun y => a * f y + b * g y) x = a * op K f x + b * op K g x := by
  have ck := hK.c (Y := X) (f := fun _ => x) (g := fun y => y) continuous_const continuous_id
  unfold op
  rw [← I_mul, ← I_mul, ← I_add ((ck.mul hf).const_mul _) ((ck.mul hg).const_mul _)]
  congr 1; ext y; ring

theorem op_comp {L : X → X → ℝ} (hK : Nu K) (hL : Nu L) {f : X → ℝ} (hf : Continuous f) :
    op (comp K L) f = op K (op L f) := by
  ext x
  have e : (fun y => comp K L x y * f y) = fun y => I (fun z => K x z * L z y * f y) := by
    ext y; unfold comp; rw [I_mul']
  change I (fun y => comp K L x y * f y) = _
  rw [e, I_swap (F := fun y z => K x z * L z y * f y)
    (((hK.c continuous_const continuous_snd).mul (hL.c continuous_snd continuous_fst)).mul (hf.comp continuous_fst))]
  unfold op; congr 1; ext z; rw [← I_mul]; congr 1; ext y; ring

theorem nr_nn (f : X → ℝ) : 0 ≤ nr f := I_nonneg (fun _ => sq_nonneg _)

/-- una funcion continua de norma cero es cero -/
theorem nr_cero {f : X → ℝ} (hf : Continuous f) (h : nr f ≤ 0) : ∀ x, f x = 0 := by
  have h0 : ∫ x, f x ^ 2 ∂(hm X) = 0 := le_antisymm h (nr_nn f)
  intro x
  by_contra hx
  have := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := hm X) (f := fun x => f x ^ 2)
    (x := x) (hf.pow 2) (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (pow_ne_zero 2 hx)
  linarith

/-- cota de Hilbert-Schmidt -/
theorem op_hs (hK : Nu K) {f : X → ℝ} (hf : Continuous f) :
    nr (op K f) ≤ I (fun x => I (fun y => K x y ^ 2)) * nr f := by
  unfold nr; rw [← I_mul']
  exact I_mono ((op_cont hK hf).pow 2) ((cI (F := fun x y => K x y ^ 2) (Continuous.pow hK 2)).mul_const _)
    (fun x => I_cs (hK.c continuous_const continuous_id) hf)

/-- supremo de ‖K f‖^2 / ‖f‖^2 -/
theorem existe_nu (hK : Nu K) (K0 : ∀ x y, 0 < K x y) : ∃ ν : ℝ, 0 < ν ∧
    (∀ f : X → ℝ, Continuous f → nr (op K f) ≤ ν * nr f) ∧
    ∀ ε > 0, ∃ f : X → ℝ, Continuous f ∧ nr f = 1 ∧ ν - ε < nr (op K f) := by
  let S : Set ℝ := {r | ∃ f : X → ℝ, Continuous f ∧ nr f = 1 ∧ r = nr (op K f)}
  have hb : BddAbove S := ⟨I (fun x => I (fun y => K x y ^ 2)), by
    rintro r ⟨f, hf, h1, rfl⟩; have := op_hs hK hf; rwa [h1, mul_one] at this⟩
  have n1 : nr (fun _ : X => (1:ℝ)) = 1 := by unfold nr; simp [I_const]
  have hne : S.Nonempty := ⟨_, fun _ => 1, continuous_const, n1, rfl⟩
  have hν : 0 < sSup S := by
    refine lt_of_lt_of_le ?_ (le_csSup hb ⟨fun _ => 1, continuous_const, n1, rfl⟩)
    refine I_pos ((op_cont hK continuous_const).pow 2) (fun x => pow_pos ?_ 2)
    unfold op; simp only [mul_one]
    exact I_pos (hK.c continuous_const continuous_id) (fun y => K0 x y)
  refine ⟨sSup S, hν, fun f hf => ?_, fun ε hε => ?_⟩
  · by_cases h : nr f = 0
    · have := op_hs hK hf; rw [h, mul_zero] at this; rw [h, mul_zero]; exact this
    · have p : 0 < nr f := lt_of_le_of_ne (nr_nn f) (Ne.symm h)
      set c := (√(nr f))⁻¹
      have c2 : c ^ 2 * nr f = 1 := by
        simp only [c]; rw [inv_pow, Real.sq_sqrt p.le]; exact inv_mul_cancel₀ h
      have q1 : nr (fun x => c * f x) = 1 := by
        rw [← c2]; unfold nr; rw [← I_mul]; congr 1; ext x; ring
      have q2 : nr (op K (fun x => c * f x)) = c ^ 2 * nr (op K f) := by
        unfold nr; rw [← I_mul]; congr 1; ext x
        have : op K (fun x => c * f x) x = c * op K f x := by
          unfold op; rw [← I_mul]; congr 1; ext y; ring
        rw [this]; ring
      have := le_csSup hb ⟨fun x => c * f x, hf.const_mul c, q1, rfl⟩
      rw [q2] at this
      have h3 := mul_le_mul_of_nonneg_right this p.le
      calc nr (op K f) = c ^ 2 * nr (op K f) * nr f := by rw [mul_right_comm, c2, one_mul]
        _ ≤ _ := h3
  · obtain ⟨r, ⟨f, hf, h1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
    exact ⟨f, hf, h1, hr⟩

/-- el operador sobre C(X), continuo -/
noncomputable def opC (hK : Nu K) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨op K f, op_cont hK f.continuous⟩
      map_add' := fun f g => by
        ext x; have := op_lin hK f.continuous g.continuous 1 1 x
        simp only [one_mul] at this; exact this
      map_smul' := fun c f => by
        ext x; change op K (fun y => c * f y) x = c * op K f x
        unfold op; rw [← I_mul]; congr 1; ext y; ring }
    ‖(⟨fun p : X × X => K p.1 p.2, hK⟩ : C(X × X, ℝ))‖ (fun f => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 (fun x => ?_)
      change |I (fun y => K x y * f y)| ≤ _
      refine (I_abs _).trans ?_
      rw [← I_const (H := X) (_ * ‖f‖)]
      refine I_mono ((hK.c continuous_const continuous_id).mul f.continuous).abs continuous_const (fun y => ?_)
      rw [abs_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm (⟨fun p : X × X => K p.1 p.2, hK⟩ : C(X × X, ℝ)) (x, y))
        (ContinuousMap.norm_coe_le_norm f y) (abs_nonneg _) (norm_nonneg _))

theorem nr_continua : Continuous (fun f : C(X, ℝ) => nr f) := by
  let L : C(X, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun f => I f
      map_add' := fun f g => I_add f.continuous g.continuous
      map_smul' := fun c f => I_mul c f } 1 (fun f => by
        change |I f| ≤ _
        refine (I_abs _).trans ?_
        rw [one_mul, ← I_const (H := X) ‖f‖]
        exact I_mono f.continuous.abs continuous_const (fun y => ContinuousMap.norm_coe_le_norm f y))
  have : (fun f : C(X, ℝ) => nr f) = fun f => L (f ^ 2) := rfl
  rw [this]; fun_prop

/-- compacidad: de una sucesion K f_n con ‖f_n‖ = 1 se extrae una que converge uniformemente -/
theorem compacto (hK : Nu K) (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n)) (h1 : ∀ n, nr (f n) = 1) :
    ∃ (χ : C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (⟨op K (f (φ n)), op_cont hK (hf _)⟩ : C(X, ℝ))) atTop (𝓝 χ) := by
  let KC : C(X, C(X, ℝ)) := ContinuousMap.curry ⟨fun p : X × X => K p.1 p.2, hK⟩
  let g : ℕ → BoundedContinuousFunction X ℝ := fun n => BoundedContinuousFunction.mkOfCompact ⟨op K (f n), op_cont hK (hf n)⟩
  have habs : ∀ n, I (fun y => |f n y|) ≤ 1 := by
    intro n
    have := I_cs (f := fun y => |f n y|) (g := fun _ => 1) (hf n).abs continuous_const
    simp only [mul_one, sq_abs, one_pow, I_const] at this
    have h2 := h1 n; unfold nr at h2; rw [h2] at this
    have h3 : 0 ≤ I (fun y => |f n y|) := I_nonneg (fun _ => abs_nonneg _)
    nlinarith
  have dif : ∀ n x x', |op K (f n) x - op K (f n) x'| ≤ dist (KC x) (KC x') := by
    intro n x x'
    have c1 : ∀ x, Continuous (fun y => K x y * f n y) := fun x => (hK.c continuous_const continuous_id).mul (hf n)
    unfold op; rw [← I_sub (c1 x) (c1 x')]
    refine (I_abs _).trans ?_
    calc _ ≤ I (fun y => dist (KC x) (KC x') * |f n y|) := by
          refine I_mono ((c1 x).sub (c1 x')).abs ((hf n).abs.const_mul _) (fun y => ?_)
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist (f := KC x) (g := KC x') y) (abs_nonneg _)
      _ = dist (KC x) (KC x') * I (fun y => |f n y|) := I_mul _ _
      _ ≤ dist (KC x) (KC x') * 1 := mul_le_mul_of_nonneg_left (habs n) dist_nonneg
      _ = _ := mul_one _
  have ac := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:ℝ) ‖(⟨fun p : X × X => K p.1 p.2, hK⟩ : C(X × X, ℝ))‖)
    (isCompact_closedBall _ _) (Set.range g) (by
      rintro _ x ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      change |I (fun y => K x y * f n y)| ≤ _
      refine (I_abs _).trans ?_
      calc _ ≤ I (fun y => ‖(⟨fun p : X × X => K p.1 p.2, hK⟩ : C(X × X, ℝ))‖ * |f n y|) := by
            refine I_mono ((hK.c continuous_const continuous_id).mul (hf n)).abs ((hf n).abs.const_mul _) (fun y => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (ContinuousMap.norm_coe_le_norm (⟨fun p : X × X => K p.1 p.2, hK⟩ : C(X × X, ℝ)) (x, y)) (abs_nonneg _)
        _ ≤ _ := by rw [I_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (habs n))
    (by
      intro x0
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hc : ContinuousAt (fun x => dist (KC x0) (KC x)) x0 := by fun_prop
      have := hc.eventually (gt_mem_nhds (by simpa using hε : dist (KC x0) (KC x0) < ε))
      filter_upwards [this] with x hx
      rintro ⟨_, n, rfl⟩
      exact lt_of_le_of_lt (dif n x0 x) hx)
  obtain ⟨χ, -, φ, hφ, ht⟩ := ac.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩ : ∀ n, g n ∈ closure (Set.range g))
  refine ⟨χ.toContinuousMap, φ, hφ, ?_⟩
  exact ((ContinuousMap.isometryEquivBoundedOfCompact X ℝ).symm.continuous.tendsto χ).comp ht
end Ym
