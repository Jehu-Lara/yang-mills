import Ym.Teorema
/-! Y22, 1: la distancia bi-invariante de SU(2) en coordenadas de S^3 y la desigualdad de los tres lazos. -/
open Function Ym
namespace Y22

/-- coordenadas como vector euclideo -/
noncomputable def ev (a : SU2) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (fun i => xi i a)
/-- distancia cordal -/
noncomputable def dd (a b : SU2) : ℝ := ‖ev a - ev b‖

theorem dd_nn (a b : SU2) : 0 ≤ dd a b := norm_nonneg _
theorem dd_symm (a b : SU2) : dd a b = dd b a := norm_sub_rev _ _
theorem dd_tri (a b c : SU2) : dd a c ≤ dd a b + dd b c := norm_sub_le_norm_sub_add_norm_sub _ _ _
theorem dd_self (a : SU2) : dd a a = 0 := by simp [dd]

theorem dd_sum (a b : SU2) : dd a b ^ 2 = ∑ i, (xi i a - xi i b) ^ 2 := by
  unfold dd ev
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- dd(a,b)^2 = 2 (1 - s(a b⁻¹)) -/
theorem dd_sq (a b : SU2) : dd a b ^ 2 = 2 * (1 - sU (a * b⁻¹)) := by
  have ha := esfera a; have hb := esfera b
  rw [dd_sum, sU_pd b a]
  simp only [Fin.sum_univ_four] at *
  nlinarith

theorem dd_eq {a b c d : SU2} (h : sU (a * b⁻¹) = sU (c * d⁻¹)) : dd a b = dd c d := by
  have : dd a b ^ 2 = dd c d ^ 2 := by rw [dd_sq, dd_sq, h]
  exact (pow_left_inj₀ (dd_nn _ _) (dd_nn _ _) two_ne_zero).1 this
theorem dd_right (a b c : SU2) : dd (a * c) (b * c) = dd a b := dd_eq (by congr 1; group)
theorem dd_left (a b c : SU2) : dd (c * a) (c * b) = dd a b := dd_eq (by
  rw [show c * a * (c * b)⁻¹ = c * (a * b⁻¹ * c⁻¹) by group, esc_SU2.cyc]; congr 1; group)
theorem dd_mul (a b c d : SU2) : dd (a * c) (b * d) ≤ dd a b + dd c d := by
  have := dd_tri (a * c) (b * c) (b * d); rwa [dd_right, dd_left] at this

theorem dd_cont {Y : Type} [TopologicalSpace Y] {f g : Y → SU2} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => dd (f y) (g y)) := by
  have : (fun y => dd (f y) (g y)) = fun y => √(2 * (1 - sU (f y * (g y)⁻¹))) := by
    ext y; rw [← dd_sq, Real.sqrt_sq (dd_nn _ _)]
  rw [this]
  have := esc_SU2.cont.comp (hf.mul hg.inv)
  exact Real.continuous_sqrt.comp ((continuous_const.sub this).const_mul 2)

/-- el caracter no se mueve mas que la distancia -/
theorem s_dif (a b : SU2) : (sU a - sU b) ^ 2 ≤ dd a b ^ 2 := by
  have h0 : ∀ u, sU u = xi 0 u := sU_eq
  rw [dd_sum, h0, h0, Fin.sum_univ_four]
  nlinarith [sq_nonneg (xi 1 a - xi 1 b), sq_nonneg (xi 2 a - xi 2 b), sq_nonneg (xi 3 a - xi 3 b)]

/-- producto en coordenadas -/
theorem xi_mul (a b : SU2) :
    xi 0 (a * b) = xi 0 a * xi 0 b - xi 1 a * xi 1 b - xi 2 a * xi 2 b - xi 3 a * xi 3 b ∧
    xi 1 (a * b) = xi 0 a * xi 1 b + xi 1 a * xi 0 b - xi 2 a * xi 3 b + xi 3 a * xi 2 b ∧
    xi 2 (a * b) = xi 2 a * xi 0 b - xi 3 a * xi 1 b + xi 0 a * xi 2 b + xi 1 a * xi 3 b ∧
    xi 3 (a * b) = xi 2 a * xi 1 b + xi 3 a * xi 0 b + xi 0 a * xi 3 b - xi 1 a * xi 2 b := by
  have e0 : (a * b).m 0 0 = a.m 0 0 * b.m 0 0 - star (a.m 1 0) * b.m 1 0 := by
    rw [m_mul, Matrix.mul_apply, Fin.sum_univ_two, (forma a).2]; ring
  have e1 : (a * b).m 1 0 = a.m 1 0 * b.m 0 0 + star (a.m 0 0) * b.m 1 0 := by
    rw [m_mul, Matrix.mul_apply, Fin.sum_univ_two, (forma a).1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [xi, e0, e1] <;> ring

/-- **Tres lazos.** Si a y b casi conmutan, los tres semitrazos s(a), s(b), s(ab) no pueden ser chicos a la vez. -/
theorem tres (a b : SU2) : 1/2 - dd (a * b) (b * a) ^ 2 / 8 ≤ sU a ^ 2 + sU b ^ 2 + sU (a * b) ^ 2 := by
  have h0 : ∀ u, sU u = xi 0 u := sU_eq
  obtain ⟨p0, p1, p2, p3⟩ := xi_mul a b
  obtain ⟨q0, q1, q2, q3⟩ := xi_mul b a
  have ha := esfera a; have hb := esfera b
  rw [dd_sum, h0, h0, h0]
  simp only [Fin.sum_univ_four] at *
  rw [p0, p1, p2, p3, q0, q1, q2, q3]
  generalize xi 0 a = a0 at *
  generalize xi 1 a = a1 at *
  generalize xi 2 a = a2 at *
  generalize xi 3 a = a3 at *
  generalize xi 0 b = b0 at *
  generalize xi 1 b = b1 at *
  generalize xi 2 b = b2 at *
  generalize xi 3 b = b3 at *
  have lag : (a1*b1+a2*b2+a3*b3)^2 = (1 - a0^2) * (1 - b0^2)
      - ((a3*b2 - a2*b3)^2 + (a1*b3 - a3*b1)^2 + (a2*b1 - a1*b2)^2) := by
    rw [show 1 - a0^2 = a1^2+a2^2+a3^2 by linarith, show 1 - b0^2 = b1^2+b2^2+b3^2 by linarith]; ring
  have k1 := sq_nonneg (2*(a0*b0) - (a1*b1+a2*b2+a3*b3))
  have k2 : a0^2 * b0^2 ≤ a0^2 := by
    have : b0^2 ≤ 1 := by nlinarith [sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    nlinarith [sq_nonneg a0]
  nlinarith [sq_nonneg b0]

/-! ## Lazos rectos, la hoja y la simetria de centro -/
variable {d : ℕ}

/-- producto de k enlaces seguidos en la direccion i desde v -/
noncomputable def P (R : Ret d) (x : R.C SU2) (i : Fin d) (v : R.V) : ℕ → SU2
  | 0 => 1
  | k+1 => P R x i v k * x i ((R.σ i)^[k] v)

theorem P_cont (R : Ret d) (i : Fin d) (v : R.V) (k : ℕ) : Continuous (fun x : R.C SU2 => P R x i v k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (by fun_prop)

theorem P_act (R : Ret d) (g : R.V → SU2) (x : R.C SU2) (i : Fin d) (v : R.V) (k : ℕ) :
    P R (act R g x) i v k = g v * P R x i v k * (g ((R.σ i)^[k] v))⁻¹ := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    simp only [P]; rw [ih, iterate_succ_apply']; unfold act; simp [mul_assoc]

/-- cambio de un lazo entre dos configuraciones -/
theorem P_dd (R : Ret d) (x y : R.C SU2) (i : Fin d) (v : R.V) (k : ℕ) :
    dd (P R x i v k) (P R y i v k) ≤ ∑ a ∈ Finset.range k, dd (x i ((R.σ i)^[a] v)) (y i ((R.σ i)^[a] v)) := by
  induction k with
  | zero => simp [P, dd_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]; simp only [P]
    exact (dd_mul _ _ _ _).trans (by linarith)

/-- defecto de una plaqueta -/
noncomputable def pp (R : Ret d) (x : R.C SU2) (i j : Fin d) (u : R.V) : ℝ :=
  dd (x i u * x j (R.σ i u)) (x j u * x i (R.σ j u))

theorem pp_sq (R : Ret d) (x : R.C SU2) (i j : Fin d) (u : R.V) :
    pp R x i j u ^ 2 = 2 * (1 - sU (plaq R x u i j)) := by
  unfold pp; rw [dd_sq]; congr 3; unfold plaq; group

theorem conm_it {R : Ret d} (hR : Conm R) (i j : Fin d) (b : ℕ) (u : R.V) :
    (R.σ j)^[b] (R.σ i u) = R.σ i ((R.σ j)^[b] u) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hR j i]
theorem conm_it2 {R : Ret d} (hR : Conm R) (i j : Fin d) (a b : ℕ) (u : R.V) :
    (R.σ j)^[b] ((R.σ i)^[a] u) = (R.σ i)^[a] ((R.σ j)^[b] u) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [iterate_succ_apply', iterate_succ_apply', conm_it hR, ih]

/-- una fila: pasar un enlace por encima de un lazo -/
theorem fila {R : Ret d} (hR : Conm R) (x : R.C SU2) (i j : Fin d) (u : R.V) (m : ℕ) :
    dd (x i u * P R x j (R.σ i u) m) (P R x j u m * x i ((R.σ j)^[m] u))
      ≤ ∑ b ∈ Finset.range m, pp R x i j ((R.σ j)^[b] u) := by
  induction m with
  | zero => simp [P, dd_self]
  | succ m ih =>
    rw [Finset.sum_range_succ]; simp only [P]
    set w := (R.σ j)^[m] u
    have e1 : (R.σ j)^[m] (R.σ i u) = R.σ i w := conm_it hR i j m u
    have e2 : (R.σ j)^[m+1] u = R.σ j w := iterate_succ_apply' _ _ _
    rw [e1, e2]
    refine (dd_tri _ (P R x j u m * x i w * x j (R.σ i w)) _).trans (add_le_add ?_ ?_)
    · rw [← mul_assoc, dd_right]; exact ih
    · rw [mul_assoc, mul_assoc, dd_left]; exact le_rfl

/-- **la hoja**: dos lazos rectos conmutan salvo los defectos de las plaquetas que encierran -/
theorem hoja {R : Ret d} (hR : Conm R) (x : R.C SU2) (i j : Fin d) (v : R.V) (k m : ℕ) :
    dd (P R x i v k * P R x j ((R.σ i)^[k] v) m) (P R x j v m * P R x i ((R.σ j)^[m] v) k)
      ≤ ∑ a ∈ Finset.range k, ∑ b ∈ Finset.range m, pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)) := by
  induction k with
  | zero => simp [P, dd_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]; simp only [P]
    set u := (R.σ i)^[k] v
    have e1 : (R.σ i)^[k+1] v = R.σ i u := iterate_succ_apply' _ _ _
    have e2 : (R.σ i)^[k] ((R.σ j)^[m] v) = (R.σ j)^[m] u := (conm_it2 hR i j k m v).symm
    rw [e1, e2]
    refine (dd_tri _ (P R x i v k * P R x j u m * x i ((R.σ j)^[m] u)) _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc, dd_right]; exact ih
    · rw [mul_assoc, mul_assoc, dd_left]; exact fila hR x i j u m

/-! ### Simetria de centro -/
theorem q1_cen (g : SU2) : q1 * g = g * q1 := by
  apply m_inj; rw [m_mul, m_mul]
  ext a b; fin_cases a <;> fin_cases b <;> simp [q1, mk, SU2.m, Matrix.mul_apply, Fin.sum_univ_two]

/-- coordenada de la direccion i: sube 1 con σ_i y no cambia con las otras -/
structure Coord (R : Ret d) (i : Fin d) (n : ℕ) (c : R.V → ZMod n) : Prop where
  sube : ∀ v, c (R.σ i v) = c v + 1
  fija : ∀ j, j ≠ i → ∀ v, c (R.σ j v) = c v

open Classical in
/-- multiplica por -1 los enlaces de direccion i que salen del plano c = t -/
noncomputable def cz (R : Ret d) (i : Fin d) {n : ℕ} (c : R.V → ZMod n) (t : ZMod n) : R.C SU2 :=
  fun j v => if j = i ∧ c v = t then q1 else 1

theorem cz_cen (R : Ret d) (i : Fin d) {n : ℕ} (c : R.V → ZMod n) (t : ZMod n) (j : Fin d) (v : R.V) (g : SU2) :
    cz R i c t j v * g = g * cz R i c t j v := by
  unfold cz; split_ifs
  · exact q1_cen g
  · simp

theorem P_cz (R : Ret d) (i : Fin d) {n : ℕ} (c : R.V → ZMod n) (t : ZMod n) (x : R.C SU2) (j : Fin d) (v : R.V) (k : ℕ) :
    P R (cz R i c t * x) j v k = P R (cz R i c t) j v k * P R x j v k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    simp only [P]; rw [ih]
    change P R (cz R i c t) j v k * P R x j v k * (cz R i c t j _ * x j _) = _
    rw [mul_assoc, ← mul_assoc (P R x j v k), ← cz_cen]; simp only [mul_assoc]

/-- un lazo entero en la direccion i cruza el plano una vez -/
theorem cz_gira {R : Ret d} {i : Fin d} {n : ℕ} [NeZero n] {c : R.V → ZMod n} (hc : Coord R i n c) (v : R.V) :
    P R (cz R i c (c v)) i v n = q1 := by
  have co : ∀ k, c ((R.σ i)^[k] v) = c v + (k : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', hc.sube, ih]; push_cast; ring
  have key : ∀ k, k + 1 ≤ n → P R (cz R i c (c v)) i v (k+1) = q1 := by
    intro k
    induction k with
    | zero => intro _; simp [P, cz]
    | succ k ih =>
      intro hk
      rw [show P R (cz R i c (c v)) i v (k+1+1) = P R (cz R i c (c v)) i v (k+1) * cz R i c (c v) i ((R.σ i)^[k+1] v) from rfl,
        ih (by omega)]
      have : c ((R.σ i)^[k+1] v) ≠ c v := by
        rw [co, Ne, add_eq_left, ZMod.natCast_eq_zero_iff]
        intro h; have := Nat.le_of_dvd (Nat.succ_pos _) h; omega
      rw [show cz R i c (c v) i ((R.σ i)^[k+1] v) = 1 by unfold cz; rw [if_neg (fun h => this h.2)], mul_one]
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (NeZero.one_le)
  have := key (n-1) (by omega)
  rwa [h1] at this

theorem cz_otra (R : Ret d) {i j : Fin d} (h : j ≠ i) {n : ℕ} (c : R.V → ZMod n) (t : ZMod n) (v : R.V) (k : ℕ) :
    P R (cz R i c t) j v k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [P]; rw [ih]; simp [cz, h]

/-- las plaquetas no la ven -/
theorem plaq_cz {R : Ret d} {i : Fin d} {n : ℕ} {c : R.V → ZMod n} (hc : Coord R i n c) (t : ZMod n)
    (x : R.C SU2) (v : R.V) {a b : Fin d} (hab : a < b) :
    plaq R (cz R i c t * x) v a b = plaq R x v a b := by
  have ce := cz_cen R i c t
  have e : cz R i c t a v * cz R i c t b (R.σ a v) = cz R i c t b v * cz R i c t a (R.σ b v) := by
    by_cases h1 : a = i
    · have h2 : b ≠ i := fun h => hab.ne (h1.trans h.symm)
      simp [cz, h2, hc.fija b h2]
    · by_cases h2 : b = i
      · simp [cz, h1, hc.fija a h1]
      · simp [cz, h1, h2]
  unfold plaq
  change (cz R i c t a v * x a v) * (cz R i c t b (R.σ a v) * x b (R.σ a v)) * (cz R i c t a (R.σ b v) * x a (R.σ b v))⁻¹
    * (cz R i c t b v * x b v)⁻¹ = _
  have e2 : (cz R i c t a v * x a v) * (cz R i c t b (R.σ a v) * x b (R.σ a v))
      = (cz R i c t b v * cz R i c t a (R.σ b v)) * (x a v * x b (R.σ a v)) := by
    rw [← e, mul_assoc, ← mul_assoc (x a v), ← ce b]; simp only [mul_assoc]
  have e3 : (cz R i c t b v * x b v) * (cz R i c t a (R.σ b v) * x a (R.σ b v))
      = (cz R i c t b v * cz R i c t a (R.σ b v)) * (x b v * x a (R.σ b v)) := by
    rw [mul_assoc, ← mul_assoc (x b v), ← ce a]; simp only [mul_assoc]
  have e4 : ∀ p q r s : SU2, p * q * r⁻¹ * s⁻¹ = (p * q) * (s * r)⁻¹ := by intros; group
  rw [e4, e2, e3, e4]
  set z := cz R i c t b v * cz R i c t a (R.σ b v)
  have hz : ∀ g, z * g = g * z := fun g => by
    simp only [z]; rw [mul_assoc, ce a, ← mul_assoc, ce b]; simp only [mul_assoc]
  rw [hz, hz]; group
theorem s_q1 (g : SU2) : sU (q1 * g) = - sU g := by rw [sU_eq, sU_eq, q1_mul]; exact Complex.neg_re _
/-! ## Lo que un hueco da: forma cuadratica, cota de abajo y simetrias -/
section esp
variable {X : Type} [GC X] {K : X → X → ℝ}

/-- hueco con razon r: autovector continuo y positivo φ, autovalor l, y contraccion r·l fuera de φ -/
structure Hue (K : X → X → ℝ) (r l : ℝ) (φ : X → ℝ) : Prop where
  l0 : 0 < l
  cont : Continuous φ
  pos : ∀ x, 0 < φ x
  uno : nr φ = 1
  ev : ∀ x, op K φ x = l * φ x
  gap : ∀ f : X → ℝ, Continuous f → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ (r * l) ^ 2 * nr f

variable {r l : ℝ} {φ : X → ℝ}

theorem Hue.cuad (h : Hue K r l φ) (hK : Nu K) (r0 : 0 ≤ r) {f : X → ℝ} (hf : Continuous f)
    (o : I (fun x => f x * φ x) = 0) : I (fun x => f x * op K f x) ≤ r * l * nr f := by
  have cs := I_cs hf (op_cont hK hf)
  have g := h.gap f hf o
  have n0 := nr_nn f
  have : I (fun x => f x * op K f x) ^ 2 ≤ (r * l * nr f) ^ 2 := by
    calc _ ≤ nr f * nr (op K f) := cs
      _ ≤ nr f * ((r*l)^2 * nr f) := mul_le_mul_of_nonneg_left g n0
      _ = _ := by ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (mul_nonneg (mul_nonneg r0 h.l0.le) n0))

/-- el autovalor domina la masa total del nucleo -/
theorem Hue.baja (h : Hue K r l φ) (hK : Nu K) (sK : Sim K) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    I (fun x => I (fun y => K x y)) ≤ l := by
  have hφ := h.cont
  have n1 : I (fun x => φ x ^ 2) = 1 := h.uno
  have c1 : Continuous (fun _ : X => (1:ℝ)) := continuous_const
  set c := I φ
  let k : X → ℝ := op K (fun _ => 1)
  have ck : Continuous k := op_cont hK c1
  let g : X → ℝ := fun y => 1 * 1 + (-c) * φ y
  have cg : Continuous g := by fun_prop
  have eg : ∀ x, op K g x = k x - c * l * φ x := by
    intro x; have := op_lin hK c1 hφ 1 (-c) x
    rw [show op K g x = _ from this, h.ev x]; ring
  have kφ : I (fun x => k x * φ x) = l * c := by
    have := op_sim hK sK c1 hφ
    rw [show I (fun x => k x * φ x) = _ from this, ← I_mul]; congr 1; ext x; rw [h.ev x, one_mul]
  have o : I (fun x => g x * φ x) = 0 := by
    have : (fun x => g x * φ x) = fun x => φ x - c * φ x ^ 2 := by ext x; simp only [g]; ring
    rw [this, I_sub hφ ((hφ.pow 2).const_mul _), I_mul, n1]; ring
  have ng : nr g = 1 - c ^ 2 := by
    have : (fun x => g x ^ 2) = fun x => (1 - (2*c) * φ x) + c ^ 2 * φ x ^ 2 := by ext x; simp only [g]; ring
    unfold nr; rw [this, I_add (c1.sub (hφ.const_mul _)) ((hφ.pow 2).const_mul _), I_sub c1 (hφ.const_mul _), I_mul,
      I_mul, n1, I_const]; ring
  have q : I (fun x => g x * op K g x) = I k - c ^ 2 * l := by
    have : (fun x => g x * op K g x) = fun x => (k x - (c * l) * φ x) - (c * (k x * φ x) - (c ^ 2 * l) * φ x ^ 2) := by
      ext x; rw [eg x]; simp only [g]; ring
    rw [this, I_sub (ck.sub (hφ.const_mul _)) (((ck.mul hφ).const_mul _).sub ((hφ.pow 2).const_mul _)),
      I_sub ck (hφ.const_mul _), I_sub ((ck.mul hφ).const_mul _) ((hφ.pow 2).const_mul _), I_mul, I_mul, I_mul, n1, kφ]
    ring
  have b := h.cuad hK r0 cg o
  rw [q, ng] at b
  have n0 := nr_nn g
  rw [ng] at n0
  have e : I (fun x => I (fun y => K x y)) = I k := by
    congr 1; ext x; simp only [k, op, mul_one]
  rw [e]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r1 h.l0.le) n0
  linarith

/-- toda simetria del nucleo deja fijo a φ -/
theorem Hue.sim (h : Hue K r l φ) (hK : Nu K) (r0 : 0 ≤ r) (r1 : r < 1) (z : X)
    (hz : ∀ x y, K (z * x) (z * y) = K x y) : ∀ x, φ (z * x) = φ x := by
  have hφ := h.cont
  have n1 : I (fun x => φ x ^ 2) = 1 := h.uno
  let ψ : X → ℝ := fun x => φ (z * x)
  have cψ : Continuous ψ := hφ.comp (continuous_const.mul continuous_id)
  have nψ : I (fun x => ψ x ^ 2) = 1 := by rw [← n1]; exact I_left z (fun x => φ x ^ 2)
  have eψ : ∀ x, op K ψ x = l * ψ x := by
    intro x
    have := I_left z (fun y => K (z * x) y * φ y)
    rw [show l * ψ x = op K φ (z * x) from (h.ev _).symm]
    unfold op; rw [← this]; congr 1; ext y; rw [hz]
  set c := I (fun x => ψ x * φ x)
  have c0 : 0 < c := I_pos (cψ.mul hφ) (fun x => mul_pos (h.pos _) (h.pos _))
  let f : X → ℝ := fun y => 1 * ψ y + (-c) * φ y
  have cf : Continuous f := by fun_prop
  have o : I (fun x => f x * φ x) = 0 := by
    have : (fun x => f x * φ x) = fun x => ψ x * φ x - c * φ x ^ 2 := by ext x; simp only [f]; ring
    rw [this, I_sub (cψ.mul hφ) ((hφ.pow 2).const_mul _), I_mul, n1]; ring
  have ef : op K f = fun x => l * f x := by
    ext x; have := op_lin hK cψ hφ 1 (-c) x
    rw [show op K f x = _ from this, h.ev x, eψ x]; simp only [f]; ring
  have g := h.gap f cf o
  have e2 : nr (op K f) = l ^ 2 * nr f := by
    rw [ef]; unfold nr; rw [← I_mul]; congr 1; ext x; ring
  have l2 : 0 < l ^ 2 := pow_pos h.l0 2
  have : nr f ≤ 0 := by
    have r2 : r ^ 2 < 1 := by nlinarith
    rw [e2, mul_pow] at g
    have : 0 < l ^ 2 * (1 - r ^ 2) := mul_pos l2 (by linarith)
    by_contra hh; push_neg at hh
    nlinarith [mul_pos this hh]
  have z0 := nr_cero cf this
  have e3 : ∀ x, ψ x = c * φ x := fun x => by have := z0 x; simp only [f] at this; linarith
  have c2 : c ^ 2 = 1 := by
    rw [← nψ]; have : (fun x => ψ x ^ 2) = fun x => c ^ 2 * φ x ^ 2 := by ext x; rw [e3 x]; ring
    rw [this, I_mul, n1, mul_one]
  have c1 : c = 1 := by nlinarith
  intro x; have := e3 x; rw [c1, one_mul] at this; exact this
end esp

/-! ## La densidad de dos rebanadas, sin los enlaces temporales -/
section red
variable (R : Ret d) (β : ℝ)

/-- √M(x) · ∏ w(y x⁻¹) · √M(y) -/
noncomputable def D (p : R.C SU2 × R.C SU2) : ℝ :=
  √(M (wb sU β) R p.1) * W (wb sU β) R p.1 p.2 * √(M (wb sU β) R p.2)

noncomputable abbrev KK : R.C SU2 → R.C SU2 → ℝ := K (wb sU β) R

theorem D_cont : Continuous (D R β) := by
  have h := wb_peso esc_SU2 β
  have := M_cont h R
  exact ((Real.continuous_sqrt.comp (this.comp continuous_fst)).mul (W_cont h R)).mul
    (Real.continuous_sqrt.comp (this.comp continuous_snd))

variable {R β}
/-- contra funciones invariantes gauge en y, T y su version sin enlaces temporales integran lo mismo -/
theorem D_K (hR : Conm R) {F : R.C SU2 × R.C SU2 → ℝ} (hF : Continuous F)
    (hi : ∀ g x y, F (x, act R g y) = F (x, y)) :
    I (fun p => D R β p * F p) = I (fun x => I (fun y => KK R β x y * F (x, y))) := by
  have h := wb_peso esc_SU2 β
  have cM := Real.continuous_sqrt.comp (M_cont h R)
  rw [I_prod ((D_cont R β).mul hF)]
  congr 1; ext x
  have e1 : (fun y => D R β (x, y) * F (x, y)) = fun y => √(M (wb sU β) R x) *
      (W (wb sU β) R x y * (√(M (wb sU β) R y) * F (x, y))) := by ext y; unfold D; ring
  have e2 : (fun y => KK R β x y * F (x, y)) = fun y => √(M (wb sU β) R x) *
      (E (wb sU β) R x y * (√(M (wb sU β) R y) * F (x, y))) := by ext y; unfold KK K; ring
  rw [e1, e2, I_mul, I_mul]; congr 1
  exact (E_inv h R x (f := fun y => √(M (wb sU β) R y) * F (x, y)) (cM.mul (hF.comp (by fun_prop)))
    (fun g y => by
      change √(M (wb sU β) R (act R g y)) * F (x, act R g y) = √(M (wb sU β) R y) * F (x, y)
      rw [M_act h R hR, hi])).symm

variable {r l : ℝ} {φ : R.C SU2 → ℝ}
theorem EE_act {G : Type} [GC G] {w : G → ℝ} (h : Peso w) (R : Ret d) (g : R.V → G) (x y : R.C G) :
    E w R (act R g x) y = E w R x y := by
  have a := E_sim h R (act R g x) y
  have b := E_act h R y x g
  have c := E_sim h R y x
  exact a.trans (b.trans c)
theorem KK_act (hR : Conm R) (g : R.V → SU2) (x y : R.C SU2) : KK R β (act R g x) y = KK R β x y := by
  have hw := wb_peso esc_SU2 β
  have e := EE_act hw R g x y
  have m := M_act hw R hR g x
  exact congrArg₂ (fun a b => √a * b * √(M (wb sU β) R y)) m e
theorem fi_act (h : Hue (KK R β) r l φ) (hR : Conm R) (g : R.V → SU2) (x : R.C SU2) : φ (act R g x) = φ x := by
  have e1 := h.ev (act R g x)
  have e2 := h.ev x
  have e3 : op (KK R β) φ (act R g x) = op (KK R β) φ x :=
    congrArg I (funext fun y => congrArg (fun a => a * φ y) (KK_act hR g x y))
  exact mul_left_cancel₀ h.l0.ne' (e1.symm.trans (e3.trans e2))

/-- valor esperado (sin normalizar) de una funcion de dos rebanadas seguidas -/
noncomputable def J (R : Ret d) (β : ℝ) (φ : R.C SU2 → ℝ) (F : R.C SU2 × R.C SU2 → ℝ) : ℝ :=
  I (fun p => D R β p * (φ p.1 * φ p.2) * F p)

theorem D_pos (R : Ret d) (β : ℝ) (p : R.C SU2 × R.C SU2) : 0 < D R β p := by
  have h := wb_peso esc_SU2 β
  exact mul_pos (mul_pos (Real.sqrt_pos.2 (M_pos h R _))
    (Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => h.pos _)))) (Real.sqrt_pos.2 (M_pos h R _))

theorem J_c (h : Hue (KK R β) r l φ) : Continuous (fun p : R.C SU2 × R.C SU2 => D R β p * (φ p.1 * φ p.2)) :=
  (D_cont R β).mul ((h.cont.comp continuous_fst).mul (h.cont.comp continuous_snd))
theorem J_mono (h : Hue (KK R β) r l φ) {F G : R.C SU2 × R.C SU2 → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hh : ∀ p, F p ≤ G p) : J R β φ F ≤ J R β φ G :=
  I_mono ((J_c h).mul hF) ((J_c h).mul hG) (fun p => mul_le_mul_of_nonneg_left (hh p)
    (mul_pos (D_pos R β p) (mul_pos (h.pos _) (h.pos _))).le)
theorem J_add (h : Hue (KK R β) r l φ) {F G : R.C SU2 × R.C SU2 → ℝ} (hF : Continuous F) (hG : Continuous G) (a b : ℝ) :
    J R β φ (fun p => a * F p + b * G p) = a * J R β φ F + b * J R β φ G := by
  unfold J; rw [← I_mul, ← I_mul, ← I_add (((J_c h).mul hF).const_mul _) (((J_c h).mul hG).const_mul _)]
  congr 1; ext p; ring

/-- J de una funcion invariante gauge, por la matriz de transferencia -/
theorem J_K (h : Hue (KK R β) r l φ) (hR : Conm R) {a b : R.C SU2 → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hi : ∀ g y, b (act R g y) = b y) :
    J R β φ (fun p => a p.1 * b p.2) = I (fun x => (a x * φ x) * op (KK R β) (fun y => b y * φ y) x) := by
  have hφ := h.cont
  have := D_K (β := β) hR (F := fun p => (φ p.1 * φ p.2) * (a p.1 * b p.2)) (by fun_prop)
    (fun g x y => by simp only [fi_act h hR, hi])
  unfold J
  rw [show (fun p : R.C SU2 × R.C SU2 => D R β p * (φ p.1 * φ p.2) * (a p.1 * b p.2))
    = fun p => D R β p * ((φ p.1 * φ p.2) * (a p.1 * b p.2)) by ext p; ring, this]
  congr 1; ext x; unfold op; rw [← I_mul]; congr 1; ext y; ring

theorem J_uno (h : Hue (KK R β) r l φ) (hR : Conm R) : J R β φ (fun _ => 1) = l := by
  have := J_K h hR (a := fun _ => 1) (b := fun _ => 1) continuous_const continuous_const (fun _ _ => rfl)
  simp only [mul_one, one_mul] at this
  rw [this]
  have e : (fun x => φ x * op (KK R β) (fun y => φ y) x) = fun x => l * φ x ^ 2 := by
    ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
  rw [e, I_mul]; have : I (fun x => φ x ^ 2) = 1 := h.uno
  rw [this, mul_one]

/-- **Desigualdad de Dirichlet.** Con hueco r, toda funcion invariante gauge de media cero cambia de una
rebanada a la siguiente al menos (1-r) veces su tamano. -/
theorem dirichlet (h : Hue (KK R β) r l φ) (hR : Conm R) (r0 : 0 ≤ r) {f : R.C SU2 → ℝ} (hf : Continuous f)
    (hi : ∀ g y, f (act R g y) = f y) (o : I (fun x => f x * φ x ^ 2) = 0) :
    2 * (1 - r) * J R β φ (fun p => f p.1 ^ 2) ≤ J R β φ (fun p => (f p.1 - f p.2) ^ 2) := by
  have hw := wb_peso esc_SU2 β
  have hK : Nu (KK R β) := K_cont hw R
  have sK : Sim (KK R β) := K_sim hw R
  have hφ := h.cont
  have c2 : Continuous (fun x => f x ^ 2) := hf.pow 2
  have one : ∀ g y, (fun _ : R.C SU2 => (1:ℝ)) (act R g y) = (fun _ => 1) y := fun _ _ => rfl
  let N := nr (fun x => f x * φ x)
  have a1 : J R β φ (fun p => f p.1 ^ 2) = l * N := by
    have := J_K h hR (a := fun x => f x ^ 2) (b := fun _ => 1) c2 continuous_const one
    simp only [mul_one, one_mul] at this
    rw [this]; unfold N nr; rw [← I_mul]; congr 1; ext x
    rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
  have a2 : J R β φ (fun p => f p.2 ^ 2) = l * N := by
    have := J_K h hR (a := fun _ => 1) (b := fun x => f x ^ 2) continuous_const c2 (fun g y => by simp only [hi])
    simp only [one_mul] at this
    rw [this]
    have s := op_sim hK sK hφ (c2.mul hφ)
    rw [← s]; unfold N nr; rw [← I_mul]; congr 1; ext x; rw [h.ev x]; ring
  have a3 : J R β φ (fun p => f p.1 * f p.2) ≤ r * l * N := by
    rw [J_K h hR hf hf hi]
    exact h.cuad hK r0 (hf.mul hφ) (by rw [← o]; congr 1; ext x; ring)
  have e : J R β φ (fun p => (f p.1 - f p.2) ^ 2)
      = 1 * J R β φ (fun p => 1 * f p.1 ^ 2 + 1 * f p.2 ^ 2) + (-2) * J R β φ (fun p => f p.1 * f p.2) := by
    rw [← J_add h (by fun_prop) (by fun_prop)]; congr 1; ext p; ring
  rw [e, J_add h (by fun_prop) (by fun_prop), a1, a2]; nlinarith
end red
/-! ## La integral de un enlace, sin medir bolas: una red finita de puntos -/
section enlace
/-- ∫ exp(-κ |u-1|²) du -/
noncomputable def jj (κ : ℝ) : ℝ := I (fun u : SU2 => Real.exp (-(κ * dd u 1 ^ 2)))

theorem dd2_cont : Continuous (fun u : SU2 => dd u 1 ^ 2) := (dd_cont continuous_id continuous_const).pow 2

theorem jj_mueve (κ : ℝ) (a : SU2) : I (fun u : SU2 => Real.exp (-(κ * dd u a ^ 2))) = jj κ := by
  unfold jj
  rw [← I_right a (f := fun u : SU2 => Real.exp (-(κ * dd u a ^ 2)))
    (Real.continuous_exp.comp (((dd_cont continuous_id continuous_const).pow 2).const_mul κ).neg)]
  congr 1; ext u
  rw [show dd (u * a) a = dd u 1 by have := dd_right u 1 a; rwa [one_mul] at this]

theorem xi_abs (i : Fin 4) (u : SU2) : |xi i u| ≤ 1 := by
  have h := esfera u
  have : xi i u ^ 2 ≤ 1 := by
    rw [← h]; exact Finset.single_le_sum (f := fun i => xi i u ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

open Classical in
/-- cota de abajo explicita -/
theorem jj_baja {κ : ℝ} (k0 : 0 ≤ κ) {N : ℕ} (hN : 0 < N) :
    Real.exp (-(κ * (4 / (N:ℝ)^2))) ≤ (2 * (N:ℝ) + 1) ^ 4 * jj κ := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let cel : SU2 → (Fin 4 → ℤ) := fun u i => ⌊(N:ℝ) * xi i u⌋
  let T : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N:ℤ)) N)
  have mem : ∀ u, cel u ∈ T := by
    intro u
    refine Fintype.mem_piFinset.2 (fun i => Finset.mem_Icc.2 ?_)
    have := abs_le.1 (xi_abs i u)
    constructor
    · refine Int.le_floor.2 ?_; push_cast; nlinarith
    · have : (⌊(N:ℝ) * xi i u⌋ : ℝ) ≤ N := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast this
  let pt : (Fin 4 → ℤ) → SU2 := fun c => if h : ∃ u, cel u = c then h.choose else 1
  have cerca : ∀ u, dd u (pt (cel u)) ^ 2 ≤ 4 / (N:ℝ)^2 := by
    intro u
    have hh : ∃ v, cel v = cel u := ⟨u, rfl⟩
    have e : cel (pt (cel u)) = cel u := by simp only [pt]; rw [dif_pos hh]; exact hh.choose_spec
    have b : ∀ i, (xi i u - xi i (pt (cel u))) ^ 2 ≤ 1 / (N:ℝ)^2 := by
      intro i
      have := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e i)
      rw [← mul_sub, abs_mul, abs_of_pos N0] at this
      have h2 := abs_nonneg (xi i (pt (cel u)) - xi i u)
      rw [le_div_iff₀ (by positivity), ← sq_abs, abs_sub_comm]
      calc _ = ((N:ℝ) * |xi i (pt (cel u)) - xi i u|) ^ 2 := by ring
        _ ≤ 1 := by nlinarith [mul_nonneg N0.le h2]
    rw [dd_sum, Fin.sum_univ_four]
    have := b 0; have := b 1; have := b 2; have := b 3
    rw [show 4 / (N:ℝ)^2 = 1/(N:ℝ)^2 + 1/(N:ℝ)^2 + 1/(N:ℝ)^2 + 1/(N:ℝ)^2 by ring]; linarith
  have ce : ∀ a : SU2, Continuous (fun u : SU2 => Real.exp (-(κ * dd u a ^ 2))) := fun a =>
    Real.continuous_exp.comp (((dd_cont continuous_id continuous_const).pow 2).const_mul κ).neg
  have s : I (fun u : SU2 => ∑ c ∈ T, Real.exp (-(κ * dd u (pt c) ^ 2))) = (T.card : ℝ) * jj κ := by
    unfold I
    rw [MeasureTheory.integral_finset_sum _ (fun c _ => ci (ce (pt c)))]
    refine (Finset.sum_congr rfl (fun c _ => jj_mueve κ (pt c))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have card : (T.card : ℝ) = (2 * (N:ℝ) + 1) ^ 4 := by
    simp only [T]; rw [Fintype.card_piFinset]; simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((N:ℤ) + 1 - -(N:ℤ)).toNat = 2 * N + 1 by omega]; push_cast; ring
  rw [← card, ← s, ← I_const (H := SU2) (Real.exp (-(κ * (4 / (N:ℝ)^2))))]
  refine I_mono continuous_const (continuous_finset_sum _ (fun c _ => ce (pt c))) (fun u => ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun c => Real.exp (-(κ * dd u (pt c) ^ 2)))
    (fun _ _ => (Real.exp_pos _).le) (mem u))
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (cerca u) k0))

theorem jj_pos (κ : ℝ) : 0 < jj κ :=
  I_pos (Real.continuous_exp.comp (dd2_cont.const_mul κ).neg) (fun _ => Real.exp_pos _)

/-- -log ∫ exp(-κ|u-1|²) ≤ 4 + 4 log(2√κ + 3) -/
theorem jj_log {κ : ℝ} (k0 : 0 < κ) : -Real.log (jj κ) ≤ 4 + 4 * Real.log (2 * √κ + 3) := by
  let N := ⌈√κ⌉₊
  have s0 : 0 < √κ := Real.sqrt_pos.2 k0
  have hN : 0 < N := Nat.ceil_pos.2 s0
  have h1 : √κ ≤ N := Nat.le_ceil _
  have h2 : (N:ℝ) < √κ + 1 := Nat.ceil_lt_add_one s0.le
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have b := Real.log_le_log (Real.exp_pos _) (jj_baja k0.le hN)
  rw [Real.log_exp, Real.log_mul (by positivity) (jj_pos κ).ne', Real.log_pow] at b
  have h3 : κ * (4 / (N:ℝ)^2) ≤ 4 := by
    have : κ ≤ (N:ℝ)^2 := by rw [← Real.sq_sqrt k0.le]; exact pow_le_pow_left₀ s0.le h1 2
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have h4 : Real.log (2 * (N:ℝ) + 1) ≤ Real.log (2 * √κ + 3) := Real.log_le_log (by positivity) (by linarith)
  push_cast at b; linarith
end enlace
/-! ## Energia de dos rebanadas -/
section energia
variable (R : Ret d)
/-- energia magnetica de una rebanada -/
noncomputable def Sm (x : R.C SU2) : ℝ := ∑ v, ∑ i, ∑ j, if i < j then 1 - sU (plaq R x v i j) else 0
/-- energia electrica en la direccion i -/
noncomputable def Se (i : Fin d) (p : R.C SU2 × R.C SU2) : ℝ := ∑ v, (1 - sU (p.2 i v * (p.1 i v)⁻¹))
/-- energia total de dos rebanadas seguidas; vale 0 en la configuracion trivial -/
noncomputable def S (p : R.C SU2 × R.C SU2) : ℝ := (∑ i, Se R i p) + (1/2) * Sm R p.1 + (1/2) * Sm R p.2
/-- el maximo del exponente -/
noncomputable def A0 : ℝ := (∑ _i : Fin d, ∑ _v : R.V, (1:ℝ)) + ∑ _v : R.V, ∑ i : Fin d, ∑ j : Fin d, if i < j then (1:ℝ) else 0

theorem s_le (u : SU2) : sU u ≤ 1 := (abs_le.1 (esc_SU2.abs u)).2
theorem Se_nn (i : Fin d) (p : R.C SU2 × R.C SU2) : 0 ≤ Se R i p :=
  Finset.sum_nonneg (fun _ _ => by linarith [s_le (p.2 i ‹_› * (p.1 i ‹_›)⁻¹)])
theorem Sm_nn (x : R.C SU2) : 0 ≤ Sm R x :=
  Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by
    split_ifs
    · linarith [s_le (plaq R x v i j)]
    · exact le_rfl)))

theorem s_cont {Y : Type} [TopologicalSpace Y] {f : Y → SU2} (hf : Continuous f) : Continuous (fun y => sU (f y)) :=
  esc_SU2.cont.comp hf
theorem Sm_cont : Continuous (Sm R) :=
  continuous_finset_sum _ (fun v _ => continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => by
    split_ifs
    · exact continuous_const.sub (s_cont (by unfold plaq; fun_prop))
    · exact continuous_const)))
theorem Se_cont (i : Fin d) : Continuous (Se R i) :=
  continuous_finset_sum _ (fun v _ => continuous_const.sub (s_cont (by fun_prop)))
theorem S_cont : Continuous (S R) :=
  ((continuous_finset_sum _ (fun i _ => Se_cont R i)).add (((Sm_cont R).comp continuous_fst).const_mul _)).add
    (((Sm_cont R).comp continuous_snd).const_mul _)

theorem M_exp (β : ℝ) (x : R.C SU2) : M (wb sU β) R x
    = Real.exp (β * ((∑ _v : R.V, ∑ i : Fin d, ∑ j : Fin d, if i < j then (1:ℝ) else 0) - Sm R x)) := by
  have e : (∑ _v : R.V, ∑ i : Fin d, ∑ j : Fin d, if i < j then (1:ℝ) else 0) - Sm R x
      = ∑ v, ∑ i, ∑ j, if i < j then sU (plaq R x v i j) else 0 := by
    unfold Sm; simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
    split_ifs <;> ring
  rw [e]; unfold M; simp only [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_)))
  split_ifs
  · rfl
  · simp

theorem W_exp (β : ℝ) (x y : R.C SU2) : W (wb sU β) R x y
    = Real.exp (β * ((∑ _i : Fin d, ∑ _v : R.V, (1:ℝ)) - ∑ i, Se R i (x, y))) := by
  have e : (∑ _i : Fin d, ∑ _v : R.V, (1:ℝ)) - ∑ i, Se R i (x, y) = ∑ v, ∑ i, sU (y i v * (x i v)⁻¹) := by
    unfold Se; rw [Finset.sum_comm (s := (Finset.univ : Finset R.V))]; simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => by ring))
  rw [e]; unfold W; simp only [Finset.mul_sum, Real.exp_sum]; rfl

/-- la densidad es exp(-β S) por una constante -/
theorem D_exp (β : ℝ) (p : R.C SU2 × R.C SU2) : D R β p = Real.exp (β * A0 R) * Real.exp (-(β * S R p)) := by
  unfold D; rw [M_exp, M_exp, W_exp, ← Real.exp_half, ← Real.exp_half, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; unfold S A0; ring

/-! ### Cota de la energia con sumas de |u-1|² -/
noncomputable def q (u : SU2) : ℝ := dd u 1 ^ 2
theorem q_nn (u : SU2) : 0 ≤ q u := sq_nonneg _
theorem q_dos (a b : SU2) : 1 - sU (a * b⁻¹) ≤ q a + q b := by
  have h := dd_sq a b
  have t := dd_tri a 1 b
  rw [dd_symm 1 b] at t
  have := pow_le_pow_left₀ (dd_nn a b) t 2
  unfold q; nlinarith [sq_nonneg (dd a 1 - dd b 1)]
theorem q_plaq (x : R.C SU2) (v : R.V) (i j : Fin d) : 1 - sU (plaq R x v i j)
    ≤ 2 * ((q (x i v) + q (x j (R.σ i v))) + (q (x j v) + q (x i (R.σ j v)))) := by
  have h := pp_sq R x i j v
  have t : pp R x i j v ≤ (dd (x i v) 1 + dd (x j (R.σ i v)) 1) + (dd (x j v) 1 + dd (x i (R.σ j v)) 1) := by
    unfold pp
    have a := dd_mul (x i v) 1 (x j (R.σ i v)) 1
    have b := dd_mul (x j v) 1 (x i (R.σ j v)) 1
    rw [mul_one] at a b
    have c := dd_tri (x i v * x j (R.σ i v)) 1 (x j v * x i (R.σ j v))
    rw [dd_symm 1] at c; linarith
  have := pow_le_pow_left₀ (dd_nn _ _) t 2
  change pp R x i j v ^ 2 ≤ _ at this
  unfold q
  set a := dd (x i v) 1; set b := dd (x j (R.σ i v)) 1; set c := dd (x j v) 1; set e := dd (x i (R.σ j v)) 1
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-e), sq_nonneg (b-c), sq_nonneg (b-e), sq_nonneg (c-e)]

theorem pares (Q : Fin d → ℝ) (hQ : ∀ i, 0 ≤ Q i) :
    (∑ i, ∑ j, if i < j then Q i + Q j else 0) ≤ d * ∑ i, Q i := by
  have e : (∑ i, ∑ j, if i < j then Q i + Q j else 0)
      = ∑ i, ∑ j, ((if i < j then Q i else 0) + if j < i then Q i else 0) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if j < i then Q i else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc _ ≤ ∑ _j : Fin d, Q i := Finset.sum_le_sum (fun j _ => by
        by_cases h : i < j
        · simp [h, not_lt.2 h.le]
        · by_cases h' : j < i
          · simp [h, h']
          · simp [h, h', hQ i])
    _ = _ := by simp

variable {R}
theorem Sm_q (hb : ∀ i, Bijective (R.σ i)) (x : R.C SU2) : Sm R x ≤ 4 * d * ∑ i, ∑ v, q (x i v) := by
  have mv : ∀ (i j : Fin d), ∑ v, q (x i (R.σ j v)) = ∑ v, q (x i v) := fun i j =>
    (Equiv.ofBijective _ (hb j)).sum_comp (fun v => q (x i v))
  calc Sm R x ≤ ∑ v, ∑ i, ∑ j, if i < j then
        2 * ((q (x i v) + q (x j (R.σ i v))) + (q (x j v) + q (x i (R.σ j v)))) else 0 := by
        refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
        split_ifs
        · exact q_plaq R x v i j
        · exact le_rfl
    _ = ∑ i, ∑ j, if i < j then 4 * (∑ v, q (x i v)) + 4 * (∑ v, q (x j v)) else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs
        · rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]; rw [mv, mv]; ring
        · simp
    _ ≤ d * ∑ i, 4 * ∑ v, q (x i v) :=
        pares (fun i => 4 * ∑ v, q (x i v)) (fun i => mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => q_nn _)))
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem S_q (hb : ∀ i, Bijective (R.σ i)) (p : R.C SU2 × R.C SU2) :
    S R p ≤ (2 * d + 1) * ((∑ v, ∑ i, q (p.1 i v)) + ∑ v, ∑ i, q (p.2 i v)) := by
  have a := Sm_q hb p.1; have b := Sm_q hb p.2
  have c : ∑ i, Se R i p ≤ (∑ i, ∑ v, q (p.2 i v)) + ∑ i, ∑ v, q (p.1 i v) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum (fun i _ => ?_)
    unfold Se; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun v _ => q_dos _ _)
  rw [Finset.sum_comm (f := fun v i => q (p.1 i v)), Finset.sum_comm (f := fun v i => q (p.2 i v))]
  unfold S; linarith

/-- la integral de exp(-β S), de abajo -/
theorem zz_baja (hb : ∀ i, Bijective (R.σ i)) {β : ℝ} (b0 : 0 ≤ β) :
    (jj (β * (2 * d + 1)) ^ (Fintype.card R.V * d)) ^ 2 ≤ I (fun p : R.C SU2 × R.C SU2 => Real.exp (-(β * S R p))) := by
  set κ := β * (2 * (d:ℝ) + 1)
  let f : R.C SU2 → ℝ := fun x => ∏ v, ∏ i, Real.exp (-(κ * dd (x i v) 1 ^ 2))
  have cf : Continuous f := continuous_finset_prod _ (fun v _ => continuous_finset_prod _ (fun i _ =>
    Real.continuous_exp.comp ((dd2_cont.comp (by fun_prop)).const_mul κ).neg))
  have ef : I f = jj κ ^ (Fintype.card R.V * d) := by
    have := I_conf (V := R.V) (fun (_ : Fin d) (_ : R.V) (u : SU2) => Real.exp (-(κ * dd u 1 ^ 2)))
    rw [show I f = _ from this]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, pow_mul]; rfl
  have fe : ∀ x, f x = Real.exp (-(κ * ∑ v, ∑ i, q (x i v))) := by
    intro x; simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]; rfl
  have e : I (fun p : R.C SU2 × R.C SU2 => f p.1 * f p.2) = I f ^ 2 := by
    rw [I_prod (by fun_prop)]; simp only [I_mul, I_mul']; ring
  rw [← ef, ← e]
  refine I_mono (by fun_prop) (Real.continuous_exp.comp ((S_cont R).const_mul β).neg) (fun p => ?_)
  rw [fe, fe, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left (S_q hb p) b0
  simp only [κ]; linarith

/-! ### Cota de la energia media, con entropia -/
variable {β r l : ℝ} {φ : R.C SU2 → ℝ}
theorem energia (h : Hue (KK R β) r l φ) (hR : Conm R) (hb : ∀ i, Bijective (R.σ i)) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (b0 : 0 < β) : β * J R β φ (S R)
      ≤ l * (1 + 8 * (Fintype.card R.V * d) * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3))) := by
  have hw := wb_peso esc_SU2 β
  have hφ := h.cont
  have l0 := h.l0
  set C := Real.exp (β * A0 R)
  have C0 : 0 < C := Real.exp_pos _
  set z := I (fun p : R.C SU2 × R.C SU2 => Real.exp (-(β * S R p)))
  have cS : Continuous (fun p : R.C SU2 × R.C SU2 => Real.exp (-(β * S R p))) :=
    Real.continuous_exp.comp ((S_cont R).const_mul β).neg
  have z0 : 0 < z := I_pos cS (fun _ => Real.exp_pos _)
  have cl : C * z ≤ l := by
    have a := h.baja (K_cont hw R) (K_sim hw R) r0 r1
    have b := D_K (β := β) hR (F := fun _ => 1) continuous_const (fun _ _ _ => rfl)
    simp only [mul_one] at b
    rw [← b] at a
    have : I (fun p => D R β p) = C * z := by
      rw [← I_mul]; congr 1; ext p; exact D_exp R β p
    rwa [this] at a
  set a := Real.log (C / l)
  have ea : C * Real.exp (-a) = l := by
    rw [Real.exp_neg, Real.exp_log (div_pos C0 l0)]; field_simp
  have a1 : a ≤ -Real.log z := by
    rw [← Real.log_inv]; refine Real.log_le_log (div_pos C0 l0) ?_
    rw [div_le_iff₀ l0, inv_mul_eq_div, le_div_iff₀ z0]; exact cl
  -- masa de φ⊗φ
  have m1 : I (fun p : R.C SU2 × R.C SU2 => φ p.1 * φ p.2) ≤ 1 := by
    rw [I_prod (by fun_prop)]; simp only [I_mul, I_mul']
    have := I_cs hφ (continuous_const (y := (1:ℝ)))
    have n1 : I (fun x => φ x ^ 2) = 1 := h.uno
    simp only [mul_one, one_pow, I_const, n1] at this
    nlinarith
  have main : J R β φ (fun p => β * S R p) ≤ a * J R β φ (fun _ => 1) + l * 1 := by
    have e1 : a * J R β φ (fun _ => 1) + l * I (fun p : R.C SU2 × R.C SU2 => φ p.1 * φ p.2)
        = I (fun p => a * (D R β p * (φ p.1 * φ p.2) * 1) + l * (φ p.1 * φ p.2)) := by
      unfold J; rw [← I_mul, ← I_mul, ← I_add (((J_c h).mul_const 1).const_mul a) ((by fun_prop : Continuous
        (fun p : R.C SU2 × R.C SU2 => φ p.1 * φ p.2)).const_mul l)]
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left m1 l0.le) _)
    rw [e1]
    refine I_mono ((J_c h).mul ((S_cont R).const_mul β)) ((((J_c h).mul_const 1).const_mul a).add ((by fun_prop :
      Continuous (fun p : R.C SU2 × R.C SU2 => φ p.1 * φ p.2)).const_mul l)) (fun p => ?_)
    have f0 : 0 < φ p.1 * φ p.2 := mul_pos (h.pos _) (h.pos _)
    rw [D_exp]
    set t := β * S R p
    have k1 : (t - a) * Real.exp (-t) ≤ Real.exp (-a) := by
      have := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t - a)] : t - a ≤ Real.exp (t - a)) (Real.exp_pos (-t)).le
      rwa [← Real.exp_add, show t - a + -t = -a by ring] at this
    have k2 := mul_le_mul_of_nonneg_left k1 (mul_pos C0 f0).le
    have k3 : C * (φ p.1 * φ p.2) * Real.exp (-a) = l * (φ p.1 * φ p.2) := by rw [← ea]; ring
    rw [k3] at k2
    change C * Real.exp (-t) * (φ p.1 * φ p.2) * t ≤ a * (C * Real.exp (-t) * (φ p.1 * φ p.2) * 1) + l * (φ p.1 * φ p.2)
    linarith
  rw [J_uno h hR] at main
  have e2 : J R β φ (fun p => β * S R p) = β * J R β φ (S R) := by
    unfold J; rw [← I_mul]; congr 1; ext p; ring
  rw [e2] at main
  have κ0 : 0 < β * (2 * (d:ℝ) + 1) := by positivity
  have b1 := jj_log κ0
  have b2 := Real.log_le_log (pow_pos (pow_pos (jj_pos _) _) 2) (zz_baja hb b0.le)
  rw [Real.log_pow, Real.log_pow] at b2
  have cd : (0:ℝ) ≤ (Fintype.card R.V * d : ℕ) := Nat.cast_nonneg _
  have b3 := mul_le_mul_of_nonneg_left b1 cd
  have : a ≤ 8 * (Fintype.card R.V * d) * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3)) := by
    push_cast at b2 b3; change _ ≤ Real.log z at b2; linarith
  nlinarith
end energia
/-! ## A tamano fijo, un hueco uniforme y β grande son incompatibles -/
section final
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}

theorem csq {ι : Type} (s : Finset ι) (f : ι → ℝ) : (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s f (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at this
  linarith

theorem cen_fuera {w : SU2} (z : ∀ g, w * g = g * w) (a y b x : SU2) :
    a * (w * y) * b * (w * x)⁻¹ = a * y * b * x⁻¹ := by
  have : a * (w * y) * b = w * (a * y * b) := by rw [← mul_assoc a, ← z a]; simp only [mul_assoc]
  rw [this, z, z]; group

/-- la simetria de centro es simetria del nucleo -/
theorem KK_cz {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (t : ZMod n) (x y : R.C SU2) :
    KK R β (cz R i c t * x) (cz R i c t * y) = KK R β x y := by
  have m : ∀ x, M (wb sU β) R (cz R i c t * x) = M (wb sU β) R x := by
    intro x; unfold M
    refine Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun b _ => ?_)))
    split_ifs with hab
    · rw [plaq_cz hc t x v hab]
    · rfl
  have e : E (wb sU β) R (cz R i c t * x) (cz R i c t * y) = E (wb sU β) R x y :=
    congrArg I (funext fun g => Finset.prod_congr rfl (fun v _ => Finset.prod_congr rfl (fun a _ =>
      congrArg (wb sU β) (cen_fuera (cz_cen R i c t a v) (g v) (y a v) (g (R.σ a v))⁻¹ (x a v)))))
  have e' : KK R β (cz R i c t * x) (cz R i c t * y) = √(M (wb sU β) R (cz R i c t * x))
    * E (wb sU β) R (cz R i c t * x) (cz R i c t * y) * √(M (wb sU β) R (cz R i c t * y)) := rfl
  rw [e', m, m, e]; rfl

/-- una funcion impar bajo una simetria tiene media cero -/
theorem impar (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (z : R.C SU2)
    (hz : ∀ x y, KK R β (z * x) (z * y) = KK R β x y) {f : R.C SU2 → ℝ} (ho : ∀ x, f (z * x) = - f x) :
    I (fun x => f x * φ x ^ 2) = 0 := by
  have s := h.sim (K_cont (wb_peso esc_SU2 β) R) r0 r1 z hz
  have a := I_left z (fun x => f x * φ x ^ 2)
  have b : (fun x => f (z * x) * φ (z * x) ^ 2) = fun x => (-1) * (f x * φ x ^ 2) := by
    ext x; rw [ho, s]; ring
  rw [b, I_mul] at a; linarith

theorem J_sum (h : Hue (KK R β) r l φ) {ι : Type} [Fintype ι] {F : ι → R.C SU2 × R.C SU2 → ℝ} (hF : ∀ a, Continuous (F a)) :
    J R β φ (fun p => ∑ a, F a p) = ∑ a, J R β φ (F a) := by
  unfold J I; rw [← MeasureTheory.integral_finset_sum _ (fun a _ => ci ((J_c h).mul (hF a)))]
  congr 1; ext p; exact Finset.mul_sum _ _ _

/-- lo que se pide de la red: dos direcciones distintas de lado n en un toro -/
structure Dos (R : Ret d) (n : ℕ) (i j : Fin d) : Prop where
  lt : i < j
  conm : Conm R
  bij : ∀ a, Bijective (R.σ a)
  pi : ∀ v, (R.σ i)^[n] v = v
  pj : ∀ v, (R.σ j)^[n] v = v
  ci : ∃ c : R.V → ZMod n, Coord R i n c
  cj : ∃ c : R.V → ZMod n, Coord R j n c

/-- energia de un enlace a lo largo de un lazo entero, sumada sobre todos los lazos -/
theorem lazo_suma (hb : ∀ a, Bijective (R.σ a)) (i : Fin d) (p : R.C SU2 × R.C SU2) :
    ∑ v, dd (P R p.1 i v n) (P R p.2 i v n) ^ 2 ≤ 2 * n ^ 2 * Se R i p := by
  have a : ∀ v, dd (P R p.1 i v n) (P R p.2 i v n) ^ 2
      ≤ n * ∑ k ∈ Finset.range n, dd (p.1 i ((R.σ i)^[k] v)) (p.2 i ((R.σ i)^[k] v)) ^ 2 := by
    intro v
    refine (pow_le_pow_left₀ (dd_nn _ _) (P_dd R p.1 p.2 i v n) 2).trans ?_
    have := csq (Finset.range n) (fun k => dd (p.1 i ((R.σ i)^[k] v)) (p.2 i ((R.σ i)^[k] v)))
    rwa [Finset.card_range] at this
  refine (Finset.sum_le_sum (fun v _ => a v)).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have b : ∀ k ∈ Finset.range n, ∑ v, dd (p.1 i ((R.σ i)^[k] v)) (p.2 i ((R.σ i)^[k] v)) ^ 2 = 2 * Se R i p := by
    intro k _
    refine ((Equiv.ofBijective _ ((hb i).iterate k)).sum_comp (fun v => dd (p.1 i v) (p.2 i v) ^ 2)).trans ?_
    unfold Se; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [dd_symm, dd_sq])
  rw [Finset.sum_congr rfl b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- defecto de conmutacion de los dos lazos, sumado sobre los puntos base -/
theorem hoja_suma {i j : Fin d} (D : Dos R n i j) (x : R.C SU2) :
    ∑ v, dd (P R x i v n * P R x j v n) (P R x j v n * P R x i v n) ^ 2 ≤ 2 * n ^ 4 * Sm R x := by
  have a : ∀ v, dd (P R x i v n * P R x j v n) (P R x j v n * P R x i v n) ^ 2
      ≤ n * ∑ a ∈ Finset.range n, (n * ∑ b ∈ Finset.range n, pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)) ^ 2) := by
    intro v
    have h := hoja D.conm x i j v n n
    rw [D.pi, D.pj] at h
    refine (pow_le_pow_left₀ (dd_nn _ _) h 2).trans ?_
    have := csq (Finset.range n)
      (fun a => ∑ b ∈ Finset.range n, pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)))
    rw [Finset.card_range] at this
    refine this.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => ?_)) (Nat.cast_nonneg _))
    have := csq (Finset.range n) (fun b => pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)))
    rwa [Finset.card_range] at this
  refine (Finset.sum_le_sum (fun v _ => a v)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have b : ∀ a ∈ Finset.range n, ∑ v, (n * ∑ b ∈ Finset.range n, pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)) ^ 2)
      = n * (n * ∑ v, pp R x i j v ^ 2) := by
    intro a _
    rw [← Finset.mul_sum, Finset.sum_comm]
    have c : ∀ b ∈ Finset.range n, ∑ v, pp R x i j ((R.σ j)^[b] ((R.σ i)^[a] v)) ^ 2 = ∑ v, pp R x i j v ^ 2 := by
      intro b _
      exact (Equiv.ofBijective _ (((D.bij j).iterate b).comp ((D.bij i).iterate a))).sum_comp (fun v => pp R x i j v ^ 2)
    rw [Finset.sum_congr rfl c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl b, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have c : ∑ v, pp R x i j v ^ 2 ≤ 2 * Sm R x := by
    unfold Sm; rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun v _ => ?_)
    rw [pp_sq]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have nn : ∀ a b, 0 ≤ (if a < b then 1 - sU (plaq R x v a b) else 0 : ℝ) := by
      intro a b; split_ifs
      · linarith [s_le (plaq R x v a b)]
      · exact le_rfl
    calc _ = (if i < j then 1 - sU (plaq R x v i j) else 0 : ℝ) := by rw [if_pos D.lt]
      _ ≤ ∑ b, (if i < b then 1 - sU (plaq R x v i b) else 0 : ℝ) :=
          Finset.single_le_sum (f := fun b => (if i < b then 1 - sU (plaq R x v i b) else 0 : ℝ)) (fun b _ => nn i b) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ b, (if a < b then 1 - sU (plaq R x v a b) else 0 : ℝ))
          (fun a _ => Finset.sum_nonneg (fun b _ => nn a b)) (Finset.mem_univ i)
  have n0 : (0:ℝ) ≤ n ^ 4 := by positivity
  calc _ = (n:ℝ) ^ 4 * ∑ v, pp R x i j v ^ 2 := by ring
    _ ≤ (n:ℝ) ^ 4 * (2 * Sm R x) := mul_le_mul_of_nonneg_left c n0
    _ = _ := by ring

/-- tamano de la energia media por sitio, explicito -/
noncomputable def eps (d : ℕ) (β : ℝ) : ℝ := (1 + 8 * d * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3))) / β

/-- **Teorema (explicito).** En un toro con dos direcciones de lado n, si la matriz de transferencia de
SU(2) tiene un hueco de razon r a acoplamiento β, entonces (1-r)(1 - n⁴ ε(β)) ≤ 6 n² ε(β). -/
theorem no_hueco [NeZero n] [Nonempty R.V] {i j : Fin d} (D : Dos R n i j) (h : Hue (KK R β) r l φ)
    (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) :
    (1 - r) * (1 - n ^ 4 * eps d β) ≤ 6 * n ^ 2 * eps d β := by
  obtain ⟨ci, hci⟩ := D.ci
  obtain ⟨cj, hcj⟩ := D.cj
  have hij : i ≠ j := D.lt.ne
  -- los tres lazos por cada punto base
  let f : Fin 3 → R.V → R.C SU2 → ℝ := fun k v x =>
    ![sU (P R x i v n), sU (P R x j v n), sU (P R x i v n * P R x j v n)] k
  have cf : ∀ k v, Continuous (f k v) := by
    intro k v
    have a := P_cont R i v n; have b := P_cont R j v n
    fin_cases k
    · exact s_cont a
    · exact s_cont b
    · exact s_cont (a.mul b)
  have conj : ∀ a u : SU2, sU (a * u * a⁻¹) = sU u := fun a u => by rw [esc_SU2.cyc]; congr 1; group
  have inv : ∀ k v g x, f k v (act R g x) = f k v x := by
    intro k v g x
    fin_cases k
    · change sU (P R (act R g x) i v n) = sU (P R x i v n); rw [P_act, D.pi, conj]
    · change sU (P R (act R g x) j v n) = sU (P R x j v n); rw [P_act, D.pj, conj]
    · change sU (P R (act R g x) i v n * P R (act R g x) j v n) = sU (P R x i v n * P R x j v n)
      rw [P_act, P_act, D.pi, D.pj, ← conj (g v) (P R x i v n * P R x j v n)]; congr 1; group
  have med : ∀ k v, I (fun x => f k v x * φ x ^ 2) = 0 := by
    intro k v
    fin_cases k
    · refine impar h r0 r1 (cz R i ci (ci v)) (KK_cz hci _) (fun x => ?_)
      change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hci, s_q1]
    · refine impar h r0 r1 (cz R j cj (cj v)) (KK_cz hcj _) (fun x => ?_)
      change sU (P R _ j v n) = - sU (P R x j v n); rw [P_cz, cz_gira hcj, s_q1]
    · refine impar h r0 r1 (cz R i ci (ci v)) (KK_cz hci _) (fun x => ?_)
      change sU (P R _ i v n * P R _ j v n) = - sU (P R x i v n * P R x j v n)
      rw [P_cz, cz_gira hci, P_cz, cz_otra R hij.symm, one_mul, mul_assoc, s_q1]
  have cF : Continuous (fun p : R.C SU2 × R.C SU2 => ∑ v, ∑ k, f k v p.1 ^ 2) :=
    continuous_finset_sum _ (fun v _ => continuous_finset_sum _ (fun k _ => ((cf k v).comp continuous_fst).pow 2))
  have cG : Continuous (fun p : R.C SU2 × R.C SU2 => ∑ v, ∑ k, (f k v p.1 - f k v p.2) ^ 2) :=
    continuous_finset_sum _ (fun v _ => continuous_finset_sum _ (fun k _ =>
      (((cf k v).comp continuous_fst).sub ((cf k v).comp continuous_snd)).pow 2))
  -- Dirichlet sumada
  have dir : 2 * (1 - r) * J R β φ (fun p => ∑ v, ∑ k, f k v p.1 ^ 2)
      ≤ J R β φ (fun p => ∑ v, ∑ k, (f k v p.1 - f k v p.2) ^ 2) := by
    have a1 := J_sum h (F := fun v p => ∑ k, f k v p.1 ^ 2)
      (fun v => continuous_finset_sum _ (fun k _ => ((cf k v).comp continuous_fst).pow 2))
    have a2 := J_sum h (F := fun v p => ∑ k, (f k v p.1 - f k v p.2) ^ 2) (fun v => continuous_finset_sum _ (fun k _ =>
        (((cf k v).comp continuous_fst).sub ((cf k v).comp continuous_snd)).pow 2))
    rw [a1, a2, Finset.mul_sum]
    refine Finset.sum_le_sum (fun v _ => ?_)
    have b1 := J_sum h (F := fun k p => f k v p.1 ^ 2) (fun k => ((cf k v).comp continuous_fst).pow 2)
    have b2 := J_sum h (F := fun k p => (f k v p.1 - f k v p.2) ^ 2)
      (fun k => (((cf k v).comp continuous_fst).sub ((cf k v).comp continuous_snd)).pow 2)
    rw [b1, b2, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => dirichlet h D.conm r0 (cf k v) (inv k v) (med k v))
  -- cambio: arriba
  have sub : ∀ p, ∑ v, ∑ k, (f k v p.1 - f k v p.2) ^ 2 ≤ (6 * n ^ 2) * S R p := by
    intro p
    have a : ∀ v, ∑ k, (f k v p.1 - f k v p.2) ^ 2
        ≤ 3 * dd (P R p.1 i v n) (P R p.2 i v n) ^ 2 + 3 * dd (P R p.1 j v n) (P R p.2 j v n) ^ 2 := by
      intro v
      rw [Fin.sum_univ_three]
      have h1 := s_dif (P R p.1 i v n) (P R p.2 i v n)
      have h2 := s_dif (P R p.1 j v n) (P R p.2 j v n)
      have h3 := s_dif (P R p.1 i v n * P R p.1 j v n) (P R p.2 i v n * P R p.2 j v n)
      have h4 := pow_le_pow_left₀ (dd_nn _ _) (dd_mul (P R p.1 i v n) (P R p.2 i v n) (P R p.1 j v n) (P R p.2 j v n)) 2
      change (sU (P R p.1 i v n) - sU (P R p.2 i v n)) ^ 2 + (sU (P R p.1 j v n) - sU (P R p.2 j v n)) ^ 2
        + (sU (P R p.1 i v n * P R p.1 j v n) - sU (P R p.2 i v n * P R p.2 j v n)) ^ 2 ≤ _
      nlinarith [sq_nonneg (dd (P R p.1 i v n) (P R p.2 i v n) - dd (P R p.1 j v n) (P R p.2 j v n))]
    have b := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset R.V)) => a v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
    have c1 := lazo_suma (n := n) D.bij i p; have c2 := lazo_suma (n := n) D.bij j p
    have c3 : Se R i p + Se R j p ≤ S R p := by
      have : Se R i p + Se R j p ≤ ∑ a, Se R a p := by
        have e := Finset.sum_pair (f := fun a => Se R a p) hij
        rw [← e]; exact Finset.sum_le_univ_sum_of_nonneg (fun a => Se_nn R a p)
      unfold S; linarith [Sm_nn R p.1, Sm_nn R p.2]
    have n0 : (0:ℝ) ≤ 6 * n ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left c3 n0
    linarith
  -- tamano: abajo
  have inf : ∀ p : R.C SU2 × R.C SU2, (Fintype.card R.V / 2 : ℝ) * 1 + (-(n ^ 4 / 2 : ℝ)) * S R p ≤ ∑ v, ∑ k, f k v p.1 ^ 2 := by
    intro p
    have a : ∀ v, 1/2 - dd (P R p.1 i v n * P R p.1 j v n) (P R p.1 j v n * P R p.1 i v n) ^ 2 / 8 ≤ ∑ k, f k v p.1 ^ 2 := by
      intro v; rw [Fin.sum_univ_three]; exact tres _ _
    have b := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset R.V)) => a v)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div] at b
    have c := hoja_suma D p.1
    have e : (1/2) * Sm R p.1 ≤ S R p := by
      unfold S; linarith [Finset.sum_nonneg (fun a (_ : a ∈ (Finset.univ : Finset (Fin d))) => Se_nn R a p), Sm_nn R p.2]
    have n0 : (0:ℝ) ≤ n ^ 4 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left e n0
    linarith
  set Js := J R β φ (S R)
  have J1 := J_mono h cG ((S_cont R).const_mul _) sub
  have J2 := J_mono h ((continuous_const.const_mul _).add ((S_cont R).const_mul _)) cF inf
  rw [J_add h continuous_const (S_cont R), J_uno h D.conm] at J2
  have e1 : J R β φ (fun p => (6 * (n:ℝ) ^ 2) * S R p) = 6 * n ^ 2 * Js := by
    unfold Js J; rw [← I_mul]; congr 1; ext p; ring
  rw [e1] at J1
  have en := energia h D.conm D.bij r0 r1.le b0
  have V1 : (1:ℝ) ≤ Fintype.card R.V := by exact_mod_cast Fintype.card_pos
  set c := (Fintype.card R.V : ℝ)
  have l0 := h.l0
  have lg : 0 ≤ Real.log (2 * √(β * (2 * d + 1)) + 3) := Real.log_nonneg (by linarith [Real.sqrt_nonneg (β * (2 * d + 1))])
  have Je : Js ≤ (l * c) * eps d β := by
    unfold eps; rw [← mul_div_assoc, le_div_iff₀ b0]
    have : l * (1 + 8 * (c * d) * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3)))
        ≤ l * c * (1 + 8 * d * (1 + Real.log (2 * √(β * (2 * d + 1)) + 3))) := by nlinarith
    linarith
  have s1 : 0 < 1 - r := by linarith
  have lc : 0 < l * c := mul_pos l0 (by linarith)
  have k1 := mul_le_mul_of_nonneg_left J2 (by linarith : 0 ≤ 2 * (1 - r))
  have k2 : (1 - r) * (c * l) ≤ Js * (6 * n ^ 2 + (1 - r) * n ^ 4) := by linarith
  have k3 := mul_le_mul_of_nonneg_right Je (by positivity : 0 ≤ 6 * (n:ℝ) ^ 2 + (1 - r) * n ^ 4)
  have k4 : (l * c) * (1 - r) ≤ (l * c) * (eps d β * (6 * n ^ 2 + (1 - r) * n ^ 4)) := by linarith
  have := le_of_mul_le_mul_left k4 lc
  linarith
end final
#print axioms no_hueco
/-! ## El cubo periodico, el limite β → ∞ y los criterios de un solo tamano -/
section cubo
theorem bij_cons (n : ℕ) [NeZero n] {R : Ret d} (h : ∀ i, Bijective (R.σ i)) : ∀ i, Bijective ((Ret.cons n R).σ i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Equiv.addRight (1 : ZMod n)).bijective.prodMap bijective_id
  · exact bijective_id.prodMap (h j)

/-- el cubo periodico de lado n cumple lo que se pide -/
theorem dos_cubo (n : ℕ) [NeZero n] : Dos (Cubo n) n 0 1 where
  lt := by decide
  conm := conm_cons n (conm_cons n (conm_cons n (fun i => i.elim0)))
  bij := bij_cons n (bij_cons n (bij_cons n (fun i => i.elim0)))
  pi := by
    have : ∀ k v, ((Cubo n).σ 0)^[k] v = (v.1 + (k : ZMod n), v.2) := by
      intro k v
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih]; change (v.1 + (k : ZMod n) + 1, v.2) = _; push_cast; rw [add_assoc]
    intro v; rw [this]; simp
  pj := by
    have : ∀ k v, ((Cubo n).σ 1)^[k] v = (v.1, v.2.1 + (k : ZMod n), v.2.2) := by
      intro k v
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih]; change (v.1, v.2.1 + (k : ZMod n) + 1, v.2.2) = _; push_cast; rw [add_assoc]
    intro v; rw [this]; simp
  ci := ⟨fun v => v.1, fun _ => rfl, fun j hj v => by fin_cases j <;> first | exact absurd rfl hj | rfl⟩
  cj := ⟨fun v => v.2.1, fun _ => rfl, fun j hj v => by fin_cases j <;> first | exact absurd rfl hj | rfl⟩

instance (n : ℕ) [NeZero n] : Nonempty (Cubo n).V := ⟨((0, 0, 0, ()) : ZMod n × ZMod n × ZMod n × Unit)⟩

/-- **Hueco de razon r** para la matriz de transferencia de SU(2) en el cubo de lado n: la misma frase que
prueba `Ym.brecha_SU2`, con r en lugar de 0.885. -/
def HuecoT (n : ℕ) [NeZero n] (β r : ℝ) : Prop :=
  ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
    ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧ (∀ x, ∫ y, T n β x y * φ y ∂(hm _) = l * φ x) ∧
    ∀ f : Conf n → ℝ, MeasureTheory.MemLp f 2 (hm _) → ∫ x, f x * φ x ∂(hm _) = 0 →
      ∫ x, (∫ y, T n β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (r * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _)

theorem HuecoT.hue {n : ℕ} [NeZero n] {β r : ℝ} (h : HuecoT n β r) : ∃ l φ, Hue (KK (Cubo n) β) r l φ := by
  obtain ⟨l, φ, l0, c, p, u, e, g⟩ := h
  exact ⟨l, φ, l0, c, p, u, e, fun f hf o => g f (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) o⟩

/-- **Cota explicita** en 3+1 dimensiones, todo n ≥ 1 y todo β > 0 -/
theorem cota_explicita (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    (1 - r) * (1 - n ^ 4 * eps 3 β) ≤ 6 * n ^ 2 * eps 3 β := by
  obtain ⟨l, φ, hh⟩ := h.hue
  exact no_hueco (dos_cubo n) hh r0 r1 b0

theorem eps_pos {β : ℝ} (b0 : 0 < β) : 0 < eps 3 β := by
  unfold eps
  have : 0 ≤ Real.log (2 * √(β * (2 * (3:ℕ) + 1)) + 3) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (β * (2 * (3:ℕ) + 1))])
  positivity

/-- ε(β) ≤ 200/√β para β ≥ 1 (el orden real es log β / β) -/
theorem eps_raiz {β : ℝ} (b1 : 1 ≤ β) : eps 3 β ≤ 200 / √β := by
  have b0 : 0 < β := by linarith
  have key : ∀ Q s L : ℝ, 1 ≤ s → Q ≤ 2.6458 * s → L ≤ 2 * Q + 2 → (1 + 24 * (1 + L)) * s ≤ 200 * (s * s) := by
    intro Q s L s1 e lg
    have h2 := mul_le_mul_of_nonneg_right (show L ≤ 5.2916 * s + 2 by linarith) (by linarith : 0 ≤ s)
    nlinarith
  have ss : √β * √β = β := Real.mul_self_sqrt b0.le
  have e : √(β * (2 * (3:ℕ) + 1)) ≤ 2.6458 * √β := by
    have h : β * (2 * ((3:ℕ):ℝ) + 1) = 7 * β := by push_cast; ring
    rw [h]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, pow_two (√β), ss]; nlinarith
  have lg := Real.log_le_sub_one_of_pos (by linarith [Real.sqrt_nonneg (β * (2 * (3:ℕ) + 1))] :
      0 < 2 * √(β * (2 * (3:ℕ) + 1)) + 3)
  have k := key _ _ _ (Real.one_le_sqrt.2 b1) e (lg.trans (le_of_eq (by ring)))
  rw [ss] at k
  unfold eps
  rw [div_le_div_iff₀ b0 (Real.sqrt_pos.2 b0)]
  refine le_trans (le_of_eq ?_) k
  norm_num

/-- **Teorema.** Para cada lado fijo n y cada razon r < 1 hay un β₀, dado por una formula, desde el cual NO hay
hueco de razon r. -/
theorem caja_fija (n : ℕ) [NeZero n] {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) {β : ℝ}
    (hβ : (400 * (6 * n ^ 2 + n ^ 4) / (1 - r)) ^ 2 ≤ β) : ¬ HuecoT n β r := by
  intro h
  have s : 0 < 1 - r := by linarith
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (NeZero.one_le : 1 ≤ n)
  have n2 : (1:ℝ) ≤ n ^ 2 := one_le_pow₀ n1
  have n4 : (1:ℝ) ≤ n ^ 4 := one_le_pow₀ n1
  set A := 400 * (6 * (n:ℝ) ^ 2 + n ^ 4) / (1 - r)
  have A1 : 1 ≤ A := by rw [le_div_iff₀ s]; linarith
  have b1 : 1 ≤ β := (one_le_pow₀ A1).trans hβ
  have sq : A ≤ √β := Real.le_sqrt_of_sq_le hβ
  have b0 : 0 < β := by linarith
  have c := cota_explicita n b0 r0 r1 h
  have e0 := eps_pos b0
  have e1 := eps_raiz b1
  have sp : 0 < √β := by linarith
  have e2 : eps 3 β * A ≤ 200 := by
    rw [le_div_iff₀ sp] at e1; exact (mul_le_mul_of_nonneg_left sq e0.le).trans e1
  have e3 : eps 3 β * (400 * (6 * n ^ 2 + n ^ 4)) ≤ 200 * (1 - r) := by
    have := mul_le_mul_of_nonneg_right e2 s.le
    rwa [mul_assoc, div_mul_cancel₀ _ s.ne'] at this
  have e4 : (1 - r) * (n ^ 4 * eps 3 β) ≤ n ^ 4 * eps 3 β :=
    mul_le_of_le_one_left (by positivity) (by linarith)
  nlinarith

/-- **Las dos caras.** En cada cubo de lado 4·2^k: hueco 0.885 hasta β = 1/5 (F21) y, desde un β₀(k), no. -/
theorem dos_caras (k : ℕ) [NeZero (4 * 2^k)] :
    (∀ β : ℝ, 0 < β → β ≤ 1/5 → HuecoT (4 * 2^k) β 0.885) ∧ ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ¬ HuecoT (4 * 2^k) β 0.885 :=
  ⟨fun _ h0 h1 => brecha_SU2 h0 h1 k, _, fun _ hβ => caja_fija (4 * 2^k) (by norm_num) (by norm_num) hβ⟩

/-! ### Un criterio que mira un solo tamano fijo falla a β grande -/
/-- **Teorema.** Con tiempos 2^(j+1) y 2^(j+2), un cubo de lado m y cualquier umbral e < 1, la desigualdad
Z(2^(j+1) × m³)² ≤ (1+e) Z(2^(j+2) × m³), que es la prueba de un solo tamano, es falsa desde algun β en adelante. -/
theorem criterio_falla (j m : ℕ) [NeZero m] {e : ℝ} (e1 : e < 1) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β →
      (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m) < Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 := by
  -- una razon r < 1 con e ≤ r^(2^j)
  set e' := max e 0
  have e0 : 0 ≤ e' := le_max_right _ _
  have e'1 : e' < 1 := max_lt e1 one_pos
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  set r := 1 - (1 - e') / 2^j
  have r1 : r < 1 := by have : 0 < (1 - e') / 2^j := div_pos (by linarith) J0; simp only [r]; linarith
  have r0 : 0 ≤ r := by
    have : (1 - e') / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
    simp only [r]; linarith
  have her : e ≤ r ^ (2^j) := by
    have b := one_add_mul_le_pow (a := -((1 - e') / 2^j)) (by
      have : (1 - e') / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
      linarith) (2^j)
    have : 1 + ((2^j : ℕ) : ℝ) * -((1 - e') / 2^j) = e' := by push_cast; field_simp; ring
    rw [this] at b
    exact (le_max_left e 0).trans (b.trans (le_of_eq (by simp only [r]; ring)))
  have sr0 := Real.sqrt_nonneg r
  have sr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  refine ⟨(400 * (6 * (m:ℝ) ^ 2 + (m:ℝ) ^ 4) / (1 - √r)) ^ 2, fun β hβ => ?_⟩
  · by_contra hn
    push_neg at hn
    have hw : Peso (wW β) := wb_peso esc_SU2 β
    have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
    have z1 : Z (wW β) (Toro (2^(j+1)) m m m) = tr (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1))) := by
      have := Z_cons' hw (Cubo m) (2^(j+1)) (dos_le j)
      rw [show comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)) = Kp (T m β) (2^(j+1)-1) by
        have := kp_add (K_cont hw (Cubo m)) (2^j-1) (2^j-1)
        rw [show 2^j - 1 + (2^j - 1) + 1 = 2^(j+1) - 1 by rw [pow_succ]; omega] at this; exact this]
      exact this
    have z2 : Z (wW β) (Toro (2^(j+2)) m m m) = tr (comp (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)))
        (comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)))) := by
      have := Z_cons' hw (Cubo m) (2^(j+2)) (dos_le (j+1))
      rw [show comp (Kp (T m β) (2^j-1)) (Kp (T m β) (2^j-1)) = Kp (T m β) (2^(j+1)-1) by
        have := kp_add (K_cont hw (Cubo m)) (2^j-1) (2^j-1)
        rw [show 2^j - 1 + (2^j - 1) + 1 = 2^(j+1) - 1 by rw [pow_succ]; omega] at this; exact this,
        show comp (Kp (T m β) (2^(j+1)-1)) (Kp (T m β) (2^(j+1)-1)) = Kp (T m β) (2^(j+2)-1) by
        have h2 : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
        have := kp_add (K_cont hw (Cubo m)) (2^(j+1)-1) (2^(j+1)-1)
        rw [show 2^(j+1) - 1 + (2^(j+1) - 1) + 1 = 2^(j+2) - 1 by rw [pow_succ 2 (j+1)]; omega] at this; exact this]
      exact this
    rw [z1, z2] at hn
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := hueco (K_cont hw (Cubo m)) (K_sim hw _) (K_pos hw _) j r0 her hn
    refine caja_fija m sr0 sr1 hβ ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have a := a_L2 (K_cont hw (Cubo m)) hφ n1 hs f hf o
    rw [mul_pow, Real.sq_sqrt r0]; exact a
end cubo
#print axioms cota_explicita
#print axioms caja_fija
#print axioms dos_caras
#print axioms criterio_falla
end Y22
