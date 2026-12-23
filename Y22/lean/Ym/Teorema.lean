import Ym.Final
import Ym.SU2
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
/-! Enunciado final para SU(2), con toda funcion de L^2, y la lectura explicita de cada definicion. -/
open Function MeasureTheory
open scoped InnerProductSpace
namespace Ym
section L2
variable {X : Type} [GC X] {K : X → X → ℝ}

noncomputable abbrev eL (X : Type) [GC X] : C(X, ℝ) →L[ℝ] Lp ℝ 2 (hm X) := ContinuousMap.toLp (E := ℝ) 2 (hm X) ℝ

theorem eL_ae (g : C(X, ℝ)) : eL X g =ᵐ[hm X] g := ContinuousMap.coeFn_toLp (hm X) g

theorem in_eL (g : C(X, ℝ)) (F : Lp ℝ 2 (hm X)) : ⟪eL X g, F⟫_ℝ = I (fun y => g y * F y) := by
  rw [L2.inner_def]; unfold I
  refine integral_congr_ae ?_
  filter_upwards [eL_ae g] with y hy
  rw [hy]; simp [mul_comm]

theorem nr_eL (F : Lp ℝ 2 (hm X)) : ‖F‖ ^ 2 = nr F := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; unfold nr I
  congr 1; ext y; simp [pow_two]

/-- el operador integral, de L^2 a C(X) -/
noncomputable def aC (hK : Nu K) : Lp ℝ 2 (hm X) →L[ℝ] C(X, ℝ) :=
  let KC : C(X, C(X, ℝ)) := ContinuousMap.curry ⟨fun p : X × X => K p.1 p.2, hK⟩
  LinearMap.mkContinuous
    { toFun := fun F => ⟨fun x => ⟪eL X (KC x), F⟫_ℝ, by fun_prop⟩
      map_add' := fun F G => by ext x; exact inner_add_right (𝕜 := ℝ) (eL X (KC x)) F G
      map_smul' := fun c F => by ext x; exact real_inner_smul_right (eL X (KC x)) F c }
    (‖eL X‖ * ‖KC‖) (fun F => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 (fun x => ?_)
      refine (norm_inner_le_norm (𝕜 := ℝ) (eL X (KC x)) F).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg F))
      exact ((eL X).le_opNorm _).trans (mul_le_mul_of_nonneg_left (KC.norm_coe_le_norm x) (norm_nonneg _)))

theorem aC_eq (hK : Nu K) (F : Lp ℝ 2 (hm X)) (x : X) : aC hK F x = op K F x :=
  in_eL (ContinuousMap.curry ⟨fun p : X × X => K p.1 p.2, hK⟩ x) F

theorem op_ae {f g : X → ℝ} (h : f =ᵐ[hm X] g) : op K f = op K g := by
  ext x; unfold op I; refine integral_congr_ae ?_
  filter_upwards [h] with y hy; rw [hy]

/-- de funciones continuas a toda funcion de L^2 -/
theorem a_L2 (hK : Nu K) {φ : X → ℝ} (hφ : Continuous φ) (n1 : nr φ = 1) {c : ℝ}
    (h : ∀ f : X → ℝ, Continuous f → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ c * nr f) :
    ∀ f : X → ℝ, MemLp f 2 (hm X) → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ c * nr f := by
  let p : C(X, ℝ) := ⟨φ, hφ⟩
  let Q : Lp ℝ 2 (hm X) → Lp ℝ 2 (hm X) := fun F => F - ⟪eL X p, F⟫_ℝ • eL X p
  have hQ : Continuous Q := by fun_prop
  have key : ∀ F, nr (aC hK (Q F)) ≤ c * ‖Q F‖ ^ 2 := by
    have cl : IsClosed {F | nr (aC hK (Q F)) ≤ c * ‖Q F‖ ^ 2} :=
      isClosed_le (nr_continua.comp ((aC hK).continuous.comp hQ)) (by fun_prop)
    have dn : DenseRange (eL X) := ContinuousMap.toLp_denseRange (E := ℝ) (hm X) ℝ (by norm_num)
    intro F
    refine dn.induction_on (p := fun F => nr (aC hK (Q F)) ≤ c * ‖Q F‖ ^ 2) F cl (fun g => ?_)
    let a := I (fun x => φ x * g x)
    let q : C(X, ℝ) := g - a • p
    have e : Q (eL X g) = eL X q := by
      have : ⟪eL X p, eL X g⟫_ℝ = a := by
        rw [in_eL]; unfold a I; refine integral_congr_ae ?_
        filter_upwards [eL_ae g] with y hy; rw [hy]; rfl
      simp only [Q, q, this, map_sub, map_smul]
    have o : I (fun x => q x * φ x) = 0 := by
      have : (fun x => q x * φ x) = fun x => φ x * g x - a * φ x ^ 2 := by
        ext x; change (g x - a * φ x) * φ x = _; ring
      rw [this, I_sub (hφ.mul g.continuous) ((hφ.pow 2).const_mul a), I_mul]
      have : I (fun x => φ x ^ 2) = 1 := n1
      rw [this, mul_one]; exact sub_self a
    have e1 : nr (aC hK (Q (eL X g))) = nr (op K q) := by
      have : (aC hK (Q (eL X g)) : X → ℝ) = op K q := by
        rw [e, ← op_ae (K := K) (eL_ae q)]; ext x; exact aC_eq hK _ x
      rw [this]
    have e2 : ‖Q (eL X g)‖ ^ 2 = nr q := by
      rw [e, nr_eL]; unfold nr I; refine integral_congr_ae ?_
      filter_upwards [eL_ae q] with y hy; rw [hy]
    change nr (aC hK (Q (eL X g))) ≤ c * ‖Q (eL X g)‖ ^ 2
    rw [e1, e2]; exact h q q.continuous o
  intro f hf o
  have ae := hf.coeFn_toLp
  have e : Q (hf.toLp f) = hf.toLp f := by
    have : ⟪eL X p, hf.toLp f⟫_ℝ = 0 := by
      rw [in_eL, ← o]; unfold I; refine integral_congr_ae ?_
      filter_upwards [ae] with y hy; rw [hy]; exact mul_comm _ _
    simp only [Q, this, zero_smul, sub_zero]
  have k := key (hf.toLp f)
  have e1 : (aC hK (hf.toLp f) : X → ℝ) = op K f := by
    rw [← op_ae (K := K) ae]; ext x; exact aC_eq hK _ x
  have e2 : nr (hf.toLp f) = nr f := by
    unfold nr I; refine integral_congr_ae ?_
    filter_upwards [ae] with y hy; rw [hy]
  rw [e, nr_eL, e1, e2] at k; exact k
end L2

/-! ### La red cubica periodica, a la vista -/
/-- cubo periodico de lado n: sitios (a,b,c) en (Z/n)^3; el `Unit` final no cuenta -/
def Cubo (n : ℕ) [NeZero n] : Ret 3 := Ret.cons n (Ret.cons n (Ret.cons n T0))
/-- peso de Wilson de SU(2): w(U) = exp(β · ½ Re tr U) -/
noncomputable def wW (β : ℝ) (U : SU2) : ℝ := Real.exp (β * ((1/2) * (Matrix.trace U.m).re))
/-- configuraciones: un elemento de SU(2) por direccion y sitio -/
abbrev Conf (n : ℕ) [NeZero n] : Type := (Cubo n).C SU2
/-- **matriz de transferencia** T(x,y) = √M(x) · ∫ ∏_enlaces w(g_v y_i(v) g_{v+i}^{-1} x_i(v)^{-1}) dg · √M(y) -/
noncomputable def T (n : ℕ) [NeZero n] (β : ℝ) (x y : Conf n) : ℝ := K (wW β) (Cubo n) x y

section lectura
variable (n : ℕ) [NeZero n]
example : Conf n = (Fin 3 → ZMod n × ZMod n × ZMod n × Unit → SU2) := rfl
example (a b c : ZMod n) : (Cubo n).σ 0 (a, b, c, ()) = (a+1, b, c, ()) := rfl
example (a b c : ZMod n) : (Cubo n).σ 1 (a, b, c, ()) = (a, b+1, c, ()) := rfl
example (a b c : ZMod n) : (Cubo n).σ 2 (a, b, c, ()) = (a, b, c+1, ()) := rfl
example (β : ℝ) (x : Conf n) : M (wW β) (Cubo n) x = ∏ v, ∏ i, ∏ j, if i < j then
    wW β (x i v * x j ((Cubo n).σ i v) * (x i ((Cubo n).σ j v))⁻¹ * (x j v)⁻¹) else 1 := rfl
example (β : ℝ) (x y : Conf n) : T n β x y = √(M (wW β) (Cubo n) x)
    * (∫ g : (Cubo n).V → SU2, ∏ v, ∏ i, wW β (g v * y i v * (g ((Cubo n).σ i v))⁻¹ * (x i v)⁻¹) ∂(hm _))
    * √(M (wW β) (Cubo n) y) := rfl
/-- la medida es la de Haar de masa 1 en cada enlace -/
example : hm (Conf n) = Measure.pi (fun _ => Measure.pi (fun _ => hm SU2)) := by
  have h : (fun _ : Fin 3 => Measure.pi (fun _ : (Cubo n).V => hm SU2)) = fun _ => hm ((Cubo n).V → SU2) := by
    funext _; exact hm_pi
  rw [h]; exact hm_pi.symm
end lectura

/-- **Teorema.** Red de Wilson SU(2) en 3+1 dimensiones, 0 < β ≤ 1/5, cubo espacial periodico de lado 4·2^k.
La matriz de transferencia tiene un autovector continuo y positivo φ, con autovalor l > 0, y sobre toda
funcion de L² ortogonal a φ su norma es a lo mas (0.885 l). La constante no depende de k. -/
theorem brecha_SU2 {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧
      ∫ x, φ x ^ 2 ∂(hm _) = 1 ∧
      (∀ x, ∫ y, T (4 * 2^k) β x y * φ y ∂(hm _) = l * φ x) ∧
      ∀ f : Conf (4 * 2^k) → ℝ, MemLp f 2 (hm _) → ∫ x, f x * φ x ∂(hm _) = 0 →
        ∫ x, (∫ y, T (4 * 2^k) β x y * f y ∂(hm _)) ^ 2 ∂(hm _) ≤ (0.885 * l) ^ 2 * ∫ x, f x ^ 2 ∂(hm _) := by
  have aux : ∀ (n : ℕ) [NeZero n], n = 2^(k+1+1) →
      ∃ (l : ℝ) (φ : Conf n → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T n β) φ x = l * φ x) ∧
      ∀ f : Conf n → ℝ, MemLp f 2 (hm _) → I (fun x => f x * φ x) = 0 →
        nr (op (T n β) f) ≤ (0.885 * l) ^ 2 * nr f := by
    intro n hn e
    subst e
    obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_gen esc_SU2 h0.le h1 k
    refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun f hf o => ?_⟩
    have := a_L2 (K_cont (wb_peso esc_SU2 β) _) hφ n1 hs f hf o
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (nr_nn f))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg l)
  exact aux _ (by rw [pow_succ, pow_succ]; ring)

/-- **T es la de la red**: la funcion de particion del toro n × m³ con el peso de Wilson es Tr T^n (n ≥ 2) -/
theorem particion_es_traza (β : ℝ) (n m : ℕ) [NeZero n] [NeZero m] (h : 2 ≤ n) :
    Z (wW β) (Toro n m m m) = tr (Kp (T m β) (n - 1)) :=
  Z_cons' (wb_peso esc_SU2 β) (Cubo m) n h
/-- Kp T j es la potencia j+1: se obtiene componiendo -/
example (β : ℝ) (m : ℕ) [NeZero m] (j : ℕ) (x y : Conf m) :
    Kp (T m β) (j+1) x y = ∫ z, T m β x z * Kp (T m β) j z y ∂(hm _) := rfl
/-- T es estrictamente positiva -/
theorem T_pos (β : ℝ) (m : ℕ) [NeZero m] (x y : Conf m) : 0 < T m β x y := K_pos (wb_peso esc_SU2 β) _ x y

#print axioms brecha_SU2
#print axioms particion_es_traza
end Ym
