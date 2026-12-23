import Y22.Cierre
open MeasureTheory Function Ym
namespace Y22
namespace Alt
variable {d : ℕ}
set_option maxHeartbeats 1000000
/- ok11: control sin cambio -/
section ok11
variable {β : ℝ} (hb : 0 < β) (x y : ℝ)
include hb
theorem ok11_k11 : ∫ t, de β x t * de β y t * (ph β x t * ph β y t) ∂g1 = (x * y + 1/β) * Real.exp (β * x * y) := by
  have sb : √β ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have i0 := g1_int (√β * (x + y)) 0
  have i1 := g1_int (√β * (x + y)) 1
  have i2 := g1_int (√β * (x + y)) 2
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have e : (fun t => de β x t * de β y t * (ph β x t * ph β y t)) = fun t => Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) *
      ((1/β) * (t ^ 2 * Real.exp ((√β * (x + y)) * t)) + (-(x+y)/√β) * (t * Real.exp ((√β * (x + y)) * t))
        + (x * y) * Real.exp ((√β * (x + y)) * t)) := by
    ext t; rw [ph_ph hb]; unfold de
    have : (1/β) = (1/√β) * (1/√β) := by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hb.le]
    rw [this]; ring
  have j2 := i2.const_mul (1/β); have j1 := i1.const_mul (-(x+y)/√β); have j0 := i0.const_mul (x * y)
  have s1 := integral_add (j2.add j1) j0
  have s2 := integral_add j2 j1
  simp only [Pi.add_apply] at s1
  rw [e, integral_const_mul, s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2,
    ← cua hb x y]
  have q : (√β * (x+y))^2 = β * (x+y)^2 := by rw [mul_pow, Real.sq_sqrt hb.le]
  have q2 : (-(x+y)/√β) * (√β * (x+y) * Real.exp ((√β * (x + y)) ^ 2 / 2)) = -(x+y)^2 * Real.exp ((√β * (x + y)) ^ 2 / 2) := by
    field_simp
  rw [q2, q]; field_simp; ring
end ok11
/- ok12: control sin cambio -/
section ok12
variable {X : Type} [GC X]
theorem ok12_LL_cota {β : ℝ} (hb : 0 < β) (l : List (X → SU2)) (z : X × X) : ∀ A B,
    |LL β l true A true B z - sU (A * XL l z.2) * sU (B * XL l z.1)| ≤ Cn β l.length := by
  induction l with
  | nil => intro A B; simp [LL, e0, XL, Cn]
  | cons p l ih =>
    intro A B
    have e1 : LL β (p :: l) true A true B z = LL β l true (A * p z.2) true (B * p z.1) z
        + (1/β) * ∑ a, LL β l true (A * qq (some a)) true (B * qq (some a)) z := by
      rw [LL_tt]
      have h1 := LL_l1 β l z (p z.2) A 1 (B * p z.1)
      simp only [mul_one] at h1
      rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have h2 := LL_l2 β l z (p z.1) (A * qq (some a)) B 1
      simp only [mul_one] at h2
      rw [← h2, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => by simp only [cx]; ring)
    have e2 : ∑ a, sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)
        = sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹) := by
      rw [sU_pd]; exact Finset.sum_congr rfl (fun a _ => by rw [s_exp', s_exp'])
    have e3 := esc_SU2.abs ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)
    have e4 : LL β (p :: l) true A true B z - sU (A * XL (p :: l) z.2) * sU (B * XL (p :: l) z.1)
        = (LL β l true (A * p z.2) true (B * p z.1) z - sU (A * p z.2 * XL l z.2) * sU (B * p z.1 * XL l z.1))
          + (1/β) * (∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)) + sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)) := by
      rw [e1, ← e2, ← Finset.sum_add_distrib, XL_cons, XL_cons, mul_assoc A, mul_assoc B]
      simp only [sub_add_cancel]; ring
    rw [e4]
    have s1 : |∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1))| ≤ 4 * Cn β l.length := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun a _ => ih (A * qq (some a)) (B * qq (some a)))).trans ?_)
      simp
    have b0 : 0 < 1/β := by positivity
    calc _ ≤ Cn β l.length + (1/β) * (4 * Cn β l.length + 1) := by
          refine (abs_add_le _ _).trans (add_le_add (ih _ _) ?_)
          rw [abs_mul, abs_of_pos b0]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add s1 e3)) b0.le
      _ = Cn β (p :: l).length := by simp only [Cn, List.length_cons, pow_succ]; ring

end ok12
/- ok13: control sin cambio -/
section ok13
variable {X : Type} [GC X]
theorem ok13_una_linea {β : ℝ} (hb : 0 < β) {N : X × X → ℝ} (cN : Continuous N) (N0 : ∀ z, 0 ≤ N z)
    (hN : ∀ F : X → ℝ, Continuous F → 0 ≤ I (fun z : X × X => F z.1 * F z.2 * N z))
    {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) {ψ : X → ℝ} (cψ : Continuous ψ) (ψ0 : ∀ x, 0 ≤ ψ x) :
    I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2)
      ≤ Cn β l.length * I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by
  have cX : Continuous (XL l) := by
    clear hN
    induction l with
    | nil => exact continuous_const
    | cons p l ih =>
      have e : XL (p :: l) = fun x => p x * XL l x := funext (XL_cons p l)
      rw [e]; exact (hl p (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))
  have cW := WL_cont β hl
  have csx := s_cont cX
  have k := lista hb cN hN l hl (κ := Bool) (fun k x => if k then - ψ x else ψ x * sU (XL l x)) id (fun _ _ => 1)
    (fun k => by cases k <;> simp <;> fun_prop) (fun _ => continuous_const)
  have cM : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by fun_prop
  have cL := LL_cont β hl true true (A := fun _ => 1) (B := fun _ => 1) continuous_const continuous_const
  rw [← I_mul]
  have s1 : Continuous (fun z : X × X => sU (XL l z.1)) := csx.comp continuous_fst
  have s2 : Continuous (fun z : X × X => sU (XL l z.2)) := csx.comp continuous_snd
  have cD : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) :=
    cM.mul ((s1.sub s2).pow 2)
  have e : (fun z : X × X => ∑ k : Bool, ∑ k' : Bool, (if k then - ψ z.1 else ψ z.1 * sU (XL l z.1)) *
      (if k' then - ψ z.2 else ψ z.2 * sU (XL l z.2)) * (N z * WL β l z) * LL β l (id k) 1 (id k') 1 z)
      = fun z => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z) := by
    ext z; simp only [Fintype.sum_bool, id, if_true, Bool.false_eq_true, if_false, LL_ff, LL_ft, LL_tf, one_mul]; ring
  rw [e] at k
  have m : I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z))
      ≤ I (fun z : X × X => Cn β l.length * (ψ z.1 * ψ z.2 * (N z * WL β l z))
          - ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) := by
    refine I_mono (cM.mul ((((s1.mul s2).sub (s1.pow 2)).sub (s2.pow 2)).add cL)) ((cM.const_mul _).sub cD) (fun z => ?_)
    have h1 := (abs_le.1 (LL_cota hb l z 1 1)).2
    simp only [one_mul] at h1
    have h2 : 0 ≤ ψ z.1 * ψ z.2 * (N z * WL β l z) := mul_nonneg (mul_nonneg (ψ0 _) (ψ0 _)) (mul_nonneg (N0 z) (WL_pos β l z).le)
    nlinarith
  rw [I_sub (cM.const_mul _) cD] at m
  linarith
end ok13
/- ok14: control sin cambio -/
section ok14
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem ok14_linea_J [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (h : Hue (KK R β) r l φ) (b0 : 0 < β) (v : R.V) :
    J R β φ (fun p => (sU (P R p.1 i v n) - sU (P R p.2 i v n)) ^ 2) ≤ Cn β n * l := by
  have hw := wb_peso esc_SU2 β
  let ψ : R.C SU2 → ℝ := fun x => √(M (wb sU β) R x) * φ x
  have cψ : Continuous ψ := (Real.continuous_sqrt.comp (M_cont hw R)).mul h.cont
  have ce := fun t => eta_cont (R := R) (β := β) (n := n) i v t
  have cN : Continuous (NN R β i v n) := Real.continuous_exp.comp (continuous_finset_sum _ (fun t _ =>
    ((ce t).comp continuous_fst).mul ((ce t).comp continuous_snd)))
  have k := una_linea b0 cN (fun z => (Real.exp_pos _).le) (fun F hF => exp_pd _ ce hF) (lin_cont (n := n) i v) cψ
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (h.pos x).le)
  rw [lin_len] at k
  simp only [lin_XL, ← W_parte b0 hc v] at k
  have e : ∀ F : R.C SU2 × R.C SU2 → ℝ, J R β φ F = I (fun z : R.C SU2 × R.C SU2 => ψ z.1 * ψ z.2 * W (wb sU β) R z.1 z.2 * F z) := by
    intro F; unfold J D; congr 1; ext z; simp only [ψ]; ring
  have u := J_uno h hR
  rw [e] at u; simp only [mul_one] at u
  rw [e, ← u]; exact k

end ok14
/- ok15: control sin cambio -/
section ok15
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem ok15_no_hueco_lineal [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (pi : ∀ v, (R.σ i)^[n] v = v) (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) (v : R.V)
    (tam : 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1) := by
  let f : R.C SU2 → ℝ := fun x => sU (P R x i v n)
  have cf : Continuous f := s_cont (P_cont R i v n)
  have inv : ∀ g x, f (act R g x) = f x := by
    intro g x; change sU (P R (act R g x) i v n) = sU (P R x i v n)
    rw [P_act, pi, esc_SU2.cyc]; congr 1; group
  have med : I (fun x => f x * φ x ^ 2) = 0 := by
    refine impar h r0 r1 (cz R i c (c v)) (KK_cz hc _) (fun x => ?_)
    change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hc, s_q1]
  have tamJ : l * (1/4) ≤ J R β φ (fun p => f p.1 ^ 2) := by
    have := J_K h hR (a := fun x => f x ^ 2) (b := fun _ => 1) (cf.pow 2) continuous_const (fun _ _ => rfl)
    simp only [mul_one, one_mul] at this
    rw [this]
    have e : (fun x => f x ^ 2 * φ x * op (KK R β) (fun y => φ y) x) = fun x => l * (f x ^ 2 * φ x ^ 2) := by
      ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
    rw [e, I_mul]; exact mul_le_mul_of_nonneg_left tam h.l0.le
  have a := (mul_le_mul_of_nonneg_left tamJ (by linarith : 0 ≤ 2 * (1 - r))).trans
    ((dirichlet h hR r0 cf inv med).trans (linea_J hc hR h b0 v))
  have l0 := h.l0
  refine le_of_mul_le_mul_left ?_ l0
  unfold Cn at a; linarith

end ok15
/- ok16: control sin cambio -/
section ok16
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem ok16_de_pot (b0 : 0 < β) (r0 : 0 ≤ r) (h : 1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1)) : 1 - r ≤ 4 * n / β := by
  by_cases c : 4 * (n:ℝ) / β < 1
  · have u0 : 0 ≤ 4 * (n:ℝ) / β := by positivity
    have a1 : (1 + 4/β) ^ n ≤ Real.exp (4 * n / β) := by
      have := Real.add_one_le_exp (4/β)
      calc (1 + 4/β) ^ n ≤ Real.exp (4/β) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have a2 := Real.abs_exp_sub_one_sub_id_le (x := 4 * n / β) (by rw [abs_of_nonneg u0]; exact c.le)
    have a3 := (abs_le.1 a2).2
    nlinarith
  · push_neg at c; linarith
end ok16
/- ok17: control sin cambio -/
section ok17
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V]
theorem ok17_posi_impar {κ : P → (V → G) → P → ℝ} (h : Ari κ) (g : Gr (hat κ)) (v : V) (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ}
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

end ok17
/- ok18: control sin cambio -/
section ok18
variable {R' : Ret d} {β r l : ℝ}
theorem ok18_lazo_impar (b0 : 0 ≤ β) (m : ℕ) (hR : Conm (Ret.cons (m+m+1) R')) {φ : (Ret.cons (m+m+1) R').C SU2 → ℝ}
    (h : Hue (KK (Ret.cons (m+m+1) R') β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (v : R'.V) :
    1/4 ≤ I (fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 * φ x ^ 2) := by
  have hw := wb_peso esc_SU2 β
  have cs : Continuous (fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2) :=
    (s_cont (P_cont _ _ _ _)).pow 2
  have hφ := h.cont
  have key := h.limite (K_cont hw _) (K_sim hw _) r0 r1
    (A := fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 - 1/4)
    (cs.sub continuous_const)
    (fun x => by
      have a := abs_le.1 (esc_SU2.abs (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)))
      rw [abs_le]; constructor <;> nlinarith)
    (fun k => by
      have c := pw_cadp (R' := R') (n := m+m+1) b0 hR k
      have cc : CadP R' (m+m+1) (fun x => pw (KK (Ret.cons (m+m+1) R') β) k x ^ 2) := by
        have := cadp_mul c c; simp only [← pow_two] at this; exact this
      exact cadp_pos m ((pw_cont (K_cont hw _) k).pow 2) cc v (F := fun u => sU u ^ 2 - 1/4)
        (((s_cont continuous_id).pow 2).sub continuous_const) zeta
        (fun a => ((xi_cont a.1).mul (xi_cont a.2)).sub continuous_const) zeta_pd)
  have e : (fun x => (sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 - 1/4) * φ x ^ 2)
      = fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 * φ x ^ 2 - (1/4) * φ x ^ 2 := by
    ext x; ring
  rw [e, I_sub (cs.mul (hφ.pow 2)) ((hφ.pow 2).const_mul _), I_mul] at key
  have : I (fun x => φ x ^ 2) = 1 := h.uno
  rw [this] at key; linarith

end ok18
/- ok19: control sin cambio -/
section ok19
variable {R' : Ret d} {β r l : ℝ}
theorem ok19_lineal_impar (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+1) β r) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ (m+m+1) - 1) := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+1)
  let w0 : (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0)).V := ((0, 0, ()) : ZMod (m+m+1) × ZMod (m+m+1) × Unit)
  exact no_hueco_lineal (R := Ret.cons (m+m+1) (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0))) coord0 D.conm gira0n hh r0 r1 b0
    ((0 : ZMod (m+m+1)), w0) (lazo_impar b0.le m D.conm hh r0 r1 w0)

end ok19
/- ok20: control sin cambio -/
section ok20

theorem ok20_criterio_lineal (j m : ℕ) [NeZero m] {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m)) :
    (1 - e) / 2^(j+1) ≤ 4 * m / β := by
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have q1 : (1 - e) / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
  have q0 : 0 < (1 - e) / 2^j := div_pos (by linarith) J0
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - (1 - e) / 2^j := ⟨_, rfl⟩
  have r1 : r < 1 := by linarith
  have r0 : 0 ≤ r := by linarith
  have her : e ≤ r ^ (2^j) := by
    have b := one_add_mul_le_pow (a := -((1 - e) / 2^j)) (by linarith) (2^j)
    have : 1 + ((2^j : ℕ) : ℝ) * -((1 - e) / 2^j) = e := by push_cast; field_simp; ring
    rw [this] at b
    exact b.trans (le_of_eq (by rw [hr]; ring))
  have sr0 := Real.sqrt_nonneg r
  have sr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := cota_lineal m b0 sr0 sr1 (pasa_hueco j m r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

end ok20
/- ok21: control sin cambio -/
section ok21

theorem ok21_lado_lineal (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    (1 - r) * β / 4 ≤ n := by
  have a := cota_lineal n b0 r0 r1 h
  rw [le_div_iff₀ b0] at a; linarith

end ok21
/- m15: ruido: 1/β -> 1/(2β) -/
section m15
variable {β : ℝ} (hb : 0 < β) (x y : ℝ)
include hb
theorem m15_k11 : ∫ t, de β x t * de β y t * (ph β x t * ph β y t) ∂g1 = (x * y + 1/(2*β)) * Real.exp (β * x * y) := by
  have sb : √β ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have i0 := g1_int (√β * (x + y)) 0
  have i1 := g1_int (√β * (x + y)) 1
  have i2 := g1_int (√β * (x + y)) 2
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have e : (fun t => de β x t * de β y t * (ph β x t * ph β y t)) = fun t => Real.exp (-(β * (x ^ 2 + y ^ 2) / 2)) *
      ((1/β) * (t ^ 2 * Real.exp ((√β * (x + y)) * t)) + (-(x+y)/√β) * (t * Real.exp ((√β * (x + y)) * t))
        + (x * y) * Real.exp ((√β * (x + y)) * t)) := by
    ext t; rw [ph_ph hb]; unfold de
    have : (1/β) = (1/√β) * (1/√β) := by rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hb.le]
    rw [this]; ring
  have j2 := i2.const_mul (1/β); have j1 := i1.const_mul (-(x+y)/√β); have j0 := i0.const_mul (x * y)
  have s1 := integral_add (j2.add j1) j0
  have s2 := integral_add j2 j1
  simp only [Pi.add_apply] at s1
  rw [e, integral_const_mul, s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, m0, m1, m2,
    ← cua hb x y]
  have q : (√β * (x+y))^2 = β * (x+y)^2 := by rw [mul_pow, Real.sq_sqrt hb.le]
  have q2 : (-(x+y)/√β) * (√β * (x+y) * Real.exp ((√β * (x + y)) ^ 2 / 2)) = -(x+y)^2 * Real.exp ((√β * (x + y)) ^ 2 / 2) := by
    field_simp
  rw [q2, q]; field_simp; ring
end m15
/- m16: cota de P: 1/4 -> 1/8 -/
section m16
variable {X : Type} [GC X]
theorem m16_LL_cota {β : ℝ} (hb : 0 < β) (l : List (X → SU2)) (z : X × X) : ∀ A B,
    |LL β l true A true B z - sU (A * XL l z.2) * sU (B * XL l z.1)| ≤ Cn β l.length / 2 := by
  induction l with
  | nil => intro A B; simp [LL, e0, XL, Cn]
  | cons p l ih =>
    intro A B
    have e1 : LL β (p :: l) true A true B z = LL β l true (A * p z.2) true (B * p z.1) z
        + (1/β) * ∑ a, LL β l true (A * qq (some a)) true (B * qq (some a)) z := by
      rw [LL_tt]
      have h1 := LL_l1 β l z (p z.2) A 1 (B * p z.1)
      simp only [mul_one] at h1
      rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have h2 := LL_l2 β l z (p z.1) (A * qq (some a)) B 1
      simp only [mul_one] at h2
      rw [← h2, Finset.mul_sum]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      exact Finset.sum_congr rfl (fun b _ => by simp only [cx]; ring)
    have e2 : ∑ a, sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)
        = sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹) := by
      rw [sU_pd]; exact Finset.sum_congr rfl (fun a _ => by rw [s_exp', s_exp'])
    have e3 := esc_SU2.abs ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)
    have e4 : LL β (p :: l) true A true B z - sU (A * XL (p :: l) z.2) * sU (B * XL (p :: l) z.1)
        = (LL β l true (A * p z.2) true (B * p z.1) z - sU (A * p z.2 * XL l z.2) * sU (B * p z.1 * XL l z.1))
          + (1/β) * (∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1)) + sU ((XL l z.1 * B)⁻¹ * ((XL l z.2 * A)⁻¹)⁻¹)) := by
      rw [e1, ← e2, ← Finset.sum_add_distrib, XL_cons, XL_cons, mul_assoc A, mul_assoc B]
      simp only [sub_add_cancel]; ring
    rw [e4]
    have s1 : |∑ a, (LL β l true (A * qq (some a)) true (B * qq (some a)) z
              - sU (A * qq (some a) * XL l z.2) * sU (B * qq (some a) * XL l z.1))| ≤ 4 * Cn β l.length := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun a _ => ih (A * qq (some a)) (B * qq (some a)))).trans ?_)
      simp
    have b0 : 0 < 1/β := by positivity
    calc _ ≤ Cn β l.length + (1/β) * (4 * Cn β l.length + 1) := by
          refine (abs_add_le _ _).trans (add_le_add (ih _ _) ?_)
          rw [abs_mul, abs_of_pos b0]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add s1 e3)) b0.le
      _ = Cn β (p :: l).length := by simp only [Cn, List.length_cons, pow_succ]; ring

end m16
/- m17: nucleo: P -> P/2 -/
section m17
variable {X : Type} [GC X]
theorem m17_una_linea {β : ℝ} (hb : 0 < β) {N : X × X → ℝ} (cN : Continuous N) (N0 : ∀ z, 0 ≤ N z)
    (hN : ∀ F : X → ℝ, Continuous F → 0 ≤ I (fun z : X × X => F z.1 * F z.2 * N z))
    {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) {ψ : X → ℝ} (cψ : Continuous ψ) (ψ0 : ∀ x, 0 ≤ ψ x) :
    I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2)
      ≤ Cn β l.length / 2 * I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by
  have cX : Continuous (XL l) := by
    clear hN
    induction l with
    | nil => exact continuous_const
    | cons p l ih =>
      have e : XL (p :: l) = fun x => p x * XL l x := funext (XL_cons p l)
      rw [e]; exact (hl p (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))
  have cW := WL_cont β hl
  have csx := s_cont cX
  have k := lista hb cN hN l hl (κ := Bool) (fun k x => if k then - ψ x else ψ x * sU (XL l x)) id (fun _ _ => 1)
    (fun k => by cases k <;> simp <;> fun_prop) (fun _ => continuous_const)
  have cM : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by fun_prop
  have cL := LL_cont β hl true true (A := fun _ => 1) (B := fun _ => 1) continuous_const continuous_const
  rw [← I_mul]
  have s1 : Continuous (fun z : X × X => sU (XL l z.1)) := csx.comp continuous_fst
  have s2 : Continuous (fun z : X × X => sU (XL l z.2)) := csx.comp continuous_snd
  have cD : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) :=
    cM.mul ((s1.sub s2).pow 2)
  have e : (fun z : X × X => ∑ k : Bool, ∑ k' : Bool, (if k then - ψ z.1 else ψ z.1 * sU (XL l z.1)) *
      (if k' then - ψ z.2 else ψ z.2 * sU (XL l z.2)) * (N z * WL β l z) * LL β l (id k) 1 (id k') 1 z)
      = fun z => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z) := by
    ext z; simp only [Fintype.sum_bool, id, if_true, Bool.false_eq_true, if_false, LL_ff, LL_ft, LL_tf, one_mul]; ring
  rw [e] at k
  have m : I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z))
      ≤ I (fun z : X × X => Cn β l.length * (ψ z.1 * ψ z.2 * (N z * WL β l z))
          - ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) := by
    refine I_mono (cM.mul ((((s1.mul s2).sub (s1.pow 2)).sub (s2.pow 2)).add cL)) ((cM.const_mul _).sub cD) (fun z => ?_)
    have h1 := (abs_le.1 (LL_cota hb l z 1 1)).2
    simp only [one_mul] at h1
    have h2 : 0 ≤ ψ z.1 * ψ z.2 * (N z * WL β l z) := mul_nonneg (mul_nonneg (ψ0 _) (ψ0 _)) (mul_nonneg (N0 z) (WL_pos β l z).le)
    nlinarith
  rw [I_sub (cM.const_mul _) cD] at m
  linarith
end m17
/- m18: los demas enlaces sin tipo positivo -/
section m18
variable {X : Type} [GC X]
theorem m18_una_linea {β : ℝ} (hb : 0 < β) {N : X × X → ℝ} (cN : Continuous N) (N0 : ∀ z, 0 ≤ N z)
    (hN : ∀ F : X → ℝ, Continuous F → -1 ≤ I (fun z : X × X => F z.1 * F z.2 * N z))
    {l : List (X → SU2)} (hl : ∀ p ∈ l, Continuous p) {ψ : X → ℝ} (cψ : Continuous ψ) (ψ0 : ∀ x, 0 ≤ ψ x) :
    I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2)
      ≤ Cn β l.length * I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by
  have cX : Continuous (XL l) := by
    clear hN
    induction l with
    | nil => exact continuous_const
    | cons p l ih =>
      have e : XL (p :: l) = fun x => p x * XL l x := funext (XL_cons p l)
      rw [e]; exact (hl p (by simp)).mul (ih (fun q hq => hl q (by simp [hq])))
  have cW := WL_cont β hl
  have csx := s_cont cX
  have k := lista hb cN hN l hl (κ := Bool) (fun k x => if k then - ψ x else ψ x * sU (XL l x)) id (fun _ _ => 1)
    (fun k => by cases k <;> simp <;> fun_prop) (fun _ => continuous_const)
  have cM : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z)) := by fun_prop
  have cL := LL_cont β hl true true (A := fun _ => 1) (B := fun _ => 1) continuous_const continuous_const
  rw [← I_mul]
  have s1 : Continuous (fun z : X × X => sU (XL l z.1)) := csx.comp continuous_fst
  have s2 : Continuous (fun z : X × X => sU (XL l z.2)) := csx.comp continuous_snd
  have cD : Continuous (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) :=
    cM.mul ((s1.sub s2).pow 2)
  have e : (fun z : X × X => ∑ k : Bool, ∑ k' : Bool, (if k then - ψ z.1 else ψ z.1 * sU (XL l z.1)) *
      (if k' then - ψ z.2 else ψ z.2 * sU (XL l z.2)) * (N z * WL β l z) * LL β l (id k) 1 (id k') 1 z)
      = fun z => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z) := by
    ext z; simp only [Fintype.sum_bool, id, if_true, Bool.false_eq_true, if_false, LL_ff, LL_ft, LL_tf, one_mul]; ring
  rw [e] at k
  have m : I (fun z : X × X => ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) * sU (XL l z.2) - sU (XL l z.1) ^ 2 - sU (XL l z.2) ^ 2
          + LL β l true 1 true 1 z))
      ≤ I (fun z : X × X => Cn β l.length * (ψ z.1 * ψ z.2 * (N z * WL β l z))
          - ψ z.1 * ψ z.2 * (N z * WL β l z) * (sU (XL l z.1) - sU (XL l z.2)) ^ 2) := by
    refine I_mono (cM.mul ((((s1.mul s2).sub (s1.pow 2)).sub (s2.pow 2)).add cL)) ((cM.const_mul _).sub cD) (fun z => ?_)
    have h1 := (abs_le.1 (LL_cota hb l z 1 1)).2
    simp only [one_mul] at h1
    have h2 : 0 ≤ ψ z.1 * ψ z.2 * (N z * WL β l z) := mul_nonneg (mul_nonneg (ψ0 _) (ψ0 _)) (mul_nonneg (N0 z) (WL_pos β l z).le)
    nlinarith
  rw [I_sub (cM.const_mul _) cD] at m
  linarith
end m18
/- m19: energia: n -> n-1 enlaces -/
section m19
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m19_linea_J [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (h : Hue (KK R β) r l φ) (b0 : 0 < β) (v : R.V) :
    J R β φ (fun p => (sU (P R p.1 i v n) - sU (P R p.2 i v n)) ^ 2) ≤ Cn β (n-1) * l := by
  have hw := wb_peso esc_SU2 β
  let ψ : R.C SU2 → ℝ := fun x => √(M (wb sU β) R x) * φ x
  have cψ : Continuous ψ := (Real.continuous_sqrt.comp (M_cont hw R)).mul h.cont
  have ce := fun t => eta_cont (R := R) (β := β) (n := n) i v t
  have cN : Continuous (NN R β i v n) := Real.continuous_exp.comp (continuous_finset_sum _ (fun t _ =>
    ((ce t).comp continuous_fst).mul ((ce t).comp continuous_snd)))
  have k := una_linea b0 cN (fun z => (Real.exp_pos _).le) (fun F hF => exp_pd _ ce hF) (lin_cont (n := n) i v) cψ
    (fun x => mul_nonneg (Real.sqrt_nonneg _) (h.pos x).le)
  rw [lin_len] at k
  simp only [lin_XL, ← W_parte b0 hc v] at k
  have e : ∀ F : R.C SU2 × R.C SU2 → ℝ, J R β φ F = I (fun z : R.C SU2 × R.C SU2 => ψ z.1 * ψ z.2 * W (wb sU β) R z.1 z.2 * F z) := by
    intro F; unfold J D; congr 1; ext z; simp only [ψ]; ring
  have u := J_uno h hR
  rw [e] at u; simp only [mul_one] at u
  rw [e, ← u]; exact k

end m19
/- m20: cota: 1/2 -> 1/4 -/
section m20
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m20_no_hueco_lineal [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (pi : ∀ v, (R.σ i)^[n] v = v) (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) (v : R.V)
    (tam : 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ (1/4) * ((1 + 4/β) ^ n - 1) := by
  let f : R.C SU2 → ℝ := fun x => sU (P R x i v n)
  have cf : Continuous f := s_cont (P_cont R i v n)
  have inv : ∀ g x, f (act R g x) = f x := by
    intro g x; change sU (P R (act R g x) i v n) = sU (P R x i v n)
    rw [P_act, pi, esc_SU2.cyc]; congr 1; group
  have med : I (fun x => f x * φ x ^ 2) = 0 := by
    refine impar h r0 r1 (cz R i c (c v)) (KK_cz hc _) (fun x => ?_)
    change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hc, s_q1]
  have tamJ : l * (1/4) ≤ J R β φ (fun p => f p.1 ^ 2) := by
    have := J_K h hR (a := fun x => f x ^ 2) (b := fun _ => 1) (cf.pow 2) continuous_const (fun _ _ => rfl)
    simp only [mul_one, one_mul] at this
    rw [this]
    have e : (fun x => f x ^ 2 * φ x * op (KK R β) (fun y => φ y) x) = fun x => l * (f x ^ 2 * φ x ^ 2) := by
      ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
    rw [e, I_mul]; exact mul_le_mul_of_nonneg_left tam h.l0.le
  have a := (mul_le_mul_of_nonneg_left tamJ (by linarith : 0 ≤ 2 * (1 - r))).trans
    ((dirichlet h hR r0 cf inv med).trans (linea_J hc hR h b0 v))
  have l0 := h.l0
  refine le_of_mul_le_mul_left ?_ l0
  unfold Cn at a; linarith

end m20
/- m21: sin la cota inferior del lazo -/
section m21
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m21_no_hueco_lineal [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (pi : ∀ v, (R.σ i)^[n] v = v) (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) (v : R.V)
    (tam : 0 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1) := by
  let f : R.C SU2 → ℝ := fun x => sU (P R x i v n)
  have cf : Continuous f := s_cont (P_cont R i v n)
  have inv : ∀ g x, f (act R g x) = f x := by
    intro g x; change sU (P R (act R g x) i v n) = sU (P R x i v n)
    rw [P_act, pi, esc_SU2.cyc]; congr 1; group
  have med : I (fun x => f x * φ x ^ 2) = 0 := by
    refine impar h r0 r1 (cz R i c (c v)) (KK_cz hc _) (fun x => ?_)
    change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hc, s_q1]
  have tamJ : l * (1/4) ≤ J R β φ (fun p => f p.1 ^ 2) := by
    have := J_K h hR (a := fun x => f x ^ 2) (b := fun _ => 1) (cf.pow 2) continuous_const (fun _ _ => rfl)
    simp only [mul_one, one_mul] at this
    rw [this]
    have e : (fun x => f x ^ 2 * φ x * op (KK R β) (fun y => φ y) x) = fun x => l * (f x ^ 2 * φ x ^ 2) := by
      ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
    rw [e, I_mul]; exact mul_le_mul_of_nonneg_left tam h.l0.le
  have a := (mul_le_mul_of_nonneg_left tamJ (by linarith : 0 ≤ 2 * (1 - r))).trans
    ((dirichlet h hR r0 cf inv med).trans (linea_J hc hR h b0 v))
  have l0 := h.l0
  refine le_of_mul_le_mul_left ?_ l0
  unfold Cn at a; linarith

end m21
/- m22: cota: 4/β -> 3/β -/
section m22
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m22_no_hueco_lineal [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
    (pi : ∀ v, (R.σ i)^[n] v = v) (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) (v : R.V)
    (tam : 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ (1/2) * ((1 + 3/β) ^ n - 1) := by
  let f : R.C SU2 → ℝ := fun x => sU (P R x i v n)
  have cf : Continuous f := s_cont (P_cont R i v n)
  have inv : ∀ g x, f (act R g x) = f x := by
    intro g x; change sU (P R (act R g x) i v n) = sU (P R x i v n)
    rw [P_act, pi, esc_SU2.cyc]; congr 1; group
  have med : I (fun x => f x * φ x ^ 2) = 0 := by
    refine impar h r0 r1 (cz R i c (c v)) (KK_cz hc _) (fun x => ?_)
    change sU (P R _ i v n) = - sU (P R x i v n); rw [P_cz, cz_gira hc, s_q1]
  have tamJ : l * (1/4) ≤ J R β φ (fun p => f p.1 ^ 2) := by
    have := J_K h hR (a := fun x => f x ^ 2) (b := fun _ => 1) (cf.pow 2) continuous_const (fun _ _ => rfl)
    simp only [mul_one, one_mul] at this
    rw [this]
    have e : (fun x => f x ^ 2 * φ x * op (KK R β) (fun y => φ y) x) = fun x => l * (f x ^ 2 * φ x ^ 2) := by
      ext x; rw [show op (KK R β) (fun y => φ y) x = l * φ x from h.ev x]; ring
    rw [e, I_mul]; exact mul_le_mul_of_nonneg_left tam h.l0.le
  have a := (mul_le_mul_of_nonneg_left tamJ (by linarith : 0 ≤ 2 * (1 - r))).trans
    ((dirichlet h hR r0 cf inv med).trans (linea_J hc hR h b0 v))
  have l0 := h.l0
  refine le_of_mul_le_mul_left ?_ l0
  unfold Cn at a; linarith

end m22
/- m23: forma lineal: 4 -> 2 -/
section m23
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m23_de_pot (b0 : 0 < β) (r0 : 0 ≤ r) (h : 1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1)) : 1 - r ≤ 2 * n / β := by
  by_cases c : 4 * (n:ℝ) / β < 1
  · have u0 : 0 ≤ 4 * (n:ℝ) / β := by positivity
    have a1 : (1 + 4/β) ^ n ≤ Real.exp (4 * n / β) := by
      have := Real.add_one_le_exp (4/β)
      calc (1 + 4/β) ^ n ≤ Real.exp (4/β) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have a2 := Real.abs_exp_sub_one_sub_id_le (x := 4 * n / β) (by rw [abs_of_nonneg u0]; exact c.le)
    have a3 := (abs_le.1 a2).2
    nlinarith
  · push_neg at c; linarith
end m23
/- m24: nucleo sin tipo positivo, largo impar -/
section m24
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V]
theorem m24_posi_impar {κ : P → (V → G) → P → ℝ} (h : Ari κ) (g : True) (v : V) (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ}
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

end m24
/- m25: lazo impar: 1/4 -> 1/3 -/
section m25
variable {R' : Ret d} {β r l : ℝ}
theorem m25_lazo_impar (b0 : 0 ≤ β) (m : ℕ) (hR : Conm (Ret.cons (m+m+1) R')) {φ : (Ret.cons (m+m+1) R').C SU2 → ℝ}
    (h : Hue (KK (Ret.cons (m+m+1) R') β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (v : R'.V) :
    1/3 ≤ I (fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 * φ x ^ 2) := by
  have hw := wb_peso esc_SU2 β
  have cs : Continuous (fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2) :=
    (s_cont (P_cont _ _ _ _)).pow 2
  have hφ := h.cont
  have key := h.limite (K_cont hw _) (K_sim hw _) r0 r1
    (A := fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 - 1/4)
    (cs.sub continuous_const)
    (fun x => by
      have a := abs_le.1 (esc_SU2.abs (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)))
      rw [abs_le]; constructor <;> nlinarith)
    (fun k => by
      have c := pw_cadp (R' := R') (n := m+m+1) b0 hR k
      have cc : CadP R' (m+m+1) (fun x => pw (KK (Ret.cons (m+m+1) R') β) k x ^ 2) := by
        have := cadp_mul c c; simp only [← pow_two] at this; exact this
      exact cadp_pos m ((pw_cont (K_cont hw _) k).pow 2) cc v (F := fun u => sU u ^ 2 - 1/4)
        (((s_cont continuous_id).pow 2).sub continuous_const) zeta
        (fun a => ((xi_cont a.1).mul (xi_cont a.2)).sub continuous_const) zeta_pd)
  have e : (fun x => (sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 - 1/4) * φ x ^ 2)
      = fun x => sU (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) ^ 2 * φ x ^ 2 - (1/4) * φ x ^ 2 := by
    ext x; ring
  rw [e, I_sub (cs.mul (hφ.pow 2)) ((hφ.pow 2).const_mul _), I_mul] at key
  have : I (fun x => φ x ^ 2) = 1 := h.uno
  rw [this] at key; linarith

end m25
/- m26: lado impar: exponente n -> n-1 -/
section m26
variable {R' : Ret d} {β r l : ℝ}
theorem m26_lineal_impar (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+1) β r) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ (m+m) - 1) := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+1)
  let w0 : (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0)).V := ((0, 0, ()) : ZMod (m+m+1) × ZMod (m+m+1) × Unit)
  exact no_hueco_lineal (R := Ret.cons (m+m+1) (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0))) coord0 D.conm gira0n hh r0 r1 b0
    ((0 : ZMod (m+m+1)), w0) (lazo_impar b0.le m D.conm hh r0 r1 w0)

end m26
/- m27: criterio: 4 -> 3 -/
section m27

theorem m27_criterio_lineal (j m : ℕ) [NeZero m] {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m)) :
    (1 - e) / 2^(j+1) ≤ 3 * m / β := by
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have q1 : (1 - e) / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
  have q0 : 0 < (1 - e) / 2^j := div_pos (by linarith) J0
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - (1 - e) / 2^j := ⟨_, rfl⟩
  have r1 : r < 1 := by linarith
  have r0 : 0 ≤ r := by linarith
  have her : e ≤ r ^ (2^j) := by
    have b := one_add_mul_le_pow (a := -((1 - e) / 2^j)) (by linarith) (2^j)
    have : 1 + ((2^j : ℕ) : ℝ) * -((1 - e) / 2^j) = e := by push_cast; field_simp; ring
    rw [this] at b
    exact b.trans (le_of_eq (by rw [hr]; ring))
  have sr0 := Real.sqrt_nonneg r
  have sr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := cota_lineal m b0 sr0 sr1 (pasa_hueco j m r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

end m27
/- m28: criterio: tiempo 2^(j+1) -> 2^j -/
section m28

theorem m28_criterio_lineal (j m : ℕ) [NeZero m] {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) m m m) ^ 2 ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) m m m)) :
    (1 - e) / 2^j ≤ 4 * m / β := by
  have J0 : (0:ℝ) < 2^j := by positivity
  have J1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have q1 : (1 - e) / 2^j ≤ 1 := by rw [div_le_one J0]; linarith
  have q0 : 0 < (1 - e) / 2^j := div_pos (by linarith) J0
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - (1 - e) / 2^j := ⟨_, rfl⟩
  have r1 : r < 1 := by linarith
  have r0 : 0 ≤ r := by linarith
  have her : e ≤ r ^ (2^j) := by
    have b := one_add_mul_le_pow (a := -((1 - e) / 2^j)) (by linarith) (2^j)
    have : 1 + ((2^j : ℕ) : ℝ) * -((1 - e) / 2^j) = e := by push_cast; field_simp; ring
    rw [this] at b
    exact b.trans (le_of_eq (by rw [hr]; ring))
  have sr0 := Real.sqrt_nonneg r
  have sr1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h := cota_lineal m b0 sr0 sr1 (pasa_hueco j m r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

end m28
/- m29: lado minimo: 1/4 -> 1/3 -/
section m29

theorem m29_lado_lineal (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    (1 - r) * β / 3 ≤ n := by
  have a := cota_lineal n b0 r0 r1 h
  rw [le_div_iff₀ b0] at a; linarith

end m29
end Alt
end Y22
#eval "FIN_Y22"
