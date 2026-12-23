import Y22.Criterio
open Function Ym
namespace Y22
namespace Alt
variable {d : ℕ}
set_option maxHeartbeats 1000000
/- ok01: control sin cambio -/
section ok01

theorem ok01_tres (a b : SU2) : 1/2 - dd (a * b) (b * a) ^ 2 / 8 ≤ sU a ^ 2 + sU b ^ 2 + sU (a * b) ^ 2 := by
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

end ok01
/- ok02: control sin cambio -/
section ok02
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem ok02_dirichlet (h : Hue (KK R β) r l φ) (hR : Conm R) (r0 : 0 ≤ r) {f : R.C SU2 → ℝ} (hf : Continuous f)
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
end ok02
/- ok03: control sin cambio -/
section ok03

theorem ok03_s_q1 (g : SU2) : sU (q1 * g) = - sU g := by rw [sU_eq, sU_eq, q1_mul]; exact Complex.neg_re _
end ok03
/- ok04: control sin cambio -/
section ok04
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem ok04_no_hueco [NeZero n] [Nonempty R.V] {i j : Fin d} (D : Dos R n i j) (h : Hue (KK R β) r l φ)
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
end ok04
/- ok05: control sin cambio -/
section ok05

theorem ok05_zeta_pd (u t : SU2) : sU (u * t⁻¹) ^ 2 - 1/4 = ∑ a, zeta a u * zeta a t := by
  have hu := esfera u; have ht := esfera t
  rw [sU_pd, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, zeta] at *
  simp only [show ((0:Fin 4) = 1) = False by decide, show ((0:Fin 4) = 2) = False by decide, show ((0:Fin 4) = 3) = False by decide,
    show ((1:Fin 4) = 0) = False by decide, show ((1:Fin 4) = 2) = False by decide, show ((1:Fin 4) = 3) = False by decide,
    show ((2:Fin 4) = 0) = False by decide, show ((2:Fin 4) = 1) = False by decide, show ((2:Fin 4) = 3) = False by decide,
    show ((3:Fin 4) = 0) = False by decide, show ((3:Fin 4) = 1) = False by decide, show ((3:Fin 4) = 2) = False by decide,
    if_true, if_false]
  linear_combination (1/4) * hu + (1/4) * ht

end ok05
/- ok06: control sin cambio -/
section ok06
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V] {κ : P → (V → G) → P → ℝ} (h : Ari κ) (v : V)
include h
theorem ok06_posi (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ} (hF : Continuous F) (ζ : ι → G → ℝ) (hζ : ∀ a, Continuous (ζ a))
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
end ok06
/- ok07: control sin cambio -/
section ok07
variable {R' : Ret d} {β r l : ℝ}
theorem ok07_lazo_grande (m : ℕ) (hR : Conm (Ret.cons (m+m+2) R')) {φ : (Ret.cons (m+m+2) R').C SU2 → ℝ}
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

end ok07
/- ok08: control sin cambio -/
section ok08
variable {R' : Ret d} {β r l : ℝ}
theorem ok08_no_hueco_lazo {d : ℕ} {R : Ret d} [Nonempty R.V] {n : ℕ} [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c)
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

end ok08
/- ok09: control sin cambio -/
section ok09

theorem ok09_cota_par (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    1 - r ≤ 4 * ((m+m+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+2)
  haveI : Nonempty (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)).V :=
    ⟨((0, 0, ()) : ZMod (m+m+2) × ZMod (m+m+2) × Unit)⟩
  have a := no_hueco_par (R' := Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)) m D.conm D.bij hh r0 r1 b0
  refine a.trans (le_of_eq ?_)
  unfold eps; push_cast
  rw [show β * (2 * 3 + 1) = 7 * β by ring]; ring
end ok09
/- ok10: control sin cambio -/
section ok10

theorem ok10_criterio_par (j k : ℕ) {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) (k+k+2) (k+k+2) (k+k+2)) ^ 2
      ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) (k+k+2) (k+k+2) (k+k+2))) :
    (1 - e) / 2^(j+1) ≤ 4 * ((k+k+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β := by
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
  have h := cota_par k b0 sr0 sr1 (pasa_hueco j (k+k+2) r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

end ok10
/- m01: tres lazos: 1/2 -> 1 -/
section m01

theorem m01_tres (a b : SU2) : 1 - dd (a * b) (b * a) ^ 2 / 8 ≤ sU a ^ 2 + sU b ^ 2 + sU (a * b) ^ 2 := by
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

end m01
/- m02: Dirichlet: 2 -> 3 -/
section m02
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m02_dirichlet (h : Hue (KK R β) r l φ) (hR : Conm R) (r0 : 0 ≤ r) {f : R.C SU2 → ℝ} (hf : Continuous f)
    (hi : ∀ g y, f (act R g y) = f y) (o : I (fun x => f x * φ x ^ 2) = 0) :
    3 * (1 - r) * J R β φ (fun p => f p.1 ^ 2) ≤ J R β φ (fun p => (f p.1 - f p.2) ^ 2) := by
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
end m02
/- m03: el centro ya no cambia el signo -/
section m03

theorem m03_s_q1 (g : SU2) : sU (q1 * g) = sU g := by rw [sU_eq, sU_eq, q1_mul]; exact Complex.neg_re _
end m03
/- m04: cota general: 6 -> 3 -/
section m04
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m04_no_hueco [NeZero n] [Nonempty R.V] {i j : Fin d} (D : Dos R n i j) (h : Hue (KK R β) r l φ)
    (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) :
    (1 - r) * (1 - n ^ 4 * eps d β) ≤ 3 * n ^ 2 * eps d β := by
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
end m04
/- m05: cota general: n^4 -> n^2 -/
section m05
variable {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}
theorem m05_no_hueco [NeZero n] [Nonempty R.V] {i j : Fin d} (D : Dos R n i j) (h : Hue (KK R β) r l φ)
    (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β) :
    (1 - r) * (1 - n ^ 2 * eps d β) ≤ 6 * n ^ 2 * eps d β := by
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
end m05
/- m06: tipo positivo: 1/4 -> 1/3 -/
section m06

theorem m06_zeta_pd (u t : SU2) : sU (u * t⁻¹) ^ 2 - 1/3 = ∑ a, zeta a u * zeta a t := by
  have hu := esfera u; have ht := esfera t
  rw [sU_pd, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, zeta] at *
  simp only [show ((0:Fin 4) = 1) = False by decide, show ((0:Fin 4) = 2) = False by decide, show ((0:Fin 4) = 3) = False by decide,
    show ((1:Fin 4) = 0) = False by decide, show ((1:Fin 4) = 2) = False by decide, show ((1:Fin 4) = 3) = False by decide,
    show ((2:Fin 4) = 0) = False by decide, show ((2:Fin 4) = 1) = False by decide, show ((2:Fin 4) = 3) = False by decide,
    show ((3:Fin 4) = 0) = False by decide, show ((3:Fin 4) = 1) = False by decide, show ((3:Fin 4) = 2) = False by decide,
    if_true, if_false]
  linear_combination (1/4) * hu + (1/4) * ht

end m06
/- m07: cadena de longitud impar -/
section m07
variable {G P V : Type} [GC G] [GC P] [Fintype V] [DecidableEq V] {κ : P → (V → G) → P → ℝ} (h : Ari κ) (v : V)
include h
theorem m07_posi (m : ℕ) {ι : Type} [Fintype ι] {F : G → ℝ} (hF : Continuous F) (ζ : ι → G → ℝ) (hζ : ∀ a, Continuous (ζ a))
    (hd : ∀ u t, F (u * t⁻¹) = ∑ a, ζ a u * ζ a t) :
    0 ≤ I (fun p => I (fun u => Kp (Kh κ v) (m + m + 2) (p, 1) (p, u) * F u)) := by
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
end m07
/- m08: lazo: 1/4 -> 1/3 -/
section m08
variable {R' : Ret d} {β r l : ℝ}
theorem m08_lazo_grande (m : ℕ) (hR : Conm (Ret.cons (m+m+2) R')) {φ : (Ret.cons (m+m+2) R').C SU2 → ℝ}
    (h : Hue (KK (Ret.cons (m+m+2) R') β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (v : R'.V) :
    1/3 ≤ I (fun x => sU (P (Ret.cons (m+m+2) R') x 0 ((0 : ZMod (m+m+2)), v) (m+m+2)) ^ 2 * φ x ^ 2) := by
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

end m08
/- m09: lado par: 4 -> 3 -/
section m09
variable {R' : Ret d} {β r l : ℝ}
theorem m09_no_hueco_lazo {d : ℕ} {R : Ret d} [Nonempty R.V] {n : ℕ} [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c)
    (hR : Conm R) (hb : ∀ a, Bijective (R.σ a)) (pi : ∀ v, (R.σ i)^[n] v = v)
    {φ : R.C SU2 → ℝ} (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β)
    (tam : ∀ v, 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ 3 * (n:ℝ) ^ 2 * eps d β := by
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

end m09
/- m10: lado par: n^2 -> n -/
section m10
variable {R' : Ret d} {β r l : ℝ}
theorem m10_no_hueco_lazo {d : ℕ} {R : Ret d} [Nonempty R.V] {n : ℕ} [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c)
    (hR : Conm R) (hb : ∀ a, Bijective (R.σ a)) (pi : ∀ v, (R.σ i)^[n] v = v)
    {φ : R.C SU2 → ℝ} (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β)
    (tam : ∀ v, 1/4 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
    1 - r ≤ 4 * (n:ℝ) * eps d β := by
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

end m10
/- m11: sin la cota inferior del lazo -/
section m11
variable {R' : Ret d} {β r l : ℝ}
theorem m11_no_hueco_lazo {d : ℕ} {R : Ret d} [Nonempty R.V] {n : ℕ} [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c)
    (hR : Conm R) (hb : ∀ a, Bijective (R.σ a)) (pi : ∀ v, (R.σ i)^[n] v = v)
    {φ : R.C SU2 → ℝ} (h : Hue (KK R β) r l φ) (r0 : 0 ≤ r) (r1 : r < 1) (b0 : 0 < β)
    (tam : ∀ v, 0 ≤ I (fun x => sU (P R x i v n) ^ 2 * φ x ^ 2)) :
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

end m11
/- m12: lado par: 24 -> 12 en el logaritmo -/
section m12

theorem m12_cota_par (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    1 - r ≤ 4 * ((m+m+2 : ℕ) : ℝ) ^ 2 * (25 + 12 * Real.log (2 * √(7 * β) + 3)) / β := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+2)
  haveI : Nonempty (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)).V :=
    ⟨((0, 0, ()) : ZMod (m+m+2) × ZMod (m+m+2) × Unit)⟩
  have a := no_hueco_par (R' := Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)) m D.conm D.bij hh r0 r1 b0
  refine a.trans (le_of_eq ?_)
  unfold eps; push_cast
  rw [show β * (2 * 3 + 1) = 7 * β by ring]; ring
end m12
/- m13: lado par: 1/β -> 1/β^2 -/
section m13

theorem m13_cota_par (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    1 - r ≤ 4 * ((m+m+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β ^ 2 := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+2)
  haveI : Nonempty (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)).V :=
    ⟨((0, 0, ()) : ZMod (m+m+2) × ZMod (m+m+2) × Unit)⟩
  have a := no_hueco_par (R' := Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)) m D.conm D.bij hh r0 r1 b0
  refine a.trans (le_of_eq ?_)
  unfold eps; push_cast
  rw [show β * (2 * 3 + 1) = 7 * β by ring]; ring
end m13
/- m14: criterio: tiempo 2^(j+1) -> 2^j -/
section m14

theorem m14_criterio_par (j k : ℕ) {e β : ℝ} (e0 : 0 ≤ e) (e1 : e < 1) (b0 : 0 < β)
    (hp : Z (wW β) (Toro (2^(j+1)) (k+k+2) (k+k+2) (k+k+2)) ^ 2
      ≤ (1 + e) * Z (wW β) (Toro (2^(j+2)) (k+k+2) (k+k+2) (k+k+2))) :
    (1 - e) / 2^j ≤ 4 * ((k+k+2 : ℕ) : ℝ) ^ 2 * (25 + 24 * Real.log (2 * √(7 * β) + 3)) / β := by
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
  have h := cota_par k b0 sr0 sr1 (pasa_hueco j (k+k+2) r0 her hp)
  refine le_trans ?_ h
  have s2 := Real.sq_sqrt r0
  have : (1 - e) / 2^(j+1) = (1 - r) / 2 := by rw [hr, pow_succ]; field_simp; ring
  rw [this]; nlinarith

end m14
end Alt
end Y22
#eval "FIN_Y22"
