import Y22.Lista
import Y22.Par
/-! Y22, 7: con lado n, un hueco de razon r obliga a 1 - r ≤ ((1+4/β)^n - 1)/2 ≤ 4 n/β. Sin logaritmo ni volumen. -/
open MeasureTheory Function Ym
namespace Y22

theorem WL_exp {X : Type} [GC X] (β : ℝ) (l : List (X → SU2)) (z : X × X) :
    WL β l z = Real.exp (β * (l.map (fun p => ∑ c, cx p z.1 c * cx p z.2 c)).sum) := by
  induction l with
  | nil => simp [WL]
  | cons p l ih => simp only [WL, ih, List.map_cons, List.sum_cons, mul_add, Real.exp_add]

theorem lsum (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section lin
variable {d : ℕ} {R : Ret d} {β r l : ℝ} {φ : R.C SU2 → ℝ} {n : ℕ}

/-- los enlaces de la linea recta que sale de v en la direccion i -/
def lin (R : Ret d) (i : Fin d) (v : R.V) (n : ℕ) : List (R.C SU2 → SU2) := (List.range n).map (fun k x => x i ((R.σ i)^[k] v))
theorem lin_len (i : Fin d) (v : R.V) : (lin R i v n).length = n := by simp [lin]
theorem lin_cont (i : Fin d) (v : R.V) : ∀ p ∈ lin R i v n, Continuous p := by
  intro p hp; simp only [lin, List.mem_map] at hp; obtain ⟨k, -, rfl⟩ := hp; fun_prop
theorem lin_XL (i : Fin d) (v : R.V) (x : R.C SU2) : XL (lin R i v n) x = P R x i v n := by
  induction n with
  | zero => simp [XL, lin, P]
  | succ n ih =>
    simp only [P]; rw [← ih]; simp [XL, lin, List.range_succ]
/-- los sitios de la linea son distintos -/
theorem lin_iny [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (v : R.V) :
    ∀ k < n, ∀ k' < n, (R.σ i)^[k] v = (R.σ i)^[k'] v → k = k' := by
  have it : ∀ k : ℕ, c ((R.σ i)^[k] v) = c v + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', hc.sube, ih]; push_cast; ring
  intro k hk k' hk' h
  have := congrArg c h
  rw [it, it] at this
  have := add_left_cancel this
  rw [ZMod.natCast_eq_natCast_iff'] at this
  rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this

open Classical in
/-- coordenadas de los enlaces que no estan en la linea -/
noncomputable def eta (R : Ret d) (β : ℝ) (i : Fin d) (v : R.V) (n : ℕ) (t : (Fin d × R.V) × Fin 4) (x : R.C SU2) : ℝ :=
  if t.1 ∈ (Finset.range n).image (fun k => (i, (R.σ i)^[k] v)) then 0 else √β * xi t.2 (x t.1.1 t.1.2)
theorem eta_cont (i : Fin d) (v : R.V) (t : (Fin d × R.V) × Fin 4) : Continuous (eta R β i v n t) := by
  unfold eta; split_ifs
  · exact continuous_const
  · exact ((xi_cont t.2).comp (by fun_prop)).const_mul _
noncomputable def NN (R : Ret d) (β : ℝ) (i : Fin d) (v : R.V) (n : ℕ) (z : R.C SU2 × R.C SU2) : ℝ :=
  Real.exp (∑ t, eta R β i v n t z.1 * eta R β i v n t z.2)
/-- el peso temporal es el de la linea por el de los demas enlaces -/
theorem W_parte (b0 : 0 < β) [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (v : R.V) (z : R.C SU2 × R.C SU2) :
    W (wb sU β) R z.1 z.2 = NN R β i v n z * WL β (lin R i v n) z := by
  classical
  let g : Fin d × R.V → ℝ := fun e => ∑ c, xi c (z.1 e.1 e.2) * xi c (z.2 e.1 e.2)
  let Λ := (Finset.range n).image (fun k => (i, (R.σ i)^[k] v))
  have h1 : W (wb sU β) R z.1 z.2 = Real.exp (β * ∑ e, g e) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    unfold W; simp only [Finset.mul_sum, Real.exp_sum, wb]
    refine Finset.prod_congr rfl (fun u _ => Finset.prod_congr rfl (fun j _ => ?_))
    rw [sU_pd, Finset.mul_sum, Real.exp_sum]
  have h2 : ∑ e ∈ Λ, g e = ∑ k ∈ Finset.range n, g (i, (R.σ i)^[k] v) :=
    Finset.sum_image (fun k hk k' hk' h => lin_iny hc v k (Finset.mem_range.1 hk) k' (Finset.mem_range.1 hk') (Prod.ext_iff.1 h).2)
  have h3 : WL β (lin R i v n) z = Real.exp (β * ∑ e ∈ Λ, g e) := by
    rw [WL_exp, h2]; congr 2
    unfold lin; rw [List.map_map, lsum]; rfl
  have h4 : ∑ t, eta R β i v n t z.1 * eta R β i v n t z.2 = β * ∑ e, if e ∈ Λ then 0 else g e := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases h : e ∈ Λ
    · rw [if_pos h, mul_zero]; exact Finset.sum_eq_zero (fun c _ => by unfold eta; rw [if_pos h, zero_mul])
    · rw [if_neg h, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      unfold eta; rw [if_neg h, if_neg h]
      have := Real.mul_self_sqrt b0.le
      linear_combination (xi c (z.1 e.1 e.2) * xi c (z.2 e.1 e.2)) * this
  have h5 : ∑ e, g e = (∑ e, if e ∈ Λ then 0 else g e) + ∑ e ∈ Λ, g e := by
    have : ∑ e ∈ Λ, g e = ∑ e, if e ∈ Λ then g e else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun e _ => by split_ifs <;> simp)
  unfold NN; rw [h1, h3, h4, h5, mul_add, Real.exp_add]

/-- **energia de la linea**: ≤ ((1+4/β)^n - 1)/4, sin logaritmo y sin contar el volumen -/
theorem linea_J [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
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

/-- con el segundo momento del lazo ≥ 1/4, la cota lineal -/
theorem no_hueco_lineal [NeZero n] {i : Fin d} {c : R.V → ZMod n} (hc : Coord R i n c) (hR : Conm R)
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

/-- de la forma exacta a 4 n/β -/
theorem de_pot (b0 : 0 < β) (r0 : 0 ≤ r) (h : 1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1)) : 1 - r ≤ 4 * n / β := by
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
end lin

section par
variable {d : ℕ} {R' : Ret d} {β r l : ℝ}
/-- **lado par** -/
theorem lineal_par (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+2) β r) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ (m+m+2) - 1) := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+2)
  let w0 : (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0)).V := ((0, 0, ()) : ZMod (m+m+2) × ZMod (m+m+2) × Unit)
  exact no_hueco_lineal (R := Ret.cons (m+m+2) (Ret.cons (m+m+2) (Ret.cons (m+m+2) T0))) coord0 D.conm gira0n hh r0 r1 b0
    ((0 : ZMod (m+m+2)), w0) (lazo_grande m D.conm hh r0 r1 w0)
end par
#print axioms lineal_par
end Y22
