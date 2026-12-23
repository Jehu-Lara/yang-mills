import Y22.Cadena
/-! Y22, 10: el segundo momento del lazo recto es ≥ 1/4 tambien con lado impar, y la cota lineal para todo lado. -/
open MeasureTheory Function Ym
namespace Y22

section cadp
variable {d : ℕ} {R' : Ret d} {n : ℕ} [NeZero n] {β : ℝ}
/-- nucleo de la capa temporal, antes de integrar los enlaces de arista -/
theorem Lk_gr (b0 : 0 ≤ β) {Ω : Type} [GC Ω] {κ : Ω × R'.C SU2 → (R'.V → SU2) → Ω × R'.C SU2 → ℝ} (hκ : Ari κ) (g : Gr (hat κ)) :
    Gr (hat (Lk (wb sU β) R' κ)) := by
  have hw := wb_peso esc_SU2 β
  have n1 : Nu (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => WB (R' := R') (wb sU β) (x.1.2⁻¹ * y.1.2) (x.2⁻¹ * y.2)) := by
    exact WB_c hw (f := fun p : (((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2)) × (((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2)) => p.1.1.2⁻¹ * p.2.1.2)
      (g := fun p => p.1.2⁻¹ * p.2.2) (by fun_prop) (by fun_prop)
  have n2 : Nu (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.1.2, x.2) (y.1.1.2, y.2)) := by
    exact ar_c hw (f := fun p : (((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2)) × (((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2)) => p.1.1.1.2)
      (b := fun p => p.1.2⁻¹ * p.2.2) (g := fun p => p.2.1.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have n3 : Nu (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => hat κ (x.1.1, x.2) (y.1.1, y.2)) :=
    (hat_nu hκ).c (by fun_prop) (by fun_prop)
  have g1 : Gr (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => WB (R' := R') (wb sU β) (x.1.2⁻¹ * y.1.2) (x.2⁻¹ * y.2)) :=
    (WB_gr b0).pull (f := fun x : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => (x.1.2, x.2)) (by fun_prop)
  have g2 : Gr (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.1.2, x.2) (y.1.1.2, y.2)) :=
    (ar_gr b0).pull (f := fun x : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => (x.1.1.2, x.2)) (by fun_prop)
  have g3 : Gr (fun x y : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => hat κ (x.1.1, x.2) (y.1.1, y.2)) :=
    g.pull (f := fun x : ((Ω × R'.C SU2) × (R'.V → SU2)) × (R'.V → SU2) => (x.1.1, x.2)) (by fun_prop)
  have gL := Gr.int (Y := (Ω × R'.C SU2) × (R'.V → SU2)) (Ω := R'.V → SU2) (g1.mul n1 (g2.mul n2 g3 n3) (n2.mul n3)) (n1.mul (n2.mul n3)) (f := id) continuous_id
  have e : hat (Lk (wb sU β) R' κ) = fun x y => I (fun w : (R'.V → SU2) × (R'.V → SU2) =>
      WB (R' := R') (wb sU β) (x.2⁻¹ * y.2) (w.1⁻¹ * w.2) * (hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.2, w.1) (y.1.2, w.2) * hat κ (x.1, w.1) (y.1, w.2))) := by
    funext x y
    have c : Continuous (fun b' : R'.V → SU2 => WB (R' := R') (wb sU β) (x.2⁻¹ * y.2) b' * (ar (wb sU β) R' x.1.2 b' y.1.2 * κ x.1 b' y.1)) :=
      (WB_c hw continuous_const continuous_id).mul ((ar_c hw continuous_const continuous_id continuous_const).mul
        (hκ.c continuous_const continuous_id continuous_const))
    exact (I_dos c).symm
  rw [e]; exact gL

theorem kk_gr (b0 : 0 ≤ β) {Ω : Type} [GC Ω] {κ : Ω × R'.C SU2 → (R'.V → SU2) → Ω × R'.C SU2 → ℝ} (hκ : Ari κ) (g : Gr (hat κ)) :
    Gr (hat (kk (wb sU β) R' κ)) := by
  have hw := wb_peso esc_SU2 β
  have cW := W_cont hw R'
  have nL : Nu (hat (Lk (wb sU β) R' κ)) := hat_nu ⟨Lk_cont hw hκ, Lk_sim hw hκ⟩
  have cF : Continuous (fun x : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => √(W (wb sU β) R' x.1.2 x.1.1.2)) :=
    Real.continuous_sqrt.comp (cW.c (f := fun x : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => x.1.2) (g := fun x => x.1.1.2) (by fun_prop) (by fun_prop))
  have g1 : Gr (fun x y : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.2, x.2) (y.1.2, y.2)) :=
    (ar_gr b0).pull (f := fun x : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => (x.1.2, x.2)) (by fun_prop)
  have m1 : Nu (fun x y : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.2, x.2) (y.1.2, y.2)) :=
    ar_c hw (f := fun p : (((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2)) × (((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2)) => p.1.1.2)
      (b := fun p => p.1.2⁻¹ * p.2.2) (g := fun p => p.2.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have g2 := Gr.fac cF
  have m2 : Nu (fun x y : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => √(W (wb sU β) R' x.1.2 x.1.1.2) * √(W (wb sU β) R' y.1.2 y.1.1.2)) :=
    (cF.comp continuous_fst).mul (cF.comp continuous_snd)
  have g3 : Gr (fun x y : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => hat (Lk (wb sU β) R' κ) (x.1.1, x.2) (y.1.1, y.2)) :=
    (Lk_gr b0 hκ g).pull (f := fun x : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => (x.1.1, x.2)) (by fun_prop)
  have m3 : Nu (fun x y : ((Ω × R'.C SU2) × R'.C SU2) × (R'.V → SU2) => hat (Lk (wb sU β) R' κ) (x.1.1, x.2) (y.1.1, y.2)) :=
    nL.c (by fun_prop) (by fun_prop)
  have k := (g1.mul m1 g2 m2).mul (m1.mul m2) g3 m3
  have e : hat (kk (wb sU β) R' κ) = fun x y => (hat (V := R'.V) (G := SU2) (ar (wb sU β) R') (x.1.2, x.2) (y.1.2, y.2)
      * (√(W (wb sU β) R' x.1.2 x.1.1.2) * √(W (wb sU β) R' y.1.2 y.1.1.2))) * hat (Lk (wb sU β) R' κ) (x.1.1, x.2) (y.1.1, y.2) := by
    funext x y; unfold hat kk; rfl
  rw [e]; exact k

/-- **T conserva la clase con tipo positivo** -/
theorem cadp_op (b0 : 0 ≤ β) (hR : Conm (Ret.cons n R')) {f : (Ret.cons n R').C SU2 → ℝ} (cf : Continuous f)
    (hi : ∀ g y, f (act (Ret.cons n R') g y) = f y) (hf : CadP R' n f) : CadP R' n (op (K (wb sU β) (Ret.cons n R')) f) := by
  have hw := wb_peso esc_SU2 β
  obtain ⟨Ω, i1, κ, hκ, pκ, ef⟩ := hf
  refine ⟨Ω × R'.C SU2, inferInstance, kk (wb sU β) R' κ, kk_ari hw hκ, kk_gr b0 hκ pκ, fun a b => ?_⟩
  rw [op_jun hw hκ hR cf hi ef, ← I_mul]
  simp only [der_jun hw hκ]
  let Φ : (ZMod n → R'.C SU2) × (ZMod n → Ω) →* (ZMod n → Ω × R'.C SU2) :=
    { toFun := fun q t => (q.2 t, q.1 t), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Φ := by
    change Continuous (fun (q : (ZMod n → R'.C SU2) × (ZMod n → Ω)) t => (q.2 t, q.1 t)); fun_prop
  have hs : Surjective Φ := fun o => ⟨(fun t => (o t).2, fun t => (o t).1), rfl⟩
  have c : Continuous (fun o : ZMod n → Ω × R'.C SU2 => ∏ t, kk (wb sU β) R' κ (o t, a t) (b t) (o (t+1), a (t+1))) :=
    continuous_finset_prod _ (fun t _ => (kk_ari hw hκ).c (by fun_prop) continuous_const (by fun_prop))
  have cΦ := c.comp hc
  rw [← I_hom Φ hc hs c]
  exact (I_prod cΦ).symm

theorem pw_cadp (b0 : 0 ≤ β) (hR : Conm (Ret.cons n R')) (k : ℕ) : CadP R' n (pw (KK (Ret.cons n R') β) k) := by
  have hw := wb_peso esc_SU2 β
  induction k with
  | zero => exact cadp_uno
  | succ k ih => exact cadp_op b0 hR (pw_cont (K_cont hw _) k) (pw_cad hR k).1 ih
end cadp

section fin
variable {d : ℕ} {R' : Ret d} {β r l : ℝ}
theorem cadp_pos (m : ℕ) {f : (Ret.cons (m+m+1) R').C SU2 → ℝ} (cf : Continuous f) (hf : CadP R' (m+m+1) f) (v : R'.V)
    {ι : Type} [Fintype ι] {F : SU2 → ℝ} (hF : Continuous F) (ζ : ι → SU2 → ℝ) (hζ : ∀ a, Continuous (ζ a))
    (hd : ∀ u t, F (u * t⁻¹) = ∑ a, ζ a u * ζ a t) :
    0 ≤ I (fun x => F (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) * f x) := by
  classical
  obtain ⟨Ω, i1, κ, hκ, pκ, ef⟩ := hf
  have q := posi_impar hκ pκ v m hF ζ hζ hd
  rw [← ciclo_t hκ v (m+m) hF] at q
  have hh : ∀ (a : ZMod (m+m+1) → R'.C SU2) (b : ZMod (m+m+1) → R'.V → SU2),
      P (Ret.cons (m+m+1) R') (jun R' (m+m+1) a b) 0 ((0 : ZMod (m+m+1)), v) (m+m+1)
        = hol (j := m+m+1) v b := by
    intro a b; rw [P_jun]; unfold hol; congr 2; ext i
    exact congrArg (fun t => b t v) (ZMod.natCast_zmod_val (n := m+m+1) i)
  have cP := P_cont (Ret.cons (m+m+1) R') 0 ((0 : ZMod (m+m+1)), v) (m+m+1)
  have c0 : Continuous (fun x => F (P (Ret.cons (m+m+1) R') x 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) * f x) := (hF.comp cP).mul cf
  rw [I_jun c0]
  let Φ : (ZMod (m+m+1) → R'.C SU2) × (ZMod (m+m+1) → Ω) →* (ZMod (m+m+1) → Ω × R'.C SU2) :=
    { toFun := fun q t => (q.2 t, q.1 t), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hc : Continuous Φ := by
    change Continuous (fun (q : (ZMod (m+m+1) → R'.C SU2) × (ZMod (m+m+1) → Ω)) t => (q.2 t, q.1 t)); fun_prop
  have hs : Surjective Φ := fun o => ⟨(fun t => (o t).2, fun t => (o t).1), rfl⟩
  have cc : Continuous (fun x : (ZMod (m+m+1) → Ω × R'.C SU2) × (ZMod (m+m+1) → R'.V → SU2) =>
      (∏ t, κ (x.1 t) (x.2 t) (x.1 (t+1))) * F (hol (j := m+m+1) v x.2)) :=
    (continuous_finset_prod _ (fun t _ => hκ.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
      (hF.comp ((hol_cont (j := m+m+1) v).comp continuous_snd))
  have e : I (fun a : ZMod (m+m+1) → R'.C SU2 => I (fun b : ZMod (m+m+1) → R'.V → SU2 =>
      F (P (Ret.cons (m+m+1) R') (jun R' (m+m+1) a b) 0 ((0 : ZMod (m+m+1)), v) (m+m+1)) * f (jun R' (m+m+1) a b)))
      = I (fun p : ZMod (m+m+1) → Ω × R'.C SU2 => I (fun b : ZMod (m+m+1) → R'.V → SU2 =>
        (∏ t, κ (p t) (b t) (p (t+1))) * F (hol (j := m+m+1) v b))) := by
    have cI1 := cI (F := fun (p : ZMod (m+m+1) → Ω × R'.C SU2) (b : ZMod (m+m+1) → R'.V → SU2) =>
      (∏ t, κ (p t) (b t) (p (t+1))) * F (hol (j := m+m+1) v b)) cc
    have cI2 := cI1.comp hc
    rw [← I_hom Φ hc hs cI1]
    refine Eq.trans ?_ (I_prod cI2).symm
    congr 1; ext a
    have c3 : Continuous (fun x : (ZMod (m+m+1) → R'.V → SU2) × (ZMod (m+m+1) → Ω) =>
        (∏ t, κ (x.2 t, a t) (x.1 t) (x.2 (t+1), a (t+1))) * F (hol (j := m+m+1) v x.1)) :=
      (continuous_finset_prod _ (fun t _ => hκ.c (by fun_prop) (by fun_prop) (by fun_prop))).mul
        (hF.comp ((hol_cont (j := m+m+1) v).comp continuous_fst))
    refine Eq.trans ?_ (I_swap c3)
    congr 1; ext b
    rw [hh, ef, ← I_mul]; congr 1; ext o
    change _ = (∏ t, κ (o t, a t) (b t) (o (t+1), a (t+1))) * F (hol (j := m+m+1) v b); ring
  rw [e]; exact q

/-- **el lazo recto no es chico, lado impar** -/
theorem lazo_impar (b0 : 0 ≤ β) (m : ℕ) (hR : Conm (Ret.cons (m+m+1) R')) {φ : (Ret.cons (m+m+1) R').C SU2 → ℝ}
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

theorem lineal_impar (m : ℕ) {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT (m+m+1) β r) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ (m+m+1) - 1) := by
  obtain ⟨l, φ, hh⟩ := h.hue
  have D := dos_cubo (m+m+1)
  let w0 : (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0)).V := ((0, 0, ()) : ZMod (m+m+1) × ZMod (m+m+1) × Unit)
  exact no_hueco_lineal (R := Ret.cons (m+m+1) (Ret.cons (m+m+1) (Ret.cons (m+m+1) T0))) coord0 D.conm gira0n hh r0 r1 b0
    ((0 : ZMod (m+m+1)), w0) (lazo_impar b0.le m D.conm hh r0 r1 w0)

/-- **Teorema.** SU(2), accion de Wilson, 3+1 dimensiones, cubo periodico de lado n ≥ 1 cualquiera y todo β > 0:
un hueco de razon r obliga a 1 - r ≤ ((1+4/β)^n - 1)/2. -/
theorem lineal (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    1 - r ≤ (1/2) * ((1 + 4/β) ^ n - 1) := by
  have hn : n ≠ 0 := NeZero.ne n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + m + 2 := ⟨k - 1, by omega⟩
    exact lineal_par m b0 r0 r1 h
  · obtain rfl : n = k + k + 1 := by omega
    exact lineal_impar k b0 r0 r1 h
/-- la misma cota, lineal: 1 - r ≤ 4 n/β -/
theorem cota_lineal (n : ℕ) [NeZero n] {β r : ℝ} (b0 : 0 < β) (r0 : 0 ≤ r) (r1 : r < 1) (h : HuecoT n β r) :
    1 - r ≤ 4 * n / β := de_pot b0 r0 (lineal n b0 r0 r1 h)
#print axioms lineal
#print axioms cota_lineal
end fin
end Y22
