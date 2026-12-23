import Ym.Hueco
import Ym.Torre
import Ym.Recursion
/-! El teorema: la matriz de transferencia de la red periodica 4D tiene brecha en todo cubo de
lado 4*2^k, uniforme en k, para 0 < β ≤ 1/5. -/
open Function
namespace Ym
section hueco
variable {X : Type} [GC X] {K : X → X → ℝ}

theorem op_kp (hK : Nu K) (m : ℕ) {f : X → ℝ} (hf : Continuous f) :
    op (Kp K (m+1)) f = op K (op (Kp K m) f) := op_comp hK (hK.kp m) hf

theorem op_kp_autov (hK : Nu K) {φ : X → ℝ} (hφ : Continuous φ) {l : ℝ} (h : ∀ x, op K φ x = l * φ x) (m : ℕ) :
    ∀ x, op (Kp K m) φ x = l ^ (m+1) * φ x := by
  induction m with
  | zero => intro x; rw [zero_add, pow_one]; exact h x
  | succ m ih =>
    intro x
    rw [op_kp hK m hφ, show op (Kp K m) φ = fun x => l ^ (m+1) * φ x from funext ih]
    have : op K (fun x => l ^ (m+1) * φ x) x = l ^ (m+1) * op K φ x := by
      unfold op; rw [← I_mul]; congr 1; ext y; ring
    rw [this, h x]; ring

theorem nr_kp (hK : Nu K) {l : ℝ} (hs : ∀ f : X → ℝ, Continuous f → nr (op K f) ≤ l ^ 2 * nr f) (m : ℕ) :
    ∀ f : X → ℝ, Continuous f → nr (op (Kp K m) f) ≤ (l ^ 2) ^ (m+1) * nr f := by
  induction m with
  | zero => intro f hf; rw [zero_add, pow_one]; exact hs f hf
  | succ m ih =>
    intro f hf
    rw [op_kp hK m hf]
    calc _ ≤ l ^ 2 * nr (op (Kp K m) f) := hs _ (op_cont (hK.kp m) hf)
      _ ≤ l ^ 2 * ((l ^ 2) ^ (m+1) * nr f) := mul_le_mul_of_nonneg_left (ih f hf) (sq_nonneg _)
      _ = _ := by ring

/-- Bessel con dos vectores -/
theorem bessel {φ ψ g : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (hg : Continuous g)
    (n1 : nr φ = 1) (n2 : nr ψ = 1) (o : I (fun x => ψ x * φ x) = 0) :
    I (fun x => g x * φ x) ^ 2 + I (fun x => g x * ψ x) ^ 2 ≤ nr g := by
  set a := I (fun x => g x * φ x)
  set b := I (fun x => g x * ψ x)
  have h : 0 ≤ I (fun x => (g x - a * φ x - b * ψ x) ^ 2) := I_nonneg (fun _ => sq_nonneg _)
  have e : (fun x => (g x - a * φ x - b * ψ x) ^ 2) = fun x =>
      ((g x ^ 2 + a ^ 2 * φ x ^ 2) + (b ^ 2 * ψ x ^ 2 + (2*a*b) * (ψ x * φ x)))
        - ((2*a) * (g x * φ x) + (2*b) * (g x * ψ x)) := by ext x; ring
  unfold nr at n1 n2
  rw [e, I_sub (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop),
    I_add (by fun_prop) (by fun_prop), I_add (by fun_prop) (by fun_prop), I_mul, I_mul, I_mul, I_mul, I_mul, n1, n2, o] at h
  unfold nr; nlinarith

/-- **De trazas a brecha.** Con B = K^(2^k): si (Tr B^2)^2 ≤ (1+r^(2^k)) Tr B^4 entonces, fuera del
autovector dominante, ‖K f‖^2 ≤ r l^2 ‖f‖^2. -/
theorem hueco (hK : Nu K) (sK : Sim K) (K0 : ∀ x y, 0 < K x y) (k : ℕ) {r e : ℝ} (hr : 0 ≤ r)
    (he : e ≤ r ^ (2^k))
    (h : tr (comp (Kp K (2^k-1)) (Kp K (2^k-1))) ^ 2 ≤ (1 + e) *
      tr (comp (comp (Kp K (2^k-1)) (Kp K (2^k-1))) (comp (Kp K (2^k-1)) (Kp K (2^k-1))))) :
    ∃ (l : ℝ) (φ : X → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧ (∀ x, op K φ x = l * φ x) ∧
      ∀ f : X → ℝ, Continuous f → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ r * l ^ 2 * nr f := by
  obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := autovector hK sK K0
  refine ⟨l, φ, l0, hφ, φ0, n1, hev, ?_⟩
  set B := Kp K (2^k-1) with hBdef
  have two : 2^k - 1 + 1 = 2^k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hB : Nu B := hK.kp _
  have sB : Sim B := Sim.kp hK sK _
  have sBB : Sim (comp B B) := fun x y => comp_flip sB sB x y
  set t := (l ^ 2) ^ (2^k)
  have t0 : 0 < t := pow_pos (pow_pos l0 2) _
  have cB : ∀ x, Continuous (fun y => B x y) := fun x => hB.c continuous_const continuous_id
  -- y ≤ t x
  have hx : tr (comp B B) = I (fun x => nr (fun y => B x y)) := tr_sq sB
  have hy : tr (comp (comp B B) (comp B B)) ≤ t * tr (comp B B) := by
    rw [tr_sq sBB, hx, ← I_mul]
    refine I_mono (cI (F := fun x y => comp B B x y ^ 2) (Continuous.pow (hB.comp hB) 2))
      ((cI (F := fun x y => B x y ^ 2) (Continuous.pow hB 2)).const_mul _) (fun x => ?_)
    have e1 : (fun y => comp B B x y ^ 2) = fun y => op B (fun z => B x z) y ^ 2 := by
      ext y; congr 1; unfold comp op; congr 1; ext z; rw [sB z y]; ring
    rw [e1]
    have := nr_kp hK hs (2^k-1) (fun z => B x z) (cB x)
    rw [two] at this; exact this
  have ypos : 0 < tr (comp (comp B B) (comp B B)) := by
    have kpos : ∀ m x y, 0 < Kp K m x y := by
      intro m
      induction m with
      | zero => exact K0
      | succ m ih =>
        intro x y
        exact I_pos ((hK.c continuous_const continuous_id).mul ((hK.kp m).c continuous_id continuous_const))
          (fun z => mul_pos (K0 x z) (ih z y))
    have bb : ∀ x y, 0 < comp B B x y := fun x y =>
      I_pos ((hB.c continuous_const continuous_id).mul (hB.c continuous_id continuous_const))
        (fun z => mul_pos (kpos _ x z) (kpos _ z y))
    rw [tr_sq sBB]
    exact I_pos (cI (F := fun x y => comp B B x y ^ 2) (Continuous.pow (hB.comp hB) 2))
      (fun x => I_pos (((hB.comp hB).c continuous_const continuous_id).pow 2) (fun y => pow_pos (bb x y) 2))
  -- caso normalizado
  have norm : ∀ ψ : X → ℝ, Continuous ψ → nr ψ = 1 → I (fun x => ψ x * φ x) = 0 → nr (op K ψ) ≤ r * l ^ 2 := by
    intro ψ hψ n2 o
    have s1 : t + nr (op B ψ) ≤ tr (comp B B) := by
      have b1 : nr (op B φ) = t := by
        have e1 : nr (op B φ) = (l ^ (2^k)) ^ 2 * nr φ := by
          unfold nr; rw [← I_mul]; congr 1; ext x
          rw [hBdef, op_kp_autov hK hφ hev, two]; ring
        rw [e1, n1, mul_one]; simp only [t]; ring
      rw [← b1, hx]; unfold nr
      rw [← I_add ((op_cont hB hφ).pow 2) ((op_cont hB hψ).pow 2)]
      exact I_mono (((op_cont hB hφ).pow 2).add ((op_cont hB hψ).pow 2))
        (cI (F := fun x y => B x y ^ 2) (Continuous.pow hB 2)) (fun x => bessel hφ hψ (cB x) n1 n2 o)
    have s2 : nr (op B ψ) ≤ e * t := by
      set x := tr (comp B B)
      set y := tr (comp (comp B B) (comp B B))
      have p1 := mul_le_mul_of_nonneg_right s1 ypos.le
      have x0 : 0 ≤ x := by have := nr_nn (op B ψ); linarith
      have p2 := mul_le_mul_of_nonneg_left hy x0
      have p3 := mul_le_mul_of_nonneg_left h t0.le
      have : (t + nr (op B ψ)) * y ≤ (t * (1 + e)) * y := by nlinarith
      have := le_of_mul_le_mul_right this ypos
      linarith
    -- convexidad: ‖K ψ‖^(2·2^j) ≤ ‖K^(2^j) ψ‖^2
    have conv : ∀ j, nr (op K ψ) ^ (2^j) ≤ nr (op (Kp K (2^j-1)) ψ) := by
      intro j
      induction j with
      | zero => simp [Kp]
      | succ j ih =>
        have tj : 2^j - 1 + (2^j - 1) + 1 = 2^(j+1) - 1 := by
          have : 1 ≤ 2^j := Nat.one_le_two_pow
          rw [pow_succ]; omega
        have cj := hK.kp (2^j-1)
        have q1 : nr (op (Kp K (2^j-1)) ψ) = I (fun x => op (Kp K (2^(j+1)-1)) ψ x * ψ x) := by
          rw [← tj, ← kp_add hK, op_comp cj cj hψ]; exact nr_op2 cj (Sim.kp hK sK _) hψ
        have q2 := I_cs (op_cont (hK.kp (2^(j+1)-1)) hψ) hψ
        rw [← q1] at q2
        have q3 : I (fun x => ψ x ^ 2) = 1 := n2
        rw [q3, mul_one] at q2
        calc _ = (nr (op K ψ) ^ (2^j)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (nr_nn _) _) ih 2
          _ ≤ _ := q2
    have s3 : nr (op K ψ) ^ (2^k) ≤ (r * l ^ 2) ^ (2^k) := by
      calc _ ≤ _ := conv k
        _ ≤ e * t := s2
        _ ≤ r ^ (2^k) * t := mul_le_mul_of_nonneg_right he t0.le
        _ = _ := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) s3
  intro f hf o
  rcases (nr_nn f).eq_or_lt with z | z
  · have := hs f hf; rw [← z, mul_zero] at this; rw [← z, mul_zero]; exact this
  · set c := (√(nr f))⁻¹
    have c2 : c ^ 2 * nr f = 1 := by
      simp only [c]; rw [inv_pow, Real.sq_sqrt z.le]; exact inv_mul_cancel₀ z.ne'
    have := norm (fun x => c * f x) (hf.const_mul c)
      (by rw [← c2]; unfold nr; rw [← I_mul]; congr 1; ext x; ring)
      (by
        have : (fun x => c * f x * φ x) = fun x => c * (f x * φ x) := by ext x; ring
        rw [this, I_mul, o, mul_zero])
    have q2 : nr (op K (fun x => c * f x)) = c ^ 2 * nr (op K f) := by
      unfold nr; rw [← I_mul]; congr 1; ext x
      have : op K (fun x => c * f x) x = c * op K f x := by
        unfold op; rw [← I_mul]; congr 1; ext y; ring
      rw [this]; ring
    rw [q2] at this
    have h3 := mul_le_mul_of_nonneg_right this z.le
    calc nr (op K f) = c ^ 2 * nr (op K f) * nr f := by rw [mul_right_comm, c2, one_mul]
      _ ≤ _ := h3
end hueco

/-! ### La red 4D -/
variable {G : Type} [GC G]
/-- toro de lados a, b, c, d -/
def Toro (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] : Ret 4 :=
  Ret.cons a (Ret.cons b (Ret.cons c (Ret.cons d T0)))

theorem Z_cons' {w : G → ℝ} (h : Peso w) {d : ℕ} (R : Ret d) (n : ℕ) [hn : NeZero n] (h2 : 2 ≤ n) :
    Z w (Ret.cons n R) = tr (Kp (K w R) (n-1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  exact Z_cons h R m

/-- lados 2^(a+1), ... -/
noncomputable def ZZ (w : G → ℝ) (a b c d : ℕ) : ℝ := Z w (Toro (2^(a+1)) (2^(b+1)) (2^(c+1)) (2^(d+1)))

theorem sim12 {w : G → ℝ} (h : Peso w) (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] :
    Z w (Toro a b c d) = Z w (Toro b a c d) := by
  refine Z_iso h (R := Toro a b c d) (R' := Toro b a c d)
    ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 0 1) ?_ ?_
  · intro i v; fin_cases i <;> rfl
  · intro F hF
    simp only [Fin.prod_univ_four]
    have e0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have e1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have e2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have e3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    simp [e0, e1, e2, e3, hF 1 0, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring

theorem sim13 {w : G → ℝ} (h : Peso w) (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] :
    Z w (Toro a b c d) = Z w (Toro c b a d) := by
  refine Z_iso h (R := Toro a b c d) (R' := Toro c b a d)
    ⟨fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2), fun p => (p.2.2.1, p.2.1, p.1, p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    (Equiv.swap 0 2) ?_ ?_
  · intro i v; fin_cases i <;> rfl
  · intro F hF
    simp only [Fin.prod_univ_four]
    have e0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by decide
    have e1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
    have e2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
    have e3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
    simp [e0, e1, e2, e3, hF 2 1, hF 2 0, hF 1 0, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring

theorem sim14 {w : G → ℝ} (h : Peso w) (a b c d : ℕ) [NeZero a] [NeZero b] [NeZero c] [NeZero d] :
    Z w (Toro a b c d) = Z w (Toro d b c a) := by
  refine Z_iso h (R := Toro a b c d) (R' := Toro d b c a)
    ⟨fun p => (p.2.2.2.1, p.2.1, p.2.2.1, p.1, p.2.2.2.2), fun p => (p.2.2.2.1, p.2.1, p.2.2.1, p.1, p.2.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ (Equiv.swap 0 3) ?_ ?_
  · intro i v; fin_cases i <;> rfl
  · intro F hF
    simp only [Fin.prod_univ_four]
    have e0 : Equiv.swap (0 : Fin 4) 3 0 = 3 := by decide
    have e1 : Equiv.swap (0 : Fin 4) 3 1 = 1 := by decide
    have e2 : Equiv.swap (0 : Fin 4) 3 2 = 2 := by decide
    have e3 : Equiv.swap (0 : Fin 4) 3 3 = 0 := by decide
    simp [e0, e1, e2, e3, hF 3 1, hF 3 2, hF 3 0, hF 1 0, hF 2 0, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]; ring

/-- la rebanada de lados 2^(b+1), 2^(c+1), 2^(d+1) -/
def Reb (b c d : ℕ) : Ret 3 := Ret.cons (2^(b+1)) (Ret.cons (2^(c+1)) (Ret.cons (2^(d+1)) T0))

theorem dos_le (a : ℕ) : 2 ≤ 2^(a+1) := by
  have : 1 ≤ 2^a := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- Z como traza: con B = K^(2^a), Z(2^(a+1),..) = Tr B^2 y Z(2^(a+2),..) = Tr B^4 -/
theorem ZZ_dos {w : G → ℝ} (h : Peso w) (a b c d : ℕ) :
    ZZ w a b c d = tr (comp (Kp (K w (Reb b c d)) (2^a-1)) (Kp (K w (Reb b c d)) (2^a-1))) := by
  have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have e := Z_cons' h (Reb b c d) (2^(a+1)) (dos_le a)
  rw [kp_add (K_cont h _), show 2^a - 1 + (2^a - 1) + 1 = 2^(a+1) - 1 by rw [pow_succ]; omega]
  exact e

theorem ZZ_cuatro {w : G → ℝ} (h : Peso w) (a b c d : ℕ) :
    ZZ w (a+1) b c d = tr (comp (comp (Kp (K w (Reb b c d)) (2^a-1)) (Kp (K w (Reb b c d)) (2^a-1)))
      (comp (Kp (K w (Reb b c d)) (2^a-1)) (Kp (K w (Reb b c d)) (2^a-1)))) := by
  have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have t : comp (Kp (K w (Reb b c d)) (2^a-1)) (Kp (K w (Reb b c d)) (2^a-1)) = Kp (K w (Reb b c d)) (2^(a+1)-1) := by
    rw [kp_add (K_cont h _), show 2^a - 1 + (2^a - 1) + 1 = 2^(a+1) - 1 by rw [pow_succ]; omega]
  rw [ZZ_dos h, t]

/-- las hipotesis de la recursion, demostradas para la red de Wilson -/
theorem rec_wilson {w : G → ℝ} (h : Peso w) : Recursion.Rec (ZZ w) where
  pos := fun a b c d => Z_pos h _
  s12 := fun a b c d => sim12 h _ _ _ _
  s13 := fun a b c d => sim13 h _ _ _ _
  s14 := fun a b c d => sim14 h _ _ _ _
  sub := fun a b c d => by
    rw [ZZ_cuatro h, ZZ_dos h a, ← pow_two]
    exact submult ((K_cont h _).kp _) (Sim.kp (K_cont h _) (K_sim h _) _)
  pur := fun a b c d => by
    have h1 : 1 ≤ 2^a := Nat.one_le_two_pow
    have t : comp (Kp (K w (Reb b c d)) (2^a-1)) (Kp (K w (Reb b c d)) (2^a-1)) = Kp (K w (Reb b c d)) (2^(a+1)-1) := by
      rw [kp_add (K_cont h _), show 2^a - 1 + (2^a - 1) + 1 = 2^(a+1) - 1 by rw [pow_succ]; omega]
    have p := pureza ((K_cont h (Reb b c d)).kp (2^a-1)) (Sim.kp (K_cont h (Reb b c d)) (K_sim h _) (2^a-1))
    rw [ZZ_cuatro h (a+1), ← t, ZZ_cuatro h a, ZZ_dos h a, ← pow_two, ← pow_two, ← pow_two]
    exact p

theorem toro_eq {w : G → ℝ} {a b c d a' b' c' d' : ℕ} [NeZero a] [NeZero b] [NeZero c] [NeZero d]
    [NeZero a'] [NeZero b'] [NeZero c'] [NeZero d'] (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    Z w (Toro a b c d) = Z w (Toro a' b' c' d') := by subst ha hb hc hd; rfl

theorem P_dos : (Toro 2 4 4 4).P = 768 := by
  rw [P_card]; unfold Toro; rw [card_cons, card_cons, card_cons, card_cons, c0]; decide
theorem P_cuatro : (Toro 4 4 4 4).P = 1536 := by
  rw [P_card]; unfold Toro; rw [card_cons, card_cons, card_cons, card_cons, c0]; decide

/-- la semilla, con el peso de Wilson sin normalizar -/
theorem semilla_wb {s : G → ℝ} (hs : Esc s) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1/5) :
    ZZ (wb s β) 0 1 1 1 * ZZ (wb s β) 0 1 1 1 ≤ (1 + 1945/100000) * ZZ (wb s β) 1 1 1 1 := by
  have e2 : ZZ (wb s β) 0 1 1 1 = Z (wb s β) (Toro 2 4 4 4) := toro_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e4 : ZZ (wb s β) 1 1 1 1 = Z (wb s β) (Toro 4 4 4 4) := toro_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p := nI_pos hs β
  have w : wb s β = fun x => nI s β * wn s β x := by
    ext x; unfold wn; rw [← mul_assoc, mul_inv_cancel₀ p.ne', one_mul]
  have h := semilla_beta hs h0 h1
  rw [e2, e4, w, Z_esc, Z_esc, P_dos, P_cuatro]
  change Z (wn s β) (Toro 2 4 4 4) ^ 2 ≤ _ * Z (wn s β) (Toro 4 4 4 4) at h
  have h2 := mul_le_mul_of_nonneg_left h (pow_nonneg p.le 1536)
  calc _ = nI s β ^ 1536 * Z (wn s β) (Toro 2 4 4 4) ^ 2 := by
        rw [show 1536 = 768 + 768 from rfl, pow_add]; ring
    _ ≤ _ := h2
    _ = _ := by ring

theorem pot_eq (x : ℝ) (k : ℕ) : Recursion.pot x k = x ^ (2^k) := by
  induction k with
  | zero => simp [Recursion.pot]
  | succ k ih => simp only [Recursion.pot]; rw [ih, pow_succ, pow_mul, pow_two]

/-- **Brecha uniforme**, para cualquier grupo compacto con caracter `s` como en `Esc`:
cubo espacial periodico de lado 4*2^k, 0 ≤ β ≤ 1/5. -/
theorem brecha_gen {s : G → ℝ} (hs : Esc s) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1/5) (k : ℕ) :
    ∃ (l : ℝ) (φ : (Reb (k+1) (k+1) (k+1)).C G → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (K (wb s β) (Reb (k+1) (k+1) (k+1))) φ x = l * φ x) ∧
      ∀ f : (Reb (k+1) (k+1) (k+1)).C G → ℝ, Continuous f → I (fun x => f x * φ x) = 0 →
        nr (op (K (wb s β) (Reb (k+1) (k+1) (k+1))) f) ≤ 783/1000 * l ^ 2 * nr f := by
  have hw := wb_peso hs β
  obtain ⟨x, x0, -, hx, h⟩ := Recursion.defecto (rec_wilson hw) (semilla_wb hs h0 h1) k
  rw [pot_eq] at hx
  refine hueco (K_cont hw _) (K_sim hw _) (K_pos hw _) k (e := x) (by norm_num) (by linarith) ?_
  rw [ZZ_dos hw, ZZ_cuatro hw, ← pow_two] at h
  exact h
end Ym
