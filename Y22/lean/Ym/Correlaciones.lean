import Ym.Teorema
/-! Consecuencia: las correlaciones a lo largo del tiempo caen al menos como 0.885^n, con la misma
constante en todo cubo 4*2^k. -/
open Function MeasureTheory
namespace Ym
section abstracto
variable {X : Type} [GC X] {K : X → X → ℝ}

/-- fuera del dominante, K^(n+1) contrae como r^(n+1) -/
theorem potencia (hK : Nu K) (sK : Sim K) {l r : ℝ} {φ : X → ℝ} (hφ : Continuous φ)
    (hev : ∀ x, op K φ x = l * φ x)
    (hs : ∀ f : X → ℝ, Continuous f → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ (r * l) ^ 2 * nr f)
    {f : X → ℝ} (hf : Continuous f) (o : I (fun x => f x * φ x) = 0) (n : ℕ) :
    I (fun x => op (Kp K n) f x * φ x) = 0 ∧ nr (op (Kp K n) f) ≤ ((r * l) ^ 2) ^ (n+1) * nr f := by
  have ort : ∀ g : X → ℝ, Continuous g → I (fun x => g x * φ x) = 0 → I (fun x => op K g x * φ x) = 0 := by
    intro g hg h
    rw [op_sim hK sK hg hφ]
    have : (fun x => g x * op K φ x) = fun x => l * (g x * φ x) := by ext x; rw [hev x]; ring
    rw [this, I_mul, h, mul_zero]
  induction n with
  | zero => rw [zero_add, pow_one]; exact ⟨ort f hf o, hs f hf o⟩
  | succ n ih =>
    have c := op_cont (hK.kp n) hf
    rw [op_kp hK n hf]
    refine ⟨ort _ c ih.1, (hs _ c ih.1).trans ?_⟩
    calc _ ≤ (r * l) ^ 2 * (((r * l) ^ 2) ^ (n+1) * nr f) := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)
      _ = _ := by ring

/-- correlacion conexa: lo que queda tras quitar el dominante -/
theorem conexa (hK : Nu K) (sK : Sim K) {l r : ℝ} (l0 : 0 < l) (r0 : 0 ≤ r) {φ : X → ℝ} (hφ : Continuous φ)
    (n1 : nr φ = 1) (hev : ∀ x, op K φ x = l * φ x)
    (hs : ∀ f : X → ℝ, Continuous f → I (fun x => f x * φ x) = 0 → nr (op K f) ≤ (r * l) ^ 2 * nr f)
    {A B : X → ℝ} (hA : Continuous A) (hB : Continuous B) (n : ℕ) :
    |(l ^ (n+1))⁻¹ * I (fun x => A x * φ x * op (Kp K n) (fun y => B y * φ y) x)
        - I (fun x => A x * φ x ^ 2) * I (fun x => B x * φ x ^ 2)|
      ≤ r ^ (n+1) * √(I (fun x => A x ^ 2 * φ x ^ 2)) * √(I (fun x => B x ^ 2 * φ x ^ 2)) := by
  set b := I (fun x => B x * φ x ^ 2)
  let f : X → ℝ := fun y => 1 * (B y * φ y) + (-b) * φ y
  have hBφ : Continuous (fun y => B y * φ y) := hB.mul hφ
  have hf : Continuous f := (hBφ.const_mul 1).add (hφ.const_mul (-b))
  have n1' : I (fun x => φ x ^ 2) = 1 := n1
  have o : I (fun x => f x * φ x) = 0 := by
    have : (fun x => f x * φ x) = fun x => B x * φ x ^ 2 + (-b) * φ x ^ 2 := by ext x; simp only [f]; ring
    rw [this, I_add (hB.mul (hφ.pow 2)) ((hφ.pow 2).const_mul _), I_mul, n1']; ring
  obtain ⟨-, hp⟩ := potencia hK sK hφ hev hs hf o n
  have cK := hK.kp n
  have e1 : ∀ x, op (Kp K n) (fun y => B y * φ y) x = op (Kp K n) f x + b * l ^ (n+1) * φ x := by
    intro x
    rw [op_lin cK hBφ hφ 1 (-b) x, op_kp_autov hK hφ hev n x]; ring
  have hAφ : Continuous (fun y => A y * φ y) := hA.mul hφ
  have e2 : I (fun x => A x * φ x * op (Kp K n) (fun y => B y * φ y) x)
      = I (fun x => (A x * φ x) * op (Kp K n) f x) + b * l ^ (n+1) * I (fun x => A x * φ x ^ 2) := by
    rw [← I_mul, ← I_add (hAφ.mul (op_cont cK hf)) ((hA.mul (hφ.pow 2)).const_mul _)]
    congr 1; ext x; rw [e1 x]; ring
  have ln : 0 < l ^ (n+1) := pow_pos l0 _
  have e3 : (l ^ (n+1))⁻¹ * I (fun x => A x * φ x * op (Kp K n) (fun y => B y * φ y) x)
        - I (fun x => A x * φ x ^ 2) * b = (l ^ (n+1))⁻¹ * I (fun x => (A x * φ x) * op (Kp K n) f x) := by
    rw [e2, mul_add, show (l ^ (n+1))⁻¹ * (b * l ^ (n+1) * I (fun x => A x * φ x ^ 2))
      = ((l ^ (n+1))⁻¹ * l ^ (n+1)) * (I (fun x => A x * φ x ^ 2) * b) by ring, inv_mul_cancel₀ ln.ne']; ring
  rw [e3]
  have nf : nr f ≤ I (fun x => B x ^ 2 * φ x ^ 2) := by
    have : nr f = I (fun x => B x ^ 2 * φ x ^ 2) - b ^ 2 := by
      have e : (fun x => f x ^ 2) = fun x => (B x ^ 2 * φ x ^ 2 - (2*b) * (B x * φ x ^ 2)) + b ^ 2 * φ x ^ 2 := by
        ext x; simp only [f]; ring
      unfold nr
      rw [e, I_add (((hB.pow 2).mul (hφ.pow 2)).sub ((hB.mul (hφ.pow 2)).const_mul _)) ((hφ.pow 2).const_mul _),
        I_sub ((hB.pow 2).mul (hφ.pow 2)) ((hB.mul (hφ.pow 2)).const_mul _), I_mul, I_mul, n1']
      change _ - 2 * b * b + _ = _; ring
    rw [this]; linarith [sq_nonneg b]
  have cs := I_cs hAφ (op_cont cK hf)
  have eA : I (fun x => (A x * φ x) ^ 2) = I (fun x => A x ^ 2 * φ x ^ 2) := by congr 1; ext x; ring
  rw [eA] at cs
  set a2 := I (fun x => A x ^ 2 * φ x ^ 2)
  set b2 := I (fun x => B x ^ 2 * φ x ^ 2)
  have a0 : 0 ≤ a2 := I_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have b0 : 0 ≤ b2 := I_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  set J := I (fun x => (A x * φ x) * op (Kp K n) f x)
  have h1 : J ^ 2 ≤ (r ^ (n+1) * l ^ (n+1) * √a2 * √b2) ^ 2 := by
    calc J ^ 2 ≤ a2 * nr (op (Kp K n) f) := cs
      _ ≤ a2 * (((r * l) ^ 2) ^ (n+1) * b2) :=
          mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left nf (by positivity))) a0
      _ = _ := by
          have : (r ^ (n+1) * l ^ (n+1) * √a2 * √b2) ^ 2 = (r ^ (n+1) * l ^ (n+1)) ^ 2 * (√a2 ^ 2 * √b2 ^ 2) := by ring
          rw [this, Real.sq_sqrt a0, Real.sq_sqrt b0, ← mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (n+1)]; ring
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  rw [abs_mul, abs_of_pos (inv_pos.2 ln)]
  calc _ ≤ (l ^ (n+1))⁻¹ * (r ^ (n+1) * l ^ (n+1) * √a2 * √b2) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.2 ln).le
    _ = ((l ^ (n+1))⁻¹ * l ^ (n+1)) * (r ^ (n+1) * √a2 * √b2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ln.ne', one_mul]
end abstracto

/-- **Decaimiento de correlaciones, uniforme en el volumen.** En el cilindro infinito en el tiempo,
con observables continuas A y B de una rebanada, separadas n+1 pasos:
|⟨A(0) B(n+1)⟩ − ⟨A⟩⟨B⟩| ≤ 0.885^(n+1) ‖A‖ ‖B‖, para todo cubo de lado 4·2^k y 0 < β ≤ 1/5. -/
theorem correlaciones_SU2 {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1/5) (k : ℕ) [NeZero (4 * 2^k)] :
    ∃ (l : ℝ) (φ : Conf (4 * 2^k) → ℝ), 0 < l ∧ Continuous φ ∧ (∀ x, 0 < φ x) ∧ nr φ = 1 ∧
      (∀ x, op (T (4 * 2^k) β) φ x = l * φ x) ∧
      ∀ A B : Conf (4 * 2^k) → ℝ, Continuous A → Continuous B → ∀ n : ℕ,
        |(l ^ (n+1))⁻¹ * I (fun x => A x * φ x * op (Kp (T (4 * 2^k) β) n) (fun y => B y * φ y) x)
            - I (fun x => A x * φ x ^ 2) * I (fun x => B x * φ x ^ 2)|
          ≤ 0.885 ^ (n+1) * √(I (fun x => A x ^ 2 * φ x ^ 2)) * √(I (fun x => B x ^ 2 * φ x ^ 2)) := by
  obtain ⟨l, φ, l0, hφ, φ0, n1, hev, hs⟩ := brecha_SU2 h0 h1 k
  refine ⟨l, φ, l0, hφ, φ0, n1, hev, fun A B hA hB n => ?_⟩
  exact conexa (K_cont (wb_peso esc_SU2 β) _) (K_sim (wb_peso esc_SU2 β) _) l0 (by norm_num) hφ n1 hev
    (fun f hf o => hs f (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) o) hA hB n

#print axioms correlaciones_SU2
end Ym
