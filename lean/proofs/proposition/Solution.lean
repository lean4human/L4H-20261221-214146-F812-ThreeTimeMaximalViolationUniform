import Target
import Mathlib

private theorem marginal12 (E : tt_Experiment) (s₂ : Bool) :
    (∑ s₁ : Bool, tt_p12 E s₁ s₂) - tt_p2 E s₂ = -tt_sign s₂ * tt_t E 2/2 := by
  cases s₂ <;> simp [tt_p12, tt_p1, tt_transition12, tt_p2, tt_r, tt_sign] <;> ring

private theorem marginal123 (E : tt_Experiment) (s₂ s₃ : Bool) :
    (∑ s₁ : Bool, tt_p123 E s₁ s₂ s₃) - tt_p23 E s₂ s₃ =
      (-tt_sign s₂ * tt_t E 2/2) * tt_transition23 E s₂ s₃ := by
  simp only [tt_p123, ← Finset.sum_mul, tt_p23, ← sub_mul, marginal12]

private theorem marginalB_iff (E : tt_Experiment) : tt_B E ↔ tt_t E 2 = 0 := by
  constructor
  · intro h
    have a := marginal123 E true false
    have b := marginal123 E true true
    rw [h true false, sub_self] at a
    rw [h true true, sub_self] at b
    have sum : tt_transition23 E true false + tt_transition23 E true true = 1 := by
      simp [tt_transition23, tt_sign]
      ring
    have total := congrArg₂ (· + ·) a b
    rw [zero_add, ← mul_add, sum, mul_one] at total
    simp [tt_sign] at total
    linarith
  · intro h s₂ s₃
    have gap := marginal123 E s₂ s₃
    rw [h, mul_zero, zero_div, zero_mul] at gap
    exact sub_eq_zero.mp gap

private theorem delta_formula (E : tt_Experiment) (s₁ s₃ : Bool) :
    tt_delta E s₁ s₃ = -tt_p1 E s₁ * tt_sign s₁ * tt_sign s₃ *
      E.b * tt_transverseDot E.w (tt_u E) / 2 := by
  cases s₁ <;> cases s₃ <;>
    simp [tt_delta, tt_p123, tt_p12, tt_p13, tt_transition12, tt_transition23,
      tt_dot3, tt_transverseDot, tt_sign] <;> ring

private theorem defectA (E : tt_Experiment) :
    (∑ s : Bool, tt_p23 E s true) - tt_p3 E true =
      -E.b * tt_transverseDot E.w (tt_r E) / 2 := by
  simp [tt_p23, tt_p2, tt_p3, tt_transition23, tt_dot3, tt_transverseDot, tt_sign]
  ring

private theorem defectD (E : tt_Experiment) :
    (∑ s : Bool, tt_p13 E s true) - tt_p3 E true =
      -E.b * tt_dot3 E.w (tt_t E) / 2 := by
  simp [tt_p13, tt_p1, tt_p3, tt_dot3, tt_r, tt_sign]
  ring

private theorem transverse_abs_bound (a b c d : ℝ) :
    |a*c+b*d| ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by
  have hA := Real.sq_sqrt (by positivity : 0 ≤ a^2+b^2)
  have hB := Real.sq_sqrt (by positivity : 0 ≤ c^2+d^2)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, hA, hB]
  nlinarith only [sq_nonneg (a*d-b*c)]

private theorem uniform_outcome_bounds :
∀ E : tt_Experiment, tt_Valid E → tt_A E → tt_B E → tt_D E → 0 < tt_violation E →
    E.n 2 = 0 ∧ (∀ s, tt_p1 E s = 1/2) ∧
    tt_violation E = E.b*|tt_transverseDot E.w (tt_u E)|/4 ∧
    tt_violation E ≤ E.b*Real.sqrt (1-(tt_u E 2)^2)*Real.sqrt (1-(E.w 2)^2)/4 ∧
    tt_violation E ≤ 1/4 := by
  intro E valid A B D positive
  have hz := (marginalB_iff E).mp B
  have ha := defectA E
  have hd := defectD E
  rw [A true, sub_self] at ha
  rw [D true, sub_self] at hd
  have hA : E.b * tt_transverseDot E.w (tt_r E) = 0 := by linarith
  have hD : E.b * tt_transverseDot E.w (tt_t E) = 0 := by
    simp [tt_dot3, hz] at hd
    change E.b * (E.w 0 * tt_t E 0 + E.w 1 * tt_t E 1) = 0
    linarith only [hd]
  have split : tt_transverseDot E.w (tt_r E) =
      tt_transverseDot E.w (tt_t E) + E.n 2 * tt_transverseDot E.w (tt_u E) := by
    simp only [tt_transverseDot, tt_r]
    ring
  have nzero : E.n 2 = 0 := by
    rw [split, mul_add, hD, zero_add] at hA
    have product_ne : E.b * tt_transverseDot E.w (tt_u E) ≠ 0 := by
      intro zero
      have delta_zero (s t : Bool) : tt_delta E s t = 0 := by
        rw [delta_formula]
        linear_combination (-tt_p1 E s * tt_sign s * tt_sign t / 2) * zero
      simp [tt_violation, delta_zero] at positive
    have product_zero : E.n 2 * (E.b * tt_transverseDot E.w (tt_u E)) = 0 := by
      linear_combination hA
    exact (mul_eq_zero.mp product_zero).resolve_right product_ne
  have p1 (s : Bool) : tt_p1 E s = 1/2 := by simp [tt_p1, nzero]
  have v : tt_violation E = E.b*|tt_transverseDot E.w (tt_u E)|/4 := by
    simp [tt_violation, delta_formula, tt_sign, p1, abs_mul, abs_of_nonneg valid.2.2.2.2.1,
      div_eq_mul_inv]
    ring
  have bw := valid.2.2.2.1
  have bu : tt_normSq (tt_u E) = 1 := by
    have diag := congrArg (fun M : tt_R3 => M 2 2) valid.2.1
    simp [Matrix.mul_apply, Fin.sum_univ_three, tt_normSq, tt_u] at diag ⊢
    nlinarith only [diag]
  have wu : 1-(tt_u E 2)^2 = tt_u E 0 ^ 2 + tt_u E 1 ^ 2 := by
    unfold tt_normSq at bu
    linarith
  have ww : 1-(E.w 2)^2 = E.w 0 ^ 2 + E.w 1 ^ 2 := by
    unfold tt_normSq at bw
    linarith
  have cs : |tt_transverseDot E.w (tt_u E)| ≤
      Real.sqrt (1-(tt_u E 2)^2) * Real.sqrt (1-(E.w 2)^2) := by
    rw [wu, ww, mul_comm]
    exact transverse_abs_bound _ _ _ _
  have hb := valid.2.2.2.2.1
  have hb₁ : E.b ≤ 1 := by linarith [valid.2.2.2.2.2, abs_nonneg E.a]
  have vbound : tt_violation E ≤
      E.b * Real.sqrt (1-(tt_u E 2)^2) * Real.sqrt (1-(E.w 2)^2) / 4 := by
    rw [v, mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cs hb) (by norm_num)
  have s1 : Real.sqrt (1-(tt_u E 2)^2) ≤ 1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (tt_u E 2)]⟩
  have s2 : Real.sqrt (1-(E.w 2)^2) ≤ 1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (E.w 2)]⟩
  refine ⟨nzero, p1, v, vbound, vbound.trans ?_⟩
  have bs : E.b * Real.sqrt (1-(tt_u E 2)^2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left s1 hb).trans (by simpa using hb₁)
  have bs' := mul_le_mul bs s2 (Real.sqrt_nonneg _) (by norm_num)
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro E valid A B D maxV
  have pos : 0 < tt_violation E := by rw [maxV]; norm_num
  obtain ⟨_, first, _, bound, _⟩ := uniform_outcome_bounds E valid A B D pos
  let s := Real.sqrt (1-(tt_u E 2)^2)
  let t := Real.sqrt (1-(E.w 2)^2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (tt_u E 2)]⟩
  have ht₁ : t ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith [sq_nonneg (E.w 2)]⟩
  have hb := valid.2.2.2.2.1
  have hb₁ : E.b ≤ 1 := by linarith [valid.2.2.2.2.2, abs_nonneg E.a]
  change tt_violation E ≤ E.b*s*t/4 at bound
  rw [maxV] at bound
  have lower : 1 ≤ E.b*s*t := by linarith
  have bs_le : E.b*s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs₁ hb).trans (by simpa using hb₁)
  have bst_le_b : E.b*s*t ≤ E.b :=
    (mul_le_of_le_one_right (mul_nonneg hb hs) ht₁).trans (mul_le_of_le_one_right hb hs₁)
  have bst_le_s : E.b*s*t ≤ s :=
    (mul_le_of_le_one_right (mul_nonneg hb hs) ht₁).trans (mul_le_of_le_one_left hs hb₁)
  have bst_le_t : E.b*s*t ≤ t := mul_le_of_le_one_left ht bs_le
  have b_one := le_antisymm hb₁ (lower.trans bst_le_b)
  have s_one := le_antisymm hs₁ (lower.trans bst_le_s)
  have t_one := le_antisymm ht₁ (lower.trans bst_le_t)
  have principle (x : ℝ) (h : Real.sqrt (1 - x^2) = 1) : x = 0 := by
    have z : 0 ≤ 1 - x^2 := by
      by_contra! neg
      rw [Real.sqrt_eq_zero_of_nonpos neg.le] at h
      norm_num at h
    have sq := Real.sq_sqrt z
    rw [h] at sq
    nlinarith
  have uz : tt_u E 2 = 0 := principle _ s_one
  have wz : E.w 2 = 0 := principle _ t_one
  have az : E.a = 0 := by
    have cap := valid.2.2.2.2.2
    rw [b_one] at cap
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have uniform (q : tt_String3) : tt_probability E q = 1/8 := by
    simp [tt_probability, tt_p123, tt_p12, first, tt_transition12, tt_transition23, uz, wz, az]
    norm_num
  refine ⟨uniform, ?_⟩
  have guess : tt_guess E = 1/8 := by
    simp [tt_guess, uniform]
  have logarithm : Real.log (1/8 : ℝ) = -3 * Real.log 2 := by
    rw [show (1/8 : ℝ) = (2:ℝ)^(-3 : ℤ) by norm_num, Real.log_zpow]
    norm_num
  rw [tt_minimumEntropy, guess, logarithm]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
