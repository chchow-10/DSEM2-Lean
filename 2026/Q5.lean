import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-- The function g(x) = x²(aˣ - a²ˣ) / (1 + a³ˣ) -/
noncomputable def g (a x : ℝ) : ℝ :=
  x ^ 2 * (a ^ x - a ^ (2 * x)) / (1 + a ^ (3 * x))

/-- Q5(a): Prove that g(x) is an odd function for a > 0 -/
theorem m2_2026_q5a (a : ℝ) (ha : 0 < a) (x : ℝ) :
    g a (-x) = -g a x := by
  have h_pos : 0 < a ^ (3 * x) := Real.rpow_pos_of_pos ha (3 * x)
  have h_ne : a ^ (3 * x) ≠ 0 := ne_of_gt h_pos
  have h1 : a ^ (-x) * a ^ (3 * x) = a ^ (2 * x) := by
    rw [← Real.rpow_add ha, show -x + 3 * x = 2 * x by ring]
  have h2 : a ^ (-2 * x) * a ^ (3 * x) = a ^ x := by
    rw [← Real.rpow_add ha, show -2 * x + 3 * x = x by ring]
  have h3 : a ^ (-3 * x) * a ^ (3 * x) = 1 := by
    rw [← Real.rpow_add ha, show -3 * x + 3 * x = 0 by ring, Real.rpow_zero]
  calc
    g a (-x)
      = (-x) ^ 2 * (a ^ (-x) - a ^ (2 * -x)) / (1 + a ^ (3 * -x)) := rfl
    _ = x ^ 2 * (a ^ (-x) - a ^ (-2 * x)) / (1 + a ^ (-3 * x)) := by
        ring_nf
    _ = (x ^ 2 * (a ^ (-x) - a ^ (-2 * x)) * a ^ (3 * x)) /
        ((1 + a ^ (-3 * x)) * a ^ (3 * x)) := by
        rw [mul_div_mul_right _ _ h_ne]
    _ = (x ^ 2 * (a ^ (-x) * a ^ (3 * x) - a ^ (-2 * x) * a ^ (3 * x))) /
        (a ^ (3 * x) + a ^ (-3 * x) * a ^ (3 * x)) := by
        ring
    _ = x ^ 2 * (a ^ (2 * x) - a ^ x) / (a ^ (3 * x) + 1) := by
        rw [h1, h2, h3]
    _ = -(x ^ 2 * (a ^ x - a ^ (2 * x)) / (1 + a ^ (3 * x))) := by
        ring
    _ = -g a x := rfl


/-- Helper: The integral of any odd function over [-a, a] is 0 -/
lemma integral_odd_eq_zero {f : ℝ → ℝ} (h_odd : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  have h1 : ∫ x in (-a)..a, f (-x) = ∫ x in (-a)..a, f x := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have h2 : ∫ x in (-a)..a, f (-x) = -(∫ x in (-a)..a, f x) := by
    simp_rw [h_odd]
    exact intervalIntegral.integral_neg
  linarith

/-- Q5(b): Evaluate ∫_{-2026}^{2026} (2^{x+2} x² - 4^{x+1} x² + 8^x) / (1 + 8^x) dx = 2026 -/
theorem m2_2026_q5b :
    ∫ x in (-2026 : ℝ)..2026,
      ((2 : ℝ) ^ (x + 2) * x ^ 2 - (4 : ℝ) ^ (x + 1) * x ^ 2 + (8 : ℝ) ^ x) /
        (1 + (8 : ℝ) ^ x) = 2026 := by
  -- 1. Rewrite the integrand as 4 * g 2 x + 8^x / (1 + 8^x)
  have h_split : ∀ x : ℝ,
      ((2 : ℝ) ^ (x + 2) * x ^ 2 - (4 : ℝ) ^ (x + 1) * x ^ 2 + (8 : ℝ) ^ x) /
        (1 + (8 : ℝ) ^ x) =
      4 * g 2 x + (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x) := by
    intro x
    have h2 : (2 : ℝ) ^ (x + 2) = 4 * (2 : ℝ) ^ x := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
      ring
    have h4 : (4 : ℝ) ^ (x + 1) = 4 * (2 : ℝ) ^ (2 * x) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_one,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have h8 : (8 : ℝ) ^ x = (2 : ℝ) ^ (3 * x) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [g, h2, h4, h8]
    ring
  simp_rw [h_split]
  -- 2. Split the integral (both terms are continuous, hence interval integrable)
  have h_int1 : IntervalIntegrable (fun x : ℝ => 4 * g 2 x) MeasureTheory.volume (-2026) 2026 := by
    apply Continuous.intervalIntegrable
    unfold g
    have h2 : Continuous (fun x : ℝ => (2 : ℝ) ^ x) :=
      Real.continuous_const_rpow (by norm_num)
    have h2_2 : Continuous (fun x : ℝ => (2 : ℝ) ^ (2 * x)) :=
      h2.comp (continuous_const.mul continuous_id)
    have h2_3 : Continuous (fun x : ℝ => (2 : ℝ) ^ (3 * x)) :=
      h2.comp (continuous_const.mul continuous_id)
    refine continuous_const.mul
      (((continuous_id.pow 2).mul (h2.sub h2_2)).div (continuous_const.add h2_3) ?_)
    intro x
    change 1 + (2 : ℝ) ^ (3 * x) ≠ 0
    positivity
  have h_int2 : IntervalIntegrable (fun x : ℝ => (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x))
      MeasureTheory.volume (-2026) 2026 := by
    apply Continuous.intervalIntegrable
    have h8 : Continuous (fun x : ℝ => (8 : ℝ) ^ x) :=
      Real.continuous_const_rpow (by norm_num)
    refine h8.div (continuous_const.add h8) ?_
    intro x
    change 1 + (8 : ℝ) ^ x ≠ 0
    positivity
  have h_int2 : IntervalIntegrable (fun x : ℝ => (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x))
      MeasureTheory.volume (-2026) 2026 := by
    apply Continuous.intervalIntegrable
    have h8 : Continuous (fun x : ℝ => (8 : ℝ) ^ x) :=
      Real.continuous_const_rpow (by norm_num)
    refine h8.div (continuous_const.add h8) ?_
    intro x
    positivity
  have h_int2 : IntervalIntegrable (fun x : ℝ => (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x))
      MeasureTheory.volume (-2026) 2026 := by
    apply Continuous.intervalIntegrable
    have h8 : Continuous (fun x : ℝ => (8 : ℝ) ^ x) :=
      Real.continuous_const_rpow (by norm_num)
    exact h8.div (continuous_const.add h8) (fun x => by positivity)
  have h_int2 : IntervalIntegrable (fun x : ℝ => (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x))
      MeasureTheory.volume (-2026) 2026 := by
    apply Continuous.intervalIntegrable
    have h8 : Continuous (fun x : ℝ => (8 : ℝ) ^ x) :=
      Real.continuous_const_rpow (by norm_num)
    exact h8.div (continuous_const.add h8) (fun x => by positivity)
  rw [intervalIntegral.integral_add h_int1 h_int2]
  -- 3. First integral is 0 by Q5(a) (g 2 is odd)
  have h_first : ∫ x in (-2026 : ℝ)..2026, 4 * g 2 x = 0 := by
    rw [intervalIntegral.integral_const_mul,
        integral_odd_eq_zero (m2_2026_q5a 2 (by norm_num)), mul_zero]
  -- 4. Second integral via FTC: antiderivative F(x) = ln(1 + 8^x) / ln 8
  have h_log8_ne : Real.log 8 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  let F : ℝ → ℝ := fun x => Real.log (1 + (8 : ℝ) ^ x) / Real.log 8
  have h_deriv : ∀ x ∈ Set.uIcc (-2026 : ℝ) 2026,
      HasDerivAt F ((8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (8 : ℝ) ^ t) ((8 : ℝ) ^ x * Real.log 8) x := by
      simpa [mul_comm] using (hasDerivAt_id x).const_rpow (by norm_num : (0 : ℝ) < 8)
    have h2 : HasDerivAt (fun t : ℝ => 1 + (8 : ℝ) ^ t) ((8 : ℝ) ^ x * Real.log 8) x :=
      h1.const_add 1
    have h3 : HasDerivAt (fun t : ℝ => Real.log (1 + (8 : ℝ) ^ t))
        ((8 : ℝ) ^ x * Real.log 8 / (1 + (8 : ℝ) ^ x)) x :=
      h2.log (by positivity)
    have h4 := h3.div_const (Real.log 8)
    convert h4 using 1
    field_simp [h_log8_ne]
  have h_second : ∫ x in (-2026 : ℝ)..2026, (8 : ℝ) ^ x / (1 + (8 : ℝ) ^ x) = 2026 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int2]
    have h_pos : (0 : ℝ) < (8 : ℝ) ^ (2026 : ℝ) := by positivity
    have h_inv : 1 + (8 : ℝ) ^ (-2026 : ℝ) = (1 + (8 : ℝ) ^ (2026 : ℝ)) / (8 : ℝ) ^ (2026 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
      field_simp [ne_of_gt h_pos]
      ring
    calc
      F 2026 - F (-2026)
        = (Real.log (1 + (8 : ℝ) ^ (2026 : ℝ)) -
            Real.log (1 + (8 : ℝ) ^ (-2026 : ℝ))) / Real.log 8 := by
          simp only [F]; ring
      _ = (Real.log (1 + (8 : ℝ) ^ (2026 : ℝ)) -
            Real.log ((1 + (8 : ℝ) ^ (2026 : ℝ)) / (8 : ℝ) ^ (2026 : ℝ))) / Real.log 8 := by
          rw [h_inv]
      _ = (Real.log (1 + (8 : ℝ) ^ (2026 : ℝ)) -
            (Real.log (1 + (8 : ℝ) ^ (2026 : ℝ)) - Real.log ((8 : ℝ) ^ (2026 : ℝ)))) / Real.log 8 := by
          rw [Real.log_div (by positivity) (ne_of_gt h_pos)]
      _ = Real.log ((8 : ℝ) ^ (2026 : ℝ)) / Real.log 8 := by
          ring
      _ = (2026 * Real.log 8) / Real.log 8 := by
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 8)]
      _ = 2026 := by
          exact mul_div_cancel_right₀ 2026 h_log8_ne
  rw [h_first, h_second, zero_add]
