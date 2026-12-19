import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory

/-- Q7(a)(i): ∫ x √(x² + a) dx = (1 / 3) (x² + a)^(3 / 2) + C,
    proved via u-substitution u = x² + a (du = 2x dx) and the power rule. -/
theorem m2_2026_q7a_i {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    ∫ t in b..x, t * Real.sqrt (t ^ 2 + a) =
      (1 / 3) * (x ^ 2 + a) ^ (3 / 2 : ℝ) - (1 / 3) * (b ^ 2 + a) ^ (3 / 2 : ℝ) := by
  calc
    ∫ t in b..x, t * Real.sqrt (t ^ 2 + a)
        = ∫ t in b..x, (1 / 2 : ℝ) * (Real.sqrt (t ^ 2 + a) * (2 * t)) :=
          intervalIntegral.integral_congr fun t _ => by ring
    _ = (1 / 2 : ℝ) * ∫ t in b..x, Real.sqrt (t ^ 2 + a) * (2 * t) := by
          rw [intervalIntegral.integral_const_mul]
    -- Let u = t² + a, du = 2t dt
    _ = (1 / 2 : ℝ) * ∫ u in (b ^ 2 + a)..(x ^ 2 + a), Real.sqrt u := by
          congr 1
          have hderiv : ∀ t ∈ Set.uIcc b x,
              HasDerivAt (fun s : ℝ => s ^ 2 + a) (2 * t) t := by
            intro t _
            simpa using (hasDerivAt_pow 2 t).add_const a
          have hf' : ContinuousOn (fun t : ℝ => 2 * t) (Set.uIcc b x) :=
            (continuous_const.mul continuous_id).continuousOn
          exact intervalIntegral.integral_comp_mul_deriv hderiv hf' Real.continuous_sqrt
    _ = (1 / 2 : ℝ) * ∫ u in (b ^ 2 + a)..(x ^ 2 + a), u ^ (1 / 2 : ℝ) := by
          simp_rw [Real.sqrt_eq_rpow]
    -- Power rule: ∫ u^(1/2) du = (2/3) u^(3/2)
    _ = (1 / 2 : ℝ) *
          (((x ^ 2 + a) ^ ((1 / 2 : ℝ) + 1) - (b ^ 2 + a) ^ ((1 / 2 : ℝ) + 1)) /
            ((1 / 2 : ℝ) + 1)) := by
          rw [integral_rpow (Or.inl (by norm_num))]
    _ = (1 / 3) * (x ^ 2 + a) ^ (3 / 2 : ℝ) - (1 / 3) * (b ^ 2 + a) ^ (3 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
          ring

/-- Q7(a)(ii): ∫ (1 / (x + √(x² + a)))² dx = 2x³/(3a²) - 2(x² + a)^(3/2)/(3a²) + x/a + C,
    proved by rationalizing the denominator and integrating term-by-term using (a)(i). -/
theorem m2_2026_q7a_ii {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    ∫ t in b..x, (1 / (t + Real.sqrt (t ^ 2 + a))) ^ 2 =
      (2 * x ^ 3 / (3 * a ^ 2) - 2 * (x ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + x / a) -
      (2 * b ^ 3 / (3 * a ^ 2) - 2 * (b ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + b / a) := by
  -- 1. Rationalize the integrand: multiply by (t - √(t² + a)) / (t - √(t² + a))
  have h_rat : ∀ t : ℝ, (1 / (t + Real.sqrt (t ^ 2 + a))) ^ 2 =
      (1 / a ^ 2) * (2 * t ^ 2 - 2 * (t * Real.sqrt (t ^ 2 + a)) + a) := by
    intro t
    have hsq : Real.sqrt (t ^ 2 + a) ^ 2 = t ^ 2 + a := Real.sq_sqrt (by positivity)
    have hden2 : t - Real.sqrt (t ^ 2 + a) ≠ 0 := by
      intro h0
      have : Real.sqrt (t ^ 2 + a) ^ 2 = t ^ 2 := by
        rw [show Real.sqrt (t ^ 2 + a) = t by linarith]
      linarith
    calc
      (1 / (t + Real.sqrt (t ^ 2 + a))) ^ 2
          = (1 / (t + Real.sqrt (t ^ 2 + a)) *
              ((t - Real.sqrt (t ^ 2 + a)) / (t - Real.sqrt (t ^ 2 + a)))) ^ 2 := by
            rw [div_self hden2, mul_one]
      _ = (t ^ 2 - 2 * t * Real.sqrt (t ^ 2 + a) + (t ^ 2 + a)) /
            (t ^ 2 - (t ^ 2 + a)) ^ 2 := by
            have h1 : (t + Real.sqrt (t ^ 2 + a)) * (t - Real.sqrt (t ^ 2 + a)) =
                t ^ 2 - (t ^ 2 + a) := by
              linear_combination -hsq
            have h2 : (t - Real.sqrt (t ^ 2 + a)) ^ 2 =
                t ^ 2 - 2 * t * Real.sqrt (t ^ 2 + a) + (t ^ 2 + a) := by
              linear_combination hsq
            rw [div_mul_div_comm, one_mul, h1, div_pow, h2]
      _ = (1 / a ^ 2) * (2 * t ^ 2 - 2 * (t * Real.sqrt (t ^ 2 + a)) + a) := by
            have h_sub : (t ^ 2 - (t ^ 2 + a)) ^ 2 = a ^ 2 := by ring
            rw [h_sub]
            field_simp [ha.ne']
            ring
  -- 2. Integrability of each term for splitting the integral
  have hi1 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume b x :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable b x
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * (t * Real.sqrt (t ^ 2 + a))) volume b x :=
    (continuous_const.mul (continuous_id.mul
      (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))).intervalIntegrable b x
  have hi3 : IntervalIntegrable (fun _ : ℝ => a) volume b x :=
    continuous_const.intervalIntegrable b x
  -- 3. Elementary integrals for t² and constant a
  have h_x2 : ∫ t in b..x, t ^ 2 = (x ^ 3 - b ^ 3) / 3 := by
    rw [integral_pow]
    norm_num
  have h_a : ∫ _ in b..x, a = a * (x - b) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  -- 4. Integrate term-by-term and apply Q7(a)(i)
  calc
    ∫ t in b..x, (1 / (t + Real.sqrt (t ^ 2 + a))) ^ 2
        = ∫ t in b..x, (1 / a ^ 2) * (2 * t ^ 2 - 2 * (t * Real.sqrt (t ^ 2 + a)) + a) :=
          intervalIntegral.integral_congr fun t _ => h_rat t
    _ = (1 / a ^ 2) * ∫ t in b..x, (2 * t ^ 2 - 2 * (t * Real.sqrt (t ^ 2 + a)) + a) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (1 / a ^ 2) * ((∫ t in b..x, 2 * t ^ 2) -
          (∫ t in b..x, 2 * (t * Real.sqrt (t ^ 2 + a))) + ∫ _ in b..x, a) := by
          rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
              intervalIntegral.integral_sub hi1 hi2]
    _ = (1 / a ^ 2) * (2 * (∫ t in b..x, t ^ 2) -
          2 * (∫ t in b..x, t * Real.sqrt (t ^ 2 + a)) + ∫ _ in b..x, a) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = (1 / a ^ 2) * (2 * ((x ^ 3 - b ^ 3) / 3) -
          2 * ((1 / 3) * (x ^ 2 + a) ^ (3 / 2 : ℝ) - (1 / 3) * (b ^ 2 + a) ^ (3 / 2 : ℝ)) +
          a * (x - b)) := by
          rw [h_x2, m2_2026_q7a_i ha b x, h_a]
    _ = (2 * x ^ 3 / (3 * a ^ 2) - 2 * (x ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + x / a) -
        (2 * b ^ 3 / (3 * a ^ 2) - 2 * (b ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + b / a) := by
          field_simp [ha.ne']
          ring

/-- Indefinite integral form with explicit constant C for any basepoint b. -/
theorem m2_2026_q7a_ii_indef {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ,
      ∫ t in b..x, (1 / (t + Real.sqrt (t ^ 2 + a))) ^ 2 =
        2 * x ^ 3 / (3 * a ^ 2) - 2 * (x ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + x / a + C :=
  ⟨-(2 * b ^ 3 / (3 * a ^ 2) - 2 * (b ^ 2 + a) ^ (3 / 2 : ℝ) / (3 * a ^ 2) + b / a),
    fun x => by rw [m2_2026_q7a_ii ha b x]; ring⟩


/-- The function f(x) = x / (x³ + √(x⁶ + 36)) from Q7(b). -/
noncomputable def f7b (x : ℝ) : ℝ :=
  x / (x ^ 3 + Real.sqrt (x ^ 6 + 36))

/-- Q7(b): Volume of the solid of revolution = π ∫₀² (f(x))² dx = 20π / 729. -/
theorem m2_2026_q7b :
    Real.pi * ∫ x in (0 : ℝ)..2, (f7b x) ^ 2 = 20 * Real.pi / 729 := by
  -- Helper evaluations for (u² + 36)^(3/2) at u = 8 and u = 0
  have h100 : ((8 : ℝ) ^ 2 + 36) ^ (3 / 2 : ℝ) = 1000 := by
    rw [show (8 : ℝ) ^ 2 + 36 = (10 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    norm_num
  have h36 : ((0 : ℝ) ^ 2 + 36) ^ (3 / 2 : ℝ) = 216 := by
    rw [show (0 : ℝ) ^ 2 + 36 = (6 : ℝ) ^ (2 : ℕ) by norm_num,
        ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    norm_num
  -- Continuity of the u-integrand for substitution
  have hcont_u : Continuous (fun u : ℝ => (1 / (u + Real.sqrt (u ^ 2 + 36))) ^ 2) := by
    have hden_ne : ∀ u : ℝ, u + Real.sqrt (u ^ 2 + 36) ≠ 0 := by
      intro u h0
      have hsq : Real.sqrt (u ^ 2 + 36) ^ 2 = (-u) ^ 2 := by
        rw [show Real.sqrt (u ^ 2 + 36) = -u by linarith]
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    exact (continuous_const.div
      (continuous_id.add (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)))
      hden_ne).pow 2
  calc
    Real.pi * ∫ x in (0 : ℝ)..2, (f7b x) ^ 2
        = Real.pi * ∫ x in (0 : ℝ)..2,
            (1 / 3 : ℝ) * ((1 / (x ^ 3 + Real.sqrt ((x ^ 3) ^ 2 + 36))) ^ 2 * (3 * x ^ 2)) := by
          congr 1
          apply intervalIntegral.integral_congr
          intro x _
          simp only [f7b]
          rw [show x ^ 6 = (x ^ 3) ^ 2 by ring]
          ring
    _ = (Real.pi / 3) * ∫ x in (0 : ℝ)..2,
            (1 / (x ^ 3 + Real.sqrt ((x ^ 3) ^ 2 + 36))) ^ 2 * (3 * x ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
          ring
    -- Let u = x³, du = 3x² dx (limits: x = 0 ↦ u = 0, x = 2 ↦ u = 8)
    _ = (Real.pi / 3) * ∫ u in (0 : ℝ)..8, (1 / (u + Real.sqrt (u ^ 2 + 36))) ^ 2 := by
          congr 1
          have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
              HasDerivAt (fun s : ℝ => s ^ 3) (3 * x ^ 2) x := by
            intro x _
            simpa using hasDerivAt_pow 3 x
          have hf' : ContinuousOn (fun x : ℝ => 3 * x ^ 2) (Set.uIcc (0 : ℝ) 2) :=
            (continuous_const.mul (continuous_pow 2)).continuousOn
          have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hf' hcont_u
          simpa [show (0 : ℝ) ^ 3 = 0 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num] using hsub
    -- Apply Q7(a)(ii) with a = 36
    _ = (Real.pi / 3) *
          ((2 * (8 : ℝ) ^ 3 / (3 * 36 ^ 2) -
              2 * ((8 : ℝ) ^ 2 + 36) ^ (3 / 2 : ℝ) / (3 * 36 ^ 2) + 8 / 36) -
           (2 * (0 : ℝ) ^ 3 / (3 * 36 ^ 2) -
              2 * ((0 : ℝ) ^ 2 + 36) ^ (3 / 2 : ℝ) / (3 * 36 ^ 2) + 0 / 36)) := by
          rw [m2_2026_q7a_ii (by norm_num : (0 : ℝ) < 36) 0 8]
    _ = (Real.pi / 3) * (-7 / 243 - (-1 / 9)) := by
          rw [h100, h36]
          ring
    _ = 20 * Real.pi / 729 := by
          ring
