import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory

/-! ## HKDSE 2026 M2 Question 10 -/

lemma q10_sin_pos {x : ℝ} (hx : x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3)) :
    0 < Real.sin x := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1])
    (by linarith [Real.pi_pos, hx.2])

lemma q10_cos_pos {x : ℝ} (hx : x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3)) :
    0 < Real.cos x := by
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, hx.1], by linarith [Real.pi_pos, hx.2]⟩

lemma q10_tan_pos {x : ℝ} (hx : x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3)) :
    0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (q10_sin_pos hx) (q10_cos_pos hx)

/-! ### Q10(a): Evaluate ∫_{π/6}^{π/3} cos(2x) ln(tan x) dx using integration by parts -/

theorem m2_2026_q10a :
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos (2 * x) * Real.log (Real.tan x) =
      Real.sqrt 3 * Real.log 3 / 4 - Real.pi / 6 := by
  -- u(x) = ln(tan x), u'(x) = sec²(x) / tan(x)
  -- u(x) = ln(tan x), u'(x) = sec²(x) / tan(x)
  have hu : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
      HasDerivAt (fun t : ℝ => Real.log (Real.tan t))
        ((1 / Real.cos x ^ 2) / Real.tan x) x := by
    intro x hx
    have hcos : Real.cos x ≠ 0 := (q10_cos_pos hx).ne'
    have htan : Real.tan x ≠ 0 := (q10_tan_pos hx).ne'
    have htan_deriv : HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
      have hdiv := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcos
      have hval : (Real.cos x * Real.cos x - Real.sin x * -Real.sin x) / Real.cos x ^ 2 =
          1 / Real.cos x ^ 2 := by
        have hpyth := Real.sin_sq_add_cos_sq x
        field_simp [hcos]
        linarith
      rw [hval] at hdiv
      exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall Real.tan_eq_sin_div_cos)
    exact htan_deriv.log htan
  -- v(x) = sin(2x) / 2, v'(x) = cos(2x)
  have hv : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
      HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 2) (Real.cos (2 * x)) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    convert h2.sin.div_const 2 using 1
    ring
  have hu' : IntervalIntegrable (fun x : ℝ => (1 / Real.cos x ^ 2) / Real.tan x)
      volume (Real.pi / 6) (Real.pi / 3) := by
    apply ContinuousOn.intervalIntegrable
    have htan_cont : ContinuousOn Real.tan (Set.uIcc (Real.pi / 6) (Real.pi / 3)) :=
      (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
        fun x hx => (q10_cos_pos hx).ne').congr fun x _ => Real.tan_eq_sin_div_cos x
    exact (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (q10_cos_pos hx).ne').div htan_cont
      fun x hx => (q10_tan_pos hx).ne'
  have hv' : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x))
      volume (Real.pi / 6) (Real.pi / 3) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  -- Boundary trig values at π/3 and π/6
  have hsin23 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin26 : Real.sin (2 * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have htan3 : Real.tan (Real.pi / 3) = Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
    field_simp [hsq3]
  have hbdry :
      Real.sin (2 * (Real.pi / 3)) / 2 * Real.log (Real.tan (Real.pi / 3)) -
        Real.sin (2 * (Real.pi / 6)) / 2 * Real.log (Real.tan (Real.pi / 6)) =
      (Real.sqrt 3 / 4) * Real.log (Real.sqrt 3 / (1 / Real.sqrt 3)) := by
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [hsin23, hsin26, htan3, htan6, Real.log_div hsq3 (by positivity)]
    ring
  have hratio : Real.sqrt 3 / (1 / Real.sqrt 3) = 3 := by
    rw [div_div_eq_mul_div, div_one, Real.mul_self_sqrt (by norm_num)]
  calc
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos (2 * x) * Real.log (Real.tan x)
        = ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.log (Real.tan x) * Real.cos (2 * x) :=
          intervalIntegral.integral_congr fun x _ => mul_comm _ _
    _ = (Real.sin (2 * (Real.pi / 3)) / 2 * Real.log (Real.tan (Real.pi / 3)) -
          Real.sin (2 * (Real.pi / 6)) / 2 * Real.log (Real.tan (Real.pi / 6))) -
        ∫ x in (Real.pi / 6)..(Real.pi / 3),
          (Real.sin (2 * x) / 2) * ((1 / Real.cos x ^ 2) / Real.tan x) := by
          rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
          have hcomm :
              ∫ x in (Real.pi / 6)..(Real.pi / 3),
                ((1 / Real.cos x ^ 2) / Real.tan x) * (Real.sin (2 * x) / 2) =
              ∫ x in (Real.pi / 6)..(Real.pi / 3),
                (Real.sin (2 * x) / 2) * ((1 / Real.cos x ^ 2) / Real.tan x) :=
            intervalIntegral.integral_congr fun x _ => mul_comm _ _
          rw [hcomm]
          ring
    _ = (Real.sqrt 3 / 4) * Real.log (Real.sqrt 3 / (1 / Real.sqrt 3)) -
        ∫ x in (Real.pi / 6)..(Real.pi / 3),
          (Real.sin (2 * x) / 2) * (1 / (Real.sin x * Real.cos x)) := by
          rw [hbdry]
          congr 1
          refine intervalIntegral.integral_congr fun x hx => ?_
          have hsin : Real.sin x ≠ 0 := (q10_sin_pos hx).ne'
          have hcos : Real.cos x ≠ 0 := (q10_cos_pos hx).ne'
          rw [Real.tan_eq_sin_div_cos]
          field_simp [hsin, hcos]
    _ = (Real.sqrt 3 / 4) * Real.log 3 -
        ∫ _x in (Real.pi / 6)..(Real.pi / 3), (1 : ℝ) := by
          rw [hratio]
          congr 1
          refine intervalIntegral.integral_congr fun x hx => ?_
          have hsin : Real.sin x ≠ 0 := (q10_sin_pos hx).ne'
          have hcos : Real.cos x ≠ 0 := (q10_cos_pos hx).ne'
          rw [Real.sin_two_mul]
          field_simp [hsin, hcos]
    _ = (Real.sqrt 3 / 4) * Real.log 3 - (Real.pi / 3 - Real.pi / 6) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    _ = Real.sqrt 3 * Real.log 3 / 4 - Real.pi / 6 := by
          ring


/-! ### Q10(b): Symmetry identity and evaluation of ∫_{π/6}^{π/3} cos²x ln(tan x) dx -/

lemma q10_log_tan_continuousOn :
    ContinuousOn (fun x : ℝ => Real.log (Real.tan x))
      (Set.uIcc (Real.pi / 6) (Real.pi / 3)) := by
  have htan_cont : ContinuousOn Real.tan (Set.uIcc (Real.pi / 6) (Real.pi / 3)) :=
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
      fun x hx => (q10_cos_pos hx).ne').congr fun x _ => Real.tan_eq_sin_div_cos x
  exact htan_cont.log fun x hx => (q10_tan_pos hx).ne'

/-- Q10(b) Part 1: ∫_{π/6}^{π/3} cos²x ln(tan x) dx = -∫_{π/6}^{π/3} sin²x ln(tan x) dx. -/
theorem m2_2026_q10b_eq :
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x) =
      -(∫ x in (Real.pi / 6)..(Real.pi / 3), Real.sin x ^ 2 * Real.log (Real.tan x)) := by
  have hsub :
      ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x) =
        ∫ u in (Real.pi / 6)..(Real.pi / 3),
          Real.cos (Real.pi / 2 - u) ^ 2 * Real.log (Real.tan (Real.pi / 2 - u)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => Real.cos x ^ 2 * Real.log (Real.tan x))
      (a := Real.pi / 6) (b := Real.pi / 3) (Real.pi / 2)
    rw [show Real.pi / 2 - Real.pi / 3 = Real.pi / 6 by ring,
        show Real.pi / 2 - Real.pi / 6 = Real.pi / 3 by ring] at h
    exact h.symm
  calc
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x)
        = ∫ u in (Real.pi / 3)..(Real.pi / 6),
            Real.cos (Real.pi / 2 - u) ^ 2 * Real.log (Real.tan (Real.pi / 2 - u)) * (-1) := by
          rw [hsub, intervalIntegral.integral_symm (Real.pi / 6) (Real.pi / 3)]
          simp only [mul_neg_one, intervalIntegral.integral_neg, neg_neg]
    _ = ∫ u in (Real.pi / 6)..(Real.pi / 3),
          Real.sin u ^ 2 * Real.log (1 / Real.tan u) := by
          rw [intervalIntegral.integral_symm (Real.pi / 6) (Real.pi / 3)]
          simp only [mul_neg_one, intervalIntegral.integral_neg, neg_neg]
          refine intervalIntegral.integral_congr fun u _ => ?_
          rw [Real.cos_pi_div_two_sub, Real.tan_eq_sin_div_cos,
              Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
              Real.tan_eq_sin_div_cos, one_div_div]
    _ = ∫ x in (Real.pi / 6)..(Real.pi / 3),
          Real.sin x ^ 2 * Real.log ((Real.tan x)⁻¹) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [one_div]
    _ = -(∫ x in (Real.pi / 6)..(Real.pi / 3), Real.sin x ^ 2 * Real.log (Real.tan x)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [Real.log_inv]
          ring

/-- Q10(b) Part 2: Evaluate ∫_{π/6}^{π/3} cos²x ln(tan x) dx = √3 ln 3 / 8 - π / 12. -/
theorem m2_2026_q10b :
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x) =
      Real.sqrt 3 * Real.log 3 / 8 - Real.pi / 12 := by
  have hcos_int : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ 2 * Real.log (Real.tan x))
      volume (Real.pi / 6) (Real.pi / 3) :=
    ((Real.continuous_cos.continuousOn.pow 2).mul q10_log_tan_continuousOn).intervalIntegrable
  have hsin_int : IntervalIntegrable
      (fun x : ℝ => Real.sin x ^ 2 * Real.log (Real.tan x))
      volume (Real.pi / 6) (Real.pi / 3) :=
    ((Real.continuous_sin.continuousOn.pow 2).mul q10_log_tan_continuousOn).intervalIntegrable
  have h2 :
      ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos (2 * x) * Real.log (Real.tan x) =
        2 * ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x) := by
    calc
      ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos (2 * x) * Real.log (Real.tan x)
          = ∫ x in (Real.pi / 6)..(Real.pi / 3),
              (Real.cos x ^ 2 - Real.sin x ^ 2) * Real.log (Real.tan x) := by
            refine intervalIntegral.integral_congr fun x _ => ?_
            have hcos2 : Real.cos (2 * x) = Real.cos x ^ 2 - Real.sin x ^ 2 := by
              rw [Real.cos_two_mul]
              linarith [Real.sin_sq_add_cos_sq x]
            rw [hcos2]
      _ = (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x)) -
          (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.sin x ^ 2 * Real.log (Real.tan x)) := by
            rw [← intervalIntegral.integral_sub hcos_int hsin_int]
            refine intervalIntegral.integral_congr fun x _ => ?_
            ring
      _ = 2 * ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x) := by
            rw [m2_2026_q10b_eq]
            ring
  calc
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x)
        = (1 / 2) * ∫ x in (Real.pi / 6)..(Real.pi / 3),
            Real.cos (2 * x) * Real.log (Real.tan x) := by
          rw [h2]
          ring
    _ = (1 / 2) * (Real.sqrt 3 * Real.log 3 / 4 - Real.pi / 6) := by
          rw [m2_2026_q10a]
    _ = Real.sqrt 3 * Real.log 3 / 8 - Real.pi / 12 := by
          ring


/-! ### Q10(c): Express ∫_{π/6}^{π/3} cos²x ln(k tan x) dx in terms of k (k > 0) -/

theorem m2_2026_q10c {k : ℝ} (hk : 0 < k) :
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (k * Real.tan x) =
      (Real.pi / 12) * (Real.log k - 1) + Real.sqrt 3 * Real.log 3 / 8 := by
  have hcos_logk_int : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ 2 * Real.log k)
      volume (Real.pi / 6) (Real.pi / 3) :=
    ((Real.continuous_cos.pow 2).mul continuous_const).intervalIntegrable _ _
  have hcos_logtan_int : IntervalIntegrable
      (fun x : ℝ => Real.cos x ^ 2 * Real.log (Real.tan x))
      volume (Real.pi / 6) (Real.pi / 3) :=
    ((Real.continuous_cos.continuousOn.pow 2).mul q10_log_tan_continuousOn).intervalIntegrable
  -- Antiderivative of 1 + cos(2x) is x + sin(2x) / 2
  have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
      HasDerivAt (fun t : ℝ => t + Real.sin (2 * t) / 2) (1 + Real.cos (2 * x)) x := by
    intro x _
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 2) (Real.cos (2 * x)) x := by
      convert h2.sin.div_const 2 using 1
      ring
    exact (hasDerivAt_id x).add hsin
  have h1cos_int : IntervalIntegrable
      (fun x : ℝ => 1 + Real.cos (2 * x))
      volume (Real.pi / 6) (Real.pi / 3) :=
    (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hftc :
      ∫ x in (Real.pi / 6)..(Real.pi / 3), (1 + Real.cos (2 * x)) =
        (Real.pi / 3 + Real.sin (2 * (Real.pi / 3)) / 2) -
        (Real.pi / 6 + Real.sin (2 * (Real.pi / 6)) / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h1cos_int
  have hsin23 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin26 : Real.sin (2 * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  calc
    ∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (k * Real.tan x)
        = ∫ x in (Real.pi / 6)..(Real.pi / 3),
            Real.cos x ^ 2 * (Real.log k + Real.log (Real.tan x)) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Real.log_mul hk.ne' (q10_tan_pos hx).ne']
    _ = Real.log k * (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2) +
        (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x)) := by
          have hsplit :
              ∫ x in (Real.pi / 6)..(Real.pi / 3),
                Real.cos x ^ 2 * (Real.log k + Real.log (Real.tan x)) =
              (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log k) +
              (∫ x in (Real.pi / 6)..(Real.pi / 3), Real.cos x ^ 2 * Real.log (Real.tan x)) := by
            rw [← intervalIntegral.integral_add hcos_logk_int hcos_logtan_int]
            refine intervalIntegral.integral_congr fun x _ => ?_
            ring
          rw [hsplit, ← intervalIntegral.integral_const_mul]
          congr 1
          exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
    _ = Real.log k * (∫ x in (Real.pi / 6)..(Real.pi / 3), (1 + Real.cos (2 * x)) / 2) +
        (Real.sqrt 3 * Real.log 3 / 8 - Real.pi / 12) := by
          rw [m2_2026_q10b]
          congr 2
          refine intervalIntegral.integral_congr fun x _ => ?_
          linarith [Real.cos_two_mul x]
    _ = (Real.log k / 2) *
          ((Real.pi / 3 + Real.sin (2 * (Real.pi / 3)) / 2) -
           (Real.pi / 6 + Real.sin (2 * (Real.pi / 6)) / 2)) +
        (Real.sqrt 3 * Real.log 3 / 8 - Real.pi / 12) := by
          rw [intervalIntegral.integral_div, hftc]
          ring
    _ = (Real.log k / 2) * (Real.pi / 3 - Real.pi / 6) +
        (Real.sqrt 3 * Real.log 3 / 8 - Real.pi / 12) := by
          rw [hsin23, hsin26]
          ring
    _ = (Real.pi / 12) * (Real.log k - 1) + Real.sqrt 3 * Real.log 3 / 8 := by
          ring


/-! ### Q10(d): Evaluate ∫₀^(ln 3) (x e^x) / (e^(2x) + 3)² dx -/

theorem m2_2026_q10d :
    ∫ x in (0 : ℝ)..(Real.log 3),
        x * Real.exp x / (Real.exp (2 * x) + 3) ^ 2 =
      Real.sqrt 3 * Real.pi / 216 * (Real.log 3 - 2) + Real.log 3 / 24 := by
  let g : ℝ → ℝ := fun u => Real.log (Real.sqrt 3 * Real.tan u)
  let g' : ℝ → ℝ := fun u => (Real.sqrt 3 * (1 / Real.cos u ^ 2)) / (Real.sqrt 3 * Real.tan u)
  let f : ℝ → ℝ := fun x => x * Real.exp x / (Real.exp (2 * x) + 3) ^ 2
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  -- Boundary values: g(π/6) = 0, g(π/3) = ln 3
  have hg6 : g (Real.pi / 6) = 0 := by
    have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
      field_simp [hsq3_pos.ne']
    simp [g, htan6]
  have hg3 : g (Real.pi / 3) = Real.log 3 := by
    have htan3 : Real.tan (Real.pi / 3) = Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_three, Real.cos_pi_div_three]
      ring
    simp [g, htan3, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  -- Derivative g'(u) = (√3 sec² u) / (√3 tan u) on [π/6, π/3]
  have hg : ∀ u ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3), HasDerivAt g (g' u) u := by
    intro u hu
    have hcos : Real.cos u ≠ 0 := (q10_cos_pos hu).ne'
    have htan : Real.tan u ≠ 0 := (q10_tan_pos hu).ne'
    have htan_deriv : HasDerivAt Real.tan (1 / Real.cos u ^ 2) u := by
      have hdiv := (Real.hasDerivAt_sin u).div (Real.hasDerivAt_cos u) hcos
      have hval : (Real.cos u * Real.cos u - Real.sin u * -Real.sin u) / Real.cos u ^ 2 =
          1 / Real.cos u ^ 2 := by
        have hpyth := Real.sin_sq_add_cos_sq u
        field_simp [hcos]
        linarith
      rw [hval] at hdiv
      exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall Real.tan_eq_sin_div_cos)
    exact (htan_deriv.const_mul (Real.sqrt 3)).log (mul_ne_zero hsq3_pos.ne' htan)
  -- Continuity of g' on [π/6, π/3] and f on ℝ
  have htan_cont : ContinuousOn Real.tan (Set.uIcc (Real.pi / 6) (Real.pi / 3)) :=
    (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn
      fun u hu => (q10_cos_pos hu).ne').congr fun u _ => Real.tan_eq_sin_div_cos u
  have hg'_cont : ContinuousOn g' (Set.uIcc (Real.pi / 6) (Real.pi / 3)) :=
    (continuousOn_const.mul (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
      fun u hu => pow_ne_zero 2 (q10_cos_pos hu).ne')).div
      (continuousOn_const.mul htan_cont)
      fun u hu => mul_ne_zero hsq3_pos.ne' (q10_tan_pos hu).ne'
  have hf_cont : Continuous f := by
    refine (continuous_id.mul Real.continuous_exp).div
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const).pow 2)
      fun x => pow_ne_zero 2 ?_
    positivity
  -- Substitution: ∫₀^(ln 3) f(x) dx = ∫_{π/6}^{π/3} f(g(u)) g'(u) du
  have hsub :
      ∫ x in (0 : ℝ)..(Real.log 3), f x =
        ∫ u in (Real.pi / 6)..(Real.pi / 3), f (g u) * g' u := by
    have h := intervalIntegral.integral_comp_mul_deriv hg hg'_cont hf_cont
    rw [hg6, hg3] at h
    exact h.symm
  -- Helper: 3 tan² u + 3 = 3 sec² u
  have hsec2 : ∀ u ∈ Set.uIcc (Real.pi / 6) (Real.pi / 3),
      3 * Real.tan u ^ 2 + 3 = 3 * (1 / Real.cos u ^ 2) := by
    intro u hu
    have hcos : Real.cos u ≠ 0 := (q10_cos_pos hu).ne'
    rw [Real.tan_eq_sin_div_cos]
    have hpyth := Real.sin_sq_add_cos_sq u
    field_simp [hcos]
    linarith
  calc
    ∫ x in (0 : ℝ)..(Real.log 3), x * Real.exp x / (Real.exp (2 * x) + 3) ^ 2
        = ∫ u in (Real.pi / 6)..(Real.pi / 3),
            Real.log (Real.sqrt 3 * Real.tan u) * (Real.sqrt 3 * Real.tan u) /
              (3 * Real.tan u ^ 2 + 3) ^ 2 *
              ((Real.sqrt 3 * (1 / Real.cos u ^ 2)) / (Real.sqrt 3 * Real.tan u)) := by
          rw [hsub]
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hpos : 0 < Real.sqrt 3 * Real.tan u := mul_pos hsq3_pos (q10_tan_pos hu)
          have hexp1 : Real.exp (g u) = Real.sqrt 3 * Real.tan u := Real.exp_log hpos
          have hexp2 : Real.exp (2 * g u) = 3 * Real.tan u ^ 2 := by
            rw [two_mul, Real.exp_add, hexp1]
            have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
            nlinarith
          simp only [f, g', hexp1, hexp2]
          rfl
    _ = ∫ u in (Real.pi / 6)..(Real.pi / 3),
          Real.log (Real.sqrt 3 * Real.tan u) * (Real.sqrt 3 * (1 / Real.cos u ^ 2)) /
            (3 * (1 / Real.cos u ^ 2)) ^ 2 := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have htan : Real.tan u ≠ 0 := (q10_tan_pos hu).ne'
          have hcos : Real.cos u ≠ 0 := (q10_cos_pos hu).ne'
          rw [hsec2 u hu]
          field_simp [hsq3_pos.ne', htan, hcos]
    _ = (Real.sqrt 3 / 9) *
          ∫ u in (Real.pi / 6)..(Real.pi / 3),
            Real.cos u ^ 2 * Real.log (Real.sqrt 3 * Real.tan u) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hcos : Real.cos u ≠ 0 := (q10_cos_pos hu).ne'
          field_simp [hcos]
          ring
    _ = (Real.sqrt 3 / 9) *
          ((Real.pi / 12) * (Real.log (Real.sqrt 3) - 1) +
            Real.sqrt 3 * Real.log 3 / 8) := by
          rw [m2_2026_q10c hsq3_pos]
    _ = (Real.sqrt 3 * Real.pi / 108) * (Real.log 3 / 2 - 1) + Real.log 3 / 24 := by
          rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          linear_combination (Real.log 3 / 72) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    _ = Real.sqrt 3 * Real.pi / 216 * (Real.log 3 - 2) + Real.log 3 / 24 := by
          ring
