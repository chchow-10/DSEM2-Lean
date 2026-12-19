import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter Topology

noncomputable def firstPrinciple (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => limUnder (𝓝[≠] 0) (fun h => (f (x + h) - f x) / h)

noncomputable abbrev ln (x : ℝ) : ℝ := Real.log x

noncomputable def f (x : ℝ) : ℝ := x ^ 2 * ln x

/-- Standard M2 limit: lim_{u → 0} (1 + u)^(1 / u) = e -/
lemma tendsto_one_plus_rpow_inv :
    Tendsto (fun u : ℝ => (1 + u) ^ (1 / u)) (𝓝[≠] 0) (𝓝 (Real.exp 1)) := by
  -- Follows from (1 + u)^(1/u) = exp(ln(1 + u) / u) and ln'(1) = 1
  have hlog : Tendsto (fun u : ℝ => ln (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, ln] using
      (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
  have hexp := (Real.continuous_exp.tendsto 1).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with u hu
  have hpos : 0 < 1 + u := by linarith
  rw [Real.rpow_def_of_pos hpos, mul_one_div]; simp

/- Q1. Let f(x)=x^2 lnx , where x>0. Find f'(x) from first principles. -/
/- Goal: f'(x) = x + 2x lnx -/
theorem m2_2026_q1 (x : ℝ) (hx : 0 < x) :
    firstPrinciple f x = x + 2 * x * ln x := by
  have hx_ne : x ≠ 0 := hx.ne'
  -- Step 1–3: Rewrite the difference quotient near h = 0 (where x + h > 0 and h ≠ 0)
  have h_eq :
      (fun h : ℝ => (f (x + h) - f x) / h) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ => x * ln ((1 + h / x) ^ (x / h)) + 2 * x * ln (x + h) + h * ln (x + h)) := by
    have h_pos : ∀ᶠ h in 𝓝[≠] 0, 0 < x + h :=
      eventually_nhdsWithin_of_eventually_nhds
        ((continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds (by simpa)))
    filter_upwards [h_pos, self_mem_nhdsWithin] with h hxh hh
    have hh_ne : h ≠ 0 := hh
    have h1 : 0 < 1 + h / x := by
      have : 1 + h / x = (x + h) / x := by field_simp
      rw [this]
      exact div_pos hxh hx
    calc
      (f (x + h) - f x) / h = ((x+h)^2 * ln (x+h) - x^2 * ln x)/h := by unfold f; rfl
      _ = (x^2* ln (x+h)+2*x*h* ln (x+h)+h^2 * ln (x+h) - x^2 * ln x)/h := by ring
      _ = (x^2* (ln (x+h)-ln x)+2*x*h* ln (x+h)+h^2 * ln (x+h))/h := by ring
      _ = (x^2* (ln (x+h)-ln x))/h+2*x* ln (x+h) + h * ln (x+h) := by field_simp [hh]
      _ = (x^2* ln ((x+h)/x))/h+2*x* ln (x+h) + h * ln (x+h) := by unfold ln; rw [Real.log_div hxh.ne' hx_ne]
      _ = x * ln ((1 + h / x) ^ (x / h)) + 2 * x * ln (x + h) + h * ln (x + h) := by
        unfold ln; congr
        rw [add_div, div_self hx_ne, Real.log_rpow h1]; ring

  -- Step 4–5: Let u = h / x. As h → 0, u → 0, so x * ln((1 + h/x)^(x/h)) → x * ln(e) = x
  have h_term1 :
      Tendsto (fun h : ℝ => x * ln ((1 + h / x) ^ (x / h))) (𝓝[≠] 0) (𝓝 x) := by
    have hu : Tendsto (fun h : ℝ => h / x) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hbase : Tendsto (fun h : ℝ => h / x) (𝓝 0) (𝓝 0) := by
          simpa [div_zero] using (continuous_id.div_const x).tendsto 0
        exact tendsto_nhdsWithin_of_tendsto_nhds hbase
      · filter_upwards [self_mem_nhdsWithin] with h hh
        exact div_ne_zero hh hx_ne
    have h_inner : Tendsto (fun h : ℝ => (1 + h / x) ^ (x / h)) (𝓝[≠] 0) (𝓝 (Real.exp 1)) := by
      have hcomp := tendsto_one_plus_rpow_inv.comp hu
      refine hcomp.congr (fun h => ?_)
      simp
    have h_ln : Tendsto (fun h : ℝ => ln ((1 + h / x) ^ (x / h))) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Function.comp_def, ln, Real.log_exp] using
        (Real.continuousAt_log (Real.exp_ne_zero 1)).tendsto.comp h_inner
    simpa using h_ln.const_mul x

  -- Step 6a: 2x ln(x + h) → 2x ln(x)
  have h_ln_xh : Tendsto (fun h : ℝ => ln (x + h)) (𝓝[≠] 0) (𝓝 (ln x)) := by
    have hc : ContinuousAt (fun h : ℝ => Real.log (x + h)) 0 := by
      fun_prop (disch := simp [hx_ne])
    simpa [ln] using hc.tendsto.mono_left nhdsWithin_le_nhds

  have h_term2 : Tendsto (fun h : ℝ => 2 * x * ln (x + h)) (𝓝[≠] 0) (𝓝 (2 * x * ln x)) :=
    h_ln_xh.const_mul (2 * x)

  -- Step 6b: h ln(x + h) → 0 * ln(x) = 0
  have h_term3 : Tendsto (fun h : ℝ => h * ln (x + h)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul h_ln_xh

  -- Step 7: Combine the three limits and extract the value of firstPrinciple f x
  have h_total :
      Tendsto (fun h : ℝ => (f (x + h) - f x) / h) (𝓝[≠] 0) (𝓝 (x + 2 * x * ln x)) := by
    have h_sum := (h_term1.add h_term2).add h_term3
    rw [add_zero] at h_sum
    exact h_sum.congr' h_eq.symm

  exact h_total.limUnder_eq
