import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic


open Filter MeasureTheory

/-- The explicit antiderivative h(x) = -1/(x-2) - 4/(x-2)² - (k+12)/(3(x-2)³) + k/3. -/
noncomputable def h8 (k x : ℝ) : ℝ :=
  -1 / (x - 2) - 4 / (x - 2) ^ 2 - (k + 12) / (3 * (x - 2) ^ 3) + k / 3

/-- Step 1 of Q8(a): Evaluate ∫ (t² + 4t + k) / (t - 2)⁴ dt on any interval avoiding t = 2,
    using the substitution u = t - 2 (du = dt) and term-by-term power integration. -/
theorem m2_2026_q8a_integral (k : ℝ) {b x : ℝ} (h2 : (2 : ℝ) ∉ Set.uIcc b x) :
    ∫ t in b..x, (t ^ 2 + 4 * t + k) / (t - 2) ^ 4 =
      (-1 / (x - 2) - 4 / (x - 2) ^ 2 - (k + 12) / (3 * (x - 2) ^ 3)) -
      (-1 / (b - 2) - 4 / (b - 2) ^ 2 - (k + 12) / (3 * (b - 2) ^ 3)) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (b - 2) (x - 2) := by
    intro hmem
    apply h2
    simp only [Set.mem_uIcc] at hmem ⊢
    rcases hmem with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hb2 : b - 2 ≠ 0 := fun h => h0 (h ▸ Set.left_mem_uIcc)
  have hx2 : x - 2 ≠ 0 := fun h => h0 (h ▸ Set.right_mem_uIcc)
  -- Expand ((u + 2)² + 4(u + 2) + k) / u⁴ = u⁻² + 8u⁻³ + (k + 12)u⁻⁴
  have h_split : ∀ u ∈ Set.uIcc (b - 2) (x - 2),
      ((u + 2) ^ 2 + 4 * (u + 2) + k) / u ^ 4 =
        u ^ (-2 : ℤ) + 8 * u ^ (-3 : ℤ) + (k + 12) * u ^ (-4 : ℤ) := by
    intro u hu
    have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
    have hz2 : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hz3 : u ^ (-3 : ℤ) = (u ^ 3)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    have hz4 : u ^ (-4 : ℤ) = (u ^ 4)⁻¹ := by
      rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
    rw [hz2, hz3, hz4]
    field_simp [hu0]
    ring
  -- Integrability of negative powers on [b - 2, x - 2]
  have hi_zpow : ∀ n : ℕ,
      IntervalIntegrable (fun u : ℝ => u ^ (-(n : ℤ))) volume (b - 2) (x - 2) := by
    intro n
    have hcont : ContinuousOn (fun u : ℝ => (u ^ n)⁻¹) (Set.uIcc (b - 2) (x - 2)) :=
      (continuous_pow n).continuousOn.inv₀ fun u hu => pow_ne_zero n (fun h => h0 (h ▸ hu))
    have heq : (fun u : ℝ => u ^ (-(n : ℤ))) = (fun u : ℝ => (u ^ n)⁻¹) := by
      ext u; rw [zpow_neg, zpow_natCast]
    rw [heq]
    exact hcont.intervalIntegrable
  have hi1 : IntervalIntegrable (fun u : ℝ => u ^ (-2 : ℤ)) volume (b - 2) (x - 2) :=
    hi_zpow 2
  have hi2 : IntervalIntegrable (fun u : ℝ => 8 * u ^ (-3 : ℤ)) volume (b - 2) (x - 2) :=
    (hi_zpow 3).const_mul 8
  have hi3 : IntervalIntegrable (fun u : ℝ => (k + 12) * u ^ (-4 : ℤ)) volume (b - 2) (x - 2) :=
    (hi_zpow 4).const_mul (k + 12)
  -- Evaluate each power integral via integral_zpow
  have h_int2 : ∫ u in (b - 2)..(x - 2), u ^ (-2 : ℤ) =
      -(1 / (x - 2)) - (-(1 / (b - 2))) := by
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    rw [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one, zpow_neg_one]
    push_cast
    field_simp [hb2, hx2]
    ring
  have h_int3 : ∫ u in (b - 2)..(x - 2), u ^ (-3 : ℤ) =
      -(1 / (2 * (x - 2) ^ 2)) - (-(1 / (2 * (b - 2) ^ 2))) := by
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    rw [show (-3 : ℤ) + 1 = -((2 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast
    field_simp [hb2, hx2]
    ring
  have h_int4 : ∫ u in (b - 2)..(x - 2), u ^ (-4 : ℤ) =
      -(1 / (3 * (x - 2) ^ 3)) - (-(1 / (3 * (b - 2) ^ 3))) := by
    rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
    rw [show (-4 : ℤ) + 1 = -((3 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    push_cast
    field_simp [hb2, hx2]
    ring
  -- Main calculation following the solution notes
  calc
    ∫ t in b..x, (t ^ 2 + 4 * t + k) / (t - 2) ^ 4
        = ∫ t in b..x, (fun u : ℝ => ((u + 2) ^ 2 + 4 * (u + 2) + k) / u ^ 4) (t - 2) :=
          intervalIntegral.integral_congr fun t _ => by dsimp; ring
    -- Let u = t - 2, du = dt
    _ = ∫ u in (b - 2)..(x - 2), ((u + 2) ^ 2 + 4 * (u + 2) + k) / u ^ 4 :=
          intervalIntegral.integral_comp_sub_right
            (fun u : ℝ => ((u + 2) ^ 2 + 4 * (u + 2) + k) / u ^ 4) 2
    _ = ∫ u in (b - 2)..(x - 2), (u ^ (-2 : ℤ) + 8 * u ^ (-3 : ℤ) + (k + 12) * u ^ (-4 : ℤ)) :=
          intervalIntegral.integral_congr h_split
    _ = (∫ u in (b - 2)..(x - 2), u ^ (-2 : ℤ)) +
          (∫ u in (b - 2)..(x - 2), 8 * u ^ (-3 : ℤ)) +
          (∫ u in (b - 2)..(x - 2), (k + 12) * u ^ (-4 : ℤ)) := by
          rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
              intervalIntegral.integral_add hi1 hi2]
    _ = (∫ u in (b - 2)..(x - 2), u ^ (-2 : ℤ)) +
          8 * (∫ u in (b - 2)..(x - 2), u ^ (-3 : ℤ)) +
          (k + 12) * (∫ u in (b - 2)..(x - 2), u ^ (-4 : ℤ)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = (-(1 / (x - 2)) - (-(1 / (b - 2)))) +
          8 * (-(1 / (2 * (x - 2) ^ 2)) - (-(1 / (2 * (b - 2) ^ 2)))) +
          (k + 12) * (-(1 / (3 * (x - 2) ^ 3)) - (-(1 / (3 * (b - 2) ^ 3)))) := by
          rw [h_int2, h_int3, h_int4]
    _ = (-1 / (x - 2) - 4 / (x - 2) ^ 2 - (k + 12) / (3 * (x - 2) ^ 3)) -
        (-1 / (b - 2) - 4 / (b - 2) ^ 2 - (k + 12) / (3 * (b - 2) ^ 3)) := by
          field_simp [hb2, hx2]
          ring

/-- Step 2 of Q8(a): Using h'(x) = (x² + 4x + k)/(x - 2)⁴ and h(3) = -9,
    determine C = k/3 so that h(x) = h8 k x for all x > 2. -/
theorem m2_2026_q8a_formula {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    (hh3 : h 3 = -9) {x : ℝ} (hx : 2 < x) :
    h x = h8 k x := by
  have h2 : (2 : ℝ) ∉ Set.uIcc (3 : ℝ) x := by
    simp only [Set.mem_uIcc]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) x,
      HasDerivAt h ((t ^ 2 + 4 * t + k) / (t - 2) ^ 4) t :=
    fun t ht => hh' t (fun h => h2 (h ▸ ht))
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2 + 4 * t + k) / (t - 2) ^ 4) volume 3 x := by
    have hcont : ContinuousOn (fun t : ℝ => (t ^ 2 + 4 * t + k) / (t - 2) ^ 4)
        (Set.uIcc (3 : ℝ) x) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · exact (((continuous_pow 2).add (continuous_const.mul continuous_id)).add
          continuous_const).continuousOn
      · exact ((continuous_id.sub continuous_const).pow 4).continuousOn
      · intro t ht
        exact pow_ne_zero 4 (sub_ne_zero.mpr fun h => h2 (h ▸ ht))
    exact hcont.intervalIntegrable
  have hftc : ∫ t in (3 : ℝ)..x, (t ^ 2 + 4 * t + k) / (t - 2) ^ 4 = h x - h 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hint_val := m2_2026_q8a_integral k h2
  have h3_eval : -1 / (3 - 2 : ℝ) - 4 / (3 - 2 : ℝ) ^ 2 - (k + 12) / (3 * (3 - 2 : ℝ) ^ 3) =
      -9 - k / 3 := by ring
  rw [hftc, hh3, h3_eval] at hint_val
  dsimp only [h8]
  linarith

/-- Step 3 of Q8(a): Horizontal asymptote of h8 k is y = k/3 as x → +∞ and x → -∞. -/
theorem m2_2026_q8a_asymptote (k : ℝ) :
    Tendsto (h8 k) atTop (nhds (k / 3)) ∧ Tendsto (h8 k) atBot (nhds (k / 3)) := by
  have h_lim : ∀ {l : Filter ℝ},
      Tendsto (fun x : ℝ => (x - 2)⁻¹) l (nhds 0) →
      Tendsto (h8 k) l (nhds (k / 3)) := by
    intro l h_inv
    have h1 : Tendsto (fun x : ℝ => (-1 : ℝ) * (x - 2)⁻¹) l (nhds ((-1 : ℝ) * 0)) :=
      h_inv.const_mul (-1)
    have h2 : Tendsto (fun x : ℝ => (4 : ℝ) * ((x - 2)⁻¹) ^ 2) l (nhds ((4 : ℝ) * 0 ^ 2)) :=
      (h_inv.pow 2).const_mul 4
    have h3 : Tendsto (fun x : ℝ => ((k + 12) / 3) * ((x - 2)⁻¹) ^ 3) l
        (nhds (((k + 12) / 3) * 0 ^ 3)) :=
      (h_inv.pow 3).const_mul ((k + 12) / 3)
    have hsum := ((h1.sub h2).sub h3).add (tendsto_const_nhds (x := k / 3))
    have htarget : (-1 : ℝ) * 0 - 4 * 0 ^ 2 - (k + 12) / 3 * 0 ^ 3 + k / 3 = k / 3 := by ring
    rw [htarget] at hsum
    refine hsum.congr fun x => ?_
    simp only [h8, div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  have h_inv_top : Tendsto (fun x : ℝ => (x - 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_atTop.mpr fun M => ⟨M + 2, fun x hx => by linarith⟩)
  have h_inv_bot : Tendsto (fun x : ℝ => (x - 2)⁻¹) atBot (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => -((2 - x)⁻¹)) atBot (nhds (-0 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atBot_atTop.mpr fun M => ⟨2 - M, fun x hx => by linarith⟩)).neg
    rw [neg_zero] at h1
    refine h1.congr fun x => ?_
    rw [show (2 : ℝ) - x = -(x - 2) by ring, inv_neg, neg_neg]
  exact ⟨h_lim h_inv_top, h_lim h_inv_bot⟩

/-- Combined Q8(a) statement for h directly from its derivative and point (3, -9) as x → +∞. -/
theorem m2_2026_q8a_tendsto_atTop {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    (hh3 : h 3 = -9) :
    Tendsto h atTop (nhds (k / 3)) := by
  have hev : h8 k =ᶠ[atTop] h := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    exact (m2_2026_q8a_formula hh' hh3 hx).symm
  exact (m2_2026_q8a_asymptote k).1.congr' hev



/- ============8b ========== -/

/-- A point x is a point of inflexion of h if h'' changes sign across x. -/
def IsPointOfInflexion (h : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ δ > 0,
    ((∀ t ∈ Set.Ioo (x - δ) x, 0 < deriv (deriv h) t) ∧
     (∀ t ∈ Set.Ioo x (x + δ), deriv (deriv h) t < 0)) ∨
    ((∀ t ∈ Set.Ioo (x - δ) x, deriv (deriv h) t < 0) ∧
     (∀ t ∈ Set.Ioo x (x + δ), 0 < deriv (deriv h) t))

/-- Step 1 of Q8(b): Differentiate h'(x) = 1/(x-2)² + 8/(x-2)³ + (k+12)/(x-2)⁴
    to get h''(x) = -2/(x-2)³ - 24/(x-2)⁴ - 4(k+12)/(x-2)⁵ for all x ≠ 2. -/
theorem m2_2026_q8b_second_deriv {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    {x : ℝ} (hx : x ≠ 2) :
    HasDerivAt (deriv h)
      (-(2 / (x - 2) ^ 3) - 24 / (x - 2) ^ 4 - 4 * (k + 12) / (x - 2) ^ 5) x := by
  have hu : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  have h_ev : deriv h =ᶠ[nhds x] fun t =>
      1 / (t - 2) ^ 2 + 8 / (t - 2) ^ 3 + (k + 12) / (t - 2) ^ 4 := by
    have hopen : IsOpen {t : ℝ | t ≠ 2} := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with t ht
    rw [(hh' t ht).deriv]
    have ht2 : t - 2 ≠ 0 := sub_ne_zero.mpr ht
    field_simp [ht2]
    ring
  have h2 : HasDerivAt (fun t : ℝ => (t - 2) ^ 2) (2 * (x - 2)) x := by
    simpa using ((hasDerivAt_id x).sub_const 2).pow 2
  have h3 : HasDerivAt (fun t : ℝ => (t - 2) ^ 3) (3 * (x - 2) ^ 2) x := by
    simpa using ((hasDerivAt_id x).sub_const 2).pow 3
  have h4 : HasDerivAt (fun t : ℝ => (t - 2) ^ 4) (4 * (x - 2) ^ 3) x := by
    simpa using ((hasDerivAt_id x).sub_const 2).pow 4
  have hd1 : HasDerivAt (fun t : ℝ => 1 / (t - 2) ^ 2) (-(2 / (x - 2) ^ 3)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).div h2 (pow_ne_zero 2 hu) using 1
    field_simp [hu]
    ring
  have hd2 : HasDerivAt (fun t : ℝ => 8 / (t - 2) ^ 3) (-(24 / (x - 2) ^ 4)) x := by
    convert (hasDerivAt_const x (8 : ℝ)).div h3 (pow_ne_zero 3 hu) using 1
    field_simp [hu]
    ring
  have hd3 : HasDerivAt (fun t : ℝ => (k + 12) / (t - 2) ^ 4) (-(4 * (k + 12) / (x - 2) ^ 5)) x := by
    convert (hasDerivAt_const x (k + 12)).div h4 (pow_ne_zero 4 hu) using 1
    field_simp [hu]
    ring
  convert ((hd1.add hd2).add hd3).congr_of_eventuallyEq h_ev using 1

/-- Step 2 of Q8(b): When k > 6, h''(x) = 0 has no real solutions with x ≠ 2,
    since the quadratic u² + 12u + 2k + 24 = 0 (u = x - 2) has Δ = 8(6 - k) < 0. -/
theorem m2_2026_q8b_second_deriv_ne_zero {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    (hk : 6 < k) {x : ℝ} (hx : x ≠ 2) :
    deriv (deriv h) x ≠ 0 := by
  let u : ℝ := x - 2
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have h2nd : deriv (deriv h) x =
      (-2 * u ^ 2 - 24 * u - 4 * (k + 12)) / u ^ 5 := by
    rw [(m2_2026_q8b_second_deriv hh' hx).deriv]
    dsimp only [u]
    field_simp [hu]
  intro h0
  rw [h2nd, div_eq_zero_iff] at h0
  have hnum : -2 * u ^ 2 - 24 * u - 4 * (k + 12) = 0 :=
    h0.resolve_right (pow_ne_zero 5 hu)
  have hquad : u ^ 2 + 12 * u + 2 * k + 24 = 0 := by linarith
  -- Discriminant Δ = 12² - 4(1)(2k + 24) = 8(6 - k) < 0
  let Δ : ℝ := 12 ^ 2 - 4 * 1 * (2 * k + 24)
  have hΔ_eq : Δ = 8 * (6 - k) := by dsimp only [Δ]; ring
  have hΔ_neg : Δ < 0 := by rw [hΔ_eq]; linarith
  have h_sq : (2 * u + 12) ^ 2 = Δ := by
    dsimp only [Δ]
    linear_combination 4 * hquad
  linarith [sq_nonneg (2 * u + 12), hΔ_neg, h_sq]

/-- Q8(b): Γ has no points of inflexion when k > 6. -/
theorem m2_2026_q8b {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    (hk : 6 < k) :
    ∀ x ≠ 2, ¬ IsPointOfInflexion h x := by
  intro x hx ⟨δ, hδ, hsign⟩
  have hu : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  have hne : deriv (deriv h) x ≠ 0 := m2_2026_q8b_second_deriv_ne_zero hh' hk hx
  -- h'' is continuous at x ≠ 2, so its sign is locally constant around x
  have h_ev2 : deriv (deriv h) =ᶠ[nhds x]
      fun t => -(2 / (t - 2) ^ 3) - 24 / (t - 2) ^ 4 - 4 * (k + 12) / (t - 2) ^ 5 := by
    have hopen : IsOpen {t : ℝ | t ≠ 2} := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact (m2_2026_q8b_second_deriv hh' ht).deriv
  have hcont : ContinuousAt (deriv (deriv h)) x := by
    refine (continuousAt_congr h_ev2).mpr ?_
    have hsub : ContinuousAt (fun t : ℝ => t - 2) x := continuousAt_id.sub continuousAt_const
    have hc1 : ContinuousAt (fun t : ℝ => -(2 / (t - 2) ^ 3)) x :=
      (continuousAt_const.div (hsub.pow 3) (pow_ne_zero 3 hu)).neg
    have hc2 : ContinuousAt (fun t : ℝ => 24 / (t - 2) ^ 4) x :=
      continuousAt_const.div (hsub.pow 4) (pow_ne_zero 4 hu)
    have hc3 : ContinuousAt (fun t : ℝ => 4 * (k + 12) / (t - 2) ^ 5) x :=
      continuousAt_const.div (hsub.pow 5) (pow_ne_zero 5 hu)
    exact (hc1.sub hc2).sub hc3
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hcont (-deriv (deriv h) x) (by linarith)
    let r := min δ δ' / 2
    have hr : 0 < r := half_pos (lt_min hδ hδ')
    have hr_lt_δ : r < δ := by dsimp only [r]; linarith [min_le_left δ δ']
    have hr_lt_δ' : r < δ' := by dsimp only [r]; linarith [min_le_right δ δ']
    have hleft_neg : deriv (deriv h) (x - r) < 0 := by
      have hdist : dist (x - r) x < δ' := by
        rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hright_neg : deriv (deriv h) (x + r) < 0 := by
      have hdist : dist (x + r) x < δ' := by
        rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    rcases hsign with ⟨hposL, _⟩ | ⟨_, hposR⟩
    · linarith [hposL (x - r) ⟨by linarith, by linarith⟩]
    · linarith [hposR (x + r) ⟨by linarith, by linarith⟩]
  · obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hcont (deriv (deriv h) x) hpos
    let r := min δ δ' / 2
    have hr : 0 < r := half_pos (lt_min hδ hδ')
    have hr_lt_δ : r < δ := by dsimp only [r]; linarith [min_le_left δ δ']
    have hr_lt_δ' : r < δ' := by dsimp only [r]; linarith [min_le_right δ δ']
    have hleft_pos : 0 < deriv (deriv h) (x - r) := by
      have hdist : dist (x - r) x < δ' := by
        rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hright_pos : 0 < deriv (deriv h) (x + r) := by
      have hdist : dist (x + r) x < δ' := by
        rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    rcases hsign with ⟨_, hnegR⟩ | ⟨hnegL, _⟩
    · linarith [hnegR (x + r) ⟨by linarith, by linarith⟩]
    · linarith [hnegL (x - r) ⟨by linarith, by linarith⟩]


/- ========== 8c ============ -/

/-- Helper for Q8(c): Any point of inflexion x ≠ 2 must satisfy h''(x) = 0,
    since h'' is continuous at x ≠ 2. -/
theorem m2_2026_q8c_second_deriv_eq_zero {h : ℝ → ℝ} {k : ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x)
    {x : ℝ} (hx : x ≠ 2) (hinf : IsPointOfInflexion h x) :
    deriv (deriv h) x = 0 := by
  by_contra hne
  rcases hinf with ⟨δ, hδ, hsign⟩
  have hu : x - 2 ≠ 0 := sub_ne_zero.mpr hx
  have h_ev2 : deriv (deriv h) =ᶠ[nhds x]
      fun t => -(2 / (t - 2) ^ 3) - 24 / (t - 2) ^ 4 - 4 * (k + 12) / (t - 2) ^ 5 := by
    have hopen : IsOpen {t : ℝ | t ≠ 2} := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with t ht
    exact (m2_2026_q8b_second_deriv hh' ht).deriv
  have hcont : ContinuousAt (deriv (deriv h)) x := by
    refine (continuousAt_congr h_ev2).mpr ?_
    have hsub : ContinuousAt (fun t : ℝ => t - 2) x := continuousAt_id.sub continuousAt_const
    have hc1 : ContinuousAt (fun t : ℝ => -(2 / (t - 2) ^ 3)) x :=
      (continuousAt_const.div (hsub.pow 3) (pow_ne_zero 3 hu)).neg
    have hc2 : ContinuousAt (fun t : ℝ => 24 / (t - 2) ^ 4) x :=
      continuousAt_const.div (hsub.pow 4) (pow_ne_zero 4 hu)
    have hc3 : ContinuousAt (fun t : ℝ => 4 * (k + 12) / (t - 2) ^ 5) x :=
      continuousAt_const.div (hsub.pow 5) (pow_ne_zero 5 hu)
    exact (hc1.sub hc2).sub hc3
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hcont (-deriv (deriv h) x) (by linarith)
    let r := min δ δ' / 2
    have hr : 0 < r := half_pos (lt_min hδ hδ')
    have hr_lt_δ : r < δ := by dsimp only [r]; linarith [min_le_left δ δ']
    have hr_lt_δ' : r < δ' := by dsimp only [r]; linarith [min_le_right δ δ']
    have hleft_neg : deriv (deriv h) (x - r) < 0 := by
      have hdist : dist (x - r) x < δ' := by
        rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hright_neg : deriv (deriv h) (x + r) < 0 := by
      have hdist : dist (x + r) x < δ' := by
        rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    rcases hsign with ⟨hposL, _⟩ | ⟨_, hposR⟩
    · linarith [hposL (x - r) ⟨by linarith, by linarith⟩]
    · linarith [hposR (x + r) ⟨by linarith, by linarith⟩]
  · obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp hcont (deriv (deriv h) x) hpos
    let r := min δ δ' / 2
    have hr : 0 < r := half_pos (lt_min hδ hδ')
    have hr_lt_δ : r < δ := by dsimp only [r]; linarith [min_le_left δ δ']
    have hr_lt_δ' : r < δ' := by dsimp only [r]; linarith [min_le_right δ δ']
    have hleft_pos : 0 < deriv (deriv h) (x - r) := by
      have hdist : dist (x - r) x < δ' := by
        rw [Real.dist_eq, show x - r - x = -r by ring, abs_neg, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    have hright_pos : 0 < deriv (deriv h) (x + r) := by
      have hdist : dist (x + r) x < δ' := by
        rw [Real.dist_eq, show x + r - x = r by ring, abs_of_pos hr]
        exact hr_lt_δ'
      have hlt := hball hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    rcases hsign with ⟨_, hnegR⟩ | ⟨hnegL, _⟩
    · linarith [hnegR (x + r) ⟨by linarith, by linarith⟩]
    · linarith [hnegL (x - r) ⟨by linarith, by linarith⟩]

/-- Step 1 of Q8(c): When k = -12, the only possible point of inflexion with x ≠ 2 is x = -10. -/
theorem m2_2026_q8c_unique_inflexion {h : ℝ → ℝ}
    (hh' : ∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + (-12 : ℝ)) / (x - 2) ^ 4) x)
    {x : ℝ} (hx : x ≠ 2) (hinf : IsPointOfInflexion h x) :
    x = -10 := by
  let u : ℝ := x - 2
  have hu : u ≠ 0 := sub_ne_zero.mpr hx
  have h0 : deriv (deriv h) x = 0 := m2_2026_q8c_second_deriv_eq_zero hh' hx hinf
  have h2nd : deriv (deriv h) x =
      (-2 * u ^ 2 - 24 * u - 4 * ((-12 : ℝ) + 12)) / u ^ 5 := by
    rw [(m2_2026_q8b_second_deriv hh' hx).deriv]
    dsimp only [u]
    field_simp [hu]
  rw [h2nd, div_eq_zero_iff] at h0
  have hnum : -2 * u ^ 2 - 24 * u - 4 * ((-12 : ℝ) + 12) = 0 :=
    h0.resolve_right (pow_ne_zero 5 hu)
  have hquad : u ^ 2 + 12 * u + 2 * (-12 : ℝ) + 24 = 0 := by linarith
  have hfac : u * (u + 12) = 0 := by linear_combination hquad
  have hu12 : u + 12 = 0 := (mul_eq_zero.mp hfac).resolve_left hu
  dsimp only [u] at hu12
  linarith

/-- Q8(c): Disagree — it is false that Γ has two points of inflexion for every k < 6
    (counterexample: k = -12, h = h8 (-12), which has at most one point of inflexion). -/
theorem m2_2026_q8c :
    ¬ ∀ k : ℝ, k < 6 →
      ∀ h : ℝ → ℝ,
        (∀ x ≠ 2, HasDerivAt h ((x ^ 2 + 4 * x + k) / (x - 2) ^ 4) x) →
        h 3 = -9 →
        ∃ x₁ x₂ : ℝ, x₁ ≠ 2 ∧ x₂ ≠ 2 ∧ x₁ ≠ x₂ ∧
          IsPointOfInflexion h x₁ ∧ IsPointOfInflexion h x₂ := by
  intro hclaim
  -- Counterexample: k = -12 < 6 with h = h8 (-12)
  have hh_eq : h8 (-12) = fun x : ℝ => -1 / (x - 2) - 4 / (x - 2) ^ 2 - 4 := by
    ext x
    dsimp only [h8]
    ring
  have hh' : ∀ x ≠ 2, HasDerivAt (h8 (-12)) ((x ^ 2 + 4 * x + (-12 : ℝ)) / (x - 2) ^ 4) x := by
    rw [hh_eq]
    intro x hx
    have hu : x - 2 ≠ 0 := sub_ne_zero.mpr hx
    have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 x := (hasDerivAt_id x).sub_const 2
    have h2 : HasDerivAt (fun t : ℝ => (t - 2) ^ 2) (2 * (x - 2)) x := by
      simpa using h1.pow 2
    have hd1 : HasDerivAt (fun t : ℝ => -1 / (t - 2)) (1 / (x - 2) ^ 2) x := by
      convert (hasDerivAt_const x (-1 : ℝ)).div h1 hu using 1
      field_simp [hu]
      ring
    have hd2 : HasDerivAt (fun t : ℝ => 4 / (t - 2) ^ 2) (-(8 / (x - 2) ^ 3)) x := by
      convert (hasDerivAt_const x (4 : ℝ)).div h2 (pow_ne_zero 2 hu) using 1
      field_simp [hu]
      ring
    convert (hd1.sub hd2).sub_const 4 using 1
    field_simp [hu]
    ring
  have hh3 : h8 (-12) 3 = -9 := by
    rw [hh_eq]
    norm_num
  obtain ⟨x₁, x₂, hx₁, hx₂, hne, hinf₁, hinf₂⟩ :=
    hclaim (-12) (by norm_num) (h8 (-12)) hh' hh3
  have hx₁_eq : x₁ = -10 := m2_2026_q8c_unique_inflexion hh' hx₁ hinf₁
  have hx₂_eq : x₂ = -10 := m2_2026_q8c_unique_inflexion hh' hx₂ hinf₂
  exact hne (by linarith)
