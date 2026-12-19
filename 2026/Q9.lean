import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.Tactic

import Mathlib.Tactic

/- 9. The figure shows the curve C: y = xe⁻ˣ. Denote the origin by O.

(a) Find the maximum point of C.                                      (2 marks)

(b) Let E be a moving point on C with h as its x-coordinate, where h > 0.
    The tangent to C at E cuts the y-axis at the point F. Denote the area of
    △OEF by α square units, and denote the area of the region bounded by C
    and OE by β square units.

    (i)   Find the greatest value of α.

    (ii)  Prove that β = 1 − ½(h² + 2h + 2)e⁻ʰ.

    (iii) It is given that h = ln(t + 2), where t (t ≥ 0) is the time measured
          in seconds. When t = T, the rate of change of α is equal to the rate
          of change of β. Find the rate of change of α when t = T.
                                                                     (11 marks) -/

def IsGlobalMax {α β : Type*} [LE β] (f : α → β) (a : α) : Prop :=
  ∀ x : α, f x ≤ f a

def IsUniqueMaximumPoint (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  b = f a ∧ IsGlobalMax f a ∧ (∀ x : ℝ, IsGlobalMax f x → x = a)

/-- The curve C: y = x e^(-x) from Q9. -/
noncomputable def f9 (x : ℝ) : ℝ :=
  x * Real.exp (-x)

/-- Step 1 of Q9(a): dy/dx = e^(-x) - x e^(-x) = e^(-x)(1 - x). -/
theorem m2_2026_q9a_deriv (x : ℝ) :
    HasDerivAt f9 (Real.exp (-x) * (1 - x)) x := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg
  have h := (hasDerivAt_id' x).mul hexp
  rw [show (1 : ℝ) * Real.exp (-x) + x * (Real.exp (-x) * (-1)) =
      Real.exp (-x) * (1 - x) by ring] at h
  exact h

/-- Q9(a): (1, 1/e) is the unique maximum point of C. -/
theorem m2_2026_q9a : IsUniqueMaximumPoint f9 1 (1 / Real.exp 1) := by
  -- Sign table of dy/dx: positive for x < 1, negative for x > 1
  have h_pos : ∀ x : ℝ, x < 1 → 0 < deriv f9 x := by
    intro x hx
    rw [(m2_2026_q9a_deriv x).deriv]
    exact mul_pos (Real.exp_pos (-x)) (by linarith)
  have h_neg : ∀ x : ℝ, 1 < x → deriv f9 x < 0 := by
    intro x hx
    rw [(m2_2026_q9a_deriv x).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos (-x)) (by linarith)
  -- Strictly increasing on (-∞, 1] and strictly decreasing on [1, +∞)
  have hcont : Continuous f9 :=
    continuous_id.mul (Real.continuous_exp.comp continuous_neg)
  have hmono : StrictMonoOn f9 (Set.Iic 1) :=
    strictMonoOn_of_deriv_pos (convex_Iic 1) hcont.continuousOn fun x hx => by
      rw [interior_Iic] at hx
      exact h_pos x hx
  have hanti : StrictAntiOn f9 (Set.Ici 1) :=
    strictAntiOn_of_deriv_neg (convex_Ici 1) hcont.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      exact h_neg x hx
  -- Strict global maximum at x = 1
  have hstrict : ∀ x : ℝ, x ≠ 1 → f9 x < f9 1 := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
    · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  refine ⟨?_, ?_, ?_⟩
  · simp [f9, Real.exp_neg, one_div]
  · intro x
    by_cases hx : x = 1
    · rw [hx]
    · exact (hstrict x hx).le
  · intro x hx
    by_contra hne
    linarith [hstrict x hne, hx 1]


  /- ======== 9b ========= -/

open MeasureTheory

/-! ### Q9(b)(i): Tangent at E, area α of △OEF, and its greatest value -/

/-- The tangent line to the curve y = f(x) at x = h, evaluated at x. -/
noncomputable def tangent (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  f h + deriv f h * (x - h)

/-- The tangent to C at E cuts the y-axis at F(0, h² e^(-h)). -/
theorem m2_2026_q9b_F (h : ℝ) :
    tangent f9 h 0 = h ^ 2 * Real.exp (-h) := by
  simp only [tangent, f9, (m2_2026_q9a_deriv h).deriv]
  ring

/-- Vertices of △OEF in ℝ²: O(0, 0), E(h, f9 h), F(0, tangent9 h 0). -/
noncomputable def pointsOEF (h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![h, f9 h]
  | 2 => WithLp.toLp 2 ![0, tangent f9 h 0]

/-- △OEF as a Euclidean triangle for h > 0. -/
noncomputable def triangleOEF {h : ℝ} (hh : 0 < h) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) where
  points := pointsOEF h
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (pointsOEF h) 0]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hyF_pos : 0 < tangent f9 h 0 := by
      rw [m2_2026_q9b_F]
      positivity
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      decide
    have hsum : g ⟨1, by decide⟩ • (pointsOEF h 1 - pointsOEF h 0) +
        g ⟨2, by decide⟩ • (pointsOEF h 2 - pointsOEF h 0) = 0 := by
      rw [huniv, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    have h0 : g ⟨1, by decide⟩ * h = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hsum
      simpa [pointsOEF] using this
    have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right hh.ne'
    have h1 : g ⟨2, by decide⟩ * tangent f9 h 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hsum
      simpa [pointsOEF, hg1] using this
    have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right hyF_pos.ne'
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hg1
    · exact hg2

/-- Area α of △OEF defined via `Affine.Triangle.volume` (0 for h ≤ 0). -/
noncomputable def alpha9 (h : ℝ) : ℝ :=
  if hh : 0 < h then (triangleOEF hh).volume else 0

private lemma dist_sq_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Area of a triangle in ℝ² with vertices (0, 0), (x, y), and (0, b)
(base b > 0 along the y-axis, height x > 0) is (1/2) * b * x. -/
lemma triangle_volume_yaxis_base {x y b : ℝ} (hx : 0 < x) (hb : 0 < b)
    (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : t.points 0 = WithLp.toLp 2 ![0, 0])
    (h1 : t.points 1 = WithLp.toLp 2 ![x, y])
    (h2 : t.points 2 = WithLp.toLp 2 ![0, b]) :
    t.volume = (1 / 2) * b * x := by
  have hbase : dist (t.points 0) (t.points 2) = b := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hb.le, dist_sq_fin2, h0, h2]
    simp
  let s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    affineSpan ℝ (Set.range (t.faceOpposite 1).points)
  let H : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y]
  have hmem_range : ∀ i : Fin 3, i ≠ 1 → t.points i ∈ Set.range (t.faceOpposite 1).points := by
    intro i hi
    simp only [Affine.Simplex.faceOpposite, Affine.Simplex.face, Set.range_comp,
      Finset.range_orderEmbOfFin]
    exact ⟨i, by simp [hi], rfl⟩
  have hO_mem : t.points 0 ∈ s := subset_affineSpan ℝ _ (hmem_range 0 (by decide))
  have hQ_mem : t.points 2 ∈ s := subset_affineSpan ℝ _ (hmem_range 2 (by decide))
  have hH_mem : H ∈ s := by
    have hH_eq : H = (y / b) • (t.points 2 -ᵥ t.points 0) +ᵥ t.points 0 := by
      ext i
      fin_cases i
      · simp [H, h0, h2]
      · simp [H, h0, h2]
        field_simp [hb.ne']
    rw [hH_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hQ_mem hO_mem)) hO_mem
  have hPH_orth : t.points 1 -ᵥ H ∈ s.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [direction_affineSpan, vectorSpan_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨p, ⟨i, rfl⟩, q, ⟨j, rfl⟩, rfl⟩
      have hcoord : ∀ k, (t.faceOpposite 1).points k 0 = 0 := by
        intro k
        have hmem : (t.faceOpposite 1).points k ∈ Set.range (t.faceOpposite 1).points := ⟨k, rfl⟩
        simp only [Affine.Simplex.faceOpposite, Affine.Simplex.face, Set.range_comp,
          Finset.range_orderEmbOfFin] at hmem ⊢
        rcases hmem with ⟨m, hm, hpm⟩
        rw [← hpm]
        have hm1 : m ≠ 1 := by simpa using hm
        fin_cases m
        · simp [h0]
        · exact absurd rfl hm1
        · simp [h2]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [H, h1, hcoord]
    · simp
    · intro u₁ u₂ _ _ hu₁ hu₂
      rw [inner_add_left, hu₁, hu₂, add_zero]
    · intro r u₁ _ hu₁
      rw [inner_smul_left, hu₁, mul_zero]
  have hfoot : t.altitudeFoot 1 = H := by
    let q : EuclideanSpace ℝ (Fin 2) := t.altitudeFoot 1
    have hq_mem : q ∈ s := EuclideanGeometry.orthogonalProjection_mem _
    have hq_orth : t.points 1 -ᵥ q ∈ s.directionᗮ :=
      EuclideanGeometry.vsub_orthogonalProjection_mem_direction_orthogonal s (t.points 1)
    have hdiff_dir : q -ᵥ H ∈ s.direction :=
      AffineSubspace.vsub_mem_direction hq_mem hH_mem
    have hdiff_orth : q -ᵥ H ∈ s.directionᗮ := by
      have hsub : q -ᵥ H = (t.points 1 -ᵥ H) - (t.points 1 -ᵥ q) := by
        simp [vsub_eq_sub]
      rw [hsub]
      exact Submodule.sub_mem _ hPH_orth hq_orth
    have hzero : q -ᵥ H = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hdiff_dir hdiff_orth)
    exact vsub_eq_zero_iff_eq.mp hzero
  have hheight : t.height 1 = x := by
    change dist (t.points 1) (t.altitudeFoot 1) = x
    rw [hfoot, ← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq hx.le, dist_sq_fin2, h1]
    simp [H]
  rw [t.volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide),
      hheight, hbase]
  ring

/-- Explicit formula α(h) = (1/2) h³ e^(-h) for all h > 0, via (1/2) · base · height. -/
theorem alpha9_eq {h : ℝ} (hh : 0 < h) :
    alpha9 h = (1 / 2) * h ^ 3 * Real.exp (-h) := by
  have hyF_pos : 0 < tangent f9 h 0 := by
    rw [m2_2026_q9b_F]
    positivity
  calc
    alpha9 h = (triangleOEF hh).volume := by rw [alpha9, dite_eq_left hh]
    _ = (1 / 2) * tangent f9 h 0 * h :=
        triangle_volume_yaxis_base hh hyF_pos (triangleOEF hh) rfl rfl rfl
    _ = (1 / 2) * (h ^ 2 * Real.exp (-h)) * h := by rw [m2_2026_q9b_F]
    _ = (1 / 2) * h ^ 3 * Real.exp (-h) := by ring

/-- dα/dh = (h² e^(-h) / 2)(3 - h) for h > 0. -/
theorem m2_2026_q9b_i_deriv {h : ℝ} (hh : 0 < h) :
    HasDerivAt alpha9 ((h ^ 2 * Real.exp (-h) / 2) * (3 - h)) h := by
  have heq : alpha9 =ᶠ[nhds h] fun t : ℝ => (1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t)) := by
    filter_upwards [Ioi_mem_nhds hh] with t ht
    rw [alpha9_eq ht]
    ring
  have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * h ^ 2) h := by
    simpa using hasDerivAt_pow 3 h
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-h) * (-1)) h :=
    (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id' h).neg
  have hd0 := (h3.mul hexp).const_mul (1 / 2 : ℝ)
  have hd := hd0.congr_of_eventuallyEq heq
  have hcalc : deriv alpha9 h = (h ^ 2 * Real.exp (-h) / 2) * (3 - h) := by
    calc
      deriv alpha9 h
          = deriv (fun t : ℝ => (1 / 2 : ℝ) * (t ^ 3 * Real.exp (-t))) h := heq.deriv_eq
      _ = (1 / 2 : ℝ) * (3 * h ^ 2 * Real.exp (-h) + h ^ 3 * (Real.exp (-h) * (-1))) :=
          hd0.deriv
      _ = (1 / 2) * (3 * h ^ 2 * Real.exp (-h) - h ^ 3 * Real.exp (-h)) := by ring
      _ = (h ^ 2 * Real.exp (-h) / 2) * (3 - h) := by ring
  rw [← hcalc]
  exact hd.differentiableAt.hasDerivAt

/-- Q9(b)(i): For h > 0, α attains its unique maximum 27 / (2e³) at h = 3. -/
theorem m2_2026_q9b_i :
    alpha9 3 = 27 / (2 * Real.exp 3) ∧
    IsMaxOn alpha9 (Set.Ioi 0) 3 ∧
    (∀ h : ℝ, 0 < h → h ≠ 3 → alpha9 h < alpha9 3) := by
  have hcont : ContinuousOn alpha9 (Set.Ioi 0) := by
    have hc : Continuous (fun t : ℝ => (1 / 2 : ℝ) * t ^ 3 * Real.exp (-t)) :=
      (continuous_const.mul (continuous_pow 3)).mul
        (Real.continuous_exp.comp continuous_neg)
    exact hc.continuousOn.congr fun t ht => alpha9_eq ht
  -- Sign table of dα/dh: positive on (0, 3), negative on (3, +∞)
  have hmono : StrictMonoOn alpha9 (Set.Ioc 0 3) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 3)
      (hcont.mono fun _ hx => hx.1) fun h hh => by
      rw [interior_Ioc] at hh
      rw [(m2_2026_q9b_i_deriv hh.1).deriv]
      have hh0 : 0 < h := hh.1
      have h1 : 0 < h ^ 2 * Real.exp (-h) / 2 := by positivity
      have h2 : 0 < 3 - h := by linarith [hh.2]
      exact mul_pos h1 h2
  have hanti : StrictAntiOn alpha9 (Set.Ici 3) :=
    strictAntiOn_of_deriv_neg (convex_Ici 3)
      (hcont.mono fun _ hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx) fun h hh => by
      rw [interior_Ici] at hh
      have hh0 : 0 < h := by linarith [Set.mem_Ioi.mp hh]
      rw [(m2_2026_q9b_i_deriv hh0).deriv]
      have h1 : 0 < h ^ 2 * Real.exp (-h) / 2 := by positivity
      have h2 : 3 - h < 0 := by linarith [Set.mem_Ioi.mp hh]
      exact mul_neg_of_pos_of_neg h1 h2
  have hstrict : ∀ h : ℝ, 0 < h → h ≠ 3 → alpha9 h < alpha9 3 := by
    intro h hh0 hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hh0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    · exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt
  have hmax : IsMaxOn alpha9 (Set.Ioi 0) 3 := by
    intro h hh
    by_cases h3 : h = 3
    · simp [h3]
    · exact (hstrict h hh h3).le
  have hval : alpha9 3 = 27 / (2 * Real.exp 3) := by
    rw [alpha9_eq (by norm_num), Real.exp_neg]
    have hexp3 : Real.exp 3 ≠ 0 := Real.exp_ne_zero 3
    field_simp [hexp3]
    ring
  exact ⟨hval, hmax, hstrict⟩


/-! ### Q9(b)(ii): Area β of the region bounded by C and OE -/

/-- Line OE joining O(0, 0) and E(h, f9 h). -/
noncomputable def lineOE (h x : ℝ) : ℝ :=
  (f9 h / h) * x

/-- Equation of line OE: y = (he^(-h) / h) x = e^(-h) x (for h > 0). -/
theorem m2_2026_q9b_ii_lineOE {h : ℝ} (hh : 0 < h) (x : ℝ) :
    lineOE h x = Real.exp (-h) * x := by
  calc
    lineOE h x = (h * Real.exp (-h) / h) * x := rfl
    _ = Real.exp (-h) * x := by rw [mul_div_cancel_left₀ _ hh.ne']

/-- Region bounded by C and the line segment OE for x ∈ [0, h]. -/
noncomputable def region9 (h : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (lineOE h) f9 (Set.Icc 0 h)

/-- Area β of the region bounded by C and OE. -/
noncomputable def beta9 (h : ℝ) : ℝ :=
  (volume (region9 h)).toReal

/-- Express the 2D area β as the definite integral ∫₀ʰ (f9(x) - lineOE h x) dx. -/
theorem beta9_eq_integral {h : ℝ} (hh : 0 < h) :
    beta9 h = ∫ x in (0 : ℝ)..h, (f9 x - lineOE h x) := by
  have hle : ∀ x ∈ Set.Icc (0 : ℝ) h, lineOE h x ≤ f9 x := by
    intro x hx
    rw [m2_2026_q9b_ii_lineOE hh x, f9]
    have hexp : Real.exp (-h) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith [hx.2])
    nlinarith [hx.1]
  have hline_int : IntegrableOn (lineOE h) (Set.Icc 0 h) volume :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  have hf9_int : IntegrableOn f9 (Set.Icc 0 h) volume :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc
  have hvol : volume (region9 h) =
      ENNReal.ofReal (∫ x in Set.Icc 0 h, (f9 x - lineOE h x)) :=
    volume_regionBetween_eq_integral hline_int hf9_int measurableSet_Icc hle
  have hnonneg : 0 ≤ ∫ x in Set.Icc 0 h, (f9 x - lineOE h x) :=
    setIntegral_nonneg measurableSet_Icc fun x hx => sub_nonneg.mpr (hle x hx)
  calc
    beta9 h = (volume (region9 h)).toReal := rfl
    _ = (ENNReal.ofReal (∫ x in Set.Icc 0 h, (f9 x - lineOE h x))).toReal := by rw [hvol]
    _ = ∫ x in Set.Icc 0 h, (f9 x - lineOE h x) := ENNReal.toReal_ofReal hnonneg
    _ = ∫ x in Set.Ioc 0 h, (f9 x - lineOE h x) := integral_Icc_eq_integral_Ioc
    _ = ∫ x in (0 : ℝ)..h, (f9 x - lineOE h x) := (intervalIntegral.integral_of_le hh.le).symm

/-- Q9(b)(ii): β = 1 - (1/2)(h² + 2h + 2)e^(-h) for h > 0. -/
theorem m2_2026_q9b_ii {h : ℝ} (hh : 0 < h) :
    beta9 h = 1 - (1 / 2) * (h ^ 2 + 2 * h + 2) * Real.exp (-h) := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) h, HasDerivAt (fun t : ℝ => t) 1 x :=
    fun x _ => hasDerivAt_id x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    convert ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).neg using 1
    · ext t; simp
    · ring
  have hu' : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 h :=
    intervalIntegrable_const
  have hv' : IntervalIntegrable (fun x : ℝ => Real.exp (-x)) volume 0 h :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 h
  -- Integration by parts: ∫₀ʰ x e^(-x) dx = [-x e^(-x)]₀ʰ - ∫₀ʰ (-e^(-x)) dx
  have hibp : ∫ x in (0 : ℝ)..h, x * Real.exp (-x) =
      (-h * Real.exp (-h) - -(0 : ℝ) * Real.exp (-0)) -
        ∫ x in (0 : ℝ)..h, (-Real.exp (-x)) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    simp only [one_mul] at h1
    rw [h1]
    ring
  -- FTC: ∫₀ʰ e^(-x) dx = [-e^(-x)]₀ʰ
  have hexp_int : ∫ x in (0 : ℝ)..h, Real.exp (-x) = (-Real.exp (-h)) - (-Real.exp (-0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hv hv'
  -- FTC: ∫₀ʰ x dx = [x² / 2]₀ʰ
  have hx_int : ∫ x in (0 : ℝ)..h, x = h ^ 2 / 2 - 0 ^ 2 / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t : ℝ => t) (fun x _ => ?_)
      (continuous_id.intervalIntegrable 0 h)
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hf_int : IntervalIntegrable (fun x : ℝ => x * Real.exp (-x)) volume 0 h :=
    (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 h
  have hg_int : IntervalIntegrable (fun x : ℝ => Real.exp (-h) * x) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 h
  calc
    beta9 h = ∫ x in (0 : ℝ)..h, (f9 x - lineOE h x) := beta9_eq_integral hh
    _ = ∫ x in (0 : ℝ)..h, (x * Real.exp (-x) - Real.exp (-h) * x) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [f9, m2_2026_q9b_ii_lineOE hh x]
    _ = (∫ x in (0 : ℝ)..h, x * Real.exp (-x)) - Real.exp (-h) * (∫ x in (0 : ℝ)..h, x) := by
        rw [intervalIntegral.integral_sub hf_int hg_int, intervalIntegral.integral_const_mul]
    _ = ((-h * Real.exp (-h) - -(0 : ℝ) * Real.exp (-0)) -
          ∫ x in (0 : ℝ)..h, (-Real.exp (-x))) -
          Real.exp (-h) * (h ^ 2 / 2 - 0 ^ 2 / 2) := by
        rw [hibp, hx_int]
    _ = -h * Real.exp (-h) + ((-Real.exp (-h)) - (-Real.exp (-0))) -
          h ^ 2 * Real.exp (-h) / 2 := by
        rw [intervalIntegral.integral_neg, hexp_int]
        ring
    _ = -h * Real.exp (-h) + (-Real.exp (-h) + 1) - h ^ 2 * Real.exp (-h) / 2 := by
        rw [neg_zero, Real.exp_zero]
        ring
    _ = 1 - 2 * h * Real.exp (-h) / 2 - 2 * Real.exp (-h) / 2 -
          h ^ 2 * Real.exp (-h) / 2 := by
        ring
    _ = 1 - (1 / 2) * (h ^ 2 + 2 * h + 2) * Real.exp (-h) := by
        ring


/-! ### Q9(b)(iii): Related rates for α and β with h(t) = ln(t + 2) -/

/-- h(t) = ln(t + 2) for t ≥ 0. -/
noncomputable def h9 (t : ℝ) : ℝ :=
  Real.log (t + 2)

/-- For t ≥ 0, h(t) = ln(t + 2) > 0. -/
lemma h9_pos {t : ℝ} (ht : 0 ≤ t) : 0 < h9 t :=
  Real.log_pos (by linarith)

/-- dh/dt = 1 / (t + 2) for t ≥ 0. -/
theorem m2_2026_q9b_iii_dh {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt h9 (1 / (t + 2)) t :=
  ((hasDerivAt_id' t).add_const 2).log (by linarith)

/-- dα/dt = (h² e^(-h) / 2)(3 - h)(1 / (t + 2)) for t ≥ 0. -/
theorem m2_2026_q9b_iii_dalpha {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => alpha9 (h9 s))
      ((h9 t ^ 2 * Real.exp (-h9 t) / 2) * (3 - h9 t) * (1 / (t + 2))) t :=
  (m2_2026_q9b_i_deriv (h9_pos ht)).comp t (m2_2026_q9b_iii_dh ht)

/-- dβ/dh = h² e^(-h) / 2 for h > 0. -/
theorem m2_2026_q9b_iii_dbeta_dh {h : ℝ} (hh : 0 < h) :
    HasDerivAt beta9 (h ^ 2 * Real.exp (-h) / 2) h := by
  have heq : beta9 =ᶠ[nhds h]
      fun x : ℝ => 1 - (1 / 2 : ℝ) * ((x ^ 2 + 2 * x + 2) * Real.exp (-x)) := by
    filter_upwards [Ioi_mem_nhds hh] with x hx
    rw [m2_2026_q9b_ii hx]
    ring
  have hpoly : HasDerivAt (fun x : ℝ => x ^ 2 + 2 * x + 2) (2 * h + 2) h := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * h) h := by
      simpa using hasDerivAt_pow 2 h
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 h := by
      simpa using (hasDerivAt_id' h).const_mul (2 : ℝ)
    exact (h2.add h1).add_const 2
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-h) * (-1)) h :=
    (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id' h).neg
  have hd0 := (hasDerivAt_const h (1 : ℝ)).sub ((hpoly.mul hexp).const_mul (1 / 2 : ℝ))
  have hd := hd0.congr_of_eventuallyEq heq
  have hcalc : deriv beta9 h = h ^ 2 * Real.exp (-h) / 2 := by
    calc
      deriv beta9 h
          = deriv (fun x : ℝ =>
              1 - (1 / 2 : ℝ) * ((x ^ 2 + 2 * x + 2) * Real.exp (-x))) h := heq.deriv_eq
      _ = 0 - (1 / 2 : ℝ) * ((2 * h + 2) * Real.exp (-h) +
            (h ^ 2 + 2 * h + 2) * (Real.exp (-h) * (-1))) := hd0.deriv
      _ = -(1 / 2) * ((2 * h + 2) * Real.exp (-h) -
            (h ^ 2 + 2 * h + 2) * Real.exp (-h)) := by ring
      _ = h ^ 2 * Real.exp (-h) / 2 := by ring
  rw [← hcalc]
  exact hd.differentiableAt.hasDerivAt

/-- dβ/dt = (h² e^(-h) / 2)(1 / (t + 2)) for t ≥ 0. -/
theorem m2_2026_q9b_iii_dbeta {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => beta9 (h9 s))
      ((h9 t ^ 2 * Real.exp (-h9 t) / 2) * (1 / (t + 2))) t :=
  (m2_2026_q9b_iii_dbeta_dh (h9_pos ht)).comp t (m2_2026_q9b_iii_dh ht)

/-- Q9(b)(iii): When t = T ≥ 0 and dα/dt|_{t=T} = dβ/dt|_{t=T},
we have T = e² - 2 and the rate of change of α at t = T is 2 / e⁴. -/
theorem m2_2026_q9b_iii {T : ℝ} (hT : 0 ≤ T)
    (heq : deriv (fun s : ℝ => alpha9 (h9 s)) T =
           deriv (fun s : ℝ => beta9 (h9 s)) T) :
    T = Real.exp 2 - 2 ∧
    deriv (fun s : ℝ => alpha9 (h9 s)) T = 2 / Real.exp 4 := by
  set H := h9 T
  have hH_pos : 0 < H := h9_pos hT
  have hT2_pos : 0 < T + 2 := by linarith
  have hrate :
      (H ^ 2 * Real.exp (-H) / 2) * (3 - H) * (1 / (T + 2)) =
      (H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2)) := by
    rw [(m2_2026_q9b_iii_dalpha hT).deriv, (m2_2026_q9b_iii_dbeta hT).deriv] at heq
    exact heq
  -- As H > 0, e^(-H) > 0, and 1/(T + 2) > 0, cancel the common positive factor
  have hfac_pos : 0 < (H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2)) := by positivity
  have h3sub : 3 - H = 1 := by
    have hmul : (3 - H) * ((H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2))) =
        1 * ((H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2))) := by
      calc
        (3 - H) * ((H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2)))
            = (H ^ 2 * Real.exp (-H) / 2) * (3 - H) * (1 / (T + 2)) := by ring
        _ = (H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2)) := hrate
        _ = 1 * ((H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2))) := by ring
    exact mul_right_cancel₀ hfac_pos.ne' hmul
  have hH : H = 2 := by linarith
  -- ln(T + 2) = 2  ⟹  T + 2 = e²  ⟹  T = e² - 2
  have hT2 : T + 2 = Real.exp 2 := by
    calc
      T + 2 = Real.exp (Real.log (T + 2)) := (Real.exp_log hT2_pos).symm
      _ = Real.exp H := rfl
      _ = Real.exp 2 := by rw [hH]
  have hT_eq : T = Real.exp 2 - 2 := by linarith
  -- Rate of change of α when t = T equals dβ/dt|_{t = e² - 2} = 2 / e⁴
  have hda : deriv (fun s : ℝ => alpha9 (h9 s)) T = 2 / Real.exp 4 := by
    calc
      deriv (fun s : ℝ => alpha9 (h9 s)) T
          = deriv (fun s : ℝ => beta9 (h9 s)) T := heq
      _ = (H ^ 2 * Real.exp (-H) / 2) * (1 / (T + 2)) :=
          (m2_2026_q9b_iii_dbeta hT).deriv
      _ = (2 ^ 2 * Real.exp (-2) / 2) * (1 / Real.exp 2) := by
          rw [hH, hT2]
      _ = 2 * (Real.exp (-2) * Real.exp (-2)) := by
          rw [one_div, ← Real.exp_neg]
          ring
      _ = 2 * Real.exp (-4) := by
          rw [← Real.exp_add]
          norm_num
      _ = 2 / Real.exp 4 := by
          rw [Real.exp_neg, div_eq_mul_inv]
  exact ⟨hT_eq, hda⟩
