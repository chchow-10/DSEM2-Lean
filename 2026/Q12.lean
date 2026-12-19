import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Euclidean.Circumcenter

/-! ## HKDSE 2026 M2 Question 12
12. The position vectors of the points $P$, $Q$ and $R$ are
$\mathbf{i} + 2\mathbf{j} + 3\mathbf{k}$, $-\mathbf{i} - 2\mathbf{j} - 3\mathbf{k}$
and $7\mathbf{i} - 2\mathbf{j} + \mathbf{k}$ respectively.
Let $O$ be the origin.

(a) Prove that $\triangle PQR$ is an isosceles triangle. (2 marks)
(b) Let $M$ be the mid-point of $QR$ and $X$ be a point lying on $PM$ such that $PX : XM = \lambda : 1$.
Express $\overrightarrow{OX}$ in terms of $\lambda$. (3 marks)
(c) Denote the circumcircle of $\triangle PQR$ by $S$ and let $B$ be the region bounded by $S$.
Let $V$ be the point $(-1, 5, 2)$.

  (i) Find the position vector of the centre of $S$.
  (ii) Find the volume of the circular cone with vertex $V$ and base $B$.
  (iii) Let $Z$ be a point with position vector $\overrightarrow{OV} + k\overrightarrow{OR}$,
  where $k$ is a constant. Someone claims that the volume of the circular cone with vertex $Z$
  and base $B$ is independent of $k$. Do you agree? Explain your answer. (8 marks)

 -/


/- ======== Helpers ======== -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a 3D Euclidean vector x i + y j + z k -/
def vec3 (x y z : ℝ) : Vec3 :=
  WithLp.toLp 2 ![x, y, z]

lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [vec3]

lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp [vec3]

lemma vec3_smul (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> simp [vec3]

lemma vec3_norm (x y z : ℝ) :
    ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [vec3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma vec3_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (vec3 x₁ y₁ z₁) (vec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply]
  simp [vec3, Fin.sum_univ_three, RCLike.inner_apply]
  ring

/-- Cross product on Vec3 -/
def cross3 (u v : Vec3) : Vec3 :=
  vec3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma vec3_cross (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    cross3 (vec3 a₁ a₂ a₃) (vec3 b₁ b₂ b₃) =
      vec3 (a₂ * b₃ - a₃ * b₂) (a₃ * b₁ - a₁ * b₃) (a₁ * b₂ - a₂ * b₁) := by
  simp [cross3, vec3]


/-- Position vectors of P(1, 2, 3), Q(-1, -2, -3), R(7, -2, 1) -/
def OP : Vec3 := vec3 1 2 3
def OQ : Vec3 := vec3 (-1) (-2) (-3)
def OR : Vec3 := vec3 7 (-2) 1

/-- Triangle ABC is isosceles if at least two sides have equal length -/
def IsIsosceles (A B C : Vec3) : Prop :=
  ‖B - A‖ = ‖C - A‖ ∨ ‖A - B‖ = ‖C - B‖ ∨ ‖A - C‖ = ‖B - C‖

/-! ### Q12(a): Prove that △PQR is an isosceles triangle -/
lemma q12a_PR_vec : OR - OP = vec3 6 (-4) (-2) := by
    rw [OR, OP, vec3_sub]
    norm_num

lemma q12a_PQ_vec : OQ - OP = vec3 (-2) (-4) (-6) := by
    rw [OQ, OP, vec3_sub]
    norm_num

/-- Q12(a): △PQR is an isosceles triangle (since PQ = PR = √56). -/
theorem m2_2026_q12a : IsIsosceles OP OQ OR := by
  have q12a_PR_norm : ‖OR - OP‖ = Real.sqrt 56 := by
    rw [q12a_PR_vec, vec3_norm]
    norm_num
  have q12a_PQ_norm : ‖OQ - OP‖ = Real.sqrt 56 := by
    rw [q12a_PQ_vec, vec3_norm]
    norm_num
  left
  rw [q12a_PQ_norm, q12a_PR_norm]


/-! ### Q12(b): Express OX in terms of λ where M is the midpoint of QR and PX : XM = λ : 1 -/

/-- Mid-point M of QR: OM = (OQ + OR) / 2 -/
noncomputable def OM : Vec3 := midpoint ℝ OQ OR

lemma OM_eq : OM = (1 / 2 : ℝ) • (OQ + OR) := by
  rw [OM, midpoint_eq_smul_add, invOf_eq_inv, one_div]

lemma q12b_OM : OM = vec3 3 (-2) (-1) := by
  rw [OM_eq, OQ, OR, vec3_add, vec3_smul]
  norm_num

/-- Q12(b): If X lies on PM with PX : XM = lam : 1 (i.e. OX - OP = lam • (OM - OX)),
    then OX = ((1 + 3lam)/(1 + lam)) i + ((2 - 2lam)/(1 + lam)) j + ((3 - lam)/(1 + lam)) k. -/
theorem m2_2026_q12b {lam : ℝ} {OX : Vec3} (hlam : 0 < lam)
    (hX : OX - OP = lam • (OM - OX)) :
    OX = vec3 ((1 + 3 * lam) / (1 + lam)) ((2 - 2 * lam) / (1 + lam)) ((3 - lam) / (1 + lam)) := by
  have hne : 1 + lam ≠ 0 := by linarith
  -- Section formula: (1 + lam) • OX = OP + lam • OM
  have hcomb : (1 + lam) • OX = OP + lam • OM := by
    have h1 : OX - OP + (OP + lam • OX) = lam • (OM - OX) + (OP + lam • OX) :=
      congr_arg (· + (OP + lam • OX)) hX
    rw [smul_sub] at h1
    rw [add_smul, one_smul]
    calc
      OX + lam • OX = OX - OP + (OP + lam • OX) := by abel
      _ = lam • OM - lam • OX + (OP + lam • OX) := h1
      _ = OP + lam • OM := by abel
  have hsec : OX = (1 / (1 + lam)) • OP + (lam / (1 + lam)) • OM := by
    calc
      OX = (1 + lam)⁻¹ • ((1 + lam) • OX) := by rw [inv_smul_smul₀ hne]
      _ = (1 + lam)⁻¹ • (OP + lam • OM) := by rw [hcomb]
      _ = (1 + lam)⁻¹ • OP + ((1 + lam)⁻¹ * lam) • OM := by rw [smul_add, smul_smul]
      _ = (1 / (1 + lam)) • OP + (lam / (1 + lam)) • OM := by
          rw [show (1 + lam)⁻¹ * lam = lam / (1 + lam) by ring,
              show (1 + lam)⁻¹ = 1 / (1 + lam) by ring]
  calc
    OX = (1 / (1 + lam)) • OP + (lam / (1 + lam)) • OM := hsec
    _ = (1 / (1 + lam)) • vec3 1 2 3 + (lam / (1 + lam)) • vec3 3 (-2) (-1) := by
        rw [OP, q12b_OM]
    _ = vec3 ((1 + 3 * lam) / (1 + lam)) ((2 - 2 * lam) / (1 + lam)) ((3 - lam) / (1 + lam)) := by
        rw [vec3_smul, vec3_smul, vec3_add]
        ext i
        fin_cases i <;> simp [vec3] <;> ring


/-! ### Q12(c)(i): Find the position vector of the centre C of the circumcircle S -/

/-- P, Q, R are affinely independent, so they form a triangle in ℝ³. -/
lemma pqr_affineIndependent : AffineIndependent ℝ ![OP, OQ, OR] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_comb i
  rw [Finset.weightedVSub_eq_linear_combination _ hw_sum] at hw_comb
  have h0 := congr_fun (congr_arg WithLp.ofLp hw_comb) 0
  have h1 := congr_fun (congr_arg WithLp.ofLp hw_comb) 1
  have h2 := congr_fun (congr_arg WithLp.ofLp hw_comb) 2
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    OP, OQ, OR, vec3] at h0 h1 h2
  rw [Fin.sum_univ_three] at hw_sum
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  fin_cases i
  · exact hw0
  · exact hw1
  · exact hw2

/-- The triangle △PQR as a 2-simplex in ℝ³. -/
noncomputable def triPQR : Affine.Triangle ℝ Vec3 :=
  ⟨![OP, OQ, OR], pqr_affineIndependent⟩

/-- S: the circumcircle (2D circumsphere) of △PQR. -/
noncomputable def circumcircleS : EuclideanGeometry.Sphere Vec3 :=
  triPQR.circumsphere

/-- O is the midpoint of PQ: (OP + OQ) / 2 = 0 -/
lemma q12ci_mid_PQ : (1 / 2 : ℝ) • (OP + OQ) = 0 := by
  rw [OP, OQ, vec3_add, vec3_smul]
  ext i
  fin_cases i <;> simp [vec3]
/-- PQ · PR = 16 > 0 (so △PQR is acute, and C lies on segment PM) -/
lemma q12ci_acute : inner ℝ (OQ - OP) (OR - OP) = 16 := by
  rw [q12a_PQ_vec, q12a_PR_vec, vec3_inner]
  norm_num

/-- Q12(c)(i): Following the solution notes:
    1. O is the midpoint of PQ and CP = CQ, so OC ⊥ OP.
    2. PQ · PR = 16 > 0 and PQ = PR, so △PQR is acute; combined with C on line PM,
       we get `Sbtw ℝ OP C OM` (C lies strictly on segment PM).
    3. Let PC : CM = t : 1 (t > 0), apply Q12(b), and solve OC · OP = 0 to get t = 7/2. -/
theorem m2_2026_q12ci :
    circumcircleS.center = vec3 (23 / 9) (-10 / 9) (-1 / 9) := by
  set C : Vec3 := circumcircleS.center
  -- Step 1: C is equidistant from P, Q, R
  have hCP : ‖C - OP‖ = triPQR.circumradius := by
    rw [← dist_eq_norm, dist_comm]
    exact triPQR.dist_circumcenter_eq_circumradius 0
  have hCQ : ‖C - OQ‖ = triPQR.circumradius := by
    rw [← dist_eq_norm, dist_comm]
    exact triPQR.dist_circumcenter_eq_circumradius 1
  have hCR : ‖C - OR‖ = triPQR.circumradius := by
    rw [← dist_eq_norm, dist_comm]
    exact triPQR.dist_circumcenter_eq_circumradius 2
  -- Step 2: O is the midpoint of PQ (OQ = -OP), so OC ⊥ OP
  have hOQ : OQ = -OP := by
    rw [OQ, OP]; ext i; fin_cases i <;> simp [vec3]
  have hOC_perp_OP : inner ℝ C OP = 0 := by
    have hsq : ‖C - OP‖ ^ 2 = ‖C + OP‖ ^ 2 := by
      rw [hCP, ← hCQ, hOQ, sub_neg_eq_add]
    rw [norm_sub_sq_real, norm_add_sq_real] at hsq
    linarith
  -- Step 3: C lies in the plane of △PQR and on line PM (since PQ = PR and CQ = CR)
  have hC_span : C ∈ affineSpan ℝ (Set.range triPQR.points) :=
    triPQR.circumcenter_mem_affineSpan
  obtain ⟨w, hw_sum, hw_comb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hC_span
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hw_comb
  rw [Fin.sum_univ_three] at hw_sum hw_comb
  simp only [triPQR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hw_comb
  have hC_perp_QR : inner ℝ (C - OM) (OQ - OR) = 0 := by
    have hsq : ‖C - OQ‖ ^ 2 = ‖C - OR‖ ^ 2 := by rw [hCQ, hCR]
    have h1 : C - OQ = (C - OM) - (1 / 2 : ℝ) • (OQ - OR) := by rw [OM_eq]; module
    have h2 : C - OR = (C - OM) + (1 / 2 : ℝ) • (OQ - OR) := by rw [OM_eq]; module
    rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, inner_smul_right] at hsq
    linarith
  have hP_perp_QR : inner ℝ (OP - OM) (OQ - OR) = 0 := by
    rw [q12b_OM, OP, OQ, OR, vec3_sub, vec3_sub, vec3_inner]; norm_num
  have hC_sub_OM : C - OM = w 0 • (OP - OM) + ((w 1 - w 2) / 2) • (OQ - OR) := by
    have hOM2 : (2 : ℝ) • OM = OQ + OR := by rw [OM_eq]; module
    have hsum : C - OM = (w 0 • OP + w 1 • OQ + w 2 • OR) - (w 0 + w 1 + w 2) • OM := by
      rw [← hw_comb, hw_sum, one_smul]
    rw [hsum]
    calc (w 0 • OP + w 1 • OQ + w 2 • OR) - (w 0 + w 1 + w 2) • OM
        = w 0 • (OP - OM) + ((w 1 - w 2) / 2) • (OQ - OR)
            + ((w 1 + w 2) / 2) • (OQ + OR - (2 : ℝ) • OM) := by module
      _ = w 0 • (OP - OM) + ((w 1 - w 2) / 2) • (OQ - OR) := by
            rw [hOM2, sub_self, smul_zero, add_zero]
  have hw12 : w 1 = w 2 := by
    have hinner := hC_perp_QR
    rw [hC_sub_OM, inner_add_left, inner_smul_left, inner_smul_left, hP_perp_QR,
      mul_zero, zero_add, real_inner_self_eq_norm_sq] at hinner
    have hQR_ne : ‖OQ - OR‖ ^ 2 ≠ 0 := by
      rw [OQ, OR, vec3_sub, vec3_norm]; norm_num
    have hcoeff : (w 1 - w 2) / 2 = 0 := (mul_eq_zero.mp hinner).resolve_right hQR_ne
    linarith
  set s : ℝ := 2 * w 1
  have hC_line : C = (1 - s) • OP + s • OM := by
    have hw0 : w 0 = 1 - s := by linarith
    rw [hw_comb, hw0, ← hw12, OM_eq]
    dsimp only [s]
    module
  -- Step 4: PQ · PR = 16 > 0 (△PQR is acute), hence C lies strictly on segment PM (Sbtw ℝ OP C OM)
  have hPQ_PR : inner ℝ (OQ - OP) (OR - OP) = 16 := by
    rw [OP, OQ, OR, vec3_sub, vec3_sub, vec3_inner]; norm_num
  have hPQ_PR_pyth : inner ℝ (OQ - OP) (OR - OP) = ‖OM - OP‖ ^ 2 - ‖OQ - OM‖ ^ 2 := by
    have hQ : OQ - OP = (OM - OP) + (OQ - OM) := by abel
    have hR : OR - OP = (OM - OP) - (OQ - OM) := by rw [OM_eq]; module
    rw [hQ, hR, inner_add_left,
      inner_sub_right (OM - OP) (OM - OP) (OQ - OM),
      inner_sub_right (OQ - OM) (OM - OP) (OQ - OM),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (OQ - OM) (OM - OP)]
    ring
  have h_eq_sq : (2 * s - 1) * ‖OM - OP‖ ^ 2 = ‖OQ - OM‖ ^ 2 := by
    have hsq : ‖C - OP‖ ^ 2 = ‖C - OQ‖ ^ 2 := by rw [hCP, hCQ]
    have h1 : C - OP = s • (OM - OP) := by rw [hC_line]; module
    have h2 : C - OQ = (s - 1) • (OM - OP) - (OQ - OM) := by rw [hC_line]; module
    have hperp : inner ℝ (OM - OP) (OQ - OM) = 0 := by
      have hQM : OQ - OM = (1 / 2 : ℝ) • (OQ - OR) := by rw [OM_eq]; module
      have hMP : OM - OP = -(OP - OM) := by abel
      rw [hQM, hMP, inner_neg_left, inner_smul_right, hP_perp_QR]; ring
    rw [h1, h2, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, hperp] at hsq
    simp only [Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    linarith
  have hPM_pos : 0 < ‖OM - OP‖ ^ 2 := by
    rw [q12b_OM, OP, vec3_sub, vec3_norm]; norm_num
  have hQM_pos : 0 < ‖OQ - OM‖ ^ 2 := by
    rw [q12b_OM, OQ, vec3_sub, vec3_norm]; norm_num
  have hs_pos : 0 < s := by nlinarith
  have hs_lt_one : s < 1 := by nlinarith
  /- C lies strictly between P and M. -/
  have hSbtw : Sbtw ℝ OP C OM := by
    have hOM_ne_OP : OM ≠ OP := by
      intro h; rw [h, sub_self, norm_zero] at hPM_pos; norm_num at hPM_pos
    refine ⟨⟨s, ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_module, hC_line]
    · intro h
      have h0 : s • (OM - OP) = 0 := by rw [← sub_eq_zero.mpr h, hC_line]; module
      rcases smul_eq_zero.mp h0 with hs0 | hdiff
      · linarith
      · exact hOM_ne_OP (sub_eq_zero.mp hdiff)
    · intro h
      have h0 : (1 - s) • (OP - OM) = 0 := by rw [← sub_eq_zero.mpr h, hC_line]; module
      rcases smul_eq_zero.mp h0 with hs0 | hdiff
      · linarith
      · exact hOM_ne_OP (sub_eq_zero.mp hdiff).symm
  -- Step 5: Let PC : CM = t : 1 (t > 0), apply Q12(b), and solve OC · OP = 0
  set t : ℝ := s / (1 - s)
  have ht_pos : 0 < t := div_pos hs_pos (by linarith)
  have h_on_PM : C - OP = t • (OM - C) := by
    have h1s : 1 - s ≠ 0 := by linarith
    have hmul : (1 - s) • (C - OP) = s • (OM - C) := by rw [hC_line]; module
    calc C - OP = (1 - s)⁻¹ • ((1 - s) • (C - OP)) := by rw [inv_smul_smul₀ h1s]
      _ = (1 - s)⁻¹ • (s • (OM - C)) := by rw [hmul]
      _ = t • (OM - C) := by rw [smul_smul]; dsimp only [t]; rw [div_eq_inv_mul]
  have hOC := m2_2026_q12b ht_pos h_on_PM
  rw [hOC, OP, vec3_inner] at hOC_perp_OP
  have hne : 1 + t ≠ 0 := by linarith
  have ht_eq : (-4 * t + 14) / (1 + t) = 0 := by
    rw [← hOC_perp_OP]; ring
  have ht_val : t = 7 / 2 := by
    have hnum : -4 * t + 14 = 0 := (div_eq_zero_iff.mp ht_eq).resolve_right hne
    linarith
  rw [hOC, ht_val]
  ext i
  fin_cases i <;> simp [vec3] <;> norm_num

/- ========= Proof for the volume of a cone ======== -/
/-- Closed circular disk of radius r and centre C in the plane with unit normal n. -/
def baseDisk (C n : Vec3) (r : ℝ) : Set Vec3 :=
  { b : Vec3 | inner ℝ (b - C) n = 0 ∧ ‖b - C‖ ≤ r }

/-- Solid circular cone with vertex V and base B (union of all line segments from V to B). -/
def coneOver (V : Vec3) (B : Set Vec3) : Set Vec3 :=
  { p : Vec3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B, p = (1 - t) • V + t • b }

section ConeVolume

open MeasureTheory

/-- Standard unit circular cone in Vec3: 0 ≤ z ≤ 1 and x² + y² ≤ (1 - z)². -/
private def stdCone : Set Vec3 :=
  { p : Vec3 | p 2 ∈ Set.Icc (0 : ℝ) 1 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (1 - p 2) ^ 2 }

/-- Volume of the standard unit circular cone is π / 3. -/
private lemma volume_stdCone :
    volume stdCone = ENNReal.ofReal (Real.pi / 3) := by
  -- Measure-preserving equivalence (ℝ × ℂ) ≃ᵐ Vec3 sending (z, w) ↦ (w.re, w.im, z)
  -- Measure-preserving equivalence (ℝ × ℂ) ≃ᵐ Vec3 sending (z, w) ↦ (w.re, w.im, z)
  let e1 : ℝ × ℂ ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr Complex.measurableEquivPi
  let e2 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  let e3 : (Fin 3 → ℝ) ≃ᵐ Vec3 :=
    MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e : ℝ × ℂ ≃ᵐ Vec3 := (e1.trans e2).trans e3
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp <|
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.comp <|
        (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi
  -- Pull stdCone back to ℝ × ℂ
  let stdConeProd : Set (ℝ × ℂ) := { p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 1 - p.1 }
  have hpre : e ⁻¹' stdCone = stdConeProd := by
    ext ⟨z, w⟩
    have he_val : e (z, w) = vec3 w.re w.im z := by
      ext i
      have h2 : e (z, w) i =
          Fin.insertNth (α := fun _ : Fin 3 => ℝ) 2 z (Complex.measurableEquivPi w) i := rfl
      rw [h2]
      fin_cases i
      · change Complex.measurableEquivPi w 0 = w.re
        simp [Complex.measurableEquivPi]
      · change Complex.measurableEquivPi w 1 = w.im
        simp [Complex.measurableEquivPi]
      · rfl
    simp [stdCone, stdConeProd, he_val, vec3, -Set.mem_Icc]
    intro hz
    have hz1 : 0 ≤ 1 - z := by linarith [hz.2]
    constructor
    · intro hsq
      have h1 : ‖w‖ ^ 2 ≤ (1 - z) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simpa [sq] using hsq
      nlinarith [norm_nonneg w]
    · intro hle
      have hsq : ‖w‖ ^ 2 ≤ (1 - z) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hle 2
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simpa [sq] using hsq
  rw [← he.measure_preimage_emb e.measurableEmbedding, hpre]
  -- Evaluate volume stdConeProd by Fubini (Tonelli)
  have hmeas : MeasurableSet stdConeProd :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_le (continuous_norm.comp continuous_snd).measurable
        (continuous_const.sub continuous_fst).measurable)
  rw [show (volume : Measure (ℝ × ℂ)) = volume.prod volume from rfl, Measure.prod_apply hmeas]
  have hslice : ∀ z : ℝ,
      volume (Prod.mk z ⁻¹' stdConeProd) =
        (Set.Icc (0 : ℝ) 1).indicator (fun z => ENNReal.ofReal ((1 - z) ^ 2) * ENNReal.ofReal Real.pi) z := by
    intro z
    by_cases hz : z ∈ Set.Icc (0 : ℝ) 1
    · have hset : Prod.mk z ⁻¹' stdConeProd = Metric.closedBall (0 : ℂ) (1 - z) := by
        ext w
        simp [stdConeProd, hz, -Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
      rw [hset, Set.indicator_of_mem hz, Complex.volume_closedBall,
          ENNReal.ofReal_pow (by linarith [hz.2]),
          ENNReal.ofReal_eq_coe_nnreal Real.pi_nonneg]
      rfl
    · have hset : Prod.mk z ⁻¹' stdConeProd = ∅ := by
        ext w
        simp [stdConeProd, hz, -Set.mem_Icc]
      rw [hset, Set.indicator_of_notMem hz, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, lintegral_mul_const _ (by fun_prop)]
  -- Convert the set lintegral on [0, 1] to an interval integral
  have hint_eq :
      ∫⁻ z in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - z) ^ 2) = ENNReal.ofReal (1 / 3) := by
    have hcont : Continuous (fun z : ℝ => (1 - z) ^ 2) := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc)
          (ae_of_all _ (fun z => sq_nonneg (1 - z)))]
    congr 1
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun z : ℝ => -((1 - z) ^ 3) / 3) ((1 - x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun z : ℝ => 1 - z) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      convert ((h1.pow 3).neg).div_const 3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  rw [hint_eq, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

open scoped Matrix

/-- Complete any unit vector n ∈ Vec3 to an orthonormal frame (u, v, n). -/
private lemma exists_orthonormal_frame (n : Vec3) (hn : ‖n‖ = 1) :
    ∃ u v : Vec3,
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      inner ℝ u v = 0 ∧ inner ℝ u n = 0 ∧ inner ℝ v n = 0 ∧
      (∀ x : Vec3, x = (inner ℝ x u) • u + (inner ℝ x v) • v + (inner ℝ x n) • n) ∧
      (cross3 u v = n ∨ cross3 u v = -n) := by
  have hn_vec : n = vec3 (n 0) (n 1) (n 2) := by
    ext i; fin_cases i <;> simp [vec3]
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hn
    rw [hn_vec, vec3_norm, Real.sq_sqrt (by positivity)] at h
    linarith
  -- Helper: once (u, v, n) are orthonormal, Q * Qᵀ = 1 ⇒ Qᵀ * Q = 1 gives the basis expansion
  have mk_expand : ∀ u v : Vec3,
      ‖u‖ = 1 → ‖v‖ = 1 →
      inner ℝ u v = 0 → inner ℝ u n = 0 → inner ℝ v n = 0 →
      ∀ x : Vec3, x = (inner ℝ x u) • u + (inner ℝ x v) • v + (inner ℝ x n) • n := by
    intro u v hu hv huv hun hvn x
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![fun j => u j, fun j => v j, fun j => n j]
    have hinner_eq : ∀ a b : Vec3, inner ℝ a b = ∑ k : Fin 3, a k * b k := by
      intro a b
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
    have hnorm_sq : ∀ a : Vec3, ‖a‖ = 1 → ∑ k : Fin 3, a k * a k = 1 := by
      intro a ha
      have h : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
      rwa [hinner_eq] at h
    have hQQ : Q * Qᵀ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.transpose_apply,
              hnorm_sq u hu, hnorm_sq v hv, hnorm_sq n hn]
      · simpa [hinner_eq] using huv
      · simpa [hinner_eq] using hun
      · simpa [hinner_eq, mul_comm] using huv
      · simpa [hinner_eq] using hvn
      · simpa [hinner_eq, mul_comm] using hun
      · simpa [hinner_eq, mul_comm] using hvn
    have hQtQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQ
    ext i
    have hi : ∑ j : Fin 3, (Qᵀ * Q) i j * x j = x i := by
      simp [hQtQ, Matrix.one_apply]
    rw [← hi]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Q, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hinner_eq]
    ring
  by_cases h01 : n 0 = 0 ∧ n 1 = 0
  · refine ⟨vec3 1 0 0, vec3 0 1 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vec3_norm]; norm_num
    · rw [vec3_norm]; norm_num
    · rw [vec3_inner]; norm_num
    · rw [hn_vec, vec3_inner, h01.1]; ring
    · rw [hn_vec, vec3_inner, h01.2]; ring
    · apply mk_expand
      · rw [vec3_norm]; norm_num
      · rw [vec3_norm]; norm_num
      · rw [vec3_inner]; norm_num
      · rw [hn_vec, vec3_inner, h01.1]; ring
      · rw [hn_vec, vec3_inner, h01.2]; ring
    · have hc : n 2 = 1 ∨ n 2 = -1 := by
        have : n 2 ^ 2 = 1 := by nlinarith [h01.1, h01.2, hn_sq]
        rcases sq_eq_one_iff.mp this with h | h <;> simp [h]
      rcases hc with hc | hc
      · left
        rw [vec3_cross, hn_vec, h01.1, h01.2, hc]
        ext i; fin_cases i <;> simp [vec3]
      · right
        rw [vec3_cross, hn_vec, h01.1, h01.2, hc]
        ext i; fin_cases i <;> simp [vec3]
  · set a := n 0
    set b := n 1
    set c := n 2
    set s := Real.sqrt (a ^ 2 + b ^ 2)
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp h01 with ha | hb
      · positivity
      · positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hab_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hab_pos)
    let u := vec3 (-b / s) (a / s) 0
    let v := vec3 (-a * c / s) (-b * c / s) s
    have hu : ‖u‖ = 1 := by
      rw [vec3_norm]
      have h : (-b / s) ^ 2 + (a / s) ^ 2 + 0 ^ 2 = 1 := by
        field_simp [hs_ne]; linarith [hs_sq]
      rw [h, Real.sqrt_one]
    have hv : ‖v‖ = 1 := by
      rw [vec3_norm]
      have h : (-a * c / s) ^ 2 + (-b * c / s) ^ 2 + s ^ 2 = 1 := by
        field_simp [hs_ne]
        linear_combination (c ^ 2 - s ^ 2) * hs_sq.symm + s ^ 2 * hn_sq
      rw [h, Real.sqrt_one]
    have huv : inner ℝ u v = 0 := by
      rw [vec3_inner]; field_simp [hs_ne]; ring
    have hun : inner ℝ u n = 0 := by
      rw [hn_vec, vec3_inner]; field_simp [hs_ne]; ring
    have hvn : inner ℝ v n = 0 := by
      rw [hn_vec, vec3_inner]; field_simp [hs_ne]
      linear_combination c * hs_sq
    refine ⟨u, v, hu, hv, huv, hun, hvn, mk_expand u v hu hv huv hun hvn, Or.inl ?_⟩
    rw [vec3_cross, hn_vec]
    ext i
    fin_cases i <;> simp [vec3] <;> field_simp [hs_ne]
    linear_combination c * hs_sq.symm

/-- Volume of a circular cone with vertex V and circular base disk of centre C,
    unit normal n, and radius r ≥ 0 is (1/3) π r² |⟨V - C, n⟩|. -/
lemma volume_coneOver_baseDisk (V C n : Vec3) (r : ℝ) (hn : ‖n‖ = 1) (hr : 0 ≤ r) :
    volume.real (coneOver V (baseDisk C n r)) =
      (1 / 3 : ℝ) * Real.pi * r ^ 2 * |inner ℝ (V - C) n| := by
  obtain ⟨u, v, hu, hv, huv, hun, hvn, hexpand, hcross⟩ := exists_orthonormal_frame n hn
  -- Linear map L sending stdCone to the shifted cone (coneOver V B) - C
  let L : Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun p => p 0 • (r • u) + p 1 • (r • v) + p 2 • (V - C)
      map_add' := fun p q => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_assoc] }
  -- Step 1: coneOver V (baseDisk C n r) = (C + ·) '' (L '' stdCone)
  have himage : coneOver V (baseDisk C n r) = (fun x => C + x) '' (L '' stdCone) := by
    ext q
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨t, ht, b, ⟨hbn, hbr⟩, rfl⟩
      by_cases hr0 : r = 0
      · have hbC : b = C := by
          rw [hr0] at hbr
          exact sub_eq_zero.mp (norm_le_zero_iff.mp hbr)
        refine ⟨vec3 0 0 (1 - t), ?_, ?_⟩
        · simp only [stdCone, Set.mem_ofPred_eq, vec3,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
  Matrix.cons_val_two, Matrix.tail_cons]
          exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [sq_nonneg]⟩
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, vec3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons, zero_smul, zero_add, hbC]
          module
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        let x := inner ℝ (b - C) u / r
        let y := inner ℝ (b - C) v / r
        have hb_exp : b - C = (r * x) • u + (r * y) • v := by
          have h := hexpand (b - C)
          rw [hbn, zero_smul, add_zero] at h
          dsimp only [x, y]
          rw [mul_div_cancel₀ _ hr0, mul_div_cancel₀ _ hr0]
          exact h
        have hxy : x ^ 2 + y ^ 2 ≤ 1 := by
          have hnorm : ‖b - C‖ ^ 2 = (r * x) ^ 2 + (r * y) ^ 2 := by
            rw [hb_exp, norm_add_sq_real, norm_smul, norm_smul, hu, hv,
                inner_smul_left, inner_smul_right, huv]
            simp [Real.norm_eq_abs, mul_pow, sq_abs]
          have hsq : (r * x) ^ 2 + (r * y) ^ 2 ≤ r ^ 2 := by
            rw [← hnorm]
            exact pow_le_pow_left₀ (norm_nonneg _) hbr 2
          nlinarith [sq_pos_of_pos hr_pos]
        refine ⟨vec3 (t * x) (t * y) (1 - t), ?_, ?_⟩
        · simp only [stdCone, Set.mem_ofPred_eq, vec3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
          have : (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) := by ring
          rw [this, show 1 - (1 - t) = t by ring]
          nlinarith [sq_nonneg t]
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, vec3,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Matrix.cons_val_two, Matrix.tail_cons]
          have hbc : b = C + (r * x) • u + (r * y) • v := by
            rw [add_assoc, ← hb_exp]; abel
          rw [hbc]
          simp only [smul_add, smul_smul]
          module
    · rintro ⟨p, hp, rfl⟩
      set t := 1 - p 2
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
      by_cases ht0 : t = 0
      · have hp2 : p 2 = 1 := by linarith
        have hp0 : p 0 = 0 := by nlinarith [hp.2, hp2]
        have hp1 : p 1 = 0 := by nlinarith [hp.2, hp2]
        refine ⟨0, ⟨le_rfl, by norm_num⟩, C, ⟨by simp, by simp [hr]⟩, ?_⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hp0, hp1, hp2]
        module
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        let b := C + (r * (p 0 / t)) • u + (r * (p 1 / t)) • v
        have hb_sub : b - C = (r * (p 0 / t)) • u + (r * (p 1 / t)) • v := by
          dsimp only [b]; abel
        have hb_mem : b ∈ baseDisk C n r := by
          refine ⟨?_, ?_⟩
          · rw [hb_sub, inner_add_left, inner_smul_left, inner_smul_left, hun, hvn]
            simp
          · have hnorm : ‖b - C‖ ^ 2 = (r * (p 0 / t)) ^ 2 + (r * (p 1 / t)) ^ 2 := by
              rw [hb_sub, norm_add_sq_real, norm_smul, norm_smul, hu, hv,
                  inner_smul_left, inner_smul_right, huv]
              simp [Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
            have hle : ‖b - C‖ ^ 2 ≤ r ^ 2 := by
              rw [hnorm]
              have h1 : (p 0 / t) ^ 2 + (p 1 / t) ^ 2 ≤ 1 := by
                have h2 : (p 0 ^ 2 + p 1 ^ 2) / t ^ 2 ≤ 1 := by
                  rw [div_le_one (sq_pos_of_pos ht_pos)]
                  exact hp.2
                linarith [show (p 0 / t) ^ 2 + (p 1 / t) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / t ^ 2 by ring_nf]
              nlinarith [sq_nonneg r]
            nlinarith [norm_nonneg (b - C)]
        refine ⟨t, ht, b, hb_mem, ?_⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, b, smul_add, smul_smul]
        have h0 : t * (r * (p 0 / t)) = p 0 * r := by field_simp [ht0]
        have h1 : t * (r * (p 1 / t)) = p 1 * r := by field_simp [ht0]
        have h2 : 1 - t = p 2 := by linarith
        rw [h0, h1, h2]
        module
  -- Step 2: |L.det| = r² |⟨V - C, n⟩|
  have hdet : |L.det| = r ^ 2 * |inner ℝ (V - C) n| := by
    let eB := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix eB L, Matrix.det_fin_three]
    have hM : ∀ i j : Fin 3,
        LinearMap.toMatrix eB eB L i j =
          if j = 0 then r * u i else if j = 1 then r * v i else (V - C) i := by
      intro i j
      rw [LinearMap.toMatrix_apply]
      fin_cases j <;> simp [eB, L]
    have hdet_eq :
        (LinearMap.toMatrix eB eB L).det =
          r ^ 2 * inner ℝ (V - C) (cross3 u v) := by
      rw [Matrix.det_fin_three]
      simp only [hM, ↓reduceIte, Fin.one_eq_zero_iff, Fin.isValue, Fin.reduceEq]
      rw [PiLp.inner_apply]
      simp [cross3, vec3, Fin.sum_univ_three, RCLike.inner_apply]
      ring
    rw [← Matrix.det_fin_three, hdet_eq, abs_mul, abs_of_nonneg (sq_nonneg r)]
    rcases hcross with hc | hc
    · rw [hc]
    · rw [hc, inner_neg_right, abs_neg]
  -- Step 3: Apply translation invariance and addHaar_image_linearMap
  have htrans : ∀ s : Set Vec3, volume ((fun x => C + x) '' s) = volume s := by
    intro s
    have h : (fun x => C + x) '' s = (fun x => -C + x) ⁻¹' s := by
      ext y
      exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy => ⟨-C + y, hy, by abel⟩⟩
    rw [h, measure_preimage_add]
  have hvol : volume (coneOver V (baseDisk C n r)) =
      ENNReal.ofReal ((1 / 3 : ℝ) * Real.pi * r ^ 2 * |inner ℝ (V - C) n|) := by
    rw [himage, htrans, Measure.addHaar_image_linearMap, hdet, volume_stdCone,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (by positivity)]

end ConeVolume

/-! ### Q12(c)(ii): Find the volume of the circular cone with vertex V and base B -/

/-- Centre C of the circumcircle S from Q12(c)(i) -/
noncomputable def OC0 : Vec3 := vec3 (23 / 9) (-10 / 9) (-1 / 9)

/-- Vertex V(-1, 5, 2) -/
def OV : Vec3 := vec3 (-1) 5 2

/-- Radius of S: |PC| = 14/3 -/
lemma q12cii_radius : ‖OC0 - OP‖ = 14 / 3 := by
  rw [OC0, OP, vec3_sub, vec3_norm]
  rw [show (23 / 9 - 1 : ℝ) ^ 2 + (-10 / 9 - 2) ^ 2 + (-1 / 9 - 3) ^ 2 = (14 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- Normal vector to the plane of △PQR: PQ × PR = -16i - 40j + 32k -/
lemma q12cii_normal : cross3 (OQ - OP) (OR - OP) = vec3 (-16) (-40) 32 := by
  rw [q12a_PQ_vec, q12a_PR_vec, vec3_cross]
  norm_num

/-- |PQ × PR| = √2880 = 24√5 -/
lemma q12cii_normal_norm : ‖cross3 (OQ - OP) (OR - OP)‖ = 24 * Real.sqrt 5 := by
  rw [q12cii_normal, vec3_norm]
  rw [show (-16 : ℝ) ^ 2 + (-40) ^ 2 + 32 ^ 2 = 24 ^ 2 * 5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Unit normal to the plane of △PQR -/
noncomputable def planeNormal : Vec3 :=
  (1 / ‖cross3 (OQ - OP) (OR - OP)‖) • cross3 (OQ - OP) (OR - OP)

lemma q12cii_planeNormal_norm : ‖planeNormal‖ = 1 := by
  rw [planeNormal, norm_smul, Real.norm_eq_abs, abs_of_pos, one_div_mul_cancel]
  · rw [q12cii_normal_norm]; positivity
  · rw [q12cii_normal_norm]; positivity

/-- Base region B bounded by the circumcircle S of △PQR -/
noncomputable def baseB : Set Vec3 :=
  baseDisk OC0 planeNormal ‖OC0 - OP‖

/-- O lies on the plane of base B, so OC0 · (PQ × PR) = 0 -/
lemma q12cii_OC0_in_plane : inner ℝ OC0 (cross3 (OQ - OP) (OR - OP)) = 0 := by
  rw [OC0, q12cii_normal, vec3_inner]
  norm_num

/-- Height of the circular cone with vertex V and base B is √5 -/
lemma q12cii_height : |inner ℝ (OV - OC0) planeNormal| = Real.sqrt 5 := by
  rw [inner_sub_left, planeNormal, inner_smul_right, inner_smul_right,
      q12cii_OC0_in_plane, mul_zero, sub_zero, q12cii_normal_norm, q12cii_normal, OV, vec3_inner]
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hpos5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hval : 1 / (24 * Real.sqrt 5) * ((-1 : ℝ) * -16 + 5 * -40 + 2 * 32) = -Real.sqrt 5 := by
    field_simp [ne_of_gt hpos5]
    nlinarith [hsq5]
  rw [hval, abs_neg, abs_of_pos hpos5]

/-- Q12(c)(ii): Volume of the circular cone with vertex V and base B is 196√5 π / 27. -/
theorem m2_2026_q12cii :
    MeasureTheory.volume.real (coneOver OV baseB) = 196 * Real.sqrt 5 * Real.pi / 27 := by
  rw [baseB, volume_coneOver_baseDisk OV OC0 planeNormal ‖OC0 - OP‖
        q12cii_planeNormal_norm (norm_nonneg _),
      q12cii_radius, q12cii_height]
  ring

noncomputable def OC : Vec3 := vec3 (23 / 9) (-10 / 9) (-1 / 9)

/-- ### Q12(c)(iii): Let Z have position vector OV + k • OR.
    Following the alternative solution:
    1. OR · (PQ × PR) = 0,
    2. The height from Z to the base plane is |(OV + k • OR) · (PQ × PR)| / ‖PQ × PR‖ = √5,
    3. Hence the cone volume is 196√5π / 27, independent of k (so we agree). -/
theorem q12_c_iii_volume (k : ℝ) :
    let N : Vec3 := cross3 (OQ - OP) (OR - OP)
    let n : Vec3 := (‖N‖)⁻¹ • N
    let B : Set Vec3 := baseDisk OC n (14 / 3)
    MeasureTheory.volume.real (coneOver (OV + k • OR) B) = 196 * Real.sqrt 5 * Real.pi / 27 := by
  intro N n B
  -- Step 1: Normal vector N = PQ × PR = (-16, -40, 32) and ‖N‖ = 24√5
  have hN : N = vec3 (-16) (-40) 32 := by
    ext i; fin_cases i <;> simp [N, cross3, OP, OQ, OR, vec3] <;> norm_num
  have hN_norm : ‖N‖ = 24 * Real.sqrt 5 := by
    rw [hN, vec3_norm]
    have h2880 : (-16 : ℝ) ^ 2 + (-40) ^ 2 + 32 ^ 2 = 24 ^ 2 * 5 := by norm_num
    rw [h2880, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hN_pos : 0 < ‖N‖ := by
    rw [hN_norm]; positivity
  have hn : ‖n‖ = 1 := by
    simp [n, norm_smul, inv_mul_cancel₀ hN_pos.ne']
  -- Step 2: OR · (PQ × PR) = 0, OC · (PQ × PR) = 0 (O lies on the base plane), OV · (PQ × PR) = -120
  have hOR_N : inner ℝ OR N = 0 := by
    rw [hN, PiLp.inner_apply]
    simp [Fin.sum_univ_three, RCLike.inner_apply, OR, vec3]
    norm_num
  have hOC_N : inner ℝ OC N = 0 := by
    rw [hN, PiLp.inner_apply]
    simp [Fin.sum_univ_three, RCLike.inner_apply, OC, vec3]
    norm_num
  have hOV_N : inner ℝ OV N = -120 := by
    rw [hN, PiLp.inner_apply]
    simp [Fin.sum_univ_three, RCLike.inner_apply, OV, vec3]
    norm_num
  -- Step 3: Height of cone with vertex Z = OV + k • OR is independent of k and equals √5
  have hheight : |inner ℝ ((OV + k • OR) - OC) n| = Real.sqrt 5 := by
    have h1 : inner ℝ ((OV + k • OR) - OC) n = ‖N‖⁻¹ * inner ℝ ((OV + k • OR) - OC) N := by
      simp only [n, inner_smul_right]
    have h2 : inner ℝ ((OV + k • OR) - OC) N = inner ℝ OV N := by
      rw [inner_sub_left, inner_add_left, inner_smul_left]
      simp [hOR_N, hOC_N]
    rw [h1, h2, hOV_N, hN_norm]
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 24 * Real.sqrt 5)]
    have habs : |(-120 : ℝ)| = 120 := by norm_num
    rw [habs]
    field_simp [h5.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  -- Step 4: Apply cone volume formula
  rw [volume_coneOver_baseDisk (OV + k • OR) OC n (14 / 3) hn (by norm_num), hheight]
  ring

/-- The claim holds: the volume of the circular cone with vertex Z and base B is independent of k. -/
theorem q12_c_iii_agree :
    let N : Vec3 := cross3 (OQ - OP) (OR - OP)
    let n : Vec3 := (‖N‖)⁻¹ • N
    let B : Set Vec3 := baseDisk OC n (14 / 3)
    ∃ v : ℝ, ∀ k : ℝ, MeasureTheory.volume.real (coneOver (OV + k • OR) B) = v :=
  ⟨196 * Real.sqrt 5 * Real.pi / 27, q12_c_iii_volume⟩
