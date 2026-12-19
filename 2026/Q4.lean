import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-- Q4(a): 1 - cos 2x + cos 4x - cos 6x = 4 sin x cos 2x sin 3x -/
theorem m2_2026_q4a (x : ℝ) :
    1 - Real.cos (2 * x) + Real.cos (4 * x) - Real.cos (6 * x) =
    4 * Real.sin x * Real.cos (2 * x) * Real.sin (3 * x) := by
  calc
    1 - Real.cos (2 * x) + Real.cos (4 * x) - Real.cos (6 * x)
      = (1 - Real.cos (6 * x)) - (Real.cos (2 * x) - Real.cos (4 * x)) := by
        ring
    _ = 2 * Real.sin (3 * x) ^ 2 + 2 * Real.sin (3 * x) * Real.sin (-x) := by
        have h1 : 1 - Real.cos (6 * x) = 2 * Real.sin (3 * x) ^ 2 := by
          rw [show 6 * x = 2 * (3 * x) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (3 * x)]
        have h2 : Real.cos (2 * x) - Real.cos (4 * x) =
            -2 * Real.sin (3 * x) * Real.sin (-x) := by
          rw [Real.cos_sub_cos,
            show (2 * x + 4 * x) / 2 = 3 * x by ring,
            show (2 * x - 4 * x) / 2 = -x by ring]
        linarith
    _ = 2 * Real.sin (3 * x) * (Real.sin (3 * x) - Real.sin x) := by
        rw [Real.sin_neg]
        ring
    _ = 2 * Real.sin (3 * x) * (2 * Real.cos (2 * x) * Real.sin x) := by
        rw [Real.sin_sub_sin,
          show (3 * x - x) / 2 = x by ring,
          show (3 * x + x) / 2 = 2 * x by ring]
        ring
    _ = 4 * Real.sin x * Real.cos (2 * x) * Real.sin (3 * x) := by
        ring


/-- For θ ∈ [0, 4π/3], cos θ = 0 iff θ = π/2 -/
lemma cos_eq_zero_iff_eq_pi_div_two {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 4 * Real.pi / 3) :
    Real.cos θ = 0 ↔ θ = Real.pi / 2 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Case 1: 0 ≤ θ < π/2  ⇒  cos θ > 0
      have hpos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
      linarith
    · -- Case 2: π/2 < θ ≤ 4π/3  ⇒  cos(θ - π) = -cos θ > 0
      have hpos : 0 < Real.cos (θ - Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
      rw [Real.cos_sub_pi] at hpos
      linarith
  · intro h
    rw [h, Real.cos_pi_div_two]


/-- Q4(b): Solve 1 - cos 2x + cos 4x - cos 6x = 4 cos x cos 2x cos 3x for 0 ≤ x ≤ π/3 -/
theorem m2_2026_q4b (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 3) :
    1 - Real.cos (2 * x) + Real.cos (4 * x) - Real.cos (6 * x) =
      4 * Real.cos x * Real.cos (2 * x) * Real.cos (3 * x) ↔
    x = Real.pi / 8 ∨ x = Real.pi / 4 := by
  calc
    1 - Real.cos (2 * x) + Real.cos (4 * x) - Real.cos (6 * x) =
      4 * Real.cos x * Real.cos (2 * x) * Real.cos (3 * x)
      ↔ 4 * Real.sin x * Real.cos (2 * x) * Real.sin (3 * x) =
        4 * Real.cos x * Real.cos (2 * x) * Real.cos (3 * x) := by
        rw [m2_2026_q4a]
    _ ↔ 4 * Real.cos (2 * x) *
          (Real.cos x * Real.cos (3 * x) - Real.sin x * Real.sin (3 * x)) = 0 := by
        constructor <;> intro h <;> linarith
    _ ↔ 4 * Real.cos (2 * x) * Real.cos (4 * x) = 0 := by
        rw [← Real.cos_add, show x + 3 * x = 4 * x by ring]
    _ ↔ Real.cos (2 * x) = 0 ∨ Real.cos (4 * x) = 0 := by
        simp [mul_eq_zero]
    _ ↔ 2 * x = Real.pi / 2 ∨ 4 * x = Real.pi / 2 := by
        rw [cos_eq_zero_iff_eq_pi_div_two (by linarith) (by linarith [Real.pi_pos]),
            cos_eq_zero_iff_eq_pi_div_two (by linarith) (by linarith [Real.pi_pos])]
    _ ↔ x = Real.pi / 8 ∨ x = Real.pi / 4 := by
        constructor
        · rintro (h | h)
          · right; linarith
          · left; linarith
        · rintro (h | h)
          · right; linarith
          · left; linarith
