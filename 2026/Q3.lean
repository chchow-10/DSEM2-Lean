import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-- The system of linear equations (E) -/
def SystemE (p q x y z : ℝ) : Prop :=
  p * x - y + z = 0 ∧
  x + p * y + 2 * z = 0 ∧
  2 * x - y + q * z = 0

/-- (E) has a non-trivial solution (i.e. not all of x, y, z are 0) -/
def HasNonTrivialSol (p q : ℝ) : Prop :=
  ∃ x y z : ℝ, SystemE p q x y z ∧ (x, y, z) ≠ (0, 0, 0)

def matA (p q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![p, -1, 1], ![1, p, 2], ![2, -1, q]]
/-- (E) has a non-trivial solution iff det(A) = 0 -/

lemma hasNonTrivialSol_iff_det_eq_zero (p q : ℝ) :
    HasNonTrivialSol p q ↔ (matA p q).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨x, y, z, ⟨h1, h2, h3⟩, hne⟩
    refine ⟨![x, y, z], ?_, ?_⟩
    · intro h0
      apply hne
      have hx : x = 0 := congr_fun h0 0
      have hy : y = 0 := congr_fun h0 1
      have hz : z = 0 := congr_fun h0 2
      simp [hx, hy, hz]
    · ext i
      fin_cases i <;>
        simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        linarith
  · rintro ⟨v, hv, hAv⟩
    refine ⟨v 0, v 1, v 2, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h0 := congr_fun hAv 0
      simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      linarith
    · have h1 := congr_fun hAv 1
      simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
      linarith
    · have h2 := congr_fun hAv 2
      simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
      linarith
    · intro h0
      apply hv
      simp only [Prod.mk.injEq] at h0
      ext i
      fin_cases i <;> simp [h0]
lemma matA_det : (matA p q).det = (p ^ 2 + 1) * q - 5 := by
    calc
      (matA p q).det
      = matA p q 0 0 * matA p q 1 1 * matA p q 2 2
        - matA p q 0 0 * matA p q 1 2 * matA p q 2 1
        - matA p q 0 1 * matA p q 1 0 * matA p q 2 2
        + matA p q 0 1 * matA p q 1 2 * matA p q 2 0
        + matA p q 0 2 * matA p q 1 0 * matA p q 2 1
        - matA p q 0 2 * matA p q 1 1 * matA p q 2 0 := by
          rw [Matrix.det_fin_three]
    _ = p * p * q - p * 2 * (-1) - (-1) * 1 * q + (-1) * 2 * 2
        + 1 * 1 * (-1) - 1 * p * 2 := by
          simp [matA]
    _ = p ^ 2 * q + 2 * p + q - 4 - 1 - 2 * p := by ring
    _ = p ^ 2 * q + q - 5 := by ring
    _ = (p ^ 2 + 1) * q - 5 := by ring

/-- Q3(a): Express q in terms of p -/
theorem m2_2026_q3a (p q : ℝ) (h : HasNonTrivialSol p q) :
    q = 5 / (p ^ 2 + 1) := by
  have hdet : (matA p q).det = 0 := (hasNonTrivialSol_iff_det_eq_zero p q).mp h
  rw [matA_det] at hdet
  have hp : p ^ 2 + 1 ≠ 0 := by positivity
  calc
    q = ((p ^ 2 + 1) * q) / (p ^ 2 + 1) := by
      rw [mul_div_cancel_left₀ q hp]
    _ = 5 / (p ^ 2 + 1) := by
      rw [show (p ^ 2 + 1) * q = 5 by linarith]

/-- Q3(b): Range of values of q is (0, 5] -/
theorem m2_2026_q3b :
    {q : ℝ | ∃ p : ℝ, HasNonTrivialSol p q} = Set.Ioc 0 5 := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
  constructor
  -- (→) Directly apply m2_2026_q3a
  · rintro ⟨p, h⟩
    have hq : q = 5 / (p ^ 2 + 1) := m2_2026_q3a p q h
    have hp1 : 1 ≤ p ^ 2 + 1 := by nlinarith [sq_nonneg p]
    have hp0 : 0 < p ^ 2 + 1 := by linarith
    constructor
    · rw [hq]
      exact div_pos (by norm_num) hp0
    · rw [hq, div_le_iff₀ hp0]
      linarith
  -- (←) Pick p = √(5/q - 1) and show det(A) = 0
  · rintro ⟨hq0, hq5⟩
    have h_nonneg : 0 ≤ 5 / q - 1 := by
      have h1 : 1 ≤ 5 / q := (le_div_iff₀ hq0).mpr (by linarith)
      linarith
    use Real.sqrt (5 / q - 1)
    rw [hasNonTrivialSol_iff_det_eq_zero, matA_det, Real.sq_sqrt h_nonneg]
    have h5q : 5 / q - 1 + 1 = 5 / q := by ring
    rw [h5q, div_mul_cancel₀ 5 (ne_of_gt hq0)]
    ring

/-- Q3(c): When p = 3, the general solution is (t, t, -2t) for t ∈ ℝ -/
theorem m2_2026_q3c (q : ℝ) (h : HasNonTrivialSol 3 q) (x y z : ℝ) :
    SystemE 3 q x y z ↔ ∃ t : ℝ, x = t ∧ y = t ∧ z = -2 * t := by
  -- 1. From Q3(a), p = 3 gives q = 1/2
  have hq : q = 1 / 2 := by
    rw [m2_2026_q3a 3 q h]
    norm_num
  let v : Fin 3 → ℝ := ![x, y, z]
  -- 2. Gaussian elimination to Reduced Row Echelon Form (RREF)
  -- 2. Gaussian elimination to Reduced Row Echelon Form (RREF)
  calc
    -- Step 1: SystemE ↔ Matrix form
    SystemE 3 q x y z
      ↔ Matrix.mulVec ![![3, -1, 1], ![1, 3, 2], ![2, -1, (1 / 2 : ℝ)]] v = 0 := by
        rw [hq]
        constructor <;>
        · rintro h
          simp [SystemE, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by linarith, by linarith, by linarith⟩
    -- R₁ ↔ R₂
    _ ↔ Matrix.mulVec ![![1, 3, 2], ![3, -1, 1], ![2, -1, (1 / 2 : ℝ)]] v = 0 := by
        constructor <;>
        · rintro h
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by linarith, by linarith, by linarith⟩
    -- R₂ ← R₂ - 3R₁,  R₃ ← R₃ - 2R₁
    _ ↔ Matrix.mulVec ![![1, 3, 2], ![0, -10, -5], ![0, -7, (-7 / 2 : ℝ)]] v = 0 := by
        constructor <;>
        · rintro h
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by linarith, by linarith, by linarith⟩
    -- R₂ ← (-1/10)R₂
    _ ↔ Matrix.mulVec ![![1, 3, 2], ![0, 1, (1 / 2 : ℝ)], ![0, -7, (-7 / 2 : ℝ)]] v = 0 := by
        constructor <;>
        · rintro h
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by linarith, by linarith, by linarith⟩
    -- R₁ ← R₁ - 3R₂,  R₃ ← R₃ + 7R₂
    _ ↔ Matrix.mulVec ![![1, 0, (1 / 2 : ℝ)], ![0, 1, (1 / 2 : ℝ)], ![0, 0, 0]] v = 0 := by
        constructor
        · rintro h
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2, h3⟩
          exact ⟨by linarith, by linarith⟩
        · rintro h
          simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            funext_iff, Fin.forall_fin_succ] at h ⊢
          rcases h with ⟨h1, h2⟩
          exact ⟨by linarith, by linarith, by linarith⟩
    -- 3. Read off the parametric solution from RREF
    _ ↔ x + 1 / 2 * z = 0 ∧ y + 1 / 2 * z = 0 := by
        simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          funext_iff, Fin.forall_fin_succ]
    _ ↔ ∃ t : ℝ, x = t ∧ y = t ∧ z = -2 * t := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨x, rfl, by linarith, by linarith⟩
        · rintro ⟨t, rfl, rfl, rfl⟩
          exact ⟨by ring, by ring⟩
