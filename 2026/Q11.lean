import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic

/-! ## HKDSE 2026 M2 Question 11 -/

/-- A = [[1, -2], [3, -4]] -/
def A11 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, -2], ![3, -4]]

/-! ### Q11(a): Find the roots λ₁ ≥ λ₂ of det(xI - A) = 0 -/

/-- det(xI - A) = (x + 1)(x + 2) -/
lemma m2_2026_q11a_det (x : ℝ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A11).det = (x + 1) * (x + 2) := by
  have hmat : x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A11 =
      Matrix.of ![![x - 1, 2], ![-3, x + 4]] := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [A11, smul_eq_mul]
  calc
    (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A11).det
        = (Matrix.of ![![x - 1, 2], ![-3, x + 4]]).det := by
          rw [hmat]
    _ = (x - 1) * (x + 4) - 2 * (-3) := by
          rw [Matrix.det_fin_two]
          simp
    _ = x ^ 2 + 3 * x - 4 + 6 := by ring
    _ = (x + 1) * (x + 2) := by ring

/-- Q11(a): If λ₁ ≥ λ₂ are the roots of det(xI - A) = 0, then λ₁ = -1 and λ₂ = -2. -/
theorem m2_2026_q11a {l₁ l₂ : ℝ} (hge : l₁ ≥ l₂)
    (hroots : ∀ x : ℝ, (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A11).det = 0 ↔ x = l₁ ∨ x = l₂) :
    l₁ = -1 ∧ l₂ = -2 := by
  have hchar : ∀ x : ℝ,
      (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A11).det = 0 ↔ x = -1 ∨ x = -2 := by
    intro x
    rw [m2_2026_q11a_det, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  have h1 : (-1 : ℝ) = l₁ ∨ (-1 : ℝ) = l₂ := (hroots (-1)).mp ((hchar (-1)).mpr (Or.inl rfl))
  have h2 : (-2 : ℝ) = l₁ ∨ (-2 : ℝ) = l₂ := (hroots (-2)).mp ((hchar (-2)).mpr (Or.inr rfl))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> linarith


/-! ### Q11(b)(i): Find P and evaluate P⁻¹ given AP = PD -/

/-- D = diag(-1, -2) from Q11(a) -/
def D11 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, -2]]

/-- P(α, β) = [[1, α], [β, 3]] -/
def P11 (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, α], ![β, 3]]

/-- Q11(b)(i): If AP = PD, then P = [[1, 2], [1, 3]] and P⁻¹ = [[3, -2], [-1, 1]]. -/
theorem m2_2026_q11bi {α β : ℝ} (h : A11 * P11 α β = P11 α β * D11) :
    P11 α β = Matrix.of ![![1, 2], ![1, 3]] ∧
    (P11 α β)⁻¹ = Matrix.of ![![3, -2], ![-1, 1]] := by
  -- Compute AP and PD entrywise
  have hAP : A11 * P11 α β =
      Matrix.of ![![1 - 2 * β, α - 6], ![3 - 4 * β, 3 * α - 12]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A11, P11] <;> ring
  have hPD : P11 α β * D11 =
      Matrix.of ![![-1, -2 * α], ![-β, -6]] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [P11, D11] <;> ring
  rw [hAP, hPD] at h
  -- Compare (0, 0) and (0, 1) entries: 1 - 2β = -1 and α - 6 = -2α
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp at h00 h01
  have hβ : β = 1 := by linarith
  have hα : α = 2 := by linarith
  -- Evaluate P and P⁻¹
  have hP : P11 α β = Matrix.of ![![1, 2], ![1, 3]] := by
    rw [hα, hβ]
    rfl
  refine ⟨hP, ?_⟩
  rw [hP]
  have hdet : (Matrix.of ![![1, 2], ![1, 3]] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp
    norm_num
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp


  /-! ### Q11(b)(ii): Find n such that B = Aⁿ - 10A - 12I is singular, and evaluate ∑_{k=1}^{10} Bᵏ -/

/-- P = [[1, 2], [1, 3]] from Q11(b)(i) -/
def P0 : Matrix (Fin 2) (Fin 2) ℝ :=
  P11 2 1

/-- B = Aⁿ - 10A - 12I -/
def B11 (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A11 ^ n - (10 : ℝ) • A11 - (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private lemma q11_AP0 : A11 * P0 = P0 * D11 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [A11, D11, P0, P11] <;> norm_num

private lemma q11_P0_inv : P0⁻¹ = Matrix.of ![![3, -2], ![-1, 1]] :=
  (m2_2026_q11bi q11_AP0).2

private lemma q11_P0_mul_inv : P0 * P0⁻¹ = 1 := by
  rw [q11_P0_inv]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [P0, P11] <;> norm_num

private lemma q11_inv_mul_P0 : P0⁻¹ * P0 = 1 := by
  rw [q11_P0_inv]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [P0, P11] <;> norm_num

/-- (P M P⁻¹)ⁿ = P Mⁿ P⁻¹ -/
private lemma q11_conj_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    (P0 * M * P0⁻¹) ^ n = P0 * M ^ n * P0⁻¹ := by
  induction n with
  | zero =>
      simp [q11_P0_mul_inv]
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        P0 * M ^ k * P0⁻¹ * (P0 * M * P0⁻¹)
            = P0 * (M ^ k * ((P0⁻¹ * P0) * (M * P0⁻¹))) := by simp only [Matrix.mul_assoc]
        _ = P0 * (M ^ k * (M * P0⁻¹)) := by rw [q11_inv_mul_P0, Matrix.one_mul]
        _ = P0 * (M ^ k * M) * P0⁻¹ := by simp only [Matrix.mul_assoc]

/-- Powers of a 2×2 diagonal matrix -/
private lemma q11_diag_pow (a b : ℝ) (n : ℕ) :
    (Matrix.of ![![a, 0], ![0, b]]) ^ n = Matrix.of ![![a ^ n, 0], ![0, b ^ n]] := by
  induction n with
  | zero =>
      ext i j
      rw [pow_zero, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [pow_succ]

/-- B = P (Dⁿ - 10D - 12I) P⁻¹ -/
private lemma q11_B11_conj (n : ℕ) :
    B11 n = P0 * (D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • 1) * P0⁻¹ := by
  have hA : A11 = P0 * D11 * P0⁻¹ := by
    calc
      A11 = A11 * (P0 * P0⁻¹) := by rw [q11_P0_mul_inv, Matrix.mul_one]
      _ = (A11 * P0) * P0⁻¹ := by rw [Matrix.mul_assoc]
      _ = P0 * D11 * P0⁻¹ := by rw [q11_AP0]
  have hAn : A11 ^ n = P0 * D11 ^ n * P0⁻¹ := by
    rw [hA, q11_conj_pow]
  calc
    B11 n = P0 * D11 ^ n * P0⁻¹ - (10 : ℝ) • (P0 * D11 * P0⁻¹) -
              (12 : ℝ) • (P0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * P0⁻¹) := by
          rw [B11, hAn, hA, Matrix.mul_one, q11_P0_mul_inv]
    _ = P0 * (D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • 1) * P0⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Dⁿ - 10D - 12I = diag((-1)ⁿ - 2, (-2)ⁿ + 8) -/
private lemma q11_D11_poly (n : ℕ) :
    D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![(-1 : ℝ) ^ n - 2, 0], ![0, (-2 : ℝ) ^ n + 8]] := by
  have hDn : D11 ^ n = Matrix.of ![![(-1 : ℝ) ^ n, 0], ![0, (-2 : ℝ) ^ n]] :=
    q11_diag_pow (-1) (-2) n
  rw [hDn]
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [D11, smul_eq_mul] <;> ring

/-- Q11(b)(ii) Part 1: If B = Aⁿ - 10A - 12I is singular for a positive integer n, then n = 3. -/
theorem m2_2026_q11bii_n {n : ℕ} (hn : 0 < n) (hsing : (B11 n).det = 0) :
    n = 3 := by
  -- P⁻¹ B P = Dⁿ - 10D - 12I
  have hsim : P0⁻¹ * B11 n * P0 =
      D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [q11_B11_conj]
    calc
      P0⁻¹ * (P0 * (D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • 1) * P0⁻¹) * P0
          = (P0⁻¹ * P0) * (D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • 1) * (P0⁻¹ * P0) := by
            simp only [Matrix.mul_assoc]
      _ = D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • 1 := by
            rw [q11_inv_mul_P0, Matrix.one_mul, Matrix.mul_one]
  -- Take determinants: det(Dⁿ - 10D - 12I) = det(P⁻¹) det(B) det(P) = 0
  have hdet : (D11 ^ n - (10 : ℝ) • D11 - (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [← hsim, Matrix.det_mul, Matrix.det_mul, hsing]
    ring
  rw [q11_D11_poly, Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero] at hdet
  rcases mul_eq_zero.mp hdet with h1 | h2
  · -- (-1)ⁿ = 2 is impossible
    rcases neg_one_pow_eq_or ℝ n with h | h <;> linarith
  · -- (-2)ⁿ = -8 gives n = 3
    have h2' : (-2 : ℝ) ^ n = -8 := by linarith
    rcases lt_trichotomy n 3 with hlt | rfl | hgt
    · interval_cases n <;> norm_num at h2'
    · rfl
    · have habs : |(-2 : ℝ) ^ n| = (2 : ℝ) ^ n := by
        rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hge : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt
      rw [h2'] at habs
      norm_num at habs hge
      linarith

/-- Q11(b)(ii) Part 2: For n = 3, B + B² + … + B¹⁰ = [[132858, -88572], [132858, -88572]]. -/
theorem m2_2026_q11bii_sum :
    ∑ k ∈ Finset.Icc 1 10, B11 3 ^ k =
      Matrix.of ![![132858, -88572], ![132858, -88572]] := by
  let M3 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3, 0], ![0, 0]]
  have hB3 : B11 3 = P0 * M3 * P0⁻¹ := by
    rw [q11_B11_conj 3, q11_D11_poly 3]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M3] <;> norm_num
  have hBk : ∀ k ∈ Finset.Icc 1 10,
      B11 3 ^ k = P0 * Matrix.of ![![(-3 : ℝ) ^ k, 0], ![0, 0]] * P0⁻¹ := by
    intro k hk
    have hk_ne : k ≠ 0 := by
      simp only [Finset.mem_Icc] at hk
      omega
    rw [hB3, q11_conj_pow]
    dsimp only [M3]
    rw [q11_diag_pow, zero_pow hk_ne]
  -- Sum of geometric sequence: ∑_{k=1}^{10} (-3)ᵏ = (-3)((-3)¹⁰ - 1) / (-3 - 1) = 44286
  have hgeom : ∑ k ∈ Finset.Icc 1 10, (-3 : ℝ) ^ k = 44286 := by
    have hshift : ∑ k ∈ Finset.Icc 1 10, (-3 : ℝ) ^ k =
        (-3 : ℝ) * ∑ k ∈ Finset.range 10, (-3 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
    rw [hshift, geom_sum_eq (by norm_num : (-3 : ℝ) ≠ 1)]
    norm_num
  calc
    ∑ k ∈ Finset.Icc 1 10, B11 3 ^ k
        = ∑ k ∈ Finset.Icc 1 10, P0 * Matrix.of ![![(-3 : ℝ) ^ k, 0], ![0, 0]] * P0⁻¹ :=
          Finset.sum_congr rfl hBk
    _ = P0 * (∑ k ∈ Finset.Icc 1 10, Matrix.of ![![(-3 : ℝ) ^ k, 0], ![0, 0]]) * P0⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = P0 * Matrix.of ![![44286, 0], ![0, 0]] * P0⁻¹ := by
          congr 2
          ext i j
          rw [Matrix.sum_apply]
          fin_cases i <;> fin_cases j <;> simp [hgeom]
    _ = Matrix.of ![![44286, 0], ![44286, 0]] * Matrix.of ![![3, -2], ![-1, 1]] := by
          rw [q11_P0_inv]
          congr 1
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [P0, P11]
    _ = Matrix.of ![![132858, -88572], ![132858, -88572]] := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp <;> norm_num
