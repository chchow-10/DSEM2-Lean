import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

/-- Q6(a): (x + 1/x²)^(n+2) * (x² - 1/x)^n = (x³ + 1)² (x⁶ - 1)^n / x^(3n + 4) -/
theorem m2_2026_q6a (x : ℝ) (hx : x ≠ 0) (n : ℕ) (_ : 0 < n) :
    (x + 1 / x ^ 2) ^ (n + 2) * (x ^ 2 - 1 / x) ^ n =
    (x ^ 3 + 1) ^ 2 * (x ^ 6 - 1) ^ n / x ^ (3 * n + 4) := by
  have h1 : x + 1 / x ^ 2 = (x ^ 3 + 1) / x ^ 2 := by
    field_simp
  have h2 : x ^ 2 - 1 / x = (x ^ 3 - 1) / x := by
    field_simp
  calc
    (x + 1 / x ^ 2) ^ (n + 2) * (x ^ 2 - 1 / x) ^ n
      = ((x ^ 3 + 1) / x ^ 2) ^ (n + 2) * ((x ^ 3 - 1) / x) ^ n := by
        rw [h1, h2]
    _ = ((x ^ 3 + 1) ^ (n + 2) / (x ^ 2) ^ (n + 2)) * ((x ^ 3 - 1) ^ n / x ^ n) := by
        rw [div_pow, div_pow]
    _ = ((x ^ 3 + 1) ^ (n + 2) * (x ^ 3 - 1) ^ n) / ((x ^ 2) ^ (n + 2) * x ^ n) := by
        rw [div_mul_div_comm]
    _ = ((x ^ 3 + 1) ^ 2 * ((x ^ 3 + 1) ^ n * (x ^ 3 - 1) ^ n)) / x ^ (3 * n + 4) := by
        rw [← pow_mul, ← pow_add x, show 2 * (n + 2) + n = 3 * n + 4 by ring,
            pow_add (x ^ 3 + 1) n 2]
        ring
    _ = ((x ^ 3 + 1) ^ 2 * ((x ^ 3 + 1) * (x ^ 3 - 1)) ^ n) / x ^ (3 * n + 4) := by
        rw [← mul_pow]
    _ = (x ^ 3 + 1) ^ 2 * (x ^ 6 - 1) ^ n / x ^ (3 * n + 4) := by
        rw [show (x ^ 3 + 1) * (x ^ 3 - 1) = x ^ 6 - 1 by ring]


open Polynomial LaurentPolynomial

/-- The Laurent polynomial (x + 1/x²)¹⁰ (x² - 1/x)⁸ -/
noncomputable def expr6b : LaurentPolynomial ℝ :=
  (T 1 + T (-2)) ^ 10 * (T 2 - T (-1)) ^ 8

/-- Q6(b): The least positive integer r with non-zero xʳ-coefficient is 2,
    and that coefficient is 14 -/
theorem m2_2026_q6b :
    IsLeast {r : ℕ | 0 < r ∧ expr6b.coeff r ≠ 0} 2 ∧ expr6b.coeff 2 = 14 := by
  -- 1. Apply the Q6(a) factorization (n = 8) in LaurentPolynomial ℝ
  have h_factor : expr6b = toLaurent ((X ^ 3 + 1) ^ 2 * (X ^ 6 - 1) ^ 8) * T (-28) := by
    have h1 : (T 1 + T (-2) : LaurentPolynomial ℝ) = (T 3 + 1) * T (-2) := by
      rw [add_mul, ← T_add, one_mul]; norm_num
    have h2 : (T 2 - T (-1) : LaurentPolynomial ℝ) = (T 3 - 1) * T (-1) := by
      rw [sub_mul, ← T_add, one_mul]; norm_num
    calc
      expr6b = ((T 3 + 1) * T (-2)) ^ 10 * ((T 3 - 1) * T (-1)) ^ 8 := by
        rw [expr6b, h1, h2]
      _ = (T 3 + 1) ^ 2 * ((T 3 + 1) * (T 3 - 1)) ^ 8 * (T (-2) ^ 10 * T (-1) ^ 8) := by
        rw [mul_pow, mul_pow, mul_pow]
        ring
      _ = (T 3 + 1) ^ 2 * (T 6 - 1) ^ 8 * T (-28) := by
        have hdiff : ((T 3 + 1) * (T 3 - 1) : LaurentPolynomial ℝ) = T 6 - 1 := by
          rw [add_mul, mul_sub, one_mul, mul_one, ← T_add]
          norm_num
        have hpow : (T (-2) : LaurentPolynomial ℝ) ^ 10 * T (-1) ^ 8 = T (-28) := by
          rw [T_pow, T_pow, ← T_add]; norm_num
        rw [hdiff, hpow]
      _ = toLaurent ((X ^ 3 + 1) ^ 2 * (X ^ 6 - 1) ^ 8) * T (-28) := by
        simp [map_mul, map_pow, map_add, map_sub, toLaurent_X, T_pow]
  -- 2. Relate coeff r of expr6b to coeff (r + 28) of (X³ + 1)²(X⁶ - 1)⁸
  let P : Polynomial ℝ := (X ^ 3 + 1) ^ 2 * (X ^ 6 - 1) ^ 8
  have h_coeff : ∀ r : ℕ, expr6b.coeff r = P.coeff (r + 28) := by
    intro r
    rw [h_factor]
    have hshift : (toLaurent P * T (-28)).coeff (r : ℤ) =
        (toLaurent P).coeff ((r : ℤ) - (-28)) := by
      have h : (toLaurent P * T (-28)).coeff (r : ℤ) =
          (toLaurent P).coeff ((r : ℤ) - (-28)) * 1 :=
        AddMonoidAlgebra.mul_single_apply_aux (fun m' _ => by omega)
      rwa [mul_one] at h
    rw [hshift]
    have hcast : ((r : ℤ) - (-28)) = ((r + 28 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    have h_toLaurent : ∀ (f : Polynomial ℝ) (k : ℕ), (toLaurent f).coeff (k : ℤ) = f.coeff k := by
      intro f
      refine Polynomial.induction_on' f ?_ ?_
      · intro p q hp hq k
        simp [map_add, hp, hq]
      · intro m a k
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            Polynomial.toLaurent_C, Polynomial.toLaurent_X, T_pow]
        simp only [mul_one]
        rw [← LaurentPolynomial.single_eq_C_mul_T]
        change (Finsupp.single (m : ℤ) a) (k : ℤ) = (Polynomial.C a * X ^ m).coeff k
        rw [Finsupp.single_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
        simp
    exact h_toLaurent P (r + 28)
  -- 3. Compute the coefficients of x¹ (r = 1 ↦ x²⁹) and x² (r = 2 ↦ x³⁰)
  have hP_expand : P = (X ^ 6 + 2 * X ^ 3 + 1) * (X ^ 6 - 1) ^ 8 := by
    dsimp [P]; ring
  have h_c1 : expr6b.coeff 1 = 0 := by
    change expr6b.coeff (1 : ℕ) = 0
    rw [h_coeff 1, hP_expand]
    ring_nf
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have h_c2 : expr6b.coeff 2 = 14 := by
    change expr6b.coeff (2 : ℕ) = 14
    rw [h_coeff 2, hP_expand]
    ring_nf
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  -- 4. Conclude IsLeast for r = 2 and coeff 2 = 14
  refine ⟨⟨⟨by norm_num, by push_cast; rw [h_c2]; norm_num⟩, ?_⟩, h_c2⟩
  rintro r ⟨hr_pos, hr_ne⟩
  by_contra hlt
  have hr1 : r = 1 := by omega
  rw [hr1] at hr_ne
  exact hr_ne h_c1


/-- The Laurent polynomial (x + 1/x²)^(n+2) * (x² - 1/x)^n -/
noncomputable def expr6c (n : ℕ) : LaurentPolynomial ℝ :=
  (T 1 + T (-2)) ^ (n + 2) * (T 2 - T (-1)) ^ n

/-- Q6(c): Disagree — there is no positive integer n such that the constant term is non-zero -/
theorem m2_2026_q6c : ¬ ∃ n : ℕ, 0 < n ∧ (expr6c n).coeff 0 ≠ 0 := by
  rintro ⟨n, _, hne⟩
  apply hne
  let P : Polynomial ℝ := (X ^ 3 + 1) ^ 2 * (X ^ 6 - 1) ^ n
  -- 1. Factorize expr6c n using Q6(a)
  have h_factor : expr6c n = toLaurent P * T (-(3 * (n : ℤ) + 4)) := by
    have h1 : (T 1 + T (-2) : LaurentPolynomial ℝ) = (T 3 + 1) * T (-2) := by
      rw [add_mul, ← T_add, one_mul]; norm_num
    have h2 : (T 2 - T (-1) : LaurentPolynomial ℝ) = (T 3 - 1) * T (-1) := by
      rw [sub_mul, ← T_add, one_mul]; norm_num
    calc
      expr6c n = ((T 3 + 1) * T (-2)) ^ (n + 2) * ((T 3 - 1) * T (-1)) ^ n := by
        rw [expr6c, h1, h2]
      _ = (T 3 + 1) ^ 2 * ((T 3 + 1) * (T 3 - 1)) ^ n *
          (T (-2) ^ (n + 2) * T (-1) ^ n) := by
        rw [mul_pow, mul_pow, mul_pow, pow_add (T 3 + 1) n 2]
        ring
      _ = (T 3 + 1) ^ 2 * (T 6 - 1) ^ n * T (-(3 * (n : ℤ) + 4)) := by
        have hdiff : ((T 3 + 1) * (T 3 - 1) : LaurentPolynomial ℝ) = T 6 - 1 := by
          rw [add_mul, mul_sub, one_mul, mul_one, ← T_add]
          norm_num
        have hpow : (T (-2) : LaurentPolynomial ℝ) ^ (n + 2) * T (-1) ^ n =
            T (-(3 * (n : ℤ) + 4)) := by
          rw [T_pow, T_pow, ← T_add]
          congr 1
          try simp only [nsmul_eq_mul]
          push_cast
          ring
        rw [hdiff, hpow]
      _ = toLaurent P * T (-(3 * (n : ℤ) + 4)) := by
        dsimp [P]
        simp [map_mul, map_pow, map_add, map_sub, toLaurent_X, T_pow]
  -- 2. Relate constant term of expr6c n to the x^(3n+4) coefficient of P
  have hshift : (toLaurent P * T (-(3 * (n : ℤ) + 4))).coeff 0 =
      (toLaurent P).coeff (0 - -(3 * (n : ℤ) + 4)) := by
    have h : (toLaurent P * T (-(3 * (n : ℤ) + 4))).coeff 0 =
        (toLaurent P).coeff (0 - -(3 * (n : ℤ) + 4)) * 1 :=
      AddMonoidAlgebra.mul_single_apply_aux (fun m' _ => by omega)
    rwa [mul_one] at h
  have hcast : (0 - -(3 * (n : ℤ) + 4)) = ((3 * n + 4 : ℕ) : ℤ) := by
    push_cast; ring
  have h_toLaurent : ∀ (f : Polynomial ℝ) (k : ℕ), (toLaurent f).coeff (k : ℤ) = f.coeff k := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · intro p q hp hq k
      simp [map_add, hp, hq]
    · intro m a k
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.toLaurent_C, Polynomial.toLaurent_X, T_pow]
      simp only [mul_one]
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single (m : ℤ) a) (k : ℤ) = (Polynomial.C a * X ^ m).coeff k
      rw [Finsupp.single_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      simp
  rw [h_factor, hshift, hcast, h_toLaurent]
  -- 3. Every non-zero term of P = (X³ + 1)² (X⁶ - 1)^n has degree divisible by 3
  let Div3 (f : Polynomial ℝ) : Prop := ∀ k : ℕ, ¬ (3 ∣ k) → f.coeff k = 0
  have h_one : Div3 1 := by
    intro k hk
    rw [Polynomial.coeff_one]
    split_ifs with h
    · subst h; exact absurd ⟨0, rfl⟩ hk
    · rfl
  have h_X3 : Div3 (X ^ 3) := by
    intro k hk
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; exact absurd ⟨1, rfl⟩ hk
    · rfl
  have h_X6 : Div3 (X ^ 6) := by
    intro k hk
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; exact absurd ⟨2, rfl⟩ hk
    · rfl
  have h_add : ∀ {f g}, Div3 f → Div3 g → Div3 (f + g) := by
    intro f g hf hg k hk
    rw [Polynomial.coeff_add, hf k hk, hg k hk, add_zero]
  have h_sub : ∀ {f g}, Div3 f → Div3 g → Div3 (f - g) := by
    intro f g hf hg k hk
    rw [Polynomial.coeff_sub, hf k hk, hg k hk, sub_zero]
  have h_mul : ∀ {f g}, Div3 f → Div3 g → Div3 (f * g) := by
    intro f g hf hg k hk
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    simp at hx
    by_cases h1 : 3 ∣ x.1
    · have h2 : ¬ (3 ∣ x.2) := fun h2 => hk (hx ▸ dvd_add h1 h2)
      rw [hg x.2 h2, mul_zero]
    · rw [hf x.1 h1, zero_mul]
  have h_pow : ∀ {f} (m : ℕ), Div3 f → Div3 (f ^ m) := by
    intro f m hf
    induction m with
    | zero => rw [pow_zero]; exact h_one
    | succ m ih => rw [pow_succ]; exact h_mul ih hf
  -- 4. Since 3 ∤ (3n + 4), the coefficient of x^(3n + 4) in P is 0
  have hP : Div3 P :=
    h_mul (h_pow 2 (h_add h_X3 h_one)) (h_pow n (h_sub h_X6 h_one))
  exact hP (3 * n + 4) (by intro ⟨q, hq⟩; omega)
