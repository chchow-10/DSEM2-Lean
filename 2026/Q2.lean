import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

open Finset

lemma sum_of_first_k_pos_ints (k : ℕ) :
    ∑ i ∈ Icc 1 k, (i : ℚ) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/- Q2.
(a) Using mathematical induction, prove ∑_{k=1}^n 1/(1+2+3+...+k) = 2n/(n+1)
for all positive integers n. -/
theorem m2_2026_q2a (n : ℕ) (hn : 0 < n) :
    ∑ k ∈ Icc 1 n, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)) = (2 * n : ℚ) / (n + 1) := by
    induction n, hn using Nat.le_induction with
  | base => -- Base case: n = 1: LHS = 1/1 = 1, RHS = 2(1)/(1+1) = 1
    simp; norm_num
  | succ m hm ih =>
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    calc
      ∑ k ∈ Icc 1 (m + 1), (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ))
        = (∑ k ∈ Icc 1 m, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)))
            + 1 / (∑ i ∈ Icc 1 (m + 1), (i : ℚ)) := by
              rw [Finset.sum_Icc_succ_top (by omega)]
      _ = (2 * (m : ℚ)) / (m + 1) + 1 / (((m : ℚ) + 1) * (m + 2) / 2) := by
              rw [ih, sum_of_first_k_pos_ints (m + 1)]
              push_cast
              ring
      _ = (2 * (m : ℚ)) / (m + 1) + 2 / ((m + 1) * (m + 2)) := by
              rw [one_div_div]
      _ = (2 * (m : ℚ) * (m + 2) + 2) / ((m + 1) * (m + 2)) := by
              rw [← mul_div_mul_right (2 * (m : ℚ)) ((m : ℚ) + 1) hm2, ← add_div]
      _ = (2 * (m : ℚ)^2 + 4*m + 2 ) / ((m + 1) * (m + 2)) := by ring
      _ = (2 * ((m : ℚ) + 1) ^ 2) / ((m + 1) * (m + 2)) := by
              ring
      _ = (2 * ((m : ℚ) + 1)) / (m + 2) := by
              rw [sq, ← mul_assoc, mul_comm ((m : ℚ) + 1) ((m : ℚ) + 2),
                mul_div_mul_right _ _ hm1]
      _ = (2 * ((m + 1 : ℕ) : ℚ)) / (((m + 1 : ℕ) : ℚ) + 1) := by
              push_cast
              ring


/- Part (b) -/

/-- The finite set {a, a + d, a + 2d, ..., b} -/
def arithSeq (a b d : ℕ) : Finset ℕ :=
  (Finset.Icc a b).filter (fun x => d ∣ (x - a))

lemma arithSeq_two_mul (a b : ℕ) :
    arithSeq (2 * a) (2 * b) 2 = (Icc a b).image (2 * ·) := by
  ext x
  simp only [arithSeq, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨c, hc⟩⟩
    exact ⟨a + c, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨i - a, by omega⟩⟩

theorem m2_2026_q2b :
    ∑ m ∈ arithSeq 100 200 2, (1 : ℚ) / (∑ x ∈ arithSeq 2 m 2, (x : ℚ)) = 51 / 5050 := by
  -- Re-index the outer sum: m = 2k for k ∈ [50, 100]
  rw [show (100 : ℕ) = 2 * 50 by rfl, show (200 : ℕ) = 2 * 100 by rfl, arithSeq_two_mul]
  rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
  -- Re-index each inner sum: x = 2i for i ∈ [1, k]
  have h_inner :
      ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ x ∈ arithSeq 2 (2 * k) 2, (x : ℚ)) =
      ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, 2 * (i : ℚ)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (2 : ℕ) = 2 * 1 by rfl, arithSeq_two_mul,
      Finset.sum_image (fun _ _ _ _ h => by omega)]
    push_cast
    rfl
  rw [h_inner]
  have h_factor :
      ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, 2 * (i : ℚ)) =
      (1 / 2 : ℚ) * ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.mul_sum]
    ring
  have h_split :
      ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)) =
      (∑ k ∈ Icc (1 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ))) -
      (∑ k ∈ Icc (1 : ℕ) 49, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ))) := by
    have h_union : Icc (1 : ℕ) 49 ∪ Icc 50 100 = Icc 1 100 := by
      ext x
      simp only [mem_union, mem_Icc]
      omega
    have h_disj : Disjoint (Icc (1 : ℕ) 49) (Icc 50 100) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    have h_add := Finset.sum_union
      (f := fun k : ℕ => (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ))) h_disj
    rw [h_union] at h_add
    linarith
  calc
    ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, 2 * (i : ℚ))
      = (1 / 2 : ℚ) * ∑ k ∈ Icc (50 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)) := h_factor
    _ = (1 / 2 : ℚ) * ((∑ k ∈ Icc (1 : ℕ) 100, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ))) -
          (∑ k ∈ Icc (1 : ℕ) 49, (1 : ℚ) / (∑ i ∈ Icc 1 k, (i : ℚ)))) := by
            rw [h_split]
    _ = (1 / 2 : ℚ) * ((2 * (100 : ℕ) : ℚ) / ((100 : ℕ) + 1) -
          (2 * (49 : ℕ) : ℚ) / ((49 : ℕ) + 1)) := by
            rw [m2_2026_q2a 100 (by norm_num), m2_2026_q2a 49 (by norm_num)]
    _ = 51 / 5050 := by
            norm_num
