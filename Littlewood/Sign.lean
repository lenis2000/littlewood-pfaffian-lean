module

public import Littlewood.ExplicitWeights
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace LW

private theorem poch_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (a : ℝ) (ha : a < 1) (n : ℕ) : 0 < poch a q n := by
  apply Finset.prod_pos
  intro i _
  apply sub_pos.mpr
  rcases le_or_gt 0 a with h | h
  · exact (mul_le_of_le_one_right h (pow_le_one₀ hq.le hq1.le)).trans_lt ha
  · exact (mul_neg_of_neg_of_pos h (pow_pos hq _)).trans zero_lt_one

/-- Nonnegativity of all the column weights, with no sign assumption on z. -/
theorem H_nonneg_iff (q z s : ℝ) (hq : 0 < q) (hq1 : q < 1) (hs : -1 < s) (hs1 : s < 1) :
    (∀ m, 0 ≤ H q z s m) ↔ z ≤ 1 := by
  have hqpos := poch_pos q hq hq1 q hq1
  have hspos : 0 < 1+s := by linarith
  have h1 : (1-z)*(1+s) = poch q q 1 * H q z s 1 :=
    (Hnorm_one q z s).symm.trans (Hnorm_eq_poch_mul_H q z s 1 (hqpos 1).ne')
  constructor
  · intro h
    have a := mul_nonneg (hqpos 1).le (h 1)
    rw [← h1] at a
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left a hspos)
  intro hz
  rcases le_total z 0 with hn | hn
  · intro m
    have hp := poch_pos q hq hq1 (-s) (by linarith)
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (div_nonneg (mul_pos (hp _) (hp _)).le
      (mul_pos (hqpos _) (hqpos _)).le) (pow_nonneg (neg_nonneg.mpr hn) _)
  have s2 : s^2 < 1 := by
    have h := mul_pos hspos (sub_pos.mpr hs1)
    nlinarith
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      apply nonneg_of_mul_nonneg_right _ (hqpos 1)
      rw [← h1]
      exact mul_nonneg (sub_nonneg.mpr hz) hspos.le
    | n+2 =>
      apply nonneg_of_mul_nonneg_right _
        (sub_pos.mpr (pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero (n+1))))
      rw [H_rec q z s n (hqpos _).ne']
      have a : 0 ≤ 1+s*q^(n+1) := by
        have h := mul_le_mul_of_nonneg_right hs.le (pow_nonneg hq.le (n+1))
        linarith [pow_le_one₀ (n := n+1) hq.le hq1.le]
      have b := (mul_le_of_le_one_right (sq_nonneg s)
        (pow_le_one₀ (n := n) hq.le hq1.le)).trans_lt s2
      exact add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) a) (ih _ (by omega)))
        (mul_nonneg (mul_nonneg hn (sub_nonneg.mpr b.le)) (ih _ (by omega)))

end LW
