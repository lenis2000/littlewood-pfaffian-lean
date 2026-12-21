import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! Additivity of total order over a field, even for infinite variable sets. -/
namespace LW
open MvPowerSeries
variable {σ k : Type*} [Field k]

theorem initial_ne_zero {a : MvPowerSeries σ k} {n : ℕ} (h : a.order = n) :
    homogeneousComponent n a ≠ 0 := by
  obtain ⟨d, hd, hdeg⟩ := (order_eq_nat.mp h).1
  intro hz
  apply hd
  have he := congrArg (coeff k d) hz
  rwa [coeff_homogeneousComponent, if_pos hdeg, map_zero] at he

theorem initial_mul {a b : MvPowerSeries σ k} {m n : ℕ}
    (ha : a.order = m) (hb : b.order = n) :
    homogeneousComponent (m+n) (a*b) = homogeneousComponent m a * homogeneousComponent n b := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases h : d.degree = m+n
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
    rw [Finsupp.degree_add, h] at hp'
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hm : p.1.degree = m
    · rw [if_pos hm, if_pos (show p.2.degree = n by omega)]
    · rw [if_neg hm, zero_mul]
      rcases lt_or_gt_of_ne hm with lt | gt
      · rw [(order_eq_nat.mp ha).2 _ lt, zero_mul]
      · rw [(order_eq_nat.mp hb).2 p.2 (by omega), mul_zero]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
    rw [Finsupp.degree_add] at hp'
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases hm : p.1.degree = m
    · rw [if_neg (show p.2.degree ≠ n by omega), mul_zero]
    · rw [if_neg hm, zero_mul]

theorem order_mul (a b : MvPowerSeries σ k) : (a*b).order = a.order + b.order := by
  by_cases ha : a = 0
  · simp [ha, order_zero]
  by_cases hb : b = 0
  · simp [hb, order_zero]
  refine le_antisymm ?_ le_order_mul
  by_contra! h
  have ea := (ne_zero_iff_order_finite.mp ha).symm
  have eb := (ne_zero_iff_order_finite.mp hb).symm
  have nz := mul_ne_zero (initial_ne_zero ea) (initial_ne_zero eb)
  rw [← initial_mul ea eb] at nz
  apply nz
  apply MvPowerSeries.ext
  intro d
  rw [coeff_homogeneousComponent, map_zero]
  split
  · rename_i he
    apply coeff_of_lt_order
    rw [he, Nat.cast_add, ← ea, ← eb]
    exact h
  · rfl

end LW
