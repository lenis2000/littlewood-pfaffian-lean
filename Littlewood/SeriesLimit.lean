module

public import Littlewood.Order
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
/-! Removing a fixed common denominator in a coefficientwise limit.
An order loss of ord D suffices for every coefficient of every cutoff. -/
namespace LW
open MvPowerSeries
variable {σ k F : Type} [Field k] [Field F]
  [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F]

/-- Every finite cutoff and the proposed limit are genuine power series.
For some fixed shift r, the terms of degree < n are exact at cutoff n+r. -/
def SeriesLimit (σ k : Type) [Field k] {E : Type} [Field E]
    [Algebra (MvPowerSeries σ k) E] (f : ℕ → E) (L : E) : Prop :=
  ∃ (p : ℕ → MvPowerSeries σ k) (g : MvPowerSeries σ k) (r : ℕ),
    (∀ n, algebraMap _ E (p n) = f n) ∧ algebraMap _ E g = L ∧
    ∀ (d : σ →₀ ℕ) (n : ℕ), r + d.degree < n → coeff d (p n) = coeff d g

private theorem cancel_coeff {D a : MvPowerSeries σ k} (hD : D ≠ 0)
    {n : ℕ} (h : ↑n ≤ (D*a).order) (d : σ →₀ ℕ)
    (hd : D.order.toNat + d.degree < n) : coeff d a = 0 := by
  rw [order_mul] at h
  have hm := ENat.natCast_lt_natCast.mpr hd
  rw [ENat.natCast_add, ne_zero_iff_order_finite.mp hD] at hm
  exact coeff_of_lt_order ((ENat.add_lt_add_iff_left
    (mt order_eq_top_iff.mp hD)).mp (hm.trans_le h))

theorem seriesLimit_of_cleared (f : ℕ → F) (L : F)
    (reg : ∀ n, ∃ p : MvPowerSeries σ k, algebraMap _ F p = f n)
    (hc : ∃ D : MvPowerSeries σ k, D ≠ 0 ∧ ∀ n : ℕ, ∃ t : MvPowerSeries σ k,
      algebraMap _ F t = algebraMap _ F D * (f n - L) ∧ ↑n ≤ t.order) :
    SeriesLimit σ k f L := by
  classical
  choose p ep using reg
  obtain ⟨D, hD, h⟩ := hc
  choose t et ht using h
  have inj := IsFractionRing.injective (MvPowerSeries σ k) F
  let r := D.order.toNat
  have eq : ∀ i j, D * (p i - p j) = t i - t j := by
    intro i j
    apply inj
    rw [map_mul, map_sub, map_sub, et, et, ep, ep]
    ring
  let g : MvPowerSeries σ k := fun d => coeff d (p (r + d.degree + 1))
  have stable : ∀ (d : σ →₀ ℕ) (n : ℕ), r + d.degree < n →
      coeff d (p n) = coeff d g := by
    intro d n hn
    let m := r + d.degree + 1
    have high : ↑m ≤ (D*(p n - p m)).order := by
      rw [eq]
      apply nat_le_order
      intro e he
      rw [map_sub, coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr
        (show e.degree < n by omega)).trans_le (ht n)),
        coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr he).trans_le (ht m)), sub_zero]
    have z := cancel_coeff hD high d (Nat.lt_succ_self _)
    rw [map_sub] at z
    exact sub_eq_zero.mp z
  refine ⟨p, g, r, ep, ?_, stable⟩
  have mulg : D*g = D*p 0 - t 0 := by
    apply MvPowerSeries.ext
    intro d
    let n := r + d.degree + 1
    have e : D*p 0 - t 0 = D*p n - t n := by
      have e := eq 0 n
      rw [mul_sub] at e
      linear_combination e
    rw [e, map_sub, coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr
      (show d.degree < n by omega)).trans_le (ht n)), sub_zero, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
    rw [map_add] at he
    rw [stable a.2 n (by omega)]
  apply mul_left_cancel₀ (show algebraMap _ F D ≠ 0 from
    fun he => hD (inj (he.trans (map_zero _).symm)))
  rw [← map_mul, mulg, map_sub, map_mul, et, ep]
  ring

end LW
