import Mathlib.Analysis.Complex.AbsMax

/-! Transfer a bound for a whole finite absolute tail from a circle to
its centre. The phase is fixed at the centre before applying the maximum
principle, so the same bound works regardless of the number of terms. -/
namespace LW
open Metric
theorem circle_abs_sum {I : Type*} (S : Finset I) (f : I → ℂ → ℂ)
    {r B : ℝ} (hr : 0 < r)
    (hol : ∀ i ∈ S, DifferentiableOn ℂ (f i) (closedBall (0 : ℂ) r))
    (bd : ∀ z : ℂ, ‖z‖ = r → ∑ i ∈ S, ‖f i z‖ ≤ B) :
    ∑ i ∈ S, ‖f i 0‖ ≤ B := by
  let a (i : I) : ℂ := (‖f i 0‖ : ℂ) / f i 0
  have ha (i : I) : ‖a i‖ ≤ 1 := by
    by_cases h : f i 0 = 0
    · simp [a, h]
    · simp [a, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have he (i : I) : a i * f i 0 = (‖f i 0‖ : ℂ) := by
    by_cases h : f i 0 = 0
    · simp [h]
    · exact div_mul_cancel₀ _ h
  let g (z : ℂ) := ∑ i ∈ S, a i * f i z
  have hd : DifferentiableOn ℂ g (closedBall (0 : ℂ) r) :=
    DifferentiableOn.sum (A := fun i z => a i * f i z)
      (fun i hi => (hol i hi).const_mul (a i))
  have edge : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖g z‖ ≤ B := by
    rw [frontier_ball _ hr.ne']
    intro z hz
    refine (norm_sum_le S _).trans (le_trans ?_ (bd z (mem_sphere_zero_iff_norm.mp hz)))
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha i)
  have top := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (Set.Subset.refl _)) edge (subset_closure (mem_ball_self hr))
  have centre : g 0 = ((∑ i ∈ S, ‖f i 0‖ : ℝ) : ℂ) := by
    simp only [g, he, Complex.ofReal_sum]
  rw [centre, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg (fun i _ => norm_nonneg _))] at top
  exact top
end LW

