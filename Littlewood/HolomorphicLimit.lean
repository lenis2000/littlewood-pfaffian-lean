module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

@[expose] public section
open Filter Metric Topology

namespace LW
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}

private theorem line_bound (hU : IsOpen U) {f : E → ℂ} (hf : DifferentiableOn ℂ f U)
    {x : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hx : closedBall x r ⊆ U) (hb : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r := by
  apply ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hM hr.le)
  intro v hv
  have hv' : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) hv.symm
  let l : ℂ → E := fun z => z • v + x
  have dl (z : ℂ) : HasDerivAt l v z := by
    simpa only [l, one_smul] using ((hasDerivAt_id' z).smul_const v).add_const x
  have hl : IsOpen (l ⁻¹' U) :=
    hU.preimage (continuous_iff_continuousAt.mpr fun z => (dl z).continuousAt)
  have hf' : DifferentiableOn ℂ (f ∘ l) (l ⁻¹' U) := by
    intro z hz
    exact ((hf.differentiableAt (hU.mem_nhds (show l z ∈ U from hz))).comp z
      (dl z).differentiableAt).differentiableWithinAt
  have hr' := div_pos hr hv'
  have incl (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r/‖v‖)) : l z ∈ closedBall x r := by
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hv'] at hz
    simpa only [l, mem_closedBall, dist_add_self_left, norm_smul] using hz
  have h := Complex.norm_cderiv_le (f := f ∘ l) (z := 0) hr'
    (fun z hz => hb _ (incl z (sphere_subset_closedBall hz)))
  have he : l 0 = x := by simp [l]
  have hx' : l 0 ∈ U := by rw [he]; exact hx (mem_closedBall_self hr.le)
  rw [Complex.cderiv_eq_deriv hl hf' hr' (fun z hz => hx (incl z hz)),
    ((hf.differentiableAt (hU.mem_nhds hx')).hasFDerivAt.comp_hasDerivAt 0 (dl 0)).deriv,
    he, div_div_eq_mul_div, mul_div_right_comm] at h
  exact h

/-- Uniform convergence on a neighborhood yields Fréchet differentiability.
The domain may be infinite-dimensional. -/
theorem holomorphic_limit_ball (hU : IsOpen U) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : closedBall x r ⊆ U) (h : TendstoUniformlyOn f g atTop (closedBall x r)) :
    DifferentiableAt ℂ g x := by
  have hr' := half_pos hr
  have incl (y : E) (hy : y ∈ ball x (r/2)) : closedBall y (r/2) ⊆ closedBall x r := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hy
    exact (dist_triangle z y x).trans ((add_le_add hz hy.le).trans (by rw [add_halves]))
  have sub (y : E) (hy : y ∈ ball x (r/2)) := incl y hy (mem_closedBall_self hr'.le)
  let df := fun n => fderiv ℂ (f n)
  have hd : UniformCauchySeqOn df atTop (ball x (r/2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn
      (ε/2*(r/2)) (mul_pos (half_pos hε) hr')
    refine ⟨N,fun m hm n hn y hy => ?_⟩
    have hmy := (hf m).differentiableAt (hU.mem_nhds (hx (sub y hy)))
    have hny := (hf n).differentiableAt (hU.mem_nhds (hx (sub y hy)))
    have hb := line_bound hU ((hf m).sub (hf n)) hr'
      (mul_pos (half_pos hε) hr').le (Set.Subset.trans (incl y hy) hx)
      (by intro z hz; simpa [dist_eq_norm] using (hN m hm n hn z (incl y hy hz)).le)
    rw [mul_div_cancel_right₀ _ hr'.ne', fderiv_sub hmy hny] at hb
    rw [dist_eq_norm]
    exact hb.trans_lt (half_lt_self hε)
  have aux (y : E) : ∃ L, y ∈ ball x (r/2) → Tendsto (fun n => df n y) atTop (𝓝 L) := by
    by_cases hy : y ∈ ball x (r/2)
    · obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (hd.cauchySeq hy)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose L hL using aux
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (hd.tendstoUniformlyOn_of_tendsto hL)
    (fun n y hy => ((hf n).differentiableAt (hU.mem_nhds (hx (sub y hy)))).hasFDerivAt)
    (fun y hy => h.tendsto_at (sub y hy)) (mem_ball_self hr')).differentiableAt

theorem holomorphic_limit [FiniteDimensional ℂ E] (hU : IsOpen U) {f : ℕ → E → ℂ} {g : E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (h : TendstoLocallyUniformlyOn f g atTop U) :
    DifferentiableOn ℂ g U := by
  intro x hx
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall x r)).mp (h.mono hs)
  exact (holomorphic_limit_ball hU hf hr hs ht).differentiableWithinAt

end LW
