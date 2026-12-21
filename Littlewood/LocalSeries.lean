module

public import Littlewood.HolomorphicLimit
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-! Local geometric tail bounds for partial sums and absolute sums. -/
namespace LW
open Filter Topology

private theorem local_geometric {E G : Type} [TopologicalSpace E]
    [NormedAddCommGroup G] [CompleteSpace G] {U : Set E} (f : ℕ → E → G)
    (ht : ∀ t ∈ U, ∃ B b : ℝ, 0 ≤ b ∧ b < 1 ∧
      ∀ᶠ x in 𝓝 t, ∀ k K : ℕ, k ≤ K → ‖f K x - f k x‖ ≤ B * b^k) :
    ∃ g : E → G, TendstoLocallyUniformlyOn f g atTop U := by
  have decay (B b : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
      Tendsto (fun k : ℕ => B * b^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').const_mul B
  have aux (t : E) : ∃ l, t ∈ U → Tendsto (fun n => f n t) atTop (𝓝 l) := by
    by_cases h : t ∈ U
    · obtain ⟨B,b,hb,hb',he⟩ := ht t h
      have hc : CauchySeq (fun n => f n t) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N,hN⟩ := eventually_atTop.1 ((decay B b hb hb').eventually (gt_mem_nhds hε))
        refine ⟨N, fun m hm n hn => ?_⟩
        rcases le_total m n with hmn|hnm
        · rw [dist_comm, dist_eq_norm]
          exact (he.self_of_nhds m n hmn).trans_lt (hN m hm)
        · rw [dist_eq_norm]
          exact (he.self_of_nhds n m hnm).trans_lt (hN n hn)
      obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨l,fun _ => hl⟩
    · exact ⟨0,fun ht => (h ht).elim⟩
  choose g hg using aux
  refine ⟨g,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε t ht'
  obtain ⟨B,b,hb,hb',he⟩ := ht t ht'
  let S := {x | ∀ k K : ℕ, k ≤ K → ‖f K x - f k x‖ ≤ B * b^k}
  have hs : S ∈ 𝓝 t := he
  refine ⟨S ∩ U, inter_mem (mem_nhdsWithin_of_mem_nhds hs) self_mem_nhdsWithin, ?_⟩
  filter_upwards [(decay B b hb hb').eventually (gt_mem_nhds hε)] with k hk
  intro x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  apply le_of_tendsto ((hg x hx.2).sub_const (f k x)).norm
  filter_upwards [eventually_ge_atTop k] with K hK
  exact hx.1 k K hK

theorem local_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) (f : ℕ → E → ℂ) (m : ℕ → E → ℝ)
    (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (ht : ∀ t ∈ U, ∃ B b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ᶠ x in 𝓝 t,
      ∀ k K : ℕ, k ≤ K → ‖f K x - f k x‖ ≤ m K x - m k x ∧ m K x - m k x ≤ B * b^k) :
    ∃ g : E → ℂ, ∃ M : E → ℝ, DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn f g atTop U ∧ TendstoLocallyUniformlyOn m M atTop U := by
  obtain ⟨g,hg⟩ := local_geometric (U := U) f (by
    intro t h
    obtain ⟨B,b,hb,hb',he⟩ := ht t h
    refine ⟨B,b,hb,hb',?_⟩
    filter_upwards [he] with x hx
    exact fun k K hk => (hx k K hk).1.trans (hx k K hk).2)
  obtain ⟨M,hM⟩ := local_geometric (U := U) m (by
    intro t h
    obtain ⟨B,b,hb,hb',he⟩ := ht t h
    refine ⟨B,b,hb,hb',?_⟩
    filter_upwards [he] with x hx
    intro k K hk
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hx k K hk).1)]
    exact (hx k K hk).2)
  exact ⟨g,M,holomorphic_limit hU hf hg,hg,hM⟩

end LW
