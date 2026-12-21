module

public import Littlewood.UniformBoundTail

@[expose] public section
namespace LW
open Filter Topology

theorem compact_eventual_bound {ι X : Type*} [TopologicalSpace X] (l : Filter ι)
    {C : Set X} (hc : IsCompact C) (f : ι → X → ℕ → ℝ)
    (h : ∀ x ∈ C, ∃ B : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, ∀ k, f p.1 p.2 k ≤ B) :
    ∃ B : ℝ, ∀ᶠ t in l, ∀ x ∈ C, ∀ k, f t x k ≤ B := by
  apply hc.induction_on (p := fun S => ∃ B : ℝ, ∀ᶠ t in l, ∀ x ∈ S, ∀ k, f t x k ≤ B)
  · exact ⟨0, by simp⟩
  · rintro s t st ⟨B,hB⟩
    exact ⟨B, hB.mono (fun _ b x hx k => b x (st hx) k)⟩
  · rintro s t ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨max A B, ?_⟩
    filter_upwards [hA,hB] with i a b x hx k
    rcases hx with hs|ht
    · exact (a x hs k).trans (le_max_left _ _)
    · exact (b x ht k).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨B,hB⟩ := h x hx
    obtain ⟨p,hp,q,hq,e⟩ := eventually_prod_iff.mp hB
    exact ⟨{y | q y}, mem_nhdsWithin_of_mem_nhds hq, B, hp.mono (fun _ hp _ hq => e hp hq)⟩

end LW
