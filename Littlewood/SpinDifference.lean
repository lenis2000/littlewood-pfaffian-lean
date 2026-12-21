module

public import Littlewood.UniformBoundTail

@[expose] public section
/-! A difference of cutoffs is bounded by the absolute mass of the new terms. -/
namespace LW
variable {F : Type} [NormedField F]

private theorem sum_finset {R : Type} [CommRing R] (f : List ℕ → R) (m n : ℕ) :
    Littlewood.sumOver f (compositions m n) =
      ∑ ms ∈ (compositions m n).toFinset, f ms := by
  rw [List.sum_toFinset f (compositions_nodup m n)]
  induction compositions m n <;> simp_all [Littlewood.sumOver]

private theorem difference_step (q : F) (cs : List (Column F))
    (c : Column F) (hc : c.2 0 = 1) (xs : List F) :
    ‖spinSum q (cs ++ [c]) xs - spinSum q cs xs‖ ≤
      spinAbs q (cs ++ [c]) xs - spinAbs q cs xs := by
  let S := (compositions cs.length xs.length).toFinset
  let T := (compositions (cs ++ [c]).length xs.length).toFinset
  let f := fun ms => pathWeight (cs ++ [c]) ms * spin q ((cs ++ [c]).map Prod.fst) ms xs
  let g := fun ms => pathWeight cs ms * spin q (cs.map Prod.fst) ms xs
  have sub : S.image (fun ms => ms ++ [0]) ⊆ T := by
    intro ms hm
    obtain ⟨ns,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨e,t⟩ := (mem_compositions _ _ _).mp (List.mem_toFinset.mp hn)
    apply List.mem_toFinset.mpr
    rw [mem_compositions]
    simp [e,t]
  have eq {R : Type} [AddCommMonoid R] (w : F → R) :
      ∑ ms ∈ S.image (fun ms => ms ++ [0]), w (f ms) = ∑ ms ∈ S, w (g ms) := by
    rw [Finset.sum_image (fun _ _ _ _ h => List.append_cancel_right h)]
    apply Finset.sum_congr rfl
    intro ms hm
    obtain ⟨e,t⟩ := pad_column q cs c hc ms
      (((mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)).1)
    simp only [f,g,spin,e,t]
  simp only [spinSum, spinAbs, sum_finset]
  have h := eq id
  simp only [id] at h
  rw [← h, ← eq norm, ← Finset.sum_sdiff_eq_sub sub, ← Finset.sum_sdiff_eq_sub sub]
  exact norm_sum_le _ _

theorem spin_difference (q z l δ ε : F) (s : ℕ → F) (xs : List F)
    {k K : ℕ} (hk : k ≤ K) :
    let cs := fun n => boundaryCol q z l δ ε :: ((List.range n).map s).map (uniformCol q z)
    ‖spinSum q (cs K) xs - spinSum q (cs k) xs‖ ≤
      spinAbs q (cs K) xs - spinAbs q (cs k) xs := by
  intro cs
  induction K,hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : cs (m+1) = cs m ++ [uniformCol q z (s m)] := by simp [cs, List.range_succ]
    rw [he]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (spinSum q (cs m) xs) _).trans ?_
    exact (add_le_add (difference_step q (cs m) _ (H_zero _ _ _) xs) ih).trans
      (by rw [sub_add_sub_cancel])

end LW
