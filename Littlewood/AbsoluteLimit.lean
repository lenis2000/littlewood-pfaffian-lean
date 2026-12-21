module

public import Littlewood.AbsoluteColumns

@[expose] public section
/-! Stabilization of each summand and convergence of the absolute partial sums. -/
namespace LW
open Filter Topology
variable {F : Type} [NormedField F]

theorem pad_column (q : F) (cs : List (Column F)) (a : Column F) (h : a.2 0 = 1)
    (ms : List ℕ) (he : ms.length = cs.length) :
    pathWeight (cs ++ [a]) (ms ++ [0]) = pathWeight cs ms ∧
    factors q ((cs ++ [a]).map Prod.fst) (ms ++ [0]) = factors q (cs.map Prod.fst) ms := by
  induction cs generalizing ms with
  | nil => cases ms <;> simp_all [pathWeight, factors]
  | cons c cs ih =>
    cases ms with
    | nil => simp at he
    | cons m ms =>
      obtain ⟨e,f⟩ := ih ms (Nat.succ.inj he)
      simp only [List.cons_append, List.map_cons, pathWeight, factors, e, f, and_self]

private theorem sum_finset (f : List ℕ → ℝ) (m n : ℕ) :
    Littlewood.sumOver f (compositions m n) =
      ∑ ms ∈ (compositions m n).toFinset, f ms := by
  rw [List.sum_toFinset f (compositions_nodup m n)]
  induction compositions m n <;> simp_all [Littlewood.sumOver]

theorem spinAbs_append (q : F) (cs : List (Column F)) (a : Column F) (h : a.2 0 = 1)
    (xs : List F) : spinAbs q cs xs ≤ spinAbs q (cs ++ [a]) xs := by
  let S := (compositions cs.length xs.length).toFinset
  let T := (compositions (cs ++ [a]).length xs.length).toFinset
  let f := fun ms => ‖pathWeight (cs ++ [a]) ms * spin q ((cs ++ [a]).map Prod.fst) ms xs‖
  have sub : S.image (fun ms => ms ++ [0]) ⊆ T := by
    intro ms hm
    obtain ⟨ns,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨e,t⟩ := (mem_compositions _ _ _).mp (List.mem_toFinset.mp hn)
    apply List.mem_toFinset.mpr
    rw [mem_compositions]
    simp [e,t]
  unfold spinAbs
  rw [sum_finset, sum_finset]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub
    (fun _ _ _ => norm_nonneg _))
  rw [Finset.sum_image (fun _ _ _ _ h => List.append_cancel_right h)]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro ms hm
  obtain ⟨e,t⟩ := pad_column q cs a h ms
    (((mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)).1)
  simp only [f, spin, e, t]

theorem tendsto_spinAbs (q z l δ ε : F) (s : ℕ → F) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (hs : ∀ i, Fits (s i) xs) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (decay : ∀ i ≥ N, ∀ u ∈ xs, ‖phi (s i) u‖ ≤ r) :
    ∃ M : ℝ, Tendsto (fun n => spinAbs q (boundaryCol q z l δ ε ::
      ((List.range n).map s).map (uniformCol q z)) xs) atTop (𝓝 M) := by
  let b := fun n => spinAbs q (boundaryCol q z l δ ε ::
      ((List.range n).map s).map (uniformCol q z)) xs
  have mono : Monotone b := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [b, List.range_succ, List.map_append, List.map_singleton]
    exact spinAbs_append q _ (uniformCol q z (s n)) (H_zero _ _ _) xs
  obtain ⟨B,hB⟩ := spinAbs_bounded q z l δ ε s xs hq hd hp hs N r hr hr1 decay
  have bound : BddAbove (Set.range b) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact hB n
  exact ⟨_, tendsto_atTop_ciSup mono bound⟩

end LW
