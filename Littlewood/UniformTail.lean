module

public import Littlewood.Spin
public import Littlewood.Identities

@[expose] public section
/-! One free end, permutation of the uniform columns and truncation at spin −1. -/
namespace LW
open Littlewood (Agree unitS sh twist twists prod)
variable {F : Type} [Field F]

private theorem poch_one_succ (q : F) (m : ℕ) : poch 1 q (m+1) = 0 := by
  induction m with
  | zero => simp [poch_succ]
  | succ m ih => rw [poch_succ, ih, zero_mul]

theorem H_neg_one (q z : F) (m : ℕ) : H q z (-1) (m+1) = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro i _
  cases i <;> simp [poch_one_succ]

private theorem path_taper_unit (q z : F) (n : ℕ) :
    paths q (List.replicate n (uniformCol q z (-1))) = unitS := by
  induction n with
  | zero => exact funext (paths_nil q)
  | succ n ih =>
    rw [List.replicate_succ, show uniformCol q z (-1) = (-1, H q z (-1)) from rfl,
      funext (paths_cons q (-1) _ _)]
    unfold uniformCol at ih
    rw [ih]
    have ht : twist (fun u : F => (u - -1)/(1 - -1*u)) unitS = unitS := by
      funext xs
      cases xs <;> simp [twist, prod, unitS]
    rw [ht, Littlewood.sh_one]
    funext ys
    cases ys <;> simp [prod, unitS, H_neg_one]

theorem paths_taper (q z : F) (cs : List (Column F)) (n : ℕ) :
    paths q (cs ++ List.replicate n (uniformCol q z (-1))) = paths q cs := by
  induction cs with
  | nil => rw [List.nil_append, path_taper_unit, funext (paths_nil q)]
  | cons c cs ih =>
    rcases c with ⟨c,w⟩
    rw [List.cons_append, funext (paths_cons q c w _), ih, funext (paths_cons q c w cs)]

/-- Appending any finite number of spin −1 columns preserves the spin sum.
No regularity assumptions on the Pfaffian or the column denominators enter
the grouped identity. -/
theorem taper (q z : F) (cs : List (Column F)) (n : ℕ) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) :
    spinSum q (cs ++ List.replicate n (uniformCol q z (-1))) xs = spinSum q cs xs := by
  rw [spinSum_eq_paths _ _ _ hq hd, spinSum_eq_paths q cs xs hq hd, paths_taper]

variable [Infinite F]

theorem bounded_left (q z l δ ε : F) (cs xs : List F) (good : Good q xs)
    (hp : poch q q xs.length ≠ 0) (hl : Fits l xs) (hcs : ∀ c ∈ cs, Fits c xs) :
    paths q (boundaryCol q z l δ ε :: cs.map (uniformCol q z)) xs =
      subsetSum q (l :: cs) (L q z l δ ε) (V q z) xs := by
  have tail := (paths_uniform q z cs xs hp).trans (uniform_columns q z cs xs good hcs)
  have h := (paths_boundary q z l δ ε _ xs hp).trans
    ((Agree.refl _ _).sh (tail.twist (phi l)) (K q))
  rw [h.atList, Littlewood.twist_sh, ← Littlewood.sh_assoc, ← expand_subsets, twists]
  exact ((split_L q z l δ ε xs good.toRegular hl).sh (Agree.refl _ _) (K q)).atList

theorem bounded_left_symmetry (q z l δ ε : F) (cs ds xs : List F) (perm : cs.Perm ds)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0) (hcs : ∀ c ∈ cs, Fits c xs) :
    paths q (boundaryCol q z l δ ε :: cs.map (uniformCol q z)) xs =
      paths q (boundaryCol q z l δ ε :: ds.map (uniformCol q z)) xs := by
  have tail := ((paths_uniform q z cs xs hp).trans
    (uniform_perm q z cs ds xs perm good hcs)).trans (paths_uniform q z ds xs hp).symm
  have h := (paths_boundary q z l δ ε _ xs hp).trans
    ((Agree.refl _ _).sh (tail.twist (phi l)) (K q))
  exact (h.trans (paths_boundary q z l δ ε _ xs hp).symm).atList

end LW
