module

public import Littlewood.Node
public import Littlewood.PfDegree
public import Littlewood.Interpolation
public import Littlewood.SplitSum

@[expose] public section
/-!
The finite one-column Pfaffian identity. Everything is evaluated in an
infinite field. The variables in the alphabet are distinct. The additional
nonvanishing conditions are precisely the denominators of the displayed
Pfaffian expressions, with the factors involving the boundary c cleared.
-/
namespace LW
open Polynomial
variable {F : Type} [Field F]

@[simp] theorem V_nil (q z : F) : V q z [] = 1 := by
  simp [V, pref, bordered, W]

theorem V_perm (q z : F) {xs ys : List F} (h : xs.Perm ys) : V q z xs = V q z ys :=
  pref_bordered_perm q _ _ (uniformBulk_skew q z) h

theorem Lhat_perm (q z c δ ε : F) {xs ys : List F} (h : xs.Perm ys) :
    Lhat q z c δ ε xs = Lhat q z c δ ε ys :=
  pref_bordered_perm q _ _ (bulk_skew q z c δ ε) h

noncomputable def defect (q z : F) (xs : List F) (δ ε : F) : F[X] :=
  splitPoly q z (V q z) xs δ ε - C (pref q xs) * pfPoly q z xs δ ε

theorem eval_defect (q z : F) (xs : List F) (δ ε c : F) :
    (defect q z xs δ ε).eval c =
      (splitPoly q z (V q z) xs δ ε).eval c - Lhat q z c δ ε xs := by
  simp only [defect, eval_sub, eval_mul, eval_C, eval_pfPoly, Lhat]

theorem defect_degree (q z : F) (xs : List F) (δ ε : F) (hne : xs ≠ []) :
    (defect q z xs δ ε - defect q z xs 0 0).natDegree < xs.length := by
  unfold defect
  rw [sub_sub_sub_comm, ← mul_sub]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · have h := splitPoly_degree_sub q z (V q z) xs δ ε
    by_cases he : splitPoly q z (V q z) xs δ ε - splitPoly q z (V q z) xs 0 0 = 0
    · rw [he, natDegree_zero]
      exact List.length_pos_of_ne_nil hne
    exact (natDegree_lt_iff_degree_lt he).mpr h
  · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_pfPoly_sub q z xs δ ε hne)

theorem defect_poly (q z : F) (xs : List F) (c ε : F) :
    ∃ p : F[X], ∀ δ, (defect q z xs δ ε).eval c = p.eval δ := by
  obtain ⟨p, hp⟩ := splitPoly_delta q z (V q z) xs c ε
  obtain ⟨r, hr⟩ := pfPoly_in_delta q z xs c ε
  refine ⟨p - C (pref q xs) * r, fun δ => ?_⟩
  rw [defect, eval_sub, eval_mul, hp, hr, eval_sub, eval_mul, eval_C, eval_C]

theorem defect_zero [Infinite F] (q z : F) (xs : List F) (hx : Regular q xs) :
    ∀ δ ε, defect q z xs δ ε = 0 := by
  refine finite_split_induction q z (Regular q) (defect q z)
    (fun h => h.nodup) (fun h e => h.perm e) (fun h e => (h.perm e).tail)
    ?_ ?_ (fun _ hn δ ε => defect_degree q z _ δ ε hn)
    (fun _ x _ ε => defect_poly q z _ x ε) ?_ ?_ xs hx
  · intro s t e δ ε c
    rw [eval_defect, eval_defect, Lhat_perm q z c δ ε e,
      splitPoly_perm q z _ (V_perm q z) e]
  · intro δ ε
    rw [defect, splitPoly_nil q z _ δ ε (V_nil q z)]
    simp [pref, pfPoly, bordered, W]
  · intro x ys h δ ε hd
    rw [eval_defect, eval_defect, Lhat_node q z x δ ε ys h hd,
      splitPoly_node q z _ x ys δ ε (List.nodup_cons.mp h.nodup).1 hd, mul_sub]
  · intro ys _ c
    rw [eval_defect, splitPoly_free, Lhat_free, sub_self]

/-- With V and Lhat defined by the two explicit Pfaffians, the weighted
sum over subsets equals the cleared four-parameter expression. -/
theorem finite_split [Infinite F] (q z c δ ε : F) (xs : List F) (hx : Regular q xs) :
    splitSum q z (V q z) xs δ ε c = Lhat q z c δ ε xs := by
  have h := eval_defect q z xs δ ε c
  rw [defect_zero q z xs hx, eval_zero, splitPoly_eval] at h
  exact sub_eq_zero.mp h.symm

end LW
