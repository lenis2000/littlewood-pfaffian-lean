module

public import Littlewood.UniformTail

@[expose] public section
/-! The one-variable counterexample to convergence alone. -/
namespace LW
variable {F : Type} [Field F]

theorem phi_neg_one (u : F) (hn : 1+u ≠ 0) : phi (-1) u = 1 := by
  rw [phi, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm u, div_self hn]

/-- Every finite cutoff of the left side equals 1, so the sequence
of cutoffs is already constant. -/
theorem tail_cutoff (q u : F) (hq : q ≠ 1) (n : ℕ) :
    spinSum q (boundaryCol q 0 0 0 0 :: List.replicate n (uniformCol q 0 (-1))) [u] = 1 := by
  have hp : poch q q [u].length ≠ 0 := by
    simpa [poch_succ] using sub_ne_zero.mpr (Ne.symm hq)
  rw [show boundaryCol q 0 0 0 0 :: List.replicate n (uniformCol q 0 (-1)) =
      [boundaryCol q 0 0 0 0] ++ List.replicate n (uniformCol q 0 (-1)) from rfl,
      taper q 0 _ _ _ hq (by simp), spinSum_eq_paths q _ _ hq (by simp),
      (paths_last q 0 0 0 0 _ hp).atList]
  simp [D, Littlewood.twist, Littlewood.prod]

theorem tail_rhs (q u : F) : L q 0 0 0 0 [u] = 1/(1-u) := by
  simp [L, Littlewood.twist, Littlewood.prod, Lhat, pref, bordered, pf_cons, W, border]

theorem tail_counterexample (q u : F) (hq : q ≠ 1) (hu : u ≠ 0)
    (h₁ : 1-u ≠ 0) (h₂ : 1+u ≠ 0) :
    phi (-1) u = 1 ∧
    (∀ n, spinSum q (boundaryCol q 0 0 0 0 :: List.replicate n (uniformCol q 0 (-1))) [u] = 1) ∧
    L q 0 0 0 0 [u] ≠ 1 := by
  refine ⟨phi_neg_one u h₂, tail_cutoff q u hq, ?_⟩
  rw [tail_rhs, ne_eq, div_eq_iff h₁, one_mul]
  intro h
  exact hu (sub_eq_self.mp h.symm)

end LW
