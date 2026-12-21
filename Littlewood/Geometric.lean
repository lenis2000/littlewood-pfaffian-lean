module

public import Littlewood.Contraction
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-! Geometric contraction of columns after an arbitrary finite prefix. -/
namespace LW
open Filter Topology
variable {F : Type} [NormedField F]

private theorem P_succ (s : ℕ → F) (u : F) (n : ℕ) :
    P ((List.range (n+1)).map s) u = P ((List.range n).map s) u * phi (s n) u := by
  simp only [P, prod_eq, List.range_succ, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]

theorem P_geometric (s : ℕ → F) (u : F) (N : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (bound : ∀ i ≥ N, ‖phi (s i) u‖ ≤ r) (n : ℕ) :
    ‖P ((List.range (n + N)).map s) u‖ ≤ ‖P ((List.range N).map s) u‖ * r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, P_succ, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (bound _ (Nat.le_add_left _ _)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hr _))

theorem tendsto_P_geometric (s : ℕ → F) (u : F) (N : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r < 1) (bound : ∀ i ≥ N, ‖phi (s i) u‖ ≤ r) :
    Tendsto (fun n => P ((List.range n).map s) u) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat N, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (P_geometric s u N r hr bound) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul ‖P ((List.range N).map s) u‖

/-- The rate and the start of the contracting tail may depend on u. -/
theorem tendsto_paths_geometric [Infinite F] (q z l δ ε : F) (s : ℕ → F) (xs : List F)
    (reg : Regular q xs) (hp : poch q q xs.length ≠ 0) (hl : Fits l xs)
    (hs : ∀ i, Fits (s i) xs)
    (decay : ∀ u ∈ xs, ∃ (N : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i ≥ N, ‖phi (s i) u‖ ≤ r) :
    Tendsto (fun n => paths q (boundaryCol q z l δ ε ::
      ((List.range n).map s).map (uniformCol q z)) xs)
      atTop (𝓝 (L q z l δ ε xs)) := by
  refine tendsto_paths q z l δ ε (fun n => (List.range n).map s) xs reg hp hl ?_ ?_
  · intro n c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hs i
  · intro u hu
    obtain ⟨N, r, hr, hr1, bound⟩ := decay u hu
    exact tendsto_P_geometric s u N r hr hr1 bound

end LW
