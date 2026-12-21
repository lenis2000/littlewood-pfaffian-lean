module

public import Littlewood.UniformTail
public import Littlewood.Geometric
public import Littlewood.PfParity

@[expose] public section
/-! Statements in terms of the spin symmetrization. Lists of columns run
from the zero part to the maximal allowed part, endpoints included. -/
namespace LW
open Filter Topology
variable {F : Type} [Field F]

theorem spin_paths (q : F) (cs : List (Column F)) (xs : List F)
    (hp : poch q q xs.length ≠ 0) (hd : xs.Nodup) :
    spinSum q cs xs = paths q cs xs := by
  by_cases hq : q = 1
  · subst q
    cases xs with
    | cons x xs =>
      have h := poch_ne_of_le 1 1 hp (show 1 ≤ (x :: xs).length by simp)
      simp [poch_succ] at h
    | nil =>
      suffices aux : ∀ (ys : List F) (ms : List ℕ), ms.sum = 0 →
          ms.length = ys.length → spin 1 ys ms [] = pathF 1 ys ms [] by
        unfold spinSum paths
        generalize e : compositions cs.length [].length = ls
        have hm : ∀ ms ∈ ls, ms.length = (cs.map Prod.fst).length ∧ ms.sum = 0 := by
          simp [← e, mem_compositions]
        clear e
        induction ls with
        | nil => rfl
        | cons m ms ih =>
          obtain ⟨hl, hs⟩ := hm m List.mem_cons_self
          rw [Littlewood.sumOver, Littlewood.sumOver, aux _ _ hs hl,
            ih (fun t h => hm t (List.mem_cons_of_mem m h))]
      intro ys
      induction ys with
      | nil => intro ms hs hl; cases ms <;> simp_all [spin, factors, sym, pathF]
      | cons c ys ih =>
        intro ms hs hl
        cases ms with
        | nil => simp at hl
        | cons m ms =>
          obtain ⟨rfl, hms⟩ := Nat.add_eq_zero_iff.mp (List.sum_cons.symm.trans hs)
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rw [spin, factors, List.replicate_zero, List.append_nil, ← twist_sym, pathF]
          simpa [Littlewood.sh, Littlewood.twist, Littlewood.prod, spin] using ih ms hms hl
  exact spinSum_eq_paths q cs xs hq hd

section Finite
variable [Infinite F]

/-- The two independent boundary columns, including the case of adjacent ends. -/
theorem spin_bounded (q z l δ ε r δ' ε' : F) (cs xs : List F)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0)
    (hl : Fits l xs) (hr : Fits r xs) (hne : r ∉ xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    spinSum q (boundaryCol q z l δ ε ::
      (cs.map (uniformCol q z) ++ [boundaryCol q z r δ' ε'])) xs =
    subsetSum q (l :: (cs ++ [r])) (L q z l δ ε) (L q z r δ' ε') xs := by
  rw [spin_paths q _ xs hp good.nodup]
  exact bounded q z l δ ε r δ' ε' cs xs good hp hl hr hne hcs

theorem spin_uniform (q z : F) (cs xs : List F) (good : Good q xs)
    (hp : poch q q xs.length ≠ 0) (hcs : ∀ s ∈ cs, Fits s xs) :
    spinSum q (cs.map (uniformCol q z)) xs = subsetSum q cs (V q z) (V q z) xs := by
  rw [spin_paths q _ xs hp good.nodup, bounded_uniform q z cs xs good hp hcs]

theorem spin_symmetric (q z : F) (cs ds xs : List F) (perm : cs.Perm ds)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0) (hcs : ∀ s ∈ cs, Fits s xs) :
    spinSum q (cs.map (uniformCol q z)) xs = spinSum q (ds.map (uniformCol q z)) xs := by
  rw [spin_paths q _ xs hp good.nodup, spin_paths q _ xs hp good.nodup]
  exact bounded_symmetry q z cs ds xs perm good hp hcs

theorem spin_left (q z l δ ε : F) (cs xs : List F) (good : Good q xs)
    (hp : poch q q xs.length ≠ 0) (hl : Fits l xs) (hcs : ∀ c ∈ cs, Fits c xs) :
    spinSum q (boundaryCol q z l δ ε :: cs.map (uniformCol q z)) xs =
      subsetSum q (l :: cs) (L q z l δ ε) (V q z) xs := by
  rw [spin_paths q _ xs hp good.nodup]
  exact bounded_left q z l δ ε cs xs good hp hl hcs

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- Convergence of the cutoff sums on regular alphabets. -/
theorem spin_limit (q z l δ ε : F) (cs : ℕ → List F) (xs : List F)
    (reg : Regular q xs) (hp : poch q q xs.length ≠ 0) (hl : Fits l xs)
    (hcs : ∀ n, ∀ c ∈ cs n, Fits c xs)
    (decay : ∀ u ∈ xs, Tendsto (fun n => P (cs n) u) atTop (𝓝 0)) :
    Tendsto (fun n => spinSum q (boundaryCol q z l δ ε :: (cs n).map (uniformCol q z)) xs)
      atTop (𝓝 (L q z l δ ε xs)) := by
  simp only [spin_paths q _ xs hp reg.nodup]
  exact tendsto_paths q z l δ ε cs xs reg hp hl hcs decay

end Finite

theorem spin_geometric {E : Type} [NormedField E] [Infinite E] (q z l δ ε : E)
    (s : ℕ → E) (xs : List E) (reg : Regular q xs) (hp : poch q q xs.length ≠ 0)
    (hl : Fits l xs) (hs : ∀ i, Fits (s i) xs)
    (decay : ∀ u ∈ xs, ∃ (N : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i ≥ N, ‖phi (s i) u‖ ≤ r) :
    Tendsto (fun n => spinSum q (boundaryCol q z l δ ε ::
      ((List.range n).map s).map (uniformCol q z)) xs)
      atTop (𝓝 (L q z l δ ε xs)) := by
  simp only [spin_paths q _ xs hp reg.nodup]
  exact tendsto_paths_geometric q z l δ ε s xs reg hp hl hs decay

end LW
