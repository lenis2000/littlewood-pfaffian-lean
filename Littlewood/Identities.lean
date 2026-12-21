module

public import Littlewood.Bounded
public import Littlewood.ColumnPaths

@[expose] public section
/-! The bounded identities as equalities between explicit finite sums.
The composition vector is (m₀,…,mₖ), so the bound is on part size. -/
namespace LW
open Littlewood (Agree prod unitS sh twist twists chain splits sumOver)
variable {F : Type} [Field F]

def uniformCol (q z c : F) : Column F := (c, H q z c)
def boundaryCol (q z c δ ε : F) : Column F :=
  (c, fun m => d q z c δ ε m / poch q q m)

theorem paths_boundary (q z c δ ε : F) (cs : List (Column F)) (xs : List F)
    (hp : poch q q xs.length ≠ 0) :
    Agree xs (paths q (boundaryCol q z c δ ε :: cs))
      (sh (K q) (D q z c δ ε) (twist (phi c) (paths q cs))) := by
  unfold boundaryCol
  rw [funext (paths_cons q c _ cs)]
  refine Agree.sh ?_ (Agree.refl _ _) _
  intro ys sub
  have h := poch_ne_of_le q q hp sub.length_le
  simp only [D, twist, mul_div_cancel₀ _ h, mul_comm]

theorem paths_uniform_suffix (q z : F) (cs : List F) (tail : List (Column F))
    (xs : List F) (hp : poch q q xs.length ≠ 0) :
    Agree xs (paths q (cs.map (uniformCol q z) ++ tail))
      (chain (K q) phi (A q z) cs (paths q tail)) := by
  induction cs with
  | nil => exact Agree.refl _ _
  | cons c cs ih =>
    rw [List.map_cons, List.cons_append, uniformCol, funext (paths_cons q c _ _),
      chain, A_eq]
    refine Agree.sh ?_ (ih.twist (phi c)) _
    intro ys sub
    simp only [twist, Hnorm_eq_poch_mul_H q z c ys.length
      (poch_ne_of_le q q hp sub.length_le), mul_comm]

theorem paths_uniform (q z : F) (cs xs : List F) (hp : poch q q xs.length ≠ 0) :
    Agree xs (paths q (cs.map (uniformCol q z))) (chain (K q) phi (A q z) cs unitS) := by
  simpa only [List.append_nil, funext (paths_nil q)] using paths_uniform_suffix q z cs [] xs hp

theorem paths_last (q z c δ ε : F) (xs : List F) (hp : poch q q xs.length ≠ 0) :
    Agree xs (paths q [boundaryCol q z c δ ε]) (D q z c δ ε) := by
  have t : twist (phi c) (paths q []) = unitS := by
    funext ys
    cases ys <;> simp [twist, prod, unitS]
  simpa only [t, Littlewood.sh_one] using paths_boundary q z c δ ε [] xs hp

/-- Product of every one-variable factor for the reflected block. -/
def P (cs : List F) (u : F) := prod (fun c => phi c u) cs

private theorem prod_combine (a b : F → F) (xs : List F) :
    prod a xs * prod b xs = prod (fun u => a u * b u) xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => rw [prod, prod, prod, mul_mul_mul_comm, ih]

theorem twists_sharp (cs : List F) (f : List F → F) (xs : List F) :
    twists phi cs (sharp f) xs =
      prod (fun u => P cs u / u) xs * f (xs.map (fun u => u⁻¹)) := by
  induction cs with
  | nil => simp [twists, sharp, P, prod, one_div]
  | cons c cs ih =>
    rw [twists, twist, ih, ← mul_assoc, prod_combine]
    simp only [P, prod, mul_div_assoc]

def subsetSum (q : F) (cs : List F) (L₁ L₂ : List F → F) (xs : List F) : F :=
  sumOver (fun p : List F × List F =>
    L₁ p.1 * ((prod (fun i => P cs i / i) p.2 * L₂ (p.2.map (fun u => u⁻¹))) *
    prod (fun i => prod (K q i) p.1) p.2)) (splits xs)

theorem expand_subsets (q : F) (cs : List F) (L₁ L₂ : List F → F) (xs : List F) :
    sh (K q) L₁ (twists phi cs (sharp L₂)) xs = subsetSum q cs L₁ L₂ xs := by
  rw [Littlewood.sh_subsets]
  simp only [twists_sharp, subsetSum]

private theorem twists_last (r : F) (cs : List F) (f : List F → F) :
    twists phi cs (twist (phi r) f) = twists phi (cs ++ [r]) f := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [twists, ih, List.cons_append, twists]

variable [Infinite F]

/-- Bounded two-end formula. The middle list may be empty. -/
theorem bounded (q z l δ ε r δ' ε' : F) (cs xs : List F)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0)
    (hl : Fits l xs) (hr : Fits r xs) (hne : r ∉ xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    paths q (boundaryCol q z l δ ε ::
      (cs.map (uniformCol q z) ++ [boundaryCol q z r δ' ε'])) xs =
    subsetSum q (l :: (cs ++ [r])) (L q z l δ ε) (L q z r δ' ε') xs := by
  have right := (paths_uniform_suffix q z cs [boundaryCol q z r δ' ε'] xs hp).trans
    ((paths_last q z r δ' ε' xs hp).chain (K q) phi (A q z) cs)
  have lhs := (paths_boundary q z l δ ε _ xs hp).trans
    ((Agree.refl _ _).sh (right.twist (phi l)) (K q))
  have h := lhs.trans (bounded_columns q z l δ ε r δ' ε' cs xs good hl hr hne hcs)
  rw [h.atList, twists_last, ← expand_subsets, twists]

/-- Uniform bounded formula, also for just the column of zero parts. -/
theorem bounded_uniform (q z : F) (cs xs : List F) (good : Good q xs)
    (hp : poch q q xs.length ≠ 0) (hcs : ∀ s ∈ cs, Fits s xs) :
    paths q (cs.map (uniformCol q z)) xs =
    subsetSum q cs (V q z) (V q z) xs := by
  rw [(paths_uniform q z cs xs hp).atList, (uniform_columns q z cs xs good hcs).atList,
    expand_subsets]

theorem bounded_symmetry (q z : F) (cs ds xs : List F) (perm : cs.Perm ds)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0) (hcs : ∀ s ∈ cs, Fits s xs) :
    paths q (cs.map (uniformCol q z)) xs = paths q (ds.map (uniformCol q z)) xs := by
  rw [(paths_uniform q z cs xs hp).atList, (paths_uniform q z ds xs hp).atList,
    (uniform_perm q z cs ds xs perm good hcs).atList]

/-- The exact remainder used to pass from finite sums to unbounded sums. -/
theorem remainder_paths (q z l δ ε : F) (cs xs : List F) (reg : Regular q xs)
    (hp : poch q q xs.length ≠ 0) (hl : Fits l xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    L q z l δ ε xs =
    sh (K q) (paths q (boundaryCol q z l δ ε :: cs.map (uniformCol q z)))
      (twists phi (l :: cs) (V q z)) xs := by
  have p := (paths_boundary q z l δ ε _ xs hp).trans
    ((Agree.refl _ _).sh ((paths_uniform q z cs xs hp).twist (phi l)) (K q))
  exact ((remainder q z l δ ε cs xs reg hl hcs).trans
    (p.symm.sh (Agree.refl _ _) (K q))).atList

end LW
