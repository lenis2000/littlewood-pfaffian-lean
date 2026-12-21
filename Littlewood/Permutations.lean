module

public import Littlewood.Spin
public import Mathlib.Data.List.Permutation

@[expose] public section
/-! The literal permutation formula for the spin function. -/
namespace LW
variable {F : Type} [Field F]

/-- One factor (uᵢ − q uⱼ)/(uᵢ − uⱼ) for each i < j in the ordered list. -/
def pairKernel (q : F) : List F → F
  | [] => 1
  | x :: xs => (xs.map (K q x)).prod * pairKernel q xs

def permSummand (q : F) (ws : List (F → F)) (ys : List F) : F :=
  pairKernel q ys * (List.zipWith (fun w x => w x) ws ys).prod

private theorem perm_decompose [DecidableEq F] (xs : List F) (hn : xs ≠ []) (f : List F → F) :
    ∑ ys ∈ xs.permutations.toFinset, f ys =
      ∑ x ∈ xs.toFinset, ∑ ys ∈ (xs.erase x).permutations.toFinset, f (x :: ys) := by
  let t := fun x => (xs.erase x).permutations.toFinset.image (List.cons x)
  have cover : xs.permutations.toFinset = xs.toFinset.biUnion t := by
    ext ys
    simp only [List.mem_toFinset, List.mem_permutations, Finset.mem_biUnion, t,
      Finset.mem_image]
    constructor
    · intro hp
      cases ys with
      | nil => exact (hn hp.symm.eq_nil).elim
      | cons x ys =>
        have hx := hp.subset List.mem_cons_self
        exact ⟨x, hx, ys, (hp.trans (List.perm_cons_erase hx)).cons_inv, rfl⟩
    · rintro ⟨x,hx,ys,hp,rfl⟩
      exact (hp.cons x).trans (List.perm_cons_erase hx).symm
  have hd : (↑xs.toFinset : Set F).PairwiseDisjoint t := by
    intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    intro ys hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp hy
    exact hxy (List.cons.inj he).1.symm
  rw [cover, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_image (fun _ _ _ _ he => (List.cons.inj he).2)

theorem sym_eq_permutations (q : F) (ws : List (F → F)) (xs : List F)
    (hd : xs.Nodup) (hl : ws.length = xs.length) :
    sym q ws xs = (xs.permutations.map (permSummand q ws)).sum := by
  classical
  rw [← List.sum_toFinset _ (List.nodup_permutations xs hd)]
  induction ws generalizing xs with
  | nil =>
    have hx := List.length_eq_zero_iff.mp hl.symm
    subst xs
    simp [sym, Littlewood.unitS, permSummand, pairKernel]
  | cons w ws ih =>
    have hn : xs ≠ [] := by intro h; simp [h] at hl
    rw [sym_cons q w ws xs hd, perm_decompose xs hn]
    apply Finset.sum_congr rfl
    intro x hx
    have hm := List.mem_toFinset.mp hx
    have hl' : ws.length = (xs.erase x).length :=
      Nat.succ.inj (hl.trans (List.length_erase_add_one hm).symm)
    rw [ih _ (hd.erase x) hl', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ys hy
    have hp := List.mem_permutations.mp (List.mem_toFinset.mp hy)
    simp only [permSummand, pairKernel, (hp.map (K q x)).prod_eq, List.zipWith_cons_cons,
      List.prod_cons]
    ring

/-- Decode multiplicities in increasing column order into decreasing parts. -/
def parts : List ℕ → List ℕ
  | [] => []
  | m :: ms => (parts ms).map Nat.succ ++ List.replicate m 0

/-- Single-variable factor at a part j. The default value of the
column is immaterial for a correctly sized multiplicity vector. -/
def oneVar (q : F) (cs : List F) (j : ℕ) (u : F) :=
  (1-q)/(1-cs[j]?.getD 0*u) * ((cs.take j).map (fun c => phi c u)).prod

theorem factors_eq_map (q : F) (cs : List F) (ms : List ℕ) (hl : ms.length = cs.length) :
    factors q cs ms = (parts ms).map (oneVar q cs) := by
  induction cs generalizing ms with
  | nil => cases ms <;> simp_all [factors, parts]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [factors, ih ms hl, parts, List.map_append, List.map_replicate, List.map_map,
        List.map_map]
      have hs : (fun w x => phi c x * w x) ∘ oneVar q cs =
          oneVar q (c :: cs) ∘ Nat.succ := by
        funext j x
        simp only [Function.comp_apply, oneVar, List.getElem?_cons_succ,
          List.take_succ_cons, List.map_cons, List.prod_cons]
        ring
      have hz : (fun x => (1-q)/(1-c*x)) = oneVar q (c::cs) 0 := by
        funext x
        simp [oneVar]
      rw [hs, hz]

/-- Eq:F for the decreasing part list encoded by its multiplicities.
Every permutation appears once since the variables are distinct. -/
theorem spin_eq_permutations (q : F) (cs : List F) (ms : List ℕ) (xs : List F)
    (hd : xs.Nodup) (hl : ms.length = cs.length) (hn : ms.sum = xs.length) :
    spin q cs ms xs = (xs.permutations.map (permSummand q (factors q cs ms))).sum :=
  sym_eq_permutations q _ xs hd ((factors_length q cs ms hl).trans hn)

theorem spin_eq_F (q : F) (cs : List F) (ms : List ℕ) (xs : List F)
    (hd : xs.Nodup) (hl : ms.length = cs.length) (hn : ms.sum = xs.length) :
    spin q cs ms xs =
      (xs.permutations.map (permSummand q ((parts ms).map (oneVar q cs)))).sum := by
  rw [spin_eq_permutations q cs ms xs hd hl hn, factors_eq_map q cs ms hl]

end LW
