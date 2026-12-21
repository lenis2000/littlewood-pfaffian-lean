module

public import Littlewood.RobbinsGeneric

@[expose] public section
/-!
Increasing bottom rows and the permutation sum in increasing row order.
-/
namespace LW.Robbins
variable {F : Type} [Field F]

def bottom (ms : List ℕ) := (parts ms).reverse

def bottomRows (n k : ℕ) : List (List ℕ) :=
  ((compositions (k+1) n).filter (fun ms => decide (∀ m ∈ ms, m ≤ 1))).map bottom

private theorem bottom_cons (m : ℕ) (ms : List ℕ) :
    bottom (m :: ms) = List.replicate m 0 ++ (bottom ms).map Nat.succ := by
  simp [bottom, parts, List.map_reverse]

theorem bottom_length (ms : List ℕ) : (bottom ms).length = ms.sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [bottom_cons, ih]

private theorem bottom_inj (ms ns : List ℕ) (hl : ms.length = ns.length)
    (he : bottom ms = bottom ns) : ms = ns := by
  induction ms generalizing ns with
  | nil => cases ns <;> simp_all
  | cons m ms ih =>
    cases ns with
    | nil => simp at hl
    | cons n ns =>
      rw [bottom_cons, bottom_cons] at he
      have hz (l : List ℕ) : (l.map Nat.succ).count 0 = 0 := by
        induction l <;> simp_all
      have e := congrArg (List.count 0) he
      simp only [List.count_append, hz, Nat.add_zero, List.count_replicate_self] at e
      subst n
      have h := (List.map_injective_iff.mpr Nat.succ_injective) (List.append_cancel_left he)
      exact congrArg (m :: ·) (ih ns (Nat.succ.inj hl) h)

theorem bottomRows_nodup (n k : ℕ) : (bottomRows n k).Nodup := by
  refine List.Nodup.map_on ?_ ((compositions_nodup _ _).filter _)
  intro ms hm ns hn he
  have hm' := (mem_compositions _ _ _).mp (List.mem_filter.mp hm).1
  have hn' := (mem_compositions _ _ _).mp (List.mem_filter.mp hn).1
  exact bottom_inj _ _ (hm'.1.trans hn'.1.symm) he

private theorem strict_bottom (ms : List ℕ) (h : ∀ m ∈ ms, m ≤ 1) :
    (bottom ms).Pairwise (· < ·) ∧ ∀ j ∈ bottom ms, j < ms.length := by
  induction ms with
  | nil => simp [bottom, parts]
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨ho,hb⟩ := ih ht
    rw [bottom_cons]
    have hp : ((bottom ms).map Nat.succ).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact ho.imp (fun h => Nat.succ_lt_succ h)
    constructor
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
      · exact hp
      · rw [List.replicate_one, List.singleton_append, List.pairwise_cons]
        exact ⟨fun x hx => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; omega, hp⟩
    · intro j hj
      rcases List.mem_append.mp hj with hj|hj
      · rw [(List.mem_replicate.mp hj).2]
        simp
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
        exact Nat.succ_lt_succ (hb _ hx)

private theorem lower_row (k : ℕ) (b : List ℕ) (ho : b.Pairwise (· < ·))
    (hb : ∀ j ∈ b, j < k+1) (hz : ∀ j ∈ b, 0 < j) :
    ∃ c : List ℕ, c.map Nat.succ = b ∧ c.Pairwise (· < ·) ∧ ∀ j ∈ c, j < k := by
  refine ⟨b.map Nat.pred, ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact (List.map_congr_left (g := id) fun x hx => Nat.succ_pred_eq_of_pos (hz x hx)).trans
      (List.map_id _)
  · rw [List.pairwise_map]
    exact ho.imp_of_mem (fun a _ e => by have := hz _ a; simp only [Nat.pred_eq_sub_one]; omega)
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    have := hb x hx
    have := hz x hx
    rw [Nat.pred_eq_sub_one]
    omega

private theorem exists_bottom (k : ℕ) (b : List ℕ) (ho : b.Pairwise (· < ·))
    (hb : ∀ j ∈ b, j < k) :
    ∃ ms : List ℕ, ms.length = k ∧ (∀ m ∈ ms, m ≤ 1) ∧ bottom ms = b := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons j _ => exact (Nat.not_lt_zero j (hb j List.mem_cons_self)).elim
  | succ k ih =>
    by_cases hz : ∀ j ∈ b, 0 < j
    · obtain ⟨c,e,o,t⟩ := lower_row k b ho hb hz
      obtain ⟨ms,hl,h,eq⟩ := ih c o t
      exact ⟨0 :: ms, by simp [hl], List.forall_mem_cons.mpr ⟨by decide,h⟩,
        by simp [bottom_cons, eq, e]⟩
    cases b with
    | nil => simp at hz
    | cons j js =>
      obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp ho
      have hj : j = 0 := by
        by_cases hn : j = 0
        · exact hn
        exact (hz (List.forall_mem_cons.mpr ⟨Nat.pos_of_ne_zero hn,
          fun t ht => Nat.zero_lt_of_lt (h₀ t ht)⟩)).elim
      subst j
      obtain ⟨c,e,o,t⟩ := lower_row k js h₁ (List.forall_mem_cons.mp hb).2 h₀
      obtain ⟨ms,hl,h,eq⟩ := ih c o t
      exact ⟨1 :: ms, by simp [hl], List.forall_mem_cons.mpr ⟨by decide,h⟩,
        by simp [bottom_cons, eq, e]⟩

theorem mem_bottomRows (b : List ℕ) (n k : ℕ) :
    b ∈ bottomRows n k ↔ b.length = n ∧ b.Pairwise (· < ·) ∧ ∀ j ∈ b, j ≤ k := by
  simp only [bottomRows, List.mem_map, List.mem_filter, mem_compositions, decide_eq_true_eq]
  constructor
  · rintro ⟨ms,⟨⟨hl,hs⟩,h⟩,rfl⟩
    obtain ⟨ho,hb⟩ := strict_bottom ms h
    rw [hl] at hb
    exact ⟨(bottom_length ms).trans hs, ho, fun j hj => Nat.le_of_lt_succ (hb j hj)⟩
  · rintro ⟨hn,ho,hb⟩
    obtain ⟨ms,hl,h,rfl⟩ := exists_bottom (k+1) b ho (fun j hj => Nat.lt_succ_of_le (hb j hj))
    exact ⟨ms, ⟨⟨hl, (bottom_length ms).symm.trans hn⟩, h⟩, rfl⟩


/-- The same summand with both the row and variables in increasing
row order. The denominator is z−x for x preceding z. -/
def orderedR (v : F) (b : List ℕ) (ys : List F) : F :=
  (ys.permutations.map (fun ts =>
    pairProd (fun x z => (1+x*z+v*x)/(z-x)) ts *
    (List.zipWith (fun t j => t^j) ts b).prod)).sum

private theorem append_pair (f : F → F → F) (xs : List F) (x : F) :
    pairProd f (xs ++ [x]) = (xs.map (fun t => f t x)).prod * pairProd f xs := by
  induction xs with
  | nil => simp [pairProd]
  | cons t ts ih =>
    rw [List.cons_append, pairProd, List.map_append, List.prod_append, ih, pairProd,
        List.map_cons, List.prod_cons]
    simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    ring

private theorem reverse_pair (v : F) (xs : List F) :
    pairProd (fun x z => (1+x*z+v*x)/(z-x)) xs.reverse = pairProd (cross v) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, append_pair, ih, List.map_reverse, List.prod_reverse, pairProd]
    have h : (fun t => (1+t*x+v*t)/(x-t)) = cross v x := by
      funext t
      rw [cross, mul_comm t x]
    rw [h]

theorem Rstar_ordered (v : F) (b : List ℕ) (ys : List F) (hl : b.length = ys.length)
    (hd : ys.Nodup) : Rstar v b ys = orderedR v b ys := by
  have hperm : (ys.permutations.map List.reverse).Perm ys.permutations := by
    have h := List.nodup_permutations ys hd
    apply (List.perm_ext_iff_of_nodup (h.map List.reverse_injective) h).mpr
    intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact List.mem_permutations.mpr ((List.reverse_perm _).trans (List.mem_permutations.mp hs))
    · intro ht
      exact ⟨t.reverse, List.mem_permutations.mpr
        ((List.reverse_perm _).trans (List.mem_permutations.mp ht)), List.reverse_reverse _⟩
  unfold Rstar orderedR
  refine Eq.trans ?_ (hperm.map _).sum_eq
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro ts hs
  have h : ts.length = b.reverse.length := by
    rw [List.length_reverse, hl, (List.mem_permutations.mp hs).length_eq]
  simp only [Function.comp_apply, reverse_pair]
  have he := List.reverse_zipWith (f := fun (t : F) (j : ℕ) => t^j) h
  rw [List.reverse_reverse] at he
  rw [← he, List.prod_reverse]

theorem rows_ordered (v : F) (k : ℕ) (ys : List F) (hd : ys.Nodup) :
    rows v k ys = ((bottomRows ys.length k).map (fun b => orderedR v b ys)).sum := by
  have h₁ : rows v k ys = ((bottomRows ys.length k).map (fun b => Rstar v b ys)).sum := by
    rw [rows, bottomRows, List.map_map]
    generalize compositions _ _ = ms
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      by_cases h : ∀ j ∈ m, j ≤ 1
      · simp only [Littlewood.sumOver, rowTerm, List.filter_cons, decide_eq_true_eq, ite_eq_left h,
          ih, List.map_cons, List.sum_cons, Function.comp_apply, bottom]
      · simp [Littlewood.sumOver, rowTerm, h, ih]
  rw [h₁]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun b hb => Rstar_ordered v b ys ((mem_bottomRows _ _ _).mp hb).1 hd


end LW.Robbins
