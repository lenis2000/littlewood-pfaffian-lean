module

public import Littlewood.RobbinsContinue

@[expose] public section
/-!
Subset expansion with free w, including w = −1. The proof first removes
the spin normalization. Rational continuation then applies even where the
original q-factorials vanish.
-/
namespace LW.Robbins
open Littlewood (sumOver splits)
variable {F : Type} [Field F]

namespace RatAt
variable {v : F}

private theorem sum {I : Type} (xs : List I) (f : F → I → F)
    (h : ∀ i ∈ xs, RatAt v (fun t => f t i)) :
    RatAt v (fun t => sumOver (f t) xs) := by
  induction xs with
  | nil => exact const _ _
  | cons i xs ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

private theorem prod (xs : List F) (f : F → F → F)
    (h : ∀ x, RatAt v (fun t => f t x)) :
    RatAt v (fun t => Littlewood.prod (f t) xs) := by
  induction xs with
  | nil => exact const _ _
  | cons x xs ih => exact (h x).mul ih

private theorem pairs (xs : List F) (f : F → F → F → F)
    (h : ∀ x z, RatAt v (fun t => f t x z)) :
    RatAt v (fun t => pairProd (f t) xs) := by
  induction xs with
  | nil => exact const _ _
  | cons x xs ih =>
    have h₁ := prod xs (fun t => f t x) (h x)
    simp only [prod_eq] at h₁
    exact h₁.mul ih

private theorem cross_rat (x z : F) : RatAt v (fun t => cross t x z) :=
  ((const v (1+x*z)).add ((var v).mul (const v z))).div_const _

theorem rows_rat (k : ℕ) (ys : List F) : RatAt v (fun t => rows t k ys) := by
  refine sum _ (fun t => rowTerm t ys) ?_
  intro ms _
  by_cases hm : ∀ m ∈ ms, m ≤ 1
  · simp only [rowTerm, ite_eq_left hm, Rstar]
    generalize ys.permutations = xs
    induction xs with
    | nil => exact const _ _
    | cons x xs ih => exact ((pairs x cross cross_rat).mul (const v _)).add ih
  · simp only [rowTerm, ite_eq_right hm]
    exact const _ _

private theorem W_rat (P : F → Prop) (b : F → F → F) (f : F → List F → F)
    (hb : ∀ i, P i → RatAt v (fun t => b t i)) (xs : List F) (hx : ∀ i ∈ xs, P i)
    (hf : ∀ ys : List F, (∀ i ∈ ys, P i) → ys.length + 1 = xs.length →
      RatAt v (fun t => f t ys)) : RatAt v (fun t => W (b t) (f t) xs) := by
  induction xs generalizing f with
  | nil => exact const _ _
  | cons i xs ih =>
    have hi := hx i List.mem_cons_self
    have ht : ∀ j ∈ xs, P j := fun j hj => hx j (List.mem_cons_of_mem i hj)
    refine ((hb i hi).mul (hf xs ht rfl)).sub (ih (fun t => headAt i (f t)) ht ?_)
    intro ys hy hn
    apply hf (i :: ys)
    · simpa only [List.forall_mem_cons] using And.intro hi hy
    · simp only [List.length_cons]; omega

private theorem pf_rat (P : F → Prop) (A : F → F → F → F)
    (hA : ∀ i, P i → ∀ j, P j → RatAt v (fun t => A t i j))
    (xs : List F) (hx : ∀ i ∈ xs, P i) : RatAt v (fun t => pf (A t) xs) := by
  suffices ∀ n, ∀ ys : List F, ys.length ≤ n → (∀ i ∈ ys, P i) →
      RatAt v (fun t => pf (A t) ys) from this _ xs le_rfl hx
  intro n
  induction n with
  | zero =>
    intro ys h _
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
    exact const _ _
  | succ n ih =>
    intro ys h hy
    cases ys with
    | nil => exact const _ _
    | cons i ys =>
      simp only [pf_cons]
      refine W_rat P (fun t => A t i) (fun t => pf (A t)) (hA i (hy i List.mem_cons_self)) ys
        (fun j hj => hy j (List.mem_cons_of_mem i hj)) ?_
      intro zs hz hn
      exact ih zs (by simp only [List.length_cons] at h; omega) hz

private theorem den_rat (x z : F) : RatAt v (fun t => denW t x z) :=
  (const v (x+z)).add (((var v).mul (const v x)).mul (const v z))

private theorem bulk_rat (x z : F) (h : x ≠ z → denW v x z ≠ 0) :
    RatAt v (fun t => bulkW t x z) := by
  by_cases he : x = z
  · simp only [bulkW, he, sub_self, zero_mul, zero_div]
    exact const _ _
  simp only [bulkW, div_mul_eq_div_div]
  have hn := (const v (x-z)).mul ((const v 1).add
    ((((const v 1).add (var v)).mul (const v x)).mul (const v z)))
  exact (hn.div_const (1-x*z)).div (den_rat x z) (h he)

theorem Uw_rat (ys : List F) (hd : ∀ x ∈ ys, ∀ z ∈ ys, x ≠ z → denW v x z ≠ 0) :
    RatAt v (fun t => Uw t ys) := by
  have hp := pf_rat (v := v) (fun x => x ∈ ys) bulkW
    (fun x hx z hz => bulk_rat x z (hd _ hx _ hz))
  have hb := W_rat (fun x => x ∈ ys) (fun _ _ => 1) (fun t => pf (bulkW t))
    (fun _ _ => const v 1) ys (fun _ => id) (fun xs hx _ => hp xs hx)
  have hpp := pairs ys prefW (fun x z => (den_rat (v := v) x z).div_const (x-z))
  exact ((const v _).mul hpp).mul ((hp ys (fun _ => id)).add hb)

theorem subsets_rat (k : ℕ) {ys : List F} (h : Alphabet ys) (hv : Allowed v ys) :
    RatAt v (fun t => sumOver (termW t k) (splits ys)) := by
  refine sum _ (fun t => termW t k) ?_
  intro p hp
  obtain ⟨hs,ht⟩ := splits_subset ys p hp
  have hcross := prod (v := v) p.2 (fun t x => Littlewood.prod (cross t x) p.1)
    (fun x => prod p.1 (fun t => cross t x) (cross_rat x))
  have h₁ := Uw_rat (v := v) p.1 (fun _ hx _ hz he => (hv _ (hs hx) _ (hs hz) he).1)
  refine (((const v _).mul hcross).mul h₁).mul (Uw_rat _ ?_)
  intro i hi j hj he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
  have nx := h.nz x (ht hx)
  have nz := h.nz z (ht hz)
  have q := (hv x (ht hx) z (ht hz) (fun eq => he (congrArg Inv.inv eq))).2
  have eq : denW v x⁻¹ z⁻¹ = (x+z+v)/(x*z) := by
    unfold denW
    field_simp
    ring
  rw [eq]
  exact div_ne_zero q (mul_ne_zero nx nz)

end RatAt

/-- Rational identity in w at every specialization with defined entries. -/
theorem bounded_w [Infinite F] (v : F) (k : ℕ) (ys : List F) (h : Alphabet ys)
    (hv : Allowed v ys) :
    rows v k ys = sumOver (termW v k) (splits ys) :=
  continuation h (RatAt.rows_rat k ys) (RatAt.subsets_rat k h hv)
    (fun a ha => bounded_aux a ys k h ha)

/-- The specialization w = −1 with k = m + N − 1. -/
theorem bounded_neg_one [Infinite F] (m : ℕ) (ys : List F) (h : Alphabet ys)
    (hv : Allowed (-1) ys) :
    rows (-1) (m+ys.length-1) ys =
      sumOver (termW (-1) (m+ys.length-1)) (splits ys) :=
  bounded_w _ _ _ h hv

end LW.Robbins
