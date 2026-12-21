module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.List.Nodup

@[expose] public section
/-! Interpolation of the cleared finite one-column defect. -/

namespace LW

open Polynomial

variable {F : Type*} [Field F] [Infinite F]

/-- Multiplication by the exceptional linear factor makes the identity
valid at every point, so we may cancel that factor in the polynomial ring. -/
theorem remove_exception (b : F) (p : Polynomial F)
    (h : ∀ x, b + x ≠ 0 → p.eval x = 0) : p = 0 := by
  have hp : (X + C b) * p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    rw [eval_mul, eval_add, eval_X, eval_C, add_comm x b]
    by_cases hx : b + x = 0
    · rw [hx, zero_mul]
    · rw [h x hx, mul_zero]
  exact (mul_eq_zero.mp hp).resolve_left (X_add_C_ne_zero b)

/-- The boundary-dependent difference has smaller degree than the number
of nodes. After proving boundary independence, evaluate at the zero-free
boundary separately for each value of the column parameter. -/
theorem interpolate_defect {N : ℕ} (q z : F) (u : Fin N → F)
    (f : F → F → Polynomial F) (hu : Function.Injective u)
    (hdeg : ∀ δ ε, (f δ ε - f 0 0).natDegree < N)
    (hpoly : ∀ i ε, ∃ p : Polynomial F, ∀ δ, (f δ ε).eval (u i) = p.eval δ)
    (hnode : ∀ i δ ε, 1 - z * u i + δ ≠ 0 → (f δ ε).eval (u i) = 0)
    (hfree : ∀ c : F, (f (z * c - 1) ((q * c - z) * (1 - z * c))).eval c = 0) :
    ∀ δ ε, f δ ε = 0 := by
  have nodes : ∀ i δ ε, (f δ ε).eval (u i) = 0 := by
    intro i δ ε
    obtain ⟨p, hp⟩ := hpoly i ε
    have hz : p = 0 := by
      apply remove_exception (1 - z * u i)
      intro x hx
      rw [← hp x, hnode i x ε hx]
    rw [hp δ, hz, eval_zero]
  have independent : ∀ δ ε, f δ ε = f 0 0 := by
    intro δ ε
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hu
    · intro i
      rw [eval_sub, nodes i δ ε, nodes i 0 0, sub_self]
    · rw [Fintype.card_fin]
      exact hdeg δ ε
  intro δ ε
  rw [independent δ ε]
  apply Polynomial.zero_of_eval_zero
  intro c
  have h := hfree c
  rw [independent] at h
  exact h

/-- The same interpolation principle for a list of distinct spectral variables. -/
theorem interpolate_defect_list (q z : F) (xs : List F)
    (f : F → F → Polynomial F) (hu : xs.Nodup)
    (hdeg : ∀ δ ε, (f δ ε - f 0 0).natDegree < xs.length)
    (hpoly : ∀ x ∈ xs, ∀ ε, ∃ p : Polynomial F, ∀ δ, (f δ ε).eval x = p.eval δ)
    (hnode : ∀ x ∈ xs, ∀ δ ε, 1 - z * x + δ ≠ 0 → (f δ ε).eval x = 0)
    (hfree : ∀ c : F, (f (z * c - 1) ((q * c - z) * (1 - z * c))).eval c = 0) :
    ∀ δ ε, f δ ε = 0 :=
  interpolate_defect q z xs.get f (List.nodup_iff_injective_get.mp hu) hdeg
    (fun i => hpoly (xs.get i) (xs.get_mem i))
    (fun i => hnode (xs.get i) (xs.get_mem i)) hfree

/-- The finite-split induction. Moving any chosen node to the head reduces
the defect to a smaller alphabet. The shifted parameters only occur where
their denominator is nonzero. -/
theorem finite_split_induction (q z : F) (P : List F → Prop)
    (f : List F → F → F → Polynomial F)
    (hdist : ∀ {xs}, P xs → xs.Nodup)
    (hpermP : ∀ {xs ys}, P xs → xs.Perm ys → P ys)
    (htail : ∀ {xs x ys}, P xs → xs.Perm (x :: ys) → P ys)
    (hsym : ∀ {xs ys : List F}, xs.Perm ys → ∀ δ ε c,
      (f xs δ ε).eval c = (f ys δ ε).eval c)
    (hbase : ∀ δ ε, f [] δ ε = 0)
    (hdeg : ∀ {xs}, P xs → xs ≠ [] → ∀ δ ε,
      (f xs δ ε - f xs 0 0).natDegree < xs.length)
    (hpoly : ∀ {xs}, P xs → ∀ x ∈ xs, ∀ ε,
      ∃ p : Polynomial F, ∀ δ, (f xs δ ε).eval x = p.eval δ)
    (hnode : ∀ {x xs}, P (x :: xs) → ∀ δ ε, 1 - z * x + δ ≠ 0 →
      (f (x :: xs) δ ε).eval x = (1 - z * x + δ) *
        (f xs ((ε + (q * x - z) * δ) / (1 - z * x + δ)) (q * ε)).eval (q * x))
    (hfree : ∀ {xs}, P xs → ∀ c : F,
      (f xs (z * c - 1) ((q * c - z) * (1 - z * c))).eval c = 0)
    (xs : List F) (hx : P xs) : ∀ δ ε, f xs δ ε = 0 := by
  suffices ∀ n : ℕ, ∀ ys : List F, ys.length = n → P ys → ∀ δ ε, f ys δ ε = 0 from
    this xs.length xs rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hn hy
    by_cases hempty : ys = []
    · subst ys
      exact hbase
    refine interpolate_defect_list q z ys (f ys) (hdist hy) (hdeg hy hempty)
      (hpoly hy) ?_ (hfree hy)
    intro x hmem δ ε hd
    obtain ⟨s, t, heq⟩ := List.append_of_mem hmem
    have perm : ys.Perm (x :: (s ++ t)) := heq ▸ List.perm_middle
    have hlt : (s ++ t).length < n := by
      rw [← hn, perm.length_eq, List.length_cons]
      exact Nat.lt_succ_self _
    have small := ih _ hlt (s ++ t) rfl (htail hy perm)
    rw [hsym perm, hnode (hpermP hy perm) δ ε hd, small, eval_zero, mul_zero]

end LW
