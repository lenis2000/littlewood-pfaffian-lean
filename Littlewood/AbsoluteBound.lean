module

public import Littlewood.Absolute

@[expose] public section
namespace LW
open Littlewood (sumOver splits prod)
variable {F : Type} [NormedField F]

namespace Mass
variable {I J : Type}

theorem sumBound (xs : List I) (P : J → Prop) (f : J → I → ℝ)
    (bound : ∀ x ∈ xs, ∃ b : ℝ, ∀ j, P j → f j x ≤ b) :
    ∃ b : ℝ, ∀ j, P j → sumOver (f j) xs ≤ b := by
  induction xs with
  | nil => exact ⟨0, fun _ _ => le_rfl⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := bound x List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    exact ⟨a+b, fun j hj => add_le_add (ha j hj) (hb j hj)⟩

theorem prod_le (c : F) (xs : List F) (h : ∀ u ∈ xs, ‖phi c u‖ ≤ 1) :
    ‖prod (phi c) xs‖ ≤ 1 := by
  induction xs with
  | nil => simp [prod]
  | cons u xs ih =>
    rw [prod, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))).trans (h u List.mem_cons_self)

theorem prod_contraction (c : F) (xs : List F) (r : ℝ) (hr : r ≤ 1)
    (h : ∀ u ∈ xs, ‖phi c u‖ ≤ r) (ne : xs ≠ []) :
    ‖prod (phi c) xs‖ ≤ r := by
  cases xs with
  | nil => exact (ne rfl).elim
  | cons u xs =>
    rw [prod, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (prod_le c xs (fun v hv => (h v (List.mem_cons_of_mem _ hv)).trans hr))).trans
      (h u List.mem_cons_self)

theorem cross_empty (q : F) (xs : List F) : crossMass q ([], xs) = 1 := by
  have h : prod (fun i => prod (K q i) []) xs = 1 := by
    induction xs <;> simp_all [prod]
  simp only [crossMass, h, norm_one]

def term (q : F) (c : Column F) (cs : List (Column F)) (p : List F × List F) : ℝ :=
  colMass q c p.1 * ‖prod (phi c.1) p.2‖ * crossMass q p * absMass q cs p.2

def Tail (C : Column F → Prop) (cs : List (Column F)) : Prop := ∀ c ∈ cs, C c

theorem separate (q : F) (c : Column F) (cs : List (Column F)) (xs : List F)
    (h0 : c.2 0 = 1) :
    absMass q (c :: cs) xs ≤ ‖prod (phi c.1) xs‖ * absMass q cs xs +
    sumOver (fun p : List F × List F => if p.1.length = 0 then 0 else term q c cs p)
      (splits xs) := by
  have he := emptyBlock xs (fun ys => ‖prod (phi c.1) ys‖ * absMass q cs ys)
  rw [← he, ← plus]
  refine (absMass_cons _ _ _ _).trans (le_of_eq (sumCongr _ ?_))
  rintro ⟨s,t⟩ _
  cases s with
  | nil => simp [colMass, prod, h0, cross_empty]
  | cons => simp [term]

end Mass
open Mass

/-- A family of columns contracts all listed variables by a common rate.
The normalized column coefficient only needs a bound on each sublist. -/
theorem absMass_tail (q : F) (xs : List F) (C : Column F → Prop)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h0 : ∀ c, C c → c.2 0 = 1)
    (hc : ∀ c, C c → ∀ u ∈ xs, ‖phi c.1 u‖ ≤ r)
    (hb : ∀ ys : List F, ys.Sublist xs → ∃ M : ℝ, ∀ c, C c → colMass q c ys ≤ M) :
    ∃ B : ℝ, ∀ cs, Tail C cs → absMass q cs xs ≤ B := by
  suffices ∀ n : ℕ, ∀ ys : List F, ys.Sublist xs → ys.length = n →
      ∃ B : ℝ, ∀ cs, Tail C cs → absMass q cs ys ≤ B from this _ xs (.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys sub hn
    by_cases ne : ys = []
    · subst ys
      refine ⟨absMass q [] [], ?_⟩
      intro cs h
      induction cs with
      | nil => exact le_rfl
      | cons c cs ind =>
        have e := separate q c cs [] (h0 c (h c List.mem_cons_self))
        simp only [prod, norm_one, one_mul, splits, sumOver, List.length_nil, ite_true,
          add_zero] at e
        exact e.trans (ind (fun a ha => h a (List.mem_cons_of_mem c ha)))
    let J := Column F × List (Column F)
    let admiss : J → Prop := fun j => C j.1 ∧ Tail C j.2
    let rem : J → List F × List F → ℝ := fun j p =>
      if p.1.length = 0 then 0 else term q j.1 j.2 p
    have major : ∃ b : ℝ, ∀ j, admiss j → sumOver (rem j) (splits ys) ≤ b := by
      apply sumBound
      intro p hp
      obtain ⟨size, hs, ht⟩ := info _ _ hp
      by_cases e : p.1.length = 0
      · exact ⟨0, fun _ _ => by simp only [rem, ite_eq_left e, le_refl]⟩
      obtain ⟨M, hM⟩ := hb _ (hs.trans sub)
      obtain ⟨D, hD⟩ := ih p.2.length (by omega) _ (ht.trans sub) rfl
      refine ⟨M * crossMass q p * D, ?_⟩
      rintro ⟨c,cs⟩ ⟨h, hcs⟩
      simp only [rem, ite_eq_right e, term]
      have ha : 0 ≤ colMass q c p.1 := norm_nonneg _
      have hk : 0 ≤ crossMass q p := norm_nonneg _
      have hprod := prod_le c.1 p.2 (fun u hu => (hc c h u ((ht.trans sub).subset hu)).trans hr1.le)
      have hcol := (mul_le_of_le_one_right ha hprod).trans (hM c h)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcol hk) (hD cs hcs)
        (absMass_nonneg _ _ _) (mul_nonneg (ha.trans (hM c h)) hk)
    obtain ⟨b, hb'⟩ := major
    let B := max (absMass q [] ys) (b / (1-r))
    have ble : b ≤ B * (1-r) := (div_le_iff₀ (sub_pos.mpr hr1)).mp (le_max_right _ _)
    refine ⟨B, ?_⟩
    intro cs h
    induction cs with
    | nil => exact le_max_left _ _
    | cons c cs ind =>
      have h₁ := h c List.mem_cons_self
      have h₂ : Tail C cs := fun a ha => h a (List.mem_cons_of_mem c ha)
      have hprod := prod_contraction c.1 ys r hr1.le (fun u hu => hc c h₁ u (sub.subset hu)) ne
      refine (separate q c cs ys (h0 c h₁)).trans ?_
      refine (add_le_add (mul_le_mul hprod (ind h₂) (absMass_nonneg _ _ _) hr)
        ((hb' (c,cs) ⟨h₁,h₂⟩).trans ble)).trans ?_
      exact le_of_eq (by ring)

theorem absMass_prefix (q : F) (xs : List F) (C : Column F → Prop)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (h0 : ∀ c, C c → c.2 0 = 1)
    (hc : ∀ c, C c → ∀ u ∈ xs, ‖phi c.1 u‖ ≤ r)
    (hb : ∀ ys : List F, ys.Sublist xs → ∃ M : ℝ, ∀ c, C c → colMass q c ys ≤ M)
    (pre : List (Column F)) :
    ∃ B : ℝ, ∀ cs, Tail C cs → absMass q (pre ++ cs) xs ≤ B := by
  induction pre generalizing xs with
  | nil => exact absMass_tail q xs C r hr hr1 h0 hc hb
  | cons c pre ih =>
    let f := fun cs p => term q c (pre ++ cs) p
    have h : ∃ B, ∀ cs, Tail C cs → sumOver (f cs) (splits xs) ≤ B := by
      apply sumBound
      intro p hp
      have ht := (info _ _ hp).2.2
      obtain ⟨D,hD⟩ := ih p.2 (fun a ha u hu => hc a ha u (ht.subset hu))
        (fun ys sub => hb _ (sub.trans ht))
      refine ⟨colMass q c p.1 * ‖prod (phi c.1) p.2‖ * crossMass q p * D, ?_⟩
      intro cs hcs
      exact mul_le_mul_of_nonneg_left (hD cs hcs)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
    obtain ⟨B,hB⟩ := h
    exact ⟨B, fun cs hcs => (absMass_cons q c (pre ++ cs) xs).trans (hB cs hcs)⟩

end LW
