module

public import Littlewood.UniformBound

@[expose] public section
namespace LW.Family
open Littlewood (prod splits sumOver)
open Filter Topology
variable {F : Type} [NormedField F] {I J : Type} {ι : Type*} {l : Filter ι}

def Bound (l : Filter ι) (P : ι → J → Prop) (f : ι → J → ℝ) : Prop :=
  ∃ b : ℝ, ∀ᶠ t in l, ∀ j, P t j → f t j ≤ b

theorem sumBound (xs : List I) (P : ι → J → Prop) (f : ι → J → I → ℝ)
    (h : ∀ x ∈ xs, Bound l P (fun t j => f t j x)) :
    Bound l P (fun t j => sumOver (f t j) xs) := by
  induction xs with
  | nil => exact ⟨0, Eventually.of_forall (fun _ _ _ => le_rfl)⟩
  | cons x xs ih =>
    obtain ⟨A,a⟩ := h x List.mem_cons_self
    obtain ⟨B,b⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨A+B, ?_⟩
    filter_upwards [a,b] with t h₁ h₂ j hj
    exact add_le_add (h₁ j hj) (h₂ j hj)

def mapped (u : I → F) (p : List I × List I) : List F × List F :=
  (p.1.map u, p.2.map u)

omit [NormedField F] in
theorem splits_map (u : I → F) (xs : List I) :
    splits (xs.map u) = (splits xs).map (mapped u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, splits, ih, splits, List.map_append]
    simp [List.map_map, Function.comp_def, mapped]

def term (a : ℝ) (q : F) (c : Column F) (cs : List (Column F)) (p : List F × List F) :=
  colMass q c p.1 * (a ^ p.2.length * ‖prod (phi c.1) p.2‖) * crossMass q p *
    weightedMass a q cs p.2

theorem separate (a : ℝ) (ha : 0 ≤ a) (q : F) (c : Column F) (cs : List (Column F))
    (xs : List F) (h0 : c.2 0 = 1) :
    weightedMass a q (c :: cs) xs ≤
    (a ^ xs.length * ‖prod (phi c.1) xs‖) * weightedMass a q cs xs +
    sumOver (fun p : List F × List F => if p.1.length = 0 then 0 else term a q c cs p)
      (splits xs) := by
  have he := Mass.emptyBlock xs (fun ys =>
    (a ^ ys.length * ‖prod (phi c.1) ys‖) * weightedMass a q cs ys)
  rw [← he, ← Mass.plus]
  refine (weightedMass_cons _ ha _ _ _ _).trans (le_of_eq (Mass.sumCongr _ ?_))
  rintro ⟨s,t⟩ _
  cases s with
  | nil => simp [colMass, prod, h0, Mass.cross_empty]
  | cons => simp [term]

theorem contraction (a r : ℝ) (ha : 0 ≤ a) (hr : a*r < 1) (c : F) (xs : List F)
    (h : ∀ u ∈ xs, ‖phi c u‖ ≤ r) :
    a^xs.length * ‖prod (phi c) xs‖ ≤ (if xs.length = 0 then 1 else a*r) := by
  induction xs with
  | nil => simp [prod]
  | cons u xs ih =>
    have sub := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have e : a^xs.length * ‖prod (phi c) xs‖ ≤ 1 :=
      sub.trans (by split <;> first | exact le_rfl | exact hr.le)
    rw [ite_eq_right (by simp), List.length_cons, pow_succ', prod, norm_mul, mul_mul_mul_comm]
    exact (mul_le_of_le_one_right (mul_nonneg ha (norm_nonneg _)) e).trans
      (mul_le_mul_of_nonneg_left (h _ List.mem_cons_self) ha)

theorem empty (a : ℝ) (q : F) (xs : List F) : weightedMass a q [] xs ≤ 1 := by
  cases xs <;> simp [weightedMass, compositions, sumOver, partSize, pathWeight, pathF,
    Littlewood.unitS]

theorem tail (l : Filter ι) (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (har : a*r < 1)
    (q : ι → F) (u : ι → I → F) (xs : List I) (C : ι → Column F → Prop)
    (h0 : ∀ t c, C t c → c.2 0 = 1)
    (hc : ∀ t c, C t c → ∀ j, ‖phi c.1 (u t j)‖ ≤ r)
    (hb : ∀ ys : List I, ys.Sublist xs → Bound l C (fun t c => colMass (q t) c (ys.map (u t))))
    (hx : ∀ p, ∃ M : ℝ, ∀ᶠ t in l, crossMass (q t) (mapped (u t) p) ≤ M) :
    Bound l (fun t => Mass.Tail (C t)) (fun t cs => weightedMass a (q t) cs (xs.map (u t))) := by
  suffices ∀ n : ℕ, ∀ ys : List I, ys.Sublist xs → ys.length = n →
      Bound l (fun t => Mass.Tail (C t)) (fun t cs => weightedMass a (q t) cs (ys.map (u t))) from
    this _ xs (.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys sub hn
    by_cases ne : ys = []
    · subst ys
      refine ⟨1, Eventually.of_forall ?_⟩
      intro t cs h
      induction cs with
      | nil => exact empty _ _ _
      | cons c cs ind =>
        have e := separate a ha (q t) c cs [] (h0 t c (h c List.mem_cons_self))
        simp only [prod, norm_one, one_mul, splits, sumOver, List.length_nil, ite_true,
          add_zero, pow_zero] at e
        exact e.trans (ind (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    let admiss := fun t (j : Column F × List (Column F)) => C t j.1 ∧ Mass.Tail (C t) j.2
    let rem := fun t (j : Column F × List (Column F)) (p : List I × List I) =>
      if p.1.length = 0 then 0 else term a (q t) j.1 j.2 (mapped (u t) p)
    have major : Bound l admiss (fun t j => sumOver (rem t j) (splits ys)) := by
      apply sumBound
      intro p hp
      obtain ⟨size, hs, ht⟩ := Mass.info _ _ hp
      by_cases e : p.1.length = 0
      · exact ⟨0, Eventually.of_forall (by simp only [rem, ite_eq_left e, le_refl, implies_true])⟩
      obtain ⟨M,hM⟩ := hb _ (hs.trans sub)
      obtain ⟨D,hD⟩ := ih p.2.length (by omega) _ (ht.trans sub) rfl
      obtain ⟨E,hE⟩ := hx p
      refine ⟨M * E * D, ?_⟩
      filter_upwards [hM,hD,hE] with t m d k j hj
      rcases j with ⟨c,cs⟩
      obtain ⟨h,hcs⟩ := hj
      simp only [rem, ite_eq_right e, term]
      have hcol := m c h
      have hprod := contraction a r ha har c.1 (p.2.map (u t)) (by
        intro v hv
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
        exact hc t c h j)
      have h₁ := (mul_le_of_le_one_right (show 0 ≤ colMass (q t) c (p.1.map (u t)) from norm_nonneg _)
        (hprod.trans (by split <;> first | exact le_rfl | exact har.le))).trans hcol
      have m₀ := (show 0 ≤ colMass (q t) c (p.1.map (u t)) from norm_nonneg _).trans hcol
      have k₀ : 0 ≤ crossMass (q t) (mapped (u t) p) := norm_nonneg _
      exact mul_le_mul (mul_le_mul h₁ k k₀ m₀) (d cs hcs)
        (weightedMass_nonneg _ ha _ _ _) (mul_nonneg m₀ (k₀.trans k))
    obtain ⟨b,hb'⟩ := major
    let B := max 1 (b / (1-a*r))
    have ble : b ≤ B * (1-a*r) := (div_le_iff₀ (sub_pos.mpr har)).mp (le_max_right _ _)
    refine ⟨B, ?_⟩
    filter_upwards [hb'] with t hb' cs h
    induction cs with
    | nil => exact (empty _ _ _).trans (le_max_left _ _)
    | cons c cs ind =>
      have h₁ := h c List.mem_cons_self
      have h₂ : Mass.Tail (C t) cs := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hprod := contraction a r ha har c.1 (ys.map (u t)) (by
        intro v hv
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
        exact hc t c h₁ j)
      rw [ite_eq_right (by simpa using ne)] at hprod
      refine (separate a ha (q t) c cs _ (h0 t c h₁)).trans ?_
      rw [splits_map, Mass.smap]
      simp only [mapped, List.length_map] at hprod ⊢
      refine (add_le_add (mul_le_mul hprod (ind h₂) (weightedMass_nonneg _ ha _ _ _)
        (mul_nonneg ha hr)) ((hb' (c,cs) ⟨h₁,h₂⟩).trans ble)).trans ?_
      exact le_of_eq (by ring)

theorem prepend (l : Filter ι) (a : ℝ) (ha : 0 ≤ a) (q : ι → F) (u : ι → I → F) (xs : List I)
    (c : ι → Column F) (cs : ι → ℕ → List (Column F))
    (hc : ∀ ys : List I, ys.Sublist xs → ∃ M : ℝ, ∀ᶠ t in l, colMass (q t) (c t) (ys.map (u t)) ≤ M)
    (hp : ∀ ys : List I, ∃ M : ℝ, ∀ᶠ t in l, ‖prod (phi (c t).1) (ys.map (u t))‖ ≤ M)
    (hx : ∀ p, ∃ M : ℝ, ∀ᶠ t in l, crossMass (q t) (mapped (u t) p) ≤ M)
    (hs : ∀ ys : List I, ys.Sublist xs → ∃ M : ℝ, ∀ᶠ t in l, ∀ n,
       weightedMass a (q t) (cs t n) (ys.map (u t)) ≤ M) :
    ∃ M : ℝ, ∀ᶠ t in l, ∀ n, weightedMass a (q t) (c t :: cs t n) (xs.map (u t)) ≤ M := by
  let f := fun t n p => term a (q t) (c t) (cs t n) (mapped (u t) p)
  have b : Bound l (fun _ _ => True) (fun t n => sumOver (f t n) (splits xs)) := by
    apply sumBound
    intro p h
    obtain ⟨_,hs₁,hs₂⟩ := Mass.info _ _ h
    obtain ⟨A,hA⟩ := hc p.1 hs₁
    obtain ⟨B,hB⟩ := hp p.2
    obtain ⟨C,hC⟩ := hx p
    obtain ⟨D,hD⟩ := hs p.2 hs₂
    refine ⟨A * (a^p.2.length * B) * C * D, ?_⟩
    filter_upwards [hA,hB,hC,hD] with t e₁ e₂ e₃ e₄ n _
    have hp' : 0 ≤ a^p.2.length := pow_nonneg ha _
    have h₁ := (show 0 ≤ colMass (q t) (c t) (p.1.map (u t)) from norm_nonneg _).trans e₁
    have h₂ := (norm_nonneg _).trans e₂
    have h₃ := (show 0 ≤ crossMass (q t) (mapped (u t) p) from norm_nonneg _).trans e₃
    simp only [f, term, mapped, List.length_map]
    exact mul_le_mul (mul_le_mul (mul_le_mul e₁ (mul_le_mul_of_nonneg_left e₂ hp')
      (mul_nonneg hp' (norm_nonneg _)) h₁) e₃ (norm_nonneg _)
      (mul_nonneg h₁ (mul_nonneg hp' h₂))) (e₄ n) (weightedMass_nonneg _ ha _ _ _)
      (mul_nonneg (mul_nonneg h₁ (mul_nonneg hp' h₂)) h₃)
  obtain ⟨M,hM⟩ := b
  refine ⟨M, ?_⟩
  filter_upwards [hM] with t h n
  refine (weightedMass_cons a ha _ _ _ _).trans ?_
  rw [splits_map, Mass.smap]
  exact h n trivial

end LW.Family
