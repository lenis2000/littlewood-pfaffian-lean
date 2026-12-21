module

public import Littlewood.Geometric
public import Littlewood.Spin

@[expose] public section
/-! Absolute mass of weighted spin functions on finite alphabets. -/
namespace LW
open Littlewood (sumOver splits prod twist)
variable {F : Type} [NormedField F]

def absMass (q : F) (cs : List (Column F)) (xs : List F) : ℝ :=
  sumOver (fun ms => ‖pathWeight cs ms * pathF q (cs.map Prod.fst) ms xs‖)
    (compositions cs.length xs.length)

namespace Mass
variable {I J : Type}

theorem mono {f g : I → ℝ} (xs : List I) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumOver f xs ≤ sumOver g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem nonneg {f : I → ℝ} (xs : List I) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumOver f xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_nonneg (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumCongr {f g : I → ℝ} (xs : List I) (h : ∀ x ∈ xs, f x = g x) :
    sumOver f xs = sumOver g xs :=
  le_antisymm (mono xs (fun x hx => (h x hx).le)) (mono xs (fun x hx => (h x hx).ge))

theorem append (f : I → ℝ) (xs ys : List I) :
    sumOver f (xs ++ ys) = sumOver f xs + sumOver f ys := by
  induction xs <;> simp_all [sumOver, add_assoc]

theorem smap (f : J → ℝ) (g : I → J) (xs : List I) :
    sumOver f (xs.map g) = sumOver (fun i => f (g i)) xs := by
  induction xs <;> simp_all [sumOver]

theorem flat (f : J → ℝ) (g : I → List J) (xs : List I) :
    sumOver f (xs.flatMap g) = sumOver (fun i => sumOver f (g i)) xs := by
  induction xs <;> simp_all [sumOver, append]

theorem scale (a : F) (f : I → F) (xs : List I) :
    a * sumOver f xs = sumOver (fun i => a * f i) xs := by
  induction xs <;> simp_all [sumOver, mul_add]

theorem plus (f g : I → ℝ) (xs : List I) :
    sumOver (fun i => f i + g i) xs = sumOver f xs + sumOver g xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => rw [sumOver, sumOver, sumOver, ih, add_add_add_comm]

theorem zeros (xs : List I) : sumOver (fun _ => (0 : ℝ)) xs = 0 := by
  induction xs <;> simp_all [sumOver]

theorem swap (f : I → J → ℝ) (xs : List I) (ys : List J) :
    sumOver (fun i => sumOver (f i) ys) xs =
      sumOver (fun j => sumOver (fun i => f i j) xs) ys := by
  induction xs with
  | nil => simp only [sumOver, zeros]
  | cons x xs ih => simp only [sumOver, plus, ih]

theorem pick (s n : ℕ) (f : ℕ → ℝ) :
    sumOver (fun m => if s = m then f m else 0) (List.range n) =
      if s < n then f s else 0 := by
  induction n with
  | zero => simp [sumOver]
  | succ n ih =>
    rw [List.range_succ, append, ih, sumOver, sumOver, add_zero]
    split_ifs <;> first | omega | simp_all

theorem normSum (f : I → F) (xs : List I) :
    ‖sumOver f xs‖ ≤ sumOver (fun x => ‖f x‖) xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem info (xs : List I) (p : List I × List I) (hp : p ∈ splits xs) :
    p.1.length + p.2.length = xs.length ∧ p.1.Sublist xs ∧ p.2.Sublist xs := by
  induction xs generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons x xs ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · obtain ⟨e,a,b⟩ := ih p hp
      exact ⟨by simp; omega, a.cons_cons x, b.cons x⟩
    · obtain ⟨e,a,b⟩ := ih p hp
      exact ⟨by simp; omega, a.cons x, b.cons_cons x⟩

theorem emptyBlock (xs : List I) (f : List I → ℝ) :
    sumOver (fun p : List I × List I => if p.1.length = 0 then f p.2 else 0)
      (splits xs) = f xs := by
  induction xs generalizing f with
  | nil => simp [splits, sumOver]
  | cons x xs ih =>
    rw [splits, append, smap, smap]
    simp only [List.length_cons, Nat.succ_ne_zero, ite_false, zeros, zero_add]
    exact ih (fun ys => f (x :: ys))

end Mass

def colMass (q : F) (c : Column F) (xs : List F) : ℝ :=
  ‖poch q q xs.length * c.2 xs.length * prod (fun u => (1-c.1*u)⁻¹) xs‖

def crossMass (q : F) (p : List F × List F) : ℝ :=
  ‖prod (fun i => prod (K q i) p.1) p.2‖

theorem absMass_nonneg (q : F) (cs : List (Column F)) (xs : List F) :
    0 ≤ absMass q cs xs := Mass.nonneg _ (fun _ _ => norm_nonneg _)

theorem absMass_cons (q : F) (c : Column F) (cs : List (Column F)) (xs : List F) :
    absMass q (c :: cs) xs ≤
      sumOver (fun p : List F × List F =>
        colMass q c p.1 * ‖prod (phi c.1) p.2‖ * crossMass q p * absMass q cs p.2) (splits xs) := by
  unfold absMass
  rw [List.length_cons, compositions, Mass.flat]
  simp only [Mass.smap, pathWeight, List.map_cons, pathF, Littlewood.sh_subsets, Mass.scale]
  refine le_trans (b := sumOver (fun m => sumOver (fun ms =>
      sumOver (fun p : List F × List F =>
        if p.1.length = m then
          colMass q c p.1 * ‖prod (phi c.1) p.2‖ * crossMass q p *
            ‖pathWeight cs ms * pathF q (cs.map Prod.fst) ms p.2‖ else 0)
        (splits xs)) (compositions cs.length (xs.length - m))) (List.range (xs.length+1))) ?_ ?_
  · apply Mass.mono
    intro m _
    apply Mass.mono
    intro ms _
    refine (Mass.normSum _ _).trans ?_
    apply Mass.mono
    intro p _
    by_cases h : p.1.length = m
    · subst m
      simp only [ite_true, colMass, crossMass, twist, norm_mul]
      unfold K phi
      exact le_of_eq (by ac_rfl)
    · simp [h]
  · conv_lhs =>
      arg 1
      ext m
      rw [Mass.swap]
    rw [Mass.swap]
    apply Mass.mono
    intro p hp
    have e := (Mass.info xs p hp).1
    have sz : xs.length - p.1.length = p.2.length := by omega
    apply le_of_eq
    rw [← Mass.scale]
    conv_lhs =>
      arg 1
      ext m
      rw [show ∀ (b : Prop) [Decidable b] (l : List (List ℕ)) (f : List ℕ → ℝ),
          sumOver (fun i => if b then f i else 0) l = if b then sumOver f l else 0 by
            intro b _ l f; by_cases h : b <;> simp [h, Mass.zeros]]
    rw [Mass.pick, ite_eq_left (by omega), sz, Mass.scale]

end LW
