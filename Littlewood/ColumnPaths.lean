module

public import Littlewood.Bridge
public import Littlewood.ExplicitWeights

@[expose] public section
/-! Grouped symmetrizations indexed by the multiplicities of the parts. -/
namespace LW
open Littlewood (prod twist sh unitS chain splits sumOver)
variable {F : Type} [Field F]

abbrev Column (F : Type) := F × (ℕ → F)

/-- All weak compositions of n into k parts, in increasing column order. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k+1, n => (List.range (n+1)).flatMap
      (fun m => (compositions k (n-m)).map (m :: ·))

theorem mem_compositions (ms : List ℕ) (k n : ℕ) :
    ms ∈ compositions k n ↔ ms.length = k ∧ ms.sum = n := by
  induction k generalizing ms n with
  | zero => cases ms <;> cases n <;> simp [compositions]
  | succ k ih =>
    cases ms with
    | nil => simp [compositions]
    | cons m ms =>
      simp [compositions, ih]
      omega

theorem compositions_nodup (k n : ℕ) : (compositions k n).Nodup := by
  induction k generalizing n with
  | zero => cases n <;> simp [compositions]
  | succ k ih =>
    rw [compositions, List.nodup_flatMap]
    constructor
    · intro m _
      exact (ih _).map (by intro a b h; exact (List.cons.inj h).2)
    · apply List.nodup_range.imp
      intro m l h a ha hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t, _, ht⟩ := List.mem_map.mp hb
      exact h (List.cons.inj ht).1.symm

def pathWeight : List (Column F) → List ℕ → F
  | [], [] => 1
  | c :: cs, m :: ms => c.2 m * pathWeight cs ms
  | _, _ => 0

/-- The grouped spin function for a fixed multiplicity vector. The
indicator selects exactly m variables in the first block of the shuffle.
This definition already includes the within-column q-factorials. -/
def pathF (q : F) : List F → List ℕ → List F → F
  | [], [] => unitS
  | c :: cs, m :: ms =>
      sh (fun u v => (u-q*v)/(u-v))
        (fun ys => if ys.length = m then
          poch q q m * prod (fun u => (1-c*u)⁻¹) ys else 0)
        (twist (fun u => (u-c)/(1-c*u)) (pathF q cs ms))
  | _, _ => fun _ => 0

def paths (q : F) (cs : List (Column F)) (xs : List F) : F :=
  sumOver (fun ms => pathWeight cs ms * pathF q (cs.map Prod.fst) ms xs)
    (compositions cs.length xs.length)

private theorem sum_append {I : Type} (f : I → F) (xs ys : List I) :
    sumOver f (xs ++ ys) = sumOver f xs + sumOver f ys := by
  induction xs <;> simp_all [sumOver, add_assoc]

private theorem sum_map {I J : Type} (f : J → F) (g : I → J) (xs : List I) :
    sumOver f (xs.map g) = sumOver (fun i => f (g i)) xs := by
  induction xs <;> simp_all [sumOver]

private theorem sum_flat {I J : Type} (f : J → F) (g : I → List J) (xs : List I) :
    sumOver f (xs.flatMap g) = sumOver (fun i => sumOver f (g i)) xs := by
  induction xs <;> simp_all [sumOver, sum_append]

private theorem sum_scale {I : Type} (a : F) (f : I → F) (xs : List I) :
    a * sumOver f xs = sumOver (fun i => a * f i) xs := by
  induction xs <;> simp_all [sumOver, mul_add]

private theorem sum_add {I : Type} (f g : I → F) (xs : List I) :
    sumOver (fun i => f i + g i) xs = sumOver f xs + sumOver g xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => rw [sumOver, sumOver, sumOver, ih, add_add_add_comm]

private theorem sum_z {I : Type} (xs : List I) : sumOver (fun _ => (0 : F)) xs = 0 := by
  induction xs <;> simp_all [sumOver]

private theorem sum_swap {I J : Type} (f : I → J → F) (xs : List I) (ys : List J) :
    sumOver (fun i => sumOver (f i) ys) xs =
      sumOver (fun j => sumOver (fun i => f i j) xs) ys := by
  induction xs with
  | nil => simp only [sumOver, sum_z]
  | cons x xs ih => simp only [sumOver, sum_add, ih]

private theorem sum_congr {I : Type} (f g : I → F) (xs : List I) (h : ∀ x ∈ xs, f x = g x) :
    sumOver f xs = sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOver, sumOver, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sum_pick (s n : ℕ) (f : ℕ → F) :
    sumOver (fun m => if s = m then f m else 0) (List.range n) =
      if s < n then f s else 0 := by
  induction n with
  | zero => simp [sumOver]
  | succ n ih =>
    rw [List.range_succ, sum_append, ih, sumOver, sumOver, add_zero]
    split_ifs <;> first | omega | simp_all

private theorem pick_nonzero (s n : ℕ) (g : ℕ → F) (hn : s ≤ n)
    (hz : ∀ m, s ≠ m → g m = 0) : sumOver g (List.range (n+1)) = g s := by
  have pick : g = fun m => if s = m then g m else 0 := by
    funext m
    by_cases h : s = m
    · simp [h]
    · simp only [ite_eq_right h, hz m h]
  conv_lhs => rw [pick, sum_pick, ite_eq_left (show s < n+1 by omega)]

omit [Field F] in
private theorem split_size (xs : List F) (p : List F × List F) (hp : p ∈ splits xs) :
    p.1.length + p.2.length = xs.length := by
  induction xs generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons x xs ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩ <;>
      simp only [List.length_cons] <;> have := ih p hp <;> omega

@[simp] theorem paths_nil (q : F) (xs : List F) : paths q [] xs = unitS xs := by
  cases xs <;> simp [paths, compositions, pathF, pathWeight, sumOver, unitS]

theorem paths_cons (q c : F) (w : ℕ → F) (cs : List (Column F)) (xs : List F) :
    paths q ((c,w)::cs) xs =
      sh (fun u v => (u-q*v)/(u-v))
        (fun ys => poch q q ys.length * w ys.length * prod (fun u => (1-c*u)⁻¹) ys)
        (twist (fun u => (u-c)/(1-c*u)) (paths q cs)) xs := by
  unfold paths
  rw [Littlewood.sh_subsets]
  simp only [List.map_cons, List.length_cons]
  -- Expose the head of each composition before expanding its shuffle.
  conv_lhs =>
    rw [compositions, sum_flat]
    simp only [sum_map, pathWeight, pathF, Littlewood.sh_subsets, sum_scale]
    arg 1
    ext i
    rw [sum_swap]
  rw [sum_swap]
  apply sum_congr
  intro p hp
  have hl := split_size xs p hp
  rw [pick_nonzero p.1.length _ _ (by omega)]
  · simp only [ite_true, show xs.length - p.1.length = p.2.length by omega, twist,
      mul_assoc, sum_scale]
    rw [mul_comm (sumOver _ _)]
    simp only [sum_scale]
    apply sum_congr
    intro ms _
    ring
  · intro m hm
    simp only [ite_eq_right hm, zero_mul, mul_zero, sum_z]

theorem paths_eq_chain (q : F) (cs : List (Column F)) (xs : List F) :
    paths q cs xs =
      chain (fun u v => (u-q*v)/(u-v))
        (fun (c : Column F) u => (u-c.1)/(1-c.1*u))
        (fun c ys => poch q q ys.length * c.2 ys.length * prod (fun u => (1-c.1*u)⁻¹) ys)
        cs unitS xs := by
  induction cs generalizing xs with
  | nil => exact paths_nil q xs
  | cons c cs ih =>
    rcases c with ⟨c,w⟩
    rw [paths_cons, chain, funext ih]

end LW
