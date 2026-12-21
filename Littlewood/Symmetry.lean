module

public import Littlewood.Shuffle

@[expose] public section
namespace Littlewood

variable {X R : Type} [Scalar R]
open Scalar

theorem prod_perm (h : X → R) {xs ys : List X} (perm : xs.Perm ys) :
    prod h xs = prod h ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [prod, prod, ih]
  | swap => exact mul_left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem twist_perm (h : X → R) (f : Series X R)
    (hf : ∀ {xs ys : List X}, xs.Perm ys → f xs = f ys)
    {xs ys : List X} (perm : xs.Perm ys) : twist h f xs = twist h f ys := by
  rw [twist, twist, prod_perm h perm, hf perm]

omit [Scalar R] in
private theorem shift_swap (f : Series X R)
    (hf : ∀ {xs ys : List X}, xs.Perm ys → f xs = f ys) (x y : X) :
    shift y (shift x f) = shift x (shift y f) := by
  funext xs
  exact hf (.swap y x xs)

/-- If x goes to the first block and y to the second, changing the order
of assignment moves the scalar K y x from one factor to the other. -/
private theorem mixed (K : X → X → R) (f g : Series X R) (x y : X) (xs : List X) :
    sh K (twist (K y) (shift x f)) (shift y (twist (fun i => K i x) g)) xs =
      sh K (shift x (twist (K y) f)) (twist (fun i => K i x) (shift y g)) xs := by
  rw [sh_subsets, sh_subsets]
  apply congrArg (fun w => sumOver w (splits xs))
  funext p
  simp only [shift, twist, prod, mul_assoc]
  rw [mul_left_comm (K y x) (prod (K y) p.1), mul_left_comm (K y x) (f (x :: p.1))]

private theorem exchange (a b c d : R) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, ← add_assoc b, add_comm b c, add_assoc c, ← add_assoc]

/-- Symmetry of the ordered shuffle requires no symmetry of the kernel. -/
theorem sh_perm (K : X → X → R) (f g : Series X R)
    (hf : ∀ {xs ys : List X}, xs.Perm ys → f xs = f ys)
    (hg : ∀ {xs ys : List X}, xs.Perm ys → g xs = g ys)
    {xs ys : List X} (perm : xs.Perm ys) : sh K f g xs = sh K f g ys := by
  induction perm generalizing f g with
  | nil => rfl
  | cons x _ ih =>
    rw [sh, sh]
    congr 1
    · exact ih _ _ (fun h => hf (h.cons x)) (twist_perm _ g hg)
    · exact ih _ _ (twist_perm _ f hf) (fun h => hg (h.cons x))
  | swap x y xs =>
    simp only [sh]
    rw [exchange, shift_swap f hf y x, shift_swap g hg y x,
        twist_comm (fun i => K i x) (fun i => K i y) g, twist_comm (K x) (K y) f,
        mixed K f g y x xs, mixed K f g x y xs]
  | trans _ _ ih jh => exact (ih f g hf hg).trans (jh f g hf hg)

end Littlewood
