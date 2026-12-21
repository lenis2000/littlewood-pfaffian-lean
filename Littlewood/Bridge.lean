module

public import Littlewood.Shuffle
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
/-! Scalar and finite product interface between the shuffle and Mathlib. -/
namespace LW

instance ofCommRing (R : Type) [CommRing R] : Littlewood.Scalar R where
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_zero := mul_zero
  mul_add := mul_add
  add_cancel := add_right_cancel

theorem prod_eq {I R : Type} [CommRing R] (b : I → R) (xs : List I) :
    Littlewood.prod b xs = (xs.map b).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Littlewood.prod, List.map_cons, List.prod_cons, ih]

end LW
