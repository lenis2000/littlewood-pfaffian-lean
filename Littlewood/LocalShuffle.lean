module

public import Littlewood.Shuffle

@[expose] public section
namespace Littlewood

variable {X R : Type}

/-- Agreement on the specified alphabet and all of its ordered subalphabets. -/
def Agree (xs : List X) (f g : Series X R) : Prop :=
  ∀ ys : List X, ys.Sublist xs → f ys = g ys

namespace Agree

variable {xs ys : List X} {f g h k : Series X R}

theorem refl (xs : List X) (f : Series X R) : Agree xs f f :=
  fun _ _ => rfl

theorem symm (a : Agree xs f g) : Agree xs g f :=
  fun zs sub => (a zs sub).symm

theorem trans (a : Agree xs f g) (b : Agree xs g h) : Agree xs f h :=
  fun zs sub => (a zs sub).trans (b zs sub)

theorem mono (a : Agree xs f g) (sub : ys.Sublist xs) : Agree ys f g :=
  fun zs hsub => a zs (hsub.trans sub)

theorem atList (a : Agree xs f g) : f xs = g xs :=
  a xs (.refl _)

theorem tail {x : X} (a : Agree (x :: xs) f g) : Agree xs f g :=
  a.mono (List.sublist_cons_self x xs)

theorem shift {x : X} (a : Agree (x :: xs) f g) :
    Agree xs (Littlewood.shift x f) (Littlewood.shift x g) :=
  fun zs sub => a (x :: zs) (sub.cons_cons x)

variable [Scalar R]

theorem twist (a : Agree xs f g) (p : X → R) :
    Agree xs (Littlewood.twist p f) (Littlewood.twist p g) :=
  fun zs sub => congrArg (fun r => prod p zs * r) (a zs sub)

theorem sh (a : Agree xs f g) (b : Agree xs h k) (K : X → X → R) :
    Agree xs (Littlewood.sh K f h) (Littlewood.sh K g k) := by
  intro zs sub
  have af := a.mono sub
  have bh := b.mono sub
  clear a b sub
  induction zs generalizing f g h k with
  | nil => rw [Littlewood.sh, Littlewood.sh, af.atList, bh.atList]
  | cons z zs ih =>
    rw [Littlewood.sh, Littlewood.sh]
    rw [ih af.shift (bh.tail.twist (fun y => K y z)), ih (af.tail.twist (K z)) bh.shift]

end Agree

variable [Scalar R]

/-- First cancel on the tail. The summands assigning the head to h then
agree, leaving cancellation on the tail for the shifted first factors. -/
theorem sh_cancel_local (K : X → X → R) (f g h : Series X R) (hn : h [] = 1)
    {xs : List X} (he : Agree xs (sh K f h) (sh K g h)) : Agree xs f g := by
  induction xs generalizing f g h with
  | nil =>
    intro ys sub
    simpa only [List.eq_nil_of_sublist_nil sub, sh, hn, Scalar.mul_one] using he.atList
  | cons x xs ih =>
    have lower := ih f g h hn he.tail
    have other := ((lower.twist (K x)).sh (Agree.refl xs (shift x h)) K)
    have leading : Agree xs
        (sh K (shift x f) (twist (fun y => K y x) h))
        (sh K (shift x g) (twist (fun y => K y x) h)) := by
      intro ys sub
      have e := he (x :: ys) (sub.cons_cons x)
      rw [sh, sh, other ys sub] at e
      exact Scalar.add_cancel e
    have shifted := ih _ _ _ (by simp [twist, prod, hn]) leading
    intro ys sub
    cases sub with
    | cons _ sub => exact lower _ sub
    | cons_cons _ sub => exact shifted _ sub

end Littlewood
