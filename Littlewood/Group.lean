module

public import Littlewood.Bridge
public import Littlewood.Symmetry
public import Littlewood.LocalShuffle

@[expose] public section
/-! The shuffle group of normalized symmetric series over a commutative ring. -/
namespace LW
open Littlewood (Series sh unitS twist shift Agree)
variable {X R : Type} [CommRing R]

theorem unit_perm {xs ys : List X} (h : xs.Perm ys) :
    (unitS xs : R) = unitS ys := by
  have hl := h.length_eq
  cases xs <;> cases ys <;> simp_all [unitS]

/-- Changing a coefficient leaves all smaller degrees unchanged, and
the top coefficient enters with multiplier one. -/
private theorem leading (K : X → X → R) (f g h : Series X R)
    (hn : h [] = 1) (xs : List X)
    (ha : ∀ ys : List X, ys.length < xs.length → f ys = g ys) :
    sh K f h xs - sh K g h xs = f xs - g xs := by
  induction xs generalizing f g h with
  | nil => simp [sh, hn]
  | cons x xs ih =>
    have small : Agree xs f g := fun ys sub => ha ys (Nat.lt_succ_of_le sub.length_le)
    have same := ((small.twist (K x)).sh (Agree.refl xs (shift x h)) K).atList
    rw [sh, sh, same, add_sub_add_right_eq_sub]
    exact ih (shift x f) (shift x g) (twist (fun y => K y x) h)
      (by simp [twist, Littlewood.prod, hn])
      (fun ys hy => ha (x :: ys) (Nat.succ_lt_succ hy))

def approxInv (K : X → X → R) (f : Series X R) : ℕ → Series X R
  | 0 => unitS
  | n+1 => fun xs => unitS xs + (approxInv K f n xs - sh K (approxInv K f n) f xs)

private theorem approx_solves (K : X → X → R) (f : Series X R) (hf : f [] = 1)
    (n : ℕ) (xs : List X) (hl : xs.length ≤ n) :
    sh K (approxInv K f n) f xs = unitS xs := by
  induction n generalizing xs with
  | zero =>
    have hx := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst xs
    simp [approxInv, sh, hf]
  | succ n ih =>
    have same : ∀ ys : List X, ys.length < xs.length →
        approxInv K f (n+1) ys = approxInv K f n ys := by
      intro ys h
      simp only [approxInv, ih ys (by omega), add_sub_cancel]
    have eq := leading K _ _ f hf xs same
    rw [sub_eq_iff_eq_add.mp eq]
    simp only [approxInv]
    rw [← add_sub_assoc, sub_right_comm, add_sub_cancel_right, sub_add_cancel]

def shInv (K : X → X → R) (f : Series X R) : Series X R :=
  fun xs => approxInv K f xs.length xs

theorem shInv_mul (K : X → X → R) (f : Series X R) (hf : f [] = 1) :
    sh K (shInv K f) f = unitS := by
  funext xs
  have same : Agree xs (shInv K f) (approxInv K f xs.length) := by
    intro ys h
    unfold shInv
    generalize hn : xs.length = n
    have hl := h.length_le.trans_eq hn
    clear hn
    induction n, hl using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      simp only [approxInv, approx_solves K f hf n ys le, add_sub_cancel, ih]
  rw [(same.sh (Agree.refl xs f) K).atList, approx_solves K f hf _ _ (Nat.le_refl _)]

theorem mul_shInv (K : X → X → R) (f : Series X R) (hf : f [] = 1) :
    sh K f (shInv K f) = unitS := by
  apply Littlewood.sh_cancel K _ _ f hf
  rw [Littlewood.sh_assoc, shInv_mul K f hf, Littlewood.sh_one, Littlewood.one_sh]

theorem shInv_perm (K : X → X → R) (f : Series X R)
    (hf : ∀ {xs ys : List X}, xs.Perm ys → f xs = f ys)
    {xs ys : List X} (p : xs.Perm ys) : shInv K f xs = shInv K f ys := by
  unfold shInv
  rw [p.length_eq]
  suffices ∀ n, ∀ {as bs : List X}, as.Perm bs →
      approxInv K f n as = approxInv K f n bs from this _ p
  intro n
  induction n with
  | zero => exact fun h => unit_perm h
  | succ n ih =>
    intro as bs h
    simp only [approxInv, unit_perm h, ih h, Littlewood.sh_perm K (approxInv K f n) f ih hf h]

structure ShuffleGroup (K : X → X → R) where
  val : Series X R
  normalized : val [] = 1
  symmetric : ∀ {xs ys : List X}, xs.Perm ys → val xs = val ys

namespace ShuffleGroup
variable {K : X → X → R}

theorem ext {f g : ShuffleGroup K} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

instance : Mul (ShuffleGroup K) where
  mul f g := ⟨sh K f.val g.val, by simp [sh, f.normalized, g.normalized],
    Littlewood.sh_perm K _ _ f.symmetric g.symmetric⟩

instance : One (ShuffleGroup K) where
  one := ⟨unitS, rfl, unit_perm⟩

instance : Inv (ShuffleGroup K) where
  inv f := ⟨shInv K f.val, rfl, shInv_perm K _ f.symmetric⟩

instance : Group (ShuffleGroup K) where
  mul_assoc f g h := ext (Littlewood.sh_assoc K f.val g.val h.val)
  mul_one f := ext (Littlewood.sh_one K f.val)
  one_mul f := ext (Littlewood.one_sh K f.val)
  inv_mul_cancel f := ext (shInv_mul K f.val f.normalized)

end ShuffleGroup
end LW
