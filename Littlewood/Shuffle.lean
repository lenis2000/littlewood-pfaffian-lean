module

public import Std

@[expose] public section
/-! A minimal scalar interface for the shuffle reduction. -/
namespace Littlewood

class Scalar (R : Type) extends Add R, Mul R, Zero R, OfNat R 1 where
  add_assoc (x y z : R) : x + y + z = x + (y + z)
  add_comm (x y : R) : x + y = y + x
  add_zero (x : R) : x + 0 = x
  mul_assoc (x y z : R) : x * y * z = x * (y * z)
  mul_comm (x y : R) : x * y = y * x
  mul_one (x : R) : x * 1 = x
  mul_zero (x : R) : x * 0 = 0
  mul_add (x y z : R) : x * (y + z) = x * y + x * z
  add_cancel {x y z : R} : x + z = y + z → x = y

variable {X R : Type} [Scalar R]
open Scalar
theorem one_mul (x : R) : 1 * x = x := by rw [mul_comm, mul_one]
theorem zero_mul (x : R) : 0 * x = 0 := by rw [mul_comm, mul_zero]
theorem zero_add (x : R) : 0 + x = x := by rw [add_comm, add_zero]
theorem add_mul (x y z : R) : (x+y)*z = x*z + y*z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]
theorem mul_left_comm (x y z : R) : x*(y*z) = y*(x*z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

attribute [simp] one_mul zero_mul zero_add Scalar.mul_one Scalar.mul_zero Scalar.add_zero

abbrev Series (X R : Type) := List X → R
def unitS : Series X R
  | [] => 1
  | _ :: _ => 0

def prod (h : X → R) : List X → R
  | [] => 1
  | x :: xs => h x * prod h xs

def twist (h : X → R) (f : Series X R) : Series X R :=
  fun xs => prod h xs * f xs

def shift (x : X) (f : Series X R) : Series X R := fun xs => f (x :: xs)

/-- Assign the head to the first block or the second block. For each
later variable in the opposite block insert the corresponding kernel. -/
def sh (K : X → X → R) (f g : Series X R) : List X → R
  | [] => f [] * g []
  | x :: xs =>
      sh K (shift x f) (twist (fun y => K y x) g) xs +
      sh K (twist (K x) f) (shift x g) xs

end Littlewood


/-! Bilinearity, multiplicativity of twists and associativity of the shuffle. -/

namespace Littlewood

variable {X R : Type} [Scalar R]
open Scalar

def scale (a : R) (f : Series X R) : Series X R :=
  fun xs => a * f xs

private def plus (f g : Series X R) : Series X R :=
  fun xs => f xs + g xs

private theorem shift_scale (x : X) (a : R) (f : Series X R) :
    shift x (scale a f) = scale a (shift x f) := rfl

private theorem twist_scale (b : X → R) (a : R) (f : Series X R) :
    twist b (scale a f) = scale a (twist b f) := by
  funext xs
  exact mul_left_comm (prod b xs) a (f xs)

private theorem shift_plus (x : X) (f g : Series X R) :
    shift x (plus f g) = plus (shift x f) (shift x g) := rfl

private theorem twist_plus (b : X → R) (f g : Series X R) :
    twist b (plus f g) = plus (twist b f) (twist b g) := by
  funext xs
  exact mul_add (prod b xs) (f xs) (g xs)

theorem sh_scale_left (K : X → X → R) (a : R) (f g : Series X R) (xs : List X) :
    sh K (scale a f) g xs = a * sh K f g xs := by
  induction xs generalizing f g with
  | nil => exact mul_assoc a (f []) (g [])
  | cons x xs ih =>
    simp only [sh, shift_scale, twist_scale, ih, mul_add]

private theorem sh_scale_right (K : X → X → R) (a : R) (f g : Series X R) (xs : List X) :
    sh K f (scale a g) xs = a * sh K f g xs := by
  induction xs generalizing f g with
  | nil => exact mul_left_comm (f []) a (g [])
  | cons x xs ih =>
    simp only [sh, shift_scale, twist_scale, ih, mul_add]

private theorem shift_twisted (x : X) (b : X → R) (f : Series X R) :
    shift x (twist b f) = scale (b x) (twist b (shift x f)) := by
  funext xs
  exact mul_assoc (b x) (prod b xs) (f (x :: xs))

private theorem switch_twists (a b : X → R) (f : Series X R) :
    twist a (twist b f) = twist b (twist a f) := by
  funext xs
  exact mul_left_comm (prod a xs) (prod b xs) (f xs)

/-- A factor per variable can be inserted before or after the shuffle. -/
theorem twist_sh (K : X → X → R) (b : X → R) (f g : Series X R) :
    twist b (sh K f g) = sh K (twist b f) (twist b g) := by
  funext xs
  induction xs generalizing f g with
  | nil => simp [twist, prod, sh]
  | cons x xs ih =>
    change (b x * prod b xs) * sh K f g (x :: xs) = _
    simp only [sh, shift_twisted]
    rw [switch_twists (fun y => K y x) b g, switch_twists (K x) b f,
        sh_scale_left, sh_scale_right, ← ih, ← ih]
    simp only [twist, mul_assoc, mul_add]

private theorem add_exchange (a b c d : R) :
    a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d, ← add_assoc]

private theorem sh_plus_left (K : X → X → R) (f g h : Series X R) (xs : List X) :
    sh K (plus f g) h xs = sh K f h xs + sh K g h xs := by
  induction xs generalizing f g h with
  | nil => exact add_mul (f []) (g []) (h [])
  | cons x xs ih =>
    simp only [sh, shift_plus, twist_plus, ih]
    exact add_exchange _ _ _ _

private theorem sh_plus_right (K : X → X → R) (f g h : Series X R) (xs : List X) :
    sh K f (plus g h) xs = sh K f g xs + sh K f h xs := by
  induction xs generalizing f g h with
  | nil => exact mul_add (f []) (g []) (h [])
  | cons x xs ih =>
    simp only [sh, shift_plus, twist_plus, ih]
    exact add_exchange _ _ _ _

private theorem shift_shuffle (K : X → X → R) (x : X) (f g : Series X R) :
    shift x (sh K f g) =
      plus (sh K (shift x f) (twist (fun y => K y x) g))
           (sh K (twist (K x) f) (shift x g)) := by
  funext xs
  simp only [shift, sh, plus]

/-- Both bracketings assign the head to one of three ordered blocks. -/
theorem sh_assoc (K : X → X → R) (f g h : Series X R) :
    sh K (sh K f g) h = sh K f (sh K g h) := by
  funext xs
  induction xs generalizing f g h with
  | nil => exact mul_assoc (f []) (g []) (h [])
  | cons x xs ih =>
    simp only [sh, shift_shuffle, twist_sh, sh_plus_left, sh_plus_right, ih, add_assoc]

end Littlewood


namespace Littlewood
variable {X R : Type} [Scalar R]

private theorem sh_congr_length (K : X → X → R) (xs : List X)
    (f g h : Series X R)
    (agree : ∀ ys : List X, ys.length ≤ xs.length → f ys = g ys) :
    sh K f h xs = sh K g h xs := by
  induction xs generalizing f g h with
  | nil => simp only [sh, agree [] (Nat.le_refl _)]
  | cons x xs ih =>
    simp only [sh]
    congr 1
    · apply ih
      intro ys le
      exact agree (x :: ys) (Nat.succ_le_succ le)
    · apply ih
      intro ys le
      unfold twist
      rw [agree ys (Nat.le.step le)]

-- In the recursion the second branch uses strictly shorter arguments of f.
private theorem sh_leading (K : X → X → R) (xs : List X)
    (f g h : Series X R) (hn : h [] = 1)
    (agree : ∀ ys : List X, ys.length < xs.length → f ys = g ys)
    (he : sh K f h xs = sh K g h xs) : f xs = g xs := by
  induction xs generalizing f g h with
  | nil => simpa only [sh, hn, Scalar.mul_one] using he
  | cons x xs ih =>
    have lower : sh K (twist (K x) f) (shift x h) xs =
        sh K (twist (K x) g) (shift x h) xs := by
      apply sh_congr_length
      intro ys le
      unfold twist
      rw [agree ys (Nat.lt_succ_of_le le)]
    simp only [sh, lower] at he
    apply ih (shift x f) (shift x g) (twist (fun y => K y x) h)
    · simp [twist, prod, hn]
    · intro ys lt
      exact agree (x :: ys) (Nat.succ_lt_succ lt)
    · exact Scalar.add_cancel he

theorem sh_cancel (K : X → X → R) (f g h : Series X R)
    (hn : h [] = 1) (he : sh K f h = sh K g h) : f = g := by
  have agree : ∀ n : Nat, ∀ xs : List X, xs.length ≤ n → f xs = g xs := by
    intro n
    induction n with
    | zero =>
      intro xs le
      refine sh_leading K xs f g h hn ?_ (congrFun he xs)
      intro ys lt
      omega
    | succ n ih =>
      intro xs le
      refine sh_leading K xs f g h hn ?_ (congrFun he xs)
      intro ys lt
      exact ih ys (by omega)
  funext xs
  exact agree xs.length xs (Nat.le_refl _)

private theorem twist_unit (h : X → R) :
    twist h unitS = unitS := by
  funext xs
  cases xs <;> simp [twist, prod, unitS]

private theorem twist_zero (h : X → R) :
    twist h (fun _ => 0) = fun _ => 0 := by
  funext xs
  simp [twist]

theorem sh_zero_right (K : X → X → R) (xs : List X) (f : Series X R) :
    sh K f (fun _ => 0) xs = 0 := by
  induction xs generalizing f with
  | nil => simp [sh]
  | cons x xs ih =>
    have hz : shift x (fun _ => (0 : R)) = fun _ => 0 := rfl
    simp [sh, twist_zero, hz, ih]

private theorem sh_zero_left (K : X → X → R) (xs : List X) (f : Series X R) :
    sh K (fun _ => 0) f xs = 0 := by
  induction xs generalizing f with
  | nil => simp [sh]
  | cons x xs ih =>
    have hz : shift x (fun _ => (0 : R)) = fun _ => 0 := rfl
    simp [sh, twist_zero, hz, ih]

theorem sh_one (K : X → X → R) (f : Series X R) : sh K f unitS = f := by
  funext xs
  induction xs generalizing f with
  | nil => simp [sh, unitS]
  | cons x xs ih =>
    have hz : shift x unitS = fun _ => (0 : R) := rfl
    simpa only [sh, twist_unit, hz, sh_zero_right, Scalar.add_zero] using! ih (shift x f)

theorem one_sh (K : X → X → R) (f : Series X R) : sh K unitS f = f := by
  funext xs
  induction xs generalizing f with
  | nil => simp [sh, unitS]
  | cons x xs ih =>
    have hz : shift x unitS = fun _ => (0 : R) := rfl
    simpa only [sh, twist_unit, hz, sh_zero_left, zero_add] using! ih (shift x f)

end Littlewood


namespace Littlewood

variable {X R : Type} [Scalar R]
open Scalar

/-- Split the positions into two blocks, keeping input order within
each block. Repeated values still correspond to distinct positions. -/
def splits : List X → List (List X × List X)
  | [] => [([], [])]
  | x :: xs =>
      (splits xs).map (fun p => (x :: p.1, p.2)) ++
      (splits xs).map (fun p => (p.1, x :: p.2))

theorem splits_length (xs : List X) : (splits xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [splits, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ, Nat.mul_two]

def sumOver {A : Type} (w : A → R) : List A → R
  | [] => 0
  | a :: as => w a + sumOver w as

private theorem sum_append {A : Type} (w : A → R) (as bs : List A) :
    sumOver w (as ++ bs) = sumOver w as + sumOver w bs := by
  induction as with
  | nil => simp [sumOver]
  | cons a as ih => simp only [List.cons_append, sumOver, ih, add_assoc]

private theorem sum_map {A : Type} (w : A → R) (h : A → A) (as : List A) :
    sumOver w (as.map h) = sumOver (fun a => w (h a)) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, sumOver, ih]

private theorem cross_cons (K : X → X → R) (x : X) (s t : List X) :
    prod (fun i => prod (K i) (x :: s)) t =
      prod (fun i => K i x) t * prod (fun i => prod (K i) s) t := by
  induction t with
  | nil => simp [prod]
  | cons y ys ih =>
    simp only [prod] at ih ⊢
    rw [ih, mul_assoc, mul_assoc, mul_left_comm (prod (K y) s)]

/-- The kernel is indexed first by the second block, then by the first. -/
theorem sh_subsets (K : X → X → R) (f g : Series X R) (xs : List X) :
    sh K f g xs =
      sumOver (fun p : List X × List X =>
        f p.1 * (g p.2 * prod (fun i => prod (K i) p.1) p.2)) (splits xs) := by
  induction xs generalizing f g with
  | nil => simp [sh, splits, sumOver, prod]
  | cons x xs ih =>
    rw [sh, ih, ih, splits, sum_append, sum_map, sum_map]
    congr 1
    · apply congrArg (fun w => sumOver w (splits xs))
      funext p
      dsimp only [shift, twist]
      rw [cross_cons, mul_comm (prod (fun i => K i x) p.2) (g p.2), mul_assoc]
    · apply congrArg (fun w => sumOver w (splits xs))
      funext p
      dsimp only [shift, twist]
      simp only [prod]
      rw [mul_comm (prod (K x) p.1) (f p.1), mul_assoc,
          mul_left_comm (prod (K x) p.1)]

end Littlewood


/-!
A finite implication of the column identities, independent of Pfaffians.

X indexes the original variables. The inverse alphabet uses the same indices
and the transposed kernel. Thus the genericity condition never quantifies over
a list containing a variable and its inverse. For the intended application
extend series on distinct indices by zero on repeated indices and put K i i = 0.
-/
namespace Littlewood
variable {C X R : Type} [Scalar R]
open Scalar

theorem sh_flip (K : X → X → R) (f g : Series X R) :
    sh (fun i j => K j i) f g = sh K g f := by
  funext xs
  induction xs generalizing f g with
  | nil => exact mul_comm _ _
  | cons x xs ih =>
    simp only [sh, ih]
    exact add_comm _ _

theorem twist_comm (b c : X → R) (f : Series X R) :
    twist b (twist c f) = twist c (twist b f) := by
  funext xs
  exact mul_left_comm _ _ _

theorem undo_twist (p t : X → R) (h : ∀ i, p i * t i = 1) (f : Series X R) :
    twist p (twist t f) = f := by
  have hp (xs : List X) : prod p xs * prod t xs = 1 := by
    induction xs with
    | nil => simp [prod]
    | cons i xs ih =>
      simp only [prod]
      rw [mul_assoc, mul_left_comm (prod p xs), ih, mul_one, h]
  funext xs
  simp only [twist, ← mul_assoc, hp, one_mul]

/-- r is the one-variable prefactor of sharp. B and U are evaluated
on the inverse alphabet. t is the twist there. -/
theorem reflected_split (K : X → X → R) (p t r : X → R) (B U : Series X R)
    (h : ∀ i, p i * t i = 1) :
    twist p (twist r (sh (fun i j => K j i) B (twist t U))) =
      sh K (twist r U) (twist p (twist r B)) := by
  rw [sh_flip, twist_sh, twist_sh, twist_comm p r (twist t U), undo_twist p t h]

/-- Scalar separation is needed for just one twist. -/
def Separates (b : X → R) : Prop :=
  ∀ xs : List X, xs ≠ [] → ∀ a : R, prod b xs * a = a → a = 0

/-- Inputs: the two orientations of the same one-column equation.
No group, cancellation or inverse law is assumed. -/
theorem inverse (K : X → X → R) (p : X → R) (A V W : Series X R)
    (hv : V [] = 1) (hw : W [] = 1) (sep : Separates p)
    (forward : sh K A (twist p V) = V)
    (backward : twist p W = sh K W A) :
    sh K W V = unitS ∧ sh K V W = unitS := by
  have fixed : twist p (sh K W V) = sh K W V := by
    rw [twist_sh, backward, sh_assoc, forward]
  have left : sh K W V = unitS := by
    funext xs
    cases xs with
    | nil => simp [sh, hv, hw, unitS]
    | cons i xs =>
      exact sep (i :: xs) (by simp) _ (congrFun fixed (i :: xs))
  refine ⟨left, sh_cancel K _ _ V hv ?_⟩
  rw [sh_assoc, left, sh_one, one_sh]

/-- The successive column factors, with z representing the remaining tail. -/
def chain (K : X → X → R) (p : C → X → R) (A : C → Series X R) :
    List C → Series X R → Series X R
  | [], z => z
  | c :: cs, z => sh K (A c) (twist (p c) (chain K p A cs z))

def twists (p : C → X → R) : List C → Series X R → Series X R
  | [], z => z
  | c :: cs, z => twist (p c) (twists p cs z)

theorem telescope (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V : Series X R) (split : ∀ c, sh K (A c) (twist (p c) V) = V)
    (cs : List C) (z : Series X R) :
    chain K p A cs (sh K V z) = sh K V (twists p cs z) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [chain, ih, twist_sh, ← sh_assoc, split, twists]

theorem uniform (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W : Series X R) (split : ∀ c, sh K (A c) (twist (p c) V) = V)
    (inv : sh K V W = unitS) (cs : List C) :
    chain K p A cs unitS = sh K V (twists p cs W) := by
  rw [← inv, telescope K p A V split]

theorem twists_perm (p : C → X → R) (f : Series X R) {cs ds : List C}
    (perm : cs.Perm ds) : twists p cs f = twists p ds f := by
  induction perm with
  | nil => rfl
  | cons c _ ih => simp only [twists, ih]
  | swap => exact twist_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem uniform_symmetry (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W : Series X R) (split : ∀ c, sh K (A c) (twist (p c) V) = V)
    (inv : sh K V W = unitS) {cs ds : List C} (perm : cs.Perm ds) :
    chain K p A cs unitS = chain K p A ds unitS := by
  rw [uniform K p A V W split inv cs, uniform K p A V W split inv ds,
      twists_perm p W perm]

/-- D and E are independently weighted ends. L and J represent the left
unbounded expression and the reflected right unbounded expression. -/
theorem bounded (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W D E L J : Series X R) (l r : C) (cs : List C)
    (split : ∀ c, sh K (A c) (twist (p c) V) = V)
    (inv : sh K V W = unitS)
    (left : sh K D (twist (p l) V) = L)
    (right : twist (p r) J = sh K W E) :
    sh K D (twist (p l) (chain K p A cs E)) =
      sh K L (twist (p l) (twists p cs (twist (p r) J))) := by
  have end_eq : sh K V (twist (p r) J) = E := by
    rw [right, ← sh_assoc, inv, one_sh]
  rw [← end_eq, telescope K p A V split, twist_sh, ← sh_assoc, left]

/-- Separate any tail from the finite product without an inverse law. -/
theorem separate_tail (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (cs : List C) (z : Series X R) :
    chain K p A cs z = sh K (chain K p A cs unitS) (twists p cs z) := by
  induction cs with
  | nil => exact (one_sh K z).symm
  | cons c cs ih =>
    rw [chain, ih, twist_sh, ← sh_assoc, chain, twists]

/-- The finite remainder used for both the formal and the analytic limits.
The left boundary may be nonuniform. The tail starts after cs. -/
theorem finite_remainder (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V D L : Series X R) (l : C) (cs : List C)
    (split : ∀ c, sh K (A c) (twist (p c) V) = V)
    (left : sh K D (twist (p l) V) = L) :
    L = sh K (sh K D (twist (p l) (chain K p A cs unitS)))
        (twist (p l) (twists p cs V)) := by
  have fix_tail : chain K p A cs V = V := by
    induction cs with
    | nil => rfl
    | cons c cs ih => rw [chain, ih, split]
  rw [sh_assoc, ← twist_sh, ← separate_tail, fix_tail, left]

/-- The inverse need not be supplied. Use the uniform split on the inverse
alphabet with weights B and the right-end split with weights E'. -/
theorem bounded_from_splits (K : X → X → R) (p t : C → X → R) (b : X → R)
    (A : C → Series X R) (V U B D E E' L J : Series X R)
    (c l r : C) (cs : List C)
    (recip : ∀ d i, p d i * t d i = 1)
    (hv : V [] = 1) (hu : U [] = 1) (sep : Separates (p c))
    (split : ∀ d, sh K (A d) (twist (p d) V) = V)
    (back : sh (fun i j => K j i) B (twist (t c) U) = U)
    (column : twist (p c) (twist b B) = A c)
    (left : sh K D (twist (p l) V) = L)
    (right : sh (fun i j => K j i) E' (twist (t r) U) = J)
    (endcol : twist (p r) (twist b E') = E) :
    sh K D (twist (p l) (chain K p A cs E)) =
      sh K L (twist (p l) (twists p cs (twist (p r) (twist b J)))) := by
  have dual := reflected_split K (p c) (t c) b B U (recip c)
  rw [back, column] at dual
  have inv := (inverse K (p c) (A c) V (twist b U) hv
    (by simp [twist, prod, hu]) sep (split c) dual).2
  have last := reflected_split K (p r) (t r) b E' U (recip r)
  rw [right, endcol] at last
  exact bounded K p A V (twist b U) D E L (twist b J) l r cs split inv left last

end Littlewood
