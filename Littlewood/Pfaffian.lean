module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
Ordered Pfaffians. The exterior multiplication operator W b selects one
partner, with alternating signs. Each index appears once. A border is the
sum of the even and odd formulas, of which only one survives at each length.
-/
namespace LW
variable {I R : Type} [CommRing R]

abbrev SeqF (I R : Type) := List I → R

def headAt (i : I) (f : SeqF I R) : SeqF I R := fun xs => f (i :: xs)

def W (b : I → R) (f : SeqF I R) : SeqF I R
  | [] => 0
  | i :: xs => b i * f xs - W b (headAt i f) xs

theorem W_cons (b : I → R) (f : SeqF I R) (i : I) (xs : List I) :
    W b f (i :: xs) = b i * f xs - W b (headAt i f) xs := rfl

theorem head_W (b : I → R) (f : SeqF I R) (i : I) :
    headAt i (W b f) = fun xs => b i * f xs - W b (headAt i f) xs := rfl

theorem W_congr (b : I → R) (f g : SeqF I R) (xs : List I)
    (h : ∀ ys : List I, ys.length + 1 = xs.length → f ys = g ys) :
    W b f xs = W b g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [W_cons, W_cons, h xs rfl]
    congr 1
    apply ih
    intro ys hy
    exact h (x :: ys) (by simp only [List.length_cons]; omega)

theorem W_sub (b : I → R) (f g : SeqF I R) (xs : List I) :
    W b (fun ys => f ys - g ys) xs = W b f xs - W b g xs := by
  induction xs generalizing f g with
  | nil => simp [W]
  | cons i xs ih =>
    have eq : headAt i (fun ys => f ys - g ys) = fun ys => headAt i f ys - headAt i g ys := rfl
    rw [W_cons, W_cons, W_cons, eq, ih]
    ring

theorem W_scale (b : I → R) (a : R) (f : SeqF I R) (xs : List I) :
    W b (fun ys => a * f ys) xs = a * W b f xs := by
  induction xs generalizing f with
  | nil => simp [W]
  | cons i xs ih =>
    have eq : headAt i (fun ys => a * f ys) = fun ys => a * headAt i f ys := rfl
    rw [W_cons, W_cons, eq, ih]
    ring

theorem W_zero (b : I → R) (xs : List I) :
    W b (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h : headAt i (fun _ => (0 : R)) = (fun _ => 0) := rfl
    simp [W_cons, h, ih]

theorem W_square (b : I → R) (f : SeqF I R) (xs : List I) :
    W b (W b f) xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons i xs ih =>
    rw [W_cons, head_W, W_sub, W_scale, ih]
    ring

theorem W_anti (a b : I → R) (f : SeqF I R) (xs : List I) :
    W a (W b f) xs = - W b (W a f) xs := by
  induction xs generalizing f with
  | nil => simp [W]
  | cons i xs ih =>
    rw [W_cons, W_cons, head_W, head_W, W_sub, W_sub, W_scale, W_scale, ih]
    ring

def pfAux (A : I → I → R) : ℕ → SeqF I R
  | 0 => fun xs => if xs.isEmpty then 1 else 0
  | n+1 => fun xs => match xs with
    | [] => 1
    | i :: ys => W (A i) (pfAux A n) ys

private theorem pfAux_stable (A : I → I → R) (n : ℕ) (xs : List I)
    (h : xs.length ≤ n) : pfAux A n xs = pfAux A xs.length xs := by
  induction n using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    cases n with
    | zero => cases xs <;> simp_all
    | succ n =>
      cases xs with
      | nil => rfl
      | cons i xs =>
        change W (A i) (pfAux A n) xs = W (A i) (pfAux A xs.length) xs
        apply W_congr
        intro ys hy
        simp only [List.length_cons] at h
        rw [ih n (by omega) ys (by omega), ih xs.length (by omega) ys (by omega)]

def pf (A : I → I → R) (xs : List I) : R := pfAux A xs.length xs

@[simp] theorem pf_nil (A : I → I → R) : pf A [] = 1 := rfl

theorem pf_cons (A : I → I → R) (i : I) (xs : List I) :
    pf A (i :: xs) = W (A i) (pf A) xs := by
  change W (A i) (pfAux A xs.length) xs = _
  apply W_congr
  intro ys hy
  exact pfAux_stable A xs.length ys (by omega)

theorem head_pf (A : I → I → R) (i : I) :
    headAt i (pf A) = W (A i) (pf A) := funext (pf_cons A i)

def bordered (A : I → I → R) (b : I → R) (xs : List I) : R :=
  pf A xs + W b (pf A) xs

theorem W_add (b : I → R) (f g : SeqF I R) (xs : List I) :
    W b (fun ys => f ys + g ys) xs = W b f xs + W b g xs := by
  induction xs generalizing f g with
  | nil => simp [W]
  | cons i xs ih =>
    have eq : headAt i (fun ys => f ys + g ys) = fun ys => headAt i f ys + headAt i g ys := rfl
    rw [W_cons, W_cons, W_cons, eq, ih]
    ring

def update (A : I → I → R) (g b : I → R) (i j : I) : R :=
  A i j + g i * b j - g j * b i

theorem W_update (A : I → I → R) (g b : I → R) (i : I) (f : SeqF I R) (xs : List I) :
    W (update A g b i) f xs =
      W (A i) f xs + g i * W b f xs - b i * W g f xs := by
  induction xs generalizing f with
  | nil => simp [W]
  | cons j xs ih =>
    rw [W_cons, W_cons, W_cons, W_cons, ih]
    unfold update
    ring

private theorem W_move (a b c : I → R) (f : SeqF I R) (xs : List I) :
    W a (W b (W c f)) xs = W b (W c (W a f)) xs := by
  have eq : W a (W c f) = fun ys => (-1:R) * W c (W a f) ys := by
    funext ys
    rw [W_anti, neg_one_mul]
  rw [W_anti, eq, W_scale, neg_one_mul, neg_neg]

/-- The Pfaffian changes linearly under a decomposable skew update. -/
theorem pf_update (A : I → I → R) (g b : I → R) :
    pf (update A g b) = fun xs => pf A xs + W g (W b (pf A)) xs := by
  funext xs
  suffices h : ∀ n, ∀ ys : List I, ys.length ≤ n →
      pf (update A g b) ys = pf A ys + W g (W b (pf A)) ys from h _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hy
    cases ys <;> simp_all [W]
  | succ n ih =>
    intro ys hy
    cases ys with
    | nil => simp [W]
    | cons i ys =>
      have lower : W (update A g b i) (pf (update A g b)) ys =
          W (update A g b i) (fun zs => pf A zs + W g (W b (pf A)) zs) ys := by
        apply W_congr
        intro zs hz
        exact ih zs (by simp only [List.length_cons] at hy; omega)
      have zero : W b (W g (W b (pf A))) ys = 0 := by
        rw [W_anti b g, show W b (W b (pf A)) = fun _ => 0 from funext (W_square b (pf A)),
          W_zero, neg_zero]
      rw [pf_cons, lower, W_update, W_add, W_add, W_add, W_square, zero,
        W_move (A i) g b, pf_cons, W_cons, head_W, W_sub, W_scale, head_pf]
      ring

theorem pf_border_update (A : I → I → R) (g b : I → R) (xs : List I) :
    W b (pf (update A g b)) xs = W b (pf A) xs := by
  rw [pf_update, W_add, W_anti b g,
      show W b (W b (pf A)) = fun _ => 0 from funext (W_square b (pf A)),
      W_zero, neg_zero, add_zero]

theorem W_coeff_scale (a : R) (b : I → R) (f : SeqF I R) (xs : List I) :
    W (fun i => a * b i) f xs = a * W b f xs := by
  induction xs generalizing f with
  | nil => simp [W]
  | cons i xs ih =>
    rw [W_cons, W_cons, ih]
    ring

/-- Removing a leading variable. No parity assumption is required. -/
theorem bordered_node (A : I → I → R) (g b : I → R) (x : I) (t : R)
    (h : g x = t) (row : A x = fun j => t * b j) (xs : List I) :
    bordered A g (x :: xs) = t * bordered (update A b g) b xs := by
  have hs : headAt x (pf A) = fun ys => t * W b (pf A) ys := by
    rw [head_pf, row]
    exact funext (W_coeff_scale t b (pf A))
  unfold bordered
  rw [pf_cons, row, W_coeff_scale, W_cons, h, hs, W_scale, pf_update, W_add,
    W_square, W_anti g b]
  ring

def times (h : I → R) (f : SeqF I R) (xs : List I) : R :=
  (xs.map h).prod * f xs

theorem W_times (h b : I → R) (f : SeqF I R) (xs : List I) :
    W (fun i => h i * b i) (times h f) xs = times h (W b f) xs := by
  induction xs generalizing f with
  | nil => simp [W, times]
  | cons i xs ih =>
    have hs : headAt i (times h f) = fun ys => h i * times h (headAt i f) ys := by
      funext ys
      simp [headAt, times, mul_assoc]
    rw [W_cons, hs, W_scale, ih]
    simp only [times, List.map_cons, List.prod_cons, W_cons]
    ring

def scaleK (h : I → R) (A : I → I → R) (i j : I) : R := h i * h j * A i j

theorem pf_scale (h : I → R) (A : I → I → R) :
    pf (scaleK h A) = times h (pf A) := by
  funext xs
  suffices s : ∀ n, ∀ ys : List I, ys.length ≤ n →
      pf (scaleK h A) ys = times h (pf A) ys from s _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hy
    cases ys <;> simp_all [times]
  | succ n ih =>
    intro ys hy
    cases ys with
    | nil => simp [times]
    | cons i ys =>
      have lower : W (scaleK h A i) (pf (scaleK h A)) ys =
          W (scaleK h A i) (times h (pf A)) ys := by
        apply W_congr
        intro zs hz
        exact ih zs (by simp only [List.length_cons] at hy; omega)
      have row : scaleK h A i = fun j => h i * (h j * A i j) := by
        funext j
        exact mul_assoc _ _ _
      rw [pf_cons, lower, row, W_coeff_scale, W_times]
      simp only [times, List.map_cons, List.prod_cons, pf_cons, mul_assoc]

theorem bordered_scale (h : I → R) (A : I → I → R) (g : I → R) (xs : List I) :
    bordered (scaleK h A) (fun i => h i * g i) xs =
      (xs.map h).prod * bordered A g xs := by
  unfold bordered
  rw [pf_scale, W_times]
  simp only [times, mul_add]

end LW
