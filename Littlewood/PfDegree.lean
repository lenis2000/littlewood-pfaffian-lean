module

public import Littlewood.Pfaffian
public import Littlewood.Kernels

@[expose] public section
/-!
Interpolation in the parameter of the initial column.

The two copies of a Pfaffian have different boundary weights. We propagate
both their degree bounds and equality of their coefficients at the bound.
This formulation includes the empty Pfaffian, of degree zero.
-/

namespace LW

open Polynomial
variable {F I : Type} [Field F]

theorem eval_W (b : I → F[X]) (f : SeqF I F[X]) (xs : List I) (c : F) :
    (W b f xs).eval c =
      W (fun i => (b i).eval c) (fun ys => (f ys).eval c) xs := by
  induction xs generalizing f with
  | nil => simp [W]
  | cons i xs ih =>
    rw [W_cons, W_cons, eval_sub, eval_mul, ih]
    rfl

theorem eval_pf (A : I → I → F[X]) (xs : List I) (c : F) :
    (pf A xs).eval c = pf (fun i j => (A i j).eval c) xs := by
  suffices ∀ n, ∀ ys : List I, ys.length ≤ n →
      (pf A ys).eval c = pf (fun i j => (A i j).eval c) ys from this _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys h
    cases ys <;> simp_all
  | succ n ih =>
    intro ys h
    cases ys with
    | nil => simp
    | cons i ys =>
      rw [pf_cons, pf_cons, eval_W]
      apply W_congr
      intro zs hz
      exact ih zs (by simp only [List.length_cons] at h; omega)

theorem eval_bordered (A : I → I → F[X]) (b : I → F[X]) (xs : List I) (c : F) :
    (bordered A b xs).eval c =
      bordered (fun i j => (A i j).eval c) (fun i => (b i).eval c) xs := by
  simp only [bordered, eval_add, eval_W, eval_pf]

/-- Both polynomials have degree at most n and agree in degree n. -/
structure SameTop (n : ℕ) (p q : F[X]) : Prop where
  left : p.natDegree ≤ n
  right : q.natDegree ≤ n
  top : p.coeff n = q.coeff n

namespace SameTop

variable {n m : ℕ} {p q r s : F[X]}

theorem zero (n : ℕ) : SameTop n (0 : F[X]) 0 := by
  constructor <;> simp

theorem one : SameTop 0 (1 : F[X]) 1 := by
  constructor <;> simp

theorem of_natDegree_sub_lt (h : p.natDegree ≤ n) (k : q.natDegree ≤ n)
    (d : (p - q).natDegree < n) : SameTop n p q := by
  refine ⟨h, k, ?_⟩
  have e := coeff_eq_zero_of_natDegree_lt d
  rwa [coeff_sub, sub_eq_zero] at e

theorem natDegree_sub_lt (a : SameTop n p q) (hn : 0 < n) : (p - q).natDegree < n := by
  have h : (p - q).natDegree ≤ n := by
    simpa only [max_self] using natDegree_sub_le_of_le a.left a.right
  apply Nat.lt_of_le_of_ne h
  intro he
  have hz : p - q = 0 := by
    apply leadingCoeff_eq_zero.mp
    rw [← coeff_natDegree, he, coeff_sub, a.top, sub_self]
  rw [hz, natDegree_zero] at he
  omega

theorem add (a : SameTop n p q) (b : SameTop n r s) : SameTop n (p+r) (q+s) :=
  ⟨natDegree_add_le_of_degree_le a.left b.left,
   natDegree_add_le_of_degree_le a.right b.right,
   by rw [coeff_add, coeff_add, a.top, b.top]⟩

theorem sub (a : SameTop n p q) (b : SameTop n r s) : SameTop n (p-r) (q-s) :=
  ⟨by simpa only [max_self] using natDegree_sub_le_of_le a.left b.left,
   by simpa only [max_self] using natDegree_sub_le_of_le a.right b.right,
   by rw [coeff_sub, coeff_sub, a.top, b.top]⟩

theorem mul (a : SameTop n p q) (b : SameTop m r s) : SameTop (n+m) (p*r) (q*s) :=
  ⟨natDegree_mul_le_of_le a.left b.left, natDegree_mul_le_of_le a.right b.right,
   by rw [coeff_mul_add_eq_of_natDegree_le a.left b.left,
          coeff_mul_add_eq_of_natDegree_le a.right b.right, a.top, b.top]⟩

end SameTop

private theorem top_W (n m : ℕ) (b b' : I → F[X]) (f f' : SeqF I F[X]) (xs : List I)
    (hb : ∀ i, SameTop n (b i) (b' i))
    (hf : ∀ ys : List I, ys.length + 1 = xs.length → SameTop m (f ys) (f' ys)) :
    SameTop (n+m) (W b f xs) (W b' f' xs) := by
  induction xs generalizing f f' with
  | nil => exact SameTop.zero _
  | cons i xs ih =>
    rw [W_cons, W_cons]
    apply ((hb i).mul (hf xs rfl)).sub
    apply ih
    intro ys hy
    exact hf (i :: ys) (by simp only [List.length_cons]; omega)

theorem top_pf (A A' : I → I → F[X]) (xs : List I)
    (h : ∀ i j, SameTop 2 (A i j) (A' i j)) :
    SameTop xs.length (pf A xs) (pf A' xs) := by
  suffices ∀ n, ∀ ys : List I, ys.length ≤ n →
      SameTop ys.length (pf A ys) (pf A' ys) from this _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hy
    cases ys with
    | nil => exact SameTop.one
    | cons _ _ => simp at hy
  | succ n ih =>
    intro ys hy
    cases ys with
    | nil => exact SameTop.one
    | cons i ys =>
      rw [pf_cons, pf_cons]
      cases ys with
      | nil => exact SameTop.zero _
      | cons j ys =>
        rw [show (i :: j :: ys).length = 2 + ys.length by simp only [List.length_cons]; omega]
        apply top_W 2 ys.length _ _ _ _ _ (h i)
        intro zs hz
        simp only [List.length_cons] at hz hy
        rw [show ys.length = zs.length by omega]
        exact ih zs (by omega)

theorem top_bordered (A A' : I → I → F[X]) (b b' : I → F[X]) (xs : List I)
    (h : ∀ i j, SameTop 2 (A i j) (A' i j)) (k : ∀ i, SameTop 1 (b i) (b' i)) :
    SameTop xs.length (bordered A b xs) (bordered A' b' xs) := by
  unfold bordered
  apply (top_pf A A' xs h).add
  cases xs with
  | nil => exact SameTop.zero _
  | cons i xs =>
    rw [List.length_cons, Nat.add_comm]
    apply top_W 1 xs.length _ _ _ _ _ k
    intro ys hy
    rw [show xs.length = ys.length by simp only [List.length_cons] at hy; omega]
    exact top_pf A A' ys h

noncomputable def pfPoly (q z : F) (xs : List F) (δ ε : F) : F[X] :=
  bordered (bulkPoly q z X (C δ) (C ε)) (fun i => border (C z) X (C δ) (C i)) xs

@[simp] theorem eval_pfPoly (q z : F) (xs : List F) (δ ε c : F) :
    (pfPoly q z xs δ ε).eval c = bordered (bulk q z c δ ε) (border z c δ) xs := by
  simp only [pfPoly, eval_bordered, eval_bulkPoly, eval_border, eval_C, eval_X]

theorem top_pfPoly (q z : F) (xs : List F) (δ ε δ' ε' : F) :
    SameTop xs.length (pfPoly q z xs δ ε) (pfPoly q z xs δ' ε') := by
  unfold pfPoly
  apply top_bordered
  · intro i j
    exact SameTop.of_natDegree_sub_lt (natDegree_bulkPoly q z δ ε i j)
      (natDegree_bulkPoly q z δ' ε' i j)
      (Nat.lt_succ_iff.mpr (natDegree_bulkPoly_sub q z δ ε δ' ε' i j))
  · intro i
    exact SameTop.of_natDegree_sub_lt (natDegree_border z δ i) (natDegree_border z δ' i)
      (Nat.lt_succ_iff.mpr (natDegree_border_sub z δ δ' i))

theorem natDegree_pfPoly (q z : F) (xs : List F) (δ ε : F) :
    (pfPoly q z xs δ ε).natDegree ≤ xs.length :=
  (top_pfPoly q z xs δ ε 0 0).left

theorem natDegree_pfPoly_sub (q z : F) (xs : List F) (δ ε : F) (hne : xs ≠ []) :
    (pfPoly q z xs δ ε - pfPoly q z xs 0 0).natDegree < xs.length :=
  (top_pfPoly q z xs δ ε 0 0).natDegree_sub_lt (List.length_pos_of_ne_nil hne)

theorem pfPoly_in_delta (q z : F) (xs : List F) (c ε : F) :
    ∃ p : F[X], ∀ δ, (pfPoly q z xs δ ε).eval c = p.eval δ := by
  refine ⟨bordered (bulkPoly q z (C c) X (C ε))
    (fun i => border (C z) (C c) X (C i)) xs, ?_⟩
  intro δ
  simp only [eval_pfPoly, eval_bordered, eval_bulkPoly, eval_border, eval_C, eval_X]

end LW
