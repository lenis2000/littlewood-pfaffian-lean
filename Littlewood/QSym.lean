module

public import Littlewood.Reflect
public import Littlewood.ExplicitWeights
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-! The q-symmetrizer by choosing the first variable recursively. -/
namespace LW
variable {F : Type} [Field F] [DecidableEq F]

private def row (q : F) (s : Finset F) (x : F) : F :=
  ∏ y ∈ s.erase x, K q x y

private theorem row_insert (q : F) {s : Finset F} {z x : F}
    (hz : z ∉ s) (hx : x ∈ s) :
    row q (insert z s) x = K q x z * row q s x := by
  have h : z ≠ x := fun e => hz (e.symm ▸ hx)
  unfold row
  rw [Finset.erase_insert_of_ne h, Finset.prod_insert (fun hm => hz (Finset.mem_of_mem_erase hm))]

omit [DecidableEq F] in
private theorem kernel_partial (q t x z : F) (htx : t ≠ x) (htz : t ≠ z) (hzx : z ≠ x) :
    K q t z * (K q t x - 1) =
      (K q z x - 1) * (K q t z - 1) + K q x z * (K q t x - 1) := by
  unfold K
  have h₁ := sub_ne_zero.mpr htx
  have h₂ := sub_ne_zero.mpr htz
  have h₃ := sub_ne_zero.mpr hzx
  have h₄ := sub_ne_zero.mpr hzx.symm
  field_simp
  ring

/-- Partial fractions in t. No condition on the elements of s besides
distinctness is needed, even if one of them vanishes. -/
theorem K_partial_fractions (q : F) (s : Finset F) (t : F) (ht : t ∉ s) :
    (∏ y ∈ s, K q t y) =
      1 + ∑ x ∈ s, (∏ y ∈ s.erase x, K q x y) * (K q t x - 1) := by
  change _ = 1 + ∑ x ∈ s, row q s x * (K q t x - 1)
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert z s hz ih =>
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨htz, hts⟩ := ht
    have rz : row q (insert z s) z = 1 + ∑ x ∈ s, row q s x * (K q z x - 1) := by
      unfold row
      rw [Finset.erase_insert hz]
      exact ih z hz
    rw [Finset.prod_insert hz, ih t hts, Finset.sum_insert hz, rz,
      mul_add, mul_one, add_mul, one_mul, ← add_assoc, ← add_assoc,
      show 1 + (K q t z - 1) = K q t z by ring, add_assoc,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have htx : t ≠ x := fun e => hts (e.symm ▸ hx)
    have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
    rw [row_insert q hz hx, mul_left_comm (K q t z), kernel_partial q t x z htx htz hzx]
    ring

theorem K_row_sum (q : F) (s : Finset F) :
    (∑ x ∈ s, ∏ y ∈ s.erase x, K q x y) = ∑ i ∈ Finset.range s.card, q^i := by
  change (∑ x ∈ s, row q s x) = _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    have rz : row q (insert z s) z = 1 + ∑ x ∈ s, row q s x * (K q z x - 1) := by
      unfold row
      rw [Finset.erase_insert hz]
      exact K_partial_fractions q s z hz
    rw [Finset.sum_insert hz, rz, Finset.card_insert_of_notMem hz,
      Finset.sum_range_succ' (fun i => q^i), pow_zero, add_comm _ (1 : F), add_assoc,
      ← Finset.sum_add_distrib]
    simp only [pow_succ, ← Finset.sum_mul, ← ih]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have hzx : z ≠ x := fun e => hz (e.symm ▸ hx)
    have h : K q z x - 1 + K q x z = q := by
      unfold K
      have h₃ := sub_ne_zero.mpr hzx
      have h₄ := sub_ne_zero.mpr hzx.symm
      field_simp
      ring
    rw [row_insert q hz hx, mul_comm (K q x z), ← mul_add, h]

def qSymAux (q : F) : ℕ → List F → F
  | 0, _ => 1
  | n+1, xs => ∑ x ∈ xs.toFinset,
      ((xs.erase x).map (K q x)).prod * qSymAux q n (xs.erase x)

/-- Choose the first variable, insert its kernel against the remaining
variables, and continue until the word is empty. -/
def qSym (q : F) (xs : List F) : F := qSymAux q xs.length xs

@[simp] theorem qSym_nil (q : F) : qSym q [] = 1 := rfl

theorem qSym_step (q : F) (xs : List F) (hne : xs ≠ []) :
    qSym q xs = ∑ x ∈ xs.toFinset,
      ((xs.erase x).map (K q x)).prod * qSym q (xs.erase x) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons y ys =>
    unfold qSym
    rw [List.length_cons, qSymAux]
    apply Finset.sum_congr rfl
    intro x hx
    rw [List.length_erase_of_mem (List.mem_toFinset.mp hx), List.length_cons, Nat.add_sub_cancel]

theorem K_row_sum_list (q : F) (xs : List F) (hd : xs.Nodup) :
    (∑ x ∈ xs.toFinset, ((xs.erase x).map (K q x)).prod) =
      ∑ i ∈ Finset.range xs.length, q^i := by
  have hs := K_row_sum q xs.toFinset
  rw [List.toFinset_card_of_nodup hd] at hs
  refine Eq.trans ?_ hs
  apply Finset.sum_congr rfl
  intro x _
  have e : (xs.erase x).toFinset = xs.toFinset.erase x := by
    ext y
    rw [List.mem_toFinset, hd.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
  rw [← e, List.prod_toFinset _ (hd.erase x)]

omit [DecidableEq F] in
private theorem qGeom (q : F) (hq : q ≠ 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, q^i) = (1-q^n)/(1-q) := by
  apply (eq_div_iff (sub_ne_zero.mpr hq.symm)).mpr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem qSym_eq (q : F) (hq : q ≠ 1) (xs : List F) (hd : xs.Nodup) :
    qSym q xs = poch q q xs.length / (1-q)^xs.length := by
  suffices ∀ n : ℕ, ∀ ys : List F, ys.Nodup → ys.length = n →
      qSym q ys = poch q q n / (1-q)^n from this _ xs hd rfl
  intro n
  induction n with
  | zero =>
    intro ys _ he
    simp [List.length_eq_zero_iff.mp he]
  | succ n ih =>
    intro ys hy he
    have hne : ys ≠ [] := by
      intro h
      simp [h] at he
    rw [qSym_step q ys hne]
    calc
      _ = (∑ x ∈ ys.toFinset, ((ys.erase x).map (K q x)).prod) *
          (poch q q n / (1-q)^n) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [ih _ (hy.erase x) (by rw [List.length_erase_of_mem (List.mem_toFinset.mp hx),
          he, Nat.add_sub_cancel])]
      _ = _ := by
        rw [K_row_sum_list q ys hy, he, qGeom q hq, poch_succ, div_mul_div_comm,
          pow_succ, pow_succ, mul_comm q (q^n), mul_comm (1-q) ((1-q)^n),
          mul_comm (1-q^n*q)]

end LW
