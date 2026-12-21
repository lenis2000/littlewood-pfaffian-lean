module

public import Littlewood.Weights
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
/-! The finite Rogers convolution and the normalized recurrence. -/
namespace LW
variable {F : Type*} [Field F]

def poch (a q : F) (m : ℕ) : F := ∏ i ∈ Finset.range m, (1 - a*q^i)

@[simp] theorem poch_zero (a q : F) : poch a q 0 = 1 := by simp [poch]

theorem poch_succ (a q : F) (m : ℕ) :
    poch a q (m+1) = poch a q m * (1 - a*q^m) := Finset.prod_range_succ _ _

theorem poch_ne_of_le (a q : F) {m n : ℕ} (h : poch a q m ≠ 0) (hle : n ≤ m) :
    poch a q n ≠ 0 := by
  induction m, hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [poch_succ] at h
    exact ih (left_ne_zero_of_mul h)

/-- The finite sum in eq:Hexplicit. -/
def H (q z c : F) (m : ℕ) : F :=
  ∑ r ∈ Finset.range (m+1),
    (poch (-c) q r * poch (-c) q (m-r)) /
      (poch q q r * poch q q (m-r)) * (-z)^(m-r)

private def conv (f g : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ Finset.range (n+1), f i * g (n-i)

private def prev (f : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => f n

private def lin (a : F) (f : ℕ → F) (i : ℕ) := f i + a * prev f i

private theorem lin_left (a : F) (f g : ℕ → F) (n : ℕ) :
    conv (lin a f) g (n+1) = conv f g (n+1) + a * conv f g n := by
  simp only [conv, lin, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun i => prev f i * g (n+1-i))]
  simp [prev]

private theorem lin_right (a : F) (f g : ℕ → F) (n : ℕ) :
    conv f (lin a g) (n+1) = conv f g (n+1) + a * conv f g n := by
  simp only [conv, lin, mul_add, mul_left_comm (f _) a, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Finset.sum_range_succ (fun i => f i * prev g (n+1-i))]
  simp only [Nat.sub_self, prev, mul_zero, add_zero]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  have : n+1-i = n-i+1 := by simp only [Finset.mem_range] at hi; omega
  rw [this]

private theorem conv_lin (a b : F) (f g : ℕ → F) (n : ℕ) :
    conv (lin a f) (lin b g) (n+2) =
      conv f g (n+2) + (a+b) * conv f g (n+1) + a*b * conv f g n := by
  rw [lin_left, lin_right, lin_right]
  ring

private def dil (q : F) (f : ℕ → F) (i : ℕ) := q^i * f i

private theorem conv_dil (q : F) (f g : ℕ → F) (n : ℕ) :
    conv (dil q f) (dil q g) n = q^n * conv f g n := by
  unfold conv dil
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

private def E (q c t : F) (n : ℕ) := poch (-c) q n / poch q q n * t^n

private theorem conv_E (q z c : F) (n : ℕ) :
    conv (E q c 1) (E q c (-z)) n = H q z c n := by
  unfold conv E H
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_one, ← mul_assoc, div_mul_div_comm]

private theorem E_step (q c t : F) (n : ℕ) (h : poch q q (n+1) ≠ 0) :
    (1-q^(n+1)) * E q c t (n+1) = t * (1+c*q^n) * E q c t n := by
  rw [poch_succ, ← pow_succ'] at h
  have hq := right_ne_zero_of_mul h
  unfold E
  rw [poch_succ, poch_succ, ← pow_succ' q, div_mul_eq_div_div, ← mul_assoc,
    mul_div_cancel₀ _ hq, pow_succ t]
  ring

private theorem E_lin (q c t : F) (n : ℕ) (h : poch q q n ≠ 0) :
    lin (-t) (E q c t) n = lin (t*c) (dil q (E q c t)) n := by
  cases n with
  | zero => simp [lin, prev, dil]
  | succ n =>
    simp only [lin, prev, dil]
    apply sub_eq_zero.mp
    calc
      _ = (1-q^(n+1)) * E q c t (n+1) - t * (1+c*q^n) * E q c t n := by ring
      _ = 0 := sub_eq_zero.mpr (E_step q c t n h)

private theorem H_conv_step (q z c : F) (n : ℕ) (h : poch q q (n+2) ≠ 0) :
    H q z c (n+2) + (-1 + -(-z)) * H q z c (n+1) + (-1)*(-(-z)) * H q z c n =
      q^(n+2) * H q z c (n+2) + (1*c + (-z)*c) * (q^(n+1) * H q z c (n+1)) +
        (1*c)*((-z)*c) * (q^n * H q z c n) := by
  have he :
      conv (lin (-1) (E q c 1)) (lin (-(-z)) (E q c (-z))) (n+2) =
      conv (lin (1*c) (dil q (E q c 1))) (lin ((-z)*c) (dil q (E q c (-z)))) (n+2) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact congrArg₂ (· * ·) (E_lin q c 1 i (poch_ne_of_le q q h hi'))
      (E_lin q c (-z) _ (poch_ne_of_le q q h (Nat.sub_le _ _)))
  simp only [conv_lin, conv_dil, conv_E] at he
  exact he

theorem H_rec (q z c : F) (n : ℕ) (h : poch q q (n+2) ≠ 0) :
    (1-q^(n+2)) * H q z c (n+2) =
      (1-z) * (1+c*q^(n+1)) * H q z c (n+1) +
      z * (1-c^2*q^n) * H q z c n := by
  have he := sub_eq_zero.mpr (H_conv_step q z c n h)
  apply sub_eq_zero.mp
  convert he using 1
  ring

@[simp] theorem H_zero (q z c : F) : H q z c 0 = 1 := by simp [H]

theorem Hnorm_eq_poch_mul_H (q z c : F) (m : ℕ) (h : poch q q m ≠ 0) :
    Hnorm q z c m = poch q q m * H q z c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      rw [← conv_E, Hnorm_one]
      have h1 := E_step q c 1 0 h
      have h2 := E_step q c (-z) 0 h
      have he : ∀ t : F, E q c t 0 = 1 := by intro t; simp [E]
      simp only [he, zero_add, pow_zero, pow_one, mul_one, one_mul] at h1 h2
      rw [show poch q q 1 = 1-q by rw [poch_succ, poch_zero, pow_zero, mul_one, one_mul]]
      simp only [conv, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero,
        Nat.sub_self, he, zero_add, one_mul, mul_one, mul_add, h1, h2]
      ring
    | n+2 =>
      rw [Hnorm_rec, ih (n+1) (by omega) (poch_ne_of_le q q h (by omega)),
        ih n (by omega) (poch_ne_of_le q q h (by omega)), poch_succ q q (n+1),
        ← pow_succ' q (n+1), mul_assoc (poch q q (n+1)), H_rec q z c n h,
        poch_succ q q n, ← pow_succ' q n]
      ring

end LW
