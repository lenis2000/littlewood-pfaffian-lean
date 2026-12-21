module

public import Littlewood.ExplicitWeights

@[expose] public section
/-!
Specializations of the normalized and explicit column weights.

Write b = c/θ on the boundary curve, so c = bθ. This eliminates division
from the recurrence and its solutions. In particular the paired products
remain valid even when one of the factors vanishes.
-/

namespace LW

variable {F : Type*} [Field F]

def dSlice (q z b θ : F) : ℕ → F :=
  d q z (b * θ) (b - z * θ) ((b - z * θ) * (q * θ - z * b))

theorem dSlice_eq (q z c θ : F) (hθ : θ ≠ 0) :
    dSlice q z (c/θ) θ = d q z c (c/θ - z*θ) ((c/θ - z*θ)*(q*θ - z*c/θ)) := by
  rw [dSlice, div_mul_cancel₀ _ hθ, ← mul_div_assoc]

theorem dSlice_uniform (q z c : F) : dSlice q z c 1 = Hnorm q z c := by
  funext m
  simp only [dSlice, mul_one, d_uniform]

@[simp] theorem dSlice_zero (q z b θ : F) : dSlice q z b θ 0 = 1 := by
  rw [dSlice, d_zero]

@[simp] theorem dSlice_one (q z b θ : F) :
    dSlice q z b θ 1 = (1+b)*(1-z*θ) := by
  rw [dSlice, d_one]
  ring

theorem dSlice_rec (q z b θ : F) (m : ℕ) :
    dSlice q z b θ (m+2) =
      (1-z)*(1+b*θ*q^(m+1))*dSlice q z b θ (m+1) +
      z*(1-b^2*q^m)*(1-θ^2*q^(m+1))*dSlice q z b θ m := by
  unfold dSlice
  rw [d_rec, pow_succ]
  ring

theorem dSlice_at_zero (q b θ : F) (m : ℕ) :
    dSlice q 0 b θ (m+1) = (1+b) * poch (-(b*θ*q)) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dSlice_rec, ih, poch_succ, pow_succ]
    ring

theorem dSlice_one_even (q b θ : F) (k : ℕ) :
    dSlice q 1 b θ (2*k) = poch (b^2) (q^2) k * poch (θ^2*q) (q^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, dSlice_rec, ih, poch_succ, poch_succ, pow_succ, pow_mul]
    ring

theorem dSlice_one_odd (q b θ : F) (k : ℕ) :
    dSlice q 1 b θ (2*k+1) =
      (1+b)*(1-θ) * poch (b^2*q) (q^2) k * poch (θ^2*q^2) (q^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, dSlice_rec, ih, poch_succ, poch_succ]
    simp only [pow_succ, pow_mul]
    ring

private theorem square_pow (a : F) (n : ℕ) : (a^2)^n = (a^n)^2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]

/-- The refined Fischer–Gangl weight, without division by an earlier term. -/
theorem dSlice_neg (a b θ : F) (m : ℕ) :
    dSlice (a^2) (-a) b θ m = poch (-θ*a) a m * poch (-b) a m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      rw [dSlice_one, poch_succ, poch_succ, poch_zero, poch_zero, pow_zero]
      ring
    | n+2 =>
      rw [dSlice_rec, ih (n+1) (by omega), ih n (by omega)]
      simp only [poch_succ, pow_succ]
      ring

theorem Hnorm_at_zero (q c : F) (m : ℕ) :
    Hnorm q 0 c m = poch (-c) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => rw [Hnorm_one, poch_succ, poch_zero, pow_zero]; ring
    | succ n =>
      rw [Hnorm_rec, ih, poch_succ _ _ (n+1)]
      ring

theorem Hnorm_one_even (q c : F) (k : ℕ) :
    Hnorm q 1 c (2*k) = poch (c^2) (q^2) k * poch q (q^2) k := by
  rw [← dSlice_uniform, dSlice_one_even, one_pow, one_mul]

theorem Hnorm_one_odd (q c : F) (k : ℕ) : Hnorm q 1 c (2*k+1) = 0 := by
  rw [← dSlice_uniform, dSlice_one_odd, sub_self, mul_zero, zero_mul, zero_mul]

theorem Hnorm_neg (a c : F) (m : ℕ) :
    Hnorm (a^2) (-a) c m = poch (-a) a m * poch (-c) a m := by
  rw [← dSlice_uniform, dSlice_neg, neg_one_mul]

theorem poch_even (q : F) (k : ℕ) :
    poch q q (2*k) = poch q (q^2) k * poch (q^2) (q^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, poch_succ, poch_succ q q (2*k), ih,
        poch_succ q (q^2), poch_succ (q^2) (q^2), pow_succ, pow_mul]
    ring

theorem poch_square (a : F) (m : ℕ) :
    poch (a^2) (a^2) m = poch (-a) a m * poch a a m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [poch_succ, ih, poch_succ (-a), poch_succ a, square_pow]
    ring

theorem H_at_zero (q c : F) (m : ℕ) (h : poch q q m ≠ 0) :
    H q 0 c m = poch (-c) q m / poch q q m := by
  apply mul_left_cancel₀ h
  rw [← Hnorm_eq_poch_mul_H _ _ _ _ h, Hnorm_at_zero, mul_div_cancel₀ _ h]

theorem H_one_even (q c : F) (k : ℕ) (h : poch q q (2*k) ≠ 0) :
    H q 1 c (2*k) = poch (c^2) (q^2) k / poch (q^2) (q^2) k := by
  apply mul_left_cancel₀ h
  rw [← Hnorm_eq_poch_mul_H _ _ _ _ h, Hnorm_one_even, poch_even]
  rw [poch_even] at h
  rw [mul_assoc, mul_div_cancel₀ _ (right_ne_zero_of_mul h), mul_comm]

theorem H_one_odd (q c : F) (k : ℕ) (h : poch q q (2*k+1) ≠ 0) :
    H q 1 c (2*k+1) = 0 := by
  apply mul_left_cancel₀ h
  rw [← Hnorm_eq_poch_mul_H _ _ _ _ h, Hnorm_one_odd, mul_zero]

theorem H_neg (a c : F) (m : ℕ) (h : poch (a^2) (a^2) m ≠ 0) :
    H (a^2) (-a) c m = poch (-c) a m / poch a a m := by
  apply mul_left_cancel₀ h
  rw [← Hnorm_eq_poch_mul_H _ _ _ _ h, Hnorm_neg, poch_square]
  rw [poch_square] at h
  rw [mul_assoc, mul_div_cancel₀ _ (right_ne_zero_of_mul h)]

theorem poch_one (q : F) (m : ℕ) : poch 1 q (m+1) = 0 := by
  induction m with
  | zero => simp [poch_succ]
  | succ m ih => rw [poch_succ, ih, zero_mul]

/-- Positive multiplicities disappear on the constant tail of spin -1. -/
theorem H_minus_one (q z : F) (m : ℕ) : H q z (-1) (m+1) = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro r _
  cases r <;> simp [poch_one]

theorem Hnorm_minus_one (q z : F) (m : ℕ) : Hnorm q z (-1) (m+1) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp [Hnorm_rec]
    | n+2 =>
      rw [Hnorm_rec, ih (n+1) (by omega), ih n (by omega), mul_zero, mul_zero, add_zero]

theorem poch_inv (a : F) (ha : a ≠ 0) (m : ℕ) : poch a⁻¹ a (m+2) = 0 := by
  induction m with
  | zero => rw [poch_succ, pow_one, inv_mul_cancel₀ ha, sub_self, mul_zero]
  | succ m ih => rw [poch_succ, ih, zero_mul]

theorem H_robbins_one (a : F) (ha : a ≠ 0) (h : poch (a^2) (a^2) 1 ≠ 0) :
    H (a^2) (-a) (-a⁻¹) 1 = -a⁻¹ := by
  rw [H_neg _ _ _ h, neg_neg]
  rw [poch_square] at h
  apply (div_eq_iff (right_ne_zero_of_mul h)).mpr
  simp only [poch_succ, poch_zero, pow_zero, mul_one, one_mul]
  rw [mul_sub, mul_one, neg_mul, inv_mul_cancel₀ ha]
  ring

theorem Hnorm_robbins_repeat (a : F) (ha : a ≠ 0) (m : ℕ) :
    Hnorm (a^2) (-a) (-a⁻¹) (m+2) = 0 := by
  rw [Hnorm_neg, neg_neg, poch_inv a ha, mul_zero]

theorem H_robbins_repeat (a : F) (ha : a ≠ 0) (m : ℕ)
    (h : poch (a^2) (a^2) (m+2) ≠ 0) :
    H (a^2) (-a) (-a⁻¹) (m+2) = 0 := by
  rw [H_neg _ _ _ h, neg_neg, poch_inv a ha, zero_div]

end LW
