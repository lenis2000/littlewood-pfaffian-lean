module

public import Littlewood.Weights
public import Mathlib.Algebra.Polynomial.Degree.Defs

@[expose] public section
/-! Degree bounds for the column weights as polynomials in the spin. -/
namespace LW
open Polynomial
variable {F : Type*} [CommRing F]

private theorem linear_coeff (q z : F) (n : ℕ) :
    ((1 - C z) * (1 + X * C q^(n+1))).degree ≤ 1 := by
  rw [← C_pow]
  apply (degree_mul_le_of_le (degree_sub_le_of_le degree_one_le degree_C_le)
    (degree_add_le_of_le degree_one_le (degree_mul_le_of_le degree_X_le degree_C_le))).trans
  simp

private theorem quadratic_coeff (q z ε : F) (n : ℕ) :
    ((C z - X * C q^(n+1)) * (1 - C z * X * C q^n) + C ε * C q^n).degree ≤ 2 := by
  rw [← C_pow, ← C_pow]
  apply (degree_add_le_of_le (degree_mul_le_of_le
    (degree_sub_le_of_le degree_C_le (degree_mul_le_of_le degree_X_le degree_C_le))
    (degree_sub_le_of_le degree_one_le (degree_mul_le_of_le
      (degree_mul_le_of_le degree_C_le degree_X_le) degree_C_le)))
    (degree_mul_le_of_le degree_C_le degree_C_le)).trans
  simp
  exact le_rfl

private theorem stepInd {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1)
    (step : ∀ n, P n → P (n+1) → P (n+2)) (n : ℕ) : P n := by
  suffices P n ∧ P (n+1) from this.1
  induction n with
  | zero => exact ⟨h₀, h₁⟩
  | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩

theorem degree_d (q z δ ε : F) (n : ℕ) :
    (d (C q) (C z) X (C δ) (C ε) n).degree ≤ n := by
  induction n using stepInd with
  | h₀ => rw [d_zero, Nat.cast_zero]; exact degree_one_le
  | h₁ =>
    rw [d_one]
    apply (degree_add_le_of_le (degree_sub_le_of_le degree_one_le
      (degree_mul_le_of_le degree_C_le degree_X_le)) degree_C_le).trans
    simp
  | step n ih ih' =>
    rw [d_rec]
    apply degree_add_le_of_degree_le
    · apply (degree_mul_le_of_le (linear_coeff q z n) ih').trans
      change ((↑(1 : ℕ) : WithBot ℕ) + ↑(n+1) ≤ _)
      rw [← Nat.cast_add, show 1 + (n+1) = n+2 by omega]
    · apply (degree_mul_le_of_le (quadratic_coeff q z ε n) ih).trans
      change ((↑(2 : ℕ) : WithBot ℕ) + ↑n ≤ _)
      rw [← Nat.cast_add, Nat.add_comm 2 n]

private theorem mul_lt {p r : F[X]} {i j : ℕ}
    (hp : p.degree ≤ i) (hr : r.degree < j) :
    (p * r).degree < (↑(i+j) : WithBot ℕ) := by
  rw [Nat.cast_add]
  exact (degree_mul_le_of_le hp (le_refl r.degree)).trans_lt
    (WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) hr)

theorem degree_d_sub (q z δ ε : F) (n : ℕ) :
    (d (C q) (C z) X (C δ) (C ε) n - d (C q) (C z) X 0 0 n).degree < n := by
  induction n using stepInd with
  | h₀ => simp
  | h₁ =>
    rw [d_one, d_one, add_zero, add_sub_cancel_left]
    exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)
  | step n ih ih' =>
    let E := fun i => d (C q) (C z) X (C δ) (C ε) i - d (C q) (C z) X 0 0 i
    have recE : E (n+2) =
        (1 - C z) * (1 + X * C q^(n+1)) * E (n+1) +
        ((C z - X * C q^(n+1)) * (1 - C z * X * C q^n) + C ε * C q^n) * E n +
        C ε * C q^n * d (C q) (C z) X 0 0 n := by
      unfold E
      rw [d_rec, d_rec (C q) (C z) X 0 0]
      ring
    change (E (n+2)).degree < _
    rw [recE]
    apply (degree_add_le _ _).trans_lt
    apply max_lt
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · have h := mul_lt (i := 1) (linear_coeff q z n) ih'
        rw [show 1 + (n+1) = n+2 by omega] at h
        exact h
      · have h := mul_lt (i := 2) (quadratic_coeff q z ε n) ih
        rw [Nat.add_comm 2 n] at h
        exact h
    · rw [← C_pow, ← C_mul]
      have h := degree_d q z 0 0 n
      rw [map_zero] at h
      apply (degree_mul_le_of_le degree_C_le h).trans_lt
      rw [zero_add]
      exact WithBot.coe_lt_coe.mpr (show n < n + 2 by omega)

end LW
