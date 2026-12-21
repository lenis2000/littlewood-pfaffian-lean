module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Recurrences and specializations of the column weights. -/
namespace LW
variable {F G : Type*} [CommRing F] [CommRing G]

private theorem twoStep {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1)
    (step : ∀ n, P n → P (n + 1) → P (n + 2)) (n : ℕ) : P n := by
  suffices P n ∧ P (n + 1) from this.1
  induction n with
  | zero => exact ⟨h₀, h₁⟩
  | succ n ih => exact ⟨ih.2, step n ih.1 ih.2⟩

/-- The boundary weight before division by the q-factorial, eq:drec. -/
def d (q z c δ ε : F) : ℕ → F
  | 0 => 1
  | 1 => 1 - z * c + δ
  | n + 2 =>
    (1 - z) * (1 + c * q^(n+1)) * d q z c δ ε (n+1) +
      ((z - c * q^(n+1)) * (1 - z * c * q^n) + ε * q^n) * d q z c δ ε n

@[simp] theorem d_zero (q z c δ ε : F) : d q z c δ ε 0 = 1 := by rw [d]

@[simp] theorem d_one (q z c δ ε : F) : d q z c δ ε 1 = 1 - z * c + δ := by rw [d]

theorem d_rec (q z c δ ε : F) (n : ℕ) :
    d q z c δ ε (n+2) =
      (1 - z) * (1 + c * q^(n+1)) * d q z c δ ε (n+1) +
      ((z - c * q^(n+1)) * (1 - z * c * q^n) + ε * q^n) * d q z c δ ε n := by
  rw [d]

/-- The normalized uniform weight (q;q)ₙ Hₙ from the recurrence eq:H15. -/
def Hnorm (q z c : F) : ℕ → F
  | 0 => 1
  | 1 => (1 - z) * (1 + c)
  | n + 2 =>
    (1 - z) * (1 + c * q^(n+1)) * Hnorm q z c (n+1) +
      z * (1 - q^(n+1)) * (1 - c^2 * q^n) * Hnorm q z c n

@[simp] theorem Hnorm_zero (q z c : F) : Hnorm q z c 0 = 1 := by rw [Hnorm]

@[simp] theorem Hnorm_one (q z c : F) :
    Hnorm q z c 1 = (1 - z) * (1 + c) := by rw [Hnorm]

theorem Hnorm_rec (q z c : F) (n : ℕ) :
    Hnorm q z c (n+2) =
      (1 - z) * (1 + c * q^(n+1)) * Hnorm q z c (n+1) +
      z * (1 - q^(n+1)) * (1 - c^2 * q^n) * Hnorm q z c n := by
  rw [Hnorm]

/-- This includes evaluation at a point by taking φ to be Polynomial.evalRingHom. -/
theorem map_d (φ : F →+* G) (q z c δ ε : F) (n : ℕ) :
    φ (d q z c δ ε n) = d (φ q) (φ z) (φ c) (φ δ) (φ ε) n := by
  induction n using twoStep with
  | h₀ => simp
  | h₁ => simp
  | step n ih ih' =>
    rw [d_rec, d_rec (φ q)]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, ih', ih]

theorem map_Hnorm (φ : F →+* G) (q z c : F) (n : ℕ) :
    φ (Hnorm q z c n) = Hnorm (φ q) (φ z) (φ c) n := by
  induction n using twoStep with
  | h₀ => simp
  | h₁ => simp
  | step n ih ih' =>
    rw [Hnorm_rec, Hnorm_rec (φ q)]
    simp only [map_add, map_mul, map_sub, map_pow, map_one, ih', ih]

/-- Polynomial form of the shift, with the new parameter specified implicitly. -/
theorem dshift_mul (q z c δ ε δ' : F) (n : ℕ)
    (h : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ) :
    d q z (q*c) δ' (q*ε) n * (1 - z*c + δ) = d q z c δ ε (n+1) := by
  induction n using twoStep with
  | h₀ => simp
  | h₁ =>
    rw [d_rec, d_one, d_one, d_zero, add_mul, h]
    ring
  | step n ih ih' =>
    rw [d_rec q z (q*c), d_rec q z c δ ε (n+1), add_mul, mul_assoc, ih',
      mul_assoc _ (d q z (q*c) δ' (q*ε) n), ih]
    simp only [pow_succ]
    ring

theorem dshift {K : Type*} [Field K] (q z c δ ε : K) (n : ℕ) (h : 1 - z*c + δ ≠ 0) :
    d q z (q*c) ((ε + (q*c - z)*δ)/(1 - z*c + δ)) (q*ε) n =
      d q z c δ ε (n+1) / (1 - z*c + δ) := by
  apply (eq_div_iff h).2
  exact dshift_mul _ _ _ _ _ _ _ (div_mul_cancel₀ _ h)

theorem d_poch (q z c : F) (n : ℕ) :
    d q z c 0 0 n = ∏ i ∈ Finset.range n, (1 - z*c*q^i) := by
  induction n using twoStep with
  | h₀ => simp
  | h₁ => simp
  | step n ih ih' =>
    rw [d_rec, ih', ih, Finset.prod_range_succ _ (n+1), Finset.prod_range_succ _ n]
    simp only [pow_succ]
    ring

theorem d_zerofree (q z c : F) (n : ℕ) :
    d q z c (z*c - 1) ((q*c - z)*(1 - z*c)) (n+1) = 0 := by
  induction n using twoStep with
  | h₀ => rw [d_one]; ring
  | h₁ => rw [d_rec, d_one, d_zero]; ring
  | step n ih ih' =>
    rw [d_rec q z c _ _ (n+1), ih', ih, mul_zero, mul_zero, add_zero]

theorem d_uniform (q z c : F) (n : ℕ) :
    d q z c (c-z) ((c-z)*(q-z*c)) n = Hnorm q z c n := by
  induction n using twoStep with
  | h₀ => simp
  | h₁ => rw [d_one, Hnorm_one]; ring
  | step n ih ih' =>
    rw [d_rec, Hnorm_rec, ih', ih]
    simp only [pow_succ]
    ring

end LW
