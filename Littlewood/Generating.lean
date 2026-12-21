module

public import Littlewood.ExplicitWeights
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
The column generating functions in a formal variable X. Coefficients
can be in a field of rational functions or in a power series ring in q.
-/
namespace LW.Generating
open PowerSeries
noncomputable section
variable {R : Type} [CommRing R]

def qPoch (a q : R) (m : ℕ) : R := ∏ i ∈ Finset.range m, (1-a*q^i)

def ecoeff (q s : R) (m : ℕ) : R :=
  qPoch (-s) q m * Ring.inverse (qPoch q q m)

def hcoeff (q z s : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range (m+1), ecoeff q s j * ecoeff q s (m-j) * (-z)^(m-j)

def E (q s t : R) : R⟦X⟧ := mk fun m => ecoeff q s m * t^m
def hSeries (q z s : R) : R⟦X⟧ := mk (hcoeff q z s)

theorem H_coeff {F : Type} [Field F] (q z s : F) (m : ℕ) :
    hcoeff q z s m = H q z s m := by
  rw [hcoeff, H]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ecoeff, Ring.inverse_eq_inv, ← div_eq_mul_inv, div_mul_div_comm]
  rfl

theorem E_coeff {F : Type} [Field F] (q s : F) (m : ℕ) :
    coeff m (E q s 1) = poch (-s) q m / poch q q m := by
  rw [E, coeff_mk, one_pow, mul_one, ecoeff, Ring.inverse_eq_inv, div_eq_mul_inv]
  rfl

theorem E_rescale (q s t : R) : E q s t = rescale t (E q s 1) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_rescale, E, E, coeff_mk, coeff_mk, one_pow, mul_one, mul_comm]

theorem H_factor (q z s : R) : hSeries q z s = E q s 1 * E q s (-z) := by
  apply PowerSeries.ext
  intro m
  rw [hSeries, coeff_mk, hcoeff, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [E, coeff_mk, one_pow, mul_one, mul_assoc]

theorem H_generating {F : Type} [Field F] (q z s : F) :
    mk (H q z s) = E q s 1 * rescale (-z) (E q s 1) := by
  rw [← E_rescale, ← H_factor, hSeries, funext (H_coeff q z s)]

theorem qPoch_succ (a q : R) (m : ℕ) :
    qPoch a q (m+1) = qPoch a q m * (1-a*q^m) := Finset.prod_range_succ _ _

theorem ecoeff_step (q s : R) (hq : ∀ n, IsUnit (qPoch q q n)) (m : ℕ) :
    (1-q^(m+1))*ecoeff q s (m+1) = (1+s*q^m)*ecoeff q s m := by
  apply (hq m).mul_left_cancel
  rw [← mul_assoc, pow_succ', ← qPoch_succ, mul_left_comm _ (1+s*q^m), ecoeff, ecoeff,
      mul_left_comm, mul_left_comm (qPoch q q m), Ring.mul_inverse_cancel _ (hq _),
      Ring.mul_inverse_cancel _ (hq _), mul_one, mul_one, qPoch_succ, neg_mul, sub_neg_eq_add,
      mul_comm]

theorem E_functional (q s t : R) (hq : ∀ n, IsUnit (qPoch q q n)) :
    (1-C t*X)*E q s t = (1+C (s*t)*X)*E q s (t*q) := by
  rw [sub_mul, add_mul, one_mul, one_mul, mul_assoc, mul_assoc]
  apply PowerSeries.ext
  intro m
  cases m with
  | zero =>
    rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_zero_X_mul, coeff_zero_X_mul]
    simp [E]
  | succ m =>
    rw [map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
    simp only [E, coeff_mk, mul_pow]
    linear_combination t^(m+1) * ecoeff_step q s hq m

/-- Equation E14 in the rational-function coefficient field. -/
theorem E14 {F : Type} [Field F] (q s : F) (hp : ∀ m, poch q q m ≠ 0) :
    (1-X)*E q s 1 = (1+C s*X)*rescale q (E q s 1) := by
  have hq : ∀ n, IsUnit (qPoch q q n) := fun n => isUnit_iff_ne_zero.mpr (hp n)
  rw [← E_rescale]
  simpa using E_functional q s 1 hq

theorem E_rescale_mul (q s t r : R) : rescale r (E q s t) = E q s (t*r) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_rescale, E, E, coeff_mk, coeff_mk, mul_pow]
  ring

theorem H_functional (q z s : R) (hq : ∀ m, IsUnit (qPoch q q m)) :
    (1-X)*(1+C z*X)*hSeries q z s =
      (1+C s*X)*(1-C (s*z)*X)*rescale q (hSeries q z s) := by
  have he := congrArg₂ (· * ·) (E_functional q s 1 hq) (E_functional q s (-z) hq)
  rw [H_factor, map_mul (rescale q), E_rescale_mul, E_rescale_mul, mul_mul_mul_comm,
      mul_mul_mul_comm (1+C s*X)]
  simpa only [map_one, one_mul, mul_one, map_neg, neg_mul, sub_neg_eq_add, mul_neg,
    ← sub_eq_add_neg] using he

theorem W_functional (a s : R) (hq : ∀ m, IsUnit (qPoch (a^2) (a^2) m)) :
    (1-X)*hSeries (a^2) (-a) s = (1+C s*X)*rescale a (hSeries (a^2) (-a) s) := by
  have he := E_functional (a^2) s 1 hq
  rw [map_one, one_mul, mul_one, one_mul] at he
  rw [H_factor, neg_neg, map_mul, E_rescale_mul, E_rescale_mul, one_mul, ← sq,
    ← mul_assoc, he, mul_assoc, mul_comm (E (a^2) s (a^2))]

end
end LW.Generating
