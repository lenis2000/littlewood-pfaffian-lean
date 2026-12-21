module

public import Littlewood.Generating

@[expose] public section
/-!
Coefficientwise meaning of the q-products in eq:Hexplicit. A finite
product through exponent n−1 gives all coefficients of q-degree below n,
simultaneously in all degrees of the column variable X.
-/
namespace LW.Generating
open PowerSeries
noncomputable section
variable {R : Type} [CommRing R]

/-- The product (t X;q)ₙ. -/
def finite (q t : R) (n : ℕ) : R⟦X⟧ := ∏ i ∈ Finset.range n, (1-C (t*q^i)*X)

theorem finite_succ (q t : R) (n : ℕ) :
    finite q t (n+1) = finite q t n * (1-C (t*q^n)*X) := Finset.prod_range_succ _ _

theorem finite_unit (q t : R) (n : ℕ) : IsUnit (finite q t n) := by
  induction n with
  | zero => simp [finite]
  | succ n ih =>
    rw [finite_succ]
    refine ih.mul ?_
    apply (MvPowerSeries.isUnit_iff_constantCoeff (σ := Unit) (R := R)).mpr
    change IsUnit (constantCoeff (1-C (t*q^n)*X))
    simp

theorem E_iterate (q s t : R) (hq : ∀ m, IsUnit (qPoch q q m)) (n : ℕ) :
    finite q t n * E q s t = finite q (-s*t) n * E q s (t*q^n) := by
  induction n with
  | zero => simp [finite]
  | succ n ih =>
    have he : 1-C (-s*t*q^n)*X = 1+C (s*(t*q^n))*X := by
      rw [neg_mul, neg_mul, map_neg, neg_mul, sub_neg_eq_add, mul_assoc]
    rw [finite_succ, finite_succ, he, mul_right_comm, ih, mul_right_comm,
      mul_assoc, E_functional _ _ _ hq, pow_succ, mul_assoc t, mul_assoc (finite _ _ _)]

private theorem tail_dvd (q s t : R) (n : ℕ) :
    C (q^n) ∣ E q s (t*q^n) - 1 := by
  refine ⟨mk (fun m => if m = 0 then 0 else ecoeff q s m*t^m*(q^n)^(m-1)), ?_⟩
  apply PowerSeries.ext
  intro m
  rw [map_sub, coeff_C_mul, E, coeff_mk, coeff_mk, coeff_one]
  cases m with
  | zero => simp [ecoeff, qPoch, Ring.inverse_one]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, sub_zero, Nat.add_sub_cancel, mul_pow,
      pow_succ (q^n)]
    ring

/-- The quotient of the two numerator factors by the two denominator
factors in the n-term product. Both denominator factors have constant term 1. -/
def Hproduct (q z s : R) (n : ℕ) : R⟦X⟧ :=
  (finite q (-s) n * finite q (s*z) n) *
    Ring.inverse (finite q 1 n * finite q (-z) n)

theorem Hproduct_exact (q z s : R) (hq : ∀ m, IsUnit (qPoch q q m)) (n : ℕ) :
    hSeries q z s = Hproduct q z s n * (E q s (1*q^n) * E q s (-z*q^n)) := by
  have hu := (finite_unit q 1 n).mul (finite_unit q (-z) n)
  apply hu.mul_left_cancel
  rw [H_factor, mul_mul_mul_comm, E_iterate q s 1 hq, E_iterate q s (-z) hq,
    neg_mul_neg, mul_one, mul_mul_mul_comm, Hproduct]
  rw [← mul_assoc (finite q 1 n * finite q (-z) n),
    mul_left_comm (finite q 1 n * finite q (-z) n), Ring.mul_inverse_cancel _ hu, mul_one]

theorem Hproduct_dvd (q z s : R) (hq : ∀ m, IsUnit (qPoch q q m)) (n : ℕ) :
    C (q^n) ∣ hSeries q z s - Hproduct q z s n := by
  rw [Hproduct_exact q z s hq n]
  have he (a x y : R⟦X⟧) : a*(x*y)-a = a*((x-1)*y+(y-1)) := by ring
  rw [he]
  exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left (tail_dvd q s 1 n) _)
    (tail_dvd q s (-z) n)) _

/-- The finite product computes every generating function coefficient modulo qⁿ. -/
theorem Hproduct_mod (q z s : R) (hq : ∀ m, IsUnit (qPoch q q m)) (n m : ℕ) :
    q^n ∣ hcoeff q z s m - coeff m (Hproduct q z s n) := by
  obtain ⟨r,hr⟩ := Hproduct_dvd q z s hq n
  refine ⟨coeff m r, ?_⟩
  have h := congrArg (coeff m) hr
  rwa [map_sub, hSeries, coeff_mk, coeff_C_mul] at h

theorem qPoch_X_unit (m : ℕ) : IsUnit (qPoch (X : R⟦X⟧) X m) := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [qPoch_succ]
    refine ih.mul ?_
    apply (MvPowerSeries.isUnit_iff_constantCoeff (σ := Unit) (R := R)).mpr
    change IsUnit (constantCoeff (1-X*X^m))
    simp

/-- Taking the coefficient ring itself to be a formal series ring in q
gives the infinite-product identity coefficient by coefficient. -/
theorem Hexplicit (z s : R⟦X⟧) (m j n : ℕ) (hj : j < n) :
    coeff j (hcoeff X z s m) =
      coeff j (coeff m (Hproduct X z s n)) := by
  have h := X_pow_dvd_iff.mp (Hproduct_mod X z s qPoch_X_unit n m) j hj
  rwa [map_sub, sub_eq_zero] at h

variable {F : Type} [Field F]

theorem map_hcoeff (f : R →+* F) (q z s : R) (hq : ∀ m, IsUnit (qPoch q q m)) (m : ℕ) :
    f (hcoeff q z s m) = H (f q) (f z) (f s) m := by
  have hmap (a : R) (n : ℕ) : f (qPoch a q n) = qPoch (f a) (f q) n := by
    simp only [qPoch, map_prod, map_sub, map_one, map_mul, map_pow]
  have he (n : ℕ) : f (ecoeff q s n) = ecoeff (f q) (f s) n := by
    have hinv : f (Ring.inverse (qPoch q q n)) = (qPoch (f q) (f q) n)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmap, ← map_mul, Ring.inverse_mul_cancel _ (hq n), map_one]
    rw [ecoeff, map_mul, hmap, map_neg, hinv, ecoeff, Ring.inverse_eq_inv]
  rw [← H_coeff, hcoeff, hcoeff]
  simp only [map_sum, map_mul, he, map_pow, map_neg]

/-- The doubly formal product, using the first stable cutoff for each
q-coefficient. Hexplicit proves independence of all later cutoffs. -/
def infiniteProduct (z s : R⟦X⟧) : PowerSeries (PowerSeries R) :=
  mk fun m => mk fun j => coeff j (coeff m (Hproduct X z s (j+1)))

theorem Hproduct_limit (z s : R⟦X⟧) : infiniteProduct z s = hSeries X z s := by
  apply PowerSeries.ext
  intro m
  rw [infiniteProduct, hSeries, coeff_mk, coeff_mk]
  apply PowerSeries.ext
  intro j
  rw [coeff_mk, Hexplicit z s m j (j+1) (Nat.lt_succ_self _)]

/-- The formal product becomes exactly the column generating series in
the field containing the q-series coefficients. -/
theorem Hexplicit_field (f : R⟦X⟧ →+* F) (z s : R⟦X⟧) :
    mk (H (f X) (f z) (f s)) = PowerSeries.map f (infiniteProduct z s) := by
  rw [Hproduct_limit]
  apply PowerSeries.ext
  intro m
  rw [coeff_mk, coeff_map, hSeries, coeff_mk, map_hcoeff f X z s qPoch_X_unit]

end
end LW.Generating
