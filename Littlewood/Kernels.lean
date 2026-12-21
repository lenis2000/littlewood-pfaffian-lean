module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
The Pfaffian entries and their one-variable reduction.

The proof of the bulk update uses two different origins for the boundary
parameters. The original entry is expanded around the zero-free point, and
the shifted entry around the uniform point. In these coordinates the two
perturbations involve only d = 1 - z*c + δ and e = δ' - (q*c - z).
-/

namespace LW

section PolynomialEntries
variable {F : Type} [CommRing F]

def num (q z c δ ε u v : F) : F :=
  (1 - z*u) * (1 - z*v) *
    ((1 - q) * (1 - c*u) * (1 - c*v) + (1 - c) * (q - c) * (1 - u*v)) +
  δ * ((1 - c) * (1 - z)) * ((1 - u*v) * (1 - q*u*v)) +
  ε * ((1 - u) * (1 - v)) * (1 - u*v)

def border (z c δ u : F) : F := (1 - c) * (1 - z*u) + δ * (1 - u)

def Q (q z u v : F) : F :=
  1 - (1 + q)*z + z^2 - (1 - q)*z*(u + v) + ((1 + q)*z - q*(1 + z^2))*u*v

theorem num_symm (q z c δ ε u v : F) :
    num q z c δ ε v u = num q z c δ ε u v := by
  unfold num
  rw [mul_comm v u, mul_comm (1 - z*v) (1 - z*u), mul_comm (1 - v) (1 - u),
      mul_right_comm (1 - q) (1 - c*v) (1 - c*u), mul_right_comm q v u]

theorem Q_symm (q z u v : F) : Q q z v u = Q q z u v := by
  unfold Q
  rw [add_comm v u, mul_right_comm _ v u]

theorem border_node (z c δ : F) :
    border z c δ c = (1 - c)*(1 - z*c + δ) := by
  unfold border
  ring

theorem border_uniform (z c u : F) :
    border z c (c - z) u = (1 - z) * (1 - c*u) := by
  unfold border
  ring

theorem border_zerofree (z c u : F) :
    border z c (z*c - 1) u = (1 - z) * (u - c) := by
  unfold border
  ring

theorem num_uniform (q z c u v : F) :
    num q z c (c - z) ((c - z)*(q - z*c)) u v =
      (1 - c*u) * (1 - c*v) * Q q z u v := by
  unfold num Q
  ring

theorem num_zerofree (q z c u v : F) :
    num q z c (z*c - 1) ((q*c - z)*(1 - z*c)) u v =
      (u - c) * (v - c) * Q q z u v := by
  unfold num Q
  ring

end PolynomialEntries

variable {F : Type} [Field F]

def bulk (q z c δ ε u v : F) : F :=
  (u - v) * num q z c δ ε u v / ((1 - u*v) * (1 - q*u*v))

def uniformBulk (q z u v : F) : F :=
  (u - v) * Q q z u v / ((1 - u*v) * (1 - q*u*v))

def psi (q c u : F) : F := (1 - q*c*u) / (u - c)

@[simp] theorem bulk_self (q z c δ ε u : F) : bulk q z c δ ε u u = 0 := by
  simp [bulk]

@[simp] theorem uniformBulk_self (q z u : F) : uniformBulk q z u u = 0 := by
  simp [uniformBulk]

theorem bulk_skew (q z c δ ε u v : F) :
    bulk q z c δ ε v u = -bulk q z c δ ε u v := by
  unfold bulk
  rw [num_symm q z c δ ε u v, mul_comm v u, mul_right_comm q v u,
      ← neg_sub u v, neg_mul, neg_div]

theorem uniformBulk_skew (q z u v : F) :
    uniformBulk q z v u = -uniformBulk q z u v := by
  unfold uniformBulk
  rw [Q_symm q z u v, mul_comm v u, mul_right_comm q v u, ← neg_sub u v, neg_mul, neg_div]

theorem bulk_uniform (q z c u v : F) :
    bulk q z c (c - z) ((c - z)*(q - z*c)) u v =
      (1 - c*u) * (1 - c*v) * uniformBulk q z u v := by
  unfold bulk uniformBulk
  rw [num_uniform, ← mul_div_assoc, mul_left_comm (u - v)]

theorem bulk_zerofree (q z c u v : F) :
    bulk q z c (z*c - 1) ((q*c - z)*(1 - z*c)) u v =
      (u - c) * (v - c) * uniformBulk q z u v := by
  unfold bulk uniformBulk
  rw [num_zerofree, ← mul_div_assoc, mul_left_comm (u - v)]

private theorem affine_change (n d d₀ e e₀ s t a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (n + d*s*(a*b) + e*t*a) / (a*b) =
    (n + d₀*s*(a*b) + e₀*t*a) / (a*b) + ((d-d₀)*s + (e-e₀)*t/b) := by
  field_simp
  ring

private theorem bulk_change (q z c δ ε δ₀ ε₀ u v : F)
    (ha : 1 - u*v ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    bulk q z c δ ε u v = bulk q z c δ₀ ε₀ u v +
      (u - v) * ((δ - δ₀) * ((1 - c)*(1 - z)) +
        (ε - ε₀) * ((1 - u)*(1 - v)) / (1 - q*u*v)) := by
  unfold bulk num
  rw [mul_div_assoc, affine_change _ δ δ₀ ε ε₀ _ _ _ _ ha hb, mul_add (u - v),
      ← mul_div_assoc (u - v)]

private theorem shift_perturbation (q z c δ ε δ' : F)
    (hs : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ) :
    ε - (q*c - z)*(1 - z*c) = (1 - z*c + δ) * (δ' - (q*c - z)) := by
  rw [mul_sub (1 - z*c + δ) δ', mul_comm _ δ', hs]
  ring

private theorem old_entry (q z c δ ε δ' u v : F)
    (hs : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ)
    (ha : 1 - u*v ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    bulk q z c δ ε u v =
      (u - c)*(v - c)*uniformBulk q z u v +
      (u - v)*((1 - z*c + δ)*((1 - c)*(1 - z)) +
        ((1 - z*c + δ)*(δ' - (q*c - z)))*((1 - u)*(1 - v))/(1 - q*u*v)) := by
  rw [bulk_change q z c δ ε (z*c - 1) ((q*c - z)*(1 - z*c)) u v ha hb,
      bulk_zerofree, shift_perturbation q z c δ ε δ' hs,
      show δ - (z*c - 1) = 1 - z*c + δ by ring]

private theorem new_entry (q z c δ ε δ' u v : F)
    (hs : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ)
    (ha : 1 - u*v ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    bulk q z (q*c) δ' (q*ε) u v =
      (1 - q*c*u)*(1 - q*c*v)*uniformBulk q z u v +
      (u - v)*((δ' - (q*c - z))*((1 - q*c)*(1 - z)) +
        (q*((1 - z*c + δ)*(δ' - (q*c - z))))*((1 - u)*(1 - v))/(1 - q*u*v)) := by
  rw [bulk_change q z (q*c) δ' (q*ε) (q*c - z) ((q*c - z)*(q - z*(q*c))) u v ha hb,
      bulk_uniform, show q*ε - (q*c - z)*(q - z*(q*c)) =
        q*(ε - (q*c - z)*(1 - z*c)) by ring, shift_perturbation q z c δ ε δ' hs]

private theorem old_border (z c δ u : F) :
    border z c δ u = (1 - z)*(u - c) + (1 - z*c + δ)*(1 - u) := by
  unfold border
  ring

private theorem new_border (z c δ u : F) :
    border z c δ u = (1 - z)*(1 - c*u) + (δ - (c - z))*(1 - u) := by
  unfold border
  ring

private theorem node_scale (x p a d t e w : F) (hp : p ≠ 0) :
    x * (d*(a*t) + (d*e)*(w*a)/p) = a*d/(p/x) * (t*p + e*w) := by
  rw [div_div_eq_mul_div]
  field_simp

/-- The last-column entry in eq:ks1, before solving for δ'. -/
theorem bulk_node_of_mul (q z c δ ε δ' u : F)
    (hs : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ)
    (ha : 1 - u*c ≠ 0) (hb : 1 - q*u*c ≠ 0) :
    bulk q z c δ ε u c = (1 - c)*(1 - z*c + δ)/psi q c u * border z (q*c) δ' u := by
  rw [old_entry q z c δ ε δ' u c hs ha hb, sub_self, mul_zero, zero_mul, zero_add,
      new_border, psi, mul_right_comm q c u]
  exact node_scale _ _ _ _ _ _ _ hb

theorem bulk_node (q z c δ ε u : F) (hd : 1 - z*c + δ ≠ 0)
    (ha : 1 - u*c ≠ 0) (hb : 1 - q*u*c ≠ 0) :
    bulk q z c δ ε u c = (1 - c)*(1 - z*c + δ)/psi q c u *
      border z (q*c) ((ε + (q*c - z)*δ)/(1 - z*c + δ)) u :=
  bulk_node_of_mul _ _ _ _ _ _ _ (div_mul_cancel₀ _ hd) ha hb

-- Collect the two linear terms and the bilinear term in the skew update.
private theorem skew_update (x y p r i j a s t d e u v m b w q : F)
    (hi : i*x = p) (hj : j*y = r) (ha : u*y - v*x = -(w*a))
    (hs : p*v - r*u = w*s) (hq : w*(i*j)/b + (i-j) = w*q/b) :
    p*r*m + w*(e*(s*t) + (q*(d*e))*(u*v)/b) =
    i*j*(x*y*m + w*(d*(a*t) + (d*e)*(u*v)/b)) +
    i*(t*x+d*u)*(t*r+e*v) - j*(t*y+d*v)*(t*p+e*u) := by
  calc
    _ = (i*x)*(j*y)*m + t*e*(p*v-r*u) +
        d*t*(i*j)*(w*a+(u*y-v*x)) + d*e*(u*v)*(w*(i*j)/b + (i-j)) := by
          rw [hi, hj, hs, ha, hq]
          ring
    _ = _ := by
          rw [← hi, ← hj]
          ring

private theorem psi_difference (q c u v : F) (hu : u - c ≠ 0)
    (hv : v - c ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    (u-v)*(psi q c u * psi q c v)/(1-q*u*v) + (psi q c u - psi q c v) =
      (u-v)*q/(1-q*u*v) := by
  apply (mul_right_inj' hb).mp
  rw [mul_add, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb]
  unfold psi
  field_simp
  ring

/-- The bulk update in eq:ks2, assuming only the cleared shift equation. -/
theorem bulk_shift_of_mul (q z c δ ε δ' u v : F)
    (hs : δ' * (1 - z*c + δ) = ε + (q*c - z)*δ)
    (hu : u - c ≠ 0) (hv : v - c ≠ 0) (ha : 1 - u*v ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    bulk q z (q*c) δ' (q*ε) u v =
      psi q c u * psi q c v * bulk q z c δ ε u v +
      psi q c u * border z c δ u * border z (q*c) δ' v -
      psi q c v * border z c δ v * border z (q*c) δ' u := by
  rw [new_entry q z c δ ε δ' u v hs ha hb, old_entry q z c δ ε δ' u v hs ha hb,
      old_border z c δ u, old_border z c δ v, new_border z (q*c) δ' u, new_border z (q*c) δ' v]
  apply skew_update
  · exact div_mul_cancel₀ _ hu
  · exact div_mul_cancel₀ _ hv
  · ring
  · ring
  · exact psi_difference q c u v hu hv hb

theorem bulk_shift (q z c δ ε u v : F) (hd : 1 - z*c + δ ≠ 0)
    (hu : u - c ≠ 0) (hv : v - c ≠ 0) (ha : 1 - u*v ≠ 0) (hb : 1 - q*u*v ≠ 0) :
    let δ' := (ε + (q*c - z)*δ)/(1 - z*c + δ)
    bulk q z (q*c) δ' (q*ε) u v =
      psi q c u * psi q c v * bulk q z c δ ε u v +
      psi q c u * border z c δ u * border z (q*c) δ' v -
      psi q c v * border z c δ v * border z (q*c) δ' u :=
  bulk_shift_of_mul _ _ _ _ _ _ _ _ (div_mul_cancel₀ _ hd) hu hv ha hb

section Interpolation
open Polynomial

@[simp] theorem eval_num (q z c δ ε u v : F[X]) (x : F) :
    (num q z c δ ε u v).eval x =
      num (q.eval x) (z.eval x) (c.eval x) (δ.eval x) (ε.eval x) (u.eval x) (v.eval x) := by
  simp only [num, eval_add, eval_sub, eval_mul, eval_one]

@[simp] theorem eval_border (z c δ u : F[X]) (x : F) :
    (border z c δ u).eval x = border (z.eval x) (c.eval x) (δ.eval x) (u.eval x) := by
  simp only [border, eval_add, eval_sub, eval_mul, eval_one]

@[simp] theorem eval_Q (q z u v : F[X]) (x : F) :
    (Q q z u v).eval x = Q (q.eval x) (z.eval x) (u.eval x) (v.eval x) := by
  simp only [Q, eval_add, eval_sub, eval_mul, eval_one, eval_pow]

/-- Only the boundary parameters vary in the interpolation argument. -/
noncomputable def bulkPoly (q z : F) (c δ ε : F[X]) (u v : F) : F[X] :=
  C ((u - v) / ((1 - u*v) * (1 - q*u*v))) * num (C q) (C z) c δ ε (C u) (C v)

@[simp] theorem eval_bulkPoly (q z : F) (c δ ε : F[X]) (u v x : F) :
    (bulkPoly q z c δ ε u v).eval x = bulk q z (c.eval x) (δ.eval x) (ε.eval x) u v := by
  simp only [bulkPoly, eval_mul, eval_num, eval_C, bulk, div_mul_eq_mul_div]

theorem natDegree_border (z δ u : F) :
    (border (C z) X (C δ) (C u)).natDegree ≤ 1 := by
  unfold border
  compute_degree!

theorem natDegree_border_sub (z δ δ' u : F) :
    (border (C z) X (C δ) (C u) - border (C z) X (C δ') (C u)).natDegree ≤ 0 := by
  unfold border
  rw [add_sub_add_left_eq_sub]
  compute_degree!

theorem natDegree_bulkPoly (q z δ ε u v : F) :
    (bulkPoly q z X (C δ) (C ε) u v).natDegree ≤ 2 := by
  unfold bulkPoly num
  compute_degree!

theorem natDegree_bulkPoly_sub (q z δ ε δ' ε' u v : F) :
    (bulkPoly q z X (C δ) (C ε) u v -
     bulkPoly q z X (C δ') (C ε') u v).natDegree ≤ 1 := by
  unfold bulkPoly num
  rw [← mul_sub, add_sub_add_comm, add_sub_add_left_eq_sub]
  compute_degree!

end Interpolation

end LW
