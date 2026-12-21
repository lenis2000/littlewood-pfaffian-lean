import Littlewood.Kernels
import Littlewood.Special

/-!
The boundary curve and the entrywise comparisons in the specializations.
The Fischer–Gangl calculation expands around the uniform curve point θ = 1.
The changes in both boundary parameters have the factor (θ-1)(a-c/θ).
-/

namespace LW

variable {F : Type} [Field F]

def deltaTheta (z c θ : F) : F := c/θ - z*θ
def epsTheta (q z c θ : F) : F := deltaTheta z c θ * (q*θ - z*c/θ)

theorem theta_one (q z c : F) :
    deltaTheta z c 1 = c-z ∧ epsTheta q z c 1 = (c-z)*(q-z*c) := by
  simp [epsTheta, deltaTheta]

theorem theta_vanish (q z θ : F) (hθ : θ ≠ 0) :
    deltaTheta z (z*θ^2) θ = 0 ∧ epsTheta q z (z*θ^2) θ = 0 := by
  have hd : deltaTheta z (z*θ^2) θ = 0 := by
    rw [deltaTheta, sub_eq_zero, div_eq_iff hθ, sq, mul_assoc]
  simp only [hd, epsTheta, zero_mul, and_self]

theorem epsTheta_eq (q z c θ : F) (hθ : θ ≠ 0) :
    epsTheta q z c θ = q*c + z^2*c - z*c^2/θ^2 - z*q*θ^2 := by
  unfold epsTheta deltaTheta
  field_simp
  ring

theorem d_theta (q z c θ : F) (hθ : θ ≠ 0) :
    d q z c (deltaTheta z c θ) (epsTheta q z c θ) = dSlice q z (c/θ) θ :=
  (dSlice_eq q z c θ hθ).symm

theorem d_theta_one (q z c θ : F) (hθ : θ ≠ 0) :
    d q z c (deltaTheta z c θ) (epsTheta q z c θ) 1 = (1+c/θ)*(1-z*θ) := by
  rw [d_theta q z c θ hθ, dSlice_one]

theorem d_theta_rec (q z c θ : F) (hθ : θ ≠ 0) (m : ℕ) :
    let f := d q z c (deltaTheta z c θ) (epsTheta q z c θ)
    f (m+2) = (1-z)*(1+c*q^(m+1))*f (m+1) +
      z*(1-c^2/θ^2*q^m)*(1-θ^2*q^(m+1))*f m := by
  dsimp only
  rw [d_theta q z c θ hθ, dSlice_rec, div_mul_cancel₀ _ hθ, div_pow]

def mainK (q c u v : F) : F :=
  (1-q)*(1-c*u)*(1-c*v) + (1-c)*(q-c)*(1-u*v)

def mainBulk (q c u v : F) : F :=
  (u-v)*mainK q c u v / ((1-u*v)*(1-q*u*v))

theorem bulk_main (q z c u v : F) :
    bulk q z c 0 0 u v = (1-z*u)*(1-z*v)*mainBulk q c u v := by
  simp only [bulk, num, zero_mul, add_zero, mainBulk, mainK]
  rw [← mul_div_assoc, mul_left_comm (u-v)]

theorem border_main (z c u : F) : border z c 0 u = (1-z*u)*(1-c) := by
  rw [border, zero_mul, add_zero, mul_comm]

section Gavrilova

def gavK (q c γ u v : F) : F :=
  (1-q)*(1-c*u)*(1-c*v) + (1-γ)*(q-c^2/γ)*(1-u*v)

def gavBulk (q c γ u v : F) : F :=
  (u-v)*gavK q c γ u v / ((1-u*v)*(1-q*u*v))

theorem gavK_self (q c u v : F) : gavK q c c u v = mainK q c u v := by
  by_cases hc : c = 0
  · simp [gavK, mainK, hc]
  rw [gavK, mainK, sq, mul_div_cancel_right₀ _ hc]

/-- At z = 1, δ affects only the odd weights and the border. With δ = c
both have initial factor 1, even when the θ-curve has a vanishing border. -/
def gavEps (q c γ : F) : F := (1-γ)*(q-c^2/γ) - (1-c)*(q-c)

theorem epsTheta_gav (q c θ : F) (hθ : θ ≠ 0) :
    epsTheta q 1 c θ = gavEps q c (θ^2) := by
  rw [epsTheta_eq q 1 c θ hθ, gavEps]
  field_simp
  ring

private theorem d_gamma_rec (q c γ : F) (hγ : γ ≠ 0) (m : ℕ) :
    d q 1 c c (gavEps q c γ) (m+2) =
      (1-c^2/γ*q^m)*(1-γ*q^(m+1))*d q 1 c c (gavEps q c γ) m := by
  rw [d_rec, sub_self, zero_mul, zero_mul, zero_add, pow_succ]
  congr 1
  unfold gavEps
  field_simp
  ring

theorem d_gamma_even (q c γ : F) (hγ : γ ≠ 0) (k : ℕ) :
    d q 1 c c (gavEps q c γ) (2*k) =
      poch (c^2/γ) (q^2) k * poch (γ*q) (q^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, d_gamma_rec q c γ hγ, ih, poch_succ, poch_succ, pow_succ, pow_mul]
    ring

theorem d_gamma_odd (q c γ : F) (hγ : γ ≠ 0) (k : ℕ) :
    d q 1 c c (gavEps q c γ) (2*k+1) =
      poch (c^2/γ*q) (q^2) k * poch (γ*q^2) (q^2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, d_gamma_rec q c γ hγ, ih, poch_succ, poch_succ]
    simp only [pow_succ, pow_mul]
    ring

theorem num_gamma (q c γ δ u v : F) :
    num q 1 c δ (gavEps q c γ) u v = (1-u)*(1-v)*gavK q c γ u v := by
  rw [num, gavEps, gavK]
  simp only [one_mul, sub_self, mul_zero, zero_mul, add_zero]
  ring

theorem d_gav_even (q c θ : F) (hθ : θ ≠ 0) (k : ℕ) :
    d q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) (2*k) =
      poch (c^2/θ^2) (q^2) k * poch (θ^2*q) (q^2) k := by
  rw [d_theta q _ c θ hθ, dSlice_one_even, div_pow]

theorem d_gav_odd (q c θ : F) (hθ : θ ≠ 0) (k : ℕ) :
    d q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) (2*k+1) =
      (1+c/θ)*(1-θ) * poch (c^2/θ^2*q) (q^2) k * poch (θ^2*q^2) (q^2) k := by
  rw [d_theta q _ c θ hθ, dSlice_one_odd, div_pow]

theorem num_gav (q c θ u v : F) (hθ : θ ≠ 0) :
    num q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) u v =
      (1-u)*(1-v)*gavK q c (θ^2) u v := by
  rw [epsTheta_gav q c θ hθ, num_gamma]

theorem bulk_gav (q c θ u v : F) (hθ : θ ≠ 0) :
    bulk q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) u v =
      (1-u)*(1-v)*gavBulk q c (θ^2) u v := by
  rw [bulk, num_gav q c θ u v hθ, gavBulk, ← mul_div_assoc, mul_left_comm (u-v)]

theorem border_gav (c θ u : F) (hθ : θ ≠ 0) :
    border 1 c (deltaTheta 1 c θ) u = (1-u)*((1+c/θ)*(1-θ)) := by
  simp only [border, deltaTheta, one_mul]
  field_simp
  ring

end Gavrilova

section FischerGangl

def fgM (a u v : F) : F := (1+a^2)*(1-a*u*v) + (u+v)*(a-a^2)

def fgAux (a b θ u v : F) : F :=
  (1+a)*(1+b)*(1+a^2*θ*u*v) + (1+θ)*(a^2-b)*(1-a*u*v) - (1+θ)*a*(a+b)*(u+v)

def fgCorrection (a c θ u v : F) : F :=
  ((a-c/θ)*(1-u*v)/((1+a)*(1-c*u)*(1-c*v))) * fgAux a (c/θ) θ u v

def fgBorder (a c θ u : F) : F :=
  1 + (θ-1)*((a-c/θ)*(1-u)/((1+a)*(1-c*u)))

def fgBulk (a c θ u v : F) : F :=
  (u-v)*(fgM a u v + (θ-1)*fgCorrection a c θ u v) /
    ((1+a)*((1-u*v)*(1-a^2*u*v)))

theorem d_fg (a c θ : F) (hθ : θ ≠ 0) (m : ℕ) :
    d (a^2) (-a) c (deltaTheta (-a) c θ) (epsTheta (a^2) (-a) c θ) m =
      poch (-θ*a) a m * poch (-(c/θ)) a m := by
  rw [d_theta _ _ c θ hθ, dSlice_neg]

theorem Q_neg (a u v : F) : Q (a^2) (-a) u v = (1+a)*fgM a u v := by
  unfold Q fgM
  ring

private theorem delta_fg (a c θ : F) (hθ : θ ≠ 0) :
    deltaTheta (-a) c θ = (c - -a) + (θ-1)*(a-c/θ) := by
  unfold deltaTheta
  field_simp
  ring

private theorem eps_fg (a c θ : F) (hθ : θ ≠ 0) :
    epsTheta (a^2) (-a) c θ =
      (c - -a)*(a^2 - -a*c) + (θ-1)*(a-c/θ)*a*(1+θ)*(a+c/θ) := by
  unfold epsTheta deltaTheta
  field_simp
  ring

private theorem fgAux_factored (a c θ u v : F) (hθ : θ ≠ 0) :
    fgAux a (c/θ) θ u v =
      (1-c)*(1+a)*(1-a^2*u*v) + a*(1+θ)*(a+c/θ)*(1-u)*(1-v) := by
  unfold fgAux
  field_simp
  ring

private theorem num_fg_add (a c θ u v : F) (hθ : θ ≠ 0) :
    num (a^2) (-a) c (deltaTheta (-a) c θ) (epsTheta (a^2) (-a) c θ) u v =
      (1+a)*(1-c*u)*(1-c*v)*fgM a u v + (θ-1)*((a-c/θ)*(1-u*v))*fgAux a (c/θ) θ u v := by
  have diff (q z d₀ e₀ d₁ e₁ : F) :
      num q z c (d₀+d₁) (e₀+e₁) u v =
        num q z c d₀ e₀ u v +
        (d₁*((1-c)*(1-z))*((1-u*v)*(1-q*u*v)) + e₁*((1-u)*(1-v))*(1-u*v)) := by
    unfold num
    rw [add_mul d₀, add_mul e₀, add_mul, add_mul]
    ac_rfl
  rw [delta_fg a c θ hθ, eps_fg a c θ hθ, diff, num_uniform, Q_neg,
      fgAux_factored a c θ u v hθ]
  ring

theorem num_fg (a c θ u v : F) (hθ : θ ≠ 0) (ha : 1+a ≠ 0)
    (hu : 1-c*u ≠ 0) (hv : 1-c*v ≠ 0) :
    num (a^2) (-a) c (deltaTheta (-a) c θ) (epsTheta (a^2) (-a) c θ) u v =
      (1+a)*(1-c*u)*(1-c*v)*(fgM a u v + (θ-1)*fgCorrection a c θ u v) := by
  rw [num_fg_add a c θ u v hθ, fgCorrection]
  have h := mul_ne_zero (mul_ne_zero ha hu) hv
  rw [mul_add ((1+a)*(1-c*u)*(1-c*v)), mul_left_comm _ (θ-1), ← mul_assoc _ (_ / _),
      mul_div_cancel₀ _ h, mul_assoc (θ-1)]

theorem border_fg (a c θ u : F) (hθ : θ ≠ 0) (ha : 1+a ≠ 0) (hu : 1-c*u ≠ 0) :
    border (-a) c (deltaTheta (-a) c θ) u = (1+a)*(1-c*u)*fgBorder a c θ u := by
  rw [border, delta_fg a c θ hθ, add_mul (c - -a), ← add_assoc]
  have h := border_uniform (-a) c u
  rw [border, sub_neg_eq_add 1 a] at h
  rw [h, fgBorder, mul_add, mul_one, mul_left_comm _ (θ-1), mul_div_cancel₀ _ (mul_ne_zero ha hu),
      mul_assoc (θ-1)]

theorem bulk_fg (a c θ u v : F) (hθ : θ ≠ 0) (ha : 1+a ≠ 0)
    (hu : 1-c*u ≠ 0) (hv : 1-c*v ≠ 0) :
    bulk (a^2) (-a) c (deltaTheta (-a) c θ) (epsTheta (a^2) (-a) c θ) u v =
      ((1+a)*(1-c*u))*((1+a)*(1-c*v))*fgBulk a c θ u v := by
  rw [bulk, num_fg a c θ u v hθ ha hu hv, fgBulk, ← mul_div_assoc,
      ← mul_div_mul_left _ _ ha]
  congr 1
  ring

end FischerGangl

def schurK (u v : F) : F := (u-v)/(1-u*v)

theorem Q_zero (q u v : F) : Q q 0 u v = 1-q*u*v := by
  unfold Q
  ring

theorem uniformBulk_zero (q u v : F) (h : 1-q*u*v ≠ 0) :
    uniformBulk q 0 u v = schurK u v := by
  rw [uniformBulk, Q_zero, mul_div_mul_right _ _ h, schurK]

theorem mainBulk_zero (q u v : F) : mainBulk q 0 u v = uniformBulk q 0 u v := by
  have h : mainK q 0 u v = 1-q*u*v := by unfold mainK; ring
  rw [mainBulk, uniformBulk, h, Q_zero]

end LW
