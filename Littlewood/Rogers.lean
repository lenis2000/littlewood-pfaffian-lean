module

public import Littlewood.ExplicitWeights
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
/-! The affine boundary coordinates and Rogers's finite Fourier convention. -/
namespace LW

section Boundary
variable {R : Type*} [CommRing R]

theorem affine (q z c δ ε : R) :
    δ = d q z c δ ε 1 - (1-z*c) ∧
    ε = d q z c δ ε 2 - (1-z)*(1+q*c)*d q z c δ ε 1 - (z-q*c)*(1-z*c) := by
  rw [d_rec _ _ _ _ _ 0, d_one, d_zero]
  constructor <;> ring

theorem affine_inverse (q z c a b : R) :
    let δ := a - (1-z*c)
    let ε := b - (1-z)*(1+q*c)*a - (z-q*c)*(1-z*c)
    d q z c δ ε 1 = a ∧ d q z c δ ε 2 = b := by
  dsimp only
  rw [d_rec _ _ _ _ _ 0, d_one, d_zero]
  constructor <;> ring

end Boundary

noncomputable section
open Complex Polynomial

def T : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => X
  | n+2 => 2*X*T (n+1) - T n

private theorem T_cos (n : ℕ) (ω : ℂ) : (T n).eval (cos ω) = cos (n*ω) := by
  match n with
  | 0 => simp [T]
  | 1 => simp [T]
  | n+2 =>
    rw [T,eval_sub,eval_mul,eval_mul,eval_X,T_cos (n+1),T_cos n]
    push_cast
    have h := Complex.cos_add_cos ((n+2)*ω) (n*ω)
    rw [show ((n+2)*ω+n*ω)/2 = (n+1)*ω by ring,
        show ((n+2)*ω-n*ω)/2 = ω by ring] at h
    rw [eval_ofNat, mul_right_comm, ← h]
    ring

def coefficient (q β : ℂ) (m k : ℕ) :=
  (poch β q k / poch q q k) * (poch β q (m-k) / poch q q (m-k))

/-- Polynomial in x, written in the cosine basis of frequencies |m−2k|. -/
def rogers (q β : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m+1), C (coefficient q β m k) * T ((m-2*k)+(2*k-m))

def rogersFourier (q β ω : ℂ) (m : ℕ) :=
  ∑ k ∈ Finset.range (m+1), coefficient q β m k * exp ((m-2*k:ℂ)*I*ω)

private theorem freq (m k : ℕ) (ω : ℂ) :
    (T ((m-2*k)+(2*k-m))).eval (cos ω) = cos ((m-2*k:ℂ)*ω) := by
  rw [T_cos]
  rcases le_total (2*k) m with h|h
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]; push_cast; rfl
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    push_cast
    rw [← neg_sub,neg_mul,Complex.cos_neg]

theorem rogers_fourier (q β ω : ℂ) (m : ℕ) :
    (rogers q β m).eval (cos ω) = rogersFourier q β ω m := by
  let f := fun k : ℕ => coefficient q β m k * exp ((m-2*k:ℂ)*I*ω)
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [rogers,eval_finsetSum,Finset.mul_sum]
  change _ = 2 * ∑ k ∈ Finset.range (m+1), f k
  rw [two_mul, ← Finset.sum_range_reflect f (m+1)]
  conv_rhs => lhs; rw [Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hc : coefficient q β m (m-k) = coefficient q β m k := by
    rw [coefficient,coefficient,Nat.sub_sub_self h,mul_comm]
  simp only [eval_mul,eval_C,freq,f,Nat.add_sub_cancel,hc,Nat.cast_sub h]
  rw [show ((m:ℂ)-2*(m-k))*I*ω = -((m-2*k)*ω)*I by ring,
      show ((m:ℂ)-2*k)*I*ω = ((m-2*k)*ω)*I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem H_ultra (q z s ω : ℂ) (m : ℕ) (hω : exp (-2*I*ω) = -z) :
    H q z s m = exp (-I*m*ω) * (rogers q (-s) m).eval (cos ω) := by
  rw [rogers_fourier,rogersFourier,Finset.mul_sum,H,← Finset.sum_range_reflect
    (fun i => (poch (-s) q i * poch (-s) q (m-i)) /
      (poch q q i * poch q q (m-i)) * (-z)^(m-i))]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, mul_comm (poch (-s) q (m-k)),
    mul_comm (poch q q (m-k)), ← hω, ← Complex.exp_natCast_mul, coefficient,
    div_mul_div_comm, mul_left_comm (exp _), ← Complex.exp_add]
  congr 2
  ring

end
end LW
