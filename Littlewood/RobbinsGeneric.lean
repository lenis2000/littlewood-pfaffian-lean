module

public import Littlewood.Generic
public import Littlewood.RobbinsW

@[expose] public section
/-! The Robbins subset formulas over independent rational-function variables.
The parameter named z here is independent of all letters. -/
namespace LW.Generic
open Robbins
open Littlewood (sumOver splits)

private theorem test_one {p : Polys} (h : MvPolynomial.eval (fun _ => (1 : ℚ)) p ≠ 0) :
    algebraMap Polys Coeff p ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective Polys Coeff)).mpr
  exact fun he => h (by rw [he, map_zero])

private theorem alphabetW (n : ℕ) : Alphabet (alphabet n) :=
  ⟨(regular n).nodup, (regular n).nz, (regular n).one,
    fun _ hi _ hj he => ((regular n).pair _ hi _ hj he).1⟩

private theorem allowedW (n : ℕ) (p : Polys)
    (he : 1+1+MvPolynomial.eval (fun _ => (1 : ℚ)) p ≠ 0) :
    Allowed (algebraMap Polys Coeff p) (alphabet n) := by
  intro i hi j hj _
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hj
  unfold denW x
  constructor
  · rw [← map_add, ← map_mul, ← map_mul, ← map_add]
    exact test_one (by simpa using he)
  · rw [← map_add, ← map_add]
    exact test_one (by simpa using he)

local instance : Infinite Coeff := Infinite.of_injective (fun n : ℕ => x (.u n)) (by
  intro i j h
  exact Name.u.inj (MvPolynomial.X_injective (IsFractionRing.injective Polys Coeff h)))

theorem robbins (n k : ℕ) :
    rows (x .z) k (alphabet n) = sumOver (termW (x .z) k) (splits (alphabet n)) := by
  refine bounded_w _ _ _ (alphabetW n) (allowedW n _ ?_)
  simp
  norm_num

theorem robbins_neg_one (n m : ℕ) :
    rows (-1) (m+n-1) (alphabet n) =
      sumOver (termW (-1) (m+n-1)) (splits (alphabet n)) := by
  refine bounded_w _ _ _ (alphabetW n) ?_
  simpa only [map_neg, map_one] using allowedW n (-1) (by simp)

end LW.Generic
