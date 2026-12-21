module

public import Littlewood.Interface
public import Littlewood.Spec
import Mathlib.Tactic.Convert

@[expose] public section

/-! Each statement agrees by definitional equality with the corresponding permutation
formula in Littlewood.Spec. The names and definitions here are independent of Challenge. -/

namespace LittlewoodPfaffian
noncomputable section

-- The analytic imports also provide a norm-based instance for the rationals.
-- Use the algebraic instance that appears in the standalone Challenge.
attribute [-instance] NormMulClass.toNoZeroDivisors

/-- Four-parameter identity. Column zero has a free pair of boundary parameters.
Following m more independent columns, each additional column has the constant tail spin. -/
theorem four_expanded (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      signatures (emb n (x .q)) (boundaryCol (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0)))
        (emb n (x .delta)) (emb n (x .eps)) ::
        (tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (fourPf (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0))) (emb n (x .delta))
        (emb n (x .eps)) (letters n)) := by
  convert LW.Generic.four_expanded n m using 0
  rfl'

/-- Uniform identity. All columns use H, and the limit is independent of the column spins. -/
theorem uniform_expanded (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      signatures (emb n (x .q)) ((emb n (x (.col 0)) ::
        tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (uniformPf (emb n (x .q)) (emb n (x .z)) (letters n)) := by
  convert LW.Generic.uniform_expanded n m using 0
  rfl'

/-- With parts at most m + 1, the two ends have independent boundary parameters.
The finite sum equals a subset sum of two four-parameter Pfaffian expressions. -/
theorem bounded_expanded (n m : ℕ) :
    signatures (x .q) (boundaryCol (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps) ::
      ((middle m).map (uniformCol (x .q) (x .z)) ++
      [boundaryCol (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')])) (alphabet n) =
    rhs (x .q) (x (.col 0) :: (middle m ++ [x (.col (m+1))]))
      (fourPf (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps))
      (fourPf (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')) (alphabet n) := by
  convert LW.Generic.bounded_expanded n m using 0
  rfl'

/-- With all columns uniform, the bounded subset formula holds for every k, including zero. -/
theorem bounded_uniform_expanded (n k : ℕ) :
    signatures (x .q) ((x (.col 0) :: middle k).map (uniformCol (x .q) (x .z))) (alphabet n) =
      rhs (x .q) (x (.col 0) :: middle k) (uniformPf (x .q) (x .z)) (uniformPf (x .q) (x .z))
        (alphabet n) := by
  convert LW.Generic.bounded_uniform_expanded n k using 0
  rfl'

end
end LittlewoodPfaffian
