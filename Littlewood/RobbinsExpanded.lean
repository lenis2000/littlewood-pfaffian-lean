module

public import Littlewood.RobbinsLimit

@[expose] public section
/-!
Bounded and unbounded formulas for the increasing bottom-row permutation
sum at independent letters and arbitrary or specialized w.
-/
namespace LW.Generic
open Robbins
open Littlewood (sumOver splits)
noncomputable section

local instance : Infinite Coeff := Infinite.of_injective (fun n : ℕ => x (.u n)) (by
  intro i j h
  exact Name.u.inj (MvPolynomial.X_injective (IsFractionRing.injective Polys Coeff h)))

local instance (n : ℕ) : Infinite (Frac n) := Infinite.of_injective (emb n) (emb n).injective

theorem robbins_expanded (n k : ℕ) :
    ((bottomRows n k).map (fun b => orderedR (x .z) b (alphabet n))).sum =
      sumOver (termW (x .z) k) (splits (alphabet n)) := by
  have h := robbins n k
  rw [rows_ordered _ _ _ (regular n).nodup, show (alphabet n).length = n by simp [alphabet]] at h
  exact h

theorem robbins_neg_one_expanded (n m : ℕ) :
    ((bottomRows n (m+n-1)).map (fun b => orderedR (-1) b (alphabet n))).sum =
      sumOver (termW (-1) (m+n-1)) (splits (alphabet n)) := by
  have h := robbins_neg_one n m
  rw [rows_ordered _ _ _ (regular n).nodup, show (alphabet n).length = n by simp [alphabet]] at h
  exact h

def rowVars (n : ℕ) : List (Frac n) := vars (k := Coeff) (List.finRange n)

theorem robbins_unbounded (n : ℕ) (v : Coeff) :
    SeriesLimit (Fin n) Coeff
      (fun k => ((bottomRows n k).map (fun b => orderedR (emb n v) b (rowVars n))).sum)
      (Uw (emb n v) (rowVars n)) := by
  have h := ordered_limit (F := Frac n) v (List.finRange n) (List.nodup_finRange _)
  rw [List.length_finRange] at h
  exact h

theorem robbins_unbounded_neg_one (n : ℕ) :
    SeriesLimit (Fin n) Coeff
      (fun k => ((bottomRows n k).map (fun b => orderedR (-1) b (rowVars n))).sum)
      (Uw (-1) (rowVars n)) := by
  simpa only [map_neg, map_one] using robbins_unbounded n (-1)

end
end LW.Generic
