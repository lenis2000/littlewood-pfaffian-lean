import Littlewood.Formal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum

/-! Independent indeterminates. The four public theorems have only natural
number inputs. The formal alphabet uses exactly n variables. -/
namespace LW.Generic
noncomputable section

inductive Name where
  | q | z | delta | eps | delta' | eps' | tail
  | col (i : ℕ)
  | u (i : ℕ)

abbrev Polys := MvPolynomial Name ℚ
abbrev Coeff := FractionRing Polys
abbrev Series (n : ℕ) := MvPowerSeries (Fin n) Coeff
abbrev Frac (n : ℕ) := FractionRing (Series n)

def x (a : Name) : Coeff := algebraMap Polys Coeff (MvPolynomial.X a)
def alphabet (n : ℕ) := (List.range n).map (fun i => x (.u i))
def middle (m : ℕ) := (List.range m).map (fun i => x (.col (i+1)))
def emb (n : ℕ) : Coeff →+* Frac n := scalarHom (σ := Fin n)
def letters (n : ℕ) : List (Frac n) := (List.finRange n).map (coord (x .tail))

private theorem x_inj : Function.Injective x := by
  intro a b h
  exact MvPolynomial.X_injective (IsFractionRing.injective Polys Coeff h)

local instance : Infinite Coeff := Infinite.of_injective (fun n : ℕ => x (.u n))
  (fun _ _ h => Name.u.inj (x_inj h))

local instance (n : ℕ) : Infinite (Frac n) := Infinite.of_injective (emb n) (emb n).injective

theorem x_ne (a : Name) : x a ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Polys Coeff)).mpr (MvPolynomial.X_ne_zero a)

/-- Clear the injection and evaluate the polynomial at a convenient point. -/
private theorem test {a : Polys} (v : Name → ℚ) (h : MvPolynomial.eval v a ≠ 0) :
    algebraMap Polys Coeff a ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective Polys Coeff)).mpr
  exact fun he => h (by rw [he, map_zero])

private theorem one_ne (a : Name) : 1 - x a ≠ 0 := by
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_sub]
  exact test (fun _ => 0) (by simp)

private theorem pair_ne (a b : Name) : 1 - x a*x b ≠ 0 := by
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_mul, ← map_sub]
  exact test (fun _ => 0) (by simp)

theorem fits_tail : 1 - x .tail * x .tail ≠ 0 := pair_ne _ _

private theorem triple_ne (a b : Name) : 1 - x .q*x a*x b ≠ 0 := by
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_mul, ← map_mul, ← map_sub]
  exact test (fun _ => 0) (by simp)

private theorem dual_ne (a b : Name) : x a*x b ≠ x .q := by
  apply sub_ne_zero.mp
  unfold x
  rw [← map_mul, ← map_sub]
  exact test (fun _ => 2) (by simp; norm_num)

theorem factorial (n : ℕ) : poch (x .q) (x .q) n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_pow, ← map_mul, ← map_sub]
  exact test (fun _ => 0) (by simp)

private theorem letter_name (n : ℕ) (u : Coeff) (h : u ∈ alphabet n) :
    ∃ i, x (.u i) = u := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i,rfl⟩

theorem regular (n : ℕ) : Good (x .q) (alphabet n) := by
  refine ⟨⟨List.nodup_range.map (fun _ _ h => Name.u.inj (x_inj h)), ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := letter_name n u hu
    exact one_ne _
  · intro u hu v hv _
    obtain ⟨i,rfl⟩ := letter_name n u hu
    obtain ⟨j,rfl⟩ := letter_name n v hv
    exact ⟨pair_ne _ _, triple_ne _ _⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := letter_name n u hu
    exact x_ne _
  · intro u hu v hv _
    obtain ⟨i,rfl⟩ := letter_name n u hu
    obtain ⟨j,rfl⟩ := letter_name n v hv
    exact dual_ne _ _

theorem fits (a : Name) (n : ℕ) : Fits (x a) (alphabet n) := by
  intro u hu
  obtain ⟨i,rfl⟩ := letter_name n u hu
  exact pair_ne _ _

private theorem middle_name (m : ℕ) (c : Coeff) (hc : c ∈ middle m) :
    ∃ a, x a = c := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,rfl⟩

/-- Free ends at columns 0 and m+1. -/
theorem bounded (n m : ℕ) :
    spinSum (x .q) (boundaryCol (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps) ::
      ((middle m).map (uniformCol (x .q) (x .z)) ++
      [boundaryCol (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')])) (alphabet n) =
    subsetSum (x .q) (x (.col 0) :: (middle m ++ [x (.col (m+1))]))
      (L (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps))
      (L (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')) (alphabet n) := by
  refine spin_bounded _ _ _ _ _ _ _ _ _ _ (regular n) (factorial _) (fits _ n) (fits _ n) ?_ ?_
  · intro h
    obtain ⟨i,hi⟩ := letter_name n _ h
    cases x_inj hi
  · intro c hc
    obtain ⟨a,rfl⟩ := middle_name m c hc
    exact fits _ n

/-- All columns uniform, with maximum part k including k = 0. -/
theorem bounded_uniform (n k : ℕ) :
    spinSum (x .q) ((x (.col 0) :: middle k).map (uniformCol (x .q) (x .z))) (alphabet n) =
      subsetSum (x .q) (x (.col 0) :: middle k) (V (x .q) (x .z)) (V (x .q) (x .z))
        (alphabet n) := by
  refine spin_uniform _ _ _ _ (regular n) (factorial _) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact fits _ n
  obtain ⟨a,rfl⟩ := middle_name k c h
  exact fits _ n

theorem bounded_symmetry (n k : ℕ) (ds : List Coeff) (h : (x (.col 0) :: middle k).Perm ds) :
    spinSum (x .q) ((x (.col 0) :: middle k).map (uniformCol (x .q) (x .z))) (alphabet n) =
      spinSum (x .q) (ds.map (uniformCol (x .q) (x .z))) (alphabet n) := by
  refine spin_symmetric _ _ _ _ _ h (regular n) (factorial _) ?_
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact fits _ n
  obtain ⟨a,rfl⟩ := middle_name k c h
  exact fits _ n

private theorem prefix_fits (m : ℕ) (c : Coeff) (hc : c ∈ x (.col 0) :: middle m) :
    1-c*x .tail ≠ 0 := by
  rcases List.mem_cons.mp hc with rfl | h
  · exact pair_ne _ _
  obtain ⟨a,rfl⟩ := middle_name m c h
  exact pair_ne _ _

/-- The zero column and m further free column parameters, then the constant tail. -/
theorem four (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      spinSum (emb n (x .q)) (boundaryCol (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0)))
        (emb n (x .delta)) (emb n (x .eps)) ::
        (tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (L (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0))) (emb n (x .delta))
        (emb n (x .eps)) (letters n)) := by
  exact formal_four (F := Frac n) (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps)
    (x .tail) (middle m) (List.finRange n) (List.nodup_finRange _) (x_ne _)
    (by rw [sq]; exact pair_ne _ _) (by rw [sq, ← mul_assoc]; exact triple_ne _ _)
    (by rw [sq]; exact dual_ne _ _) (factorial _) (prefix_fits m)

/-- Uniform formal identity. The right side is independent of m and the prefix. -/
theorem uniform (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      spinSum (emb n (x .q)) ((emb n (x (.col 0)) ::
        tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (V (emb n (x .q)) (emb n (x .z)) (letters n)) := by
  exact formal_uniform (F := Frac n) (x .q) (x .z) (x (.col 0))
    (x .tail) (middle m) (List.finRange n) (List.nodup_finRange _) (x_ne _)
    (by rw [sq]; exact pair_ne _ _) (by rw [sq, ← mul_assoc]; exact triple_ne _ _)
    (by rw [sq]; exact dual_ne _ _) (factorial _) (prefix_fits m)

end
end LW.Generic
