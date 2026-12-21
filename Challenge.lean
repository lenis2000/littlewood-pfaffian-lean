module

public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.List.Permutation

@[expose] public section

/-!
# Pfaffian Littlewood identities for spin Hall–Littlewood functions

The alphabet has size n. The formal sums use a finite prefix of spins and a constant tail.
At cutoff t the largest allowed part is m + t. The bounded sums use independent letters
and evaluate at a fixed largest allowed part. All four statements include the empty alphabet.
The names z, delta and eps stand for ζ, δ and ε. Primes mark the second boundary.
-/

namespace LW.Generic

/-- Independent parameters for the weights, tail spin, columns and bounded alphabet. -/
inductive Name where
  | q | z | delta | eps | delta' | eps' | tail
  | col (i : ℕ)
  | u (i : ℕ)

end LW.Generic

namespace LittlewoodPfaffian
open LW.Generic (Name)

/-- All ordered bipartitions of the positions of a list, preserving order within each block. -/
def splits {X : Type} : List X → List (List X × List X)
  | [] => [([], [])]
  | x :: xs =>
      (splits xs).map (fun p => (x :: p.1, p.2)) ++
      (splits xs).map (fun p => (p.1, x :: p.2))

section
variable {F : Type*} [CommRing F]

/-- Boundary weight for a column of multiplicity m, before division by the q-factorial. -/
def d (q z c δ ε : F) : ℕ → F
  | 0 => 1
  | 1 => 1 - z * c + δ
  | n + 2 =>
    (1 - z) * (1 + c * q^(n+1)) * d q z c δ ε (n+1) +
      ((z - c * q^(n+1)) * (1 - z * c * q^n) + ε * q^n) * d q z c δ ε n
end

section
variable {F : Type*} [Field F]

/-- The q-Pochhammer symbol, the product of 1 − a qⁱ for 0 ≤ i < m. -/
def poch (a q : F) (m : ℕ) : F := ∏ i ∈ Finset.range m, (1 - a*q^i)

/-- Uniform weight for a column of spin c and multiplicity m, given by a finite convolution. -/
def H (q z c : F) (m : ℕ) : F :=
  ∑ r ∈ Finset.range (m+1),
    (poch (-c) q r * poch (-c) q (m-r)) /
      (poch q q r * poch q q (m-r)) * (-z)^(m-r)
end

section
variable {F : Type} [Field F]

/-- Two-variable factor in each permutation summand, also used between the two blocks. -/
def K (q u v : F) : F := (u - q*v) / (u - v)

/-- One factor acquired by passing through a column of spin c. -/
def phi (c u : F) : F := (u - c) / (1 - c*u)

/-- A column consists of a spin and a weight indexed by multiplicity. -/
abbrev Column (F : Type) := F × (ℕ → F)

/-- All weak compositions of n into k entries, recording multiplicities starting at part zero. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k+1, n => (List.range (n+1)).flatMap
      (fun m => (compositions k (n-m)).map (m :: ·))

/-- The weakly decreasing list of parts with these multiplicities, including all zeros. -/
def parts : List ℕ → List ℕ
  | [] => []
  | m :: ms => (parts ms).map Nat.succ ++ List.replicate m 0

/-- Single-letter factor for part j. Every part lies in the column range, so the default is unused. -/
def oneVar (q : F) (cs : List F) (j : ℕ) (u : F) :=
  (1-q)/(1-cs[j]?.getD 0*u) * ((cs.take j).map (fun c => phi c u)).prod

/-- A column with the uniform weight H. -/
def uniformCol (q z c : F) : Column F := (c, H q z c)

/-- A column with the weight d divided by the q-factorial. -/
def boundaryCol (q z c δ ε : F) : Column F :=
  (c, fun m => d q z c δ ε m / poch q q m)

/-- Product of B over all pairs of positions i < j, in list order. -/
def pairProd (B : F → F → F) : List F → F
  | [] => 1
  | x :: xs => (xs.map (B x)).prod * pairProd B xs
end

section
variable {I R : Type} [CommRing R]

/-- Scalar-valued functions on ordered lists of indices. -/
abbrev SeqF (I R : Type) := List I → R

/-- Fix the first index of a list function. -/
def headAt (i : I) (f : SeqF I R) : SeqF I R := fun xs => f (i :: xs)

/-- Alternating sum over the choice of a partner for a first index with row b.
The first choice has positive sign, and f acts on the remaining indices in order. -/
def W (b : I → R) (f : SeqF I R) : SeqF I R
  | [] => 0
  | i :: xs => b i * f xs - W b (headAt i f) xs

/-- Pfaffian expansion along the first row, with a bound on the number of recursive steps. -/
def pfAux (A : I → I → R) : ℕ → SeqF I R
  | 0 => fun xs => if xs.isEmpty then 1 else 0
  | n+1 => fun xs => match xs with
    | [] => 1
    | i :: ys => W (A i) (pfAux A n) ys

/-- Pfaffian of the skew matrix A in the given order. The empty Pfaffian is one. -/
def pf (A : I → I → R) (xs : List I) : R := pfAux A xs.length xs
end

section
variable {F : Type} [CommRing F]

/-- Symmetric polynomial in the numerator of the four-parameter Pfaffian kernel. -/
def num (q z c δ ε u v : F) : F :=
  (1 - z*u) * (1 - z*v) *
    ((1 - q) * (1 - c*u) * (1 - c*v) + (1 - c) * (q - c) * (1 - u*v)) +
  δ * ((1 - c) * (1 - z)) * ((1 - u*v) * (1 - q*u*v)) +
  ε * ((1 - u) * (1 - v)) * (1 - u*v)

/-- Symmetric polynomial in the numerator of the uniform Pfaffian kernel. -/
def Q (q z u v : F) : F :=
  1 - (1 + q)*z + z^2 - (1 - q)*z*(u + v) + ((1 + q)*z - q*(1 + z^2))*u*v
end

section
variable {F : Type} [Field F]

/-- Sum over weakly decreasing signatures. For each multiplicity vector, the product of column
weights multiplies the spin function, here written as the sum over all permutations of the letters. -/
def signatures (q : F) (cs : List (Column F)) (xs : List F) : F :=
  ((compositions cs.length xs.length).map fun ms =>
    (List.zipWith (fun c m => c.2 m) cs ms).prod *
      (xs.permutations.map (fun ys =>
        pairProd (K q) ys * (List.zipWith (oneVar q (cs.map Prod.fst)) (parts ms) ys).prod)).sum).sum

/-- Even size uses the given matrix. Odd size prefixes a row b and its skew column. -/
def parityPf (A : F → F → F) (b : F → F) (xs : List F) :=
  if xs.length % 2 = 0 then pf A xs else W b (pf A) xs

/-- Pfaffian expression for spin l at zero and the two free boundary parameters δ and ε. -/
def fourPf (q z l δ ε : F) (xs : List F) : F :=
  (xs.map (fun u => 1/((1-u)*(1-l*u)))).prod *
    pairProd (fun u v => (1-q*u*v)/(u-v)) xs *
      parityPf (fun u v => (u-v)*num q z l δ ε u v/((1-u*v)*(1-q*u*v)))
        (fun u => (1-l)*(1-z*u) + δ*(1-u)) xs

/-- Uniform Pfaffian expression, independent of the entire spin sequence. -/
def uniformPf (q z : F) (xs : List F) : F :=
  (xs.map (fun u => 1/(1-u))).prod * pairProd (fun u v => (1-q*u*v)/(u-v)) xs *
    parityPf (fun u v => (u-v)*Q q z u v/((1-u*v)*(1-q*u*v))) (fun _ => 1-z) xs

/-- Bounded subset sum. Evaluate the left Pfaffian on the first block and the right one on
reciprocals of the second block, with the column products, inverse letters and cross factors. -/
def rhs (q : F) (params : List F) (left right : List F → F) (xs : List F) : F :=
  ((splits xs).map (fun p =>
    left p.1 *
      (((p.2.map (fun i => (params.map (fun c => phi c i)).prod / i)).prod *
        right (p.2.map (fun u => u⁻¹))) *
        (p.2.map (fun i => (p.1.map (K q i)).prod)).prod))).sum
end

open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]

local notation "ι" => algebraMap (MvPowerSeries σ k) F

/-- Embed coefficients as constant power series and then apply the given algebra map. -/
def scalarHom : k →+* F := (ι).comp (@MvPowerSeries.C σ k _)

/-- The image of a coefficient in the ambient field. -/
abbrev scalar (a : k) : F := scalarHom (σ := σ) a

/-- Letter uᵢ = (s + yᵢ)/(1 + s yᵢ), so the tail factor φₛ(uᵢ) is yᵢ. -/
def coord (s : k) (i : σ) : F :=
  (scalar (σ := σ) s + ι (MvPowerSeries.X i)) / (1 + scalar (σ := σ) s * ι (MvPowerSeries.X i))
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

/-- The indicated positive-column spins followed by n copies of the constant tail spin. -/
def tailCols (cs : List k) (s : k) (n : ℕ) : List F :=
  cs.map e ++ List.replicate n (e s)
end

/-- Every cutoff and the limit admit power series representatives. For some fixed r,
the coefficient of each monomial d has its limiting value at every cutoff n > r + deg d. -/
def SeriesLimit (σ k : Type) [Field k] {E : Type} [Field E]
    [Algebra (MvPowerSeries σ k) E] (f : ℕ → E) (L : E) : Prop :=
  ∃ (p : ℕ → MvPowerSeries σ k) (g : MvPowerSeries σ k) (r : ℕ),
    (∀ n, algebraMap _ E (p n) = f n) ∧ algebraMap _ E g = L ∧
    ∀ (d : σ →₀ ℕ) (n : ℕ), r + d.degree < n → p n d = g d

noncomputable section

/-- Polynomials in all the independent parameters over the rationals. -/
abbrev Polys := MvPolynomial Name ℚ

/-- Rational functions in the independent parameters. -/
abbrev Coeff := FractionRing Polys

/-- Formal power series in n variables over the coefficient field. -/
abbrev Series (n : ℕ) := MvPowerSeries (Fin n) Coeff

/-- Fraction field used to express the Pfaffian before cancellation of the apparent poles. -/
abbrev Frac (n : ℕ) := FractionRing (Series n)

/-- The indeterminate with a given name, viewed as a rational function. -/
def x (a : Name) : Coeff := algebraMap Polys Coeff (MvPolynomial.X a)

/-- The n independent letters in the bounded identities. -/
def alphabet (n : ℕ) := (List.range n).map (fun i => x (.u i))

/-- The spins of columns 1 through m. -/
def middle (m : ℕ) := (List.range m).map (fun i => x (.col (i+1)))

/-- Constant embedding of rational functions into the fraction field of the series ring. -/
def emb (n : ℕ) : Coeff →+* Frac n := scalarHom (σ := Fin n)

/-- The n letters in the formal coordinates at the tail spin. -/
def letters (n : ℕ) : List (Frac n) := (List.finRange n).map (coord (x .tail))

end
end LittlewoodPfaffian

namespace LittlewoodPfaffian
noncomputable section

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
  sorry

/-- Uniform identity. All columns use H, and the limit is independent of the column spins. -/
theorem uniform_expanded (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      signatures (emb n (x .q)) ((emb n (x (.col 0)) ::
        tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (uniformPf (emb n (x .q)) (emb n (x .z)) (letters n)) := by
  sorry

/-- With parts at most m + 1, the two ends have independent boundary parameters.
The finite sum equals a subset sum of two four-parameter Pfaffian expressions. -/
theorem bounded_expanded (n m : ℕ) :
    signatures (x .q) (boundaryCol (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps) ::
      ((middle m).map (uniformCol (x .q) (x .z)) ++
      [boundaryCol (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')])) (alphabet n) =
    rhs (x .q) (x (.col 0) :: (middle m ++ [x (.col (m+1))]))
      (fourPf (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps))
      (fourPf (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')) (alphabet n) := by
  sorry

/-- With all columns uniform, the bounded subset formula holds for every k, including zero. -/
theorem bounded_uniform_expanded (n k : ℕ) :
    signatures (x .q) ((x (.col 0) :: middle k).map (uniformCol (x .q) (x .z))) (alphabet n) =
      rhs (x .q) (x (.col 0) :: middle k) (uniformPf (x .q) (x .z)) (uniformPf (x .q) (x .z))
        (alphabet n) := by
  sorry

end
end LittlewoodPfaffian
