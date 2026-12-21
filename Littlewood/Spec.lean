module

public import Littlewood.Generic
public import Littlewood.SpecialPf

@[expose] public section
/-! Independent public statements using a sum over permutations and the
two parities of the Pfaffian. These statements are also regression tests
for the conventions in the more efficient recursive formulas. -/
namespace LW
namespace Spec
variable {F : Type} [Field F]

def signatures (q : F) (cs : List (Column F)) (xs : List F) : F :=
  ((compositions cs.length xs.length).map fun ms =>
    (List.zipWith (fun c m => c.2 m) cs ms).prod *
      (xs.permutations.map (fun ys =>
        pairProd (K q) ys * (List.zipWith (oneVar q (cs.map Prod.fst)) (parts ms) ys).prod)).sum).sum

def parityPf (A : F → F → F) (b : F → F) (xs : List F) :=
  if xs.length % 2 = 0 then pf A xs else W b (pf A) xs

def fourPf (q z l δ ε : F) (xs : List F) : F :=
  (xs.map (fun u => 1/((1-u)*(1-l*u)))).prod *
    pairProd (fun u v => (1-q*u*v)/(u-v)) xs *
      parityPf (fun u v => (u-v)*num q z l δ ε u v/((1-u*v)*(1-q*u*v)))
        (fun u => (1-l)*(1-z*u) + δ*(1-u)) xs

def uniformPf (q z : F) (xs : List F) : F :=
  (xs.map (fun u => 1/(1-u))).prod * pairProd (fun u v => (1-q*u*v)/(u-v)) xs *
    parityPf (fun u v => (u-v)*Q q z u v/((1-u*v)*(1-q*u*v))) (fun _ => 1-z) xs

theorem parityPf_eq (A : F → F → F) (b : F → F) (xs : List F) :
    parityPf A b xs = bordered A b xs := by
  unfold parityPf
  split
  · exact (bordered_even _ _ _ ‹_›).symm
  · exact (bordered_odd _ _ _ (by omega)).symm

theorem fourPf_eq (q z l δ ε : F) (xs : List F) :
    fourPf q z l δ ε xs = L q z l δ ε xs := by
  rw [fourPf, parityPf_eq, L, Littlewood.twist, prod_eq, Lhat, pref_eq]
  have h : (xs.map (fun u => 1/((1-u)*(1-l*u)))).prod =
      (xs.map (fun u => (1-l*u)⁻¹)).prod * (xs.map (fun u => 1/(1-u))).prod := by
    rw [← List.prod_map_mul]
    simp only [one_div, mul_inv_rev]
  rw [h, mul_assoc, mul_assoc, mul_assoc]
  rfl

theorem uniformPf_eq (q z : F) (xs : List F) : uniformPf q z xs = V q z xs := by
  rw [uniformPf, parityPf_eq, V, pref_eq]
  rfl

private theorem weight_eq (cs : List (Column F)) (ms : List ℕ)
    (hl : ms.length = cs.length) :
    (List.zipWith (fun c m => c.2 m) cs ms).prod = pathWeight cs ms := by
  induction cs generalizing ms with
  | nil => cases ms <;> simp_all [pathWeight]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms => rw [List.zipWith_cons_cons, List.prod_cons, pathWeight, ih ms (Nat.succ.inj hl)]

private theorem pairs_eq (q : F) (ys : List F) : pairProd (K q) ys = pairKernel q ys := by
  induction ys <;> simp_all [pairProd, pairKernel]

omit [Field F] in
private theorem zip_eq (w : ℕ → F → F) (ms : List ℕ) (ys : List F) :
    List.zipWith w ms ys = List.zipWith (fun f x => f x) (ms.map w) ys := by
  induction ms generalizing ys with
  | nil => simp
  | cons m ms ih => cases ys <;> simp [ih]

theorem signatures_eq (q : F) (cs : List (Column F)) (xs : List F) (hd : xs.Nodup) :
    signatures q cs xs = spinSum q cs xs := by
  unfold signatures spinSum
  generalize eq : compositions cs.length xs.length = ls
  have h : ∀ ms ∈ ls, ms.length = cs.length ∧ ms.sum = xs.length := by
    simp [← eq, mem_compositions]
  clear eq
  induction ls with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨hl,hn⟩ := h m List.mem_cons_self
    rw [List.map_cons, List.sum_cons, Littlewood.sumOver, weight_eq _ _ hl,
        spin_eq_F q _ _ _ hd (by simpa using hl) hn, ih (fun t ht => h t (List.mem_cons_of_mem m ht))]
    simp only [pairs_eq, zip_eq]
    rfl

def rhs (q : F) (params : List F) (left right : List F → F) (xs : List F) : F :=
  ((Littlewood.splits xs).map (fun p =>
    left p.1 *
      (((p.2.map (fun i => (params.map (fun c => phi c i)).prod / i)).prod *
        right (p.2.map (fun u => u⁻¹))) *
        (p.2.map (fun i => (p.1.map (K q i)).prod)).prod))).sum

theorem rhs_eq (q : F) (params : List F) (left right : List F → F) (xs : List F) :
    rhs q params left right xs = subsetSum q params left right xs := by
  simp only [rhs, subsetSum, prod_eq, P]
  induction Littlewood.splits xs <;> simp_all [Littlewood.sumOver]

end Spec

namespace Generic
open Spec
noncomputable section

private theorem letters_distinct (n : ℕ) : (letters n).Nodup := by
  have h : 1 - x .tail ^ 2 ≠ 0 := by
    simpa only [sq] using fits_tail
  exact (List.nodup_finRange n).map (coord_inj _ h)

theorem bounded_expanded (n m : ℕ) :
    signatures (x .q) (boundaryCol (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps) ::
      ((middle m).map (uniformCol (x .q) (x .z)) ++
      [boundaryCol (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')])) (alphabet n) =
    rhs (x .q) (x (.col 0) :: (middle m ++ [x (.col (m+1))]))
      (fourPf (x .q) (x .z) (x (.col 0)) (x .delta) (x .eps))
      (fourPf (x .q) (x .z) (x (.col (m+1))) (x .delta') (x .eps')) (alphabet n) := by
  rw [signatures_eq _ _ _ (regular n).nodup, rhs_eq,
    show fourPf = @L Coeff _ from funext fun q => funext fun z => funext fun l =>
      funext fun δ => funext fun ε => funext (fourPf_eq q z l δ ε)]
  exact bounded n m

theorem bounded_uniform_expanded (n k : ℕ) :
    signatures (x .q) ((x (.col 0) :: middle k).map (uniformCol (x .q) (x .z))) (alphabet n) =
      rhs (x .q) (x (.col 0) :: middle k) (uniformPf (x .q) (x .z)) (uniformPf (x .q) (x .z))
        (alphabet n) := by
  rw [signatures_eq _ _ _ (regular n).nodup, rhs_eq, funext (uniformPf_eq (x .q) (x .z))]
  exact bounded_uniform n k

theorem four_expanded (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      signatures (emb n (x .q)) (boundaryCol (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0)))
        (emb n (x .delta)) (emb n (x .eps)) ::
        (tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (fourPf (emb n (x .q)) (emb n (x .z)) (emb n (x (.col 0))) (emb n (x .delta))
        (emb n (x .eps)) (letters n)) := by
  simp only [fourPf_eq, signatures_eq _ _ _ (letters_distinct n)]
  exact four n m

theorem uniform_expanded (n m : ℕ) :
    SeriesLimit (Fin n) Coeff (fun t =>
      signatures (emb n (x .q)) ((emb n (x (.col 0)) ::
        tailCols (σ := Fin n) (middle m) (x .tail) t).map
          (uniformCol (emb n (x .q)) (emb n (x .z)))) (letters n))
      (uniformPf (emb n (x .q)) (emb n (x .z)) (letters n)) := by
  simp only [uniformPf_eq, signatures_eq _ _ _ (letters_distinct n)]
  exact uniform n m

end
end Generic
end LW
