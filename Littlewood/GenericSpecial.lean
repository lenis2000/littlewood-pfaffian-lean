module

public import Littlewood.Generic
public import Littlewood.Gavrilova
public import Littlewood.HallLittlewood

@[expose] public section
/-!
Formal specializations over the independent coefficient field of `Generic`.
The index `.col 0` gives the spin at zero, `middle m` the next m spins, and
`.tail` the constant spin thereafter. The boundary variable `.delta` plays
the role of γ or θ. In `fg`, `.q` gives the independent square root a, so
the base of the spin functions is a². In all other results `.q` gives q.
-/
namespace LW.Generic
noncomputable section

local instance : Infinite Coeff := Infinite.of_injective (fun n : ℕ => x (.u n)) (by
  intro i j h
  exact Name.u.inj (MvPolynomial.X_injective (IsFractionRing.injective Polys Coeff h)))

local instance (n : ℕ) : Infinite (Frac n) := Infinite.of_injective (emb n) (emb n).injective

private theorem test_zero {p : Polys} (h : MvPolynomial.eval (fun _ => 0) p ≠ 0) :
    algebraMap Polys Coeff p ≠ 0 := by
  apply (map_ne_zero_iff _ (IsFractionRing.injective Polys Coeff)).mpr
  exact fun e => h (by rw [e, map_zero])

private theorem fits_prefix (m : ℕ) (c : Coeff) (hc : c ∈ x (.col 0) :: middle m) :
    1-c*x .tail ≠ 0 := by
  have aux (a : Name) : 1-x a*x .tail ≠ 0 := by
    unfold x
    rw [← map_one (algebraMap Polys Coeff), ← map_mul, ← map_sub]
    exact test_zero (by simp)
  rcases List.mem_cons.mp hc with rfl | h
  · exact aux _
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact aux _

private theorem tail_sq : 1-x .tail^2 ≠ 0 := by
  rw [sq]
  exact fits_tail

private theorem factorial_sq (n : ℕ) : poch (x .q^2) (x .q^2) n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_pow, ← map_pow, ← map_mul, ← map_sub]
  exact test_zero (by simp)

private theorem one_add_a : 1+x .q ≠ 0 := by
  unfold x
  rw [← map_one (algebraMap Polys Coeff), ← map_add]
  exact test_zero (by simp)

/-- Positive columns through the cutoff m+t. -/
abbrev positiveCols (n m t : ℕ) : List (Frac n) :=
  tailCols (σ := Fin n) (middle m) (x .tail) t

theorem main (n m : ℕ) :
    let q := emb n (x .q)
    let z := emb n (x .z)
    let l := emb n (x (.col 0))
    SeriesLimit (Fin n) Coeff (fun t => spinSum q
      ((l, fun j => poch (z*l) q j / poch q q j) ::
        (positiveCols n m t).map (uniformCol q z)) (letters n))
      (((letters n).map (fun u => (1-z*u)/((1-u)*(1-l*u)))).prod *
        pairProd (prefKernel q) (letters n) * bordered (mainBulk q l) (fun _ => 1-l) (letters n)) :=
  formal_main (F := Frac n) (x .q) (x .z) (x (.col 0)) (x .tail) (middle m)
    (List.finRange n) (List.nodup_finRange _) tail_sq (factorial _) (fits_prefix m)

theorem gamma (n m : ℕ) :
    let q := emb n (x .q)
    let l := emb n (x (.col 0))
    let γ := emb n (x .delta)
    SeriesLimit (Fin n) Coeff (fun t => spinSum q
      ((l, fun j => gammaD q l γ j / poch q q j) ::
        (positiveCols n m t).map (fun c => (c, gammaH q c))) (letters n))
      (((letters n).map (fun u => (1-l*u)⁻¹)).prod * pairProd (prefKernel q) (letters n) *
        bordered (gavBulk q l γ) (fun _ => 1) (letters n)) :=
  formal_gamma (F := Frac n) (x .q) (x (.col 0)) (x .delta) (x .tail) (middle m)
    (List.finRange n) (List.nodup_finRange _) tail_sq (factorial _) (fits_prefix m) (x_ne _)

theorem gav_even (r m : ℕ) :
    let n := 2*r
    let q := emb n (x .q)
    let l := emb n (x (.col 0))
    let γ := emb n (x .delta)
    SeriesLimit (Fin n) Coeff (fun t => gavSum q l γ 0 (positiveCols n m t) (letters n))
      (((letters n).map (fun u => (1-l*u)⁻¹)).prod * pairProd (prefKernel q) (letters n) *
        pf (gavBulk q l γ) (letters n)) :=
  formal_gav_even (F := Frac (2*r)) (x .q) (x (.col 0)) (x .delta) (x .tail) (middle m)
    (List.finRange (2*r)) (List.nodup_finRange _) (by rw [List.length_finRange]; omega)
    tail_sq (factorial _) (fits_prefix m) (x_ne _)

theorem gav_odd (r m : ℕ) :
    let n := 2*r+1
    let q := emb n (x .q)
    let l := emb n (x (.col 0))
    let γ := emb n (x .delta)
    SeriesLimit (Fin n) Coeff (fun t => gavSum q l γ 1 (positiveCols n m t) (letters n))
      (((letters n).map (fun u => (1-l*u)⁻¹)).prod * pairProd (prefKernel q) (letters n) *
        W (fun _ => 1) (pf (gavBulk q l γ)) (letters n)) :=
  formal_gav_odd (F := Frac (2*r+1)) (x .q) (x (.col 0)) (x .delta) (x .tail) (middle m)
    (List.finRange (2*r+1)) (List.nodup_finRange _) (by rw [List.length_finRange]; omega)
    tail_sq (factorial _) (fits_prefix m) (x_ne _)

theorem fg (n m : ℕ) :
    let a := emb n (x .q)
    let l := emb n (x (.col 0))
    let θ := emb n (x .delta)
    SeriesLimit (Fin n) Coeff (fun t => spinSum (a^2)
      ((l, fun j => poch (-θ*a) a j * poch (-(l/θ)) a j / poch (a^2) (a^2) j) ::
        (positiveCols n m t).map (fun c => (c, fun j => poch (-c) a j / poch a a j)))
        (letters n))
      (((letters n).map (fun u => (1+a)/(1-u))).prod * pairProd (prefKernel (a^2)) (letters n) *
        bordered (fgBulk a l θ) (fgBorder a l θ) (letters n)) :=
  formal_fg (F := Frac n) (x .q) (x (.col 0)) (x .delta) (x .tail) (middle m)
    (List.finRange n) (List.nodup_finRange _) tail_sq (factorial_sq _) (fits_prefix m)
    (x_ne _) one_add_a

theorem product (n m : ℕ) :
    let q := emb n (x .q)
    let l := emb n (x (.col 0))
    SeriesLimit (Fin n) Coeff (fun t => spinSum q
      ((l :: positiveCols n m t).map (fun c => (c, fun j => poch (-c) q j / poch q q j)))
      (letters n))
      (((letters n).map (fun u => 1/(1-u))).prod * pairProd (productK q) (letters n)) :=
  formal_product (F := Frac n) (x .q) (x (.col 0)) (x .tail) (middle m)
    (List.finRange n) (List.nodup_finRange _) tail_sq (factorial _) (fits_prefix m)

/-- The unshifted variables for the Hall–Littlewood specializations. -/
def hallLetters (n : ℕ) : List (Frac n) :=
  (List.finRange n).map (fun i => algebraMap (Series n) (Frac n) (MvPowerSeries.X i))

theorem warnaar (n : ℕ) :
    let q := emb n (x .q)
    let z := emb n (x .z)
    SeriesLimit (Fin n) Coeff (fun t => hallCut q z (fun _ => 1) t (hallLetters n))
      (((hallLetters n).map (fun u => (1-z*u)/(1-u))).prod * pairProd (productK q) (hallLetters n)) :=
  LW.warnaar (F := Frac n) (x .q) (x .z) (List.finRange n) (List.nodup_finRange _) (factorial _)

theorem uniform_hall (n : ℕ) :
    let q := emb n (x .q)
    let z := emb n (x .z)
    SeriesLimit (Fin n) Coeff (fun t => hallCut q z (rogersSzego q (-z)) t (hallLetters n))
      (V q z (hallLetters n)) :=
  LW.uniform_hall (F := Frac n) (x .q) (x .z) (List.finRange n) (List.nodup_finRange _) (factorial _)

end
end LW.Generic
