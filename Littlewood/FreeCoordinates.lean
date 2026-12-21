module

public import Littlewood.Formal

@[expose] public section
/-! Nonvanishing in the fraction field does not require a nonzero
constant coefficient. This matters for the Robbins and zero-spin tails. -/
namespace LW
open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F]
local notation "cc" => constantCoeff (σ := σ) (R := k)

theorem coordSeries_ne_zero (s : k) (i : σ) : coordSeries s i ≠ 0 := by
  by_cases h : s = 0
  · simp only [h, coordSeries, map_zero, zero_add, zero_mul, add_zero, inv_one, mul_one]
    intro eq
    simpa using congrArg (coeff (Finsupp.single i 1)) eq
  intro e
  exact h (by simpa using congrArg (constantCoeff (σ := σ) (R := k)) e)

theorem coordSeries_prod_ne (s q : k) (i j : σ) (hij : i ≠ j) (h : 1-s^2 ≠ 0) :
    coordSeries s i * coordSeries s j ≠ C (σ := σ) (R := k) q := by
  classical
  intro eq
  have hq : s^2 = q := by simpa [sq] using congrArg (constantCoeff (σ := σ) (R := k)) eq
  subst q
  by_cases hs : s = 0
  · exact mul_ne_zero (coordSeries_ne_zero s i) (coordSeries_ne_zero s j) (by simpa [hs] using eq)
  let b (t : σ) := 1+C (σ := σ) (R := k) s*X t
  have hc (t : σ) : coordSeries s t * b t = C (σ := σ) (R := k) s + X t := by
    rw [coordSeries, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have cleared := congrArg (fun f => f * (b i * b j)) eq
  rw [mul_mul_mul_comm, hc, hc] at cleared
  have hpoly : C (σ := σ) (R := k) (s * (1-s^2)) * (X i + X j) +
      C (σ := σ) (R := k) (1-s^4) * (X i * X j) = 0 := by
    simp only [b, map_mul, map_sub, map_pow, map_one] at cleared ⊢
    linear_combination cleared
  have hh : coeff (Finsupp.single i 1) ((X i : MvPowerSeries σ k) * X j) = 0 := by
    apply coeff_of_lt_order
    rw [LW.order_mul, X, X, order_monomial_of_ne_zero one_ne_zero,
      order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Finsupp.degree_single]
    norm_num
  have he := congrArg (coeff (Finsupp.single i 1)) hpoly
  simp only [map_add, coeff_C_mul, coeff_index_single_X, ite_eq_right hij, hh,
    add_zero, mul_zero, map_zero] at he
  exact mul_ne_zero hs h (by simpa using he)

variable [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

theorem good_coord_free (q s : k) (idx : List σ) (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) :
    Good (e q) (idx.map (coord s)) := by
  have nonconst (u : F) (hu : u ∈ idx.map (coord s)) (v : F)
      (hv : v ∈ idx.map (coord s)) (h : u ≠ v) (a : k) : u*v ≠ e a := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    rw [← coord_eq, ← coord_eq, ← map_mul]
    exact (IsFractionRing.injective _ _).ne (coordSeries_prod_ne s a i j
      (fun he => h (by rw [he])) hs2)
  refine ⟨⟨hd.map (coord_inj s hs2), ?_, ?_⟩, ?_, fun u hu v hv h => nonconst u hu v hv h q⟩
  · intro u hu
    have h : 1-s ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he] at hs2
      simp at hs2
    simpa [scalar] using fits_coord (F := F) 1 s idx (by simpa using h) u hu
  · intro u hu v hv h
    have h₁ := nonconst u hu v hv h 1
    rw [map_one] at h₁
    refine ⟨sub_ne_zero.mpr h₁.symm, ?_⟩
    intro eq
    apply nonconst u hu v hv h q⁻¹
    rw [map_inv₀]
    rw [mul_assoc] at eq
    exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp eq).symm
  · intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    rw [← coord_eq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (coordSeries_ne_zero _ _)

variable [Infinite F]

/-- Four-parameter identity in k[[yᵢ]]. The coefficient of every fixed
monomial equals that of every sufficiently large finite spin sum. -/
theorem formal_four_free (q z l δ ε s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      (boundaryCol (e q) (e z) (e l) (e δ) (e ε) ::
        (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)))
      (L (e q) (e z) (e l) (e δ) (e ε) (idx.map (coord s))) := by
  refine seriesLimit_of_cleared _ _
    (formal_cutoff_mem q z l δ ε s cs idx hd hs2 fit) ?_
  refine cleared _ _ _ _ _ (e s) (cs.map e) _
    (good_coord_free q s idx hd hs2) ?_
    (fits_coord l s idx (fit l List.mem_cons_self)) ?_
    (fits_coord s s idx (by simpa [sq] using hs2)) (phi_coord_order s idx hs2)
  · rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact fits_coord a s idx (fit a (List.mem_cons_of_mem l ha))

/-- Uniform identity with no column parameters on the Pfaffian side. -/
theorem formal_uniform_free (q z l s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      ((e l :: tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)))
      (V (e q) (e z) (idx.map (coord s))) := by
  have h := formal_four_free (F := F) q z l (l-z) ((l-z)*(q-z*l)) s cs idx hd hs2 hp fit
  have hp' : poch (e q) (e q) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have eq := (L_uniform (e q) (e z) (e l) _
    (fits_coord l s idx (fit l List.mem_cons_self))).atList
  simp only [map_sub, map_mul, spin_left_uniform _ _ _ _ _ (hd.map (coord_inj s hs2)) hp', eq] at h
  exact h

end
end LW
