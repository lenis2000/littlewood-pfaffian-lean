module

public import Littlewood.ColumnSplit
public import Littlewood.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
/-!
The local coordinates of the formal regime. Each variable uᵢ has constant
term s, and its image under φₛ is exactly Xᵢ. Thus the variable change is
injective and the tail factors have positive total order.
-/

namespace LW
open MvPowerSeries

noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]

local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "cc" => constantCoeff (σ := σ) (R := k)

def scalarHom : k →+* F := (ι).comp (C (σ := σ) (R := k))
abbrev scalar (a : k) : F := scalarHom (σ := σ) a

theorem scalar_inj : Function.Injective (scalar (σ := σ) (k := k) (F := F)) :=
  (scalarHom (σ := σ) (k := k) (F := F)).injective

def coord (s : k) (i : σ) : F :=
  (scalar (σ := σ) s + ι (X i)) / (1 + scalar (σ := σ) s * ι (X i))

def coordSeries (s : k) (i : σ) : MvPowerSeries σ k :=
  (C (σ := σ) (R := k) s + X i) * (1 + C (σ := σ) (R := k) s * X i)⁻¹

@[simp] theorem coordSeries_const (s : k) (i : σ) : cc (coordSeries s i) = s := by
  simp [coordSeries, constantCoeff_inv]

private theorem unit_ne {a : MvPowerSeries σ k} (h : cc a ≠ 0) : ι a ≠ 0 :=
  ((isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map ι).ne_zero

private theorem unit_inv {a : MvPowerSeries σ k} (h : cc a ≠ 0) : ι (a⁻¹) = (ι a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, MvPowerSeries.mul_inv_cancel a h, map_one]

theorem coord_eq (s : k) (i : σ) : ι (coordSeries s i) = coord (F := F) s i := by
  rw [coordSeries, map_mul, unit_inv (by simp), map_add, map_add, map_one, map_mul,
      coord, div_eq_mul_inv]
  rfl

theorem coord_mem (s : k) (i : σ) : ∃ a : MvPowerSeries σ k, ι a = coord s i :=
  ⟨_, coord_eq s i⟩

private theorem coord_denom (c s : k) (i : σ) (h : 1-c*s ≠ 0) :
    1 - scalar (σ := σ) c * coord (F := F) s i ≠ 0 := by
  have hn : cc (1-C (σ := σ) (R := k) c * coordSeries s i) ≠ 0 := by simpa using h
  have e := unit_ne (F := F) hn
  rw [map_sub, map_one, map_mul, coord_eq] at e
  exact e

theorem fits_coord (c s : k) (idx : List σ) (h : 1-c*s ≠ 0) :
    Fits (scalar (σ := σ) (F := F) c) (idx.map (coord s)) := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  exact coord_denom c s i h

theorem inv_coord (c s : k) (idx : List σ) (h : 1-c*s ≠ 0)
    (u : F) (hu : u ∈ idx.map (coord s)) :
    ∃ a : MvPowerSeries σ k, ι a = (1-scalar (σ := σ) c*u)⁻¹ := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  have hn : cc (1-C (σ := σ) (R := k) c * coordSeries s i) ≠ 0 := by simpa using h
  have e := unit_inv (F := F) hn
  rw [map_sub, map_one, map_mul, coord_eq] at e
  exact ⟨_, e⟩

theorem phi_coord (s : k) (i : σ) (hs2 : 1-s^2 ≠ 0) :
    phi (scalar (σ := σ) s) (coord (F := F) s i) = ι (X i) := by
  have hn := coord_denom (F := F) s s i (by simpa [sq] using hs2)
  have hp : 1 + scalar (σ := σ) s * ι (X i) ≠ 0 := by
    have e := unit_ne (F := F) (a := 1+C (σ := σ) (R := k) s*X i) (by simp)
    rw [map_add, map_one, map_mul] at e
    exact e
  rw [phi, div_eq_iff hn, coord]
  field_simp
  ring

theorem phi_coord_order (s : k) (idx : List σ) (hs2 : 1-s^2 ≠ 0)
    (u : F) (hu : u ∈ idx.map (coord s)) :
    ∃ a : MvPowerSeries σ k, ι a = phi (scalar (σ := σ) s) u ∧ 1 ≤ a.order := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  refine ⟨X i, (phi_coord s i hs2).symm, ?_⟩
  rw [X, order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Nat.cast_one]

private theorem const_order {a : MvPowerSeries σ k} (h : cc a ≠ 0) :
    a.order = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply] at h
  have ht := order_le h
  simpa using ht

private theorem X_sub_order (i j : σ) (hij : i ≠ j) :
    (X i - X j : MvPowerSeries σ k).order = 1 := by
  classical
  rw [← Nat.cast_one, order_eq_nat]
  constructor
  · exact ⟨Finsupp.single i 1, by simp [coeff_index_single_X, hij], Finsupp.degree_single _ _⟩
  · intro d hd
    have h : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    rw [h, coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, constantCoeff_X, sub_zero]

/-- Clearing the two unit denominators leaves (1-s²)(Xᵢ-Xⱼ). -/
theorem coord_sub_order (s : k) (i j : σ) (hs2 : 1-s^2 ≠ 0) (hij : i ≠ j) :
    (coordSeries s i - coordSeries s j).order = 1 := by
  let b (t : σ) := 1+C (σ := σ) (R := k) s*X t
  have hc (t : σ) : coordSeries s t * b t = C (σ := σ) (R := k) s + X t := by
    rw [coordSeries, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have h : (coordSeries s i - coordSeries s j)*(b i*b j) = C (σ := σ) (R := k) (1-s^2)*(X i-X j) := by
    rw [sub_mul, ← mul_assoc, hc, mul_comm (b i), ← mul_assoc (coordSeries s j), hc,
        map_sub, map_one, map_pow]
    dsimp [b]
    ring
  have h₁ : cc (b i * b j) ≠ 0 := by simp [b]
  have h₂ : cc (C (σ := σ) (R := k) (1-s^2)) ≠ 0 := by simpa using hs2
  have ho := congrArg MvPowerSeries.order h
  rw [LW.order_mul, const_order h₁, LW.order_mul, const_order h₂, add_zero, zero_add,
      X_sub_order i j hij] at ho
  exact ho

variable [IsFractionRing (MvPowerSeries σ k) F]

theorem coord_inj (s : k) (hs2 : 1-s^2 ≠ 0) : Function.Injective (coord (σ := σ) (F := F) s) := by
  intro i j hij
  have h := congrArg (phi (scalar (σ := σ) s)) hij
  rw [phi_coord s i hs2, phi_coord s j hs2] at h
  exact X_inj.mp (IsFractionRing.injective _ _ h)

theorem good_coord (q s : k) (idx : List σ) (hd : idx.Nodup) (hs : s ≠ 0)
    (hs2 : 1-s^2 ≠ 0) (hq : 1-q*s^2 ≠ 0) (hdq : s^2 ≠ q) :
    Good (scalar (σ := σ) (F := F) q) (idx.map (coord s)) := by
  refine ⟨⟨hd.map (coord_inj s hs2), ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    have h : 1-s ≠ 0 := by
      intro e
      rw [← sub_eq_zero.mp e] at hs2
      simp at hs2
    simpa [scalar] using (fits_coord (F := F) 1 s idx (by simpa using h)) u hu
  · intro u hu v hv _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    have h := unit_ne (F := F) (a := 1-coordSeries s i*coordSeries s j)
      (by simpa [sq] using hs2)
    have h' := unit_ne (F := F) (a := 1-C (σ := σ) (R := k) q*coordSeries s i*coordSeries s j)
      (by simpa [sq, mul_assoc] using hq)
    rw [map_sub, map_one, map_mul, coord_eq, coord_eq] at h
    rw [map_sub, map_one, map_mul, map_mul, coord_eq, coord_eq] at h'
    exact ⟨h, h'⟩
  · intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    rw [← coord_eq]
    exact unit_ne (by simpa using hs)
  · intro u hu v hv _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    have h := unit_ne (F := F) (a := coordSeries s i*coordSeries s j-C (σ := σ) (R := k) q)
      (by simpa [sq, sub_ne_zero] using hdq)
    rw [map_sub, map_mul, coord_eq, coord_eq] at h
    exact sub_ne_zero.mp h

end
end LW
