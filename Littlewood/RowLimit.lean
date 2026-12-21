module

public import Littlewood.FreeCoordinates
public import Littlewood.Robbins
public import Littlewood.RobbinsKernel

@[expose] public section
/-! Unbounded Robbins rows at the formal variables. -/
namespace LW
open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F]
  [Algebra (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

theorem SeriesLimit.mul {f : ℕ → F} {u : F} (h : SeriesLimit σ k f u)
    (a : MvPowerSeries σ k) : SeriesLimit σ k (fun n => ι a * f n) (ι a * u) := by
  classical
  obtain ⟨p,g,r,hp,hg,he⟩ := h
  refine ⟨fun n => a*p n,a*g,r,fun n => by rw [map_mul,hp],by rw [map_mul,hg],?_⟩
  intro d n hn
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro b hb
  have eq := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hb)
  rw [map_add] at eq
  rw [he b.2 n (by omega)]

namespace Robbins

def vars (idx : List σ) : List F := idx.map fun i => ι (X i)

private theorem inv_normal (a : k) (ha : a ≠ 0) (idx : List σ) :
    ∃ b : MvPowerSeries σ k, ι b * normal (e a) (vars (k := k) idx) = 1 := by
  let t := C (σ := σ) (R := k) a ^ idx.length.choose 2 * (idx.map fun i => C (σ := σ) (R := k) a - X i).prod
  have h : constantCoeff (σ := σ) (R := k) t ≠ 0 := by
    simp only [t, map_mul, map_pow, constantCoeff_C, map_list_prod, List.map_map,
      Function.comp_def, map_sub, constantCoeff_X, sub_zero]
    apply mul_ne_zero (pow_ne_zero _ ha)
    apply List.prod_ne_zero
    simp [ha.symm]
  have he : ι t = normal (e a) (vars (k := k) idx) := by
    simp only [t, normal, vars, List.length_map, map_mul, map_pow, map_list_prod, List.map_map,
      Function.comp_def, map_sub]
    rfl
  exact ⟨t⁻¹, by rw [← he, ← map_mul, MvPowerSeries.inv_mul_cancel _ h, map_one]⟩

variable [IsFractionRing (MvPowerSeries σ k) F] [Infinite F]

theorem rows_limit (a : k) (idx : List σ) (hd : idx.Nodup) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (hp : poch (a^2) (a^2) idx.length ≠ 0) :
    SeriesLimit σ k (fun n => rows (w (e a)) n (vars (k := k) idx))
      (U (e a) (vars (k := k) idx)) := by
  let s := -a⁻¹
  let xs : List F := idx.map (coord s)
  have h2 : 1-s^2 ≠ 0 := by
    rw [show s = -a⁻¹ from rfl, neg_sq, inv_pow, sub_ne_zero, ne_comm, Ne, inv_eq_one]
    exact (sub_ne_zero.mp ha2).symm
  have fit : 1-s*s ≠ 0 := by simpa [sq] using h2
  have h := formal_uniform_free (F := F) (a^2) (-a) s s [] idx hd h2 hp (by simp [fit])
  have hs : e s = -(e a)⁻¹ := by simp [s]
  have hf : Fits (-(e a)⁻¹) xs := hs ▸ fits_coord (F := F) s s idx fit
  have he : xs.map (y (e a)) = vars (k := k) idx := by
    simp only [xs, vars, List.map_map, Function.comp_def, y, ← hs, phi_coord s _ h2]
  have h₁ := (map_ne_zero_iff e (e).injective).mpr ha
  have h₂ : 1 - e a ^ 2 ≠ 0 := by simpa using (map_ne_zero_iff e (e).injective).mpr ha2
  have hp' : poch (e a^2) (e a^2) xs.length ≠ 0 := by
    simpa only [map_poch, map_pow, xs, List.length_map] using
      (map_ne_zero_iff e (e).injective).mpr hp
  have hcol (n : ℕ) :
      ((e s :: tailCols (σ := σ) [] s n).map (uniformCol (e (a^2)) (e (-a)))) =
        List.replicate (n+1) (col (e a)) := by
    simp [tailCols, List.replicate_succ, map_pow, map_neg, hs, col]
  have ht (n : ℕ) := transformed_rows (e a) n xs h₁ h₂ hf (hd.map (coord_inj s h2)) hp'
  have hv := V_eq (e a) xs h₁ h₂ hf
  obtain ⟨b,hb⟩ := inv_normal (F := F) a ha idx
  have hg := h.mul b
  simp only [hcol] at hg
  simp only [map_pow, map_neg, ← show xs = idx.map (coord (F := F) s) from rfl,
    ht, hv, he, ← mul_assoc, hb, one_mul] at hg
  exact hg

theorem rows_limit_w (a : k) (idx : List σ) (hd : idx.Nodup) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (hp : poch (a^2) (a^2) idx.length ≠ 0) :
    SeriesLimit σ k (fun n => rows (e (w a)) n (vars (k := k) idx))
      (Uw (e (w a)) (vars (k := k) idx)) := by
  have h := rows_limit (F := F) a idx hd ha ha2 hp
  have h₁ := (map_ne_zero_iff e (e).injective).mpr ha
  have h₂ : 1 - e a ^ 2 ≠ 0 := by simpa using (map_ne_zero_iff e (e).injective).mpr ha2
  have hy : ∀ t ∈ vars (F := F) (k := k) idx, e a-t ≠ 0 := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    change ι (C (σ := σ) (R := k) a) - ι (X i) ≠ 0
    rw [← map_sub, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    intro bad
    exact ha (by simpa using congrArg (constantCoeff (σ := σ) (R := k)) bad)
  rw [U_eq_Uw _ _ h₁ h₂ hy] at h
  rw [show e (w a) = w (e a) by simp [w]]
  exact h
end Robbins
end
end LW
