module

public import Littlewood.RobbinsRegular

@[expose] public section
/-!
Unbounded Robbins sums at arbitrary w, including −1. After the bounded
subset expansion the nonempty reflected blocks gain at least the cutoff
order. Their denominators are independent of the cutoff.
-/
namespace LW.Robbins
open Littlewood (prod sh unitS)
open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

private theorem prod_power (ys : List F) (h : ∀ u ∈ ys, ∃ y : MvPowerSeries σ k,
    ι y = u ∧ 1 ≤ y.order) :
    ∃ t : MvPowerSeries σ k, (ys ≠ [] → 1 ≤ t.order) ∧
      ∀ n : ℕ, prod (fun u => u^n) ys = ι t ^ n := by
  induction ys with
  | nil => exact ⟨1, by simp, by simp [prod]⟩
  | cons u us ih =>
    obtain ⟨x,hx,ho⟩ := h u List.mem_cons_self
    obtain ⟨y,_,hy⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    exact ⟨x*y, fun _ => by
      rw [LW.order_mul]
      exact ho.trans (le_add_of_nonneg_right zero_le),
      fun n => by rw [prod, hy, map_mul, hx, mul_pow]⟩

variable [IsFractionRing (MvPowerSeries σ k) F]

theorem vars_alphabet (idx : List σ) (hd : idx.Nodup) :
    Alphabet (vars (F := F) (k := k) idx) := by
  have h : Good 0 (vars (F := F) (k := k) idx) := by
    have hc : coord (σ := σ) (F := F) (0 : k) = fun i => ι (X i) := by
      funext i
      simp [coord, scalar]
    simpa [vars, hc] using good_coord_free (F := F) (0 : k) 0 idx hd (by simp)
  exact ⟨h.nodup, h.nz, h.one, fun _ hx _ hz he => (h.pair _ hx _ hz he).1⟩

private theorem linear_ne (v : k) (i j : σ) (h : i ≠ j) :
    denW (e v) (ι (X i)) (ι (X j)) ≠ 0 ∧ ι (X i) + ι (X j) + e v ≠ 0 := by
  classical
  let d := Finsupp.single i 1
  have hn : d ≠ 0 := by simp [d]
  have hz : coeff d ((X i : MvPowerSeries σ k) * X j) = 0 := by
    apply coeff_of_lt_order
    rw [LW.order_mul, X, X, order_monomial_of_ne_zero one_ne_zero,
      order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Finsupp.degree_single]
    norm_num [d]
  change denW (ι (C (σ := σ) (R := k) v)) _ _ ≠ 0 ∧ _ + ι (C (σ := σ) (R := k) v) ≠ 0
  rw [denW, mul_assoc, ← map_mul, ← map_mul, ← map_add, ← map_add, ← map_add,
      map_ne_zero_iff _ (IsFractionRing.injective _ _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  constructor
  · intro he
    have hc := congrArg (coeff d) he
    simp only [map_add, coeff_C_mul, hz, mul_zero, add_zero, map_zero] at hc
    simp [d, coeff_index_single_X, h] at hc
  · intro he
    have hc := congrArg (coeff d) he
    simp only [map_add, coeff_C, ite_eq_right hn, add_zero, map_zero] at hc
    simp [d, coeff_index_single_X, h] at hc

theorem vars_allowed (v : k) (idx : List σ) :
    Allowed (e v) (vars (k := k) idx) := by
  intro x hx t ht he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact linear_ne v i j (by intro h; subst j; exact he rfl)

variable [Infinite F]

private theorem rows_clear (v : F) (ys : List F) (h : Alphabet ys) (hv : Allowed v ys)
    (hy : ∀ u ∈ ys, ∃ y : MvPowerSeries σ k, ι y = u ∧ 1 ≤ y.order) :
    Clears σ k (fun n => rows v n ys - Uw v ys) := by
  have eq : Uw v ys = sh (cross v) (Uw v) unitS ys := by rw [Littlewood.sh_one]
  simp only [bounded_w v _ ys h hv, eq, Littlewood.sh_subsets]
  apply clear_sum_sub
  intro p hp
  obtain ⟨t,ht,he⟩ := prod_power p.2 (F := F)
    (fun u hu => hy u ((splits_subset ys p hp).2 hu))
  by_cases h₀ : p.2 = []
  · have hU : Uw v [] = 1 := by simp [Uw, pairProd, bordered, W]
    simp only [termW, h₀, List.map_nil, hU, prod, unitS, one_mul, mul_one, sub_self]
    exact clear_zero
  · have hz : (unitS p.2 : F) = 0 := by cases h : p.2 <;> simp_all [unitS]
    simp only [termW, he, hz, zero_mul, mul_zero, sub_zero]
    convert clear_power (prod (fun x => prod (cross v x) p.1) p.2 *
        Uw v p.1 * Uw v (p.2.map (fun x => x⁻¹))) t (ht h₀) using 1
    funext n
    ring

variable [Infinite k]

theorem rows_limit_all (v : k) (idx : List σ) (hd : idx.Nodup) :
    SeriesLimit σ k (fun n => rows (e v) n (vars (k := k) idx))
      (Uw (e v) (vars (k := k) idx)) := by
  refine seriesLimit_of_cleared _ _ (rows_mem v idx hd) (rows_clear _ _
    (vars_alphabet idx hd) (vars_allowed v idx) ?_)
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨X i, rfl, by
    rw [X, order_monomial_of_ne_zero one_ne_zero, Finsupp.degree_single, Nat.cast_one]⟩

theorem ordered_limit (v : k) (idx : List σ) (hd : idx.Nodup) :
    SeriesLimit σ k (fun n => ((bottomRows idx.length n).map
      (fun b => orderedR (e v) b (vars (k := k) idx))).sum)
      (Uw (e v) (vars (k := k) idx)) := by
  have h := rows_limit_all (F := F) v idx hd
  have he := rows_ordered (e v)
  have hl : (vars (F := F) (k := k) idx).length = idx.length := List.length_map _
  simp only [he _ _ (vars_alphabet idx hd).nodup, hl] at h
  exact h

end
end LW.Robbins
