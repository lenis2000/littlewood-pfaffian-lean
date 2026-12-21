module

public import Littlewood.FreeCoordinates

@[expose] public section
/-! Clearing the first column before taking limits. The boundary spins and
weights may themselves be series, including the shifted values at a node. -/
namespace LW
noncomputable section
open Littlewood (prod twist sh)
variable {F : Type} [Field F]

def normalizer (c : F) (xs : List F) := prod (fun u => 1-c*u) xs

def clearedCut (q z c δ ε : F) (cs xs : List F) :=
  normalizer c xs * spinSum q (boundaryCol q z c δ ε :: cs.map (uniformCol q z)) xs

private theorem cancel_row (c : F) (xs : List F) (hc : Fits c xs) :
    normalizer c xs * prod (fun u => (1-c*u)⁻¹) xs = 1 := by
  unfold normalizer
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [prod, prod, mul_mul_mul_comm, mul_inv_cancel₀ (hc x List.mem_cons_self), one_mul]
    exact ih (hc.sublist (List.sublist_cons_self x xs))

theorem clearedCut_eq (q z c δ ε : F) (cs xs : List F)
    (hp : poch q q xs.length ≠ 0) (hd : xs.Nodup) (hc : Fits c xs) :
    clearedCut q z c δ ε cs xs =
      (splitPoly q z (paths q (cs.map (uniformCol q z))) xs δ ε).eval c := by
  let T := paths q (cs.map (uniformCol q z))
  have he : twist (fun u => (1-c*u)⁻¹) (twist (fun u => u-c) T) = twist (phi c) T := by
    funext ys
    simp only [twist, prod_eq, ← mul_assoc, ← List.prod_map_mul]
    simp only [mul_comm _ (_ - _), show phi c = (fun i => (i - c) * (1 - c * i)⁻¹) by funext i; rw [phi, div_eq_mul_inv]]
  rw [clearedCut, spin_paths _ _ _ hp hd, (paths_boundary q z c δ ε _ xs hp).atList,
    ← he, D, ← Littlewood.twist_sh, twist, ← mul_assoc, cancel_row c xs hc, one_mul,
    splitPoly_eval]
  rfl

/-- Before passing to any limit, specializing the first spin at a letter
removes exactly one variable in every cutoff. -/
theorem clearedCut_node (q z x δ ε : F) (cs xs : List F)
    (hp : poch q q (x::xs).length ≠ 0) (hd : (x::xs).Nodup)
    (hc : Fits x (x::xs)) (hc' : Fits (q*x) xs) (hn : 1-z*x+δ ≠ 0) :
    clearedCut q z x δ ε cs (x::xs) = (1-z*x+δ) *
      clearedCut q z (q*x) ((ε+(q*x-z)*δ)/(1-z*x+δ)) (q*ε) cs xs := by
  rw [clearedCut_eq _ _ _ _ _ _ _ hp hd hc,
    clearedCut_eq _ _ _ _ _ _ _ (poch_ne_of_le _ _ hp (by simp)) hd.of_cons hc',
    splitPoly_node _ _ _ _ _ _ _ (List.nodup_cons.mp hd).1 hn]

open MvPowerSeries
variable {σ k : Type} [Field k] [Algebra (MvPowerSeries σ k) F]
local notation "PS" => MvPowerSeries σ k
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)
local notation "cc" => constantCoeff (σ := σ) (R := k)

private theorem inverse_series (a : PS) (ha : cc a ≠ 0) :
    ι a ≠ 0 ∧ ι a⁻¹ = (ι a)⁻¹ := by
  have h : ι a * ι a⁻¹ = 1 := by rw [← map_mul, MvPowerSeries.mul_inv_cancel a ha, map_one]
  exact ⟨left_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_right h⟩

theorem fits_series (s : k) (idx : List σ) (a : PS) (ha : 1-cc a*s ≠ 0) :
    Fits (ι a) (idx.map (coord s)) ∧
    ∀ u ∈ idx.map (coord s), (1-ι a*u)⁻¹ ∈ (ι).range := by
  have aux (u : F) (hu : u ∈ idx.map (coord s)) :
      1-ι a*u ≠ 0 ∧ (1-ι a*u)⁻¹ ∈ (ι).range := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    have h := inverse_series (F := F) (1-a*coordSeries s i) (by simpa using ha)
    rw [map_sub, map_one, map_mul, coord_eq] at h
    exact ⟨h.1, _, h.2⟩
  exact ⟨fun u hu => (aux u hu).1, fun u hu => (aux u hu).2⟩

private theorem norm_mem (s : k) (idx : List σ) (c : PS) :
    normalizer (ι c) (idx.map (coord s)) ∈ (ι).range := by
  induction idx with
  | nil => exact (ι).range.one_mem
  | cons i idx ih =>
    rw [List.map_cons, normalizer, prod]
    exact (ι).range.mul_mem ((ι).range.sub_mem (ι).range.one_mem
      ((ι).range.mul_mem ⟨c,rfl⟩ (coord_mem s i))) ih

variable [IsFractionRing (MvPowerSeries σ k) F]

private theorem clearedCut_mem (q z s : k) (c δ ε : PS) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) (hc : 1-cc c*s ≠ 0)
    (fit : ∀ a ∈ cs, 1-a*s ≠ 0) (n : ℕ) :
    clearedCut (e q) (e z) (ι c) (ι δ) (ι ε) (tailCols (σ := σ) cs s n)
      (idx.map (coord s)) ∈ (ι).range := by
  have col : ∀ b ∈ boundaryCol (e q) (e z) (ι c) (ι δ) (ι ε) ::
      (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z)),
      (∃ a : PS, ι a = b.1 ∧ 1-cc a*s ≠ 0) ∧ ∀ m, b.2 m ∈ (ι).range := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨⟨c,rfl,hc⟩, fun m => ?_⟩
      refine ⟨d (C (σ := σ) (R := k) q) (C (σ := σ) (R := k) z) c δ ε m * C (σ := σ) (R := k) (poch q q m)⁻¹, ?_⟩
      rw [map_mul, map_d]
      change _ * e ((poch q q m)⁻¹) = d _ _ _ _ _ _ / poch _ _ _
      rw [map_inv₀, map_poch, div_eq_mul_inv]
      rfl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have h : ∃ t : k, e t = a ∧ 1-t*s ≠ 0 := by
      rcases List.mem_append.mp ha with hu|hu
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        exact ⟨t,rfl,fit t ht⟩
      · exact ⟨s,(List.mem_replicate.mp hu).2.symm,by simpa [sq] using hs2⟩
    obtain ⟨t,rfl,ht⟩ := h
    exact ⟨⟨C (σ := σ) (R := k) t,rfl,by simpa using ht⟩,
      fun m => ⟨C (σ := σ) (R := k) (H q z t m),map_H e _ _ _ _⟩⟩
  refine (ι).range.mul_mem (norm_mem s idx c) (spinSum_mem (A := (ι).range)
    (q := e q) ⟨C (σ := σ) (R := k) q,rfl⟩ (hd.map (coord_inj s hs2)) ?_ _ ?_ ?_ ?_ (fun b hb => (col b hb).2))
  · intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact coord_mem s i
  · intro b hb
    obtain ⟨a,he,_⟩ := (col b hb).1
    exact ⟨a,he⟩
  · intro b hb
    obtain ⟨a,he,ha⟩ := (col b hb).1
    rw [← he]
    exact (fits_series s idx a ha).1
  · intro b hb
    obtain ⟨a,he,ha⟩ := (col b hb).1
    rw [← he]
    exact (fits_series s idx a ha).2

variable [Infinite F]

theorem infinite_cleared (q z s : k) (c δ ε : PS) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (hc : 1-cc c*s ≠ 0)
    (fit : ∀ a ∈ cs, 1-a*s ≠ 0) :
    SeriesLimit σ k (fun n => clearedCut (e q) (e z) (ι c) (ι δ) (ι ε)
      (tailCols (σ := σ) cs s n) (idx.map (coord s)))
      (Lhat (e q) (e z) (ι c) (ι δ) (ι ε) (idx.map (coord s))) := by
  have hfit := (fits_series (F := F) s idx c hc).1
  have hp' : poch (e q) (e q) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  obtain ⟨D,hD,h⟩ := cleared _ (e z) (ι c) (ι δ) (ι ε) (e s) (cs.map e) _
    (good_coord_free q s idx hd hs2) hp' hfit
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha; exact fits_coord b s idx (fit b hb))
    (fits_coord s s idx (by simpa [sq] using hs2)) (phi_coord_order s idx hs2)
  obtain ⟨a,ha⟩ := norm_mem (F := F) s idx c
  refine seriesLimit_of_cleared _ _ (clearedCut_mem q z s c δ ε cs idx hd hs2 hc fit)
    ⟨D,hD,fun n => ?_⟩
  obtain ⟨t,ht,ho⟩ := h n
  refine ⟨a*t, ?_, by rw [order_mul]; exact ho.trans (le_add_of_nonneg_left zero_le)⟩
  rw [map_mul, ha, ht, mul_left_comm, mul_sub, L, twist, ← mul_assoc (normalizer _ _) _ (Lhat _ _ _ _ _ _),
    cancel_row _ _ hfit, one_mul]
  rfl

/-- Both sides at the node and the shifted left limit. The same reduction
also holds before the limit, with exactly the same number of tail columns. -/
theorem infinite_reduction (q z s : k) (δ ε : PS) (cs : List k) (i : σ) (idx : List σ)
    (hd : (i::idx).Nodup) (hs2 : 1-s^2 ≠ 0) (hq : 1-q*s^2 ≠ 0)
    (hp : poch q q (i::idx).length ≠ 0)
    (hn : 1-z*s+cc δ ≠ 0) (fit : ∀ a ∈ cs, 1-a*s ≠ 0) :
    let x := coord (F := F) s i
    let xs := idx.map (coord (F := F) s)
    let b := 1-e z*x+ι δ
    let t := (ι ε+(e q*x-e z)*ι δ)/b
    let r := Lhat (e q) (e z) (e q*x) t (e q*ι ε) xs
    let l := fun n => clearedCut (e q) (e z) x (ι δ) (ι ε) (tailCols (σ := σ) cs s n) (x::xs)
    let l' := fun n => clearedCut (e q) (e z) (e q*x) t (e q*ι ε) (tailCols (σ := σ) cs s n) xs
    (∀ n, l n = b * l' n) ∧ SeriesLimit σ k l' r ∧ SeriesLimit σ k l (b*r) ∧
      Lhat (e q) (e z) x (ι δ) (ι ε) (x::xs) = b*r := by
  dsimp only
  let x := coordSeries s i
  let b := 1-C (σ := σ) (R := k) z*x+δ
  let t := (ε+(C (σ := σ) (R := k) q*x-C (σ := σ) (R := k) z)*δ)*b⁻¹
  have hb := inverse_series (F := F) b (by simpa [b,x] using hn)
  have hb' : ι b = 1-e z*coord s i+ι δ := by
    simp only [b, x, map_add, map_sub, map_one, map_mul, coord_eq]; rfl
  rw [hb'] at hb
  have ht : ι t = (ι ε+(e q*coord s i-e z)*ι δ)/(1-e z*coord s i+ι δ) := by
    rw [show t = _ from rfl, map_mul, hb.2, map_add, map_mul, map_sub, map_mul, div_eq_mul_inv]
    unfold x
    rw [coord_eq]
    rfl
  have good := good_coord_free (F := F) q s (i::idx) hd hs2
  rw [List.map_cons] at good
  have eq := Lhat_node (e q) (e z) _ _ (ι ε) _ good.toRegular hb.1
  have h₀ : 1-cc x*s ≠ 0 := by simpa [x,sq] using hs2
  have h₁ : 1-cc (C (σ := σ) (R := k) q*x)*s ≠ 0 := by simpa [x,sq,mul_assoc] using hq
  have hx : ι x = coord s i := coord_eq s i
  have hq' : ι (C (σ := σ) (R := k) q*x) = e q*coord s i := by rw [map_mul,hx]; rfl
  have fit₀ := (fits_series (F := F) s (i::idx) x h₀).1
  have fit₁ := (fits_series (F := F) s idx _ h₁).1
  rw [hx, List.map_cons] at fit₀
  rw [hq'] at fit₁
  have hp' : poch (e q) (e q) (coord s i :: idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_cons, List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  refine ⟨fun _ => clearedCut_node _ _ _ _ _ _ _ hp' good.nodup fit₀ fit₁ hb.1, ?_, ?_, eq⟩
  · have h := infinite_cleared (F := F) q z s _ t (C (σ := σ) (R := k) q*ε) cs idx hd.of_cons hs2
      (poch_ne_of_le _ _ hp (by simp)) h₁ fit
    rw [hq', ht, map_mul] at h
    exact h
  · have h := infinite_cleared (F := F) q z s x δ ε cs (i::idx) hd hs2 hp h₀ fit
    rw [hx, List.map_cons, eq] at h
    exact h

/-- The normalized infinite left and right sides admit the same polynomial
in the first spin. Its highest coefficient is independent of both boundary
weights. This derives the degree estimates after the finite identity. -/
theorem infinite_degrees (q z s : k) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ a ∈ cs, 1-a*s ≠ 0) :
    ∃ p : PS → PS → Polynomial F,
      (∀ δ ε, (p δ ε).natDegree ≤ idx.length ∧
        (p δ ε - p 0 0).degree < (idx.length : WithBot ℕ)) ∧
      (∀ c δ ε : PS, 1-cc c*s ≠ 0 →
        SeriesLimit σ k (fun n => clearedCut (e q) (e z) (ι c) (ι δ) (ι ε)
          (tailCols (σ := σ) cs s n) (idx.map (coord s))) ((p δ ε).eval (ι c))) ∧
      ∀ c δ ε : PS, (p δ ε).eval (ι c) =
        Lhat (e q) (e z) (ι c) (ι δ) (ι ε) (idx.map (coord s)) := by
  let xs := idx.map (coord (F := F) s)
  let p := fun δ ε : PS => Polynomial.C (pref (e q) xs) * pfPoly (e q) (e z) xs (ι δ) (ι ε)
  have he (c δ ε : PS) : (p δ ε).eval (ι c) = Lhat (e q) (e z) (ι c) (ι δ) (ι ε) xs := by
    rw [show p δ ε = _ from rfl, Polynomial.eval_mul, Polynomial.eval_C, eval_pfPoly]
    rfl
  refine ⟨p,?_,?_,he⟩
  · intro δ ε
    have hl : xs.length = idx.length := List.length_map _
    unfold p
    rw [← hl]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (natDegree_pfPoly _ _ _ _ _), ?_⟩
    rw [map_zero, ← mul_sub]
    by_cases h : xs = []
    · simp [h,pfPoly,bordered,W]
    · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        ((Polynomial.natDegree_C_mul_le _ _).trans_lt (natDegree_pfPoly_sub _ _ _ _ _ h)))
  · intro c δ ε hc
    rw [he]
    exact infinite_cleared q z s c δ ε cs idx hd hs2 hp hc fit

end
end LW
