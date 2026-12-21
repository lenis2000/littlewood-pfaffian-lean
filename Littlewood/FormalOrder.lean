module

public import Littlewood.Coordinates
public import Littlewood.SpinOrder

@[expose] public section
/-! Order of each spin summand at the actual formal coordinates. -/
namespace LW
open MvPowerSeries
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

/-- The finite prefix includes the zero column. The empty prefix gives the
constant sequence case. No restrictions on q are needed here. -/
theorem formal_order_sharp (q s : k) (pre : List k) (n : ℕ) (ms : List ℕ) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) (fit : ∀ c ∈ pre, 1-c*s ≠ 0)
    (hl : ms.length = pre.length + n) (hm : ms.sum = idx.length) :
    ∃ t : MvPowerSeries σ k,
      ι t = spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s)) ∧
      (↑((parts ms).map (· - pre.length)).sum : ℕ∞) ≤ t.order + ↑(idx.length.choose 2) := by
  have col : ∀ c ∈ pre.map e ++ List.replicate n (e s), ∃ a : k, e a = c ∧ 1-a*s ≠ 0 := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨a, rfl, fit a ha⟩
    · exact ⟨s, (List.mem_replicate.mp h).2.symm, by simpa [sq] using hs2⟩
  have diff : ∀ u ∈ idx.map (coord (F := F) s), ∀ v ∈ idx.map (coord s), u ≠ v →
      ∃ y : MvPowerSeries σ k, ι y = u-v ∧ y.order = 1 := by
    intro u hu v hv h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨_, by rw [map_sub, coord_eq, coord_eq],
      coord_sub_order s i j hs2 (fun he => h (he ▸ rfl))⟩
  suffices ∃ t : MvPowerSeries σ k,
      ι t = spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s)) ∧
      (↑((parts ms).map (· - (pre.map e).length)).sum : ℕ∞) ≤ t.order +
        ↑((idx.map (coord (F := F) s)).length.choose 2) by simpa only [List.length_map] using this
  refine spin_order_sharp (e q) (e s) (pre.map e) n ms (idx.map (coord s)) ⟨C (σ := σ) (R := k) q, rfl⟩ (hd.map (coord_inj s hs2)) ?_ ?_ ?_ ?_
    (phi_coord_order s idx hs2) diff (by simpa using hl) (by simpa using hm)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact coord_mem s i
  · intro c hc
    obtain ⟨a,he,_⟩ := col c hc
    exact ⟨C (σ := σ) (R := k) a, he⟩
  · intro c hc
    obtain ⟨a,rfl,ha⟩ := col c hc
    exact fits_coord a s idx ha
  · intro c hc
    obtain ⟨a,rfl,ha⟩ := col c hc
    exact inv_coord a s idx ha

theorem parts_length (ms : List ℕ) : (parts ms).length = ms.sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [parts, ih, Nat.add_comm]

theorem sum_sub_loss (js : List ℕ) (p : ℕ) :
    js.sum ≤ (js.map (· - p)).sum + js.length * p := by
  induction js with
  | nil => simp
  | cons j js ih => simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.succ_mul]; omega

theorem formal_order (q s : k) (pre : List k) (n : ℕ) (ms : List ℕ) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) (fit : ∀ c ∈ pre, 1-c*s ≠ 0)
    (hl : ms.length = pre.length + n) (hm : ms.sum = idx.length) :
    ∃ t : MvPowerSeries σ k,
      ι t = spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s)) ∧
      (↑(parts ms).sum : ℕ∞) ≤ t.order + ↑(idx.length * pre.length + idx.length.choose 2) := by
  obtain ⟨t,ht,ho⟩ := formal_order_sharp (F := F) q s pre n ms idx hd hs2 fit hl hm
  refine ⟨t, ht, ?_⟩
  have h := sum_sub_loss (parts ms) pre.length
  rw [parts_length, hm] at h
  refine (ENat.natCast_le_natCast.mpr h).trans ?_
  rw [ENat.natCast_add, ENat.natCast_add, add_comm (↑(idx.length * pre.length) : ℕ∞), ← add_assoc]
  exact add_le_add ho le_rfl

end LW
