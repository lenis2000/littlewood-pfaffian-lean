module

public import Littlewood.Cleared
public import Littlewood.Coordinates
public import Littlewood.Regularity
public import Littlewood.SeriesLimit
public import Littlewood.Uniform

@[expose] public section
/-! The two formal Littlewood identities. The coefficient field k may be
the rational function field of the paper. The list idx gives the independent
series variables. Its length is N. The finite prefix has length 1 + cs.length.
The cutoff n adds n constant columns after that prefix. -/
namespace LW
open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

/-- Finite prefix followed by n copies of s, without the zero column. -/
def tailCols (cs : List k) (s : k) (n : ℕ) : List F :=
  cs.map e ++ List.replicate n (e s)

private theorem tail_mem (cs : List k) (s : k) (n : ℕ)
    {a : F} (ha : a ∈ tailCols (σ := σ) cs s n) :
    ∃ c ∈ s :: cs, e c = a := by
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact ⟨c, List.mem_cons_of_mem s hc, rfl⟩
  · exact ⟨s, List.mem_cons_self, (List.mem_replicate.mp h).2.symm⟩

private theorem column_mem (q z l δ ε s : k) (cs : List k) (n : ℕ) (c : Column F)
    (hc : c ∈ boundaryCol (e q) (e z) (e l) (e δ) (e ε) ::
      (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) :
    (∃ a ∈ l :: s :: cs, e a = c.1) ∧ (∀ m, c.2 m ∈ (ι).range) := by
  rcases List.mem_cons.mp hc with rfl|h
  · refine ⟨⟨l, List.mem_cons_self, rfl⟩, fun m => ?_⟩
    refine ⟨C (σ := σ) (R := k) (d q z l δ ε m / poch q q m), ?_⟩
    change e _ = d _ _ _ _ _ _ / poch _ _ _
    rw [map_div₀, map_d, map_poch]
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,hb,rfl⟩ := tail_mem cs s n ha
    refine ⟨⟨b, List.mem_cons_of_mem l hb, rfl⟩, fun m => ?_⟩
    exact ⟨C (σ := σ) (R := k) (H q z b m), map_H e _ _ _ _⟩

variable [IsFractionRing (MvPowerSeries σ k) F]

theorem formal_cutoff_mem (q z l δ ε s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) (n : ℕ) :
    spinSum (e q) (boundaryCol (e q) (e z) (e l) (e δ) (e ε) ::
      (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)) ∈ (ι).range := by
  have cm := column_mem (F := F) (σ := σ) q z l δ ε s cs n
  have fits : ∀ c ∈ l :: s :: cs, 1-c*s ≠ 0 := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · exact fit _ List.mem_cons_self
    rcases List.mem_cons.mp h with rfl|h
    · simpa [sq] using hs2
    · exact fit _ (List.mem_cons_of_mem _ h)
  refine spinSum_mem (A := (ι).range) (q := e q) ⟨C (σ := σ) (R := k) q, rfl⟩ (hd.map (coord_inj s hs2)) ?_ _ ?_ ?_ ?_
    (fun c hc => (cm _ hc).2)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact coord_mem s i
  · intro c hc
    obtain ⟨a,_,eq⟩ := (cm _ hc).1
    exact ⟨C (σ := σ) (R := k) a, eq⟩
  · intro c hc
    obtain ⟨a,ha,eq⟩ := (cm _ hc).1
    rw [← eq]
    exact fits_coord a s idx (fits _ ha)
  · intro c hc x hx
    obtain ⟨a,ha,eq⟩ := (cm _ hc).1
    rw [← eq]
    exact inv_coord a s idx (fits _ ha) x hx

variable [Infinite F]

/-- Four-parameter identity in k[[yᵢ]]. The coefficient of every fixed
monomial equals that of every sufficiently large finite spin sum. -/
theorem formal_four (q z l δ ε s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs : s ≠ 0) (hs2 : 1-s^2 ≠ 0) (hq : 1-q*s^2 ≠ 0) (hdq : s^2 ≠ q)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      (boundaryCol (e q) (e z) (e l) (e δ) (e ε) ::
        (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)))
      (L (e q) (e z) (e l) (e δ) (e ε) (idx.map (coord s))) := by
  refine seriesLimit_of_cleared _ _
    (formal_cutoff_mem q z l δ ε s cs idx hd hs2 fit) ?_
  refine cleared _ _ _ _ _ (e s) (cs.map e) _
    (good_coord q s idx hd hs hs2 hq hdq) ?_
    (fits_coord l s idx (fit l List.mem_cons_self)) ?_
    (fits_coord s s idx (by simpa [sq] using hs2)) (phi_coord_order s idx hs2)
  · rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact fits_coord a s idx (fit a (List.mem_cons_of_mem l ha))

/-- Uniform identity with no column parameters on the Pfaffian side. -/
theorem formal_uniform (q z l s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs : s ≠ 0) (hs2 : 1-s^2 ≠ 0) (hq : 1-q*s^2 ≠ 0) (hdq : s^2 ≠ q)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      ((e l :: tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)))
      (V (e q) (e z) (idx.map (coord s))) := by
  have h := formal_four (F := F) q z l (l-z) ((l-z)*(q-z*l)) s cs idx hd hs hs2 hq hdq hp fit
  have hp' : poch (e q) (e q) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have eq := (L_uniform (e q) (e z) (e l) _
    (fits_coord l s idx (fit l List.mem_cons_self))).atList
  simp only [map_sub, map_mul, spin_left_uniform _ _ _ _ _ (hd.map (coord_inj s hs2)) hp', eq] at h
  exact h

end
end LW
