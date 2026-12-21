module

public import Littlewood.Paper
public import Littlewood.AbsoluteLimit
public import Littlewood.Open

@[expose] public section
namespace LW
open Filter Topology
variable {F : Type} [NormedField F]

/-- A common time and rate of contraction for a finite alphabet. -/
theorem common_rate (s : ℕ → F) (xs : List F) (dom : ∀ u ∈ xs, u ∈ contractDomain s) :
    ∃ (N : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i ≥ N, ∀ u ∈ xs, ‖phi (s i) u‖ ≤ r := by
  induction xs with
  | nil => exact ⟨0,0,le_rfl,zero_lt_one,by simp⟩
  | cons x xs ih =>
    obtain ⟨N,r,hr,hr1,b⟩ := (dom x List.mem_cons_self).2
    obtain ⟨M,t,ht,ht1,d⟩ := ih (fun u hu => dom u (List.mem_cons_of_mem _ hu))
    refine ⟨max N M,max r t,hr.trans (le_max_left _ _),max_lt hr1 ht1,?_⟩
    intro i hi u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact (b i ((le_max_left _ _).trans hi)).trans (le_max_left _ _)
    · exact (d i ((le_max_right _ _).trans hi) _ h).trans (le_max_right _ _)

theorem contract_pair (s : ℕ → F) {u v : F} (hu : u ∈ contractDomain s)
    (hv : v ∈ contractDomain s) : 1-u*v ≠ 0 := by
  obtain ⟨fu,N,r,_,hr,b⟩ := hu
  obtain ⟨fv,M,t,_,ht,d⟩ := hv
  let i := max N M
  intro bad
  have h : phi (s i) u * phi (s i) v = 1 := by
    unfold phi
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (fu i) (fv i)), one_mul]
    calc
      _ = (1-s i*u)*(1-s i*v) - (1-(s i)^2)*(1-u*v) := by ring
      _ = _ := by rw [bad, mul_zero, sub_zero]
  have lt := (mul_le_of_le_one_right (norm_nonneg _)
    ((d i (le_max_right _ _)).trans ht.le)).trans_lt ((b i (le_max_left _ _)).trans_lt hr)
  rw [← norm_mul, h, norm_one] at lt
  exact lt_irrefl _ lt

theorem contract_regular (q : F) (s : ℕ → F) (xs : List F) (hd : xs.Nodup)
    (dom : ∀ u ∈ xs, u ∈ contractDomain s)
    (pair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → q*u*v ≠ 1) : Regular q xs := by
  refine ⟨hd, ?_, ?_⟩
  · intro u hu eq
    apply contract_pair s (dom u hu) (dom u hu)
    rw [← sub_eq_zero.mp eq, one_mul, sub_self]
  · intro u hu v hv huv
    exact ⟨contract_pair s (dom u hu) (dom v hv),
      sub_ne_zero.mpr (pair u hu v hv huv).symm⟩

/-- The initial column is s 0. Cutoff n includes the columns 0 through n.
This formula uses the unregularized Pfaffian, away from its apparent poles. -/
theorem spin_analytic [Infinite F] (q z δ ε : F) (s : ℕ → F) (xs : List F)
    (ne : xs ≠ []) (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (dom : ∀ u ∈ xs, u ∈ contractDomain s)
    (pair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → q*u*v ≠ 1) :
    let cs := fun n => boundaryCol q z (s 0) δ ε ::
      ((List.range n).map (fun i => s (i+1))).map (uniformCol q z)
    Tendsto (fun n => spinSum q (cs n) xs) atTop (𝓝 (L q z (s 0) δ ε xs)) ∧
      ∃ M : ℝ, Tendsto (fun n => spinAbs q (cs n) xs) atTop (𝓝 M) := by
  have fit : ∀ i, Fits (s i) xs := fun i u hu => (dom u hu).1 i
  have hq : q ≠ 1 := by
    intro eq
    subst q
    have h := poch_ne_of_le 1 1 hp (show 1 ≤ xs.length from List.length_pos_iff.mpr ne)
    simp [poch_succ] at h
  obtain ⟨N,r,hr,hr1,h⟩ := common_rate s xs dom
  have tail : ∀ i ≥ N, ∀ u ∈ xs, ‖phi (s (i+1)) u‖ ≤ r :=
    fun i hi => h (i+1) (Nat.le.step hi)
  exact ⟨spin_geometric q z (s 0) δ ε (fun i => s (i+1)) xs
      (contract_regular q s xs hd dom pair) hp (fit 0) (fun i => fit (i+1))
      (fun u hu => ⟨N,r,hr,hr1,fun i hi => tail i hi u hu⟩),
    tendsto_spinAbs q z (s 0) δ ε (fun i => s (i+1)) xs hq hd hp
      (fun i => fit (i+1)) N r hr hr1 tail⟩

end LW
