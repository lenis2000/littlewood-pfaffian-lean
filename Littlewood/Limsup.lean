module

public import Littlewood.Analytic

@[expose] public section
namespace LW
open Filter Topology
variable {F : Type} [NormedField F]

/-- Maximum of the finitely many contraction ratios in column i. -/
noncomputable def maxRatio (s : ℕ → F) (xs : List F) (ne : xs ≠ []) (i : ℕ) : ℝ := by
  classical
  exact xs.toFinset.sup' ((List.toFinset_nonempty_iff xs).mpr ne) (fun u => ‖phi (s i) u‖)

theorem maxRatio_le (s : ℕ → F) (xs : List F) (ne : xs ≠ []) (i : ℕ) (r : ℝ) :
    maxRatio s xs ne i ≤ r ↔ ∀ u ∈ xs, ‖phi (s i) u‖ ≤ r := by
  classical
  simp only [maxRatio, Finset.sup'_le_iff, List.mem_toFinset]

/-- The real limsup is conditional, so the upper boundedness hypothesis
is part of the criterion. A contracting tail supplies it automatically. -/
theorem contractDomain_iff_limsup (s : ℕ → F) (xs : List F) (ne : xs ≠ []) :
    (∀ u ∈ xs, u ∈ contractDomain s) ↔
      (∀ i, Fits (s i) xs) ∧ IsBoundedUnder (· ≤ ·) atTop (maxRatio s xs ne) ∧
        limsup (maxRatio s xs ne) atTop < 1 := by
  constructor
  · intro dom
    obtain ⟨N,r,_,hr1,b⟩ := common_rate s xs dom
    have bound : ∀ᶠ i in atTop, maxRatio s xs ne i ≤ r :=
      eventually_atTop.mpr ⟨N, fun i hi => (maxRatio_le s xs ne i r).mpr (b i hi)⟩
    have low : ∀ᶠ i in atTop, 0 ≤ maxRatio s xs ne i := by
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil xs ne
      apply Eventually.of_forall
      intro i
      exact (norm_nonneg _).trans ((maxRatio_le s xs ne i _).mp le_rfl u hu)
    exact ⟨fun i u hu => (dom u hu).1 i, isBoundedUnder_of_eventually_le bound,
      (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ low) bound).trans_lt hr1⟩
  · rintro ⟨fits,bound,lt⟩ u hu
    obtain ⟨r,h,r1⟩ := exists_between lt
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt h bound)
    have hru := fun i hi => (maxRatio_le s xs ne i r).mp (hN i hi).le u hu
    exact ⟨fun i => fits i u hu,N,r,(norm_nonneg _).trans (hru N le_rfl),r1,hru⟩

theorem spin_limsup [Infinite F] (q z δ ε : F) (s : ℕ → F) (xs : List F)
    (ne : xs ≠ []) (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (fit : ∀ i, Fits (s i) xs) (bound : IsBoundedUnder (· ≤ ·) atTop (maxRatio s xs ne))
    (h : limsup (maxRatio s xs ne) atTop < 1)
    (pair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → q*u*v ≠ 1) :
    let cs := fun n => boundaryCol q z (s 0) δ ε ::
      ((List.range n).map (fun i => s (i+1))).map (uniformCol q z)
    Tendsto (fun n => spinSum q (cs n) xs) atTop (𝓝 (L q z (s 0) δ ε xs)) ∧
      ∃ M : ℝ, Tendsto (fun n => spinAbs q (cs n) xs) atTop (𝓝 M) :=
  spin_analytic q z δ ε s xs ne hd hp
    ((contractDomain_iff_limsup s xs ne).mpr ⟨fit,bound,h⟩) pair

theorem contractDomain_of_constant (s : ℕ → F) (p : ℕ) (c u : F)
    (tail : ∀ i ≥ p, s i = c)
    (fit : ∀ i < p, 1-s i*u ≠ 0) (h : ‖u-c‖ < ‖1-c*u‖) :
    u ∈ contractDomain s := by
  have hd := (norm_nonneg _).trans_lt h
  have he : ‖phi c u‖ < 1 := by
    rw [phi, norm_div, div_lt_iff₀ hd, one_mul]
    exact h
  refine ⟨?_, p, ‖phi c u‖, norm_nonneg _, he, ?_⟩
  · intro i
    rcases lt_or_ge i p with hi | hi
    · exact fit i hi
    · rw [tail i hi]
      exact norm_pos_iff.mp hd
  · intro i hi
    rw [tail i hi]

theorem spin_eventually_constant [Infinite F] (q z δ ε : F) (s : ℕ → F) (xs : List F)
    (p : ℕ) (c : F) (tail : ∀ i ≥ p, s i = c)
    (ne : xs ≠ []) (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (fit : ∀ i < p, Fits (s i) xs) (h : ∀ u ∈ xs, ‖u-c‖ < ‖1-c*u‖)
    (pair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → q*u*v ≠ 1) :
    let cs := fun n => boundaryCol q z (s 0) δ ε ::
      ((List.range n).map (fun i => s (i+1))).map (uniformCol q z)
    Tendsto (fun n => spinSum q (cs n) xs) atTop (𝓝 (L q z (s 0) δ ε xs)) ∧
      ∃ M : ℝ, Tendsto (fun n => spinAbs q (cs n) xs) atTop (𝓝 M) :=
  spin_analytic q z δ ε s xs ne hd hp
    (fun u hu => contractDomain_of_constant s p c u tail (fun i hi => fit i hi u hu)
      (h u hu)) pair

end LW
