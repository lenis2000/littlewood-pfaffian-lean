module

public import Littlewood.HoloTerms

@[expose] public section
/-! The analytic domain for a fixed, possibly unbounded, sequence of spins. -/
namespace LW.Holo
open Filter Topology
abbrev Fixed := ℂ × ℂ × ℂ × ℂ

def fixedDomain (s : ℕ → ℂ) (N : ℕ) : Set (Point Fixed N) :=
  {t | poch t.1.1 t.1.1 N ≠ 0 ∧ ∀ j, t.2 j ∈ contractDomain s}

def fixedParams (s : ℕ → ℂ) (N : ℕ) : Params Fixed N where
  q := fun t => t.1.1
  z := fun t => t.1.2.1
  δ := fun t => t.1.2.2.1
  ε := fun t => t.1.2.2.2
  s := fun _ => s

theorem fixed_good (s : ℕ → ℂ) (N : ℕ) : Good (fixedParams s N) (fixedDomain s N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => differentiableOn_const _, fun _ ht => ht.1,
    fun _ ht => ht.2, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hq : ContinuousAt (fun x : Point Fixed N => x.1.1) t := by fun_prop
    have h : ∀ᶠ x in 𝓝 t, ∀ j, x.2 j ∈ contractDomain s :=
      (continuous_snd.continuousAt (x := t)).eventually
        ((contractDomain_pi_open s (Fin N)).mem_nhds ht.2)
    have hp (m : ℕ) : ContinuousAt (fun x : Point Fixed N => poch x.1.1 x.1.1 m) t := by
      induction m with
      | zero => simp; exact continuousAt_const
      | succ m ih =>
        simp only [poch_succ]
        exact ih.mul (continuousAt_const.sub (hq.mul (hq.pow _)))
    exact ((hp N).eventually_ne ht.1).and h
  · simp only [fixedParams]; fun_prop
  · simp only [fixedParams]; fun_prop
  · simp only [fixedParams]; fun_prop
  · simp only [fixedParams]; fun_prop
  · intro t ht
    have aux (js : List (Fin N)) : ∃ (p : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
        ∀ᶠ x in 𝓝 t, ∀ i ≥ p, ∀ j ∈ js, ‖phi (s i) (x.2 j)‖ ≤ r := by
      induction js with
      | nil => exact ⟨0,0,le_rfl,zero_lt_one,by simp⟩
      | cons j js ih =>
        obtain ⟨p,r,hr,hr',he⟩ := ih
        obtain ⟨a,b,hb,hb',h⟩ := contract_neighborhood s (t.2 j) (ht.2 j)
        have hcont : ContinuousAt (fun x : Point Fixed N => x.2 j) t := by fun_prop
        refine ⟨max p a,max r b,hr.trans (le_max_left _ _),max_lt hr' hb',?_⟩
        filter_upwards [he,hcont.tendsto.eventually h] with x hx hy i hi u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact (hy.2 i ((le_max_right _ _).trans hi)).trans (le_max_right _ _)
        · exact (hx i ((le_max_left _ _).trans hi) u hu).trans (le_max_left _ _)
    obtain ⟨p,r,hr,hr',he⟩ := aux (List.finRange N)
    exact ⟨p,r,hr,hr',he.mono fun _ h i hi j => h i hi j (List.mem_finRange j)⟩

end LW.Holo
