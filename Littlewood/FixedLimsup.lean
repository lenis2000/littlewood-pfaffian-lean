module

public import Littlewood.FixedDomain
public import Littlewood.Limsup

@[expose] public section
namespace LW.Holo
open Filter
variable {N : ℕ}

/-- The maximum over labelled coordinates includes repeated variables. -/
noncomputable def finiteMax (s : ℕ → ℂ) (u : Fin N → ℂ) (hn : 0 < N) (i : ℕ) : ℝ :=
  Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun j => ‖phi (s i) (u j)‖)

theorem finiteMax_eq (s : ℕ → ℂ) (t : Point Fixed N) (hn : 0 < N) (ne : letters t ≠ []) :
    finiteMax s t.2 hn = maxRatio s (letters t) ne := by
  funext i
  have h (r : ℝ) : finiteMax s t.2 hn i ≤ r ↔ maxRatio s (letters t) ne i ≤ r := by
    rw [maxRatio_le, finiteMax]
    erw [Finset.sup'_le_iff]
    simp [letters]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- The real limsup is taken on an eventually bounded sequence. -/
theorem fixedDomain_iff_limsup (s : ℕ → ℂ) (t : Point Fixed N) (hn : 0 < N) :
    t ∈ fixedDomain s N ↔
      poch t.1.1 t.1.1 N ≠ 0 ∧ (∀ i j, 1-s i*t.2 j ≠ 0) ∧
      IsBoundedUnder (· ≤ ·) atTop (finiteMax s t.2 hn) ∧
      limsup (finiteMax s t.2 hn) atTop < 1 := by
  have ne : letters t ≠ [] := List.length_pos_iff.mp (by simpa)
  have eq := contractDomain_iff_limsup s (letters t) ne
  rw [finiteMax_eq s t hn ne]
  simp only [fixedDomain, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  simpa [Fits,letters] using eq

/-- The extended limsup version needs no separate boundedness assumption. -/
theorem fixedDomain_iff_extended_limsup (s : ℕ → ℂ) (t : Point Fixed N) (hn : 0 < N) :
    t ∈ fixedDomain s N ↔
      poch t.1.1 t.1.1 N ≠ 0 ∧ (∀ i j, 1-s i*t.2 j ≠ 0) ∧
      limsup (fun i => ENNReal.ofReal (finiteMax s t.2 hn i)) atTop < 1 := by
  rw [fixedDomain_iff_limsup s t hn]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have d := (eventually_lt_of_limsup_lt hr b).mono (fun _ e => ENNReal.ofReal_le_ofReal e.le)
    exact (limsup_le_of_le (h := d)).trans_lt (ENNReal.ofReal_lt_one.mpr hr')
  · intro h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    have e := ENNReal.ofReal_toReal (hr'.trans_le le_top).ne
    have pos : 0 < r.toReal := ENNReal.toReal_pos (bot_le.trans_lt hr).ne'
      (hr'.trans_le le_top).ne
    have b : ∀ᶠ i in atTop, finiteMax s t.2 hn i ≤ r.toReal := by
      filter_upwards [eventually_lt_of_limsup_lt hr] with i hi
      exact ((ENNReal.ofReal_lt_ofReal_iff pos).mp (by rw [e]; exact hi)).le
    have low : ∀ᶠ i in atTop, 0 ≤ finiteMax s t.2 hn i := by
      apply Eventually.of_forall
      intro i
      exact (norm_nonneg _).trans (Finset.le_sup' (fun j => ‖phi (s i) (t.2 j)‖)
        (Finset.mem_univ (⟨0,hn⟩ : Fin N)))
    exact ⟨isBoundedUnder_of_eventually_le b,
      (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ low) b).trans_lt
        (ENNReal.ofReal_lt_one.mp (by rw [e]; exact hr'))⟩

end LW.Holo
