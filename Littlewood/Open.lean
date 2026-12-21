module

public import Littlewood.Geometric
public import Mathlib.Tactic.Linarith

@[expose] public section
/-! Openness of the contracting domain, also for unbounded column parameters. -/
namespace LW
open Filter Topology
variable {F : Type} [NormedField F]

def contractDomain (s : ℕ → F) : Set F :=
  {u | (∀ i, 1 - s i*u ≠ 0) ∧
    ∃ (N : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ i ≥ N, ‖phi (s i) u‖ ≤ r}

theorem phi_ne_square (c u : F) (hc : 1-c*u ≠ 0) (h : ‖phi c u‖ < 1) :
    1-u*u ≠ 0 := by
  intro h0
  have e := (sub_eq_zero.mp h0).symm
  have eq : phi c u = u := by
    apply (div_eq_iff hc).mpr
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm u c, mul_assoc, e, mul_one]
  rw [eq] at h
  have lt := (mul_le_of_le_one_right (norm_nonneg u) h.le).trans_lt h
  rw [← norm_mul, e, norm_one] at lt
  exact lt_irrefl _ lt

theorem phi_nearby (c u v : F) (hc : 1-c*u ≠ 0) (hv : 1-u*v ≠ 0)
    (r η : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hη : η < 1)
    (h : ‖phi c u‖ ≤ r) (d : ‖phi u v‖ ≤ η) :
    1-c*v ≠ 0 ∧ ‖phi c v‖ ≤ (r+η)/(1-η) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans d
  have low : 1-η ≤ ‖1+phi u v*phi c u‖ := by
    have t := norm_sub_norm_le (1:F) (-(phi u v*phi c u))
    rw [norm_one, norm_neg, sub_neg_eq_add, norm_mul] at t
    exact (sub_le_sub_left ((mul_le_of_le_one_right (norm_nonneg _)
      (h.trans hr1.le)).trans d) _).trans t
  have hab := norm_pos_iff.mp ((sub_pos.mpr hη).trans_le low)
  have den : 1 + phi u v * phi c u = ((1-c*v)*(1-u*u))/((1-u*v)*(1-c*u)) := by
    unfold phi
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hv hc), add_mul,
      div_mul_cancel₀ _ (mul_ne_zero hv hc)]
    ring
  have num : phi c u + phi u v = ((v-c)*(1-u*u))/((1-u*v)*(1-c*u)) := by
    unfold phi
    rw [add_comm, div_add_div _ _ hv hc]
    ring
  have pole : 1-c*v ≠ 0 := by
    intro e
    exact hab (by rw [den, e, zero_mul, zero_div])
  have eq : phi c v = (phi c u + phi u v) / (1+phi u v*phi c u) := by
    apply (eq_div_iff hab).mpr
    rw [num, den, phi, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ pole]
  refine ⟨pole, ?_⟩
  rw [eq, norm_div]
  exact div_le_div₀ (add_nonneg hr hη0) ((norm_add_le _ _).trans (add_le_add h d))
    (sub_pos.mpr hη) low

theorem contract_neighborhood (s : ℕ → F) (u : F) (hu : u ∈ contractDomain s) :
    ∃ (N : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ ∀ᶠ v in 𝓝 u,
      (∀ i, 1-s i*v ≠ 0) ∧ ∀ i ≥ N, ‖phi (s i) v‖ ≤ r := by
  obtain ⟨fits,N,r,hr,hr1,bound⟩ := hu
  have h₀ := phi_ne_square (s N) u (fits N) ((bound N le_rfl).trans_lt hr1)
  let η := (1-r)/4
  have hη : 0 < η := by unfold η; linarith
  have hη1 : η < 1 := by unfold η; linarith
  have small : (r+η)/(1-η) < 1 := by
    rw [div_lt_iff₀ (sub_pos.mpr hη1)]
    unfold η
    linarith
  refine ⟨N, (r+η)/(1-η), div_nonneg (add_nonneg hr hη.le) (sub_pos.mpr hη1).le, small, ?_⟩
  have early : ∀ᶠ v in 𝓝 u, ∀ i ∈ (↑(Finset.range N) : Set ℕ), 1-s i*v ≠ 0 := by
    apply (eventually_all_finite (Finset.range N).finite_toSet).mpr
    intro i _
    exact (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually_ne (fits i)
  have cont : ContinuousAt (fun v => 1-u*v) u :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  have ph : ContinuousAt (phi u) u := (continuousAt_id.sub continuousAt_const).div cont h₀
  have near : ∀ᶠ v in 𝓝 u, ‖phi u v‖ < η :=
    ph.norm.tendsto.eventually_lt_const (by simpa [phi] using hη)
  filter_upwards [early, cont.eventually_ne h₀, near] with v e hv hd
  have late := fun i hi => phi_nearby (s i) u v (fits i) hv r η hr hr1 hη1 (bound i hi) hd.le
  refine ⟨?_, fun i hi => (late i hi).2⟩
  intro i
  rcases lt_or_ge i N with hi | hi
  · exact e i (Finset.mem_range.mpr hi)
  · exact (late i hi).1

theorem contractDomain_open (s : ℕ → F) : IsOpen (contractDomain s) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨N,r,hr,hr1,h⟩ := contract_neighborhood s u hu
  exact h.mono (fun _ hv => ⟨hv.1,N,r,hr,hr1,hv.2⟩)

theorem contractDomain_pi_open (s : ℕ → F) (ι : Type) [Finite ι] :
    IsOpen {u : ι → F | ∀ i, u i ∈ contractDomain s} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => (contractDomain_open s).preimage (continuous_apply i))

end LW
