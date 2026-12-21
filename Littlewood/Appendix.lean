module

public import Littlewood.Removal
public import Littlewood.SignatureMajorant
public import Littlewood.EventualGood
public import Littlewood.FixedLimsup

@[expose] public section
/-! The analytic proposition and corollary. All coordinates of the product
space vary jointly. The values of the summands at repeated letters are their
holomorphic extensions. The same convention is forced for the Pfaffian. -/
noncomputable section
namespace LW.Holo
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
  {P : Params E N} {U : Set (Point E N)}

structure Identity (P : Params E N) (U : Set (Point E N))
    (f : Terms E N) (g : Point E N → ℂ) (M : Point E N → ℝ) : Prop where
  terms : Extends P U f
  pfaffian : Removable P U g
  cutoffs : TendstoLocallyUniformlyOn (cut f) g atTop U
  absolute : TendstoLocallyUniformlyOn (mass f) M atTop U
  expanded : ∀ t ∈ U, Function.Injective t.2 → ∀ k,
    cut f k t = Spec.signatures (P.q t) (cols P k t) (letters t)
  hol : ∀ js : Signature N, DifferentiableOn ℂ (signatureTerm f js) U
  sums : ∀ t ∈ U, HasSum (fun js : Signature N => signatureTerm f js t) (g t) ∧
    HasSum (fun js : Signature N => ‖signatureTerm f js t‖) (M t)
  majorant : ∀ t ∈ U, ∃ B r : ℝ, 0 < r ∧ r < 1 ∧
    Summable (fun js : Signature N => B * r ^ js.val.sum) ∧
    ∀ᶠ x in 𝓝 t, ∀ js : Signature N, ‖signatureTerm f js x‖ ≤ B * r ^ js.val.sum

theorem joint [FiniteDimensional ℂ E] (h : Good P U) (hq : StationaryQ P) :
    ∃ f g M, Identity P U f g M := by
  obtain ⟨f,g,M,hf,hg,lc,lm⟩ := analytic_identity h hq
  refine ⟨f,g,M,hf,hg,lc,lm,fun _ ht hi => hf.cut_expanded ht hi,hf.signature_hol,
    fun _ ht => signature_hasSum h hf ht (lc.tendsto_at ht) (lm.tendsto_at ht),?_⟩
  intro t ht
  obtain ⟨a,B,ha,hB⟩ := hf.weighted_bound h ht
  obtain ⟨hs,bd⟩ := signature_majorant (B := B) (f := f) ha
  exact ⟨B,a⁻¹,inv_pos.mpr (zero_lt_one.trans ha),inv_lt_one_of_one_lt₀ ha,hs,hB.mono bd⟩

theorem eventualDomain_iff (p N : ℕ) (t : Point (D p) N) :
    t ∈ eventualDomain p N ↔
    poch t.1.1 t.1.1 N ≠ 0 ∧ ∀ j, (∀ i : Fin p, 1 - t.1.2.2.2.2.2 i * t.2 j ≠ 0) ∧
      ‖t.2 j - t.1.2.2.2.2.1‖ < ‖1 - t.1.2.2.2.2.1 * t.2 j‖ := by
  simp only [eventualDomain, Set.mem_ofPred_eq, mem_contract_eventual, phi, norm_div]
  refine and_congr_right (fun _ => forall_congr' (fun j => and_congr_right (fun _ => ?_)))
  constructor
  · rintro ⟨hne,h⟩
    simpa only [one_mul] using (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp h
  · intro h
    have hp := (norm_nonneg _).trans_lt h
    exact ⟨norm_pos_iff.mp hp,(div_lt_iff₀ hp).mpr (by simpa only [one_mul])⟩

/-- Manuscript prop:analytic, including the empty alphabet. -/
theorem eventually_constant (p N : ℕ) :
    IsOpen (eventualDomain p N) ∧ IsConnected (eventualDomain p N) ∧
      ∃ f g M, Identity (eventualParams p N) (eventualDomain p N) f g M :=
  ⟨isOpen_eventualDomain p N, isConnected_eventualDomain p N,
    joint (eventual_good p N) (fun _ _ => rfl)⟩

/-- Manuscript cor:analytic. See fixedDomain_iff_extended_limsup for the
maximum and limsup formulation, with no boundedness assumption on s. -/
theorem arbitrary_columns (s : ℕ → ℂ) (N : ℕ) :
    IsOpen {u : Fin N → ℂ | ∀ j, u j ∈ contractDomain s} ∧
      IsOpen (fixedDomain s N) ∧ ∃ f g M, Identity (fixedParams s N) (fixedDomain s N) f g M :=
  ⟨contractDomain_pi_open _ _, (fixed_good s N).op, joint (fixed_good s N) (fun _ _ => rfl)⟩

end LW.Holo
