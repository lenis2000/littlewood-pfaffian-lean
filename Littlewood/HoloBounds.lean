module

public import Littlewood.HoloSums
public import Littlewood.AnalyticBound
public import Littlewood.AnalyticBoundCompact
public import Littlewood.LocalSeries

@[expose] public section
/-! Local uniform bounds across coincidences. A single complex line separates
the letters. Compactness on its boundary and a sum with fixed phases allow us
to control an entire weighted absolute sum at every nearby centre. -/
noncomputable section
namespace LW.Holo
open Filter Topology Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
  {P : Params E N} {U : Set (Point E N)} {f : Terms E N} {t : Point E N}

private theorem radial (hf : Extends P U f) (k : ℕ) {r a B : ℝ}
    (ha : 0 < a) (hr : 0 < r) (inc : Set.MapsTo (move t) (closedBall 0 r) U)
    (edge : ∀ w ∈ sphere (0 : ℂ) r, weighted a f k (move t w) ≤ B) :
    weighted a f k t ≤ B := by
  let g (m : List ℕ) (w : ℂ) := (↑(a ^ partSize m) : ℂ) * f k m (move t w)
  have eq (w : ℂ) : ∑ m ∈ Indices N k, ‖g m w‖ = weighted a f k (move t w) := by
    unfold weighted
    apply Finset.sum_congr rfl
    intro m _
    rw [show g m w = _ from rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg ha.le _)]
  have h := circle_abs_sum (Indices N k) g hr
    (fun m _ => ((hf.hol k m).comp (move_diff t).differentiableOn inc).const_mul _)
    (fun w hw => by rw [eq]; exact edge w (mem_sphere_zero_iff_norm.mpr hw))
  rwa [eq,move_zero] at h

private theorem away (hf : Extends P U f) (h : Good P U) (ht : t ∈ U)
    (hi : Function.Injective t.2) (p : ℕ) (r a : ℝ) (hr : 0 ≤ r)
    (ha : 1 < a) (har : a*r < 1)
    (rate : ∀ᶠ x in 𝓝 t, ∀ i ≥ p, ∀ j, ‖phi (P.s x i) (x.2 j)‖ ≤ r) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝 t, ∀ k, weighted a f k x ≤ B := by
  have near := h.op.mem_nhds ht
  obtain ⟨B,hB⟩ := weightedAbs_eventually (𝓝 t) P.q P.z P.δ P.ε P.s Prod.snd
    (P.q t) (P.z t) (P.δ t) (P.ε t) (P.s t) t.2
    (h.hq.continuousOn.continuousAt near) (h.hz.continuousOn.continuousAt near)
    (h.hd.continuousOn.continuousAt near) (h.he.continuousOn.continuousAt near)
    (fun i => (h.hs i).continuousOn.continuousAt near)
    (fun j => (letter_diff j).continuousOn.continuousAt near)
    hi (h.hp t ht) (h.dom t ht) p r a hr ha har (by
      filter_upwards [rate,h.op.eventually_mem ht] with x hx hx' i le j
      exact ⟨hx i le j, (h.dom x hx' j).1 i⟩)
  refine ⟨B,?_⟩
  filter_upwards [hB,nearby_inj hi,h.op.eventually_mem ht] with x hb hi' hx k
  rw [hf.weighted_eq a k hx hi']
  exact hb k

theorem Extends.weighted_bound (hf : Extends P U f) (h : Good P U) (ht : t ∈ U) :
    ∃ a B : ℝ, 1 < a ∧ ∀ᶠ x in 𝓝 t, ∀ k, weighted a f k x ≤ B := by
  obtain ⟨p,r,hr,hr',rate⟩ := h.rate t ht
  let a := 2-r
  have ha : 1 < a := by unfold a; linarith
  have har : a*r < 1 := by
    unfold a
    nlinarith [sq_pos_of_pos (show 0 < 1-r by linarith)]
  let V := interior {x : Point E N | x ∈ U ∧ ∀ i ≥ p, ∀ j, ‖phi (P.s x i) (x.2 j)‖ ≤ r}
  have hv : V ∈ 𝓝 t := interior_mem_nhds.mpr ((h.op.eventually_mem ht).and rate)
  have sub : V ⊆ U := fun _ hx => (interior_subset hx).1
  obtain ⟨d,hd,centres,inj⟩ := disc hv
  have base := centres.self_of_nhds
  obtain ⟨B,hB⟩ := compact_eventual_bound (𝓝 t) (isCompact_sphere (0 : ℂ) d)
    (fun x w k => weighted a f k (move x w)) (by
      intro w hw
      have mem := base (sphere_subset_closedBall hw)
      obtain ⟨C,hC⟩ := away hf h (sub mem) (inj w hw) p r a hr ha har (by
        filter_upwards [isOpen_interior.eventually_mem mem] with x hx
        exact (interior_subset hx).2)
      refine ⟨C,?_⟩
      rw [← nhds_prod_eq]
      exact (move_cont.tendsto (t,w)).eventually hC)
  refine ⟨a,B,ha,?_⟩
  filter_upwards [centres,hB] with x hx hb k
  exact radial hf k (zero_lt_one.trans ha) hd (fun _ hw => sub (hx hw))
    (fun w hw => hb w hw k)

theorem Extends.convergence [FiniteDimensional ℂ E] (hf : Extends P U f) (h : Good P U) :
    ∃ g : Point E N → ℂ, ∃ M : Point E N → ℝ, DifferentiableOn ℂ g U ∧
      TendstoLocallyUniformlyOn (cut f) g atTop U ∧
      TendstoLocallyUniformlyOn (mass f) M atTop U := by
  apply local_series h.op _ _ hf.cut_hol
  intro t ht
  obtain ⟨a,B,ha,hB⟩ := hf.weighted_bound h ht
  have ha' := (zero_lt_one.trans ha).le
  refine ⟨B,a⁻¹, inv_nonneg.mpr ha', inv_lt_one_of_one_lt₀ ha, ?_⟩
  filter_upwards [hB,h.op.eventually_mem ht] with x hb hx k K hk
  obtain ⟨left,right⟩ := hf.tails h a ha hx k K hk
  exact ⟨left,right.trans (mul_le_mul_of_nonneg_right (hb K)
    (pow_nonneg (inv_nonneg.mpr ha') _))⟩

end LW.Holo
