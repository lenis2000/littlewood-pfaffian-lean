module

public import Littlewood.Discs
public import Littlewood.SpinDifference

@[expose] public section
/-! Cutoff sums of the holomorphic extensions and their absolute tails. -/
noncomputable section
namespace LW.Holo
open Filter Topology

variable {E : Type} {N : ℕ}

def cut (f : Terms E N) (k : ℕ) (t : Point E N) := ∑ m ∈ Indices N k, f k m t
def mass (f : Terms E N) (k : ℕ) (t : Point E N) := ∑ m ∈ Indices N k, ‖f k m t‖
def weighted (a : ℝ) (f : Terms E N) (k : ℕ) (t : Point E N) :=
  ∑ m ∈ Indices N k, a ^ partSize m * ‖f k m t‖

private theorem sum_finset {R : Type} [CommRing R] (f : List ℕ → R) (n k : ℕ) :
    Littlewood.sumOver f (compositions (k+1) n) = ∑ ms ∈ Indices n k, f ms := by
  unfold Indices
  rw [List.sum_toFinset f (compositions_nodup _ _)]
  induction compositions (k+1) n <;> simp_all [Littlewood.sumOver]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Params E N} {U : Set (Point E N)} {f : Terms E N} {t : Point E N}

theorem Extends.cut_eq (hf : Extends P U f) (k : ℕ) (ht : t ∈ U)
    (hi : Function.Injective t.2) :
    cut f k t = spinSum (P.q t) (cols P k t) (letters t) := by
  rw [spinSum, length_cols, length_letters, sum_finset]
  exact Finset.sum_congr rfl (fun m hm => hf.eq k m hm t ht hi)

theorem Extends.mass_eq (hf : Extends P U f) (k : ℕ) (ht : t ∈ U)
    (hi : Function.Injective t.2) :
    mass f k t = spinAbs (P.q t) (cols P k t) (letters t) := by
  rw [spinAbs, length_cols, length_letters, sum_finset]
  exact Finset.sum_congr rfl (fun m hm => congrArg norm (hf.eq k m hm t ht hi))

theorem Extends.weighted_eq (hf : Extends P U f) (a : ℝ) (k : ℕ) (ht : t ∈ U)
    (hi : Function.Injective t.2) :
    weighted a f k t = weightedAbs a (P.q t) (cols P k t) (letters t) := by
  rw [weightedAbs, length_cols, length_letters, sum_finset]
  exact Finset.sum_congr rfl (fun m hm =>
    congrArg (fun x => a ^ partSize m * ‖x‖) (hf.eq k m hm t ht hi))

theorem Extends.cut_hol (hf : Extends P U f) (k : ℕ) : DifferentiableOn ℂ (cut f k) U :=
  DifferentiableOn.fun_sum (A := f k) (fun m _ => hf.hol k m)

theorem Extends.mass_cont (hf : Extends P U f) (k : ℕ) : ContinuousOn (mass f k) U :=
  continuousOn_finsetSum _ (fun m _ => (hf.hol k m).continuousOn.norm)

theorem Extends.weighted_cont (hf : Extends P U f) (a : ℝ) (k : ℕ) :
    ContinuousOn (weighted a f k) U :=
  continuousOn_finsetSum _ (fun m _ => continuousOn_const.mul (hf.hol k m).continuousOn.norm)

theorem Extends.tails (hf : Extends P U f) (h : Good P U) (a : ℝ) (ha : 1 < a)
    (ht : t ∈ U) (k K : ℕ) (hk : k ≤ K) :
    ‖cut f K t - cut f k t‖ ≤ mass f K t - mass f k t ∧
      mass f K t - mass f k t ≤ weighted a f K t * (a⁻¹)^k := by
  have lim := move_tendsto t
  have near := h.op.mem_nhds ht
  have tail : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      ‖cut f K (move t w) - cut f k (move t w)‖ ≤ mass f K (move t w) - mass f k (move t w) ∧
      mass f K (move t w) - mass f k (move t w) ≤ weighted a f K (move t w) * (a⁻¹)^k := by
    filter_upwards [lim.eventually (h.op.eventually_mem ht),move_inj t] with w hw hi
    rw [hf.cut_eq K hw hi, hf.cut_eq k hw hi, hf.mass_eq K hw hi, hf.mass_eq k hw hi,
      hf.weighted_eq a K hw hi]
    let x := move t w
    exact ⟨spin_difference (P.q x) (P.z x) (P.s x 0) (P.δ x) (P.ε x)
      (fun i => P.s x (i+1)) (letters x) hk,
      spinAbs_tail_le a ha (P.q x) (P.z x) (P.s x 0) (P.δ x) (P.ε x)
        (fun i => P.s x (i+1)) (letters x) hk⟩
  have hc (i : ℕ) := ((hf.cut_hol i).continuousOn.continuousAt near).tendsto.comp lim
  have hm (i : ℕ) := ((hf.mass_cont i).continuousAt near).tendsto.comp lim
  have hw := ((hf.weighted_cont a K).continuousAt near).tendsto.comp lim
  exact ⟨le_of_tendsto_of_tendsto ((hc K).sub (hc k)).norm ((hm K).sub (hm k)) (tail.mono fun _ => And.left),
    le_of_tendsto_of_tendsto ((hm K).sub (hm k)) (hw.mul_const _) (tail.mono fun _ => And.right)⟩

end LW.Holo
