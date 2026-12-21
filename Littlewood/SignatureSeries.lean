module

public import Littlewood.HoloSums
public import Littlewood.InfiniteSum

@[expose] public section
/-! Unconditional summation over the actual decreasing signatures.
The choice of a large enough cutoff is immaterial, also on diagonals. -/
noncomputable section
namespace LW.Holo
open Filter Topology
variable {E : Type} {N : ℕ}

abbrev Signature (N : ℕ) := {js : List ℕ // IsSignature N js}

def mult (k : ℕ) (js : List ℕ) := (List.range (k+1)).map (fun j => js.count j)

theorem mult_parts (k : ℕ) (ms : List ℕ) (hl : ms.length = k+1) :
    mult k (parts ms) = ms := by
  unfold mult
  apply List.ext_getElem (by simp [hl])
  intro i hi hm
  rw [List.getElem_map, List.getElem_range, count_parts, List.getElem?_eq_getElem hm]
  rfl

def signatureTerm (f : Terms E N) (js : Signature N) : Point E N → ℂ :=
  f js.val.sum (mult js.val.sum js.val)

def words (N k : ℕ) : Finset (Signature N) := by
  classical
  exact (signatureSet (k+1) N).subtype (IsSignature N)

theorem mem_words (js : Signature N) (k : ℕ) :
    js ∈ words N k ↔ Under (k+1) js.val := by
  classical
  simp only [words,Finset.mem_subtype,mem_signatureSet,and_iff_right js.property]

theorem words_exhaust (N : ℕ) : Tendsto (words N) atTop atTop := by
  apply tendsto_atTop.2
  intro S
  filter_upwards [eventually_ge_atTop (S.sup (fun js => js.val.sum))] with k hk
  intro js hj
  exact (mem_words js k).mpr fun a ha => Nat.lt_succ_of_le
    ((part_le_sum ha).trans ((Finset.le_sup (f := fun js => js.val.sum) hj).trans hk))

theorem mult_spec (js : Signature N) (k : ℕ) (h : Under (k+1) js.val) :
    mult k js.val ∈ Indices N k ∧ parts (mult k js.val) = js.val := by
  obtain ⟨ms,hm,he⟩ := (parts_bijective (k+1) N).2.2 ⟨js.property,h⟩
  have hl := ((mem_compositions ms _ _).mp hm).1
  rw [← he,mult_parts k ms hl]
  exact ⟨List.mem_toFinset.mpr hm,rfl⟩

variable [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Params E N} {U : Set (Point E N)} {f : Terms E N} {t : Point E N}

theorem Extends.signature_hol (hf : Extends P U f) (js : Signature N) :
    DifferentiableOn ℂ (signatureTerm f js) U := hf.hol _ _

private theorem extend_step (hf : Extends P U f) (h : Good P U)
    (ht : t ∈ U) (k : ℕ) (ms : List ℕ) (hm : ms ∈ Indices N k) :
    f (k+1) (ms ++ [0]) t = f k ms t := by
  obtain ⟨hl,hs⟩ := (mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)
  have hm' : ms ++ [0] ∈ Indices N (k+1) :=
    List.mem_toFinset.mpr ((mem_compositions _ _ _).mpr (by simp [hl,hs]))
  have lim := move_tendsto t
  have near := h.op.mem_nhds ht
  have eq : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (k+1) (ms ++ [0]) (move t w) = f k ms (move t w) := by
    filter_upwards [lim.eventually (h.op.eventually_mem ht),move_inj t] with w hw hi
    rw [hf.eq _ _ hm' _ hw hi,hf.eq _ _ hm _ hw hi]
    let x := move t w
    let c := uniformCol (P.q x) (P.z x) (P.s x (k+1))
    have he : cols P (k+1) x = cols P k x ++ [c] := by simp [cols,c,List.range_succ]
    obtain ⟨hw',hf'⟩ := pad_column (P.q x) (cols P k x) c (H_zero _ _ _) ms
      (by rw [length_cols,hl])
    change value P (k+1) (ms ++ [0]) x = value P k ms x
    simp only [value,he,spin,hw',hf']
  have cont (n : ℕ) (m : List ℕ) := ((hf.hol n m).continuousOn.continuousAt near).tendsto.comp lim
  exact tendsto_nhds_unique ((cont _ _).congr' eq) (cont _ _)

theorem Extends.term_eq (hf : Extends P U f) (h : Good P U) (ht : t ∈ U)
    (js : Signature N) (k : ℕ) (hb : Under (k+1) js.val) :
    signatureTerm f js t = f k (mult k js.val) t := by
  have stable (m n : ℕ) (hm : Under (m+1) js.val) (hn : m ≤ n) :
      f n (mult n js.val) t = f m (mult m js.val) t := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hu : Under (n+1) js.val := fun a ha => (hm a ha).trans_le (Nat.succ_le_succ hn)
      have he : mult (n+1) js.val = mult n js.val ++ [0] := by
        have hz : n+1 ∉ js.val := fun ha => lt_irrefl _ (hu _ ha)
        unfold mult
        rw [List.range_succ, List.map_append, List.map_singleton, List.count_eq_zero_of_not_mem hz]
      rw [he,extend_step hf h ht _ _ (mult_spec js n hu).1,ih]
  rcases le_total k js.val.sum with he|he
  · exact stable _ _ hb he
  · exact (stable _ _ (fun a ha => Nat.lt_succ_of_le (part_le_sum ha)) he).symm

private theorem reindex {R : Type} [AddCommMonoid R] (hf : Extends P U f) (h : Good P U)
    (ht : t ∈ U) (k : ℕ) (g : ℂ → R) :
    ∑ js ∈ words N k, g (signatureTerm f js t) = ∑ ms ∈ Indices N k, g (f k ms t) := by
  refine Finset.sum_bij (fun js _ => mult k js.val) ?_ ?_ ?_ ?_
  · intro js hj
    exact (mult_spec js k ((mem_words _ _).mp hj)).1
  · intro a ha b hb he
    change mult k a.val = mult k b.val at he
    apply Subtype.ext
    rw [← (mult_spec a k ((mem_words _ _).mp ha)).2,
        ← (mult_spec b k ((mem_words _ _).mp hb)).2,he]
  · intro ms hm
    have hmem := List.mem_toFinset.mp hm
    obtain ⟨hs,hb⟩ := (parts_bijective (k+1) N).1 hmem
    exact ⟨⟨parts ms,hs⟩,(mem_words _ _).mpr hb,mult_parts _ _ ((mem_compositions _ _ _).mp hmem).1⟩
  · intro js hj
    exact congrArg g (hf.term_eq h ht js k ((mem_words _ _).mp hj))

theorem signature_hasSum (h : Good P U) (hf : Extends P U f) (ht : t ∈ U)
    {v : ℂ} {M : ℝ} (hc : Tendsto (fun k => cut f k t) atTop (𝓝 v))
    (hm : Tendsto (fun k => mass f k t) atTop (𝓝 M)) :
    HasSum (fun js : Signature N => signatureTerm f js t) v ∧
      HasSum (fun js : Signature N => ‖signatureTerm f js t‖) M := by
  have he : Tendsto (fun k => ∑ js ∈ words N k, ‖signatureTerm f js t‖) atTop (𝓝 M) :=
    hm.congr (fun k => (reindex hf h ht k norm).symm)
  have hs : Summable (fun js => ‖signatureTerm f js t‖) := by
    apply summable_of_sum_le (c := M) (fun _ => norm_nonneg _)
    intro S
    apply ge_of_tendsto he
    filter_upwards [(words_exhaust N).eventually (eventually_ge_atTop S)] with k hk
    exact Finset.sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => norm_nonneg _)
  refine ⟨hasSum_of_subseq_of_summable hs (words_exhaust N) ?_,
    hasSum_of_subseq_of_summable (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hs)
      (words_exhaust N) he⟩
  exact hc.congr fun k => (reindex hf h ht k id).symm

end LW.Holo
