module

public import Littlewood.UniformBound

@[expose] public section
namespace LW
variable {F : Type} [NormedField F]

private theorem sum_finset (f : List ℕ → ℝ) (m n : ℕ) :
    Littlewood.sumOver f (compositions m n) =
      ∑ ms ∈ (compositions m n).toFinset, f ms := by
  rw [List.sum_toFinset f (compositions_nodup m n)]
  induction compositions m n <;> simp_all [Littlewood.sumOver]

theorem partSize_append (ms : List ℕ) (m : ℕ) :
    partSize (ms ++ [m]) = partSize ms + ms.length * m := by
  induction ms with
  | nil => simp [partSize]
  | cons x ms ih =>
    simp only [List.cons_append, partSize, ih, List.sum_append, List.sum_singleton,
      List.length_cons, Nat.succ_mul]
    omega

private theorem weighted_step (a : ℝ) (ha : 1 < a) (q : F) (cs : List (Column F))
    (c : Column F) (hc : c.2 0 = 1) (xs : List F) (k : ℕ) (hk : k ≤ cs.length) :
    weightedAbs a q cs xs - a^k * spinAbs q cs xs ≤
    weightedAbs a q (cs ++ [c]) xs - a^k * spinAbs q (cs ++ [c]) xs := by
  let S := (compositions cs.length xs.length).toFinset
  let T := (compositions (cs ++ [c]).length xs.length).toFinset
  let f := fun ms => ‖pathWeight (cs ++ [c]) ms * spin q ((cs ++ [c]).map Prod.fst) ms xs‖
  have sub : S.image (fun ms => ms ++ [0]) ⊆ T := by
    intro ms hm
    obtain ⟨ns,hn,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨e,t⟩ := (mem_compositions _ _ _).mp (List.mem_toFinset.mp hn)
    apply List.mem_toFinset.mpr
    rw [mem_compositions]
    simp [e,t]
  unfold weightedAbs spinAbs
  simp only [sum_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun ms => a ^ partSize ms * f ms - a^k * f ms) sub ?_)
  · rw [Finset.sum_image (fun _ _ _ _ h => List.append_cancel_right h)]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro ms hm
    obtain ⟨e,t⟩ := pad_column q cs c hc ms
      (((mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)).1)
    simp only [f, spin, e, t, partSize_append, Nat.mul_zero, Nat.add_zero]
  · intro ms hm h
    obtain ⟨e,t⟩ := (mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)
    have sz : k ≤ partSize ms := by
      cases ms using List.reverseRecOn with
      | nil => simp at e
      | append_singleton ms m =>
        simp at e t
        have hn : m ≠ 0 := by
          rintro rfl
          exact h (Finset.mem_image.mpr ⟨ms, List.mem_toFinset.mpr
            ((mem_compositions _ _ _).mpr ⟨e, by simpa using t⟩),rfl⟩)
        rw [partSize_append, e]
        exact hk.trans ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans
          (Nat.le_add_left _ _))
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha.le sz)
      (norm_nonneg _))

theorem spinAbs_tail_le (a : ℝ) (ha : 1 < a) (q z l δ ε : F) (s : ℕ → F) (xs : List F)
    {k K : ℕ} (hk : k ≤ K) :
    let cs := fun n => boundaryCol q z l δ ε :: ((List.range n).map s).map (uniformCol q z)
    spinAbs q (cs K) xs - spinAbs q (cs k) xs ≤ weightedAbs a q (cs K) xs * (a⁻¹)^k := by
  intro cs
  have h : weightedAbs a q (cs k) xs - a^k * spinAbs q (cs k) xs ≤
      weightedAbs a q (cs K) xs - a^k * spinAbs q (cs K) xs := by
    induction K,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have he : cs (m+1) = cs m ++ [uniformCol q z (s m)] := by
        simp [cs, List.range_succ]
      rw [he]
      exact ih.trans (weighted_step a ha q (cs m) _ (H_zero _ _ _) xs k
        (by simp only [cs, List.length_cons, List.length_map, List.length_range]; omega))
  have pos : 0 < a := zero_lt_one.trans ha
  have h₀ : 0 ≤ weightedAbs a q (cs k) xs :=
    Mass.nonneg _ (fun _ _ => mul_nonneg (pow_nonneg pos.le _) (norm_nonneg _))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos pos _), mul_comm, mul_sub]
  linarith only [h, h₀]

end LW
