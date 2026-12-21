module

public import Littlewood.SignatureSeries

@[expose] public section
/-! A common summable majorant on a neighborhood. The geometric bound
sums even over all words of the prescribed length, before sorting. -/
namespace LW.Holo
open Filter Topology

private theorem geometric_words {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (N : ℕ) (S : Finset (List ℕ)) (hl : ∀ js ∈ S, js.length = N) :
    ∑ js ∈ S, r ^ js.sum ≤ (∑' n : ℕ, r ^ n)^N := by
  induction N generalizing S with
  | zero =>
    have sub : S ⊆ {[]} := fun js hj => Finset.mem_singleton.mpr
      (List.length_eq_zero_iff.mp (hl js hj))
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => pow_nonneg hr _)).trans ?_
    simp
  | succ N ih =>
    let a := fun js : List ℕ => js.headD 0
    let b := fun js : List ℕ => js.tail
    let pair := fun js => (a js,b js)
    let g := fun p : ℕ × List ℕ => r^p.1 * r^p.2.sum
    have recov : ∀ js ∈ S, a js :: b js = js := by
      intro js hj
      cases js with
      | nil => have := hl [] hj; simp at this
      | cons _ _ => rfl
    have inj : ∀ x ∈ S, ∀ y ∈ S, pair x = pair y → x = y := by
      intro x hx y hy he
      exact (recov x hx).symm.trans ((congrArg (fun p : ℕ × List ℕ => p.1 :: p.2) he).trans
        (recov y hy))
    have eq : ∑ js ∈ S, r ^ js.sum = ∑ p ∈ S.image pair, g p := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro js hj
      change _ = r^(a js) * r^(b js).sum
      rw [← pow_add, ← List.sum_cons, recov js hj]
    have sub : S.image pair ⊆ S.image a ×ˢ S.image b := by
      intro p hp
      obtain ⟨js,hj,rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem a hj,Finset.mem_image_of_mem b hj⟩
    rw [eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))).trans ?_
    have ha := (summable_geometric_of_lt_one hr hr').sum_le_tsum (S.image a)
      (fun _ _ => pow_nonneg hr _)
    have hb := ih (S.image b) (by
      intro ts ht
      obtain ⟨js,hj,rfl⟩ := Finset.mem_image.mp ht
      simp [b,hl js hj])
    rw [Finset.sum_product, pow_succ']
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul ha hb (Finset.sum_nonneg (fun _ _ => pow_nonneg hr _))
      (tsum_nonneg (fun _ => pow_nonneg hr _))

theorem geometric_signatures (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun js : Signature N => r ^ js.val.sum) := by
  apply summable_of_sum_le (c := (∑' n : ℕ, r ^ n)^N) (fun _ => pow_nonneg hr _)
  intro S
  have h := geometric_words hr hr' N (S.image Subtype.val) (by
    intro js hj
    obtain ⟨ts,_,rfl⟩ := Finset.mem_image.mp hj
    exact ts.property.1)
  rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h

theorem partSize_eq (ms : List ℕ) : partSize ms = (parts ms).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have h : ((parts ms).map Nat.succ).sum = (parts ms).sum + (parts ms).length := by
      change ((parts ms).map (fun j => j + 1)).sum = _
      rw [List.sum_map_add]
      simp
    rw [partSize, ih, parts, List.sum_append, h, parts_length, List.sum_replicate_nat]
    omega

theorem signature_majorant {E : Type} {N : ℕ} {f : Terms E N} {a B : ℝ} (ha : 1 < a) :
    Summable (fun js : Signature N => B * (a⁻¹)^js.val.sum) ∧
    ∀ t : Point E N, (∀ k, weighted a f k t ≤ B) → ∀ js : Signature N,
      ‖signatureTerm f js t‖ ≤ B * (a⁻¹)^js.val.sum := by
  have ha' : 0 < a := zero_lt_one.trans ha
  refine ⟨(geometric_signatures N (inv_nonneg.mpr ha'.le) (inv_lt_one_of_one_lt₀ ha)).mul_left B,?_⟩
  intro t ht js
  let k := js.val.sum
  let ms := mult k js.val
  have hu : Under (k+1) js.val := fun _ h => Nat.lt_succ_of_le (part_le_sum h)
  obtain ⟨hm,he⟩ := mult_spec js k hu
  have one : a ^ partSize ms * ‖f k ms t‖ ≤ weighted a f k t := by
    apply Finset.single_le_sum (f := fun m => a ^ partSize m * ‖f k m t‖) _ hm
    exact fun _ _ => mul_nonneg (pow_nonneg ha'.le _) (norm_nonneg _)
  have h := one.trans (ht k)
  rw [partSize_eq, show parts ms = js.val from he] at h
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ha' _), mul_comm]
  exact h

theorem local_majorant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} {f : Terms E N} {a B : ℝ} (ha : 1 < a) {t : Point E N}
    (ht : ∀ᶠ x in 𝓝 t, ∀ k, weighted a f k x ≤ B) :
    ∃ M : Signature N → ℝ, Summable M ∧
      ∀ᶠ x in 𝓝 t, ∀ js, ‖signatureTerm f js x‖ ≤ M js := by
  obtain ⟨hs,h⟩ := signature_majorant (B := B) (f := f) ha
  exact ⟨_,hs,ht.mono h⟩

end LW.Holo
