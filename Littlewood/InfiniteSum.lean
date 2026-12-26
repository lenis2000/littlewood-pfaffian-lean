import Littlewood.Signature
import Littlewood.SeriesLimit

/-! Arbitrary scalar weights on decreasing signatures, summed coefficientwise. -/
namespace LW
open MvPowerSeries
noncomputable section

theorem part_le_sum {js : List ℕ} {j : ℕ} (hj : j ∈ js) : j ≤ js.sum := by
  induction js with
  | nil => simp at hj
  | cons a js ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem coherent_extension {A : Type} [Zero A] (p N : ℕ) (f : ℕ → List ℕ → A)
    (step : ∀ n b ms, ms.length = p+n →
      f (n+b) (ms ++ List.replicate b 0) = f n ms) :
    ∃ g : List ℕ → A, ∀ n ms, ms ∈ compositions (p+n) N → g (parts ms) = f n ms := by
  classical
  have unique : ∀ n m ms ts, ms.length = p+n → ts.length = p+m →
      parts ms = parts ts → n ≤ m → f n ms = f m ts := by
    intro n m ms ts hl hl' he hn
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : ms ++ List.replicate b 0 = ts := parts_injective
      (by simp only [List.length_append, List.length_replicate, hl, hl', Nat.add_assoc])
      ((parts_pad ms b).trans he)
    rw [← e, step n b ms hl]
  have aux (js : List ℕ) : ∃ x : A, ∀ n ms, ms ∈ compositions (p+n) N →
      parts ms = js → x = f n ms := by
    by_cases h : ∃ m ts, ts ∈ compositions (p+m) N ∧ parts ts = js
    · obtain ⟨m,ts,ht,rfl⟩ := h
      refine ⟨f m ts, ?_⟩
      intro n ms hm he
      have hl := ((mem_compositions _ _ _).mp hm).1
      have hl' := ((mem_compositions _ _ _).mp ht).1
      rcases le_total m n with h|h
      · exact unique m n ts ms hl' hl he.symm h
      · exact (unique n m ms ts hl hl' he h).symm
    · exact ⟨0, fun n ms hm he => (h ⟨n,ms,hm,he⟩).elim⟩
  choose g hg using aux
  exact ⟨g, fun n ms hm => hg _ n ms hm rfl⟩

def signatureSet (b N : ℕ) : Finset (List ℕ) :=
  (compositions b N).toFinset.image parts

theorem mem_signatureSet (js : List ℕ) (b N : ℕ) :
    js ∈ signatureSet b N ↔ IsSignature N js ∧ Under b js := by
  simp only [signatureSet, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨ms,hm,rfl⟩
    exact (parts_bijective b N).1 hm
  · exact fun h => (parts_bijective b N).2.2 h

theorem cover_signature {js : List ℕ} {N : ℕ} (p : ℕ) (hj : IsSignature N js) :
    ∃ n ms, ms ∈ compositions (p+n) N ∧ parts ms = js := by
  refine ⟨js.sum + 1, (parts_bijective (p + (js.sum + 1)) N).2.2 ⟨hj,?_⟩⟩
  intro a ha
  have h := part_le_sum ha
  omega

variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

/-- A single series per decreasing signature, representing every cutoff
in which that signature occurs. -/
theorem signature_lifts (q s : k) (pre : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) (fit : ∀ c ∈ pre, 1-c*s ≠ 0) :
    ∃ P : List ℕ → MvPowerSeries σ k,
      (∀ n ms, ms ∈ compositions (pre.length+n) idx.length →
        ι (P (parts ms)) =
          spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s))) ∧
      (∀ js, IsSignature idx.length js →
        (↑js.sum : ℕ∞) ≤ (P js).order + ↑(idx.length*pre.length + idx.length.choose 2)) := by
  classical
  let f := fun n ms => spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s))
  have step : ∀ n b ms, ms.length = pre.length+n →
      f (n+b) (ms ++ List.replicate b 0) = f n ms := by
    intro n b ms hl
    have h := spin_pad (e q) (pre.map e ++ List.replicate n (e s)) (List.replicate b (e s))
      ms (by simpa using hl)
    simp only [List.length_replicate] at h
    unfold f
    rw [List.replicate_add, ← List.append_assoc, h]
  obtain ⟨g,hg⟩ := coherent_extension pre.length idx.length f step
  let r := idx.length*pre.length + idx.length.choose 2
  have aux (js : List ℕ) : ∃ t : MvPowerSeries σ k, IsSignature idx.length js →
      ι t = g js ∧ (↑js.sum : ℕ∞) ≤ t.order + ↑r := by
    by_cases hj : IsSignature idx.length js
    · obtain ⟨n,ms,hm,rfl⟩ := cover_signature pre.length hj
      obtain ⟨hl,hs⟩ := (mem_compositions _ _ _).mp hm
      rw [hg n ms hm]
      obtain ⟨t,ht,ho⟩ := formal_order (F := F) q s pre n ms idx hd hs2 fit hl hs
      exact ⟨t, fun _ => ⟨ht,ho⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose P hP using aux
  refine ⟨P, ?_, fun js hj => (hP js hj).2⟩
  intro n ms hm
  exact (hP _ ((parts_bijective _ _).1 hm).1).1.trans (hg n ms hm)

/-- A coefficientwise sum over all signatures. Every finite superset of
the support gives the same answer, independently of the exhaustion. -/
def SignatureSum (N : ℕ) (P : List ℕ → MvPowerSeries σ k) (w : List ℕ → k)
    (g : MvPowerSeries σ k) : Prop :=
  ∀ d : σ →₀ ℕ, ∃ S : Finset (List ℕ),
    (∀ js ∈ S, IsSignature N js) ∧
    (∀ js, IsSignature N js → js ∉ S → w js * coeff k d (P js) = 0) ∧
    ∀ T : Finset (List ℕ), S ⊆ T → (∀ js ∈ T, IsSignature N js) →
      coeff k d g = ∑ js ∈ T, w js * coeff k d (P js)

theorem signature_sum (N p : ℕ) (P : List ℕ → MvPowerSeries σ k) (w : List ℕ → k)
    (ho : ∀ js, IsSignature N js → (↑js.sum : ℕ∞) ≤ (P js).order + ↑(N*p + N.choose 2)) :
    ∃ g : MvPowerSeries σ k, SignatureSum N P w g ∧
      ∀ (d : σ →₀ ℕ) (n : ℕ), N*p + N.choose 2 + d.degree < n →
        coeff k d g = ∑ js ∈ signatureSet (p+n) N, w js * coeff k d (P js) := by
  let r := N*p + N.choose 2
  let S := fun d : σ →₀ ℕ => signatureSet (r+d.degree+1) N
  let g : MvPowerSeries σ k := fun d => ∑ js ∈ S d, w js * coeff k d (P js)
  have hz (d : σ →₀ ℕ) : ∀ js, IsSignature N js → js ∉ S d → w js * coeff k d (P js) = 0 := by
    intro js hj hn
    suffices (↑d.degree : ℕ∞) < (P js).order by rw [coeff_of_lt_order this, mul_zero]
    by_contra! h
    have hh := (ho js hj).trans (add_le_add h le_rfl)
    rw [← ENat.coe_add, ENat.coe_le_coe] at hh
    apply hn
    refine (mem_signatureSet _ _ _).mpr ⟨hj, ?_⟩
    intro a ha
    have he := part_le_sum ha
    dsimp [r]
    omega
  have hg : SignatureSum N P w g := by
    intro d
    refine ⟨S d, fun js hj => ((mem_signatureSet _ _ _).mp hj).1, hz d, ?_⟩
    intro T ht hT
    exact Finset.sum_subset ht (fun js hj hn => hz d js (hT js hj) hn)
  refine ⟨g,hg,?_⟩
  intro d n hn
  have hs : S d ⊆ signatureSet (p+n) N := by
    intro js hj
    obtain ⟨ha,hb⟩ := (mem_signatureSet _ _ _).mp hj
    refine (mem_signatureSet _ _ _).mpr ⟨ha,?_⟩
    intro j h
    have ht := hb j h
    dsimp [r] at ht
    omega
  exact Finset.sum_subset hs (fun js hj hm =>
    hz d js ((mem_signatureSet _ _ _).mp hj).1 hm)

theorem arbitrary_signature_sum (q s : k) (pre : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0) (fit : ∀ c ∈ pre, 1-c*s ≠ 0) :
    ∃ P : List ℕ → MvPowerSeries σ k,
      (∀ n ms, ms ∈ compositions (pre.length+n) idx.length →
        ι (P (parts ms)) =
          spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s))) ∧
      ∀ w : List ℕ → k, ∃ g : MvPowerSeries σ k, SignatureSum idx.length P w g ∧
        SeriesLimit σ k (fun n =>
          ∑ ms ∈ (compositions (pre.length+n) idx.length).toFinset,
            e (w (parts ms)) *
              spin (e q) (pre.map e ++ List.replicate n (e s)) ms (idx.map (coord s))) (ι g) := by
  obtain ⟨P,hP,ho⟩ := signature_lifts (F := F) q s pre idx hd hs2 fit
  refine ⟨P,hP,?_⟩
  intro w
  obtain ⟨g,hg,hcut⟩ := signature_sum idx.length pre.length P w ho
  let t := fun n => ∑ js ∈ signatureSet (pre.length+n) idx.length, C σ k (w js) * P js
  refine ⟨g,hg,t,g,idx.length*pre.length + idx.length.choose 2,?_,rfl,?_⟩
  · intro n
    unfold t signatureSet
    rw [map_sum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro ms hm
      rw [map_mul, hP n ms (List.mem_toFinset.mp hm)]
      rfl
    · intro ms hm ts ht he
      exact (parts_bijective _ _).2.1 (List.mem_toFinset.mp hm) (List.mem_toFinset.mp ht) he
  · intro d n hn
    simp only [t, map_sum, coeff_C_mul, hcut d n hn]

end
end LW
