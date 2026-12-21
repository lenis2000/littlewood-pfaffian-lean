import Littlewood.FormalOrder

/-! Multiplicities, decreasing words and compatibility of the cutoff maps. -/
namespace LW

def IsSignature (n : ℕ) (js : List ℕ) : Prop :=
  js.length = n ∧ js.Pairwise (· ≥ ·)

def Under (b : ℕ) (js : List ℕ) : Prop := ∀ j ∈ js, j < b

theorem parts_under (ms : List ℕ) : Under ms.length (parts ms) := by
  induction ms with
  | nil => simp [Under, parts]
  | cons m ms ih =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih i hi)
    · rw [(List.mem_replicate.mp h).2, List.length_cons]; omega

theorem parts_desc (ms : List ℕ) : (parts ms).Pairwise (· ≥ ·) := by
  induction ms with
  | nil => exact List.Pairwise.nil
  | cons m ms ih =>
    rw [parts, List.pairwise_append, List.pairwise_map, List.pairwise_replicate]
    refine ⟨ih.imp (fun h => Nat.succ_le_succ h), .inr le_rfl, ?_⟩
    intro a _ b hb
    rw [(List.mem_replicate.mp hb).2]
    exact Nat.zero_le _

theorem count_parts (ms : List ℕ) (j : ℕ) :
    (parts ms).count j = ms[j]?.getD 0 := by
  induction ms generalizing j with
  | nil => simp [parts]
  | cons m ms ih =>
    cases j with
    | zero => simp [parts, List.count_eq_zero_of_not_mem (show 0 ∉ (parts ms).map Nat.succ by simp),
                    List.count_replicate]
    | succ j =>
      rw [parts, List.count_append, List.count_replicate, List.getElem?_cons_succ, ← ih j]
      simp [List.count_map_of_injective _ _ Nat.succ_injective]

theorem parts_injective {ms ts : List ℕ} (hl : ms.length = ts.length)
    (h : parts ms = parts ts) : ms = ts := by
  apply List.ext_getElem hl
  intro j hm ht
  have e := congrArg (List.count j) h
  simpa only [count_parts, List.getElem?_eq_getElem hm, List.getElem?_eq_getElem ht,
    Option.getD_some] using e

private theorem peel (js : List ℕ) (hd : js.Pairwise (· ≥ ·)) :
    ∃ ts : List ℕ, ∃ m, js = ts.map Nat.succ ++ List.replicate m 0 := by
  induction js with
  | nil => exact ⟨[], 0, rfl⟩
  | cons j js ih =>
    obtain ⟨hs,hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨ts,m,rfl⟩ := ih hd
    cases j with
    | zero =>
      cases ts with
      | nil => exact ⟨[], m+1, by simp [List.replicate_succ]⟩
      | cons a ts => exact False.elim (Nat.not_succ_le_zero a (hs a.succ (by simp)))
    | succ j => exact ⟨j::ts, m, rfl⟩

theorem exists_parts (b : ℕ) (js : List ℕ) (hd : js.Pairwise (· ≥ ·)) (hb : Under b js) :
    ∃ ms, ms.length = b ∧ parts ms = js := by
  induction b generalizing js with
  | zero =>
    cases js with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons a js => exact False.elim (Nat.not_lt_zero a (hb a List.mem_cons_self))
  | succ b ih =>
    obtain ⟨ts,m,rfl⟩ := peel js hd
    have hd' : ts.Pairwise (· ≥ ·) :=
      (List.pairwise_map.mp (List.pairwise_append.mp hd).1).imp (fun h => Nat.le_of_succ_le_succ h)
    obtain ⟨ms,hm,he⟩ := ih ts hd' (fun j hj => Nat.lt_of_succ_lt_succ
      (hb j.succ (List.mem_append_left _ (List.mem_map_of_mem hj))))
    exact ⟨m::ms, by simp [hm], by rw [parts, he]⟩

theorem parts_bijective (b n : ℕ) :
    Set.BijOn parts {ms | ms ∈ compositions b n} {js | IsSignature n js ∧ Under b js} := by
  refine ⟨?_, ?_, ?_⟩
  · intro ms hm
    obtain ⟨hl,hs⟩ := (mem_compositions ms b n).mp hm
    exact ⟨⟨(parts_length ms).trans hs,parts_desc ms⟩, hl ▸ parts_under ms⟩
  · intro ms hm ts ht h
    exact parts_injective (((mem_compositions ms b n).mp hm).1.trans
      ((mem_compositions ts b n).mp ht).1.symm) h
  · rintro js ⟨⟨hl,hd⟩,hb⟩
    obtain ⟨ms,hm,rfl⟩ := exists_parts b js hd hb
    exact ⟨ms, (mem_compositions ms b n).mpr ⟨hm,(parts_length ms).symm.trans hl⟩, rfl⟩

theorem parts_pad (ms : List ℕ) (b : ℕ) :
    parts (ms ++ List.replicate b 0) = parts ms := by
  induction ms with
  | nil =>
    simp only [List.nil_append]
    induction b with
    | zero => rfl
    | succ b ih => simp only [List.replicate_succ, parts, ih, List.map_nil, List.replicate_zero, List.append_nil]
  | cons m ms ih => rw [List.cons_append, parts, ih, parts]

variable {F : Type} [Field F]

theorem spin_pad (q : F) (cs more : List F) (ms : List ℕ) (hl : ms.length = cs.length) :
    spin q (cs ++ more) (ms ++ List.replicate more.length 0) = spin q cs ms := by
  unfold spin
  apply congrArg (sym q)
  induction cs generalizing ms with
  | nil =>
    have : ms = [] := List.length_eq_zero_iff.mp hl
    subst ms
    simp only [List.nil_append]
    induction more with
    | nil => rfl
    | cons a more ih => simp only [List.length_cons, List.replicate_succ, factors, ih, List.map_nil, List.replicate_zero, List.append_nil]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms => rw [List.cons_append, List.cons_append, factors, ih ms (Nat.succ.inj hl), factors]

theorem weight_pad (cs more : List (Column F)) (ms : List ℕ) (hl : ms.length = cs.length)
    (h : ∀ c ∈ more, c.2 0 = 1) :
    pathWeight (cs ++ more) (ms ++ List.replicate more.length 0) = pathWeight cs ms := by
  induction cs generalizing ms with
  | nil =>
    have : ms = [] := List.length_eq_zero_iff.mp hl
    subst ms
    simp only [List.nil_append]
    induction more with
    | nil => rfl
    | cons a more ih =>
      rw [List.length_cons, List.replicate_succ, pathWeight.eq_2, h a List.mem_cons_self,
        one_mul, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      rw [List.cons_append, List.cons_append, pathWeight, ih ms (Nat.succ.inj hl), pathWeight]

end LW
