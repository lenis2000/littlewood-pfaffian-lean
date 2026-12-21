module

public import Littlewood.Family

@[expose] public section
/-! Regular representatives for the spin functions of a varying alphabet. -/
namespace LW.Family
open LW.Moments (row)
variable {T F : Type} [Field F] [DecidableEq F]
  {A : Subring (T → F)} {q : T → F} {xs : List (T → F)} {U : Set T}

def On (A : Subring (T → F)) (q : T → F) (xs : List (T → F)) (U : Set T)
    (w : T → F → F) : Prop :=
  ∃ p, Mark A q p ∧ ∀ t ∈ U, ∀ s : Finset F, ∀ x ∈ vals xs t, p t s x = w t x

theorem On.const {a : T → F} (ha : a ∈ A) : On A q xs U (fun t _ => a t) :=
  ⟨_, .lift (.const ha), by intros; rfl⟩

theorem On.var : On A q xs U (fun _ x => x) :=
  ⟨_, (Mark.lift (Nice.const A.one_mem)).shift, by intros; simp⟩

theorem On.mul {v w : T → F → F} (hv : On A q xs U v) (hw : On A q xs U w) :
    On A q xs U (fun t x => v t x * w t x) := by
  obtain ⟨p,a,h⟩ := hv
  obtain ⟨r,b,k⟩ := hw
  exact ⟨_, a.mul b, fun t ht s x hx => by rw [h t ht s x hx, k t ht s x hx]⟩

theorem On.sub {v w : T → F → F} (hv : On A q xs U v) (hw : On A q xs U w) :
    On A q xs U (fun t x => v t x - w t x) := by
  obtain ⟨p,a,h⟩ := hv
  obtain ⟨r,b,k⟩ := hw
  exact ⟨_, a.sub b, fun t ht s x hx => by rw [h t ht s x hx, k t ht s x hx]⟩

theorem On.inv {c : T → F} (hc : c ∈ A) (ha : ∀ x ∈ xs, x ∈ A)
    (fit : ∀ t ∈ U, Fits (c t) (vals xs t))
    (hu : ∀ x ∈ xs, (fun t => (1 - c t * x t)⁻¹) ∈ A) :
    On A q xs U (fun t x => (1-c t*x)⁻¹) := by
  induction xs with
  | nil => exact ⟨_, .lift (.const A.one_mem), by simp [vals]⟩
  | cons a xs ih =>
    obtain ⟨p,h,e⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem a hx))
      (fun t ht => (fit t ht).sublist (List.sublist_cons_self (a t) _))
      (fun x hx => hu x (List.mem_cons_of_mem a hx))
    have v : Mark A q (fun _ _ x => x) :=
      (Mark.lift (Nice.const A.one_mem)).shift.congr (by intros; simp)
    have r := (Mark.lift (Nice.const (hu a List.mem_cons_self))).mul
      ((Mark.lift (Nice.const A.one_mem)).sub
        (((Mark.lift (Nice.const hc)).mul
          ((Mark.lift (Nice.const (ha a List.mem_cons_self))).sub v)).mul h))
    refine ⟨_, r, ?_⟩
    intro t ht s x hx
    change x ∈ a t :: vals xs t at hx
    rcases List.mem_cons.mp hx with rfl|hm
    · simp
    · have h₁ := fit t ht (a t) List.mem_cons_self
      have h₂ := fit t ht x (List.mem_cons_of_mem (a t) hm)
      rw [e t ht s x hm]
      simp only [Pi.one_apply]
      field_simp [h₁,h₂]
      ring

omit [DecidableEq F] in
def words (q : T → F) : List (T → F) → List ℕ → List (T → F → F)
  | c :: cs, m :: ms =>
    (words q cs ms).map (fun w t x => phi (c t) x * w t x) ++
    List.replicate m (fun t x => (1-q t)/(1-c t*x))
  | _, _ => []

omit [DecidableEq F] in
theorem words_apply (q : T → F) (cs : List (T → F)) (ms : List ℕ) (t : T) :
    (words q cs ms).map (fun w => w t) = factors (q t) (vals cs t) ms := by
  induction cs generalizing ms with
  | nil => simp [words, factors, vals]
  | cons c cs ih =>
    cases ms with
    | nil => simp [words, factors, vals]
    | cons m ms =>
      change _ = factors (q t) (c t :: vals cs t) (m::ms)
      rw [words, List.map_append, List.map_replicate, factors, ← ih]
      simp [Function.comp_def]

theorem on_words (hq : q ∈ A) (ha : ∀ x ∈ xs, x ∈ A) (cs : List (T → F))
    (hc : ∀ c ∈ cs, c ∈ A) (fit : ∀ c ∈ cs, ∀ t ∈ U, Fits (c t) (vals xs t))
    (hu : ∀ c ∈ cs, ∀ x ∈ xs, (fun t => (1 - c t * x t)⁻¹) ∈ A)
    (ms : List ℕ) (w : T → F → F) (hw : w ∈ words q cs ms) : On A q xs U w := by
  induction cs generalizing ms w with
  | nil => simp [words] at hw
  | cons c cs ih =>
    cases ms with
    | nil => simp [words] at hw
    | cons m ms =>
      have hinv : On A q xs U (fun t x => (1-c t*x)⁻¹) :=
        On.inv (hc c List.mem_cons_self) ha (fit c List.mem_cons_self) (hu c List.mem_cons_self)
      rw [words, List.mem_append] at hw
      rcases hw with hw|hw
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
        have hv' := ih (fun t ht => hc t (List.mem_cons_of_mem c ht))
          (fun t ht => fit t (List.mem_cons_of_mem c ht))
          (fun t ht => hu t (List.mem_cons_of_mem c ht)) ms v hv
        simp only [phi, div_eq_mul_inv]
        exact ((On.var.sub (.const (hc c List.mem_cons_self))).mul hinv).mul hv'
      · rw [(List.mem_replicate.mp hw).2]
        simp only [div_eq_mul_inv]
        exact (On.const (A.sub_mem A.one_mem hq)).mul hinv

theorem sym_nice (hq : q ∈ A) (ws : List (T → F → F)) (hw : ∀ w ∈ ws, On A q xs U w) :
    ∃ f, Nice A q f ∧ ∀ t ∈ U, ∀ ys : List F, ys.Nodup → ys ⊆ vals xs t →
      sym (q t) (ws.map (fun w => w t)) ys = f t ys.toFinset := by
  induction ws with
  | nil =>
    refine ⟨_, Nice.card (fun n => if n = 0 then 1 else 0)
      (fun n => by split; exact A.one_mem; exact A.zero_mem), ?_⟩
    intro t _ ys hd _
    simp only [List.toFinset_card_of_nodup hd]
    cases ys <;> simp [sym, Littlewood.unitS]
  | cons w ws ih =>
    obtain ⟨p,hp,e⟩ := hw w List.mem_cons_self
    obtain ⟨f,hf,ef⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem w hv))
    refine ⟨_, (hp.mul (hf.erase hq)).sum 0, ?_⟩
    intro t ht ys hd sub
    rw [List.map_cons, sym_cons _ _ _ ys hd]
    apply Finset.sum_congr rfl
    intro x hx
    have erase : (ys.erase x).toFinset = ys.toFinset.erase x := by
      ext y
      rw [List.mem_toFinset, hd.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
    rw [e t ht _ x (sub (List.mem_toFinset.mp hx)),
      ef t ht _ (hd.erase x) (List.erase_subset.trans sub), row, ← erase,
      List.prod_toFinset _ (hd.erase x)]
    ring

omit [DecidableEq F] in
theorem spin_rep (hq : q ∈ A) (ha : ∀ x ∈ xs, x ∈ A) (cs : List (T → F))
    (hc : ∀ c ∈ cs, c ∈ A) (fit : ∀ c ∈ cs, ∀ t ∈ U, Fits (c t) (vals xs t))
    (hu : ∀ c ∈ cs, ∀ x ∈ xs, (fun t => (1 - c t * x t)⁻¹) ∈ A) (ms : List ℕ) :
    ∃ p ∈ A, ∀ t ∈ U, (vals xs t).Nodup → p t = spin (q t) (vals cs t) ms (vals xs t) := by
  classical
  obtain ⟨f,hf,ef⟩ := sym_nice hq _ (on_words hq ha cs hc fit hu ms)
  obtain ⟨p,hp,ep⟩ := hf.rep hq xs ha
  refine ⟨p,hp,fun t ht hd => ?_⟩
  rw [ep t hd, ← ef t ht _ hd (List.Subset.refl _), words_apply, spin]

end LW.Family
