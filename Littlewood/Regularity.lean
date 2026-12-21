module

public import Littlewood.Moments
public import Littlewood.Permutations

@[expose] public section
/-! Integrality of every spin summand. The subring can in particular be the
image of a multivariate formal series ring inside its fraction field. -/
namespace LW
namespace Moments
variable {F : Type} [Field F] [DecidableEq F] {A : Subring F} {q : F} {xs : List F}

def On (A : Subring F) (q : F) (xs : List F) (w : F → F) : Prop :=
  ∃ p, Mark A q p ∧ ∀ s : Finset F, ∀ x ∈ xs, p s x = w x

theorem On.const {a : F} (ha : a ∈ A) : On A q xs (fun _ => a) :=
  ⟨_, .lift (.const ha), by intros; rfl⟩

theorem On.var : On A q xs (fun x => x) :=
  ⟨_, (Mark.lift (Nice.const A.one_mem)).shift, by intros; simp⟩

theorem On.mul {v w : F → F} (hv : On A q xs v) (hw : On A q xs w) :
    On A q xs (fun x => v x * w x) := by
  obtain ⟨p,a,h⟩ := hv
  obtain ⟨r,b,k⟩ := hw
  exact ⟨_, a.mul b, fun s x hx => by rw [h s x hx, k s x hx]⟩

theorem On.sub {v w : F → F} (hv : On A q xs v) (hw : On A q xs w) :
    On A q xs (fun x => v x - w x) := by
  obtain ⟨p,a,h⟩ := hv
  obtain ⟨r,b,k⟩ := hw
  exact ⟨_, a.sub b, fun s x hx => by rw [h s x hx, k s x hx]⟩

/-- On a finite alphabet a unit denominator can be inverted by a polynomial
without dividing by any difference of letters. -/
theorem On.inv {c : F} (hc : c ∈ A) (ha : ∀ x ∈ xs, x ∈ A) (fit : Fits c xs)
    (hu : ∀ x ∈ xs, (1-c*x)⁻¹ ∈ A) : On A q xs (fun x => (1-c*x)⁻¹) := by
  induction xs with
  | nil => exact ⟨_, .lift (.const A.one_mem), by simp⟩
  | cons a xs ih =>
    obtain ⟨p,h,e⟩ := ih (fun x hx => ha x (List.mem_cons_of_mem a hx))
      (fit.sublist (List.sublist_cons_self a xs)) (fun x hx => hu x (List.mem_cons_of_mem a hx))
    have v : Mark A q (fun _ x => x) :=
      (Mark.lift (Nice.const A.one_mem)).shift.congr (by intros; simp)
    have t := (Mark.lift (Nice.const (hu a List.mem_cons_self))).mul
      ((Mark.lift (Nice.const A.one_mem)).sub
        (((Mark.lift (Nice.const hc)).mul
          ((Mark.lift (Nice.const (ha a List.mem_cons_self))).sub v)).mul h))
    refine ⟨_, t, ?_⟩
    intro s x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · simp
    · have h₁ := fit a List.mem_cons_self
      have h₂ := fit x (List.mem_cons_of_mem a hm)
      rw [e s x hm]
      simp only
      field_simp [h₁,h₂]
      ring

theorem on_factors (hq : q ∈ A) (ha : ∀ x ∈ xs, x ∈ A) (cs : List F)
    (hc : ∀ c ∈ cs, c ∈ A) (fit : ∀ c ∈ cs, Fits c xs)
    (hu : ∀ c ∈ cs, ∀ x ∈ xs, (1-c*x)⁻¹ ∈ A)
    (ms : List ℕ) (w : F → F) (hw : w ∈ factors q cs ms) : On A q xs w := by
  induction cs generalizing ms w with
  | nil => simp [factors] at hw
  | cons c cs ih =>
    cases ms with
    | nil => simp [factors] at hw
    | cons m ms =>
      have hinv : On A q xs (fun x => (1-c*x)⁻¹) :=
        On.inv (hc c List.mem_cons_self) ha (fit c List.mem_cons_self) (hu c List.mem_cons_self)
      rw [factors, List.mem_append] at hw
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

theorem sym_nice (hq : q ∈ A) (ws : List (F → F)) (hw : ∀ w ∈ ws, On A q xs w) :
    ∃ f, Nice A q f ∧ ∀ ys : List F, ys.Nodup → ys ⊆ xs → sym q ws ys = f ys.toFinset := by
  induction ws with
  | nil =>
    refine ⟨_, Nice.card (fun n => if n = 0 then 1 else 0)
      (fun n => by split; exact A.one_mem; exact A.zero_mem), ?_⟩
    intro ys hd _
    rw [List.toFinset_card_of_nodup hd]
    cases ys <;> simp [sym, Littlewood.unitS]
  | cons w ws ih =>
    obtain ⟨p,hp,e⟩ := hw w List.mem_cons_self
    obtain ⟨f,hf,ef⟩ := ih (fun v hv => hw v (List.mem_cons_of_mem w hv))
    refine ⟨_, (hp.mul (hf.erase hq)).sum 0, ?_⟩
    intro ys hd sub
    rw [sym_cons q w ws ys hd]
    apply Finset.sum_congr rfl
    intro x hx
    have erase : (ys.erase x).toFinset = ys.toFinset.erase x := by
      ext y
      rw [List.mem_toFinset, hd.mem_erase_iff, Finset.mem_erase, List.mem_toFinset]
    rw [e _ x (sub (List.mem_toFinset.mp hx)),
      ef _ (hd.erase x) (List.erase_subset.trans sub), row, ← erase,
      List.prod_toFinset _ (hd.erase x)]
    ring

end Moments

variable {F : Type} [Field F] {A : Subring F} {q : F} {xs : List F}

theorem spin_mem (hq : q ∈ A) (hd : xs.Nodup) (ha : ∀ x ∈ xs, x ∈ A)
    (cs : List F) (hc : ∀ c ∈ cs, c ∈ A) (fit : ∀ c ∈ cs, Fits c xs)
    (hu : ∀ c ∈ cs, ∀ x ∈ xs, (1-c*x)⁻¹ ∈ A) (ms : List ℕ) :
    spin q cs ms xs ∈ A := by
  classical
  obtain ⟨f,hf,e⟩ := Moments.sym_nice hq _ (Moments.on_factors hq ha cs hc fit hu ms)
  rw [spin, e xs hd (by exact List.Subset.refl _)]
  exact hf.mem hq _ (fun x hx => ha x (List.mem_toFinset.mp hx))

theorem spinSum_mem (hq : q ∈ A) (hd : xs.Nodup) (ha : ∀ x ∈ xs, x ∈ A)
    (cs : List (Column F)) (hc : ∀ c ∈ cs, c.1 ∈ A) (fit : ∀ c ∈ cs, Fits c.1 xs)
    (hu : ∀ c ∈ cs, ∀ x ∈ xs, (1-c.1*x)⁻¹ ∈ A) (hw : ∀ c ∈ cs, ∀ m, c.2 m ∈ A) :
    spinSum q cs xs ∈ A := by
  have weight : ∀ ms, pathWeight cs ms ∈ A := by
    clear hc fit hu
    induction cs with
    | nil => intro ms; cases ms; exact A.one_mem; exact A.zero_mem
    | cons c cs ih =>
      intro ms
      cases ms with
      | nil => exact A.zero_mem
      | cons m ms =>
        exact A.mul_mem (hw c List.mem_cons_self m)
          (ih (fun t ht => hw t (List.mem_cons_of_mem c ht)) ms)
  have h := spin_mem hq hd ha (cs.map Prod.fst)
    (by simpa using hc) (by simpa using fit) (by simpa using hu)
  unfold spinSum
  generalize compositions _ _ = ls
  induction ls with
  | nil => exact A.zero_mem
  | cons m ms ih => exact A.add_mem (A.mul_mem (weight m) (h m)) ih

end LW
