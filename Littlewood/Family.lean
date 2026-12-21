module

public import Littlewood.Regularity

@[expose] public section
/-! The moment reduction for a family of alphabets. A is any ring of
scalar functions on the parameter space, such as the holomorphic functions. -/
namespace LW.Family
open LW.Moments (M row step)
variable {T F : Type} [Field F] [DecidableEq F]

inductive Nice (A : Subring (T → F)) (q : T → F) : (T → Finset F → F) → Prop
  | const {a : T → F} (ha : a ∈ A) : Nice A q (fun t _ => a t)
  | card (c : ℕ → T → F) (hc : ∀ n, c n ∈ A) : Nice A q (fun t s => c s.card t)
  | moment (n : ℕ) : Nice A q (fun t => M (q t) n)
  | add {f g} : Nice A q f → Nice A q g → Nice A q (fun t s => f t s + g t s)
  | sub {f g} : Nice A q f → Nice A q g → Nice A q (fun t s => f t s - g t s)
  | mul {f g} : Nice A q f → Nice A q g → Nice A q (fun t s => f t s * g t s)

inductive Mark (A : Subring (T → F)) (q : T → F) : (T → Finset F → F → F) → Prop
  | lift {f} : Nice A q f → Mark A q (fun t s _ => f t s)
  | add {f g} : Mark A q f → Mark A q g → Mark A q (fun t s x => f t s x + g t s x)
  | sub {f g} : Mark A q f → Mark A q g → Mark A q (fun t s x => f t s x - g t s x)
  | shift {f} : Mark A q f → Mark A q (fun t s x => x * f t s x)
  | congr {f g} : Mark A q f → (∀ t s, ∀ x ∈ s, f t s x = g t s x) → Mark A q g

variable {A : Subring (T → F)} {q : T → F} {f g : T → Finset F → F → F}

theorem Mark.mul_lift {h : T → Finset F → F} (hf : Mark A q f) (hh : Nice A q h) :
    Mark A q (fun t s x => f t s x * h t s) := by
  induction hf with
  | lift a => exact .lift (a.mul hh)
  | add _ _ i j => exact (i.add j).congr (by intros; rw [add_mul])
  | sub _ _ i j => exact (i.sub j).congr (by intros; rw [sub_mul])
  | shift _ i => exact i.shift.congr (by intros; rw [mul_assoc])
  | congr _ e i => exact i.congr (fun t s x hx => by rw [e t s x hx])

theorem Mark.mul (hf : Mark A q f) (hg : Mark A q g) :
    Mark A q (fun t s x => f t s x * g t s x) := by
  induction hg with
  | lift a => exact hf.mul_lift a
  | add _ _ i j => exact (i.add j).congr (by intros; rw [mul_add])
  | sub _ _ i j => exact (i.sub j).congr (by intros; rw [mul_sub])
  | shift _ i => exact i.shift.congr (by intros; rw [mul_left_comm])
  | congr _ e i => exact i.congr (fun t s x hx => by rw [e t s x hx])

theorem eraseM (hq : q ∈ A) (n : ℕ) :
    Mark A q (fun t s x => M (q t) n (s.erase x)) := by
  induction n with
  | zero =>
    have hh : ∀ t, ∀ s : Finset F, M (q t) 0 s = ∑ i ∈ Finset.range s.card, q t^i :=
      fun t s => by simpa [M, row] using K_row_sum (q t) s
    -- M₀(erase x) is the geometric sum with one fewer term.
    -- This branch is supplied separately by a length-dependent constant.
    exact Mark.congr (Mark.lift (Nice.card (fun m => ∑ i ∈ Finset.range (m-1), q^i)
      (fun _ => A.sum_mem (fun i _ => A.pow_mem hq i))))
      (fun t s x hx => by simp only [hh, Finset.card_erase_of_mem hx, Finset.sum_apply, Pi.pow_apply])
  | succ n ih =>
    exact Mark.congr ((Mark.lift (.moment (n+1))).sub
      (((Mark.lift (.moment n)).sub ((Mark.lift (.const hq)).mul ih)).shift))
      (fun t s x hx => (step (q t) n s hx).symm)

theorem Nice.erase {a : T → Finset F → F} (ha : Nice A q a) (hq : q ∈ A) :
    Mark A q (fun t s x => a t (s.erase x)) := by
  induction ha with
  | const h => exact .lift (.const h)
  | card c hc =>
    exact Mark.congr (Mark.lift (Nice.card (fun n => c (n-1)) (fun _ => hc _)))
      (fun t s x hx => by simp only [Finset.card_erase_of_mem hx])
  | moment n => exact eraseM hq n
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j

theorem Mark.sum (hf : Mark A q f) (n : ℕ) :
    Nice A q (fun t s => ∑ x ∈ s, x^n * row (q t) s x * f t s x) := by
  induction hf generalizing n with
  | lift a => simpa only [M, Finset.sum_mul] using (Nice.moment n).mul a
  | add _ _ i j => simp only [mul_add, Finset.sum_add_distrib]; exact (i n).add (j n)
  | sub _ _ i j => simp only [mul_sub, Finset.sum_sub_distrib]; exact (i n).sub (j n)
  | shift _ i =>
    convert i (n+1) using 1
    funext t s
    apply Finset.sum_congr rfl
    intros
    ring
  | congr _ e i =>
    convert i n using 1
    funext t s
    exact Finset.sum_congr rfl fun x hx => by rw [e t s x hx]


def vals (xs : List (T → F)) (t : T) : List F := xs.map (fun x => x t)

theorem M_rep (hq : q ∈ A) (xs : List (T → F)) (ha : ∀ x ∈ xs, x ∈ A) (n : ℕ) :
    ∃ p ∈ A, ∀ t, (vals xs t).Nodup → p t = M (q t) n (vals xs t).toFinset := by
  induction xs generalizing n with
  | nil => exact ⟨0, A.zero_mem, by simp [vals, M]⟩
  | cons x xs ih =>
    have hx := ha x List.mem_cons_self
    have ht := ih (fun y hy => ha y (List.mem_cons_of_mem x hy))
    induction n with
    | zero =>
      refine ⟨∑ i ∈ Finset.range (x::xs).length, q^i, A.sum_mem (fun i _ => A.pow_mem hq i), ?_⟩
      intro t hd
      simp only [M, pow_zero, one_mul, row, K_row_sum, List.toFinset_card_of_nodup hd,
        Finset.sum_apply, Pi.pow_apply]
      simp [vals]
    | succ n hn =>
      obtain ⟨a,ha',ea⟩ := ht (n+1)
      obtain ⟨b,hb,eb⟩ := ht n
      obtain ⟨c,hc,ec⟩ := hn
      refine ⟨a+x*(c-q*b), A.add_mem ha' (A.mul_mem hx (A.sub_mem hc (A.mul_mem hq hb))), ?_⟩
      intro t hd
      have h := List.nodup_cons.mp (show (x t :: vals xs t).Nodup from hd)
      have hs : x t ∈ (vals (x :: xs) t).toFinset := by simp [vals]
      have er : (vals (x :: xs) t).toFinset.erase (x t) = (vals xs t).toFinset := by
        change (x t :: vals xs t).toFinset.erase _ = _
        rw [List.toFinset_cons, Finset.erase_insert (by simpa using h.1)]
      have e := step (q t) n _ hs
      rw [er] at e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, ea t h.2, eb t h.2, ec t hd]
      rw [e, sub_add_cancel]

theorem Nice.rep {f} (hf : Nice A q f) (hq : q ∈ A)
    (xs : List (T → F)) (ha : ∀ x ∈ xs, x ∈ A) :
    ∃ p ∈ A, ∀ t, (vals xs t).Nodup → p t = f t (vals xs t).toFinset := by
  induction hf with
  | const h => exact ⟨_, h, fun _ _ => rfl⟩
  | card c h =>
    refine ⟨_, h xs.length, fun t hd => ?_⟩
    simp only [List.toFinset_card_of_nodup hd]
    simp [vals]
  | moment n => exact M_rep hq xs ha n
  | add _ _ i j =>
    obtain ⟨a,ha,e⟩ := i
    obtain ⟨b,hb,f⟩ := j
    exact ⟨_, A.add_mem ha hb, fun t h => congrArg₂ (· + ·) (e t h) (f t h)⟩
  | sub _ _ i j =>
    obtain ⟨a,ha,e⟩ := i
    obtain ⟨b,hb,f⟩ := j
    exact ⟨_, A.sub_mem ha hb, fun t h => congrArg₂ (· - ·) (e t h) (f t h)⟩
  | mul _ _ i j =>
    obtain ⟨a,ha,e⟩ := i
    obtain ⟨b,hb,f⟩ := j
    exact ⟨_, A.mul_mem ha hb, fun t h => congrArg₂ (· * ·) (e t h) (f t h)⟩

end LW.Family
