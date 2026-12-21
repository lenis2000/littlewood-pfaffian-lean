module

public import Littlewood.RobbinsKernel
public import Mathlib.Order.Filter.Cofinite

@[expose] public section
/-!
Rational continuation by a cofinite set of parameters.
A function regular at v is represented by two polynomials with a
denominator nonzero there. We only evaluate at points where that
denominator is nonzero.
-/
namespace LW.Robbins
open Filter Polynomial
variable {F : Type} [Field F]

def RatAt (v : F) (f : F → F) : Prop :=
  ∃ p q : F[X], q.eval v ≠ 0 ∧ ∀ t, q.eval t ≠ 0 → f t = p.eval t / q.eval t

namespace RatAt
variable {v : F} {f g : F → F}

theorem const (v c : F) : RatAt v (fun _ => c) :=
  ⟨C c, 1, by simp, by simp⟩

theorem var (v : F) : RatAt v (fun t => t) :=
  ⟨X, 1, by simp, by simp⟩

theorem mul (hf : RatAt v f) (hg : RatAt v g) : RatAt v (fun t => f t * g t) := by
  obtain ⟨p,q,hq,ef⟩ := hf
  obtain ⟨r,s,hs,eg⟩ := hg
  refine ⟨p*r,q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, ?_⟩
  intro t ht
  rw [eval_mul] at ht
  dsimp only
  rw [ef t (left_ne_zero_of_mul ht), eg t (right_ne_zero_of_mul ht), eval_mul, eval_mul,
    div_mul_div_comm]

theorem add (hf : RatAt v f) (hg : RatAt v g) : RatAt v (fun t => f t + g t) := by
  obtain ⟨p,q,hq,ef⟩ := hf
  obtain ⟨r,s,hs,eg⟩ := hg
  refine ⟨p*s+q*r,q*s, by rw [eval_mul]; exact mul_ne_zero hq hs, ?_⟩
  intro t ht
  rw [eval_mul] at ht
  have h := left_ne_zero_of_mul ht
  have h' := right_ne_zero_of_mul ht
  dsimp only
  rw [ef t h, eg t h', div_add_div _ _ h h', eval_add, eval_mul, eval_mul, eval_mul]

theorem sub (hf : RatAt v f) (hg : RatAt v g) : RatAt v (fun t => f t - g t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const v (-1)).mul hg)

theorem div_const (hf : RatAt v f) (c : F) : RatAt v (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (const v _)

theorem inv (hf : RatAt v f) (hv : f v ≠ 0) : RatAt v (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hq,ef⟩ := hf
  have hp : p.eval v ≠ 0 := by
    intro h
    exact hv (by rw [ef v hq, h, zero_div])
  refine ⟨q*q,p*q, by rw [eval_mul]; exact mul_ne_zero hp hq, ?_⟩
  intro t ht
  rw [eval_mul] at ht
  have h := right_ne_zero_of_mul ht
  dsimp only
  rw [ef t h, eval_mul, eval_mul, mul_div_mul_right _ _ h, inv_div]

theorem div (hf : RatAt v f) (hg : RatAt v g) (hv : g v ≠ 0) :
    RatAt v (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hv)

end RatAt

private theorem ev_ne {p : F[X]} (h : p ≠ 0) : ∀ᶠ z in cofinite, p.eval z ≠ 0 := by
  rw [eventually_cofinite]
  exact (finite_setOfPred_isRoot h).subset fun z hz => not_not.mp hz

theorem w_cofinite : Tendsto (w : F → F) cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro z
  rw [eventually_map]
  let p : F[X] := X^2 + C z*X + 1
  have h : p ≠ 0 := by
    intro e
    have he := congrArg (eval 0) e
    simp [p] at he
  refine ((ev_ne h).and (eventually_cofinite_ne 0)).mono ?_
  rintro a ⟨hn,ha⟩ he
  apply hn
  unfold p
  rw [← he]
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one, w]
  field_simp
  ring

theorem ev_poch (n : ℕ) : ∀ᶠ a : F in cofinite, poch (a^2) (a^2) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p : F[X] := 1-X^2*(X^2)^n
    have h : p ≠ 0 := by
      intro e
      have he := congrArg (eval 0) e
      simp [p] at he
    refine (ih.and (ev_ne h)).mono ?_
    rintro a ⟨h₁,h₂⟩
    rw [poch_succ]
    exact mul_ne_zero h₁ (by simpa [p] using h₂)

private theorem ev_list {I J : Type} (xs : List I) (P : J → I → Prop)
    (h : ∀ x ∈ xs, ∀ᶠ z in cofinite, P z x) : ∀ᶠ z in cofinite, ∀ x ∈ xs, P z x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact h.1.and (ih h.2)

theorem aux_cofinite {ys : List F} (h : Alphabet ys) : ∀ᶠ a in cofinite, Aux a ys := by
  have h1 : ∀ᶠ a : F in cofinite, 1-a^2 ≠ 0 := by
    simpa [poch_succ] using (ev_poch (F := F) 1)
  have hf := ev_list ys (fun a x => a-x ≠ 0)
    (fun x _ => (eventually_cofinite_ne x).mono fun _ hn => sub_ne_zero.mpr hn)
  have hi := ev_list ys (fun a x => a-x⁻¹ ≠ 0)
    (fun x _ => (eventually_cofinite_ne x⁻¹).mono fun _ hn => sub_ne_zero.mpr hn)
  have hw : ∀ᶠ z : F in cofinite, Allowed z ys := by
    unfold Allowed
    apply ev_list
    intro x hx
    apply ev_list
    intro t ht
    refine ((eventually_cofinite_ne (-(x+t)/(x*t))).and (eventually_cofinite_ne (-(x+t)))).mono ?_
    rintro z ⟨h₁,h₂⟩ _
    constructor
    · intro e
      apply h₁
      rw [eq_div_iff (mul_ne_zero (h.nz x hx) (h.nz t ht)), ← mul_assoc]
      exact (neg_eq_iff_add_eq_zero.mpr e).symm
    · exact fun e => h₂ (neg_eq_iff_add_eq_zero.mpr e).symm
  exact ((eventually_cofinite_ne 0).and (h1.and (hf.and (hi.and
    ((ev_poch ys.length).and (w_cofinite.eventually hw)))))).mono
    fun _ ⟨n,o,f,i,p,w'⟩ => ⟨n,o,f,i,p,w'⟩

theorem continuation [Infinite F] {ys : List F} {v : F} {f g : F → F}
    (h : Alphabet ys) (hf : RatAt v f) (hg : RatAt v g)
    (e : ∀ a, Aux a ys → f (w a) = g (w a)) : f v = g v := by
  obtain ⟨p,q,hq,ef⟩ := hf
  obtain ⟨r,s,hs,eg⟩ := hg
  have hp : p*s-r*q = 0 := by
    by_contra hn
    obtain ⟨a,ha,h₁,h₂,h₃⟩ := ((aux_cofinite h).and (w_cofinite.eventually
      ((ev_ne hn).and ((ev_ne (show q ≠ 0 by intro h; simp [h] at hq)).and
       (ev_ne (show s ≠ 0 by intro h; simp [h] at hs)))))).exists
    have eq := e a ha
    rw [ef _ h₂, eg _ h₃, div_eq_div_iff h₂ h₃] at eq
    exact h₁ (by rw [eval_sub, eval_mul, eval_mul, eq, sub_self])
  rw [ef _ hq, eg _ hs, div_eq_div_iff hq hs]
  have he := congrArg (eval v) (sub_eq_zero.mp hp)
  simpa only [eval_mul] using he

end LW.Robbins
