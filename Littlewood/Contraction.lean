module

public import Littlewood.Identities
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section
/-! Finite remainders on a regular alphabet with vanishing column products. -/
namespace LW

open Filter Topology
open Littlewood (prod unitS sh twist twists shift)
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]

private theorem sh_tendsto_zero (k : F → F → F) (xs : List F)
    (f g : ℕ → List F → F) (a : List F → F)
    (hf : ∀ ys : List F, ys.Sublist xs → Tendsto (fun n => f n ys) atTop (𝓝 (a ys)))
    (hg : ∀ ys : List F, ys.Sublist xs → Tendsto (fun n => g n ys) atTop (𝓝 0)) :
    Tendsto (fun n => sh k (f n) (g n) xs) atTop (𝓝 0) := by
  induction xs generalizing f g a with
  | nil =>
    simpa only [sh, mul_zero] using (hf [] (.refl _)).mul (hg [] (.refl _))
  | cons x xs ih =>
    have left := ih (fun n => shift x (f n)) (fun n => twist (fun y => k y x) (g n))
      (shift x a) (fun ys sub => hf (x :: ys) (sub.cons_cons x))
      (fun ys sub => by
        simpa only [twist, mul_zero] using
          (hg ys (sub.cons x)).const_mul (prod (fun y => k y x) ys))
    have right := ih (fun n => twist (k x) (f n)) (fun n => shift x (g n))
      (twist (k x) a) (fun ys sub => (hf ys (sub.cons x)).const_mul (prod (k x) ys))
      (fun ys sub => hg (x :: ys) (sub.cons_cons x))
    simpa only [sh, add_zero] using left.add right

/-- The second factor tends to the shuffle unit and is exactly one on
the empty alphabet. Recover the first factor on each subalphabet by
subtracting the contribution in which the head enters the second block. -/
theorem sh_limit_cancel (k : F → F → F) (xs : List F)
    (f g : ℕ → List F → F) (a : List F → F) (hn : ∀ n, g n [] = 1)
    (hg : ∀ ys : List F, ys.Sublist xs → ys ≠ [] → Tendsto (fun n => g n ys) atTop (𝓝 0))
    (he : ∀ ys : List F, ys.Sublist xs →
      Tendsto (fun n => sh k (f n) (g n) ys) atTop (𝓝 (a ys))) :
    ∀ ys : List F, ys.Sublist xs → Tendsto (fun n => f n ys) atTop (𝓝 (a ys)) := by
  induction xs generalizing f g a with
  | nil =>
    intro ys sub
    rw [List.eq_nil_of_sublist_nil sub]
    simpa only [sh, hn, mul_one] using he [] (.refl _)
  | cons x xs ih =>
    have tail := ih f g a hn (fun ys sub => hg ys (sub.cons x))
      (fun ys sub => he ys (sub.cons x))
    have head : ∀ ys : List F, ys.Sublist xs →
        Tendsto (fun n => f n (x :: ys)) atTop (𝓝 (a (x :: ys))) := by
      apply ih (fun n => shift x (f n)) (fun n => twist (fun y => k y x) (g n)) (shift x a)
      · intro n
        simp [twist, prod, hn]
      · intro ys sub ne
        simpa only [twist, mul_zero] using
          (hg ys (sub.cons x) ne).const_mul (prod (fun y => k y x) ys)
      · intro ys sub
        have small := sh_tendsto_zero k ys (fun n => twist (k x) (f n))
          (fun n => shift x (g n)) (twist (k x) a)
          (fun zs h => (tail zs (h.trans sub)).const_mul (prod (k x) zs))
          (fun zs h => hg (x :: zs) ((h.trans sub).cons_cons x) (by simp))
        simpa only [sh, add_sub_cancel_right, sub_zero, shift] using
          (he (x :: ys) (sub.cons_cons x)).sub small
    intro ys sub
    cases sub with
    | cons _ h => exact tail _ h
    | cons_cons _ h => exact head _ h

omit [TopologicalSpace F] [IsTopologicalRing F] in
theorem twists_eval (cs : List F) (f : List F → F) (ys : List F) :
    twists phi cs f ys = prod (P cs) ys * f ys := by
  induction cs with
  | nil =>
    have h : prod (P ([] : List F)) ys = 1 := by
      induction ys <;> simp_all [P, prod]
    rw [twists, h, one_mul]
  | cons c cs ih =>
    rw [twists, twist, ih, ← mul_assoc]
    congr 1
    clear ih
    induction ys with
    | nil => simp [prod]
    | cons y ys hy =>
      rw [prod, prod, prod, mul_mul_mul_comm, hy]
      rfl

private theorem prod_limit (cs : ℕ → List F) (ys : List F)
    (h : ∀ u ∈ ys, Tendsto (fun n => P (cs n) u) atTop (𝓝 0)) :
    Tendsto (fun n => prod (P (cs n)) ys) atTop (𝓝 (unitS ys)) := by
  induction ys with
  | nil => exact tendsto_const_nhds
  | cons y ys ih =>
    simpa only [prod, unitS, zero_mul] using
      (h y (by simp)).mul (ih (fun u hu => h u (List.mem_cons_of_mem y hu)))

/-- Convergence of bounded sums from the forward remainder identity.
No inverse variables or absolute summability hypothesis is required. -/
theorem tendsto_paths [Infinite F] (q z l δ ε : F) (cs : ℕ → List F) (xs : List F)
    (reg : Regular q xs) (hp : poch q q xs.length ≠ 0) (hl : Fits l xs)
    (hcs : ∀ n, ∀ c ∈ cs n, Fits c xs)
    (decay : ∀ u ∈ xs, Tendsto (fun n => P (cs n) u) atTop (𝓝 0)) :
    Tendsto (fun n => paths q (boundaryCol q z l δ ε :: (cs n).map (uniformCol q z)) xs)
      atTop (𝓝 (L q z l δ ε xs)) := by
  refine sh_limit_cancel (K q) xs
    (fun n => paths q (boundaryCol q z l δ ε :: (cs n).map (uniformCol q z)))
    (fun n => twists phi (l :: cs n) (V q z)) (L q z l δ ε) ?_ ?_ ?_ xs (.refl _)
  · intro n
    simp [twists_eval, prod, V, pref, bordered, W]
  · intro ys sub ne
    have h := prod_limit cs ys (fun u hu => decay u (sub.subset hu))
    have h0 : unitS ys = (0 : F) := by cases ys <;> simp_all [unitS]
    simpa only [twists, twist, twists_eval, h0, zero_mul, mul_zero] using
      (h.mul_const (V q z ys)).const_mul (prod (phi l) ys)
  · intro ys sub
    have e : ∀ n, sh (K q) (paths q (boundaryCol q z l δ ε :: (cs n).map (uniformCol q z)))
        (twists phi (l :: cs n) (V q z)) ys = L q z l δ ε ys :=
      fun n => (remainder_paths q z l δ ε (cs n) ys (reg.sublist sub)
        (poch_ne_of_le q q hp sub.length_le) (hl.sublist sub)
        (fun c hc => (hcs n c hc).sublist sub)).symm
    simp only [e]
    exact tendsto_const_nhds

end LW
