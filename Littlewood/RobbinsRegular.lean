module

public import Littlewood.RobbinsRows
public import Littlewood.RowLimit

@[expose] public section
/-!
Each finite sum is polynomial in w. Interpolation over the coefficient
field transports formal regularity of the spin specialization to all w.
-/
namespace LW.Robbins
open Filter Polynomial
variable {F : Type} [Field F]

private def PolyFn (f : F → F) := ∃ p : F[X], ∀ t, f t = p.eval t

private theorem poly_add {f g : F → F} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q, fun t => by rw [eval_add, ← hp, ← hq]⟩

private theorem poly_mul {f g : F → F} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun t => by rw [eval_mul, ← hp, ← hq]⟩

private theorem poly_const (c : F) : PolyFn (fun _ => c) :=
  ⟨C c, fun _ => eval_C.symm⟩

private theorem poly_cross (x y : F) : PolyFn (fun t => cross t x y) := by
  refine ⟨(C (1+x*y)+X*C y)*C (x-y)⁻¹, fun t => ?_⟩
  simp only [cross, div_eq_mul_inv, eval_mul, eval_add, eval_C, eval_X]

private theorem poly_pairs (xs : List F) : PolyFn (fun t => pairProd (cross t) xs) := by
  induction xs with
  | nil => exact poly_const _
  | cons x xs ih =>
    have h : PolyFn (fun t => (xs.map (cross t x)).prod) := by
      clear ih
      induction xs with
      | nil => exact poly_const _
      | cons y ys hy => exact poly_mul (poly_cross x y) hy
    exact poly_mul h ih

theorem rows_polynomial (k : ℕ) (ys : List F) :
    ∃ p : F[X], ∀ t, rows t k ys = p.eval t := by
  change PolyFn (fun t => rows t k ys)
  unfold rows
  generalize compositions _ _ = ls
  induction ls with
  | nil => exact poly_const _
  | cons m ms ih =>
    have hm : PolyFn (fun t => rowTerm t ys m) := by
      unfold rowTerm
      by_cases h : ∀ i ∈ m, i ≤ 1
      · simp only [ite_eq_left h, Rstar]
        generalize ys.permutations = zs
        induction zs with
        | nil => exact poly_const _
        | cons z zs hz => exact poly_add (poly_mul (poly_pairs z) (poly_const _)) hz
      · simp only [ite_eq_right h]
        exact poly_const _
    exact poly_add hm ih

variable {σ k : Type} [Field k] [Algebra (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

/-- Interpolate by splitting off a known value at one good parameter.
All divisions are by nonzero differences from the coefficient field. -/
private theorem eval_mem [Infinite k] (v : k) (p : F[X])
    (h : ∀ᶠ a : k in cofinite, p.eval (e (w a)) ∈ (ι).range) :
    p.eval (e v) ∈ (ι).range := by
  have hc (x : k) : e x ∈ (ι).range := ⟨MvPowerSeries.C (σ := σ) (R := k) x,rfl⟩
  suffices ∀ n, ∀ q : F[X], q.natDegree ≤ n →
      (∀ᶠ a : k in cofinite, q.eval (e (w a)) ∈ (ι).range) →
      q.eval (e v) ∈ (ι).range from this _ p le_rfl h
  intro n
  induction n with
  | zero =>
    intro q hq hv
    obtain ⟨a,ha⟩ := hv.exists
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)
    rw [he, eval_C] at ha ⊢
    exact ha
  | succ n ih =>
    intro q hq hv
    obtain ⟨a,ha⟩ := hv.exists
    let b := w a
    let r := q /ₘ (X-C (e b))
    have eq (t : k) : q.eval (e t) = q.eval (e b) + e (t-b)*r.eval (e t) := by
      have hm := congrArg (eval (e t)) (modByMonic_add_div q (X - C (e b)))
      rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_sub, eval_X,
          eval_C, ← map_sub] at hm
      exact hm.symm
    have hr : r.natDegree ≤ n := by
      rw [show r = _ from rfl, natDegree_divByMonic q (monic_X_sub_C _), natDegree_X_sub_C]
      omega
    rw [eq]
    refine (ι).range.add_mem ha ((ι).range.mul_mem (hc _) (ih r hr ?_))
    refine (hv.and (w_cofinite.eventually (eventually_cofinite_ne b))).mono ?_
    rintro c ⟨h₁,h₂⟩
    have hn := (map_ne_zero_iff e (e).injective).mpr (sub_ne_zero.mpr h₂)
    have hmem := (ι).range.mul_mem (hc ((w c-b)⁻¹)) ((ι).range.sub_mem h₁ ha)
    rw [eq, map_inv₀, add_sub_cancel_left, inv_mul_cancel_left₀ hn] at hmem
    exact hmem

variable [IsFractionRing (MvPowerSeries σ k) F] [Infinite F] [Infinite k]

theorem rows_mem (v : k) (idx : List σ) (hd : idx.Nodup) (m : ℕ) :
    rows (e v) m (vars (k := k) idx) ∈ (ι).range := by
  obtain ⟨p,hp⟩ := rows_polynomial m (vars (F := F) (k := k) idx)
  rw [hp]
  apply eval_mem
  refine ((eventually_cofinite_ne 0).and ((ev_poch 1).and (ev_poch idx.length))).mono ?_
  rintro a ⟨ha,ha2,ht⟩
  obtain ⟨f,_,_,he,_,_⟩ := rows_limit_w (F := F) a idx hd ha (by simpa [poch_succ] using ha2) ht
  rw [← hp]
  exact ⟨_, he m⟩

end LW.Robbins
