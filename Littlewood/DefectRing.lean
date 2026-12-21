module

public import Littlewood.Defect

@[expose] public section
/-! Descent of the cleared spin polynomial from the fraction field into the
power series ring. Evaluation at sufficiently many constant spins suffices. -/
namespace LW
open Polynomial
noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
local notation "PS" => MvPowerSeries σ k
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)
local notation "cc" => MvPowerSeries.constantCoeff (σ := σ) (R := k)
local notation "j" => MvPowerSeries.C (σ := σ) (R := k)

private theorem descend_poly (p : Polynomial F) (S : Set k) (hS : S.Infinite)
    (h : ∀ a ∈ S, p.eval (e a) ∈ (ι).range) :
    ∃ P : Polynomial PS, P.map ι = p := by
  suffices ∀ n, ∀ q : Polynomial F, q.natDegree ≤ n → ∀ T : Set k, T.Infinite →
      (∀ a ∈ T, q.eval (e a) ∈ (ι).range) → ∃ Q : Polynomial PS, Q.map ι = q by
    exact this _ p le_rfl S hS h
  intro n
  induction n with
  | zero =>
    intro q hq T hT ht
    obtain ⟨a,ha⟩ := hT.nonempty
    obtain ⟨x,hx⟩ := ht a ha
    refine ⟨C x, ?_⟩
    rw [Polynomial.map_C, hx, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), eval_C]
  | succ n ih =>
    intro q hq T hT ht
    obtain ⟨a,ha⟩ := hT.nonempty
    obtain ⟨x,hx⟩ := ht a ha
    let u := q /ₘ (X - C (e a))
    have hu : u.natDegree ≤ n := by
      rw [show u = _ from rfl, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
      omega
    have eq : C (ι x) + (X-C (e a))*u = q := by
      rw [hx, ← modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div q (X - C (e a))
    have hr : ∀ b ∈ T \ {a}, u.eval (e b) ∈ (ι).range := by
      rintro b ⟨hb,hne⟩
      have hn : b ≠ a := hne
      have hv : e b - e a ≠ 0 := sub_ne_zero.mpr (fun h => hn ((e).injective h))
      have he := congrArg (eval (e b)) eq
      rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
      have hdiv : u.eval (e b) = ι (j ((b-a)⁻¹)) * (q.eval (e b) - ι x) := by
        change _ = e ((b-a)⁻¹) * _
        rw [map_inv₀,map_sub,← he,add_sub_cancel_left,inv_mul_cancel_left₀ hv]
      rw [hdiv]
      exact (ι).range.mul_mem ⟨_,rfl⟩ ((ι).range.sub_mem (ht b hb) ⟨_,rfl⟩)
    obtain ⟨v,hv⟩ := ih u hu _ (hT.sdiff (Set.finite_singleton a)) hr
    refine ⟨C x + (X-C (j a))*v, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C, hv]
    exact eq

variable [IsFractionRing (MvPowerSeries σ k) F] [Infinite F] [Infinite k]

theorem series_degrees (q z s : k) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ a ∈ cs, 1-a*s ≠ 0) :
    ∃ P : PS → PS → Polynomial PS,
      (∀ δ ε, (P δ ε).natDegree ≤ idx.length ∧
        (P δ ε - P 0 0).degree < (idx.length : WithBot ℕ)) ∧
      (∀ c δ ε : PS, 1-cc c*s ≠ 0 →
        SeriesLimit σ k (fun n => clearedCut (e q) (e z) (ι c) (ι δ) (ι ε)
          (tailCols (σ := σ) cs s n) (idx.map (coord s))) (ι ((P δ ε).eval c))) ∧
      ∀ c δ ε : PS, ι ((P δ ε).eval c) =
        Lhat (e q) (e z) (ι c) (ι δ) (ι ε) (idx.map (coord s)) := by
  obtain ⟨p,hp',hl,hr⟩ := infinite_degrees (F := F) q z s cs idx hd hs2 hp fit
  have h (δ ε : PS) : ∃ P : Polynomial PS, P.map ι = p δ ε := by
    apply descend_poly _ _ (Set.infinite_univ.sdiff (Set.finite_singleton s⁻¹))
    intro a ha
    have hn : 1-cc (j a)*s ≠ 0 := by
      simp only [MvPowerSeries.constantCoeff_C]
      intro he
      exact ha.2 (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp he).symm)
    obtain ⟨_,g,_,_,hg,_⟩ := hl (j a) δ ε hn
    exact ⟨g,hg⟩
  choose P hP using h
  have he (c δ ε : PS) : ι ((P δ ε).eval c) = (p δ ε).eval (ι c) := by
    rw [← hP, eval_map, eval₂_at_apply]
  refine ⟨P, ?_, fun c δ ε hc => by rw [he]; exact hl c δ ε hc,
    fun c δ ε => (he c δ ε).trans (hr c δ ε)⟩
  intro δ ε
  have inj := IsFractionRing.injective PS F
  rw [← natDegree_map_eq_of_injective inj, ← degree_map_eq_of_injective inj,
    Polynomial.map_sub, hP, hP]
  exact hp' δ ε

def origin (R : Type) [CommRing R] :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  (C.comp C).comp ((evalRingHom (0 : R)).comp (evalRingHom (0 : Polynomial R)))

def JointDegree {R : Type} [CommRing R] (N : ℕ) (Δ : Polynomial (Polynomial (Polynomial R))) : Prop :=
  Δ.degree ≤ (N : WithBot ℕ) ∧
    (Δ - Δ.map (origin R)).degree < (N : WithBot ℕ)

private theorem joint_zero (R : Type) [CommRing R] (N : ℕ) : JointDegree (R := R) N 0 := by
  unfold JointDegree
  have z (T : Type) [CommRing T] : ((0 : Polynomial T) - 0).degree < (N : WithBot ℕ) := by
    rw [sub_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  rw [Polynomial.map_zero, degree_zero]
  exact ⟨bot_le,z _⟩

omit [Infinite k] in
/-- The defect is represented simultaneously in all three boundary variables.
Taking the formal limit first identifies the defect polynomial as zero.
The preceding theorem gives the separate, nontrivial bounds on each side. -/
theorem joint_defect (q z s : k) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ a ∈ cs, 1-a*s ≠ 0) :
    ∃ Δ : Polynomial (Polynomial (Polynomial PS)),
      JointDegree idx.length Δ ∧
      ∀ c δ ε : PS, 1-cc c*s ≠ 0 →
        SeriesLimit σ k (fun n => clearedCut (e q) (e z) (ι c) (ι δ) (ι ε)
          (tailCols (σ := σ) cs s n) (idx.map (coord s)) -
          Lhat (e q) (e z) (ι c) (ι δ) (ι ε) (idx.map (coord s)))
          (ι (((Δ.eval (C (C c))).eval (C δ)).eval ε)) := by
  refine ⟨0, joint_zero _ _, ?_⟩
  intro c δ ε hc
  obtain ⟨t,g,r,ht,hg,h⟩ := infinite_cleared (F := F) q z s c δ ε cs idx hd hs2 hp hc fit
  simp only [eval_zero]
  refine ⟨fun n => t n - g, 0, r, ?_, rfl, ?_⟩
  · intro n
    rw [map_sub, ht, hg]
  · intro d n hn
    rw [map_sub, h d n hn, sub_self, map_zero]

end
end LW
