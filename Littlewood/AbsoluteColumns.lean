module

public import Littlewood.AbsoluteBound

@[expose] public section
namespace LW
open Littlewood (prod sumOver)
variable {F : Type} [NormedField F]

namespace Mass
def UB (T : F → Prop) (f : F → F) : Prop := ∃ M : ℝ, ∀ c, T c → ‖f c‖ ≤ M

namespace UB
variable {T : F → Prop} {f g : F → F}

theorem const (a : F) : UB T (fun _ => a) := ⟨‖a‖, fun _ _ => le_rfl⟩

theorem changeFn (h : UB T f) (e : ∀ c, T c → g c = f c) : UB T g := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M, fun c hc => by rw [e c hc]; exact hM c hc⟩

theorem add (a : UB T f) (b : UB T g) : UB T (fun c => f c + g c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  exact ⟨M+N, fun c hc => (norm_add_le _ _).trans (add_le_add (hM c hc) (hN c hc))⟩

theorem sub (a : UB T f) (b : UB T g) : UB T (fun c => f c - g c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  exact ⟨M+N, fun c hc => (norm_sub_le _ _).trans (add_le_add (hM c hc) (hN c hc))⟩

theorem mul (a : UB T f) (b : UB T g) : UB T (fun c => f c * g c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  refine ⟨M*N, fun c hc => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hM c hc) (hN c hc) (norm_nonneg _) ((norm_nonneg _).trans (hM c hc))

theorem factors (u : F) (hfit : ∀ c, T c → 1 - c*u ≠ 0)
    (hphi : ∀ c, T c → ‖phi c u‖ < 1) :
    UB T (fun c => (1-c*u)⁻¹) ∧ UB T (fun c => c*(1-c*u)⁻¹) := by
  have ph : UB T (fun c => phi c u) := ⟨1, fun c hc => (hphi c hc).le⟩
  have hu : ∀ c, T c → 1-u^2 ≠ 0 := by
    intro c hc h
    have e : u^2 = 1 := (sub_eq_zero.mp h).symm
    have eq : phi c u = u := by
      apply (div_eq_iff (hfit c hc)).mpr
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm u c, mul_assoc, ← pow_two, e, mul_one]
    have lt := hphi c hc
    rw [eq] at lt
    have bad := (mul_le_of_le_one_right (norm_nonneg u) lt.le).trans_lt lt
    rw [← norm_mul, ← pow_two, e, norm_one] at bad
    exact lt_irrefl _ bad
  constructor
  · apply (((const 1).sub ((const u).mul ph)).mul (const (1-u^2)⁻¹)).changeFn
    intro c hc
    have a := hu c hc
    have b := hfit c hc
    unfold phi
    field_simp [a, b]
    ring
  · apply (((const u).sub ph).mul (const (1-u^2)⁻¹)).changeFn
    intro c hc
    have a := hu c hc
    have b := hfit c hc
    unfold phi
    field_simp [a, b]
    ring

end UB

theorem normalized (q z : F) (T : F → Prop) (xs : List F)
    (fit : ∀ c, T c → Fits c xs) (hc : ∀ c, T c → ∀ u ∈ xs, ‖phi c u‖ < 1) :
    UB T (fun c => Hnorm q z c xs.length * prod (fun u => (1-c*u)⁻¹) xs) := by
  have fac (u : F) (hu : u ∈ xs) :=
    UB.factors (T := T) u (fun c h => fit c h u hu) (fun c h => hc c h u hu)
  suffices ∀ n : ℕ, ∀ ys : List F, ys.Sublist xs → ys.length = n →
      UB T (fun c => Hnorm q z c ys.length * prod (fun u => (1-c*u)⁻¹) ys) from
    this _ xs (.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys sub hs
    match ys with
    | [] => simpa [prod] using (UB.const (T := T) (1:F))
    | [u] =>
      obtain ⟨a,b⟩ := fac u (sub.subset (by simp))
      apply ((UB.const (1-z)).mul (a.add b)).changeFn
      intro c _
      simp only [List.length_singleton, Hnorm_one, prod]
      ring
    | u :: v :: ys =>
      obtain ⟨a,b⟩ := fac u (sub.subset (by simp))
      obtain ⟨d,e⟩ := fac v (sub.subset (by simp))
      have sub₁ := (List.sublist_cons_self u (v :: ys)).trans sub
      have sub₂ := (List.sublist_cons_self v ys).trans sub₁
      simp only [List.length_cons] at hs
      have f := ih (ys.length+1) (by omega) _ sub₁ rfl
      have g := ih ys.length (by omega) _ sub₂ rfl
      have t₁ := ((UB.const (1-z)).mul (a.add (b.mul (UB.const (q^(ys.length+1)))))).mul f
      have t₂ := ((UB.const (z*(1-q^(ys.length+1)))).mul
        ((a.mul d).sub ((b.mul e).mul (UB.const (q^ys.length))))).mul g
      apply (t₁.add t₂).changeFn
      intro c _
      simp only [List.length_cons, prod]
      rw [Hnorm_rec]
      ring

end Mass

/-- A uniform bound for all finite tails. In particular, no bound on
the column parameters themselves is necessary. -/
theorem absMass_uniform (q z : F) (xs : List F) (hp : poch q q xs.length ≠ 0)
    (pre : List (Column F)) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℝ, ∀ cs : List F, (∀ c ∈ cs, Fits c xs ∧ ∀ u ∈ xs, ‖phi c u‖ ≤ r) →
      absMass q (pre ++ cs.map (uniformCol q z)) xs ≤ B := by
  let T := fun c : F => Fits c xs ∧ ∀ u ∈ xs, ‖phi c u‖ ≤ r
  let C := fun a : Column F => ∃ c, T c ∧ a = uniformCol q z c
  have h0 : ∀ c, C c → c.2 0 = 1 := by
    rintro _ ⟨c,_,rfl⟩
    exact H_zero q z c
  have hc : ∀ c, C c → ∀ u ∈ xs, ‖phi c.1 u‖ ≤ r := by
    rintro _ ⟨c,h,rfl⟩
    exact h.2
  have hb : ∀ ys : List F, ys.Sublist xs → ∃ M : ℝ, ∀ c, C c → colMass q c ys ≤ M := by
    intro ys sub
    obtain ⟨M,h⟩ := Mass.normalized q z T ys (fun c t => t.1.sublist sub)
      (fun c t u hu => (t.2 u (sub.subset hu)).trans_lt hr1)
    refine ⟨M, ?_⟩
    rintro _ ⟨c,hc',rfl⟩
    have b := h c hc'
    dsimp only at b
    rw [Hnorm_eq_poch_mul_H _ _ _ _ (poch_ne_of_le q q hp sub.length_le)] at b
    exact b
  obtain ⟨B,h⟩ := absMass_prefix q xs C r hr hr1 h0 hc hb pre
  refine ⟨B, fun cs hcs => h _ ?_⟩
  intro a ha
  obtain ⟨c,t,rfl⟩ := List.mem_map.mp ha
  exact ⟨c,hcs c t,rfl⟩

/-- The absolute values are taken after summing the permutations within
each signature, before summing over multiplicities. -/
def spinAbs (q : F) (cs : List (Column F)) (xs : List F) : ℝ :=
  sumOver (fun ms => ‖pathWeight cs ms * spin q (cs.map Prod.fst) ms xs‖)
    (compositions cs.length xs.length)

theorem spinAbs_eq (q : F) (cs : List (Column F)) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) : spinAbs q cs xs = absMass q cs xs := by
  apply Mass.sumCongr
  intro ms hm
  have length := ((mem_compositions _ _ _).mp hm).1
  rw [pathF_eq_spin _ _ _ _ hq hd (by simpa only [List.length_map])]

/-- Uniform boundedness of the partial sums of absolute values, including
all cutoffs before the start of the contracting tail. -/
theorem spinAbs_bounded (q z l δ ε : F) (s : ℕ → F) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (hs : ∀ i, Fits (s i) xs) (N : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (decay : ∀ i ≥ N, ∀ u ∈ xs, ‖phi (s i) u‖ ≤ r) :
    ∃ B : ℝ, ∀ n : ℕ, spinAbs q (boundaryCol q z l δ ε ::
      ((List.range n).map s).map (uniformCol q z)) xs ≤ B := by
  let cols := fun n => boundaryCol q z l δ ε ::
    ((List.range n).map s).map (uniformCol q z)
  obtain ⟨B,hB⟩ := absMass_uniform q z xs hp (cols N) r hr hr1
  let M := ∑ i ∈ Finset.range N, absMass q (cols i) xs
  refine ⟨max M B, ?_⟩
  intro n
  rw [spinAbs_eq _ _ _ hq hd]
  rcases lt_or_ge n N with hn | hn
  · refine le_trans ?_ (le_max_left _ _)
    exact Finset.single_le_sum (f := fun i => absMass q (cols i) xs)
      (fun i _ => absMass_nonneg _ _ _) (Finset.mem_range.mpr hn)
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [List.range_add, List.map_append, List.map_append]
    apply hB
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact ⟨hs _,decay _ (Nat.le_add_right _ _)⟩

end LW
