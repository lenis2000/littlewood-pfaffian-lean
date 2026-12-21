module

public import Littlewood.FamilySpin
public import Littlewood.Analytic
public import Littlewood.CircleBound
import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section
/-! Jointly holomorphic representatives, one for each signature. -/
noncomputable section
namespace LW.Holo
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ}
abbrev Point (E : Type) (N : ℕ) := E × (Fin N → ℂ)

structure Params (E : Type) (N : ℕ) where
  q : Point E N → ℂ
  z : Point E N → ℂ
  δ : Point E N → ℂ
  ε : Point E N → ℂ
  s : Point E N → ℕ → ℂ

structure Good (P : Params E N) (U : Set (Point E N)) : Prop where
  op : IsOpen U
  hq : DifferentiableOn ℂ P.q U
  hz : DifferentiableOn ℂ P.z U
  hd : DifferentiableOn ℂ P.δ U
  he : DifferentiableOn ℂ P.ε U
  hs : ∀ i, DifferentiableOn ℂ (fun t => P.s t i) U
  hp : ∀ t ∈ U, poch (P.q t) (P.q t) N ≠ 0
  dom : ∀ t ∈ U, ∀ j, t.2 j ∈ contractDomain (P.s t)
  rate : ∀ t ∈ U, ∃ (p : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
    ∀ᶠ x in 𝓝 t, ∀ i ≥ p, ∀ j, ‖phi (P.s x i) (x.2 j)‖ ≤ r

def letters (t : Point E N) := (List.finRange N).map t.2
omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] theorem length_letters (t : Point E N) : (letters t).length = N := by simp [letters]

def cols (P : Params E N) (k : ℕ) (t : Point E N) :=
  boundaryCol (P.q t) (P.z t) (P.s t 0) (P.δ t) (P.ε t) ::
    ((List.range k).map (fun i => P.s t (i+1))).map (uniformCol (P.q t) (P.z t))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
@[simp] theorem length_cols (P : Params E N) (k : ℕ) (t : Point E N) :
    (cols P k t).length = k+1 := by simp [cols]

def value (P : Params E N) (k : ℕ) (ms : List ℕ) (t : Point E N) :=
  pathWeight (cols P k t) ms * spin (P.q t) ((cols P k t).map Prod.fst) ms (letters t)

def Indices (N k : ℕ) := (compositions (k+1) N).toFinset

abbrev Terms (E : Type) (N : ℕ) := ℕ → List ℕ → Point E N → ℂ
structure Extends (P : Params E N) (U : Set (Point E N)) (f : Terms E N) : Prop where
  hol : ∀ k ms, DifferentiableOn ℂ (f k ms) U
  eq : ∀ k, ∀ ms ∈ Indices N k, ∀ t ∈ U, Function.Injective t.2 →
    f k ms t = value P k ms t

variable {P : Params E N} {U : Set (Point E N)}

private def ringOn (U : Set (Point E N)) : Subring (Point E N → ℂ) where
  carrier := {f | DifferentiableOn ℂ f U}
  add_mem' := fun hf hg => DifferentiableOn.add hf hg
  zero_mem' := differentiableOn_const 0
  mul_mem' := fun hf hg => DifferentiableOn.mul hf hg
  one_mem' := differentiableOn_const 1
  neg_mem' := fun hf => DifferentiableOn.neg hf

theorem letter_diff (j : Fin N) : DifferentiableOn ℂ (fun t : Point E N => t.2 j) U :=
  ((differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) j).comp
    (differentiable_snd (E := E))).differentiableOn

private theorem spin_hol (h : Good P U) (k : ℕ) (ms : List ℕ) :
    ∃ f, DifferentiableOn ℂ f U ∧ ∀ t ∈ U, Function.Injective t.2 →
      f t = spin (P.q t) ((cols P k t).map Prod.fst) ms (letters t) := by
  let xs := (List.finRange N).map (fun j (t : Point E N) => t.2 j)
  let cs := (0 :: (List.range k).map Nat.succ).map (fun i t => P.s t i)
  have ex (t : Point E N) : Family.vals xs t = letters t := by simp [Family.vals, xs, letters]
  have ec (t : Point E N) : Family.vals cs t = (cols P k t).map Prod.fst := by
    simp [Family.vals, cs, cols, Function.comp_def, uniformCol, boundaryCol]
  have hx : ∀ x ∈ xs, x ∈ ringOn U := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact letter_diff j
  have hc : ∀ c ∈ cs, c ∈ ringOn U := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact h.hs i
  have fit : ∀ c ∈ cs, ∀ t ∈ U, Fits (c t) (Family.vals xs t) := by
    intro c hc t ht x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    rw [ex] at hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact (h.dom t ht j).1 i
  have hu : ∀ c ∈ cs, ∀ x ∈ xs, (fun t => (1 - c t * x t)⁻¹) ∈ ringOn U := by
    intro c hc x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ((differentiableOn_const _).sub ((h.hs i).mul (letter_diff j))).inv
      (fun t ht => (h.dom t ht j).1 i)
  obtain ⟨f,hf,e⟩ := Family.spin_rep (q := P.q) h.hq hx cs hc fit hu ms
  refine ⟨f,hf,fun t ht hi => ?_⟩
  simpa only [ec,ex] using e t ht (by rw [ex]; exact (List.nodup_finRange _).map hi)

private theorem poch_hol {a q : Point E N → ℂ} (ha : DifferentiableOn ℂ a U)
    (hq : DifferentiableOn ℂ q U) (m : ℕ) :
    DifferentiableOn ℂ (fun t => poch (a t) (q t) m) U := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [poch_succ]
    exact ih.mul ((differentiableOn_const _).sub (ha.mul (hq.pow _)))

private theorem uniform_hol (h : Good P U) (i m : ℕ) (hm : m ≤ N) :
    DifferentiableOn ℂ (fun t => H (P.q t) (P.z t) (P.s t i) m) U := by
  unfold H
  simp only [div_eq_mul_inv]
  apply DifferentiableOn.fun_sum
  intro r hr
  have h₁ := poch_hol (h.hs i).neg h.hq
  have h₂ := poch_hol h.hq h.hq
  have le := Finset.mem_range.mp hr
  exact (((h₁ r).mul (h₁ _)).mul (((h₂ r).mul (h₂ _)).inv (fun t ht =>
    mul_ne_zero (poch_ne_of_le _ _ (h.hp t ht) (by omega))
      (poch_ne_of_le _ _ (h.hp t ht) (by omega))))).mul (h.hz.neg.pow _)

private theorem d_hol (h : Good P U) (m : ℕ) :
    DifferentiableOn ℂ (fun t => d (P.q t) (P.z t) (P.s t 0) (P.δ t) (P.ε t) m) U := by
  have a := h.hq
  have b := h.hz
  have c := h.hs 0
  have one := differentiableOn_const (𝕜 := ℂ) (s := U) (1 : ℂ)
  induction m using Nat.twoStepInduction with
  | zero => simpa only [d_zero] using one
  | one => simp only [d_one]; exact (one.sub (b.mul c)).add h.hd
  | more n i j =>
    simp only [d_rec]
    exact (((one.sub b).mul (one.add (c.mul (a.pow _)))).mul j).add
      ((((b.sub (c.mul (a.pow _))).mul (one.sub ((b.mul c).mul (a.pow _)))).add
        (h.he.mul (a.pow _))).mul i)

private theorem tail_hol (h : Good P U) (is : List ℕ) (ms : List ℕ) (hm : ms.sum ≤ N) :
    DifferentiableOn ℂ (fun t => pathWeight
      ((is.map (fun i => P.s t (i+1))).map (uniformCol (P.q t) (P.z t))) ms) U := by
  induction is generalizing ms with
  | nil => cases ms <;> simp only [List.map_nil, pathWeight] <;> exact differentiableOn_const _
  | cons i is ih =>
    cases ms with
    | nil => exact differentiableOn_const _
    | cons m ms =>
      rw [List.sum_cons] at hm
      exact (uniform_hol h (i+1) m (by omega)).mul (ih ms (by omega))

private theorem weight_hol (h : Good P U) (k : ℕ) (ms : List ℕ) (hm : ms.sum ≤ N) :
    DifferentiableOn ℂ (fun t => pathWeight (cols P k t) ms) U := by
  cases ms with
  | nil => exact differentiableOn_const _
  | cons m ms =>
    rw [List.sum_cons] at hm
    simp only [cols, pathWeight, boundaryCol, div_eq_mul_inv]
    exact ((d_hol h m).mul ((poch_hol h.hq h.hq m).inv (fun t ht =>
      poch_ne_of_le _ _ (h.hp t ht) (by omega)))).mul (tail_hol h _ _ (by omega))

theorem hol_terms (h : Good P U) : ∃ f, Extends P U f := by
  have rep (k : ℕ) (ms : List ℕ) : ∃ f, DifferentiableOn ℂ f U ∧
      (ms ∈ Indices N k → ∀ t ∈ U, Function.Injective t.2 → f t = value P k ms t) := by
    by_cases hm : ms ∈ Indices N k
    · have e := ((mem_compositions _ _ _).mp (List.mem_toFinset.mp hm)).2
      obtain ⟨g,hg,eg⟩ := spin_hol h k ms
      exact ⟨_, (weight_hol h k ms e.le).mul hg, fun _ t ht hi =>
        congrArg (pathWeight (cols P k t) ms * ·) (eg t ht hi)⟩
    · exact ⟨_,differentiableOn_const 0,fun a => (hm a).elim⟩
  choose f hf ef using rep
  exact ⟨f,hf,ef⟩
end LW.Holo
