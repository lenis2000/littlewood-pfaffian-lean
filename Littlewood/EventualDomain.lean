module

public import Littlewood.AnalyticBound
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace LW.Holo
open Filter Topology

abbrev D (p : ℕ) := ℂ × ℂ × ℂ × ℂ × ℂ × (Fin p → ℂ)

def eventualSpin {p : ℕ} (t : D p) (i : ℕ) : ℂ :=
  if h : i < p then t.2.2.2.2.2 ⟨i,h⟩ else t.2.2.2.2.1

def eventualDomain (p N : ℕ) : Set (D p × (Fin N → ℂ)) :=
  {t | poch t.1.1 t.1.1 N ≠ 0 ∧ ∀ j, t.2 j ∈ contractDomain (eventualSpin t.1)}

variable {p N : ℕ}

theorem continuous_eventualSpin (p i : ℕ) : Continuous (fun t : D p => eventualSpin t i) := by
  by_cases h : i < p <;> simp only [eventualSpin, h, ↓reduceDIte] <;> fun_prop

theorem mem_contract_eventual (t : D p) (x : ℂ) :
    x ∈ contractDomain (eventualSpin t) ↔
    (∀ i : Fin p, 1-t.2.2.2.2.2 i*x ≠ 0) ∧
    1-t.2.2.2.2.1*x ≠ 0 ∧ ‖phi t.2.2.2.2.1 x‖ < 1 := by
  constructor
  · rintro ⟨fit,n,r,_,hr,h⟩
    exact ⟨fun i => by simpa [eventualSpin,i.isLt] using fit i.val,
      by simpa [eventualSpin] using fit p,
      by simpa [eventualSpin,not_lt.mpr (le_max_right n p)] using
        (h (max n p) (le_max_left _ _)).trans_lt hr⟩
  · rintro ⟨f,g,h⟩
    refine ⟨?_,p,_,norm_nonneg _,h,?_⟩
    · intro i
      by_cases hi : i < p
      · simpa [eventualSpin,hi] using f ⟨i,hi⟩
      · simpa [eventualSpin,hi] using g
    · intro i hi
      simp [eventualSpin, not_lt.mpr hi]

private theorem uniform_rate {X : Type} [TopologicalSpace X] (t : X) (f : Fin N → X → ℝ)
    (h : ∀ j, ContinuousAt (f j) t) (b : ∀ j, f j t < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ s in 𝓝 t, ∀ j, f j s ≤ r := by
  by_cases ne : (Finset.univ : Finset (Fin N)).Nonempty
  · obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun j => f j t) ne
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (show (0:ℝ) < 1 from zero_lt_one) (b i))
    exact ⟨r,(le_max_left _ _).trans hr.le,hr', eventually_all.mpr (fun j =>
      (h j).tendsto.eventually_le_const (((hi j (Finset.mem_univ _)).trans
        (le_max_right _ _)).trans_lt hr))⟩
  exact ⟨0,le_rfl,zero_lt_one, Eventually.of_forall (fun _ j => (ne ⟨j,Finset.mem_univ _⟩).elim)⟩

theorem eventualDomain_rate (t : D p × (Fin N → ℂ)) (ht : t ∈ eventualDomain p N) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ t' in 𝓝 t, ∀ i ≥ p, ∀ j,
      ‖phi (eventualSpin t'.1 i) (t'.2 j)‖ ≤ r ∧ 1-eventualSpin t'.1 i*t'.2 j ≠ 0 := by
  have h := fun j => ((mem_contract_eventual _ _).mp (ht.2 j)).2
  let c := fun s : D p × (Fin N → ℂ) => s.1.2.2.2.2.1
  have g (j : Fin N) : ContinuousAt (fun s : D p × (Fin N → ℂ) => 1-c s*s.2 j) t := by
    unfold c; fun_prop
  obtain ⟨r,hr,hr',e⟩ := uniform_rate t (fun j s => ‖phi (c s) (s.2 j)‖)
    (fun j => ContinuousAt.norm (ContinuousAt.div
      (f := fun s : D p × (Fin N → ℂ) => s.2 j-c s) (by unfold c; fun_prop)
      (g j) (h j).1)) (fun j => (h j).2)
  refine ⟨r,hr,hr',?_⟩
  filter_upwards [e,eventually_all.mpr (fun j => (g j).eventually_ne (h j).1)] with s b d i hi j
  rw [eventualSpin, dite_eq_right (not_lt.mpr hi)]
  exact ⟨b j,d j⟩

theorem isOpen_eventualDomain (p N : ℕ) : IsOpen (eventualDomain p N) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨r,_,hr,h⟩ := eventualDomain_rate _ ht
  have hq : ContinuousAt (fun s : D p × (Fin N → ℂ) => s.1.1) t := by fun_prop
  have f : ∀ᶠ s in 𝓝 t, ∀ j, ∀ i : Fin p, 1-s.1.2.2.2.2.2 i*s.2 j ≠ 0 := by
    refine eventually_all.mpr (fun j => eventually_all.mpr (fun i => ?_))
    apply ContinuousAt.eventually_ne (by fun_prop)
    exact ((mem_contract_eventual _ _).mp (ht.2 j)).1 i
  filter_upwards [h,f,(Family.poch_lim hq.tendsto N).eventually_ne ht.1] with s b g e
  refine ⟨e,fun j => (mem_contract_eventual _ _).mpr ⟨g j,?_⟩⟩
  have d := b p le_rfl j
  simp only [eventualSpin, lt_self_iff_false, ↓reduceDIte] at d
  exact ⟨d.2,d.1.trans_lt hr⟩

open Polynomial

private theorem almost_nonzero (f : ℂ → ℂ) (P : Polynomial ℂ)
    (e : ∀ z, P.eval z = f z) (h : f 0 ≠ 0) : ∀ᶠ z in cofinite, f z ≠ 0 := by
  have ne : P ≠ 0 := by
    intro eq
    exact h (by rw [← e,eq,eval_zero])
  apply mem_cofinite.mpr
  apply (finite_setOfPred_isRoot ne).subset
  intro z hz
  change P.eval z = 0; rw [e]
  exact not_not.mp hz

private theorem almost_poch (q : ℂ) (N : ℕ) :
    ∀ᶠ b : ℂ in cofinite, poch (b*q) (b*q) N ≠ 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have e : ∀ᶠ b : ℂ in cofinite, 1-b*q*(b*q)^n ≠ 0 :=
      almost_nonzero _ (1-X*C q*(X*C q)^n) (by intro z; simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C,eval_pow]) (by simp)
    filter_upwards [ih,e] with b h g
    rw [poch_succ]
    exact mul_ne_zero h g

private noncomputable def back (c y : ℂ) : ℂ := (y+c)/(1+c*y)

private theorem inverse_phi (c u : ℂ) (h : 1-c*u ≠ 0) (h' : ‖phi c u‖ < 1) :
    1+c*phi c u ≠ 0 ∧ back c (phi c u) = u := by
  have e : 1-c*c ≠ 0 := by
    apply phi_ne_square u c (by rw [mul_comm]; exact h)
    rw [show phi u c = - phi c u by
      unfold phi; rw [mul_comm u c, ← neg_div, neg_sub], norm_neg]
    exact h'
  have d : 1+c*phi c u = (1-c*c)/(1-c*u) := by
    unfold phi; field_simp; ring
  have g : 1+c*phi c u ≠ 0 := d ▸ div_ne_zero e h
  refine ⟨g,(div_eq_iff g).mpr ?_⟩
  rw [d, phi, ← mul_div_assoc, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
  ring

private theorem phi_inverse (c y : ℂ) (h : 1+c*y ≠ 0) (e : 1-c*c ≠ 0) :
    1-c*back c y ≠ 0 ∧ phi c (back c y) = y := by
  have d : 1-c*back c y = (1-c*c)/(1+c*y) := by
    unfold back; field_simp; ring
  have g : 1-c*back c y ≠ 0 := d ▸ div_ne_zero e h
  refine ⟨g,(div_eq_iff g).mpr ?_⟩
  rw [d, back, ← mul_div_assoc, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
  ring

private noncomputable def ray (q z δ ε c : ℂ) (s : Fin p → ℂ) (y : Fin N → ℂ) (b : ℂ) :
    D p × (Fin N → ℂ) :=
  ((b*q,b*z,b*δ,b*ε,b*c,fun i => b*s i), fun j => back (b*c) (y j))

private theorem almost_ray (q z δ ε c : ℂ) (s : Fin p → ℂ) (y : Fin N → ℂ)
    (hy : ∀ j, ‖y j‖ < 1) :
    ∀ᶠ b : ℂ in cofinite, ray q z δ ε c s y b ∈ eventualDomain p N ∧
      ∀ j, 1+b*c*y j ≠ 0 := by
  have d : ∀ᶠ b : ℂ in cofinite, ∀ j, 1+b*c*y j ≠ 0 :=
    eventually_all.mpr (fun j => almost_nonzero _ (1+X*C c*C (y j)) (by intro z; simp only [eval_add,eval_one,eval_mul,eval_X,eval_C]) (by simp))
  have e : ∀ᶠ b : ℂ in cofinite, 1-b*c*(b*c) ≠ 0 :=
    almost_nonzero _ (1-X*C c*(X*C c)) (by intro z; simp only [eval_sub,eval_one,eval_mul,eval_X,eval_C]) (by simp)
  have f : ∀ᶠ b : ℂ in cofinite, ∀ j, ∀ i, 1+b*c*y j-b*s i*(y j+b*c) ≠ 0 :=
    eventually_all.mpr (fun j => eventually_all.mpr (fun i =>
      almost_nonzero _ (1+X*C c*C (y j)-X*C (s i)*(C (y j)+X*C c)) (by intro z; simp only [eval_sub,eval_add,eval_one,eval_mul,eval_X,eval_C]) (by simp)))
  filter_upwards [d,e,f,almost_poch q N] with b hd he hf hp
  refine ⟨⟨hp,fun j => (mem_contract_eventual _ _).mpr ?_⟩,hd⟩
  obtain ⟨ne,inv⟩ := phi_inverse _ _ (hd j) he
  refine ⟨?_,ne,?_⟩
  · intro i
    change 1-b*s i*back (b*c) (y j) ≠ 0
    have eq : 1-b*s i*back (b*c) (y j) =
        (1+b*c*y j-b*s i*(y j+b*c))/(1+b*c*y j) := by
      rw [back, ← mul_div_assoc, eq_div_iff (hd j), sub_mul, one_mul, div_mul_cancel₀ _ (hd j)]
    rw [eq]
    exact div_ne_zero (hf j i) (hd j)
  · change ‖phi (b*c) (back (b*c) (y j))‖ < 1
    rw [inv]
    exact hy j

private theorem zero_slice (y : Fin N → ℂ) (hy : ∀ j, ‖y j‖ < 1) :
    ((0 : D p),y) ∈ eventualDomain p N := by
  constructor
  · change poch (0:ℂ) 0 N ≠ 0
    simp [poch]
  · intro j
    rw [mem_contract_eventual]
    simpa [phi] using hy j

private theorem connected_to_zero (t : D p × (Fin N → ℂ)) (ht : t ∈ eventualDomain p N) :
    ∃ S ⊆ eventualDomain p N, t ∈ S ∧ (0 : D p × (Fin N → ℂ)) ∈ S ∧ IsPreconnected S := by
  rcases t with ⟨⟨q,z,δ,ε,c,s⟩,x⟩
  let y := fun j => phi c (x j)
  have h := fun j => ((mem_contract_eventual _ _).mp (ht.2 j)).2
  have hy : ∀ j, ‖y j‖ < 1 := fun j => (h j).2
  have e : ∀ j, 1+c*y j ≠ 0 ∧ back c (y j) = x j :=
    fun j => inverse_phi _ _ (h j).1 (h j).2
  let f := ray q z δ ε c s y
  let U := {b : ℂ | f b ∈ eventualDomain p N ∧ ∀ j, 1+b*c*y j ≠ 0}
  have hU : Uᶜ.Finite := mem_cofinite.mp (almost_ray q z δ ε c s y hy)
  have pre : IsPreconnected U := by
    have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
    simpa using (hU.countable.isConnected_compl_of_one_lt_rank hdim).isPreconnected
  have hf : ContinuousOn f U := by
    apply ContinuousOn.prodMk
    · change ContinuousOn (fun b => (b*q,b*z,b*δ,b*ε,b*c,fun i => b*s i)) U
      fun_prop
    · apply continuousOn_pi.mpr
      intro j
      exact ContinuousOn.div (f := fun b : ℂ => y j+b*c) (g := fun b => 1+b*c*y j)
        (by fun_prop) (by fun_prop) (fun _ hb => hb.2 j)
  have f₀ : f 0 = ((0 : D p),y) := by
    simp [f,ray,back]; rfl
  have f₁ : f 1 = ((q,z,δ,ε,c,s),x) := by
    simp [f,ray,fun j => (e j).2]
  let V := Metric.closedBall (0 : ℂ) 1
  let g := fun b : ℂ => ((0 : D p),fun j => b*y j)
  have hg : ContinuousOn g V := by unfold g; fun_prop
  have left : ((0 : D p),y) ∈ f '' U :=
    ⟨0,⟨by rw [f₀]; exact zero_slice y hy, by simp⟩,f₀⟩
  have right : ((0 : D p),y) ∈ g '' V :=
    ⟨1,by simp [V,Metric.mem_closedBall],by simp [g]⟩
  refine ⟨f '' U ∪ g '' V, ?_, Or.inl ⟨1,⟨by rw [f₁]; exact ht,
    fun j => by simpa using (e j).1⟩,f₁⟩,
    Or.inr ⟨0,by simp [V,Metric.mem_closedBall],by simp [g]; rfl⟩,
    IsPreconnected.union _ left right (pre.image _ hf)
      (Metric.isPreconnected_closedBall.image _ hg)⟩
  rintro _ (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
  · exact hb.1
  · apply zero_slice
    intro j
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [V,Metric.mem_closedBall] using hb)).trans_lt (hy j)

theorem isConnected_eventualDomain (p N : ℕ) : IsConnected (eventualDomain p N) := by
  refine ⟨⟨0,zero_slice 0 (by simp)⟩, isPreconnected_of_forall_pair ?_⟩
  intro x hx y hy
  obtain ⟨S,sub,hx',h₀,hS⟩ := connected_to_zero x hx
  obtain ⟨T,sub',hy',h₀',hT⟩ := connected_to_zero y hy
  exact ⟨S ∪ T, Set.union_subset sub sub', Or.inl hx', Or.inr hy',
    IsPreconnected.union _ h₀ h₀' hS hT⟩

end LW.Holo
