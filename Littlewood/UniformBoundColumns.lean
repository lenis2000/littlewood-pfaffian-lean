module

public import Littlewood.UniformBoundFamily
public import Littlewood.Analytic

@[expose] public section
namespace LW.Family
open Littlewood (prod)
open Filter Topology
variable {F : Type} [NormedField F] {I : Type} {ι : Type*} {l : Filter ι}

theorem norm_bound {f : ι → F} {a : F} (h : Tendsto f l (𝓝 a)) :
    ∃ b : ℝ, ∀ᶠ t in l, ‖f t‖ ≤ b :=
  ⟨‖a‖+1,(h.norm.eventually_lt_const (lt_add_one _)).mono (fun _ e => e.le)⟩

def UB (l : Filter ι) (T : ι → F → Prop) (f : ι → F → F) : Prop :=
  Bound l T (fun t c => ‖f t c‖)

namespace UB
variable {T : ι → F → Prop} {f g : ι → F → F}

theorem lim {h : ι → F} {a : F} (b : Tendsto h l (𝓝 a)) : UB l T (fun t _ => h t) := by
  obtain ⟨M,hM⟩ := norm_bound b
  exact ⟨M,hM.mono (fun _ e _ _ => e)⟩

theorem const (a : F) : UB l T (fun _ _ => a) := lim tendsto_const_nhds

theorem changeFn (h : UB l T f) (e : ∀ᶠ t in l, ∀ c, T t c → g t c = f t c) : UB l T g := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M, ?_⟩
  filter_upwards [hM,e] with t b d c h
  simp only [d c h]
  exact b c h

theorem add (a : UB l T f) (b : UB l T g) : UB l T (fun t c => f t c + g t c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  refine ⟨M+N, ?_⟩
  filter_upwards [hM,hN] with t m n c h
  exact (norm_add_le _ _).trans (add_le_add (m c h) (n c h))

theorem sub (a : UB l T f) (b : UB l T g) : UB l T (fun t c => f t c - g t c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  refine ⟨M+N, ?_⟩
  filter_upwards [hM,hN] with t m n c h
  exact (norm_sub_le _ _).trans (add_le_add (m c h) (n c h))

theorem mul (a : UB l T f) (b : UB l T g) : UB l T (fun t c => f t c * g t c) := by
  obtain ⟨M,hM⟩ := a
  obtain ⟨N,hN⟩ := b
  refine ⟨M*N, ?_⟩
  filter_upwards [hM,hN] with t m n c h
  rw [norm_mul]
  exact mul_le_mul (m c h) (n c h) (norm_nonneg _) ((norm_nonneg _).trans (m c h))

theorem factors {u : ι → F} {u₀ : F} (hu : Tendsto u l (𝓝 u₀)) (hs : 1-u₀*u₀ ≠ 0)
    (hfit : ∀ t c, T t c → 1-c*u t ≠ 0) (hphi : UB l T (fun t c => phi c (u t))) :
    UB l T (fun t c => (1-c*u t)⁻¹) ∧ UB l T (fun t c => c*(1-c*u t)⁻¹) := by
  have h := (tendsto_const_nhds (x := (1:F))).sub (hu.mul hu)
  have d := lim (T := T) (h.inv₀ hs)
  constructor
  · apply (((const 1).sub ((lim hu).mul hphi)).mul d).changeFn
    filter_upwards [h.eventually_ne hs] with t a c hc
    have b := hfit t c hc
    unfold phi
    conv_rhs => rw [← div_eq_mul_inv]
    apply (eq_div_iff a).2
    field_simp [a, b]
    ring
  · apply (((lim hu).sub hphi).mul d).changeFn
    filter_upwards [h.eventually_ne hs] with t a c hc
    have b := hfit t c hc
    unfold phi
    conv_rhs => rw [← div_eq_mul_inv]
    apply (eq_div_iff a).2
    field_simp [a, b]
    ring

end UB

theorem normalized {q z : ι → F} {q₀ z₀ : F} (hq : Tendsto q l (𝓝 q₀))
    (hz : Tendsto z l (𝓝 z₀)) (u : ι → I → F) (T : ι → F → Prop) (xs : List I)
    (fac : ∀ i, UB l T (fun t c => (1-c*u t i)⁻¹) ∧ UB l T (fun t c => c*(1-c*u t i)⁻¹)) :
    UB l T (fun t c => Hnorm (q t) (z t) c xs.length *
      prod (fun x => (1-c*x)⁻¹) (xs.map (u t))) := by
  suffices ∀ n : ℕ, ∀ ys : List I, ys.length = n →
      UB l T (fun t c => Hnorm (q t) (z t) c ys.length *
        prod (fun x => (1-c*x)⁻¹) (ys.map (u t))) from this _ xs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ys hs
    have hz' := UB.lim (T := T) ((tendsto_const_nhds (x := (1:F))).sub hz)
    match ys with
    | [] => simpa [prod] using (UB.const (l := l) (T := T) (1:F))
    | [i] =>
      obtain ⟨a,b⟩ := fac i
      apply (hz'.mul (a.add b)).changeFn
      refine Eventually.of_forall ?_
      intro t c _
      simp only [List.length_singleton, Hnorm_one, prod, List.map_cons, List.map_nil]
      ring
    | i :: j :: ys =>
      obtain ⟨a,b⟩ := fac i
      obtain ⟨d,e⟩ := fac j
      simp only [List.length_cons] at hs
      have f := ih (ys.length+1) (by omega) (j::ys) rfl
      have g := ih ys.length (by omega) ys rfl
      have hq' := hq.pow (ys.length+1)
      have t₁ := (hz'.mul (a.add (b.mul (UB.lim hq')))).mul f
      have t₂ := ((UB.lim (hz.mul ((tendsto_const_nhds (x := (1:F))).sub hq'))).mul
        ((a.mul d).sub ((b.mul e).mul (UB.lim (hq.pow ys.length))))).mul g
      apply (t₁.add t₂).changeFn
      refine Eventually.of_forall ?_
      intro t c _
      simp only [List.length_cons, List.map_cons, prod]
      rw [Hnorm_rec]
      ring

theorem prod_lim {u : ι → I → F} {u₀ : I → F} {h : ι → F → F} {h₀ : F → F}
    (xs : List I) (e : ∀ i, Tendsto (fun t => h t (u t i)) l (𝓝 (h₀ (u₀ i)))) :
    Tendsto (fun t => prod (h t) (xs.map (u t))) l (𝓝 (prod h₀ (xs.map u₀))) := by
  induction xs with
  | nil => exact tendsto_const_nhds
  | cons i xs ih => exact (e i).mul ih

theorem cross_bound {q : ι → F} {q₀ : F} {u : ι → I → F} {u₀ : I → F}
    (hq : Tendsto q l (𝓝 q₀)) (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i)))
    (hinj : Function.Injective u₀) (p : List I × List I) :
    ∃ M : ℝ, ∀ᶠ t in l, crossMass (q t) (mapped (u t) p) ≤ M := by
  apply norm_bound (a := prod (fun x => prod (K q₀ x) (p.1.map u₀)) (p.2.map u₀))
  apply prod_lim (u := u) (h := fun t x => prod (K (q t) x) (p.1.map (u t)))
  intro i
  apply prod_lim (u := u) (h := fun t => K (q t) (u t i))
  intro j
  by_cases h : i = j
  · subst j
    simp [K]; exact tendsto_const_nhds
  exact ((hu i).sub (hq.mul (hu j))).div ((hu i).sub (hu j)) (sub_ne_zero.mpr (hinj.ne h))

theorem poch_lim {q : ι → F} {q₀ : F} (hq : Tendsto q l (𝓝 q₀)) (m : ℕ) :
    Tendsto (fun t => poch (q t) (q t) m) l (𝓝 (poch q₀ q₀ m)) := by
  induction m with
  | zero => simp only [poch_zero]; exact tendsto_const_nhds
  | succ m ih =>
    simp only [poch_succ]
    exact ih.mul (tendsto_const_nhds.sub (hq.mul (hq.pow m)))

theorem d_lim {q z c δ ε : ι → F} {q₀ z₀ c₀ δ₀ ε₀ : F} (hq : Tendsto q l (𝓝 q₀))
    (hz : Tendsto z l (𝓝 z₀)) (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto δ l (𝓝 δ₀))
    (he : Tendsto ε l (𝓝 ε₀)) (m : ℕ) :
    Tendsto (fun t => d (q t) (z t) (c t) (δ t) (ε t) m) l (𝓝 (d q₀ z₀ c₀ δ₀ ε₀ m)) := by
  have h := tendsto_const_nhds (f := l) (x := (1:F))
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => exact tendsto_const_nhds
    | 1 => exact (h.sub (hz.mul hc)).add hd
    | n+2 =>
      exact (((h.sub hz).mul (h.add (hc.mul (hq.pow (n+1))))).mul (ih (n+1) (by omega))).add
        ((((hz.sub (hc.mul (hq.pow (n+1)))).mul (h.sub ((hz.mul hc).mul (hq.pow n)))).add
          (he.mul (hq.pow n))).mul (ih n (by omega)))

theorem phi_lim {c : ι → F} {c₀ : F} {u : ι → I → F} {u₀ : I → F}
    (hc : Tendsto c l (𝓝 c₀)) (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i)))
    (fit : ∀ i, 1-c₀*u₀ i ≠ 0) (xs : List I) :
    ∃ M : ℝ, ∀ᶠ t in l, ‖prod (phi (c t)) (xs.map (u t))‖ ≤ M := by
  exact norm_bound (prod_lim (u := u) (u₀ := u₀) (h := fun t => phi (c t)) (h₀ := phi c₀)
    xs (fun i => ((hu i).sub hc).div (tendsto_const_nhds.sub (hc.mul (hu i))) (fit i)))

theorem boundary_bound {q z c δ ε : ι → F} {q₀ z₀ c₀ δ₀ ε₀ : F} {u : ι → I → F} {u₀ : I → F}
    (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 z₀)) (hc : Tendsto c l (𝓝 c₀))
    (hd : Tendsto δ l (𝓝 δ₀)) (he : Tendsto ε l (𝓝 ε₀))
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i))) (fit : ∀ i, 1-c₀*u₀ i ≠ 0)
    (xs : List I) (hp : poch q₀ q₀ xs.length ≠ 0) :
    ∃ M : ℝ, ∀ᶠ t in l,
      colMass (q t) (boundaryCol (q t) (z t) (c t) (δ t) (ε t)) (xs.map (u t)) ≤ M := by
  have h := poch_lim hq xs.length
  have p := prod_lim (u := u) (u₀ := u₀) (h := fun t x => (1-c t*x)⁻¹)
    (h₀ := fun x => (1-c₀*x)⁻¹) xs
    (fun i => (tendsto_const_nhds.sub (hc.mul (hu i))).inv₀ (fit i))
  simp only [colMass, List.length_map, boundaryCol]
  exact norm_bound ((h.mul ((d_lim hq hz hc hd he xs.length).div h hp)).mul p)

theorem uniform_bound {q z : ι → F} {q₀ z₀ : F} {u : ι → I → F} {u₀ : I → F}
    (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 z₀))
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i))) (hs : ∀ i, 1-u₀ i*u₀ i ≠ 0)
    (T : ι → F → Prop) (fit : ∀ t c, T t c → ∀ i, 1-c*u t i ≠ 0)
    (hphi : ∀ i, UB l T (fun t c => phi c (u t i)))
    (xs : List I) (hp : poch q₀ q₀ xs.length ≠ 0) :
    Bound l T (fun t c => colMass (q t) (uniformCol (q t) (z t) c) (xs.map (u t))) := by
  obtain ⟨M,hM⟩ := normalized hq hz u T xs
    (fun i => UB.factors (hu i) (hs i) (fun t c h => fit t c h i) (hphi i))
  refine ⟨M, ?_⟩
  filter_upwards [hM,(poch_lim hq _).eventually_ne hp] with t b e c h
  have b' := b c h
  rw [Hnorm_eq_poch_mul_H _ _ _ _ e] at b'
  simpa only [colMass, uniformCol, List.length_map] using b'

end LW.Family
