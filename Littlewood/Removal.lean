module

public import Littlewood.HoloBounds
public import Littlewood.Spec

@[expose] public section
/-! Identification with the displayed Pfaffian and uniqueness at its apparent poles. -/
noncomputable section
namespace LW.Holo
open Filter Topology

variable {E : Type} {N : ℕ} {P : Params E N} {U : Set (Point E N)}
  {f : Terms E N} {t : Point E N}

def regularSet (P : Params E N) (U : Set (Point E N)) :=
  {t ∈ U | Function.Injective t.2 ∧ ∀ i j, i ≠ j → P.q t * t.2 i * t.2 j ≠ 1}

def rhs (P : Params E N) (t : Point E N) :=
  Spec.fourPf (P.q t) (P.z t) (P.s t 0) (P.δ t) (P.ε t) (letters t)

private theorem pair_line (q x y a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), q * (x + w*a) * (y + w*b) ≠ 1 := by
  by_cases h : q*x*y = 1
  · have hq : q ≠ 0 := by intro eq; simp [eq] at h
    have aux : ∀ᶠ w in 𝓝[≠] (0 : ℂ), a*y + x*b + w*a*b ≠ 0 := by
      by_cases h' : a*y + x*b = 0
      · filter_upwards [self_mem_nhdsWithin] with w hw
        rw [h', zero_add]
        exact mul_ne_zero (mul_ne_zero hw ha) hb
      · have c : Continuous (fun w : ℂ => a*y + x*b + w*a*b) := by fun_prop
        exact (c.continuousAt.eventually_ne (x := 0) (y := 0) (by simpa using h')).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [aux,self_mem_nhdsWithin] with w hw hw' e
    apply mul_ne_zero (mul_ne_zero hq hw') hw
    calc
      _ = q*(x+w*a)*(y+w*b) - q*x*y := by ring
      _ = 0 := by rw [h,e,sub_self]
  · have c : Continuous (fun w : ℂ => q*(x+w*a)*(y+w*b)) := by fun_prop
    exact (c.continuousAt.eventually_ne (x := 0) (y := 1) (by simpa using h)).filter_mono
      nhdsWithin_le_nhds

def StationaryQ (P : Params E N) : Prop := ∀ t w, P.q (move t w) = P.q t

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem regular_approach (h : Good P U) (hq : StationaryQ P) (ht : t ∈ U) :
    Tendsto (move t) (𝓝[≠] (0 : ℂ)) (𝓝[regularSet P U] t) := by
  have hn (i : Fin N) : slope i ≠ 0 := by
    unfold slope
    exact_mod_cast Nat.succ_ne_zero i.val
  have pairs : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ i j, P.q t * (move t w).2 i * (move t w).2 j ≠ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      pair_line _ _ _ _ _ (hn i) (hn j)
  refine tendsto_nhdsWithin_iff.mpr ⟨move_tendsto t,?_⟩
  filter_upwards [(move_tendsto t).eventually (h.op.eventually_mem ht),move_inj t,pairs]
    with w hw hi hp
  refine ⟨hw,hi,fun i j _ => ?_⟩
  rw [hq t w]
  exact hp i j

theorem Extends.cut_expanded (hf : Extends P U f) (ht : t ∈ U)
    (hi : Function.Injective t.2) (k : ℕ) :
    cut f k t = Spec.signatures (P.q t) (cols P k t) (letters t) := by
  rw [hf.cut_eq k ht hi]
  exact (Spec.signatures_eq _ _ _ ((List.nodup_finRange _).map hi)).symm

theorem Extends.eq_rhs (hf : Extends P U f) (h : Good P U) {g : Point E N → ℂ}
    (hg : TendstoLocallyUniformlyOn (cut f) g atTop U) :
    Set.EqOn g (rhs P) (regularSet P U) := by
  rintro t ⟨ht,hi,pair⟩
  have dom : ∀ u ∈ letters t, u ∈ contractDomain (P.s t) := by
    intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    exact h.dom t ht j
  have reg : Regular (P.q t) (letters t) := by
    refine contract_regular _ _ _ ((List.nodup_finRange _).map hi) dom ?_
    intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact pair i j (fun e => ne (congrArg _ e))
  have fit (i : ℕ) : Fits (P.s t i) (letters t) := fun _ hu => (dom _ hu).1 i
  have decay : ∀ u ∈ letters t, ∃ (n : ℕ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
      ∀ i ≥ n, ‖phi (P.s t (i+1)) u‖ ≤ r := by
    intro u hu
    obtain ⟨n,r,hr,hr',bound⟩ := (dom _ hu).2
    exact ⟨n,r,hr,hr',fun i hi => bound (i+1) (Nat.le.step hi)⟩
  rw [rhs, Spec.fourPf_eq]
  exact tendsto_nhds_unique_of_eventuallyEq (hg.tendsto_at ht)
    (spin_geometric _ (P.z t) _ (P.δ t) (P.ε t) (fun i => P.s t (i+1)) _ reg
      (by rw [length_letters]; exact h.hp t ht) (fit 0) (fun i => fit (i+1)) decay)
    (Eventually.of_forall fun k => hf.cut_eq k ht hi)

/-- The regular points approach every parameter, so the limit on the right
is nonvacuous even at multiple simultaneous coincidences. -/
structure Removable (P : Params E N) (U : Set (Point E N)) (g : Point E N → ℂ) : Prop where
  hol : DifferentiableOn ℂ g U
  agrees : Set.EqOn g (rhs P) (regularSet P U)
  dense : ∀ t ∈ U, (𝓝[regularSet P U] t).NeBot
  limit : ∀ t ∈ U, Tendsto (rhs P) (𝓝[regularSet P U] t) (𝓝 (g t))

theorem Removable.unique {g g' : Point E N → ℂ} (a : Removable P U g)
    (b : Removable P U g') : Set.EqOn g g' U := by
  intro t ht
  let := a.dense t ht
  exact tendsto_nhds_unique (a.limit t ht) (b.limit t ht)

theorem removable (h : Good P U) (hq : StationaryQ P) {g : Point E N → ℂ}
    (hol : DifferentiableOn ℂ g U) (agree : Set.EqOn g (rhs P) (regularSet P U)) :
    Removable P U g := by
  refine ⟨hol,agree,fun _ ht => (regular_approach h hq ht).neBot,?_⟩
  intro t ht
  have lim := (hol.continuousOn.continuousAt (h.op.mem_nhds ht)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := regularSet P U))
  exact lim.congr' (eventually_mem_nhdsWithin.mono fun _ hx => agree hx)

theorem analytic_identity [FiniteDimensional ℂ E] (h : Good P U) (hq : StationaryQ P) :
    ∃ (f : Terms E N) (g : Point E N → ℂ) (M : Point E N → ℝ), Extends P U f ∧
      Removable P U g ∧ TendstoLocallyUniformlyOn (cut f) g atTop U ∧
      TendstoLocallyUniformlyOn (mass f) M atTop U := by
  obtain ⟨f,hf⟩ := hol_terms h
  obtain ⟨g,M,hol,hg,hM⟩ := hf.convergence h
  exact ⟨f,g,M,hf,removable h hq hol (hf.eq_rhs h hg),hg,hM⟩

end LW.Holo
