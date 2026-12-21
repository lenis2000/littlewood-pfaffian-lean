module

public import Littlewood.UniformBoundColumns
public import Littlewood.UniformBoundTail

@[expose] public section
namespace LW
open Filter Topology
variable {F : Type} [NormedField F] {ι : Type*} {l : Filter ι} {I : Type} [Finite I]

namespace Family

theorem eventually_inj {u : ι → I → F} {u₀ : I → F}
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i))) (hinj : Function.Injective u₀) :
    ∀ᶠ t in l, Function.Injective (u t) := by
  have h : ∀ᶠ t in l, ∀ i j, u t i = u t j → i = j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    filter_upwards [((hu i).sub (hu j)).eventually_ne (sub_ne_zero.mpr (hinj.ne e))] with t h h'
    exact (h (sub_eq_zero.mpr h')).elim
  exact h.mono (fun _ h _ _ => h _ _)

theorem uniform_single {q z c : ι → F} {q₀ z₀ c₀ : F} {u : ι → I → F} {u₀ : I → F}
    (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 z₀)) (hc : Tendsto c l (𝓝 c₀))
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i))) (hs : ∀ i, 1-u₀ i*u₀ i ≠ 0)
    (fit : ∀ i, 1-c₀*u₀ i ≠ 0) (xs : List I) (hp : poch q₀ q₀ xs.length ≠ 0) :
    ∃ M : ℝ, ∀ᶠ t in l, colMass (q t) (uniformCol (q t) (z t) (c t)) (xs.map (u t)) ≤ M := by
  let T := fun t x => x = c t ∧ ∀ i, 1-x*u t i ≠ 0
  have h : ∀ᶠ t in l, ∀ i, 1-c t*u t i ≠ 0 := eventually_all.mpr (fun i =>
    (tendsto_const_nhds.sub (hc.mul (hu i))).eventually_ne (fit i))
  have hphi : ∀ i, UB l T (fun t x => phi x (u t i)) := by
    intro i
    have e : Tendsto (fun t => phi (c t) (u t i)) l (𝓝 (phi c₀ (u₀ i))) :=
      ((hu i).sub hc).div (tendsto_const_nhds.sub (hc.mul (hu i))) (fit i)
    exact (UB.lim e).changeFn (Eventually.of_forall (fun _ _ h => by rw [h.1]))
  obtain ⟨M,hM⟩ := uniform_bound hq hz hu hs T (fun _ _ h => h.2) hphi xs hp
  exact ⟨M,(hM.and h).mono (fun t h => h.1 (c t) ⟨rfl,h.2⟩)⟩

theorem range_bound {q z : ι → F} {q₀ z₀ : F} {u : ι → I → F} {u₀ : I → F}
    {s : ι → ℕ → F} {s₀ : ℕ → F}
    (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 z₀))
    (hs : ∀ i, Tendsto (fun t => s t i) l (𝓝 (s₀ i)))
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (u₀ i))) (hinj : Function.Injective u₀)
    (dom : ∀ j, u₀ j ∈ contractDomain s₀)
    (p : ℕ) (r a : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (har : a*r < 1)
    (decay : ∀ᶠ t in l, ∀ i ≥ p, ∀ j, ‖phi (s t i) (u t j)‖ ≤ r ∧ 1-s t i*u t j ≠ 0)
    (xs : List I) (hp : poch q₀ q₀ xs.length ≠ 0) (k d : ℕ) (hd : p ≤ k+d) :
    ∃ M : ℝ, ∀ᶠ t in l, ∀ n, weightedMass a (q t)
      (((List.range' k n).map (s t)).map (uniformCol (q t) (z t))) (xs.map (u t)) ≤ M := by
  have hself : ∀ j, 1-u₀ j*u₀ j ≠ 0 := fun j => contract_pair s₀ (dom j) (dom j)
  induction d generalizing k xs with
  | zero =>
    let T := fun t c => ∀ j, ‖phi c (u t j)‖ ≤ r ∧ 1-c*u t j ≠ 0
    let C := fun t (b : Column F) => ∃ c, T t c ∧ b = uniformCol (q t) (z t) c
    have h0 : ∀ t c, C t c → c.2 0 = 1 := by
      rintro t _ ⟨c,_,rfl⟩
      exact H_zero _ _ _
    have hc : ∀ t c, C t c → ∀ j, ‖phi c.1 (u t j)‖ ≤ r := by
      rintro t _ ⟨c,h,rfl⟩ j
      exact (h j).1
    have hb : ∀ ys : List I, ys.Sublist xs → Bound l C
        (fun t c => colMass (q t) c (ys.map (u t))) := by
      intro ys sub
      obtain ⟨M,hM⟩ := uniform_bound hq hz hu hself T (fun _ _ h j => (h j).2)
        (fun j => ⟨r, Eventually.of_forall (fun _ _ h => (h j).1)⟩) ys
        (poch_ne_of_le _ _ hp sub.length_le)
      refine ⟨M, ?_⟩
      filter_upwards [hM] with t h b e
      obtain ⟨c,hc,rfl⟩ := e
      exact h c hc
    obtain ⟨M,hM⟩ := tail l a r ha hr har q u xs C h0 hc hb (cross_bound hq hu hinj)
    refine ⟨M, ?_⟩
    filter_upwards [hM,decay] with t h e n
    apply h
    intro b hb'
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp hb'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hi
    exact ⟨_, e _ (by omega), rfl⟩
  | succ d ih =>
    obtain ⟨M,hM⟩ := prepend l a ha q u xs (fun t => uniformCol (q t) (z t) (s t k))
      (fun t n => ((List.range' (k+1) n).map (s t)).map (uniformCol (q t) (z t)))
      (fun ys sub => uniform_single hq hz (hs k) hu hself (fun i => (dom i).1 k) ys
        (poch_ne_of_le _ _ hp sub.length_le))
      (phi_lim (hs k) hu (fun i => (dom i).1 k)) (cross_bound hq hu hinj)
      (fun ys sub => ih ys (poch_ne_of_le _ _ hp sub.length_le) (k+1) (by omega))
    refine ⟨max 1 M, ?_⟩
    filter_upwards [hM] with t h n
    cases n with
    | zero => exact (empty _ _ _).trans (le_max_left _ _)
    | succ n =>
      rw [List.range'_succ, List.map_cons, List.map_cons]
      exact (h n).trans (le_max_right _ _)

end Family

/-- Locally uniform exponential moment of the absolute spin sum on separated
alphabets. The spins may be unbounded and only the tail must contract. -/
theorem weightedAbs_eventually {N : ℕ} (l : Filter ι) (q z δ ε : ι → F) (s : ι → ℕ → F)
    (u : ι → Fin N → F) (q₀ z₀ δ₀ ε₀ : F) (s₀ : ℕ → F) (u₀ : Fin N → F)
    (hq : Tendsto q l (𝓝 q₀)) (hz : Tendsto z l (𝓝 z₀)) (hd : Tendsto δ l (𝓝 δ₀))
    (he : Tendsto ε l (𝓝 ε₀)) (hs : ∀ i, Tendsto (fun t => s t i) l (𝓝 (s₀ i)))
    (hu : ∀ j, Tendsto (fun t => u t j) l (𝓝 (u₀ j))) (hinj : Function.Injective u₀)
    (hp : poch q₀ q₀ N ≠ 0) (dom : ∀ j, u₀ j ∈ contractDomain s₀)
    (p : ℕ) (r a : ℝ) (hr : 0 ≤ r) (ha : 1 < a) (har : a*r < 1)
    (decay : ∀ᶠ t in l, ∀ i ≥ p, ∀ j, ‖phi (s t i) (u t j)‖ ≤ r ∧ 1-s t i*u t j ≠ 0) :
    ∃ B : ℝ, ∀ᶠ t in l, ∀ k, weightedAbs a (q t)
      (boundaryCol (q t) (z t) (s t 0) (δ t) (ε t) ::
        ((List.range k).map (fun i => s t (i+1))).map (uniformCol (q t) (z t)))
      ((List.finRange N).map (u t)) ≤ B := by
  have pos := (zero_lt_one.trans ha).le
  have hp' : poch q₀ q₀ (List.finRange N).length ≠ 0 := by simpa
  obtain ⟨B,hB⟩ := Family.prepend l a pos q u (List.finRange N)
    (fun t => boundaryCol (q t) (z t) (s t 0) (δ t) (ε t))
    (fun t k => ((List.range' 1 k).map (s t)).map (uniformCol (q t) (z t)))
    (fun ys sub => Family.boundary_bound hq hz (hs 0) hd he hu (fun i => (dom i).1 0)
      ys (poch_ne_of_le _ _ hp' sub.length_le))
    (Family.phi_lim (hs 0) hu (fun i => (dom i).1 0)) (Family.cross_bound hq hu hinj)
    (fun ys sub => Family.range_bound hq hz hs hu hinj dom p r a hr pos har decay
      ys (poch_ne_of_le _ _ hp' sub.length_le) 1 p (by omega))
  refine ⟨B, ?_⟩
  filter_upwards [hB,Family.eventually_inj hu hinj,(Family.poch_lim hq N).eventually_ne hp]
    with t h inj e k
  have good : q t ≠ 1 ∨ (List.finRange N).map (u t) = [] := by
    by_cases hz : N = 0
    · right; simp [hz]
    left
    intro eq
    have bad := poch_ne_of_le _ _ e (show 1 ≤ N by omega)
    simp [eq,poch_succ] at bad
  rw [weightedAbs_eq _ _ _ _ good ((List.nodup_finRange _).map inj)]
  simpa only [List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.add_comm 1] using h k

end LW
