module

public import Littlewood.HoloTerms

@[expose] public section
/-! Complex lines which separate an arbitrary alphabet, uniformly on a small circle. -/
noncomputable section
namespace LW.Holo
open Filter Metric Topology

variable {E : Type} {N : ℕ}

def slope (i : Fin N) : ℂ := ↑(i.val+1)
def move (t : Point E N) (w : ℂ) : Point E N := (t.1, fun i => t.2 i + w * slope i)

@[simp] theorem move_zero (t : Point E N) : move t 0 = t := by simp [move]

theorem slope_inj : Function.Injective (@slope N) := by
  intro i j h
  apply Fin.ext
  have : i.val + 1 = j.val + 1 := by unfold slope at h; exact_mod_cast h
  omega

theorem eventually_inj (t : Point E N) :
    ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → Function.Injective (move t w).2 := by
  have pair : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i j, w ≠ 0 →
      (move t w).2 i = (move t w).2 j → i = j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases h : t.2 i = t.2 j
    · exact Eventually.of_forall fun w hw e => slope_inj (mul_left_cancel₀ hw
        (add_left_cancel (by simpa only [move,h] using e : t.2 j + w*slope i = t.2 j + w*slope j)))
    · have c : Continuous (fun w => (move t w).2 i - (move t w).2 j) := by
        unfold move
        dsimp
        fun_prop
      filter_upwards [c.continuousAt.eventually_ne
        (x := 0) (y := 0) (by simpa using sub_ne_zero.mpr h)] with w hw _ e
      exact (hw (sub_eq_zero.mpr e)).elim
  exact pair.mono (fun _ h hw i j => h i j hw)

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem move_diff (t : Point E N) : Differentiable ℂ (move t) :=
  (differentiable_const t.1).prodMk (differentiable_pi.mpr (fun _ =>
    (differentiable_const _).add (differentiable_id.mul (differentiable_const _))))

omit [NormedSpace ℂ E] in
theorem move_cont : Continuous (fun p : Point E N × ℂ => move p.1 p.2) := by
  unfold move
  fun_prop

theorem move_tendsto (t : Point E N) :
    Tendsto (move t) (𝓝[≠] (0 : ℂ)) (𝓝 t) := by
  simpa using ((move_diff t).continuous.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem move_inj (t : Point E N) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), Function.Injective (move t w).2 := by
  filter_upwards [(eventually_inj t).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w h hw
  exact h hw

omit [NormedSpace ℂ E] in
theorem nearby_inj {t : Point E N} (hi : Function.Injective t.2) :
    ∀ᶠ x in 𝓝 t, Function.Injective x.2 := by
  have pair : ∀ᶠ x in 𝓝 t, ∀ i j, x.2 i = x.2 j → i = j := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have c : Continuous (fun x : Point E N => x.2 i - x.2 j) := by fun_prop
    filter_upwards [c.continuousAt.eventually_ne (x := t) (y := 0)
      (sub_ne_zero.mpr (hi.ne h))] with _ hx e
    exact (hx (sub_eq_zero.mpr e)).elim
  exact pair.mono (fun _ h i j => h i j)

theorem disc {t : Point E N} {V : Set (Point E N)} (hv : V ∈ 𝓝 t) :
    ∃ r : ℝ, 0 < r ∧
      (∀ᶠ x in 𝓝 t, Set.MapsTo (move x) (closedBall 0 r) V) ∧
      ∀ w ∈ sphere (0 : ℂ) r, Function.Injective (move t w).2 := by
  have small : ∀ᶠ w in 𝓝 (0 : ℂ), move t w ∈ interior V :=
    ((move_diff t).continuous.tendsto 0).eventually
      (isOpen_interior.eventually_mem (by rw [move_zero]; exact mem_interior_iff_mem_nhds.mpr hv))
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (small.and (eventually_inj t))
  obtain ⟨u,v,ou,_,stu,stv,inc⟩ := generalized_tube_lemma
    (isCompact_singleton (x := t)) (isCompact_closedBall (0 : ℂ) r)
    ((show IsOpen (interior V) from isOpen_interior).preimage move_cont)
    (by rintro ⟨x,w⟩ ⟨rfl : x = t,hw⟩; exact (sub hw).1)
  refine ⟨r,hr,?_,fun w hw => (sub (sphere_subset_closedBall hw)).2
    (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hr))⟩
  filter_upwards [ou.eventually_mem (stu (Set.mem_singleton t))] with x hx w hw
  exact interior_subset (inc (show (x,w) ∈ u ×ˢ v from ⟨hx,stv hw⟩))

end LW.Holo
