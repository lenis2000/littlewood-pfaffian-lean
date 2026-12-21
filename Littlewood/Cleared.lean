module

public import Littlewood.Paper
public import Littlewood.Order
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
/-! A fixed common denominator for the remainder of a constant tail. -/
namespace LW
open Littlewood (prod sh twists unitS splits sumOver)
open MvPowerSeries

def Clears (σ k : Type) [Field k] {F : Type} [Field F]
    [Algebra (MvPowerSeries σ k) F] (f : ℕ → F) : Prop :=
  ∃ D : MvPowerSeries σ k, D ≠ 0 ∧ ∀ n : ℕ, ∃ t : MvPowerSeries σ k,
    algebraMap (MvPowerSeries σ k) F t = algebraMap (MvPowerSeries σ k) F D * f n ∧ ↑n ≤ t.order

variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]

theorem clear_zero : Clears σ k (fun _ => (0 : F)) := by
  refine ⟨1, one_ne_zero, fun n => ⟨0, ?_, ?_⟩⟩
  · simp
  · rw [order_zero]; exact le_top

private theorem clear_add {f g : ℕ → F} (hf : Clears σ k f) (hg : Clears σ k g) :
    Clears σ k (fun n => f n + g n) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨a*b, mul_ne_zero ha hb, fun n => ?_⟩
  obtain ⟨x, hx, ox⟩ := hf n
  obtain ⟨y, hy, oy⟩ := hg n
  refine ⟨b*x + a*y, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, hx, hy, map_mul]
    ring
  · apply le_trans _ min_order_le_add
    rw [order_mul, order_mul]
    exact le_min (ox.trans (le_add_of_nonneg_left zero_le))
      (oy.trans (le_add_of_nonneg_left zero_le))

theorem clear_sum_sub {I : Type} (f : ℕ → I → F) (g : I → F) (ps : List I)
    (h : ∀ p ∈ ps, Clears σ k (fun n => f n p - g p)) :
    Clears σ k (fun n => sumOver (f n) ps - sumOver g ps) := by
  induction ps with
  | nil => simp only [sumOver, sub_self]; exact clear_zero
  | cons p ps ih =>
    simp only [sumOver, add_sub_add_comm]
    exact clear_add (h p List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem p hi)))

variable [IsFractionRing (MvPowerSeries σ k) F]

theorem clear_power (a : F) (y : MvPowerSeries σ k) (hy : 1 ≤ y.order) :
    Clears σ k (fun n => a * algebraMap (MvPowerSeries σ k) F y ^ n) := by
  obtain ⟨b, d, hd, he⟩ := IsFractionRing.div_surjective (A := MvPowerSeries σ k) a
  have hn : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hm := (map_ne_zero_iff (algebraMap (MvPowerSeries σ k) F)
    (IsFractionRing.injective _ _)).mpr hn
  refine ⟨d, hn, fun n => ⟨b * y^n, ?_, ?_⟩⟩
  · rw [map_mul, map_pow, ← he, ← mul_assoc, mul_div_cancel₀ _ hm]
  · rw [order_mul]
    apply le_trans _ (le_add_of_nonneg_left zero_le)
    induction n with
    | zero => rw [Nat.cast_zero]; exact zero_le
    | succ n ih => rw [pow_succ, order_mul, Nat.cast_succ]; exact add_le_add ih hy

omit [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F] in
private theorem P_append (cs : List F) (s u : F) (n : ℕ) :
    P (cs ++ List.replicate n s) u = P cs u * phi s u ^ n := by
  simp [P, prod_eq]

omit [IsFractionRing (MvPowerSeries σ k) F] in
private theorem tail_power (cs : List F) (s : F) (ys : List F)
    (hy : ∀ u ∈ ys, ∃ y : MvPowerSeries σ k,
      algebraMap (MvPowerSeries σ k) F y = phi s u ∧ 1 ≤ y.order) :
    ∃ y : MvPowerSeries σ k, (ys ≠ [] → 1 ≤ y.order) ∧
      ∀ n : ℕ, prod (P (cs ++ List.replicate n s)) ys =
        prod (P cs) ys * algebraMap (MvPowerSeries σ k) F y ^ n := by
  induction ys with
  | nil => exact ⟨1, by simp, by simp [prod]⟩
  | cons u ys ih =>
    obtain ⟨y, he, ho⟩ := hy u List.mem_cons_self
    obtain ⟨t, _, ht⟩ := ih (fun v hv => hy v (List.mem_cons_of_mem u hv))
    refine ⟨y*t, fun _ => ?_, fun n => ?_⟩
    · rw [order_mul]; exact ho.trans (le_add_of_nonneg_right zero_le)
    · rw [prod, prod, ht, P_append, map_mul, he, mul_pow]
      ring

private theorem second_subset {I : Type} (xs : List I) (p : List I × List I)
    (hp : p ∈ splits xs) : ∀ u ∈ p.2, u ∈ xs := by
  induction xs generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons x xs ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact fun y hy => List.mem_cons_of_mem _ (ih p hp y hy)
    · intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (ih p hp y))

private theorem clear_shuffle (q s : F) (cs xs : List F) (f g : List F → F) (hg : g [] = 1)
    (hy : ∀ u ∈ xs, ∃ y : MvPowerSeries σ k,
      algebraMap (MvPowerSeries σ k) F y = phi s u ∧ 1 ≤ y.order) :
    Clears σ k (fun n => sh (K q) f (twists phi (cs ++ List.replicate n s) g) xs - f xs) := by
  have eq : f xs = sh (K q) f unitS xs := by rw [Littlewood.sh_one]
  simp only [eq, Littlewood.sh_subsets]
  apply clear_sum_sub
  intro p hp
  obtain ⟨t, ho, ht⟩ := tail_power cs s p.2 (fun u hu => hy u (second_subset xs p hp u hu))
  simp only [twists_eval]
  by_cases hem : p.2 = []
  · simp only [hem, prod, unitS, hg, one_mul, sub_self]
    exact clear_zero
  · have hz : (unitS p.2 : F) = 0 := by cases h : p.2 <;> simp_all [unitS]
    simp only [ht, hz, zero_mul, mul_zero, sub_zero]
    convert clear_power (f p.1 * (prod (P cs) p.2 * g p.2 *
      prod (fun i => prod (K q i) p.1) p.2)) t (ho hem) using 1
    funext n
    ring

variable [Infinite F]

theorem cleared (q z l δ ε s : F) (cs xs : List F)
    (good : Good q xs) (hp : poch q q xs.length ≠ 0) (hl : Fits l xs)
    (hcs : ∀ c ∈ cs, Fits c xs) (hs : Fits s xs)
    (hy : ∀ u ∈ xs, ∃ y : MvPowerSeries σ k,
      algebraMap (MvPowerSeries σ k) F y = phi s u ∧ 1 ≤ y.order) :
    ∃ D : MvPowerSeries σ k, D ≠ 0 ∧ ∀ n : ℕ, ∃ t : MvPowerSeries σ k,
      algebraMap (MvPowerSeries σ k) F t = algebraMap (MvPowerSeries σ k) F D *
        (spinSum q (boundaryCol q z l δ ε ::
          (cs ++ List.replicate n s).map (uniformCol q z)) xs - L q z l δ ε xs) ∧
      ↑n ≤ t.order := by
  have fits : ∀ n : ℕ, ∀ c ∈ cs ++ List.replicate n s, Fits c xs := by
    intro n c hc
    rcases List.mem_append.mp hc with h | h
    · exact hcs c h
    · exact (List.mem_replicate.mp h).2.symm ▸ hs
  simp only [spin_left q z l δ ε _ xs good hp hl (fits _), ← expand_subsets]
  exact clear_shuffle q s (l::cs) xs (L q z l δ ε) (sharp (V q z))
    (by simp [sharp, prod]) hy

end LW
