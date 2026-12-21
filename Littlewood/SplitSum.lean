module

public import Littlewood.WeightDegree
public import Littlewood.Bridge
public import Littlewood.Symmetry
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
/-! The cleared left side of the finite column split. -/
namespace LW
noncomputable section
open Polynomial
open Littlewood (prod twist sh shift splits sumOver)
variable {F : Type} [Field F]

def splitSum (q z : F) (V : List F → F) (xs : List F) (δ ε c : F) : F :=
  sh (fun u v => (u-q*v)/(u-v)) (fun S => d q z c δ ε S.length)
    (twist (fun u => u-c) V) xs

def liftSum (q z : F) (V : List F → F) (xs : List F)
    (δ ε c : F[X]) : F[X] :=
  sh (fun u v => C ((u-q*v)/(u-v))) (fun S => d (C q) (C z) c δ ε S.length)
    (twist (fun u => C u-c) (fun T => C (V T))) xs

def splitPoly (q z : F) (V : List F → F) (xs : List F) (δ ε : F) : F[X] :=
  liftSum q z V xs (C δ) (C ε) X

private theorem map_prod {I R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (b : I → R) (xs : List I) :
    φ (prod b xs) = prod (fun i => φ (b i)) xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih => simp only [prod, map_mul, ih]

private theorem map_sumOver {I R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (b : I → R) (xs : List I) :
    φ (sumOver b xs) = sumOver (fun i => φ (b i)) xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => simp only [sumOver, map_add, ih]

private theorem liftSum_eval (q z : F) (V : List F → F) (xs : List F) (δ ε c : F[X]) (x : F) :
    (liftSum q z V xs δ ε c).eval x = splitSum q z V xs (δ.eval x) (ε.eval x) (c.eval x) := by
  change evalRingHom x _ = _
  unfold liftSum splitSum
  rw [Littlewood.sh_subsets, Littlewood.sh_subsets, map_sumOver]
  simp only [twist, map_mul, map_prod, map_d, map_sub]
  simp only [coe_evalRingHom, eval_C]

theorem splitPoly_eval (q z : F) (V : List F → F) (xs : List F) (δ ε c : F) :
    (splitPoly q z V xs δ ε).eval c = splitSum q z V xs δ ε c := by
  rw [splitPoly, liftSum_eval, eval_C, eval_C, eval_X]

theorem splitPoly_nil (q z : F) (V : List F → F) (δ ε : F) (hv : V [] = 1) :
    splitPoly q z V [] δ ε = 1 := by
  simp [splitPoly, liftSum, sh, twist, prod, hv]

theorem splitPoly_delta (q z : F) (V : List F → F) (xs : List F) (x ε : F) :
    ∃ p : F[X], ∀ δ, (splitPoly q z V xs δ ε).eval x = p.eval δ := by
  refine ⟨liftSum q z V xs X (C ε) (C x), fun δ => ?_⟩
  rw [splitPoly_eval, liftSum_eval, eval_X, eval_C, eval_C]

theorem splitPoly_free (q z : F) (V : List F → F) (xs : List F) (c : F) :
    (splitPoly q z V xs (z*c-1) ((q*c-z)*(1-z*c))).eval c =
      (xs.map (fun u => u-c)).prod * V xs := by
  have h : (fun S : List F => d q z c (z*c-1) ((q*c-z)*(1-z*c)) S.length) =
      Littlewood.unitS := by
    funext S
    cases S <;> simp [Littlewood.unitS, d_zerofree]
  rw [splitPoly_eval, splitSum, h, Littlewood.one_sh, twist, prod_eq]

theorem splitPoly_perm (q z : F) (V : List F → F)
    (hv : ∀ {xs ys : List F}, xs.Perm ys → V xs = V ys)
    {xs ys : List F} (hp : xs.Perm ys) (δ ε : F) :
    splitPoly q z V xs δ ε = splitPoly q z V ys δ ε := by
  apply Littlewood.sh_perm _ _ _ _ _ hp
  · intro s t h
    simp only [h.length_eq]
  · intro s t h
    simp only [twist, prod_eq, (h.map (fun u => C u - X)).prod_eq, hv h]

omit [Field F] in
private theorem split_info (xs : List F) (p : List F × List F) (hp : p ∈ splits xs) :
    p.1.length + p.2.length = xs.length ∧ ∀ x ∈ p.2, x ∈ xs := by
  induction xs generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons y ys ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · obtain ⟨hl,hm⟩ := ih p hp
      exact ⟨by simp only [List.length_cons]; omega, fun x hx => List.mem_cons_of_mem _ (hm x hx)⟩
    · obtain ⟨hl,hm⟩ := ih p hp
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact List.mem_cons.mpr (.inl h)
      · exact List.mem_cons_of_mem _ (hm x h)

private theorem sum_scale {I : Type} (a : F) (f g : I → F) (xs : List I)
    (h : ∀ p ∈ xs, f p = a * g p) : sumOver f xs = a * sumOver g xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    rw [sumOver, sumOver, mul_add, h x List.mem_cons_self,
      ih (fun i hi => h i (List.mem_cons_of_mem x hi))]

private theorem node_prod (q x : F) (ys : List F) (hx : x ∉ ys) :
    prod (fun y => (y-q*x)/(y-x)) ys * prod (fun y => y-x) ys =
      prod (fun y => y-q*x) ys := by
  induction ys with
  | nil => simp [prod]
  | cons y ys ih =>
    have hy : y-x ≠ 0 := sub_ne_zero.mpr (fun h => hx (List.mem_cons.mpr (.inl h.symm)))
    rw [prod, prod, prod, mul_mul_mul_comm, div_mul_cancel₀ _ hy,
      ih (fun h => hx (List.mem_cons_of_mem y h))]

theorem splitPoly_node (q z : F) (V : List F → F) (x : F) (xs : List F) (δ ε : F)
    (hx : x ∉ xs) (hd : 1-z*x+δ ≠ 0) :
    (splitPoly q z V (x::xs) δ ε).eval x =
      (1-z*x+δ) * (splitPoly q z V xs ((ε+(q*x-z)*δ)/(1-z*x+δ)) (q*ε)).eval (q*x) := by
  have zero : shift x (twist (fun y => y-x) V) = fun _ => 0 := by
    funext ys
    simp [shift, twist, prod]
  rw [splitPoly_eval, splitPoly_eval, splitSum, splitSum, sh, zero, Littlewood.sh_zero_right, add_zero,
    Littlewood.sh_subsets, Littlewood.sh_subsets]
  apply sum_scale
  intro p hp
  have hn : x ∉ p.2 := fun h => hx ((split_info xs p hp).2 x h)
  simp only [shift, twist, List.length_cons]
  rw [← mul_assoc _ _ (V p.2), node_prod q x p.2 hn,
    ← dshift_mul q z x δ ε _ p.1.length (div_mul_cancel₀ _ hd)]
  ring

private theorem degree_prod_sub (ys : List F) :
    (prod (fun u => C u - X) ys).degree ≤ (ys.length : WithBot ℕ) := by
  induction ys with
  | nil => rw [prod, List.length_nil, Nat.cast_zero]; exact degree_one_le
  | cons y ys ih =>
    rw [prod]
    apply (degree_mul_le_of_le (degree_sub_le_of_le degree_C_le degree_X_le) ih).trans
    simp [add_comm]

private theorem degree_sum_diff {I : Type} (f g : I → F[X]) (xs : List I) (n : ℕ)
    (h : ∀ i ∈ xs, (f i - g i).degree < n) :
    (sumOver f xs - sumOver g xs).degree < n := by
  induction xs with
  | nil => rw [sumOver, sumOver, sub_self, degree_zero]; exact WithBot.bot_lt_coe n
  | cons y ys ih =>
    rw [sumOver, sumOver, add_sub_add_comm]
    exact (degree_add_le _ _).trans_lt (max_lt (h y List.mem_cons_self)
      (ih (fun i hi => h i (List.mem_cons_of_mem y hi))))

theorem splitPoly_degree_sub (q z : F) (V : List F → F) (xs : List F) (δ ε : F) :
    (splitPoly q z V xs δ ε - splitPoly q z V xs 0 0).degree < xs.length := by
  unfold splitPoly liftSum
  rw [Littlewood.sh_subsets, Littlewood.sh_subsets]
  apply degree_sum_diff
  intro p hp
  have cross : prod (fun i => prod (fun v => C ((i-q*v)/(i-v))) p.1) p.2 =
      C (prod (fun i => prod (fun v => (i-q*v)/(i-v)) p.1) p.2) := by
    simp only [map_prod]
  dsimp only [twist]
  rw [← sub_mul, cross, map_zero, ← (split_info xs p hp).1, Nat.cast_add]
  have hr := degree_d_sub q z δ ε p.1.length
  have hl : ((prod (fun u => C u - X) p.2 * C (V p.2)) *
      C (prod (fun i => prod (fun v => (i-q*v)/(i-v)) p.1) p.2)).degree ≤ p.2.length := by
    apply (degree_mul_le_of_le
      (degree_mul_le_of_le (degree_prod_sub p.2) degree_C_le) degree_C_le).trans
    simp
  exact (degree_mul_le_of_le (le_refl _) hl).trans_lt
    (WithBot.add_lt_add_right (WithBot.natCast_ne_bot _) hr)

end
end LW
