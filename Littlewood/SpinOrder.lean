module

public import Littlewood.Regularity
public import Littlewood.Order
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
/-! A total-degree estimate on the summands of the spin expansion. -/
namespace LW
open MvPowerSeries
private def Bound (σ k : Type) [Field k] {F : Type} [Field F]
    [Algebra (MvPowerSeries σ k) F] (x : F) (n l : ℕ) : Prop :=
  ∃ a b : MvPowerSeries σ k, b ≠ 0 ∧
    algebraMap (MvPowerSeries σ k) F a = algebraMap (MvPowerSeries σ k) F b * x ∧
      b.order + n ≤ a.order + l

variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F

private theorem Bound.of_series {a : MvPowerSeries σ k} {x : F} {n l : ℕ}
    (he : ι a = x) (ho : (n : ℕ∞) ≤ a.order + l) : Bound σ k x n l := by
  refine ⟨1*a, 1, one_ne_zero, by rw [map_mul, he], ?_⟩
  rw [order_mul, add_assoc]
  exact add_le_add le_rfl ho

private theorem Bound.integral {x : F} {n l : ℕ} (hx : x ∈ (ι).range) (hn : n ≤ l) :
    Bound σ k x n l := by
  obtain ⟨a, ha⟩ := hx
  exact Bound.of_series ha ((ENat.natCast_le_natCast.mpr hn).trans (le_add_of_nonneg_left zero_le))

private theorem Bound.mul {x y : F} {i j m n : ℕ} (hx : Bound σ k x i m) (hy : Bound σ k y j n) :
    Bound σ k (x*y) (i+j) (m+n) := by
  obtain ⟨a,b,hb,he,ho⟩ := hx
  obtain ⟨c,d,hd,hf,hp⟩ := hy
  refine ⟨a*c, b*d, mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_mul, map_mul, he, hf, mul_mul_mul_comm]
  · rw [order_mul, order_mul, ENat.natCast_add, ENat.natCast_add, add_add_add_comm,
      add_add_add_comm a.order]
    exact add_le_add ho hp

private theorem Bound.add {x y : F} {i m : ℕ} (hx : Bound σ k x i m) (hy : Bound σ k y i m) :
    Bound σ k (x+y) i m := by
  obtain ⟨a,b,hb,he,ho⟩ := hx
  obtain ⟨c,d,hd,hf,hp⟩ := hy
  refine ⟨d*a+b*c, b*d, mul_ne_zero hb hd, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, he, hf, map_mul]
    ring
  · refine le_trans ?_ (add_le_add min_order_le_add le_rfl)
    rw [order_mul, order_mul, order_mul, ← min_add_add_right]
    apply le_min
    · rw [add_comm b.order, add_assoc, add_assoc]
      exact add_le_add le_rfl ho
    · rw [add_assoc, add_assoc]
      exact add_le_add le_rfl hp

private theorem Bound.sum {I : Type} {f : I → F} {i m : ℕ} (xs : List I)
    (h : ∀ u ∈ xs, Bound σ k (f u) i m) : Bound σ k (xs.map f).sum i m := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Bound.of_series (map_zero ι) (by simp [order_zero])
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih (fun u hu => h u (List.mem_cons_of_mem x hu)))

private theorem Bound.prod {I : Type} {f : I → F} {i m : ℕ} (xs : List I)
    (h : ∀ u ∈ xs, Bound σ k (f u) i m) :
    Bound σ k (xs.map f).prod (xs.length*i) (xs.length*m) := by
  induction xs with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, zero_mul]
           exact Bound.integral (ι).range.one_mem le_rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.succ_mul, Nat.succ_mul, mul_comm]
    exact (ih (fun u hu => h u (List.mem_cons_of_mem x hu))).mul (h x List.mem_cons_self)

private theorem Bound.inv_one {x : F} {y : MvPowerSeries σ k}
    (he : ι y = x) (ho : y.order = 1) (hx : x ≠ 0) : Bound σ k x⁻¹ 0 1 := by
  refine ⟨1,y,fun hz => hx (by rw [← he, hz, map_zero]), ?_, ?_⟩
  · rw [he, map_one, mul_inv_cancel₀ hx]
  · rw [ho, Nat.cast_zero, Nat.cast_one, add_zero]
    exact le_add_of_nonneg_left zero_le

private theorem kernel_order {q : F} {xs : List F}
    (hq : q ∈ (ι).range) (ha : ∀ x ∈ xs, x ∈ (ι).range)
    (hd : xs.Nodup)
    (hdiff : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
      ∃ y : MvPowerSeries σ k, ι y = u-v ∧ y.order = 1) :
    Bound σ k (pairKernel q xs) 0 (xs.length.choose 2) := by
  induction xs with
  | nil => rw [pairKernel]; exact Bound.integral (ι).range.one_mem (Nat.zero_le _)
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    have h := ih (fun u hu => ha u (List.mem_cons_of_mem x hu)) hd
      (fun u hu v hv => hdiff u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv))
    have row : ∀ v ∈ xs, Bound σ k (K q x v) 0 1 := by
      intro v hv
      have hn : x ≠ v := fun e => hx (e.symm ▸ hv)
      obtain ⟨y,he,ho⟩ := hdiff x List.mem_cons_self v (List.mem_cons_of_mem x hv) hn
      have ht := (ι).range.sub_mem (ha x List.mem_cons_self)
        ((ι).range.mul_mem hq (ha v (List.mem_cons_of_mem x hv)))
      rw [K, div_eq_mul_inv]
      exact (Bound.integral ht (le_refl 0)).mul (Bound.inv_one he ho (sub_ne_zero.mpr hn))
    have r := (Bound.prod xs row).mul h
    rw [pairKernel, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]
    simpa using r

private theorem parts_lt (ms : List ℕ) (j : ℕ) (hj : j ∈ parts ms) : j < ms.length := by
  induction ms generalizing j with
  | nil => simp [parts] at hj
  | cons m ms ih =>
    rcases List.mem_append.mp hj with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih i hi)
    · rw [(List.mem_replicate.mp h).2, List.length_cons]; omega

private theorem var_order {q s u : F} (pre : List F) (n j : ℕ)
    (hu : u ∈ (ι).range) (hq : q ∈ (ι).range)
    (hc : ∀ c ∈ pre ++ List.replicate n s, c ∈ (ι).range)
    (hv : ∀ c ∈ pre ++ List.replicate n s, (1-c*u)⁻¹ ∈ (ι).range)
    (hy : ∃ y : MvPowerSeries σ k, ι y = phi s u ∧ 1 ≤ y.order)
    (hj : j < (pre ++ List.replicate n s).length) :
    Bound σ k (oneVar q (pre ++ List.replicate n s) j u) (j - pre.length) 0 := by
  let cs := pre ++ List.replicate n s
  have hi : (1-q)/(1-cs[j]*u) ∈ (ι).range := by
    rw [div_eq_mul_inv]
    exact (ι).range.mul_mem ((ι).range.sub_mem (ι).range.one_mem hq)
      (hv _ (List.getElem_mem hj))
  have intProd : ∀ ts : List F, ts ⊆ cs → (ts.map (fun c => phi c u)).prod ∈ (ι).range := by
    intro ts ht
    induction ts with
    | nil => exact (ι).range.one_mem
    | cons c ts ih =>
      rw [List.map_cons, List.prod_cons]
      apply (ι).range.mul_mem _ (ih (fun _ h => ht (List.mem_cons_of_mem c h)))
      rw [phi, div_eq_mul_inv]
      have hm := ht List.mem_cons_self
      exact (ι).range.mul_mem ((ι).range.sub_mem hu (hc c hm)) (hv c hm)
  rw [oneVar, List.getElem?_eq_getElem hj, Option.getD_some]
  by_cases hj' : j ≤ pre.length
  · exact Bound.integral ((ι).range.mul_mem hi (intProd _ (List.take_subset _ _))) (Nat.sub_eq_zero_of_le hj').le
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj')
    have ht : t ≤ n := by rw [List.length_append, List.length_replicate] at hj; omega
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.take_replicate, min_eq_left ht, List.map_append,
      List.prod_append, ← mul_assoc]
    have hp := Bound.integral ((ι).range.mul_mem hi (intProd pre (by simp [cs])))
      (le_refl 0)
    obtain ⟨y,he,ho⟩ := hy
    have hr : Bound σ k (phi s u) 1 0 := Bound.of_series he (by simpa using ho)
    have h := hp.mul (Bound.prod (List.replicate t s) (f := fun c => phi c u)
      (fun c h => (List.mem_replicate.mp h).2.symm ▸ hr))
    simpa only [Nat.add_sub_cancel_left, List.length_replicate, mul_one, mul_zero, zero_add] using h

private theorem zip_order (w : ℕ → F → F) (js : List ℕ) (ys : List F) (p : ℕ)
    (hl : js.length = ys.length)
    (h : ∀ j ∈ js, ∀ u ∈ ys, Bound σ k (w j u) (j-p) 0) :
    Bound σ k (List.zipWith (fun f x => f x) (js.map w) ys).prod (js.map (· - p)).sum 0 := by
  induction js generalizing ys with
  | nil =>
    have hys := List.length_eq_zero_iff.mp hl.symm
    subst ys
    simp only [List.map_nil, List.zipWith_nil_left, List.prod_nil, List.sum_nil]
    exact Bound.integral (ι).range.one_mem le_rfl
  | cons j js ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have tail := ih ys (Nat.succ.inj hl) (fun i hi u hu =>
        h i (List.mem_cons_of_mem _ hi) u (List.mem_cons_of_mem _ hu))
      rw [List.map_cons, List.zipWith_cons_cons, List.prod_cons, List.map_cons, List.sum_cons]
      exact (h j List.mem_cons_self y List.mem_cons_self).mul tail

variable [IsFractionRing (MvPowerSeries σ k) F]

private theorem Bound.cancel {x : F} {i m : ℕ} (h : Bound σ k x i m)
    {t : MvPowerSeries σ k} (ht : ι t = x) : (i : ℕ∞) ≤ t.order + m := by
  obtain ⟨a,b,hb,he,ho⟩ := h
  have hab : a = b*t := (IsFractionRing.injective _ F) (by rw [map_mul, ht, he])
  rw [hab, order_mul, add_assoc] at ho
  have hn : b.order ≠ ⊤ := mt order_eq_top_iff.mp hb
  exact (WithTop.add_le_add_iff_left hn).mp ho

theorem spin_order_sharp (q s : F) (pre : List F) (n : ℕ) (ms : List ℕ) (xs : List F)
    (hq : q ∈ (ι).range) (hd : xs.Nodup) (ha : ∀ x ∈ xs, x ∈ (ι).range)
    (hc : ∀ c ∈ pre ++ List.replicate n s, c ∈ (ι).range)
    (fit : ∀ c ∈ pre ++ List.replicate n s, Fits c xs)
    (hu : ∀ c ∈ pre ++ List.replicate n s, ∀ x ∈ xs, (1-c*x)⁻¹ ∈ (ι).range)
    (hy : ∀ u ∈ xs, ∃ y : MvPowerSeries σ k, ι y = phi s u ∧ 1 ≤ y.order)
    (hdiff : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
      ∃ y : MvPowerSeries σ k, ι y = u-v ∧ y.order = 1)
    (hl : ms.length = (pre ++ List.replicate n s).length) (hm : ms.sum = xs.length) :
    ∃ t : MvPowerSeries σ k, ι t = spin q (pre ++ List.replicate n s) ms xs ∧
      (↑((parts ms).map (· - pre.length)).sum : ℕ∞) ≤ t.order + ↑(xs.length.choose 2) := by
  obtain ⟨t, ht⟩ := spin_mem hq hd ha _ hc fit hu ms
  refine ⟨t, ht, Bound.cancel ?_ ht⟩
  rw [spin_eq_F _ _ _ _ hd hl hm]
  apply Bound.sum
  intro ys hys
  have hp := List.mem_permutations.mp hys
  have hy' : ∀ u ∈ ys, u ∈ (ι).range := fun u h => ha u (hp.subset h)
  have hker := kernel_order hq hy' (hp.nodup_iff.mpr hd)
    (fun u h v h' => hdiff u (hp.subset h) v (hp.subset h'))
  have hpLen : (parts ms).length = ys.length := by
    have he := factors_length q _ _ hl
    rw [factors_eq_map _ _ _ hl, List.length_map, hm] at he
    exact he.trans hp.length_eq.symm
  have hv := zip_order (oneVar q (pre ++ List.replicate n s)) (parts ms) ys pre.length hpLen
    (fun j hj u h => var_order pre n j (hy' u h) hq hc
      (fun c hc' => hu c hc' u (hp.subset h)) (hy u (hp.subset h))
      ((parts_lt ms j hj).trans_eq hl))
  rw [permSummand, mul_comm, ← hp.length_eq]
  simpa using hv.mul hker

end LW
