module

public import Littlewood.Robbins

@[expose] public section
/-!
Eliminate the auxiliary parameter a from the normalized Pfaffian.
The factors depending on a cancel at each letter and at each pair.
-/
namespace LW.Robbins
variable {F : Type} [Field F]

def denW (v x z : F) := x+z+v*x*z
def prefW (v x z : F) := denW v x z / (x-z)
def bulkW (v x z : F) := (x-z)*(1+(1+v)*x*z) / ((1-x*z)*denW v x z)

def Uw (v : F) (ys : List F) : F :=
  (ys.map (fun t => 1/(1-t))).prod * pairProd (prefW v) ys *
    bordered (bulkW v) (fun _ => 1) ys

private def d (a x z : F) : F := (a^2-1)/((a-x)*(a-z))

private theorem d_ne (a x z : F) (ha2 : 1-a^2 ≠ 0) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    d a x z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp ha2).symm) (mul_ne_zero hx hz)

private theorem diff (a x z : F) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    unY a x - unY a z = d a x z * (x-z) := by
  rw [unY, unY, d, div_sub_div _ _ hx hz, div_mul_eq_mul_div]
  congr 1
  ring

private theorem pair (a x z : F) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    1-unY a x * unY a z = d a x z * (1-x*z) := by
  rw [unY, unY, d, div_mul_div_comm, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hx hz), sub_mul, div_mul_cancel₀ _ (mul_ne_zero hx hz)]
  ring

private theorem qpair (a x z : F) (ha : a ≠ 0) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    1-a^2*unY a x*unY a z = d a x z * (a*denW (w a) x z) := by
  rw [unY, unY, d, ← mul_div_assoc (a^2), div_mul_div_comm, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hx hz), sub_mul, div_mul_cancel₀ _ (mul_ne_zero hx hz)]
  unfold denW w
  field_simp
  ring

private theorem dual (a x z : F) (ha : a ≠ 0) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    unY a x*unY a z - a^2 = d a x z * (a*(x+z+w a)) := by
  rw [unY, unY, d, div_mul_div_comm, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hx hz), sub_mul, div_mul_cancel₀ _ (mul_ne_zero hx hz)]
  unfold w
  field_simp
  ring

private theorem one (a x : F) (hx : a-x ≠ 0) :
    1-unY a x = ((1+a)*(1-x))/(a-x) := by
  rw [unY, eq_div_iff hx, sub_mul, div_mul_cancel₀ _ hx]
  ring

private theorem M (a x z : F) (ha : a ≠ 0) (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    fgM a (unY a x) (unY a z) = d a x z * (a*(1+a)*(1+(1+w a)*x*z)) := by
  rw [fgM, unY, unY, d, ← mul_div_assoc a, div_mul_div_comm, div_add_div _ _ hx hz,
    div_mul_eq_mul_div (a^2-1), eq_div_iff (mul_ne_zero hx hz), add_mul,
    mul_assoc (1+a^2), sub_mul, div_mul_cancel₀ _ (mul_ne_zero hx hz), mul_right_comm (_/_),
    div_mul_cancel₀ _ (mul_ne_zero hx hz)]
  unfold w
  field_simp
  ring

theorem prefKernel_unY (a x z : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    prefKernel (a^2) (unY a x) (unY a z) = a * prefW (w a) x z := by
  rw [prefKernel, qpair a x z ha hx hz, diff a x z hx hz, mul_div_mul_left _ _ (d_ne a x z ha2 hx hz),
    prefW, mul_div_assoc]

theorem bulk_unY (a x z : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hx : a-x ≠ 0) (hz : a-z ≠ 0) :
    uniformBulk (a^2) (-a) (unY a x) (unY a z) = (1+a)*(1+a)*bulkW (w a) x z := by
  rw [uniformBulk, Q_neg, M a x z ha hx hz, diff a x z hx hz, pair a x z hx hz,
      qpair a x z ha hx hz, bulkW, ← mul_div_assoc]
  have h := d_ne a x z ha2 hx hz
  symm
  rw [← mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero h h) ha)]
  congr 1 <;> ring


private theorem W_map (f b : F → F) (B : List F → F) (xs : List F) :
    W b B (xs.map f) = W (b ∘ f) (B ∘ List.map f) xs := by
  induction xs generalizing B with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, W_cons, W_cons, ih]
    rfl

private theorem pf_map (f : F → F) (B : F → F → F) (xs : List F) :
    pf B (xs.map f) = pf (fun x z => B (f x) (f z)) xs := by
  suffices ∀ n, ∀ ys : List F, ys.length ≤ n →
      pf B (ys.map f) = pf (fun x z => B (f x) (f z)) ys from this _ xs le_rfl
  intro n
  induction n with
  | zero => intro ys h; cases ys <;> simp_all
  | succ n ih =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons, pf_cons, W_map, pf_cons]
      apply W_congr
      intro ys he
      exact ih ys (by simp only [List.length_cons] at h; omega)

private theorem border_eq (a : F) (ys : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hy : ∀ t ∈ ys, a-t ≠ 0) :
    bordered (uniformBulk (a^2) (-a)) (fun _ => 1 - -a) (ys.map (unY a)) =
      (ys.map (fun _ => 1+a)).prod * bordered (bulkW (w a)) (fun _ => 1) ys := by
  have hf : pf (uniformBulk (a^2) (-a)) ∘ List.map (unY a) =
      pf (fun x z => uniformBulk (a^2) (-a) (unY a x) (unY a z)) :=
    funext (pf_map _ _)
  have h := bordered_local _ (scaleK (fun _ => 1+a) (bulkW (w a)))
    (fun _ => 1 - -a) (fun _ => (1+a)*1) ys
    (fun x hx z hz => bulk_unY a x z ha ha2 (hy _ hx) (hy _ hz)) (by simp)
  rw [bordered_scale (fun _ => 1+a) (bulkW (w a)) (fun _ => 1)] at h
  rw [bordered, pf_map, W_map, hf]
  exact h

private theorem pairs_eq (a : F) (ys : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hy : ∀ t ∈ ys, a-t ≠ 0) :
    pairProd (prefKernel (a^2)) (ys.map (unY a)) =
      a^(ys.length.choose 2) * pairProd (prefW (w a)) ys := by
  induction ys with
  | nil => simp [pairProd]
  | cons x ys ih =>
    have ht : ∀ t ∈ ys, a-t ≠ 0 := fun _ h => hy _ (List.mem_cons_of_mem _ h)
    have h : (ys.map (unY a)).map (prefKernel (a^2) (unY a x)) =
        ys.map (fun t => a * prefW (w a) x t) := by
      rw [List.map_map]
      exact List.map_congr_left fun t h =>
        prefKernel_unY a x t ha ha2 (hy _ List.mem_cons_self) (ht _ h)
    rw [List.map_cons, pairProd, h, List.prod_map_mul, List.map_const', List.prod_replicate,
        ih ht, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pairProd]
    ring

private theorem ones_eq (a : F) (ys : List F) (ha2 : 1-a^2 ≠ 0)
    (hy : ∀ t ∈ ys, a-t ≠ 0) :
    ((ys.map (unY a)).map (fun u => 1/(1-u))).prod * (ys.map (fun _ => 1+a)).prod =
      (ys.map (fun t => a-t)).prod * (ys.map (fun t => 1/(1-t))).prod := by
  have h : 1+a ≠ 0 := by
    intro e
    have ee : -1 = a := neg_eq_iff_add_eq_zero.mpr e
    simp [← ee] at ha2
  rw [List.map_map, ← List.prod_map_mul, ← List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, one a t (hy _ ht), one_div, inv_div, div_mul_eq_mul_div]
  rw [mul_comm, mul_div_mul_left _ _ h, div_eq_mul_inv]

theorem U_eq_Uw (a : F) (ys : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hy : ∀ t ∈ ys, a-t ≠ 0) : U a ys = Uw (w a) ys := by
  have hn : normal a ys ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ha) (List.prod_ne_zero ?_)
    intro h
    obtain ⟨x,hx,he⟩ := List.mem_map.mp h
    exact hy x hx he
  rw [U, div_eq_iff hn, V, pref_eq, pairs_eq a ys ha ha2 hy, border_eq a ys ha ha2 hy,
      mul_mul_mul_comm, ones_eq a ys ha2 hy, Uw, normal]
  ring



/-- Conditions on the y variables independent of the choice of w. -/
structure Alphabet (ys : List F) : Prop where
  nodup : ys.Nodup
  nz : ∀ x ∈ ys, x ≠ 0
  one : ∀ x ∈ ys, 1-x ≠ 0
  pair : ∀ x ∈ ys, ∀ z ∈ ys, x ≠ z → 1-x*z ≠ 0

/-- The two denominators of the Pfaffians evaluated at direct and
reciprocal variables. Only entries at distinct variables are used. -/
def Allowed (v : F) (ys : List F) : Prop :=
  ∀ x ∈ ys, ∀ z ∈ ys, x ≠ z → denW v x z ≠ 0 ∧ x+z+v ≠ 0

structure Aux (a : F) (ys : List F) : Prop where
  nz : a ≠ 0
  sq : 1-a^2 ≠ 0
  fit : ∀ t ∈ ys, a-t ≠ 0
  inv : ∀ t ∈ ys, a-t⁻¹ ≠ 0
  hp : poch (a^2) (a^2) ys.length ≠ 0
  allowed : Allowed (w a) ys

private theorem fit_unY (a x : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0) (hx : a-x ≠ 0) :
    1 - -a⁻¹*unY a x ≠ 0 := by
  have he : 1 - -a⁻¹*unY a x = (a^2-1)/(a*(a-x)) := by
    rw [unY, eq_div_iff (mul_ne_zero ha hx), mul_comm a (a-x), ← mul_assoc,
        sub_mul, mul_assoc (-a⁻¹), div_mul_cancel₀ _ hx]
    field_simp
    ring
  rw [he]
  exact div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp ha2).symm) (mul_ne_zero ha hx)

theorem y_unY (a x : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0) (hx : a-x ≠ 0) :
    y a (unY a x) = x := by
  rw [y, phi, div_eq_iff (fit_unY a x ha ha2 hx), mul_sub,
      sub_eq_sub_iff_add_eq_add, ← mul_assoc x, ← one_add_mul, unY, ← mul_div_assoc,
      div_eq_iff hx]
  field_simp
  ring

private theorem good_unY (a : F) (ys : List F) (h : Alphabet ys) (e : Aux a ys) :
    Good (a^2) (ys.map (unY a)) := by
  refine ⟨⟨h.nodup.map_on ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx z hz eq
    exact (y_unY a x e.nz e.sq (e.fit _ hx)).symm.trans
      ((congrArg (y a) eq).trans (y_unY a z e.nz e.sq (e.fit _ hz)))
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    rw [one a x (e.fit _ hx)]
    have h1 : 1+a ≠ 0 := by
      intro he
      have ee : -1 = a := neg_eq_iff_add_eq_zero.mpr he
      have := e.sq
      simp [← ee] at this
    exact div_ne_zero (mul_ne_zero h1 (h.one _ hx)) (e.fit _ hx)
  · intro u hu r hr ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have n : x ≠ z := fun he => ne (congrArg (unY a) he)
    have hd := d_ne a x z e.sq (e.fit _ hx) (e.fit _ hz)
    rw [pair a x z (e.fit _ hx) (e.fit _ hz), qpair a x z e.nz (e.fit _ hx) (e.fit _ hz)]
    exact ⟨mul_ne_zero hd (h.pair x hx z hz n),
      mul_ne_zero hd (mul_ne_zero e.nz (e.allowed _ hx _ hz n).1)⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    apply div_ne_zero _ (e.fit _ hx)
    rw [sub_ne_zero]
    intro he
    exact (sub_ne_zero.mp (e.inv _ hx)) (by rw [← one_div, eq_div_iff (h.nz _ hx), he])
  · intro u hu r hr ne
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    have n : x ≠ z := fun he => ne (congrArg (unY a) he)
    rw [← sub_ne_zero, dual a x z e.nz (e.fit _ hx) (e.fit _ hz)]
    exact mul_ne_zero (d_ne a x z e.sq (e.fit _ hx) (e.fit _ hz))
      (mul_ne_zero e.nz (e.allowed _ hx _ hz n).2)

open Littlewood (prod sumOver splits)

def termW (v : F) (k : ℕ) (p : List F × List F) : F :=
  prod (fun t => t^k) p.2 * prod (fun t => prod (cross v t) p.1) p.2 *
    Uw v p.1 * Uw v (p.2.map (fun t => t⁻¹))

omit [Field F] in
theorem splits_subset (ys : List F) (p : List F × List F) (hp : p ∈ splits ys) :
    p.1 ⊆ ys ∧ p.2 ⊆ ys := by
  induction ys generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons y ys ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact ⟨List.cons_subset_cons _ (ih p hp).1, List.subset_cons_of_subset _ (ih p hp).2⟩
    · exact ⟨List.subset_cons_of_subset _ (ih p hp).1, List.cons_subset_cons _ (ih p hp).2⟩

private theorem sum_congr {I : Type} (xs : List I) (f g : I → F)
    (h : ∀ i ∈ xs, f i = g i) : sumOver f xs = sumOver g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [sumOver, sumOver, h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem bounded_aux [Infinite F] (a : F) (ys : List F) (k : ℕ) (h : Alphabet ys) (e : Aux a ys) :
    rows (w a) k ys = sumOver (termW (w a) k) (splits ys) := by
  have hm : (ys.map (unY a)).map (y a) = ys := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun u hu => y_unY a u e.nz e.sq (e.fit u hu))).trans
      (List.map_id _)
  have hh := bounded a k (ys.map (unY a)) e.nz e.sq (good_unY a ys h e)
    (by rw [List.length_map]; exact e.hp)
    (by
      intro u hu
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      exact fit_unY a x e.nz e.sq (e.fit _ hx))
    (fun t ht => h.nz _ (hm ▸ List.mem_map_of_mem ht))
  rw [hm] at hh
  rw [hh]
  apply sum_congr
  intro p hp
  obtain ⟨hs,ht⟩ := splits_subset _ _ hp
  rw [subsetTerm, termW, U_eq_Uw a _ e.nz e.sq (fun _ hx => e.fit _ (hs hx)),
      U_eq_Uw a _ e.nz e.sq]
  intro x hx
  obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hx
  exact e.inv _ (ht ht')


end LW.Robbins
