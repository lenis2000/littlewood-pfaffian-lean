module

public import Littlewood.Identities
public import Littlewood.Permutations
public import Littlewood.SpecialPf

@[expose] public section
/-!
The bounded Robbins substitution. Variables in the permutation sum are
listed in decreasing part order. The bottom row is read from right to
left. The subset expansion uses the normalized unbounded Pfaffian.
-/
namespace LW
namespace Robbins
open Littlewood (prod sumOver splits)
variable {F : Type} [Field F]

def y (a u : F) : F := phi (-a⁻¹) u
def w (a : F) : F := -(a+a⁻¹)
def cross (w t r : F) : F := (1+t*r+w*r)/(t-r)

theorem variable_factor (a u : F) (ha : a ≠ 0) (hu : 1 - -a⁻¹*u ≠ 0) :
    -a⁻¹ * ((1-a^2)/(1 - -a⁻¹*u)) = a-y a u := by
  rw [y, phi, ← mul_div_assoc, eq_sub_iff_add_eq, ← add_div, div_eq_iff hu]
  field_simp
  ring

private theorem y_diff (a u v : F) (hu : 1 - -a⁻¹*u ≠ 0)
    (hv : 1 - -a⁻¹*v ≠ 0) :
    y a u - y a v = (u-v) * ((1-(a⁻¹)^2) / ((1 - -a⁻¹*u)*(1 - -a⁻¹*v))) := by
  unfold y phi
  rw [div_sub_div _ _ hu hv, ← mul_div_assoc]
  congr 1
  ring

theorem cross_eq (a u v : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hu : 1 - -a⁻¹*u ≠ 0) (hv : 1 - -a⁻¹*v ≠ 0) :
    K (a^2) u v = a * cross (w a) (y a u) (y a v) := by
  have hc : 1-(a⁻¹)^2 ≠ 0 := by
    rw [inv_pow, sub_ne_zero, ne_comm, Ne, inv_eq_one]
    exact (sub_ne_zero.mp ha2).symm
  have he : a*(1+y a u*y a v+w a*y a v) =
      (u-a^2*v) * ((1-(a⁻¹)^2) / ((1 - -a⁻¹*u)*(1 - -a⁻¹*v))) := by
    rw [← mul_div_assoc, eq_div_iff (mul_ne_zero hu hv)]
    calc
      _ = a*((1 - -a⁻¹*u)*(1 - -a⁻¹*v) +
          (y a u*(1 - -a⁻¹*u))*(y a v*(1 - -a⁻¹*v)) +
          w a*(1 - -a⁻¹*u)*(y a v*(1 - -a⁻¹*v))) := by ring
      _ = _ := by
        unfold y phi w
        rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hv]
        field_simp
        ring
  rw [K, cross, ← mul_div_assoc, he, y_diff a u v hu hv,
      mul_div_mul_right _ _ (div_ne_zero hc (mul_ne_zero hu hv))]

theorem y_inv (a u : F) (h : u ≠ 0) : y a u⁻¹ = (y a u)⁻¹ := by
  rw [y, phi, y, phi, inv_div, ← mul_div_mul_right _ _ h]
  simp only [sub_mul, mul_assoc, inv_mul_cancel₀ h, one_mul, mul_one]

theorem inversion (a u : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0) (h : u ≠ 0)
    (hu : 1 - -a⁻¹*u ≠ 0) (hy : y a u ≠ 0) :
    (a-(y a u)⁻¹)/(u*(a-y a u)) = (y a u)⁻¹ := by
  have hd : a-y a u ≠ 0 := by
    rw [← variable_factor a u ha hu]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) (div_ne_zero ha2 hu)
  rw [div_eq_iff (mul_ne_zero h hd), ← mul_right_inj' hy, mul_sub, mul_inv_cancel₀ hy,
      ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
  rw [mul_sub, mul_comm (y a u), sub_eq_sub_iff_add_eq_add, ← add_mul a u, y,
      phi, ← mul_div_assoc, div_eq_iff hu]
  field_simp
  ring

def normal (a : F) (ys : List F) : F :=
  a^(ys.length.choose 2) * (ys.map (fun t => a-t)).prod

theorem normal_ne (a : F) (xs : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (fit : Fits (-a⁻¹) xs) : normal a (xs.map (y a)) ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ ha)
  apply List.prod_ne_zero
  rintro h
  obtain ⟨_, h', he⟩ := List.mem_map.mp h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h'
  rw [← variable_factor a u ha (fit u hu)] at he
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) (div_ne_zero ha2 (fit u hu)) he


/-- The permutation sum indexed by an increasing bottom row b. -/
def Rstar (w : F) (b : List ℕ) (ys : List F) : F :=
  (ys.permutations.map (fun ts => pairProd (cross w) ts *
    (List.zipWith (fun t j => t^j) ts b.reverse).prod)).sum

private theorem cross_prod (a u : F) (xs : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hu : 1 - -a⁻¹*u ≠ 0) (fit : Fits (-a⁻¹) xs) :
    (xs.map (K (a^2) u)).prod =
    a^xs.length*((xs.map (y a)).map (cross (w a) (y a u))).prod := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have ht : Fits (-a⁻¹) vs := fun t ht => fit t (List.mem_cons_of_mem _ ht)
    rw [List.map_cons, List.prod_cons, cross_eq a u v ha ha2 hu (fit v List.mem_cons_self),
        ih ht, List.length_cons, pow_succ, List.map_cons, List.map_cons, List.prod_cons]
    ring

theorem pair_eq (a : F) (xs : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (fit : Fits (-a⁻¹) xs) :
    pairKernel (a^2) xs =
      a^(xs.length.choose 2) * pairProd (cross (w a)) (xs.map (y a)) := by
  induction xs with
  | nil => simp [pairKernel, pairProd]
  | cons u us ih =>
    have ht : Fits (-a⁻¹) us := fun t ht => fit t (List.mem_cons_of_mem _ ht)
    rw [pairKernel, cross_prod a u us ha ha2 (fit _ List.mem_cons_self) ht, ih ht,
      List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, List.map_cons, pairProd]
    ring

private theorem parts_info (ms : List ℕ) :
    (parts ms).length = ms.sum ∧ ∀ j ∈ parts ms, j < ms.length := by
  induction ms with
  | nil => simp [parts]
  | cons m ms ih =>
    constructor
    · simp [parts, ih.1, Nat.add_comm]
    intro j hj
    rw [parts] at hj
    rcases List.mem_append.mp hj with h|h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_lt_succ (ih.2 x hx)
    · rw [(List.mem_replicate.mp h).2]
      simp

private theorem oneVar_eq (a u : F) (k j : ℕ) (ha : a ≠ 0) (hu : 1 - -a⁻¹*u ≠ 0)
    (hj : j < k) :
    -a⁻¹ * oneVar (a^2) (List.replicate k (-a⁻¹)) j u = (a-y a u) * (y a u)^j := by
  rw [oneVar, List.getElem?_replicate, ite_eq_left hj, List.take_replicate, min_eq_left hj.le,
      List.map_replicate, List.prod_replicate, ← mul_assoc]
  exact congrArg (· * (y a u)^j) (variable_factor a u ha hu)

private theorem oneVar_prod (a : F) (k : ℕ) (b : List ℕ) (xs : List F) (ha : a ≠ 0)
    (fit : Fits (-a⁻¹) xs) (hl : b.length = xs.length) (hb : ∀ j ∈ b, j < k) :
    (-a⁻¹)^xs.length *
      (List.zipWith (fun f u => f u) (b.map (oneVar (a^2) (List.replicate k (-a⁻¹)))) xs).prod =
      ((xs.map (y a)).map (fun t => a-t)).prod *
      (List.zipWith (fun t j => t^j) (xs.map (y a)) b).prod := by
  induction xs generalizing b with
  | nil => have h := List.length_eq_zero_iff.mp hl; subst b; simp
  | cons u us ih =>
    cases b with
    | nil => simp at hl
    | cons j js =>
      have ht : Fits (-a⁻¹) us := fun t ht => fit t (List.mem_cons_of_mem _ ht)
      have e := ih js ht (Nat.succ.inj hl) (fun l hl => hb l (List.mem_cons_of_mem _ hl))
      simp only [List.length_cons, pow_succ' (-a⁻¹), List.map_cons, List.zipWith_cons_cons,
        List.prod_cons]
      rw [mul_mul_mul_comm, oneVar_eq a u k j ha (fit _ List.mem_cons_self) (hb _ List.mem_cons_self), e]
      ring

def col (a : F) := uniformCol (a^2) (-a) (-a⁻¹)

private theorem weight_eq (a : F) (ms : List ℕ) (ha : a ≠ 0)
    (hp : poch (a^2) (a^2) ms.sum ≠ 0) :
    pathWeight (List.replicate ms.length (col a)) ms =
      if ∀ m ∈ ms, m ≤ 1 then (-a⁻¹)^ms.sum else 0 := by
  induction ms with
  | nil => simp [pathWeight]
  | cons m ms ih =>
    rw [List.sum_cons] at hp
    have hp₁ := poch_ne_of_le _ _ hp (Nat.le_add_right m ms.sum)
    have hp₂ := poch_ne_of_le _ _ hp (Nat.le_add_left ms.sum m)
    rw [List.length_cons, List.replicate_succ, pathWeight, ih hp₂]
    match m with
    | 0 => simp [col, uniformCol]
    | 1 =>
      simp only [col, uniformCol, H_robbins_one a ha hp₁, List.sum_cons, pow_add, pow_one,
        List.forall_mem_cons, le_refl, true_and]
      split <;> simp
    | j+2 => simp [col, uniformCol, H_robbins_repeat a ha j hp₁]



theorem transformed_spin (a : F) (ms : List ℕ) (xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (fit : Fits (-a⁻¹) xs) (hd : xs.Nodup) (hn : ms.sum = xs.length) :
    (-a⁻¹)^ms.sum * spin (a^2) (List.replicate ms.length (-a⁻¹)) ms xs =
      normal a (xs.map (y a)) * Rstar (w a) (parts ms).reverse (xs.map (y a)) := by
  rw [spin_eq_F _ _ _ _ hd (List.length_replicate.symm) hn, Rstar,
    List.reverse_reverse, ← List.map_permutations, List.map_map,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro us hu
  have perm := List.mem_permutations.mp hu
  have fit' : Fits (-a⁻¹) us := fun u h => fit u (perm.mem_iff.mp h)
  have len := hn.trans perm.length_eq.symm
  have ep : normal a (xs.map (y a)) = normal a (us.map (y a)) := by
    rw [normal, normal, List.length_map, List.length_map, perm.length_eq,
      ((perm.map (y a)).map (fun t => a-t)).prod_eq]
  rw [ep, normal, List.length_map, Function.comp_apply, permSummand, pair_eq a us ha ha2 fit',
      mul_left_comm, len, oneVar_prod a ms.length (parts ms) us ha fit'
        ((parts_info ms).1.trans len) (parts_info ms).2]
  ring

/-- Multiplicities 0 and 1 encode increasing rows in the range 0,…,k. -/
def rowTerm (w : F) (ys : List F) (ms : List ℕ) : F :=
  if ∀ m ∈ ms, m ≤ 1 then Rstar w (parts ms).reverse ys else 0

theorem weighted_spin (a : F) (ms : List ℕ) (xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (fit : Fits (-a⁻¹) xs) (hd : xs.Nodup) (hn : ms.sum = xs.length)
    (hp : poch (a^2) (a^2) xs.length ≠ 0) :
    pathWeight (List.replicate ms.length (col a)) ms *
      spin (a^2) (List.replicate ms.length (-a⁻¹)) ms xs =
      normal a (xs.map (y a)) * rowTerm (w a) (xs.map (y a)) ms := by
  rw [weight_eq a ms ha (hn.symm ▸ hp), rowTerm]
  split
  · exact transformed_spin a ms xs ha ha2 fit hd hn
  · rw [zero_mul, mul_zero]

private theorem sum_factor {I : Type} (xs : List I) (c : F) (f g : I → F)
    (h : ∀ i ∈ xs, f i = c*g i) : sumOver f xs = c*sumOver g xs := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    rw [sumOver, sumOver, h x List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),
        mul_add]

def rows (w : F) (k : ℕ) (ys : List F) : F :=
  sumOver (rowTerm w ys) (compositions (k+1) ys.length)

theorem transformed_rows (a : F) (k : ℕ) (xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (fit : Fits (-a⁻¹) xs) (hd : xs.Nodup)
    (hp : poch (a^2) (a^2) xs.length ≠ 0) :
    spinSum (a^2) (List.replicate (k+1) (col a)) xs =
      normal a (xs.map (y a)) * rows (w a) k (xs.map (y a)) := by
  rw [spinSum, rows, List.length_map, List.length_replicate, List.map_replicate]
  apply sum_factor
  intro ms h
  obtain ⟨hl,hn⟩ := (mem_compositions _ _ _).mp h
  rw [← hl]
  exact weighted_spin a ms xs ha ha2 fit hd hn hp



def unY (a t : F) : F := (a*t-1)/(a-t)

theorem unY_y (a u : F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0) (hu : 1 - -a⁻¹*u ≠ 0) :
    unY a (y a u) = u := by
  have hd : a-y a u ≠ 0 := by
    rw [← variable_factor a u ha hu]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) (div_ne_zero ha2 hu)
  rw [unY, div_eq_iff hd, mul_sub, sub_eq_sub_iff_add_eq_add, ← add_mul a u, y, phi,
      ← mul_div_assoc, div_eq_iff hu]
  field_simp
  ring

/-- The normalized unbounded Pfaffian in the new variables. -/
def U (a : F) (ys : List F) : F :=
  V (a^2) (-a) (ys.map (unY a)) / normal a ys

@[simp] theorem U_nil (a : F) : U a [] = 1 := by
  simp [U, normal, V, pref, bordered, W]

theorem V_eq (a : F) (xs : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (fit : Fits (-a⁻¹) xs) :
    V (a^2) (-a) xs = normal a (xs.map (y a)) * U a (xs.map (y a)) := by
  have hm : (xs.map (y a)).map (unY a) = xs := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun u hu => unY_y a u ha ha2 (fit u hu))).trans
      (List.map_id _)
  rw [U, hm, mul_div_cancel₀ _ (normal_ne a xs ha ha2 fit)]

private theorem choose_two (m n : ℕ) :
    (m+n).choose 2 = m.choose 2 + n.choose 2 + m*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ n,
        Nat.choose_one_right, Nat.choose_one_right, ih, Nat.mul_succ]
    rw [show n.choose (Nat.succ 1) = n.choose 2 from rfl]
    omega

private theorem normal_perm (a : F) {ss ts xs : List F} (hp : (ss ++ ts).Perm xs) :
    normal a (xs.map (y a)) =
      normal a (ss.map (y a)) * normal a (ts.map (y a)) * a^(ss.length*ts.length) := by
  have h := hp.map (y a)
  rw [List.map_append] at h
  rw [normal, ← h.length_eq, ← (h.map (fun t => a-t)).prod_eq, normal, normal,
      List.length_append, List.map_append, List.prod_append, List.length_map, List.length_map,
      choose_two, pow_add, pow_add]
  ring

private theorem cross_blocks (a : F) (ss ts : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (hs : Fits (-a⁻¹) ss) (ht : Fits (-a⁻¹) ts) :
    prod (fun i => prod (K (a^2) i) ss) ts = a^(ss.length*ts.length) *
      prod (fun t => prod (cross (w a) t) (ss.map (y a))) (ts.map (y a)) := by
  induction ts with
  | nil => simp [prod]
  | cons u us ih =>
    have ht' : Fits (-a⁻¹) us := fun t ht' => ht t (List.mem_cons_of_mem _ ht')
    rw [prod, ih ht', prod_eq (K _ _), cross_prod a u ss ha ha2 (ht _ List.mem_cons_self) hs,
        List.map_cons, prod, prod_eq (cross _ _), List.length_cons, Nat.mul_succ, pow_add]
    ring

private theorem shift_eq (a u : F) (k : ℕ) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (h : u ≠ 0) (hu : 1 - -a⁻¹*u ≠ 0) (hy : y a u ≠ 0) :
    P (List.replicate (k+1) (-a⁻¹)) u / u * (a-y a u⁻¹) = y a u ^ k * (a-y a u) := by
  have hd : a-y a u ≠ 0 := by
    rw [← variable_factor a u ha hu]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) (div_ne_zero ha2 hu)
  have e := (div_eq_iff (mul_ne_zero h hd)).mp (inversion a u ha ha2 h hu hy)
  rw [P, prod_eq, List.map_replicate, List.prod_replicate, y_inv a u h, e]
  change y a u ^ (k+1) / u * _ = _
  rw [pow_succ, ← mul_assoc _ _ (a-y a u), ← mul_assoc, div_mul_eq_mul_div, mul_assoc,
      ← mul_assoc (y a u), mul_inv_cancel₀ hy, one_mul, mul_div_cancel_right₀ _ h]

private theorem shift_block (a : F) (k : ℕ) (ts : List F) (ha : a ≠ 0) (ha2 : 1-a^2 ≠ 0)
    (ht : Fits (-a⁻¹) ts) (hn : ∀ t ∈ ts, t ≠ 0) (hy : ∀ t ∈ ts, y a t ≠ 0) :
    prod (fun i => P (List.replicate (k+1) (-a⁻¹)) i / i) ts *
      normal a ((ts.map (fun u => u⁻¹)).map (y a)) =
      prod (fun t => t^k) (ts.map (y a)) * normal a (ts.map (y a)) := by
  have h : prod (fun i => P (List.replicate (k+1) (-a⁻¹)) i / i) ts *
      (((ts.map (fun u => u⁻¹)).map (y a)).map (fun t => a-t)).prod =
      prod (fun t => t^k) (ts.map (y a)) * ((ts.map (y a)).map (fun t => a-t)).prod := by
    simp only [prod_eq, List.map_map, Function.comp_apply, ← List.prod_map_mul]
    apply congrArg List.prod
    apply List.map_congr_left
    intro u hu
    exact shift_eq a u k ha ha2 (hn u hu) (ht u hu) (hy u hu)
  rw [normal, normal, List.length_map, List.length_map, List.length_map,
      mul_left_comm, h, mul_left_comm]



private theorem reflect_fit (a : F) (ts : List F) (hn : ∀ t ∈ ts, t ≠ 0)
    (hy : ∀ t ∈ ts, y a t ≠ 0) : Fits (-a⁻¹) (ts.map (fun t => t⁻¹)) := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  have h : t - -a⁻¹ ≠ 0 := fun h => hy t ht (by rw [y, phi, h, zero_div])
  intro he
  apply h
  have e := congrArg (· * t) he
  simpa only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ (hn t ht), mul_one, zero_mul] using e

def subsetTerm (a : F) (k : ℕ) (p : List F × List F) : F :=
  prod (fun t => t^k) p.2 * prod (fun t => prod (cross (w a) t) p.1) p.2 *
    U a p.1 * U a (p.2.map (fun t => t⁻¹))

private theorem subset_term_eq (a : F) (k : ℕ) (ss ts xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (hp : (ss ++ ts).Perm xs) (fit : Fits (-a⁻¹) xs)
    (hn : ∀ t ∈ xs, t ≠ 0) (hy : ∀ t ∈ xs, y a t ≠ 0) :
    V (a^2) (-a) ss *
      ((prod (fun i => P (List.replicate (k+1) (-a⁻¹)) i / i) ts *
        V (a^2) (-a) (ts.map (fun u => u⁻¹))) * prod (fun i => prod (K (a^2) i) ss) ts) =
      normal a (xs.map (y a)) * subsetTerm a k (ss.map (y a), ts.map (y a)) := by
  have ssub : ss ⊆ xs := fun _ h => hp.subset (List.mem_append_left _ h)
  have tsub : ts ⊆ xs := fun _ h => hp.subset (List.mem_append_right _ h)
  have hs : Fits (-a⁻¹) ss := fun u h => fit u (ssub h)
  have ht : Fits (-a⁻¹) ts := fun u h => fit u (tsub h)
  have nt : ∀ t ∈ ts, t ≠ 0 := fun _ h => hn _ (tsub h)
  have yt : ∀ t ∈ ts, y a t ≠ 0 := fun _ h => hy _ (tsub h)
  have hm : (ts.map (fun t => t⁻¹)).map (y a) = (ts.map (y a)).map (fun t => t⁻¹) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun t h => y_inv a t (nt t h)
  rw [V_eq a ss ha ha2 hs, V_eq a _ ha ha2 (reflect_fit a ts nt yt),
      ← mul_assoc (prod _ ts), shift_block a k ts ha ha2 ht nt yt,
      cross_blocks a ss ts ha ha2 hs ht, normal_perm a hp, hm, subsetTerm]
  dsimp only
  ring

omit [Field F] in
private theorem split_perm (xs : List F) (p : List F × List F) (hp : p ∈ splits xs) :
    (p.1 ++ p.2).Perm xs := by
  induction xs generalizing p with
  | nil => simp [splits] at hp; subst p; simp
  | cons x xs ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
    · exact (ih p hp).cons x
    · exact List.perm_middle.trans ((ih p hp).cons x)

omit [Field F] in
private theorem split_map (f : F → F) (xs : List F) :
    splits (xs.map f) = (splits xs).map (fun p => (p.1.map f, p.2.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, splits, ih, splits, List.map_append]
    simp only [List.map_map, Function.comp_def, List.map_cons]

private theorem sum_map {I J : Type} (f : I → J) (g : J → F) (xs : List I) :
    sumOver g (xs.map f) = sumOver (g ∘ f) xs := by
  induction xs <;> simp_all [sumOver]

theorem transformed_subsets (a : F) (k : ℕ) (xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (fit : Fits (-a⁻¹) xs)
    (hn : ∀ t ∈ xs, t ≠ 0) (hy : ∀ t ∈ xs, y a t ≠ 0) :
    subsetSum (a^2) (List.replicate (k+1) (-a⁻¹)) (V (a^2) (-a)) (V (a^2) (-a)) xs =
      normal a (xs.map (y a)) * sumOver (subsetTerm a k) (splits (xs.map (y a))) := by
  rw [subsetSum, split_map, sum_map]
  apply sum_factor
  intro p hp
  exact subset_term_eq a k p.1 p.2 xs ha ha2 (split_perm xs p hp) fit hn hy

/-- The bounded subset expansion in the coordinates of eq:robbins-subsets.
The argument of each U is a list of y-variables. -/
theorem bounded [Infinite F] (a : F) (k : ℕ) (xs : List F) (ha : a ≠ 0)
    (ha2 : 1-a^2 ≠ 0) (good : Good (a^2) xs) (hp : poch (a^2) (a^2) xs.length ≠ 0)
    (fit : Fits (-a⁻¹) xs) (hy : ∀ t ∈ xs, y a t ≠ 0) :
    rows (w a) k (xs.map (y a)) = sumOver (subsetTerm a k) (splits (xs.map (y a))) := by
  apply mul_left_cancel₀ (normal_ne a xs ha ha2 fit)
  rw [← transformed_rows a k xs ha ha2 fit good.nodup hp,
      ← transformed_subsets a k xs ha ha2 fit good.nz hy,
      spinSum_eq_paths _ _ _ (sub_ne_zero.mp ha2).symm good.nodup]
  have h := bounded_uniform (a^2) (-a) (List.replicate (k+1) (-a⁻¹)) xs good hp
    (fun c hc => (List.mem_replicate.mp hc).2.symm ▸ fit)
  rw [List.map_replicate] at h
  exact h


end Robbins
end LW
