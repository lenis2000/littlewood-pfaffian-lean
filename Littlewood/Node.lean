module

public import Littlewood.PfSymmetry
public import Littlewood.Kernels

@[expose] public section
/-! Regular finite alphabets and the evaluation of the normalized Pfaffian
at a spectral variable. The variable is put first, so the other scaling
factors are the negatives of the paper's psi. -/
namespace LW
section Local
variable {I R : Type} [CommRing R]

theorem W_local (P : I → Prop) (a b : I → R) (f g : SeqF I R)
    (ha : ∀ i, P i → a i = b i) (xs : List I) (hx : ∀ i ∈ xs, P i)
    (hf : ∀ ys : List I, (∀ i ∈ ys, P i) → ys.length + 1 = xs.length → f ys = g ys) :
    W a f xs = W b g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons i xs ih =>
    have hi := hx i (by simp)
    have ht : ∀ j ∈ xs, P j := fun j hj => hx j (List.mem_cons_of_mem i hj)
    rw [W_cons, W_cons, ha i hi, hf xs ht rfl]
    congr 1
    apply ih _ _ ht
    intro ys hy hn
    apply hf (i :: ys)
    · simpa only [List.forall_mem_cons] using And.intro hi hy
    · simp only [List.length_cons]; omega

theorem pf_local (P : I → Prop) (A B : I → I → R)
    (hA : ∀ i, P i → ∀ j, P j → A i j = B i j)
    (xs : List I) (hx : ∀ i ∈ xs, P i) :
    pf A xs = pf B xs := by
  suffices h : ∀ n, ∀ ys : List I, ys.length ≤ n → (∀ i ∈ ys, P i) →
      pf A ys = pf B ys from h _ xs le_rfl hx
  intro n
  induction n with
  | zero =>
    intro ys h _
    cases ys <;> simp_all
  | succ n ih =>
    intro ys h hy
    cases ys with
    | nil => rfl
    | cons i ys =>
      rw [pf_cons, pf_cons]
      refine W_local P _ _ _ _ (hA i (hy i (by simp))) ys
        (fun j hj => hy j (List.mem_cons_of_mem i hj)) ?_
      intro zs hz hn
      exact ih zs (by simp only [List.length_cons] at h; omega) hz

theorem bordered_local (A B : I → I → R) (a b : I → R) (xs : List I)
    (hA : ∀ i ∈ xs, ∀ j ∈ xs, A i j = B i j) (ha : ∀ i ∈ xs, a i = b i) :
    bordered A a xs = bordered B b xs := by
  have pfEq := pf_local (fun i => i ∈ xs) A B hA
  unfold bordered
  rw [pfEq xs (fun _ => id)]
  exact congrArg (_ + ·) (W_local (fun i => i ∈ xs) a b _ _ ha xs
    (fun _ => id) (fun ys h _ => pfEq ys h))

end Local

variable {F : Type} [Field F]

structure Regular (q : F) (xs : List F) : Prop where
  nodup : xs.Nodup
  one : ∀ u ∈ xs, 1 - u ≠ 0
  pair : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → 1 - u*v ≠ 0 ∧ 1 - q*u*v ≠ 0

theorem Regular.perm {q : F} {xs ys : List F} (h : Regular q xs)
    (e : xs.Perm ys) : Regular q ys :=
  ⟨e.nodup_iff.mp h.nodup, fun u hu => h.one u (e.mem_iff.mpr hu),
    fun u hu v hv => h.pair u (e.mem_iff.mpr hu) v (e.mem_iff.mpr hv)⟩

theorem Regular.tail {q x : F} {xs : List F} (h : Regular q (x::xs)) : Regular q xs :=
  ⟨(List.nodup_cons.mp h.nodup).2, fun u hu => h.one u (List.mem_cons_of_mem x hu),
    fun u hu v hv => h.pair u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)⟩

def Lhat (q z c δ ε : F) (xs : List F) : F :=
  pref q xs * bordered (bulk q z c δ ε) (border z c δ) xs

def V (q z : F) (xs : List F) : F :=
  pref q xs * bordered (uniformBulk q z) (fun _ => 1-z) xs

theorem Lhat_uniform (q z c : F) (xs : List F) :
    Lhat q z c (c-z) ((c-z)*(q-z*c)) xs =
      (xs.map (fun i => 1-c*i)).prod * V q z xs := by
  have a : bulk q z c (c-z) ((c-z)*(q-z*c)) =
      scaleK (fun i => 1-c*i) (uniformBulk q z) :=
    funext fun i => funext fun j => bulk_uniform q z c i j
  have b : border z c (c-z) = fun i => (1-c*i)*(1-z) := by
    funext i
    rw [border_uniform, mul_comm]
  unfold Lhat V
  rw [a, b, bordered_scale, mul_left_comm]

theorem Lhat_free (q z c : F) (xs : List F) :
    Lhat q z c (z*c-1) ((q*c-z)*(1-z*c)) xs =
      (xs.map (fun i => i-c)).prod * V q z xs := by
  have a : bulk q z c (z*c-1) ((q*c-z)*(1-z*c)) =
      scaleK (fun i => i-c) (uniformBulk q z) :=
    funext fun i => funext fun j => bulk_zerofree q z c i j
  have b : border z c (z*c-1) = fun i => (i-c)*(1-z) := by
    funext i
    rw [border_zerofree, mul_comm]
  unfold Lhat V
  rw [a, b, bordered_scale, mul_left_comm]

theorem Lhat_node (q z c δ ε : F) (xs : List F)
    (reg : Regular q (c :: xs)) (hd : 1-z*c+δ ≠ 0) :
    Lhat q z c δ ε (c::xs) = (1-z*c+δ) *
      Lhat q z (q*c) ((ε+(q*c-z)*δ)/(1-z*c+δ)) (q*ε) xs := by
  let t := (1-c)*(1-z*c+δ)
  let δ' := (ε+(q*c-z)*δ)/(1-z*c+δ)
  let A := bulk q z c δ ε
  let g := border z c δ
  let b := fun i => A c i / t
  let h := fun i => (1-q*c*i)/(c-i)
  have hc := reg.one c (by simp)
  have ht : t ≠ 0 := mul_ne_zero hc hd
  have row : A c = fun j => t * b j := by
    funext j
    exact (mul_div_cancel₀ _ ht).symm
  have hi (i : F) (hmem : i ∈ xs) : i ≠ c := by
    intro e
    exact (List.nodup_cons.mp reg.nodup).1 (e ▸ hmem)
  have hpsi (i : F) : h i = -psi q c i := by
    unfold h psi
    rw [← neg_sub i c, div_neg_eq_neg_div]
  have beq (i : F) (hmem : i ∈ xs) : h i * b i = border z (q*c) δ' i := by
    have hh := reg.pair i (List.mem_cons_of_mem c hmem) c (by simp) (hi i hmem)
    have hp : psi q c i ≠ 0 :=
      div_ne_zero (by rw [mul_right_comm]; exact hh.2) (sub_ne_zero.mpr (hi i hmem))
    rw [hpsi]
    unfold b A
    rw [bulk_skew q z c δ ε i c, bulk_node q z c δ ε i hd hh.1 hh.2]
    change -psi q c i * (-(t / psi q c i * border z (q*c) δ' i) / t) = _
    field_simp
  have aeq (i : F) (hmem : i ∈ xs) (j : F) (hj : j ∈ xs) :
      scaleK h (update A b g) i j = bulk q z (q*c) δ' (q*ε) i j := by
    by_cases e : i = j
    · subst j
      simp [scaleK, update, A]
    have hh := reg.tail.pair i hmem j hj e
    rw [bulk_shift_of_mul q z c δ ε δ' i j (div_mul_cancel₀ _ hd)
      (sub_ne_zero.mpr (hi i hmem)) (sub_ne_zero.mpr (hi j hj)) hh.1 hh.2,
      ← beq i hmem, ← beq j hj]
    unfold scaleK update A g
    rw [hpsi, hpsi]
    ring
  have small := bordered_local _ _ _ _ xs aeq beq
  rw [bordered_scale] at small
  unfold Lhat
  rw [pref, bordered_node A g b c t (border_node z c δ) row, ← small]
  unfold t h
  field_simp

end LW
