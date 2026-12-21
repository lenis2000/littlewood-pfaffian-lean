module

public import Littlewood.SpecialKernel
public import Littlewood.ColumnSplit
public import Littlewood.PfParity

@[expose] public section
/-!
Specializations of the full Pfaffian expressions. The odd Gavrilova formula
retains the common scalar so the equality holds when that scalar vanishes.
Schur's product formula follows from the same border update as the node
calculation in the finite split.
-/

namespace LW

variable {F : Type} [Field F]

/-- Product over i < j in the order of the given list. -/
def pairProd (B : F → F → F) : List F → F
  | [] => 1
  | x :: xs => (xs.map (B x)).prod * pairProd B xs

def prefKernel (q u v : F) : F := (1-q*u*v)/(u-v)

theorem pref_eq (q : F) (xs : List F) :
    pref q xs = (xs.map (fun u => 1/(1-u))).prod * pairProd (prefKernel q) xs := by
  induction xs with
  | nil => simp [pref, pairProd]
  | cons x xs ih =>
    rw [pref, ih, List.map_cons, List.prod_cons, pairProd]
    rw [mul_mul_mul_comm]
    rfl

private theorem L_scale (q z c δ ε : F) (xs : List F)
    (s t : F → F) (B : F → F → F) (b : F → F)
    (hB : ∀ u ∈ xs, ∀ v ∈ xs, bulk q z c δ ε u v = s u * s v * B u v)
    (hb : ∀ u ∈ xs, border z c δ u = s u * b u)
    (ht : ∀ u ∈ xs, (1-c*u)⁻¹ * (1/(1-u)) * s u = t u) :
    L q z c δ ε xs = (xs.map t).prod * pairProd (prefKernel q) xs * bordered B b xs := by
  have h := bordered_local (bulk q z c δ ε) (scaleK s B) (border z c δ)
    (fun u => s u * b u) xs hB hb
  have hp : (xs.map (fun u => (1-c*u)⁻¹)).prod * (xs.map (fun u => 1/(1-u))).prod *
      (xs.map s).prod = (xs.map t).prod := by
    rw [← List.prod_map_mul, ← List.prod_map_mul, List.map_congr_left ht]
  rw [L, Littlewood.twist, prod_eq, Lhat, h, bordered_scale, pref_eq, ← hp]
  ac_rfl

/-- The specialization in cor:main. -/
theorem L_main (q z c : F) (xs : List F) :
    L q z c 0 0 xs =
      (xs.map (fun u => (1-z*u)/((1-u)*(1-c*u)))).prod *
      pairProd (prefKernel q) xs * bordered (mainBulk q c) (fun _ => 1-c) xs := by
  apply L_scale q z c 0 0 xs (fun u => 1-z*u)
  · exact fun u _ v _ => bulk_main q z c u v
  · exact fun u _ => border_main z c u
  · intro u _
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ac_rfl

theorem L_fg (a c θ : F) (xs : List F) (hθ : θ ≠ 0) (ha : 1+a ≠ 0) (fits : Fits c xs) :
    L (a^2) (-a) c (deltaTheta (-a) c θ) (epsTheta (a^2) (-a) c θ) xs =
      (xs.map (fun u => (1+a)/(1-u))).prod * pairProd (prefKernel (a^2)) xs *
      bordered (fgBulk a c θ) (fgBorder a c θ) xs := by
  apply L_scale _ _ _ _ _ xs (fun u => (1+a)*(1-c*u))
  · exact fun u hu v hv => bulk_fg a c θ u v hθ ha (fits u hu) (fits v hv)
  · exact fun u hu => border_fg a c θ u hθ ha (fits u hu)
  · intro u hu
    rw [mul_comm (1+a) (1-c*u), mul_mul_mul_comm, inv_mul_cancel₀ (fits u hu), one_mul,
        mul_comm _ (1+a), ← mul_div_assoc, mul_one]

theorem L_gav (q c θ : F) (xs : List F) (hθ : θ ≠ 0) (h1 : ∀ u ∈ xs, 1-u ≠ 0) :
    L q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) xs =
      (xs.map (fun u => (1-c*u)⁻¹)).prod * pairProd (prefKernel q) xs *
      bordered (gavBulk q c (θ^2)) (fun _ => (1+c/θ)*(1-θ)) xs := by
  apply L_scale _ _ _ _ _ xs (fun u => 1-u)
  · exact fun u _ v _ => bulk_gav q c θ u v hθ
  · exact fun u _ => border_gav c θ u hθ
  · intro u hu
    rw [mul_assoc, div_mul_cancel₀ _ (h1 u hu), mul_one]

/-- Both parities for an arbitrary parameter γ. The border equals 1 so
the odd formula applies directly, with no common factor to cancel. -/
theorem L_gamma (q c γ : F) (xs : List F) (h1 : ∀ u ∈ xs, 1-u ≠ 0) :
    L q 1 c c (gavEps q c γ) xs =
      (xs.map (fun u => (1-c*u)⁻¹)).prod * pairProd (prefKernel q) xs *
      bordered (gavBulk q c γ) (fun _ => 1) xs := by
  apply L_scale _ _ _ _ _ xs (fun u => 1-u)
  · intro u _ v _
    rw [bulk, num_gamma, gavBulk, ← mul_div_assoc, mul_left_comm (u-v)]
  · intro u _
    rw [border, one_mul]
    ring
  · intro u hu
    rw [mul_assoc, div_mul_cancel₀ _ (h1 u hu), mul_one]

theorem L_gav_even (q c θ : F) (xs : List F) (hθ : θ ≠ 0) (h1 : ∀ u ∈ xs, 1-u ≠ 0)
    (he : xs.length % 2 = 0) :
    L q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) xs =
      (xs.map (fun u => (1-c*u)⁻¹)).prod * pairProd (prefKernel q) xs *
      pf (gavBulk q c (θ^2)) xs := by
  rw [L_gav q c θ xs hθ h1, bordered_even _ _ xs he]

theorem L_gav_odd (q c θ : F) (xs : List F) (hθ : θ ≠ 0) (h1 : ∀ u ∈ xs, 1-u ≠ 0)
    (ho : xs.length % 2 = 1) :
    L q 1 c (deltaTheta 1 c θ) (epsTheta q 1 c θ) xs =
      (1+c/θ)*(1-θ) * ((xs.map (fun u => (1-c*u)⁻¹)).prod * pairProd (prefKernel q) xs *
        bordered (gavBulk q c (θ^2)) (fun _ => 1) xs) := by
  rw [L_gav q c θ xs hθ h1, bordered_odd _ _ xs ho, bordered_odd _ _ xs ho,
      mul_left_comm ((1+c/θ)*(1-θ))]
  have w := W_coeff_scale ((1+c/θ)*(1-θ)) (fun _ => 1) (pf (gavBulk q c (θ^2))) xs
  simp only [mul_one] at w
  rw [w]

section Schur

private theorem schur_update (x u v : F) (hu : 1-x*u ≠ 0) (hv : 1-x*v ≠ 0)
    (h : u ≠ v → 1-u*v ≠ 0) :
    update schurK (schurK x) (fun _ => 1) u v = scaleK (schurK x) schurK u v := by
  unfold update scaleK schurK
  by_cases e : u = v
  · subst v
    simp
  have hp := h e
  rw [mul_comm x u] at hu
  rw [mul_comm x v] at hv
  field_simp
  ring

/-- Schur's Pfaffian in the variables of eq:S-array, including the
border 1 in odd cardinality. -/
theorem schur (xs : List F) (hd : xs.Nodup)
    (h : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → 1-u*v ≠ 0) :
    bordered schurK (fun _ => 1) xs = pairProd schurK xs := by
  induction xs with
  | nil => simp [bordered, W, pairProd]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    have ht : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → 1-u*v ≠ 0 := fun u hu v hv =>
      h u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv)
    have hp : ∀ u ∈ xs, 1-x*u ≠ 0 := fun u hu =>
      h x List.mem_cons_self u (List.mem_cons_of_mem x hu) (fun e => hx (e.symm ▸ hu))
    have loc := bordered_local (update schurK (schurK x) (fun _ => 1))
      (scaleK (schurK x) schurK) (schurK x) (fun i => schurK x i * 1) xs
      (fun u hu v hv => schur_update x u v (hp u hu) (hp v hv) (ht u hu v hv))
      (fun _ _ => (mul_one _).symm)
    rw [bordered_node schurK (fun _ => 1) (schurK x) x 1 rfl (by simp) xs,
        one_mul, loc, bordered_scale (schurK x) schurK (fun _ => 1), ih hxs ht, pairProd]

def productK (q u v : F) : F := (1-q*u*v)/(1-u*v)

private theorem pair_cancel (q : F) (xs : List F) (hd : xs.Nodup) :
    pairProd (prefKernel q) xs * pairProd schurK xs = pairProd (productK q) xs := by
  induction xs with
  | nil => simp [pairProd]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    rw [pairProd, pairProd, pairProd, mul_mul_mul_comm, ih hxs, ← List.prod_map_mul]
    congr 2
    apply List.map_congr_left
    intro u hu
    have h : x-u ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ hu))
    rw [prefKernel, schurK, productK, ← mul_div_assoc, div_mul_cancel₀ _ h]

/-- The product formula on the right of eq:fgprod. -/
theorem V_zero (q : F) (xs : List F) (reg : Regular q xs) :
    V q 0 xs = (xs.map (fun u => 1/(1-u))).prod * pairProd (productK q) xs := by
  have hk : ∀ u ∈ xs, ∀ v ∈ xs, uniformBulk q 0 u v = schurK u v := by
    intro u hu v hv
    by_cases e : u = v
    · subst v
      simp [schurK]
    exact uniformBulk_zero q u v (reg.pair u hu v hv e).2
  rw [V, sub_zero, bordered_local _ _ (fun _ => 1) (fun _ => 1) xs hk (by simp),
      schur xs reg.nodup (fun u hu v hv e => (reg.pair u hu v hv e).1),
      pref_eq, mul_assoc, pair_cancel q xs reg.nodup]

/-- At zero spin in column zero the product side is that of eq:warnaar. -/
theorem L_stable (q z : F) (xs : List F) (reg : Regular q xs) :
    L q z 0 0 0 xs =
      (xs.map (fun u => (1-z*u)/(1-u))).prod * pairProd (productK q) xs := by
  have h : mainBulk q 0 = uniformBulk q 0 :=
    funext fun u => funext fun v => mainBulk_zero q u v
  have hv := V_zero q xs reg
  rw [V, sub_zero] at hv
  rw [L_main, h, sub_zero]
  simp only [zero_mul, sub_zero, mul_one]
  have scal : (xs.map (fun u => (1-z*u)/(1-u))).prod =
      (xs.map (fun u => 1-z*u)).prod * (xs.map (fun u => 1/(1-u))).prod := by
    rw [← List.prod_map_mul]
    simp only [div_eq_mul_inv, one_mul]
  rw [scal, mul_assoc, mul_assoc, mul_assoc, ← hv, pref_eq, mul_assoc]

end Schur

end LW
