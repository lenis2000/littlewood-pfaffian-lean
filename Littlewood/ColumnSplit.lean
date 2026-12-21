module

public import Littlewood.FiniteSplit
public import Littlewood.Reflect
public import Littlewood.LocalShuffle

@[expose] public section
/-!
Forward and reflected one-column identities for the explicit Pfaffians.

Reflecting the cleared split before dividing by the column factors allows
the uniform reflected relation even at a node c in the alphabet.
-/

namespace LW

open Littlewood (Agree prod twist sh twist_sh)
variable {F : Type} [Field F]

def phi (c u : F) : F := (u - c) / (1 - c*u)

def D (q z c δ ε : F) : List F → F :=
  twist (fun u => (1 - c*u)⁻¹) (fun xs => d q z c δ ε xs.length)

def A (q z c : F) : List F → F := D q z c (c-z) ((c-z)*(q-z*c))

def L (q z c δ ε : F) : List F → F :=
  twist (fun u => (1 - c*u)⁻¹) (Lhat q z c δ ε)

/-- Regularity for both the given alphabet and its reciprocal. -/
structure Good (q : F) (xs : List F) : Prop extends Regular q xs where
  nz : ∀ u ∈ xs, u ≠ 0
  dual : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → u*v ≠ q

def Fits (c : F) (xs : List F) : Prop := ∀ u ∈ xs, 1 - c*u ≠ 0

theorem Regular.sublist {q : F} {xs ys : List F} (reg : Regular q xs)
    (sub : ys.Sublist xs) : Regular q ys :=
  ⟨reg.nodup.sublist sub, fun u hu => reg.one u (sub.subset hu),
   fun u hu v hv => reg.pair u (sub.subset hu) v (sub.subset hv)⟩

theorem Good.sublist {q : F} {xs ys : List F} (good : Good q xs)
    (sub : ys.Sublist xs) : Good q ys :=
  ⟨good.toRegular.sublist sub, fun u hu => good.nz u (sub.subset hu),
   fun u hu v hv => good.dual u (sub.subset hu) v (sub.subset hv)⟩

theorem Fits.sublist {c : F} {xs ys : List F} (fits : Fits c xs)
    (sub : ys.Sublist xs) : Fits c ys :=
  fun u hu => fits u (sub.subset hu)

theorem A_eq (q z c : F) :
    A q z c = twist (fun u => (1 - c*u)⁻¹) (fun xs => Hnorm q z c xs.length) := by
  funext xs
  simp only [A, D, twist, d_uniform]

private theorem combine_twists (a b t : F → F) (f : List F → F) (xs : List F)
    (h : ∀ u ∈ xs, a u * b u = t u) :
    twist a (twist b f) xs = twist t f xs := by
  have hp : prod a xs * prod b xs = prod t xs := by
    induction xs with
    | nil => simp [prod]
    | cons u xs ih =>
      rw [prod, prod, prod, mul_mul_mul_comm, h u List.mem_cons_self,
          ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
  unfold twist
  rw [← mul_assoc, hp]

private theorem cancel_twists (a b : F → F) (f : List F → F) (xs : List F)
    (h : ∀ u ∈ xs, a u * b u = 1) :
    twist a (twist b f) xs = f xs := by
  have hp : prod (fun _ : F => (1 : F)) xs = 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [prod, one_mul, ih (fun u hu => h u (List.mem_cons_of_mem x hu))]
  rw [combine_twists a b (fun _ => 1) f xs h, twist, hp, one_mul]

private theorem Lhat_uniform_twist (q z c : F) :
    Lhat q z c (c-z) ((c-z)*(q-z*c)) = twist (fun u => 1 - c*u) (V q z) := by
  funext xs
  rw [Lhat_uniform, twist, prod_eq]

theorem L_uniform (q z c : F) (xs : List F) (fits : Fits c xs) :
    Agree xs (L q z c (c-z) ((c-z)*(q-z*c))) (V q z) := by
  rw [L, Lhat_uniform_twist]
  intro ys sub
  apply cancel_twists
  exact fun u hu => inv_mul_cancel₀ (fits u (sub.subset hu))

variable [Infinite F]

theorem split_L (q z c δ ε : F) (xs : List F) (reg : Regular q xs) (_fits : Fits c xs) :
    Agree xs (sh (K q) (D q z c δ ε) (twist (phi c) (V q z))) (L q z c δ ε) := by
  have raw : Agree xs
      (sh (K q) (fun ys => d q z c δ ε ys.length) (twist (fun u => u-c) (V q z)))
      (Lhat q z c δ ε) :=
    fun ys sub => finite_split q z c δ ε ys (reg.sublist sub)
  have eq : twist (fun u => (1-c*u)⁻¹) (twist (fun u => u-c) (V q z)) =
      twist (phi c) (V q z) := by
    funext ys
    apply combine_twists
    intro u _
    rw [phi, div_eq_mul_inv, mul_comm]
  have h := raw.twist (fun u => (1-c*u)⁻¹)
  rw [twist_sh, eq] at h
  exact h

theorem split_V (q z c : F) (xs : List F) (reg : Regular q xs) (fits : Fits c xs) :
    Agree xs (sh (K q) (A q z c) (twist (phi c) (V q z))) (V q z) :=
  (split_L q z c (c-z) ((c-z)*(q-z*c)) xs reg fits).trans (L_uniform q z c xs fits)

/-- Reflect the cleared equation and multiply each variable by u/(1-cu).
Neither the argument nor the result involves division by u-c. -/
theorem reflected_Lhat (q z c δ ε : F) (xs : List F) (good : Good q xs) (fits : Fits c xs) :
    Agree xs (twist (fun u => u/(1-c*u)) (sharp (Lhat q z c δ ε)))
      (sh (K q) (sharp (V q z)) (D q z c δ ε)) := by
  let w := fun ys : List F => d q z c δ ε ys.length
  have raw : Agree xs (sharp (Lhat q z c δ ε))
      (sh (K q) (sharp (twist (fun u => u-c) (V q z))) (sharp w)) := by
    intro ys sub
    have gy := good.sublist sub
    rw [← sharp_sh q _ _ ys gy.nz]
    unfold sharp
    congr 1
    exact (finite_split q z c δ ε _ (gy.toRegular.inv gy.nz gy.dual)).symm
  have t := raw.twist (fun u => u/(1-c*u))
  rw [twist_sh] at t
  refine t.trans (Agree.sh ?_ ?_ _)
  · intro ys sub
    change prod _ ys * sharp _ ys = _
    rw [sharp_twist_sub c _ ys (good.sublist sub).nz]
    apply cancel_twists
    intro u hu
    have hn := good.nz u (sub.subset hu)
    have hf := fits u (sub.subset hu)
    field_simp
    rw [mul_comm u c, div_self hf]
  · have eq : sharp w = twist (fun u => u⁻¹) w := by
      funext ys
      simp only [sharp, twist, w, List.length_map]
    intro ys sub
    rw [eq, D]
    apply combine_twists
    intro u hu
    have hn := good.nz u (sub.subset hu)
    have hf := fits u (sub.subset hu)
    field_simp

theorem reflected_L (q z c δ ε : F) (xs : List F) (good : Good q xs)
    (fits : Fits c xs) (hnot : c ∉ xs) :
    Agree xs (twist (phi c) (sharp (L q z c δ ε)))
      (sh (K q) (sharp (V q z)) (D q z c δ ε)) := by
  refine Agree.trans ?_ (reflected_Lhat q z c δ ε xs good fits)
  intro ys sub
  have eq : sharp (L q z c δ ε) ys =
      twist (fun u => (1 - c*u⁻¹)⁻¹) (sharp (Lhat q z c δ ε)) ys :=
    sharp_twist _ _ _ ys (fun _ _ => rfl)
  change prod _ ys * sharp _ ys = _
  rw [eq]
  apply combine_twists
  intro u hu
  have hn := good.nz u (sub.subset hu)
  have hf := fits u (sub.subset hu)
  have hs : u-c ≠ 0 := sub_ne_zero.mpr fun e => hnot (e ▸ sub.subset hu)
  unfold phi
  rw [show 1 - c*u⁻¹ = (u-c)/u by field_simp]
  field_simp

/-- In the uniform case c may belong to the alphabet. -/
theorem reflected_V (q z c : F) (xs : List F) (good : Good q xs) (fits : Fits c xs) :
    Agree xs (twist (phi c) (sharp (V q z))) (sh (K q) (sharp (V q z)) (A q z c)) := by
  have h := reflected_Lhat q z c (c-z) ((c-z)*(q-z*c)) xs good fits
  rw [Lhat_uniform_twist] at h
  refine Agree.trans ?_ h
  intro ys sub
  symm
  change prod _ ys * sharp _ ys = _
  rw [sharp_twist_one_sub c _ ys (good.sublist sub).nz]
  apply combine_twists
  intro u hu
  have hn := good.nz u (sub.subset hu)
  have hf := fits u (sub.subset hu)
  unfold phi
  field_simp

end LW
