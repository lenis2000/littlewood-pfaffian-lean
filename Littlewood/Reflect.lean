module

public import Littlewood.Node
public import Littlewood.Bridge
public import Littlewood.Weights

@[expose] public section
/-!
Reflection of the shuffle on a finite alphabet. Inverting variables reverses
the kernel. We reflect the two linear twists before dividing by any column
factors, so a variable is allowed to equal the column parameter.
-/

namespace LW

open Littlewood (prod twist sh)
variable {F I J : Type} [Field F]

def K (q u v : F) : F := (u - q*v) / (u - v)

def sharp (f : List F → F) (xs : List F) : F :=
  prod (fun u => u⁻¹) xs * f (xs.map (fun u => u⁻¹))

theorem K_inv (q u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    K q u⁻¹ v⁻¹ = K q v u := by
  unfold K
  rw [← mul_div_mul_right _ _ (mul_ne_zero hu hv)]
  congr 1 <;> field_simp

theorem Regular.inv {q : F} {xs : List F} (reg : Regular q xs)
    (hn : ∀ u ∈ xs, u ≠ 0) (hq : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → u*v ≠ q) :
    Regular q (xs.map (fun u => u⁻¹)) := by
  refine ⟨reg.nodup.map inv_injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact sub_ne_zero.mpr fun e =>
      reg.one u hu (sub_eq_zero.mpr (inv_eq_one.mp e.symm).symm)
  · intro x hx y hy h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have huv : u ≠ v := fun e => h (congrArg Inv.inv e)
    have hu0 := hn u hu
    have hv0 := hn v hv
    have h0 := mul_ne_zero hu0 hv0
    constructor
    · rw [show 1 - u⁻¹*v⁻¹ = (u*v - 1)/(u*v) by field_simp]
      exact div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp (reg.pair u hu v hv huv).1).symm) h0
    · rw [show 1 - q*u⁻¹*v⁻¹ = (u*v - q)/(u*v) by field_simp]
      exact div_ne_zero (sub_ne_zero.mpr (hq u hu v hv huv)) h0

private theorem prod_transport (a : I → J) (b : J → F) (b' : I → F) (xs : List I)
    (hb : ∀ i ∈ xs, b (a i) = b' i) :
    prod b (xs.map a) = prod b' xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons, prod, prod, hb i List.mem_cons_self,
        ih (fun j hj => hb j (List.mem_cons_of_mem i hj))]

/-- Change the alphabet, with compatibility required only on the input
and on the ordered sublists that can occur in its shuffle. -/
theorem sh_transport (a : I → J) (B : J → J → F) (B' : I → I → F) (xs : List I)
    (hB : ∀ i ∈ xs, ∀ j ∈ xs, B (a i) (a j) = B' i j)
    (f g : List J → F) (f' g' : List I → F)
    (hf : ∀ ys : List I, ys.Sublist xs → f (ys.map a) = f' ys)
    (hg : ∀ ys : List I, ys.Sublist xs → g (ys.map a) = g' ys) :
    sh B f g (xs.map a) = sh B' f' g' xs := by
  induction xs generalizing f g f' g' with
  | nil =>
    rw [List.map_nil, sh, sh]
    exact congrArg₂ (· * ·) (hf [] (.refl _)) (hg [] (.refl _))
  | cons x xs ih =>
    have hT : ∀ i ∈ xs, ∀ j ∈ xs, B (a i) (a j) = B' i j :=
      fun i hi j hj => hB i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj)
    rw [List.map_cons, sh, sh]
    congr 1
    · apply ih hT
      · intro ys hy
        exact hf (x::ys) (hy.cons_cons x)
      · intro ys hy
        unfold twist
        rw [hg ys (hy.cons x)]
        congr 1
        apply prod_transport
        exact fun i hi => hB i (List.mem_cons_of_mem x (hy.subset hi)) x List.mem_cons_self
    · apply ih hT
      · intro ys hy
        unfold twist
        rw [hf ys (hy.cons x)]
        congr 1
        apply prod_transport
        exact fun i hi => hB x List.mem_cons_self i (List.mem_cons_of_mem x (hy.subset hi))
      · intro ys hy
        exact hg (x::ys) (hy.cons_cons x)

theorem sharp_sh (q : F) (f g : List F → F) (xs : List F) (hn : ∀ u ∈ xs, u ≠ 0) :
    sharp (sh (K q) f g) xs = sh (K q) (sharp g) (sharp f) xs := by
  have h := sh_transport (fun u : F => u⁻¹) (K q) (fun i j => K q j i) xs
    (fun i hi j hj => K_inv q i j (hn i hi) (hn j hj))
    f g (fun ys => f (ys.map (fun u => u⁻¹))) (fun ys => g (ys.map (fun u => u⁻¹)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [sharp, h, Littlewood.sh_flip]
  exact congrFun (Littlewood.twist_sh (K q) (fun u => u⁻¹)
    (fun ys => g (ys.map (fun u => u⁻¹))) (fun ys => f (ys.map (fun u => u⁻¹)))) xs

theorem sharp_twist (a b : F → F) (f : List F → F) (xs : List F)
    (h : ∀ u ∈ xs, a u⁻¹ = b u) :
    sharp (twist a f) xs = twist b (sharp f) xs := by
  unfold sharp twist
  rw [prod_transport _ a b xs h, mul_left_comm]

theorem sharp_twist_sub (c : F) (f : List F → F) (xs : List F)
    (hn : ∀ u ∈ xs, u ≠ 0) :
    sharp (twist (fun u => u-c) f) xs = twist (fun u => (1-c*u)/u) (sharp f) xs := by
  apply sharp_twist
  intro u hu
  have h := hn u hu
  field_simp

theorem sharp_twist_one_sub (c : F) (f : List F → F) (xs : List F)
    (hn : ∀ u ∈ xs, u ≠ 0) :
    sharp (twist (fun u => 1-c*u) f) xs = twist (fun u => (u-c)/u) (sharp f) xs := by
  apply sharp_twist
  intro u hu
  have h := hn u hu
  field_simp

theorem sharp_sharp (f : List F → F) (xs : List F) (hn : ∀ u ∈ xs, u ≠ 0) :
    sharp (sharp f) xs = f xs := by
  have hp : prod (fun u => u⁻¹) xs * prod (fun u => u) xs = 1 := by
    induction xs with
    | nil => simp [prod]
    | cons x xs ih =>
      rw [prod, prod, mul_mul_mul_comm, inv_mul_cancel₀ (hn x List.mem_cons_self),
          one_mul, ih (fun u hu => hn u (List.mem_cons_of_mem x hu))]
  unfold sharp
  rw [prod_transport _ _ (fun u => u) xs (fun u _ => inv_inv u), ← mul_assoc, hp, one_mul]
  simp [List.map_map]

end LW
