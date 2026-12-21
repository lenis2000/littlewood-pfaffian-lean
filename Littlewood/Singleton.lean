module

public import Littlewood.QSym
public import Littlewood.Symmetry

@[expose] public section
/-! Permutation sums as ordered shuffles of singleton weights. -/
namespace LW
open Littlewood (sh twist unitS shift)

variable {F : Type} [Field F]

def single (w : F → F) : List F → F
  | [x] => w x
  | _ => 0

def sym (q : F) : List (F → F) → List F → F
  | [] => unitS
  | w :: ws => sh (K q) (sym q ws) (single w)

theorem single_perm (w : F → F) {xs ys : List F} (perm : xs.Perm ys) :
    single w xs = single w ys := by
  induction perm with
  | nil => rfl
  | @cons x a b h _ =>
    have same := h.length_eq
    cases a <;> cases b <;> simp_all [single]
  | swap => rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem sym_perm (q : F) (ws : List (F → F)) {xs ys : List F} (perm : xs.Perm ys) :
    sym q ws xs = sym q ws ys := by
  induction ws generalizing xs ys with
  | nil =>
    have same := perm.length_eq
    cases xs <;> cases ys <;> simp_all [sym, unitS]
  | cons w ws ih =>
    exact Littlewood.sh_perm (K q) (sym q ws) (single w) ih (single_perm w) perm

theorem twist_single (p w : F → F) :
    twist p (single w) = single (fun x => p x * w x) := by
  funext xs
  match xs with
  | [] => simp [twist, single]
  | [x] => simp [twist, single, Littlewood.prod]
  | x :: y :: ys => simp [twist, single]

theorem twist_sym (q : F) (p : F → F) (ws : List (F → F)) :
    twist p (sym q ws) = sym q (ws.map (fun w x => p x * w x)) := by
  induction ws with
  | nil =>
    funext xs
    cases xs <;> simp [twist, sym, unitS, Littlewood.prod]
  | cons w ws ih =>
    rw [sym, Littlewood.twist_sh, twist_single, ih, List.map_cons, sym]

theorem sym_append (q : F) (ws vs : List (F → F)) :
    sym q (ws ++ vs) = sh (K q) (sym q vs) (sym q ws) := by
  induction ws with
  | nil => exact (Littlewood.sh_one _ _).symm
  | cons w ws ih =>
    rw [List.cons_append, sym, ih, Littlewood.sh_assoc, sym]

private theorem sh_shift_single (q : F) (f : List F → F) (w : F → F) (x : F)
    (xs : List F) : sh (K q) f (shift x (single w)) xs = f xs * w x := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih =>
    have h : twist (fun t => K q t y) (shift x (single w)) = shift x (single w) := by
      funext ts
      cases ts <;> simp [twist, shift, single, Littlewood.prod]
    have z : shift y (shift x (single w)) = fun _ => 0 := rfl
    rw [sh, h, z, Littlewood.sh_zero_right, add_zero, ih]
    rfl

variable [DecidableEq F]

theorem sh_single (q : F) (f : List F → F) (w : F → F)
    (xs : List F) (hd : xs.Nodup) :
    sh (K q) f (single w) xs = ∑ x ∈ xs.toFinset,
      w x * ((xs.erase x).map (K q x)).prod * f (xs.erase x) := by
  induction xs generalizing f w with
  | nil => simp [sh, single]
  | cons x xs ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hd
    rw [sh, twist_single, sh_shift_single, ih _ _ hd, List.toFinset_cons,
        Finset.sum_insert (by simpa using hx), List.erase_cons_head, add_comm]
    congr 1
    · rw [twist, prod_eq]
      ring
    · apply Finset.sum_congr rfl
      intro y hy
      have hxy : x ≠ y := fun e => hx (e.symm ▸ List.mem_toFinset.mp hy)
      rw [List.erase_cons_tail (by simpa using hxy), List.map_cons, List.prod_cons, shift]
      ring

theorem sym_cons (q : F) (w : F → F) (ws : List (F → F))
    (xs : List F) (hd : xs.Nodup) :
    sym q (w :: ws) xs = ∑ x ∈ xs.toFinset,
      w x * ((xs.erase x).map (K q x)).prod * sym q ws (xs.erase x) :=
  sh_single q (sym q ws) w xs hd

theorem sym_replicate (q : F) (m : ℕ) (w : F → F) (xs : List F) (hd : xs.Nodup) :
    sym q (List.replicate m w) xs =
      if xs.length = m then qSym q xs * (xs.map w).prod else 0 := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [sym, unitS]
  | succ m ih =>
    rw [List.replicate_succ, sym_cons q w _ xs hd]
    by_cases he : xs.length = m+1
    · have hn : xs ≠ [] := by intro h; simp [h] at he
      rw [ite_eq_left he, qSym_step q xs hn, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hm := List.mem_toFinset.mp hx
      have hl : (xs.erase x).length = m := Nat.succ.inj ((List.length_erase_add_one hm).trans he)
      rw [ih _ (hd.erase x), ite_eq_left hl, ((List.perm_cons_erase hm).map w).prod_eq,
        List.map_cons, List.prod_cons]
      ring
    · rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro x hx
      have hl : (xs.erase x).length ≠ m := fun e =>
        he ((List.length_erase_add_one (List.mem_toFinset.mp hx)).symm.trans (congrArg Nat.succ e))
      rw [ih _ (hd.erase x), ite_eq_right hl, mul_zero]

end LW
