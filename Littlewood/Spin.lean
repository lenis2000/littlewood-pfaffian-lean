module

public import Littlewood.Singleton
public import Littlewood.ColumnPaths
public import Littlewood.LocalShuffle
public import Littlewood.ColumnSplit

@[expose] public section
/-! The decreasing-part symmetrization and its grouped column form. -/
namespace LW
open Littlewood (prod sumOver Agree)
variable {F : Type} [Field F]

/-- In eq:F every positive part crosses the first column. The zero
parts are last, and their variables stop in this column. -/
def factors (q : F) : List F → List ℕ → List (F → F)
  | c :: cs, m :: ms =>
      (factors q cs ms).map (fun w x => phi c x * w x) ++
        List.replicate m (fun x => (1-q)/(1-c*x))
  | _, _ => []

def spin (q : F) (cs : List F) (ms : List ℕ) : List F → F :=
  sym q (factors q cs ms)

def spinSum (q : F) (cs : List (Column F)) (xs : List F) : F :=
  sumOver (fun ms => pathWeight cs ms * spin q (cs.map Prod.fst) ms xs)
    (compositions cs.length xs.length)

theorem factors_length (q : F) (cs : List F) (ms : List ℕ) (hl : ms.length = cs.length) :
    (factors q cs ms).length = ms.sum := by
  induction cs generalizing ms with
  | nil => cases ms <;> simp_all [factors]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp [factors, ih ms hl, Nat.add_comm]

private theorem block_prod (q c : F) (xs : List F) :
    (xs.map (fun x => (1-q)/(1-c*x))).prod =
      (1-q)^xs.length * prod (fun x => (1-c*x)⁻¹) xs := by
  induction xs with
  | nil => simp [prod]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ, prod, div_eq_mul_inv]
    ring

private theorem block_agree (q c : F) (m : ℕ) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) :
    Agree xs (fun ys => if ys.length = m then
        poch q q m * prod (fun u => (1-c*u)⁻¹) ys else 0)
      (sym q (List.replicate m (fun x => (1-q)/(1-c*x)))) := by
  classical
  intro ys sub
  rw [sym_replicate _ _ _ _ (hd.sublist sub)]
  by_cases hm : ys.length = m
  · simp only [ite_eq_left hm]
    rw [qSym_eq q hq ys (hd.sublist sub), block_prod,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hq.symm)), hm]
  · simp only [ite_eq_right hm]

theorem pathF_eq_spin (q : F) (cs : List F) (ms : List ℕ) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) (hl : ms.length = cs.length) :
    pathF q cs ms xs = spin q cs ms xs := by
  induction cs generalizing ms xs with
  | nil => cases ms <;> simp_all [spin, pathF, factors, sym]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have tail : Agree xs (pathF q cs ms) (sym q (factors q cs ms)) :=
        fun ys sub => ih ms ys (hd.sublist sub) hl
      rw [pathF, spin, factors, sym_append, ← twist_sym]
      exact ((block_agree q c m xs hq hd).sh (tail.twist (phi c)) (K q)).atList

theorem spinSum_eq_paths (q : F) (cs : List (Column F)) (xs : List F)
    (hq : q ≠ 1) (hd : xs.Nodup) : spinSum q cs xs = paths q cs xs := by
  unfold spinSum paths
  generalize he : compositions cs.length xs.length = ls
  have hl : ∀ ms ∈ ls, ms.length = (cs.map Prod.fst).length := by
    intro ms hm
    rw [← he] at hm
    rw [List.length_map]
    exact ((mem_compositions _ _ _).mp hm).1
  clear he
  induction ls with
  | nil => rfl
  | cons m ms ih =>
    rw [sumOver, sumOver, pathF_eq_spin q _ _ _ hq hd (hl m List.mem_cons_self),
      ih (fun l h => hl l (List.mem_cons_of_mem m h))]

end LW
