module

public import Littlewood.ColumnSplit
public import Littlewood.LocalChain

@[expose] public section
/-!
The inverse and the bounded identity restricted to a fixed alphabet.
The separating column is chosen from the alphabet *after* reflection.
For the singleton [-1] the two terms cancel directly.
-/
namespace LW
open Littlewood (Agree sh unitS twist chain twists prod)
variable {F : Type} [Field F] [Infinite F]

omit [Infinite F] in
private theorem contains_zero_factor (p : F → F) (xs : List F) (c : F)
    (hc : c ∈ xs) (hp : p c = 0) : prod p xs = 0 := by
  induction xs with
  | nil => simp at hc
  | cons i xs ih =>
    rw [Littlewood.prod]
    rcases List.mem_cons.mp hc with rfl | h
    · rw [hp, zero_mul]
    · rw [ih h, mul_zero]

theorem inverse_left (q z : F) (xs : List F) (good : Good q xs) :
    Agree xs (sh (K q) (sharp (V q z)) (V q z)) unitS := by
  intro ys hy
  have hg := good.sublist hy
  by_cases h : ∃ c ∈ ys, c ≠ -1
  · obtain ⟨c,hc,hm⟩ := h
    have fits : Fits c ys := by
      intro u hu
      by_cases e : u = c
      · subst u
        have h₁ := hg.one c hc
        have h₂ : 1+c ≠ 0 := by
          intro eq
          apply hm
          exact eq_neg_of_add_eq_zero_left ((add_comm c 1).trans eq)
        rw [show 1-c*c = (1-c)*(1+c) by ring]
        exact mul_ne_zero h₁ h₂
      exact (hg.pair c hc u hu (Ne.symm e)).1
    have left := split_V q z c ys hg.toRegular fits
    have right := reflected_V q z c ys hg fits
    have fixed : Agree ys
        (twist (phi c) (sh (K q) (sharp (V q z)) (V q z)))
        (sh (K q) (sharp (V q z)) (V q z)) := by
      rw [Littlewood.twist_sh]
      refine (right.sh (Agree.refl _ _) (K q)).trans ?_
      rw [Littlewood.sh_assoc]
      exact (Agree.refl _ _).sh left (K q)
    have he := fixed.atList.symm
    rw [Littlewood.twist, contains_zero_factor _ _ c hc (by simp [phi]), zero_mul] at he
    rw [he]
    cases ys with
    | nil => simp at hc
    | cons => rfl
  · have allneg : ∀ c ∈ ys, c = -1 := fun c hc => by
      by_contra hn
      exact h ⟨c,hc,hn⟩
    cases ys with
    | nil => simp [sh, unitS, sharp, prod]
    | cons i ys =>
      have hi := allneg i (by simp)
      cases ys with
      | nil =>
        subst i
        simp [sh, prod, unitS, Littlewood.shift, sharp, twist]
      | cons j js =>
        have hj := allneg j (by simp)
        exact False.elim ((List.nodup_cons.mp hg.nodup).1 (by simp [hi,hj]))

theorem inverse_right (q z : F) (xs : List F) (good : Good q xs) :
    Agree xs (sh (K q) (V q z) (sharp (V q z))) unitS := by
  apply Littlewood.sh_cancel_local _ _ _ (V q z) (V_nil q z)
  rw [Littlewood.sh_assoc, Littlewood.one_sh]
  have h := (Agree.refl xs (V q z)).sh (inverse_left q z xs good) (K q)
  rw [Littlewood.sh_one] at h
  exact h

/-- No inversion of the variables is needed for the finite remainder. -/
theorem remainder (q z c δ ε : F) (cs xs : List F) (reg : Regular q xs)
    (hc : Fits c xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    Agree xs (L q z c δ ε)
      (sh (K q) (sh (K q) (D q z c δ ε)
        (twist (phi c) (chain (K q) phi (A q z) cs unitS)))
        (twist (phi c) (twists phi cs (V q z)))) :=
  Littlewood.finite_remainder_local _ _ _ _ _ _ c cs
    (fun s hs => split_V q z s xs reg (hcs s hs)) (split_L q z c δ ε xs reg hc)

/-- Two free ends, with any number of intervening uniform columns. -/
theorem bounded_columns (q z l δ ε r δ' ε' : F) (cs xs : List F)
    (good : Good q xs) (hl : Fits l xs) (hr : Fits r xs) (hne : r ∉ xs)
    (hcs : ∀ s ∈ cs, Fits s xs) :
    Agree xs
      (sh (K q) (D q z l δ ε)
        (twist (phi l) (chain (K q) phi (A q z) cs (D q z r δ' ε'))))
      (sh (K q) (L q z l δ ε)
        (twist (phi l) (twists phi cs (twist (phi r) (sharp (L q z r δ' ε')))))) :=
  Littlewood.bounded_local _ _ _ _ _ _ _ _ _ l r cs
    (fun s hs => split_V q z s xs good.toRegular (hcs s hs))
    (inverse_right q z xs good) (split_L q z l δ ε xs good.toRegular hl)
    (reflected_L q z r δ' ε' xs good hr hne)

/-- All columns uniform, including a list of length one. -/
theorem uniform_columns (q z : F) (cs xs : List F)
    (good : Good q xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    Agree xs (chain (K q) phi (A q z) cs unitS)
      (sh (K q) (V q z) (twists phi cs (sharp (V q z)))) :=
  Littlewood.uniform_local _ _ _ _ _ cs
    (fun s hs => split_V q z s xs good.toRegular (hcs s hs))
    (inverse_right q z xs good)

theorem uniform_perm (q z : F) (cs ds xs : List F) (e : cs.Perm ds)
    (good : Good q xs) (hcs : ∀ s ∈ cs, Fits s xs) :
    Agree xs (chain (K q) phi (A q z) cs unitS) (chain (K q) phi (A q z) ds unitS) :=
  Littlewood.uniform_symmetry_local _ _ _ _ _ e
    (fun s hs => split_V q z s xs good.toRegular (hcs s hs))
    (inverse_right q z xs good)

end LW
