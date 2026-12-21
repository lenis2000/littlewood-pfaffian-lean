module

public import Littlewood.LocalShuffle

@[expose] public section
/-! Column identities restricted to a fixed alphabet and all its sublists. -/

namespace Littlewood

variable {X C R : Type} [Scalar R] {xs : List X}

theorem Agree.chain {f g : Series X R} (a : Agree xs f g)
    (K : X → X → R) (p : C → X → R) (A : C → Series X R) (cs : List C) :
    Agree xs (Littlewood.chain K p A cs f) (Littlewood.chain K p A cs g) := by
  induction cs with
  | nil => exact a
  | cons c cs ih => exact (Agree.refl xs (A c)).sh (ih.twist (p c)) K

theorem telescope_local (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V : Series X R) (cs : List C) (split : ∀ c ∈ cs, Agree xs (sh K (A c) (twist (p c) V)) V)
    (z : Series X R) :
    Agree xs (chain K p A cs (sh K V z)) (sh K V (twists p cs z)) := by
  induction cs with
  | nil => exact Agree.refl _ _
  | cons c cs ih =>
    rw [chain, twists]
    have tail := ih (fun d hd => split d (List.mem_cons_of_mem c hd))
    refine ((Agree.refl xs (A c)).sh (tail.twist (p c)) K).trans ?_
    rw [twist_sh, ← sh_assoc]
    exact (split c (by simp)).sh (Agree.refl _ _) K

theorem uniform_local (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W : Series X R) (cs : List C) (split : ∀ c ∈ cs, Agree xs (sh K (A c) (twist (p c) V)) V)
    (inv : Agree xs (sh K V W) unitS) :
    Agree xs (chain K p A cs unitS) (sh K V (twists p cs W)) :=
  (inv.symm.chain K p A cs).trans (telescope_local K p A V cs split W)

theorem uniform_symmetry_local (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W : Series X R) {cs ds : List C} (perm : cs.Perm ds)
    (split : ∀ c ∈ cs, Agree xs (sh K (A c) (twist (p c) V)) V)
    (inv : Agree xs (sh K V W) unitS) :
    Agree xs (chain K p A cs unitS) (chain K p A ds unitS) := by
  refine (uniform_local K p A V W cs split inv).trans ?_
  rw [twists_perm p W perm]
  exact (uniform_local K p A V W ds (fun c h => split c (perm.mem_iff.mpr h)) inv).symm

theorem bounded_local (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V W D E L J : Series X R) (l r : C) (cs : List C)
    (split : ∀ c ∈ cs, Agree xs (sh K (A c) (twist (p c) V)) V)
    (inv : Agree xs (sh K V W) unitS)
    (left : Agree xs (sh K D (twist (p l) V)) L)
    (right : Agree xs (twist (p r) J) (sh K W E)) :
    Agree xs (sh K D (twist (p l) (chain K p A cs E)))
      (sh K L (twist (p l) (twists p cs (twist (p r) J)))) := by
  have end_eq : Agree xs (sh K V (twist (p r) J)) E := by
    refine ((Agree.refl xs V).sh right K).trans ?_
    rw [← sh_assoc]
    refine (inv.sh (Agree.refl xs E) K).trans ?_
    rw [one_sh]
    exact Agree.refl _ _
  have mid := (end_eq.symm.chain K p A cs).trans
    (telescope_local K p A V cs split (twist (p r) J))
  refine ((Agree.refl xs D).sh (mid.twist (p l)) K).trans ?_
  rw [twist_sh, ← sh_assoc]
  exact left.sh (Agree.refl _ _) K

theorem finite_remainder_local (K : X → X → R) (p : C → X → R) (A : C → Series X R)
    (V D L : Series X R) (l : C) (cs : List C)
    (split : ∀ c ∈ cs, Agree xs (sh K (A c) (twist (p c) V)) V)
    (left : Agree xs (sh K D (twist (p l) V)) L) :
    Agree xs L (sh K (sh K D (twist (p l) (chain K p A cs unitS)))
      (twist (p l) (twists p cs V))) := by
  have fix_tail : Agree xs (chain K p A cs V) V := by
    clear left
    induction cs with
    | nil => exact Agree.refl _ _
    | cons c cs ih =>
      have tail := ih (fun d hd => split d (List.mem_cons_of_mem c hd))
      exact ((Agree.refl xs (A c)).sh (tail.twist (p c)) K).trans (split c (by simp))
  rw [sh_assoc, ← twist_sh, ← separate_tail]
  exact left.symm.trans ((Agree.refl xs D).sh (fix_tail.symm.twist (p l)) K)

end Littlewood
