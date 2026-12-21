module

public import Littlewood.AbsoluteLimit

@[expose] public section
namespace LW
open Littlewood (sumOver splits prod twist)
variable {F : Type} [NormedField F]

/-- Total size of a signature, expressed in terms of its multiplicities. -/
def partSize : List ℕ → ℕ
  | [] => 0
  | _ :: ms => ms.sum + partSize ms

def weightedAbs (a : ℝ) (q : F) (cs : List (Column F)) (xs : List F) : ℝ :=
  sumOver (fun ms => a ^ partSize ms * ‖pathWeight cs ms * spin q (cs.map Prod.fst) ms xs‖)
    (compositions cs.length xs.length)

def weightedMass (a : ℝ) (q : F) (cs : List (Column F)) (xs : List F) : ℝ :=
  sumOver (fun ms => a ^ partSize ms * ‖pathWeight cs ms * pathF q (cs.map Prod.fst) ms xs‖)
    (compositions cs.length xs.length)

theorem weightedAbs_eq (a : ℝ) (q : F) (cs : List (Column F)) (xs : List F)
    (hq : q ≠ 1 ∨ xs = []) (hd : xs.Nodup) :
    weightedAbs a q cs xs = weightedMass a q cs xs := by
  apply Mass.sumCongr
  intro ms hm
  obtain ⟨he,hs⟩ := (mem_compositions _ _ _).mp hm
  rcases hq with hq|h
  · rw [pathF_eq_spin _ _ _ _ hq hd (by simpa only [List.length_map])]
  · subst xs
    suffices pathF q (cs.map Prod.fst) ms [] = spin q (cs.map Prod.fst) ms [] by rw [this]
    clear hm
    induction cs generalizing ms with
    | nil => cases ms <;> simp_all [pathF, spin, factors, sym, Littlewood.unitS]
    | cons c cs ih =>
      cases ms with
      | nil => simp at he
      | cons m ms =>
        simp at hs
        obtain ⟨rfl,hs⟩ := hs
        simp [pathF, spin, factors, Littlewood.sh, twist, prod,
          ih ms (Nat.succ.inj he) hs]
        have h := factors_length q (cs.map Prod.fst) ms (by simpa using Nat.succ.inj he)
        simp [List.length_eq_zero_iff.mp (h.trans hs)]

theorem weightedMass_nonneg (a : ℝ) (ha : 0 ≤ a) (q : F) (cs : List (Column F)) (xs : List F) :
    0 ≤ weightedMass a q cs xs := Mass.nonneg _
      (fun _ _ => mul_nonneg (pow_nonneg ha _) (norm_nonneg _))

theorem weightedMass_cons (a : ℝ) (ha : 0 ≤ a) (q : F) (c : Column F) (cs : List (Column F)) (xs : List F) :
    weightedMass a q (c :: cs) xs ≤
      sumOver (fun p : List F × List F =>
        colMass q c p.1 * (a ^ p.2.length * ‖prod (phi c.1) p.2‖) * crossMass q p * weightedMass a q cs p.2) (splits xs) := by
  unfold weightedMass
  rw [List.length_cons, compositions, Mass.flat]
  simp only [Mass.smap, pathWeight, List.map_cons, pathF, Littlewood.sh_subsets, Mass.scale]
  refine le_trans (b := sumOver (fun m => sumOver (fun ms =>
      sumOver (fun p : List F × List F =>
        if p.1.length = m then
          colMass q c p.1 * (a ^ p.2.length * ‖prod (phi c.1) p.2‖) * crossMass q p *
            (a ^ partSize ms * ‖pathWeight cs ms * pathF q (cs.map Prod.fst) ms p.2‖) else 0)
        (splits xs)) (compositions cs.length (xs.length - m))) (List.range (xs.length+1))) ?_ ?_
  · apply Mass.mono
    intro m _
    apply Mass.mono
    intro ms hm
    refine (mul_le_mul_of_nonneg_left (Mass.normSum _ _) (pow_nonneg ha _)).trans ?_
    rw [Mass.scale]
    apply Mass.mono
    intro p hp
    by_cases h : p.1.length = m
    · subst m
      have hsz := ((mem_compositions _ _ _).mp hm).2
      have hl := (Mass.info _ _ hp).1
      have hs : ms.sum = p.2.length := by omega
      simp only [partSize, hs, pow_add, ite_true, colMass, crossMass, twist, norm_mul]
      unfold K phi
      exact le_of_eq (by ac_rfl)
    · simp [h]
  · conv_lhs =>
      arg 1
      ext m
      rw [Mass.swap]
    rw [Mass.swap]
    apply Mass.mono
    intro p hp
    have e := (Mass.info xs p hp).1
    have sz : xs.length - p.1.length = p.2.length := by omega
    apply le_of_eq
    rw [← Mass.scale]
    conv_lhs =>
      arg 1
      ext m
      rw [show ∀ (b : Prop) [Decidable b] (l : List (List ℕ)) (f : List ℕ → ℝ),
          sumOver (fun i => if b then f i else 0) l = if b then sumOver f l else 0 by
            intro b _ l f; by_cases h : b <;> simp [h, Mass.zeros]]
    rw [Mass.pick, ite_eq_left (by omega), sz, Mass.scale]

end LW
