module

public import Littlewood.SeriesSpecial

@[expose] public section
/-! Gavrilova's formulas with the parity restriction on the summation set.
No cancellation by the common odd scalar is needed in this formulation. -/
namespace LW
open Littlewood (sumOver)
variable {F : Type} [Field F]

/-- The initial case of the column recurrence, with H₋₁ taken as zero. -/
theorem H_rec_initial (q z c : F) (hq : 1-q ≠ 0) :
    (1-q) * H q z c 1 = (1-z)*(1+c)*H q z c 0 := by
  have h := Hnorm_eq_poch_mul_H q z c 1 (by simpa [poch_succ] using hq)
  simpa [poch_succ] using h.symm

def gavAllowed (p : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms => decide (m % 2 = p ∧ ∀ j ∈ ms, j % 2 = 0)

def gavWeight (q l γ : F) (p : ℕ) (cs : List F) : List ℕ → F
  | [] => 0
  | m :: ms => (if p = 0 then
      poch (l^2/γ) (q^2) (m/2) * poch (γ*q) (q^2) (m/2)
    else poch (l^2/γ*q) (q^2) (m/2) * poch (γ*q^2) (q^2) (m/2)) / poch q q m *
      (List.zipWith (fun c j => poch (c^2) (q^2) (j/2) / poch (q^2) (q^2) (j/2)) cs ms).prod

def gavSum (q l γ : F) (p : ℕ) (cs xs : List F) : F :=
  sumOver (fun ms => gavWeight q l γ p cs ms * spin q (l :: cs) ms xs)
    ((compositions (cs.length+1) xs.length).filter (gavAllowed p))

private theorem gav_tail (q : F) (cs : List F) (ms : List ℕ) (hl : ms.length = cs.length) :
    pathWeight (cs.map (fun c => (c, gammaH q c))) ms =
    if ∀ j ∈ ms, j % 2 = 0 then
      (List.zipWith (fun c j => poch (c^2) (q^2) (j/2) / poch (q^2) (q^2) (j/2)) cs ms).prod
    else 0 := by
  induction cs generalizing ms with
  | nil => have h := List.length_eq_zero_iff.mp hl; subst ms; simp [pathWeight]
  | cons c cs ih =>
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      rw [List.map_cons, pathWeight, ih ms (Nat.succ.inj hl), List.zipWith_cons_cons,
        List.prod_cons]
      simp only [gammaH, List.forall_mem_cons]
      split_ifs <;> simp_all

private theorem gav_tail_even (ms : List ℕ) (h : ∀ j ∈ ms, j % 2 = 0) : ms.sum % 2 = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨he,ht⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons, Nat.add_mod, he, ih ht]

theorem gamma_restricted (q l γ : F) (p : ℕ) (cs xs : List F) (hp : xs.length % 2 = p) :
    spinSum q ((l, fun m => gammaD q l γ m / poch q q m) ::
      cs.map (fun c => (c, gammaH q c))) xs = gavSum q l γ p cs xs := by
  simp only [spinSum, gavSum, List.length_cons, List.length_map, List.map_cons,
      List.map_map, Function.comp_def, show cs.map (fun x => x) = cs from List.map_id _]
  generalize h : compositions _ _ = ls
  have hm : ∀ ms ∈ ls, ms.length = cs.length+1 ∧ ms.sum = xs.length := by
    intro ms hms
    exact (mem_compositions _ _ _).mp (h.symm ▸ hms)
  clear h
  induction ls with
  | nil => rfl
  | cons ms ls ih =>
    obtain ⟨⟨hl,hn⟩,ht⟩ := List.forall_mem_cons.mp hm
    cases ms with
    | nil => simp at hl
    | cons m ms =>
      rw [sumOver, List.filter_cons, pathWeight, gav_tail q cs ms (Nat.succ.inj hl)]
      by_cases h : ∀ j ∈ ms, j % 2 = 0
      · have he : m % 2 = p := by
          rw [← hn, List.sum_cons, Nat.add_mod, gav_tail_even ms h, Nat.add_zero,
            Nat.mod_mod] at hp
          exact hp
        rw [ite_eq_left h, ite_eq_left (by rw [gavAllowed, decide_eq_true_eq]; exact ⟨he,h⟩), sumOver,
          gavWeight, ih ht]
        simp only [gammaD, he]
      · rw [ite_eq_right h, ite_eq_right (by rw [gavAllowed, decide_eq_true_eq]; exact fun e => h e.2),
          mul_zero, zero_mul, zero_add, ih ht]

variable {σ k : Type} [Field k] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F] [Infinite F]
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

theorem formal_gav_even (q l γ s : k) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (he : idx.length % 2 = 0) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) (hγ : γ ≠ 0) :
    SeriesLimit σ k (fun n => gavSum (e q) (e l) (e γ) 0
      (tailCols (σ := σ) cs s n) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => (1-e l*u)⁻¹)).prod * pairProd (prefKernel (e q)) xs *
        pf (gavBulk (e q) (e l) (e γ)) xs) := by
  have h := formal_gamma (F := F) q l γ s cs idx hd hs2 hp fit hγ
  have h' : (idx.map (coord (F := F) s)).length % 2 = 0 := by simpa using he
  simp only [gamma_restricted _ _ _ _ _ _ h', bordered_even _ _ _ h'] at h
  exact h

theorem formal_gav_odd (q l γ s : k) (cs : List k) (idx : List σ)
    (hd : idx.Nodup) (he : idx.length % 2 = 1) (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) (hγ : γ ≠ 0) :
    SeriesLimit σ k (fun n => gavSum (e q) (e l) (e γ) 1
      (tailCols (σ := σ) cs s n) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => (1-e l*u)⁻¹)).prod * pairProd (prefKernel (e q)) xs *
        W (fun _ => 1) (pf (gavBulk (e q) (e l) (e γ))) xs) := by
  have h := formal_gamma (F := F) q l γ s cs idx hd hs2 hp fit hγ
  have h' : (idx.map (coord (F := F) s)).length % 2 = 1 := by simpa using he
  simp only [gamma_restricted _ _ _ _ _ _ h', bordered_odd _ _ _ h'] at h
  exact h

end LW
