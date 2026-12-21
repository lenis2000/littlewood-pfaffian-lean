module

public import Littlewood.Signature
public import Littlewood.SeriesSpecial

@[expose] public section
/-!
Zero-spin specialization, using the Hall–Littlewood permutation
normalization and the finite q-binomial definition of Rogers–Szegő.
The zero part is unweighted in Warnaar's product identity.
-/
namespace LW
open Littlewood (sumOver)
variable {F : Type} [Field F]

def rogersSzego (q t : F) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1),
    poch q q m / (poch q q j * poch q q (m-j)) * t^j

theorem H_zero_spin (q z : F) (m : ℕ) :
    poch q q m * H q z 0 m = rogersSzego q (-z) m := by
  have hz (j : ℕ) : poch (0 : F) q j = 1 := by simp [poch]
  rw [H, rogersSzego, Finset.mul_sum, ← Finset.sum_range_reflect
    (fun j => poch q q m / (poch q q j * poch q q (m-j)) * (-z)^j)]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [neg_zero, hz, one_mul, Nat.add_sub_cancel, Nat.sub_sub_self h]
  rw [← mul_assoc, ← mul_div_assoc, mul_one, mul_comm (poch q q j)]

def hallP (q : F) (ms : List ℕ) (xs : List F) : F :=
  (1-q)^xs.length / (ms.map (poch q q)).prod *
    (xs.permutations.map (fun ys => pairKernel q ys *
      (List.zipWith (fun (j : ℕ) (x : F) => x^j) (parts ms) ys).prod)).sum

private theorem var_zero_spin (q x : F) (k j : ℕ) (hj : j < k) :
    oneVar q (List.replicate k 0) j x = (1-q)*x^j := by
  simp [oneVar, hj, List.take_replicate, min_eq_left hj.le, phi]

private theorem factors_zero_spin (q : F) (k : ℕ) (js : List ℕ) (xs : List F)
    (hl : js.length = xs.length) (hb : Under k js) :
    (List.zipWith (oneVar q (List.replicate k 0)) js xs).prod =
      (1-q)^xs.length * (List.zipWith (fun j (x : F) => x^j) js xs).prod := by
  induction js generalizing xs with
  | nil => cases xs <;> simp_all
  | cons j js ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [List.zipWith_cons_cons, List.prod_cons, var_zero_spin q x k j (hb _ List.mem_cons_self),
          ih xs (Nat.succ.inj hl) (fun i hi => hb i (List.mem_cons_of_mem j hi)),
          List.length_cons, pow_succ, List.zipWith_cons_cons, List.prod_cons]
      ring

private theorem factorial_prod_ne (q : F) (ms : List ℕ) (hp : poch q q ms.sum ≠ 0) :
    (ms.map (poch q q)).prod ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨m,hm,he⟩ := List.mem_map.mp h
  exact poch_ne_of_le _ _ hp (List.le_sum_of_mem hm) he

theorem spin_zero_spin (q : F) (ms : List ℕ) (xs : List F) (hd : xs.Nodup)
    (hn : ms.sum = xs.length) (hp : poch q q xs.length ≠ 0) :
    spin q (List.replicate ms.length 0) ms xs = (ms.map (poch q q)).prod * hallP q ms xs := by
  rw [spin_eq_F _ _ _ _ hd List.length_replicate.symm hn, hallP, ← mul_assoc,
      mul_div_cancel₀ _ (factorial_prod_ne q ms (hn.symm ▸ hp)), ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ys hy
  have h := (List.mem_permutations.mp hy).length_eq
  simp only [permSummand, List.zipWith_map_left]
  rw [factors_zero_spin q ms.length (parts ms) ys ((parts_length ms).trans (hn.trans h.symm))
      (parts_under ms), h, mul_left_comm]

def hallCut (q z : F) (w₀ : ℕ → F) (k : ℕ) (xs : List F) : F :=
  sumOver (fun ms =>
    (match ms with
    | [] => 0
    | m :: rest => w₀ m * (rest.map (rogersSzego q (-z))).prod) * hallP q ms xs)
    (compositions (k+1) xs.length)

private theorem hall_tail_weight (q z : F) (ms : List ℕ) :
    pathWeight (List.replicate ms.length (uniformCol q z 0)) ms * (ms.map (poch q q)).prod =
      (ms.map (rogersSzego q (-z))).prod := by
  induction ms with
  | nil => simp [pathWeight]
  | cons m ms ih =>
    rw [List.length_cons, List.replicate_succ, pathWeight, List.map_cons, List.prod_cons,
        mul_mul_mul_comm, ih, List.map_cons, List.prod_cons, ← H_zero_spin]
    rw [mul_comm (poch _ _ m)]
    rfl

theorem spin_hall_cut (q z : F) (w w₀ : ℕ → F) (k : ℕ) (xs : List F) (hd : xs.Nodup)
    (hp : poch q q xs.length ≠ 0) (hw : ∀ m, poch q q m ≠ 0 → w m * poch q q m = w₀ m) :
    spinSum q ((0,w) :: List.replicate k (uniformCol q z 0)) xs = hallCut q z w₀ k xs := by
  rw [spinSum, hallCut, List.length_cons, List.length_replicate, List.map_cons,
      List.map_replicate]
  generalize h : compositions _ _ = ls
  have hm : ∀ ms ∈ ls, ms.length = k+1 ∧ ms.sum = xs.length := by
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
      have hl' := Nat.succ.inj hl
      have hp' := poch_ne_of_le q q hp ((Nat.le_add_right m ms.sum).trans hn.le)
      have e := spin_zero_spin q (m::ms) xs hd hn hp
      rw [hl, List.replicate_succ, List.map_cons, List.prod_cons] at e
      rw [sumOver, sumOver, ih ht, pathWeight]
      have wt := hall_tail_weight q z ms
      dsimp only [uniformCol] at *
      rw [e, ← mul_assoc, mul_mul_mul_comm, hw m hp', ← hl', wt]

open MvPowerSeries
variable {σ k : Type} [Field k] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F] [Infinite F]
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)
local notation "ι" => algebraMap (MvPowerSeries σ k) F

/-- Warnaar's product, with no Rogers–Szegő weight at zero. -/
theorem warnaar (q z : k) (idx : List σ) (hd : idx.Nodup) (hp : poch q q idx.length ≠ 0) :
    let xs := idx.map (fun i => ι (X i))
    SeriesLimit σ k (fun n => hallCut (e q) (e z) (fun _ => 1) n xs)
      ((xs.map (fun u => (1-e z*u)/(1-u))).prod * pairProd (productK (e q)) xs) := by
  let xs : List F := idx.map (fun i => ι (X i))
  have hc : coord (σ := σ) (F := F) (0 : k) = fun i => ι (X i) := by
    funext i
    simp [coord, scalar]
  have h := formal_four_free (F := F) q z 0 0 0 0 [] idx hd (by simp) hp (by simp)
  have g := good_coord_free (F := F) q 0 idx hd (by simp)
  rw [hc] at g
  have hp' : poch (e q) (e q) xs.length ≠ 0 := by
    rw [show xs.length = idx.length from List.length_map _, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have he (n : ℕ) : spinSum (e q) (boundaryCol (e q) (e z) 0 0 0 ::
        List.replicate n (uniformCol (e q) (e z) 0)) xs =
      hallCut (e q) (e z) (fun _ => 1) n xs := by
    apply spin_hall_cut _ _ _ _ _ _ g.nodup hp'
    intro m hm
    rw [div_mul_cancel₀ _ hm, d_poch]
    simp
  unfold xs at he
  simp only [map_zero, tailCols, List.map_nil, List.nil_append, List.map_replicate,
      hc, he, L_stable _ _ _ g.toRegular] at h
  exact h

/-- In the uniform identity the zero parts also carry a Rogers–Szegő factor. -/
theorem uniform_hall (q z : k) (idx : List σ) (hd : idx.Nodup) (hp : poch q q idx.length ≠ 0) :
    let xs := idx.map (fun i => ι (X i))
    SeriesLimit σ k (fun n => hallCut (e q) (e z) (rogersSzego (e q) (-e z)) n xs)
      (V (e q) (e z) xs) := by
  let xs : List F := idx.map (fun i => ι (X i))
  have hc : coord (σ := σ) (F := F) (0 : k) = fun i => ι (X i) := by
    funext i
    simp [coord, scalar]
  have h := formal_uniform_free (F := F) q z 0 0 [] idx hd (by simp) hp (by simp)
  have g := good_coord_free (F := F) q 0 idx hd (by simp)
  rw [hc] at g
  have hp' : poch (e q) (e q) xs.length ≠ 0 := by
    rw [show xs.length = idx.length from List.length_map _, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have he (n : ℕ) : spinSum (e q) (uniformCol (e q) (e z) 0 ::
        List.replicate n (uniformCol (e q) (e z) 0)) xs =
      hallCut (e q) (e z) (rogersSzego (e q) (-e z)) n xs := by
    apply spin_hall_cut _ _ _ _ _ _ g.nodup hp'
    intro m _
    rw [mul_comm, H_zero_spin]
  unfold xs at he
  simp only [map_zero, tailCols, List.map_nil, List.nil_append, List.map_cons, List.map_replicate,
      hc, he] at h
  exact h

end LW
