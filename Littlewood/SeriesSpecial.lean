module

public import Littlewood.FreeCoordinates
public import Littlewood.SpecialPf

@[expose] public section
/-! Explicit boundary and bulk weights in four formal specializations. -/
namespace LW
open MvPowerSeries
open Littlewood (Agree)
variable {F : Type} [Field F]

private theorem reweight (q : F) (w v : F → ℕ → F) (cs xs : List F)
    (h : ∀ c m, m ≤ xs.length → w c m = v c m) :
    Agree xs (paths q (cs.map (fun c => (c, w c))))
      (paths q (cs.map (fun c => (c, v c)))) := by
  induction cs with
  | nil => exact Agree.refl _ _
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, funext (paths_cons q c (w c) _),
      funext (paths_cons q c (v c) _)]
    refine Agree.sh ?_ (ih.twist _) _
    intro ys hy
    simp only [h c _ hy.length_le]

private theorem reweight_tail (q z l : F) (w : ℕ → F) (v : F → ℕ → F) (cs xs : List F)
    (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0)
    (h : ∀ c m, poch q q m ≠ 0 → H q z c m = v c m) :
    spinSum q ((l,w) :: cs.map (uniformCol q z)) xs =
      spinSum q ((l,w) :: cs.map (fun c => (c, v c))) xs := by
  rw [spin_paths _ _ _ hp hd, spin_paths _ _ _ hp hd, paths_cons, paths_cons]
  have tail := reweight q (H q z) v cs xs
    (fun c m hm => h c m (poch_ne_of_le _ _ hp hm))
  exact ((Agree.refl xs _).sh (tail.twist (phi l)) _).atList

def gammaD (q l γ : F) (m : ℕ) : F :=
  if m % 2 = 0 then poch (l^2/γ) (q^2) (m/2) * poch (γ*q) (q^2) (m/2)
  else poch (l^2/γ*q) (q^2) (m/2) * poch (γ*q^2) (q^2) (m/2)

def gammaH (q c : F) (m : ℕ) : F :=
  if m % 2 = 0 then poch (c^2) (q^2) (m/2) / poch (q^2) (q^2) (m/2) else 0

private theorem d_as_gamma (q l γ : F) (hγ : γ ≠ 0) :
    d q 1 l l (gavEps q l γ) = gammaD q l γ := by
  funext m
  unfold gammaD
  split
  · exact (congrArg (d q 1 l l (gavEps q l γ)) (show m = 2*(m/2) by omega)).trans
      (d_gamma_even _ _ _ hγ _)
  · exact (congrArg (d q 1 l l (gavEps q l γ)) (show m = 2*(m/2)+1 by omega)).trans
      (d_gamma_odd _ _ _ hγ _)

private theorem H_as_gamma (q c : F) (m : ℕ) (h : poch q q m ≠ 0) :
    H q 1 c m = gammaH q c m := by
  unfold gammaH
  split
  · have he : m = 2*(m/2) := by omega
    exact (congrArg (H q 1 c) he).trans (H_one_even _ _ _ (by rwa [← he]))
  · have he : m = 2*(m/2)+1 := by omega
    exact (congrArg (H q 1 c) he).trans (H_one_odd _ _ _ (by rwa [← he]))

variable {σ k : Type} [Field k] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F] [Infinite F]
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

theorem formal_main (q z l s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      ((e l, fun m => poch (e z * e l) (e q) m / poch (e q) (e q) m) ::
        (tailCols (σ := σ) cs s n).map (uniformCol (e q) (e z))) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => (1-e z*u)/((1-u)*(1-e l*u)))).prod *
        pairProd (prefKernel (e q)) xs * bordered (mainBulk (e q) (e l)) (fun _ => 1-e l) xs) := by
  have h := formal_four_free (F := F) q z l 0 0 s cs idx hd hs2 hp fit
  have hw : boundaryCol (e q) (e z) (e l) 0 0 =
      (e l, fun m => poch (e z * e l) (e q) m / poch (e q) (e q) m) := by
    simp only [boundaryCol, d_poch, poch]
  simp only [map_zero, hw, L_main] at h
  exact h

theorem formal_gamma (q l γ s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) (hγ : γ ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      ((e l, fun m => gammaD (e q) (e l) (e γ) m / poch (e q) (e q) m) ::
        (tailCols (σ := σ) cs s n).map (fun c => (c, gammaH (e q) c))) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => (1-e l*u)⁻¹)).prod * pairProd (prefKernel (e q)) xs *
        bordered (gavBulk (e q) (e l) (e γ)) (fun _ => 1) xs) := by
  have h := formal_four_free (F := F) q 1 l l (gavEps q l γ) s cs idx hd hs2 hp fit
  have reg := good_coord_free (F := F) q s idx hd hs2
  have he : e (gavEps q l γ) = gavEps (e q) (e l) (e γ) := by
    simp [gavEps, map_div₀]
  have hγ' := (map_ne_zero_iff e (e).injective).mpr hγ
  have hp' : poch (e q) (e q) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  simp only [map_one, he, L_gamma _ _ _ _ reg.one, boundaryCol, d_as_gamma _ _ _ hγ',
    reweight_tail _ 1 _ _ _ _ _ reg.nodup hp' (H_as_gamma (e q))] at h
  exact h

theorem formal_fg (a l θ s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch (a^2) (a^2) idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0)
    (hθ : θ ≠ 0) (ha : 1+a ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e a^2)
      ((e l, fun m => poch (-e θ*e a) (e a) m * poch (-(e l/e θ)) (e a) m /
        poch (e a^2) (e a^2) m) ::
        (tailCols (σ := σ) cs s n).map (fun c => (c, fun m =>
          poch (-c) (e a) m / poch (e a) (e a) m))) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => (1+e a)/(1-u))).prod * pairProd (prefKernel (e a^2)) xs *
        bordered (fgBulk (e a) (e l) (e θ)) (fgBorder (e a) (e l) (e θ)) xs) := by
  have h := formal_four_free (F := F) (a^2) (-a) l (deltaTheta (-a) l θ)
    (epsTheta (a^2) (-a) l θ) s cs idx hd hs2 hp fit
  have hθ' := (map_ne_zero_iff e (e).injective).mpr hθ
  have ha' : 1+e a ≠ 0 := by
    simpa using (map_ne_zero_iff e (e).injective).mpr ha
  have fit' := fits_coord (F := F) l s idx (fit l List.mem_cons_self)
  have hp' : poch (e a^2) (e a^2) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_pow, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have he : e (epsTheta (a^2) (-a) l θ) = epsTheta (e a^2) (-e a) (e l) (e θ) := by
    simp [epsTheta, deltaTheta, map_div₀]
  have hd' : e (deltaTheta (-a) l θ) = deltaTheta (-e a) (e l) (e θ) := by
    simp [deltaTheta, map_div₀]
  simp only [map_pow, map_neg, he, hd', L_fg _ _ _ _ hθ' ha' fit', boundaryCol,
    d_fg _ _ _ hθ', reweight_tail _ _ _ _ _ _ _ (hd.map (coord_inj s hs2)) hp'
      (H_neg (e a))] at h
  exact h

theorem formal_product (q l s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs2 : 1-s^2 ≠ 0)
    (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    SeriesLimit σ k (fun n => spinSum (e q)
      ((e l :: tailCols (σ := σ) cs s n).map (fun c => (c, fun m =>
        poch (-c) (e q) m / poch (e q) (e q) m))) (idx.map (coord s)))
      (let xs := idx.map (coord (F := F) s)
       (xs.map (fun u => 1/(1-u))).prod * pairProd (productK (e q)) xs) := by
  have h := formal_uniform_free (F := F) q 0 l s cs idx hd hs2 hp fit
  have reg := good_coord_free (F := F) q s idx hd hs2
  have hp' : poch (e q) (e q) (idx.map (coord (F := F) s)).length ≠ 0 := by
    rw [List.length_map, ← map_poch]
    exact (map_ne_zero_iff e (e).injective).mpr hp
  have hw (ds : List F) := (reweight (e q) (H (e q) 0)
    (fun c m => poch (-c) (e q) m / poch (e q) (e q) m) ds _
    (fun c m hm => H_at_zero _ _ _ (poch_ne_of_le _ _ hp' hm))).atList
  simp only [map_zero, V_zero _ _ reg.toRegular, spin_paths _ _ _ hp' reg.nodup,
    show uniformCol (e q) 0 = (fun c => (c,H (e q) 0 c)) from rfl, hw] at h
  simpa only [spin_paths _ _ _ hp' reg.nodup] using h

end LW
