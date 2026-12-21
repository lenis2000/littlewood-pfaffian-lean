module

public import Littlewood.InfiniteSum
public import Littlewood.FreeCoordinates
public import Littlewood.Spec

@[expose] public section
/-! The formal identities as sums over all decreasing signatures.
The per-signature weights and spin functions agree with every large enough
finite cutoff. Each coefficient is a finite sum, with no selected ordering. -/
namespace LW
open MvPowerSeries
noncomputable section
variable {σ k F : Type} [Field k] [Field F] [Algebra (MvPowerSeries σ k) F]
  [IsFractionRing (MvPowerSeries σ k) F]
local notation "ι" => algebraMap (MvPowerSeries σ k) F
local notation "e" => scalarHom (σ := σ) (k := k) (F := F)

theorem SeriesLimit.unique {f : ℕ → F} {g h : F}
    (a : SeriesLimit σ k f g) (b : SeriesLimit σ k f h) : g = h := by
  obtain ⟨p,x,r,hp,rfl,hx⟩ := a
  obtain ⟨q,y,s,hq,rfl,hy⟩ := b
  congr 1
  ext d
  let n := r+s+d.degree+1
  have eq := IsFractionRing.injective (MvPowerSeries σ k) F ((hp n).trans (hq n).symm)
  rw [← hx d n (by unfold n; omega), ← hy d n (by unfold n; omega),eq]

def listCols (q z : k) (c : Column k) (cs : List k) (s : k) (n : ℕ) :=
  c :: (cs ++ List.replicate n s).map (uniformCol q z)

def embCol (φ : k →+* F) (c : Column k) : Column F := (φ c.1, φ ∘ c.2)

omit [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F] in
private theorem emb_weight (φ : k →+* F) (cs : List (Column k)) (ms : List ℕ) :
    pathWeight (cs.map (embCol φ)) ms = φ (pathWeight cs ms) := by
  induction cs generalizing ms with
  | nil => cases ms <;> simp [pathWeight]
  | cons c cs ih =>
    cases ms <;> simp [pathWeight,embCol,ih]

private theorem weights (q z : k) (c : Column k) (cs : List k) (s : k) (N : ℕ) :
    ∃ w : List ℕ → k, ∀ n ms, ms ∈ compositions ((c.1 :: cs).length+n) N →
      w (parts ms) = pathWeight (listCols q z c cs s n) ms := by
  apply coherent_extension (c.1 :: cs).length N
    (fun n ms => pathWeight (listCols q z c cs s n) ms)
  intro n b ms hl
  have eq : listCols q z c cs s (n+b) =
      listCols q z c cs s n ++ List.replicate b (uniformCol q z s) := by
    simp only [listCols,List.replicate_add,List.map_append,List.map_replicate,List.cons_append,
      List.append_assoc]
  rw [eq]
  have h := weight_pad (listCols q z c cs s n) (List.replicate b (uniformCol q z s)) ms
    (by simp [listCols] at *; omega) (by
      intro x hx
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact H_zero _ _ _)
  simpa only [List.length_replicate] using h

def FormalIdentity (q z : k) (c : Column k) (cs : List k) (s : k) (idx : List σ) (R : F) :=
  ∃ (P : List ℕ → MvPowerSeries σ k) (w : List ℕ → k) (g : MvPowerSeries σ k),
    (∀ n ms, ms ∈ compositions ((c.1 :: cs).length+n) idx.length →
      ι (P (parts ms)) = spin (e q) (tailCols (σ := σ) (c.1 :: cs) s n) ms (idx.map (coord s)) ∧
      w (parts ms) = pathWeight (listCols q z c cs s n) ms) ∧
    SignatureSum idx.length P w g ∧ ι g = R

private theorem from_cutoffs (q z : k) (c : Column k) (cs : List k) (s : k) (idx : List σ)
    (hd : idx.Nodup) (hs : 1-s^2 ≠ 0) (fit : ∀ a ∈ c.1 :: cs, 1-a*s ≠ 0) (R : F)
    (lim : SeriesLimit σ k (fun n => spinSum (e q)
      ((listCols q z c cs s n).map (embCol e)) (idx.map (coord s))) R) :
    FormalIdentity q z c cs s idx R := by
  obtain ⟨P,hP,sum⟩ := arbitrary_signature_sum (F := F) q s (c.1 :: cs) idx hd hs fit
  obtain ⟨w,hw⟩ := weights q z c cs s idx.length
  obtain ⟨g,hg,lg⟩ := sum w
  refine ⟨P,w,g,fun n ms hm => ⟨hP n ms hm,hw n ms hm⟩,hg,?_⟩
  have eq (n : ℕ) : spinSum (e q) ((listCols q z c cs s n).map (embCol e))
      (idx.map (coord s)) =
      ∑ ms ∈ (compositions ((c.1 :: cs).length+n) idx.length).toFinset,
        e (w (parts ms)) * spin (e q) (tailCols (σ := σ) (c.1 :: cs) s n) ms (idx.map (coord s)) := by
    have len : ((listCols q z c cs s n).map (embCol e)).length = (c.1 :: cs).length+n := by
      simp [listCols]; omega
    have fst : ((listCols q z c cs s n).map (embCol e)).map Prod.fst =
        tailCols (σ := σ) (c.1 :: cs) s n := by
      simp [listCols,tailCols,Function.comp_def,uniformCol,embCol]
    have sum_eq (f : List ℕ → F) (m l : ℕ) : Littlewood.sumOver f (compositions m l) =
        ∑ ms ∈ (compositions m l).toFinset, f ms := by
      rw [List.sum_toFinset f (compositions_nodup _ _)]
      induction compositions m l <;> simp_all [Littlewood.sumOver]
    rw [spinSum, len, List.length_map, fst, sum_eq]
    apply Finset.sum_congr rfl
    intro ms hm
    rw [emb_weight, hw _ _ (List.mem_toFinset.mp hm)]
  simp only [eq] at lim
  exact lg.unique lim

omit [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F] in
private theorem emb_uniform (φ : k →+* F) (q z s : k) :
    embCol φ (uniformCol q z s) = uniformCol (φ q) (φ z) (φ s) := by
  exact Prod.ext rfl (funext (map_H φ q z s))

omit [Algebra (MvPowerSeries σ k) F] [IsFractionRing (MvPowerSeries σ k) F] in
private theorem emb_boundary (φ : k →+* F) (q z l δ ε : k) :
    embCol φ (boundaryCol q z l δ ε) = boundaryCol (φ q) (φ z) (φ l) (φ δ) (φ ε) := by
  refine Prod.ext rfl (funext (fun m => ?_))
  simp only [embCol,boundaryCol,Function.comp_apply,map_div₀,map_d,map_poch]

variable [Infinite F]

theorem signature_four (q z l δ ε s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs : 1-s^2 ≠ 0) (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    FormalIdentity q z (boundaryCol q z l δ ε) cs s idx
      (Spec.fourPf (e q) (e z) (e l) (e δ) (e ε) (idx.map (coord s))) := by
  refine from_cutoffs _ _ _ _ _ _ hd hs fit _ ?_
  simp only [listCols, List.map_cons, List.map_append, List.map_replicate, List.map_map,
    Function.comp_def, emb_uniform, emb_boundary, Spec.fourPf_eq]
  simpa only [tailCols,List.map_append,List.map_replicate,List.map_map,Function.comp_def] using
    formal_four_free (F := F) q z l δ ε s cs idx hd hs hp fit

theorem signature_uniform (q z l s : k) (cs : List k) (idx : List σ) (hd : idx.Nodup)
    (hs : 1-s^2 ≠ 0) (hp : poch q q idx.length ≠ 0) (fit : ∀ c ∈ l :: cs, 1-c*s ≠ 0) :
    FormalIdentity q z (uniformCol q z l) cs s idx
      (Spec.uniformPf (e q) (e z) (idx.map (coord s))) := by
  refine from_cutoffs _ _ _ _ _ _ hd hs fit _ ?_
  simp only [listCols, List.map_cons, List.map_append, List.map_replicate, List.map_map,
    Function.comp_def, emb_uniform, Spec.uniformPf_eq]
  simpa only [tailCols,List.map_cons,List.map_append,List.map_replicate,List.map_map,
    Function.comp_def] using formal_uniform_free (F := F) q z l s cs idx hd hs hp fit

end
end LW
