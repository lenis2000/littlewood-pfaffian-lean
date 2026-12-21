module

public import Littlewood.Paper

@[expose] public section
/-! The uniform first column. No assumption on q-factorials beyond the
length of the input alphabet enters the specialization. -/
namespace LW
open Littlewood (Agree twist sh)
variable {F E : Type} [Field F] [Field E]

theorem map_poch (f : F →+* E) (a q : F) (m : ℕ) :
    f (poch a q m) = poch (f a) (f q) m := by
  simp [poch, map_prod]

theorem map_H (f : F →+* E) (q z c : F) (m : ℕ) :
    f (H q z c m) = H (f q) (f z) (f c) m := by
  simp only [H, map_sum, map_mul, map_div₀, map_poch, map_neg, map_pow]

theorem spin_left_uniform (q z c : F) (cs : List (Column F)) (xs : List F)
    (hd : xs.Nodup) (hp : poch q q xs.length ≠ 0) :
    spinSum q (boundaryCol q z c (c-z) ((c-z)*(q-z*c)) :: cs) xs =
      spinSum q (uniformCol q z c :: cs) xs := by
  rw [spin_paths q _ xs hp hd, spin_paths q _ xs hp hd]
  have h := paths_uniform_suffix q z [c] cs xs hp
  exact (paths_boundary q z c (c-z) ((c-z)*(q-z*c)) cs xs hp).atList.trans h.atList.symm

theorem spin_uniform_limit [Infinite F] [TopologicalSpace F] [IsTopologicalRing F]
    (q z l : F) (cs : ℕ → List F) (xs : List F)
    (reg : Regular q xs) (hp : poch q q xs.length ≠ 0) (hl : Fits l xs)
    (hcs : ∀ n, ∀ c ∈ cs n, Fits c xs)
    (decay : ∀ u ∈ xs, Filter.Tendsto (fun n => P (cs n) u) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => spinSum q ((l :: cs n).map (uniformCol q z)) xs)
      Filter.atTop (nhds (V q z xs)) := by
  have h := spin_limit q z l (l-z) ((l-z)*(q-z*l)) cs xs reg hp hl hcs decay
  simpa only [spin_left_uniform q z l _ xs reg.nodup hp, List.map_cons,
    (L_uniform q z l xs hl).atList] using h

end LW
