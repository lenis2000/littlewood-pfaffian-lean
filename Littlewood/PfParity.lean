module

public import Littlewood.Pfaffian

@[expose] public section
/-! Size, signs and homogeneity of the ordered Pfaffian with a first border. -/
namespace LW
variable {I R : Type} [CommRing R]

theorem pf_odd (A : I → I → R) (xs : List I) (h : xs.length % 2 = 1) :
    pf A xs = 0 := by
  suffices aux : ∀ n, ∀ ys : List I, ys.length ≤ n → ys.length % 2 = 1 →
      pf A ys = 0 from aux _ xs le_rfl h
  intro n
  induction n with
  | zero => intro ys hn ho; omega
  | succ n ih =>
    intro ys hn ho
    cases ys with
    | nil => simp at ho
    | cons i ys =>
      simp only [List.length_cons] at hn ho
      rw [pf_cons, ← W_zero (A i) ys]
      exact W_congr _ _ _ _ fun zs hz => ih zs (by omega) (by omega)

theorem W_even (A : I → I → R) (b : I → R) (xs : List I) (h : xs.length % 2 = 0) :
    W b (pf A) xs = 0 := by
  rw [← W_zero b xs]
  exact W_congr _ _ _ _ fun ys hy => pf_odd A ys (by omega)

theorem bordered_even (A : I → I → R) (b : I → R) (xs : List I) (h : xs.length % 2 = 0) :
    bordered A b xs = pf A xs := by
  rw [bordered, W_even A b xs h, add_zero]

theorem bordered_odd (A : I → I → R) (b : I → R) (xs : List I) (h : xs.length % 2 = 1) :
    bordered A b xs = W b (pf A) xs := by
  rw [bordered, pf_odd A xs h, zero_add]

theorem pf_hom (a : R) (A : I → I → R) (xs : List I) :
    pf (fun i j => a * A i j) xs = a^(xs.length / 2) * pf A xs := by
  suffices aux : ∀ n, ∀ ys : List I, ys.length ≤ n →
      pf (fun i j => a * A i j) ys = a^(ys.length / 2) * pf A ys from aux _ xs le_rfl
  intro n
  induction n with
  | zero =>
    intro ys hn
    cases ys <;> simp_all
  | succ n ih =>
    intro ys hn
    cases ys with
    | nil => simp
    | cons i ys =>
      simp only [List.length_cons] at hn
      cases ys with
      | nil => simp [pf_cons, W]
      | cons j ys =>
        have he : (i :: j :: ys).length / 2 = ys.length / 2 + 1 := by
          simp only [List.length_cons]; omega
        rw [pf_cons, W_coeff_scale, pf_cons, he, pow_succ', mul_assoc]
        apply congrArg (a * ·)
        rw [← W_scale]
        refine W_congr _ _ _ _ ?_
        intro zs hz
        rw [ih zs (by simp only [List.length_cons] at hn hz; omega)]
        rw [show zs.length = ys.length by simpa using hz]

theorem W_hom (a : R) (A : I → I → R) (b : I → R) (xs : List I) :
    W b (pf (fun i j => a * A i j)) xs = a^(xs.length / 2) * W b (pf A) xs := by
  by_cases h : xs.length % 2 = 0
  · rw [W_even _ _ _ h, W_even _ _ _ h, mul_zero]
  rw [← W_scale]
  refine W_congr _ _ _ _ ?_
  intro ys hy
  rw [pf_hom, show ys.length / 2 = xs.length / 2 by omega]

theorem pf_two (A : I → I → R) (i j : I) : pf A [i,j] = A i j := by
  simp [pf_cons, W]

theorem pf_four (A : I → I → R) (i j k l : I) :
    pf A [i,j,k,l] = A i j * A k l - A i k * A j l + A i l * A j k := by
  rw [pf_cons]
  simp only [W, headAt, pf_two]
  ring

theorem bordered_three (A : I → I → R) (b : I → R) (i j k : I) :
    bordered A b [i,j,k] = b i * A j k - b j * A i k + b k * A i j := by
  rw [bordered_odd _ _ _ (by simp)]
  simp only [W, headAt, pf_two]
  ring

end LW
