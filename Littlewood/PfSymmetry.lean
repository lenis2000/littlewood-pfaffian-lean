module

public import Littlewood.Pfaffian
public import Mathlib.Algebra.Field.Basic

@[expose] public section
namespace LW

variable {F : Type} [Field F]

def pref (q : F) : List F → F
  | [] => 1
  | x :: xs => (1 / (1 - x)) * (xs.map (fun u => (1 - q*x*u)/(x-u))).prod * pref q xs

section Alternation

variable {I R : Type} [CommRing R]

/-- W preserves alternation up to any fixed prefix length. -/
private theorem W_swap (b : I → R) (f : SeqF I R) (p : List I) (x y : I) (s : List I)
    (hf : ∀ r : List I, r.length ≤ p.length → ∀ t : List I,
      f (r ++ x :: y :: t) = -f (r ++ y :: x :: t)) :
    W b f (p ++ x :: y :: s) = -W b f (p ++ y :: x :: s) := by
  induction p generalizing f with
  | nil =>
    have h : headAt y (headAt x f) =
        fun t => (-1 : R) * headAt x (headAt y f) t := by
      funext t
      rw [neg_one_mul]
      exact hf [] le_rfl t
    simp only [List.nil_append, W_cons, h, W_scale]
    simp only [headAt]
    ring
  | cons a p ih =>
    have h : ∀ r : List I, r.length ≤ p.length → ∀ t : List I,
        headAt a f (r ++ x :: y :: t) = -headAt a f (r ++ y :: x :: t) := by
      intro r hr t
      exact hf (a :: r) (Nat.succ_le_succ hr) t
    simp only [List.cons_append, W_cons]
    rw [ih (headAt a f) h, hf p (Nat.le_succ _) s]
    ring

theorem pf_swap (A : I → I → R) (h : ∀ u v, A v u = -A u v)
    (p : List I) (x y : I) (s : List I) :
    pf A (p ++ x :: y :: s) = -pf A (p ++ y :: x :: s) := by
  suffices ∀ n : ℕ, ∀ r : List I, r.length ≤ n → ∀ t : List I,
      pf A (r ++ x :: y :: t) = -pf A (r ++ y :: x :: t) from
    this _ p le_rfl s
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr t
    cases r with
    | nil =>
      simp only [List.nil_append, pf_cons, W_cons, head_pf]
      rw [h x y, W_anti (A x) (A y)]
      ring
    | cons a r =>
      simp only [List.cons_append, pf_cons]
      exact W_swap (A a) (pf A) r x y t (ih r.length hr)

theorem bordered_swap (A : I → I → R) (g : I → R) (h : ∀ u v, A v u = -A u v)
    (p : List I) (x y : I) (s : List I) :
    bordered A g (p ++ x :: y :: s) = -bordered A g (p ++ y :: x :: s) := by
  unfold bordered
  rw [pf_swap A h p x y s, W_swap g (pf A) p x y s (fun r _ => pf_swap A h r x y)]
  ring

end Alternation

theorem pref_swap (q : F) (p : List F) (x y : F) (s : List F) :
    pref q (p ++ x :: y :: s) = -pref q (p ++ y :: x :: s) := by
  induction p with
  | nil =>
    have h : (1 - q*y*x)/(y-x) = -((1 - q*x*y)/(x-y)) := by
      rw [mul_right_comm q y x, ← neg_sub x y, div_neg]
    simp only [List.nil_append, pref, List.map_cons, List.prod_cons, h]
    ring
  | cons a p ih =>
    have hp : (p ++ x :: y :: s).Perm (p ++ y :: x :: s) :=
      (List.Perm.swap y x s).append_left p
    simp only [List.cons_append, pref]
    rw [(hp.map (fun u => (1 - q*a*u)/(a-u))).prod_eq, ih, mul_neg]

theorem pref_bordered_perm (q : F) (A : F → F → F) (g : F → F)
    (h : ∀ u v, A v u = -A u v) {xs ys : List F} (perm : xs.Perm ys) :
    pref q xs * bordered A g xs = pref q ys * bordered A g ys := by
  suffices ∀ p : List F, pref q (p ++ xs) * bordered A g (p ++ xs) =
      pref q (p ++ ys) * bordered A g (p ++ ys) from this []
  induction perm with
  | nil => intro p; rfl
  | cons x _ ih =>
    intro p
    simpa only [List.append_assoc, List.singleton_append] using ih (p ++ [x])
  | swap x y s =>
    intro p
    rw [pref_swap q p y x s, bordered_swap A g h p y x s, neg_mul_neg]
  | trans _ _ ih jh => exact fun p => (ih p).trans (jh p)

end LW
