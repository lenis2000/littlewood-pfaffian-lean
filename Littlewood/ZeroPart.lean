module

public import Littlewood.Spin

@[expose] public section
/-! The two single-signature evaluations in lem:zeropart. -/
namespace LW
open Littlewood (Agree twist scale prod sh shift unitS)
variable {F : Type} [Field F]

/-- Adding one to all parts prepends an empty column to the multiplicities. -/
theorem colshift (q c : F) (cs : List F) (ms : List ℕ) (xs : List F) :
    spin q (c :: cs) (0 :: ms) xs = (xs.map (phi c)).prod * spin q cs ms xs := by
  rw [spin, factors, List.replicate_zero, List.append_nil, ← twist_sym, twist, prod_eq, spin]

theorem zeropart_empty (q c : F) (cs : List F) (ms : List ℕ) (xs : List F) :
    spin q (c :: cs) (0 :: ms) (xs ++ [c]) = 0 := by
  simp [colshift, phi]

private def block (q c : F) (m : ℕ) (ys : List F) : F :=
  if ys.length = m then poch q q m * prod (fun u => (1-c*u)⁻¹) ys else 0

private def ratio (q c u : F) := (1-q*c*u)/(1-c*u)

private theorem lift_prod (a b p : F → F) (ys : List F)
    (h : ∀ u ∈ ys, a u * b u = p u) :
    prod a ys * prod b ys = prod p ys := by
  induction ys with
  | nil => simp [prod]
  | cons y ys ih =>
    rw [prod, prod, prod, mul_mul_mul_comm, h y List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem y hx))]

private theorem remove_block (q c : F) (xs : List F) (m : ℕ) (hfit : Fits (q*c) xs) :
    Agree xs (shift c (block q c (m+1)))
      (scale ((1-q^(m+1))/(1-c^2)) (twist (ratio q c) (block q (q*c) m))) := by
  intro ys sub
  have hp : prod (ratio q c) ys * prod (fun u => (1-q*c*u)⁻¹) ys =
      prod (fun u => (1-c*u)⁻¹) ys := by
    apply lift_prod
    intro u hu
    rw [ratio, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hfit u (sub.subset hu)), one_mul]
  simp only [shift, block, List.length_cons, Nat.succ.injEq, prod, scale, twist]
  by_cases h : ys.length = m
  · rw [ite_eq_left h, ite_eq_left h, poch_succ, ← pow_succ', ← hp, sq, div_eq_mul_inv]
    ring
  · simp [h]

private theorem remove_cross (q c : F) (xs : List F) (f : List F → F)
    (hc : c ∉ xs) (hfit : Fits (q*c) xs) :
    Agree xs (twist (fun u => K q u c) (twist (phi c) f))
      (twist (ratio q c) (twist (phi (q*c)) f)) := by
  intro ys sub
  simp only [twist, ← mul_assoc]
  have h : prod (fun u => K q u c) ys * prod (phi c) ys =
      prod (fun u => ratio q c u * phi (q*c) u) ys := by
    apply lift_prod
    intro u hu
    have hn : u - c ≠ 0 := sub_ne_zero.mpr (fun e => hc (e ▸ sub.subset hu))
    rw [K, phi, phi, ratio, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    rw [← mul_assoc, mul_assoc (u-q*c), inv_mul_cancel₀ hn, mul_one]
    calc
      _ = (u-q*c) * (1-c*u)⁻¹ * ((1-q*c*u) * (1-q*c*u)⁻¹) := by
        rw [mul_inv_cancel₀ (hfit u (sub.subset hu)), mul_one]
      _ = _ := by ring
  rw [h, lift_prod (ratio q c) (phi (q*c)) (fun u => ratio q c u * phi (q*c) u) ys
    (fun _ _ => rfl)]

private theorem path_cons (q c : F) (cs : List F) (m : ℕ) (ms : List ℕ) :
    pathF q (c :: cs) (m :: ms) =
      sh (K q) (block q c m) (twist (phi c) (pathF q cs ms)) := by
  rw [pathF]; rfl

private theorem remove_path (q c : F) (cs : List F) (m : ℕ) (ms : List ℕ) (xs : List F)
    (hc : c ∉ xs) (hfit : Fits (q*c) xs) :
    pathF q (c :: cs) ((m+1) :: ms) (c :: xs) =
      (1-q^(m+1))/(1-c^2) * (xs.map (ratio q c)).prod *
        pathF q (q*c :: cs) (m :: ms) xs := by
  have hz : shift c (twist (phi c) (pathF q cs ms)) = fun _ => 0 := by
    funext ys
    simp [shift, twist, prod, phi]
  have eq := ((remove_block q c xs m hfit).sh (remove_cross q c xs (pathF q cs ms) hc hfit)
    (K q)).atList
  rw [path_cons, sh, hz, Littlewood.sh_zero_right, add_zero, eq, Littlewood.sh_scale_left,
      ← Littlewood.twist_sh, twist, prod_eq, path_cons, mul_assoc]

private theorem spin_one (c : F) (cs : List F) (m : ℕ) (ms : List ℕ) (xs : List F)
    (hd : xs.Nodup) : spin 1 (c :: cs) ((m+1) :: ms) xs = 0 := by
  classical
  have h : Agree xs (sym 1 (List.replicate (m+1) (fun x => (1-1)/(1-c*x))))
      (scale 0 (unitS : List F → F)) := by
    intro ys sub
    rw [sym_replicate _ _ _ _ (hd.sublist sub)]
    cases ys <;> simp [scale]
  rw [spin, factors, sym_append]
  rw [(h.sh (Agree.refl _ _) _).atList, Littlewood.sh_scale_left, zero_mul]

theorem zeropart (q c : F) (cs : List F) (m : ℕ) (ms : List ℕ) (xs : List F)
    (hd : xs.Nodup) (hc : c ∉ xs) (hfit : Fits (q*c) xs)
    (hl : ms.length = cs.length) :
    spin q (c :: cs) ((m+1) :: ms) (xs ++ [c]) =
      (1-q^(m+1))/(1-c^2) * (xs.map (fun u => (1-q*c*u)/(1-c*u))).prod *
        spin q (q*c :: cs) (m :: ms) xs := by
  by_cases hq : q = 1
  · subst q
    rw [spin_one _ _ _ _ _ ((List.perm_append_singleton c xs).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hc, hd⟩))]
    simp
  rw [spin, sym_perm _ _ (List.perm_append_singleton c xs), ← spin,
      ← pathF_eq_spin _ _ _ _ hq (List.nodup_cons.mpr ⟨hc,hd⟩) (by simp [hl]),
      ← pathF_eq_spin _ _ _ _ hq hd (by simp [hl])]
  exact remove_path q c cs m ms xs hc hfit

end LW
