import ZetaLis.T2.BumpGen

/-!
# The chain `w_0 = x_0 → x_1 → ⋯ → x_N = w_Gr` (towards (T2), step (C))

Ambient `M = 2N`. The symmetric permutation `xP N j` (position `↦` wire) holds, at the B-positions
`1..j`, `j+1..N`, `N+1..N+j`, the wires `N+1..N+j`, `-(j+1)..-N`, `1..j`, and fixes the other
positions. Step `j` is the bump that drags the wire `+j` up from its crossing with `-j`; it sends
reduced words of `xP N (j-1)` injectively to reduced words of `xP N j` and keeps the ascents
(`chain_step`).
-/

namespace ZetaLis.KStar

open Finset

/-- The values of `xP N j` in A-coordinates (`M = 2N`, positions `0..4N-1`). -/
def xv (N j q : ℕ) : ℕ :=
  if 2 * N ≤ q then
    (if q < 2 * N + j then q + N else if q < 3 * N then 4 * N - 1 - q
      else if q < 3 * N + j then q - N else q)
  else
    (if 2 * N - j ≤ q then q - N else if N ≤ q then 4 * N - 1 - q
      else if N - j ≤ q then q + N else q)

lemma xv_lt {N j q : ℕ} (hj : j ≤ N) (hq : q < 2 * (2 * N)) : xv N j q < 2 * (2 * N) := by
  unfold xv
  split_ifs <;> omega

lemma xv_xv {N j q : ℕ} (hj : j ≤ N) (hq : q < 2 * (2 * N)) : xv N j (xv N j q) = q := by
  unfold xv
  split_ifs <;> omega

/-- A transposition of natural numbers. -/
def swN (a b x : ℕ) : ℕ := if x = a then b else if x = b then a else x

lemma swap_val_swN {m : ℕ} (a b x : Fin m) : (Equiv.swap a b x).val = swN a.val b.val x.val :=
  swap_val a b x

set_option maxHeartbeats 2000000 in
/-- The relabelling at the end of step `j`, on values. -/
lemma step_nat {N j x : ℕ} (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) (hx : x < 4 * N) :
    xv N (j - 1) (swN (2 * N - j) (2 * N - 1 + j) (swN (N - j) (2 * N - j)
      (swN (2 * N - 1 + j) (3 * N - 1 + j) x))) = xv N j x := by
  unfold swN
  by_cases e1 : x = 2 * N - 1 + j
  · subst e1; simp only [if_true]; unfold xv; split_ifs <;> omega
  by_cases e2 : x = 3 * N - 1 + j
  · subst e2; simp only [if_neg e1, if_true]; unfold xv; split_ifs <;> omega
  rw [if_neg e1, if_neg e2]
  by_cases e3 : x = N - j
  · subst e3; simp only [if_true]; unfold xv; split_ifs <;> omega
  by_cases e4 : x = 2 * N - j
  · subst e4; simp only [if_neg e3, if_true]; unfold xv; split_ifs <;> omega
  rw [if_neg e3, if_neg e4, if_neg e4, if_neg (by omega)]
  unfold xv
  split_ifs <;> omega

/-- The permutation `x_j` of `Fin (4N)`. -/
def xP (N j : ℕ) (hj : j ≤ N) : Equiv.Perm (Fin (2 * (2 * N))) where
  toFun q := ⟨xv N j q.val, xv_lt hj q.isLt⟩
  invFun q := ⟨xv N j q.val, xv_lt hj q.isLt⟩
  left_inv q := Fin.ext (xv_xv hj q.isLt)
  right_inv q := Fin.ext (xv_xv hj q.isLt)

lemma xP_val {N j : ℕ} (hj : j ≤ N) (q : Fin (2 * (2 * N))) : (xP N j hj q).val = xv N j q.val :=
  rfl

lemma xP_symm_val {N j : ℕ} (hj : j ≤ N) (q : Fin (2 * (2 * N))) :
    ((xP N j hj).symm q).val = xv N j q.val := rfl

/-- The moving wire of step `j`: the B-wire `+j`. -/
def wJ (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) : Fin (2 * (2 * N)) := ⟨2 * N - 1 + j, by omega⟩

/-- The wire `Y = +(N + j)`. -/
def wY (N j : ℕ) (hN : 1 ≤ N) (hj : j ≤ N) : Fin (2 * (2 * N)) := ⟨3 * N - 1 + j, by omega⟩

/-- A pair that never crosses keeps its order. -/
lemma order_of_not_mem {M L : ℕ} {u : ℕ → ℕ} (hu : IsRedB M u L) {x z : Fin (2 * M)} (hxz : x ≠ z)
    (h : sortPair x z ∉ invs (prodB M u L)) {t : ℕ} (ht : t ≤ L) :
    ((prodB M u t).symm x < (prodB M u t).symm z ↔ x < z) := by
  have h' : sortPair x z ∉ invs (prodB M u t) := fun h'' => h (hu.invs_mono ht le_rfl h'')
  rw [mem_invs_sortPair hxz] at h'
  have hne : (prodB M u t).symm x ≠ (prodB M u t).symm z :=
    fun e => hxz ((prodB M u t).symm.injective e)
  rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact absurd ⟨fun h3 => absurd h3 (not_lt.2 h2.le), fun h3 => absurd h3 (not_lt.2 h1.le)⟩ h'
  · exact absurd ⟨fun _ => h1, fun _ => h2⟩ h'
  · exact ⟨fun h3 => absurd h3 (not_lt.2 h1.le), fun h3 => absurd h3 (not_lt.2 h2.le)⟩

section Step

variable {N j : ℕ} (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N)
include hN hj1 hjN

lemma val_rev_wJ : (Fin.rev (wJ N j hN hjN)).val = 2 * N - j := by
  rw [Fin.val_rev]
  show 2 * (2 * N) - (2 * N - 1 + j + 1) = 2 * N - j
  omega

lemma val_rev_wY : (Fin.rev (wY N j hN hjN)).val = N - j := by
  rw [Fin.val_rev]
  show 2 * (2 * N) - (3 * N - 1 + j + 1) = N - j
  omega

/-- The element `v_j`: `x_{j-1}` with the crossing of `J` and its mirror removed. -/
def vP : Equiv.Perm (Fin (2 * (2 * N))) :=
  Equiv.swap (Fin.rev (wJ N j hN hjN)) (wJ N j hN hjN) * xP N (j - 1) (by omega)

lemma vP_symm_val (q : Fin (2 * (2 * N))) :
    ((vP hN hj1 hjN).symm q).val = xv N (j - 1) (swN (2 * N - j) (2 * N - 1 + j) q.val) := by
  unfold vP
  rw [symm_swap_mul_apply, xP_symm_val, swap_val_swN, val_rev_wJ hN hj1 hjN]
  rfl

lemma xv_J : xv N (j - 1) (2 * N - 1 + j) = 2 * N - j := by
  unfold xv; split_ifs <;> omega

lemma xv_rJ : xv N (j - 1) (2 * N - j) = 2 * N - 1 + j := by
  unfold xv; split_ifs <;> omega

lemma vP_symm_J : ((vP hN hj1 hjN).symm (wJ N j hN hjN)).val = 2 * N - 1 + j := by
  rw [vP_symm_val]
  show xv N (j - 1) (swN (2 * N - j) (2 * N - 1 + j) (2 * N - 1 + j)) = _
  unfold swN
  rw [if_neg (by omega), if_pos rfl, xv_rJ hN hj1 hjN]

lemma vP_symm_rJ : ((vP hN hj1 hjN).symm (Fin.rev (wJ N j hN hjN))).val = 2 * N - j := by
  rw [vP_symm_val, val_rev_wJ hN hj1 hjN]
  unfold swN
  rw [if_pos rfl, xv_J hN hj1 hjN]

lemma wJ_ne : Fin.rev (wJ N j hN hjN) ≠ wJ N j hN hjN := by
  intro e; have := congrArg Fin.val e; rw [val_rev_wJ hN hj1 hjN] at this; unfold wJ at this
  simp at this; omega

lemma hJinv : sortPair (Fin.rev (wJ N j hN hjN)) (wJ N j hN hjN) ∈
    invs (xP N (j - 1) (by omega)) := by
  rw [mem_invs_sortPair (wJ_ne hN hj1 hjN), Fin.lt_def, Fin.lt_def, xP_symm_val, xP_symm_val,
    val_rev_wJ hN hj1 hjN]
  show 2 * N - j < 2 * N - 1 + j ↔ xv N (j - 1) (2 * N - 1 + j) < xv N (j - 1) (2 * N - j)
  rw [xv_J hN hj1 hjN, xv_rJ hN hj1 hjN]

lemma hcJ : ∀ γ, Fin.rev (wJ N j hN hjN) < γ → γ < wJ N j hN hjN →
    ¬ ((xP N (j - 1) (by omega)).symm (wJ N j hN hjN) < (xP N (j - 1) (by omega)).symm γ ∧
      (xP N (j - 1) (by omega)).symm γ <
        (xP N (j - 1) (by omega)).symm (Fin.rev (wJ N j hN hjN))) := by
  intro γ h1 h2
  rw [Fin.lt_def, val_rev_wJ hN hj1 hjN] at h1
  rw [Fin.lt_def] at h2
  rw [Fin.lt_def, Fin.lt_def, xP_symm_val, xP_symm_val, xP_symm_val, val_rev_wJ hN hj1 hjN]
  change γ.val < 2 * N - 1 + j at h2
  show ¬ (xv N (j - 1) (2 * N - 1 + j) < xv N (j - 1) γ.val ∧
    xv N (j - 1) γ.val < xv N (j - 1) (2 * N - j))
  rw [xv_J hN hj1 hjN, xv_rJ hN hj1 hjN]
  unfold xv
  split_ifs <;> omega

lemma hJJ : sortPair (Fin.rev (wJ N j hN hjN)) (wJ N j hN hjN) ∉ invs (vP hN hj1 hjN) := by
  rw [mem_invs_sortPair (wJ_ne hN hj1 hjN), Fin.lt_def, Fin.lt_def, vP_symm_J, vP_symm_rJ,
    val_rev_wJ hN hj1 hjN]
  show ¬ (2 * N - j < 2 * N - 1 + j ↔ 2 * N - 1 + j < 2 * N - j)
  omega

lemma vP_fix {q : Fin (2 * (2 * N))} (hq : 3 * N - 1 + j ≤ q.val) : (vP hN hj1 hjN) q = q := by
  apply (vP hN hj1 hjN).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [vP_symm_val]
  unfold swN xv
  split_ifs <;> omega

lemma htopV : ∀ q : Fin (2 * (2 * N)), 2 * (2 * N) - 1 ≤ q.val → (vP hN hj1 hjN) q = q :=
  fun q hq => vP_fix hN hj1 hjN (by omega)

/-- A wire starting above `J` and ending above `J` in `v_j` is one of the fixed wires. -/
lemma above_J {y : Fin (2 * (2 * N))} (h1 : 2 * N - 1 + j < y.val)
    (h2 : 2 * N - 1 + j < ((vP hN hj1 hjN).symm y).val) : 3 * N - 1 + j ≤ y.val := by
  rw [vP_symm_val] at h2
  unfold swN at h2
  rw [if_neg (by omega), if_neg (by omega)] at h2
  unfold xv at h2
  have := y.isLt
  split_ifs at h2 <;> omega

/-- The relabelling at the end of step `j` gives `x_j`. -/
lemma xP_step :
    Equiv.swap (wJ N j hN hjN) (wY N j hN hjN) *
      Equiv.swap (Fin.rev (wY N j hN hjN)) (Fin.rev (wJ N j hN hjN)) * vP hN hj1 hjN =
      xP N j hjN := by
  apply Equiv.symm_bijective.injective
  ext q
  rw [Equiv.Perm.mul_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_swap, Equiv.symm_swap, vP_symm_val, xP_symm_val, swap_val_swN, swap_val_swN,
    val_rev_wJ hN hj1 hjN, val_rev_wY hN hj1 hjN]
  exact step_nat hN hj1 hjN (by have := q.isLt; omega)

variable {L : ℕ} {a : ℕ → ℕ} (ha : IsRedB (2 * N) a (L + 1))
  (hX : prodB (2 * N) a (L + 1) = xP N (j - 1) (by omega))
include ha hX

lemma bfinal_spec' :
    IsRedB (2 * N) (bfinal (2 * N) L (wJ N j hN hjN) a).1 (L + 1) ∧
      BInv (2 * N) L (vP hN hj1 hjN) (wJ N j hN hjN) (bfinal (2 * N) L (wJ N j hN hjN) a).1
        (bfinal (2 * N) L (wJ N j hN hjN) a).2 ∧
      ∀ t, t + 1 ≤ L → ((bfinal (2 * N) L (wJ N j hN hjN) a).1 t <
        (bfinal (2 * N) L (wJ N j hN hjN) a).1 (t + 1) ↔ a t < a (t + 1)) :=
  bfinal_spec (by omega) (show 2 * N ≤ (wJ N j hN hjN).val by unfold wJ; simp only; omega)
    (hJinv hN hj1 hjN) (hcJ hN hj1 hjN) (hJJ hN hj1 hjN) (htopV hN hj1 hjN) ha hX

/-- The reflection of the last column of the bump. -/
lemma bfinal_refl :
    reflB (2 * N) (bfinal (2 * N) L (wJ N j hN hjN) a).1 (bfinal (2 * N) L (wJ N j hN hjN) a).2 =
      Equiv.swap (wJ N j hN hjN) (wY N j hN hjN) *
        Equiv.swap (Fin.rev (wY N j hN hjN)) (Fin.rev (wJ N j hN hjN)) := by
  obtain ⟨hred, hB, -⟩ := bfinal_spec' hN hj1 hjN ha hX
  set O := (bfinal (2 * N) L (wJ N j hN hjN) a).1
  set k := (bfinal (2 * N) L (wJ N j hN hjN) a).2
  set J := wJ N j hN hjN
  have hg := hB.pos
  have hgM := hB.ltM
  set g := O k with hgdef
  set y := prodB (2 * N) O k ⟨2 * N - 1 + g + 1, by omega⟩
  have hw := hB.wire_eq
  have hy : ((prodB (2 * N) O k).symm y).val = 2 * N - 1 + g + 1 := by
    show ((prodB (2 * N) O k).symm (prodB (2 * N) O k _)).val = _
    rw [Equiv.symm_apply_apply]
  have hnm := hB.not_mem_of_red (hJJ hN hj1 hjN) hred hy
  have hJy : J ≠ y := by
    rw [← hw]
    exact fun e => absurd (congrArg Fin.val ((prodB (2 * N) O k).injective e))
      (by simp only [Fin.val_mk]; omega)
  have hu := hB.red
  have hfin := hB.fin
  -- `J` is below `y` at time `k`, so `J < y`; and `J` ends below `y`
  have hPu : prodB (2 * N) (delB O k) k = prodB (2 * N) O k := prodB_delB_of_le le_rfl
  have hnm' : sortPair J y ∉ invs (prodB (2 * N) (delB O k) L) := by rw [hfin]; exact hnm
  have hk := order_of_not_mem hu hJy hnm' hB.hk
  have hL := order_of_not_mem hu hJy hnm' le_rfl
  rw [hPu] at hk
  have hJk : (prodB (2 * N) O k).symm J < (prodB (2 * N) O k).symm y := by
    rw [Fin.lt_def, hB.wire, hy]; omega
  have hJy' : J < y := hk.1 hJk
  have hJL : (vP hN hj1 hjN).symm J < (vP hN hj1 hjN).symm y := by
    rw [← hfin]; exact hL.2 hJy'
  rw [Fin.lt_def, vP_symm_J] at hJL
  rw [Fin.lt_def] at hJy'
  have hyY := above_J hN hj1 hjN (by unfold J wJ at hJy'; simpa using hJy') hJL
  -- the wires `≥ Y` never move
  have hfix := hu.fixed_states (c := 3 * N - 1 + j) (by omega)
    (by rw [hfin]; exact fun q hq => vP_fix hN hj1 hjN hq) k hB.hk
  have hyfix : (prodB (2 * N) O k).symm y = y := by
    rw [← hPu]
    apply (prodB (2 * N) (delB O k) k).injective
    rw [Equiv.apply_symm_apply, hfix.1 y hyY]
  rw [hyfix] at hy
  have hyY' : y = wY N j hN hjN := by
    apply Fin.ext
    unfold wY
    simp only
    by_contra hne
    have hpos : 3 * N - 1 + j ≤ y.val - 1 := by omega
    have := hfix.1 ⟨y.val - 1, by omega⟩ hpos
    rw [hPu] at this
    have hJv : J.val = y.val - 1 := by
      have e : prodB (2 * N) O k ⟨2 * N - 1 + g, by omega⟩ = ⟨y.val - 1, by omega⟩ := by
        rw [← this]; congr 1; apply Fin.ext; simp only; omega
      rw [hw] at e
      exact congrArg Fin.val e
    unfold J wJ at hJv
    simp only at hJv
    omega
  rw [reflB_pos hg hgM]
  obtain ⟨l1, l2⟩ := prodB_low O k hg hgM
  rw [l1, l2, hw, ← hyY']

/-- **Step `j` of the chain.** -/
theorem chain_step :
    IsRedB (2 * N) (bfinal (2 * N) L (wJ N j hN hjN) a).1 (L + 1) ∧
      prodB (2 * N) (bfinal (2 * N) L (wJ N j hN hjN) a).1 (L + 1) = xP N j hjN ∧
      ∀ t, t + 1 ≤ L → ((bfinal (2 * N) L (wJ N j hN hjN) a).1 t <
        (bfinal (2 * N) L (wJ N j hN hjN) a).1 (t + 1) ↔ a t < a (t + 1)) := by
  obtain ⟨hred, hB, hasc⟩ := bfinal_spec' hN hj1 hjN ha hX
  refine ⟨hred, ?_, hasc⟩
  rw [hB.prod_of_red, bfinal_refl hN hj1 hjN ha hX, xP_step]

omit ha hX in
/-- **Step `j` is injective.** -/
theorem chain_step_inj {a a' : ℕ → ℕ} (ha : IsRedB (2 * N) a (L + 1))
    (hX : prodB (2 * N) a (L + 1) = xP N (j - 1) (by omega))
    (ha' : IsRedB (2 * N) a' (L + 1)) (hX' : prodB (2 * N) a' (L + 1) = xP N (j - 1) (by omega))
    (e : (bfinal (2 * N) L (wJ N j hN hjN) a).1 = (bfinal (2 * N) L (wJ N j hN hjN) a').1) :
    a = a' := by
  have hred := (bfinal_spec' hN hj1 hjN ha hX).1
  have hk := (bfinal_spec' hN hj1 hjN ha hX).2.1.hk
  have hk' := (bfinal_spec' hN hj1 hjN ha' hX').2.1.hk
  have r1 := bfinal_refl hN hj1 hjN ha hX
  have r2 := bfinal_refl hN hj1 hjN ha' hX'
  rw [← e] at r2
  have hkk := hred.reflB_inj (by omega) (by omega) (r1.trans r2.symm)
  exact bfinal_inj (by omega) (show 2 * N ≤ (wJ N j hN hjN).val by unfold wJ; simp only; omega)
    (hJinv hN hj1 hjN) (hcJ hN hj1 hjN) (hJJ hN hj1 hjN) (htopV hN hj1 hjN) ha hX ha' hX'
    (Prod.ext e hkk)

end Step

/-! ### The whole chain -/

/-- The first `j` steps of the chain. -/
noncomputable def chainW (N L : ℕ) (hN : 1 ≤ N) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, a => a
  | j + 1, a =>
    if h : j + 1 ≤ N then (bfinal (2 * N) L (wJ N (j + 1) hN h) (chainW N L hN j a)).1
    else chainW N L hN j a

lemma chainW_succ {N L : ℕ} (hN : 1 ≤ N) {j : ℕ} (h : j + 1 ≤ N) (a : ℕ → ℕ) :
    chainW N L hN (j + 1) a = (bfinal (2 * N) L (wJ N (j + 1) hN h) (chainW N L hN j a)).1 := by
  show (if h : j + 1 ≤ N then _ else _) = _
  rw [dif_pos h]

/-- **The chain** sends reduced words of `x_0` to reduced words of `x_j` and keeps the ascents. -/
theorem chainW_spec {N L : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} (ha : IsRedB (2 * N) a (L + 1))
    (hX : prodB (2 * N) a (L + 1) = xP N 0 (Nat.zero_le _)) :
    ∀ j (hj : j ≤ N), IsRedB (2 * N) (chainW N L hN j a) (L + 1) ∧
      prodB (2 * N) (chainW N L hN j a) (L + 1) = xP N j hj ∧
      ∀ t, t + 1 ≤ L → (chainW N L hN j a t < chainW N L hN j a (t + 1) ↔ a t < a (t + 1)) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨ha, hX, fun _ _ => Iff.rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [chainW_succ hN hj]
    obtain ⟨g1, g2, g3⟩ := chain_step hN (by omega) hj h1 h2
    exact ⟨g1, g2, fun t ht => (g3 t ht).trans (h3 t ht)⟩

/-- **The chain is injective.** -/
theorem chainW_inj {N L : ℕ} (hN : 1 ≤ N) {a a' : ℕ → ℕ} (ha : IsRedB (2 * N) a (L + 1))
    (hX : prodB (2 * N) a (L + 1) = xP N 0 (Nat.zero_le _)) (ha' : IsRedB (2 * N) a' (L + 1))
    (hX' : prodB (2 * N) a' (L + 1) = xP N 0 (Nat.zero_le _)) :
    ∀ j, j ≤ N → chainW N L hN j a = chainW N L hN j a' → a = a' := by
  intro j
  induction j with
  | zero => exact fun _ e => e
  | succ j ih =>
    intro hj e
    rw [chainW_succ hN hj, chainW_succ hN hj] at e
    obtain ⟨h1, h2, -⟩ := chainW_spec hN ha hX j (by omega)
    obtain ⟨h1', h2', -⟩ := chainW_spec hN ha' hX' j (by omega)
    exact ih (by omega) (chain_step_inj hN (by omega) hj h1 h2 h1' h2' e)

end ZetaLis.KStar
