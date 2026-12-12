import ZetaLis.T2.Wire

/-!
# Little bumps that drag one wire upwards (towards (T2), step (C))

A state `(w, k)` of the bump: the word `w` with the moving crossing in column `k`. The invariant
`BInv` says that deleting column `k` leaves a reduced word of a fixed `V`, and that in column `k`
the upper swap moves the wire `J` up. While `w` is not reduced, the pair crossed in column `k`
crosses again in exactly one other column (`partnerB`), where `J` moves down; that column is
pushed up next (`bump_step`).
-/

namespace ZetaLis.KStar

open Finset
open scoped symmDiff

variable {M L : ℕ}

/-! ### The partner column -/

open Classical in
/-- The other column of `w` with the same reflection as column `k`. -/
noncomputable def partnerB (M L : ℕ) (w : ℕ → ℕ) (k : ℕ) : ℕ :=
  if h : ∃ l, l ≤ L ∧ l ≠ k ∧ reflB M w l = reflB M w k then Nat.find h else k

lemma refl_delB_col {w : ℕ → ℕ} {k : ℕ} (hk : k ≤ L) {l : ℕ} (hl : l ≤ L) (hlk : l ≠ k)
    (he : reflB M w l = reflB M w k) :
    (if l < k then l else l - 1) < L ∧
      reflB M (delB w k) (if l < k then l else l - 1) = reflB M w k := by
  split_ifs with h
  · exact ⟨by omega, by rw [reflB_delB_of_lt h, he]⟩
  · refine ⟨by omega, ?_⟩
    have := reflB_delB_of_ge (M := M) (a := w) (k := k) (t := l - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), he] at this
    calc reflB M (delB w k) (l - 1)
        = (reflB M w k)⁻¹ * (reflB M w k * reflB M (delB w k) (l - 1) * (reflB M w k)⁻¹) *
          reflB M w k := by group
      _ = (reflB M w k)⁻¹ * reflB M w k * reflB M w k := by rw [← this]
      _ = reflB M w k := by group

lemma partner_unique {w : ℕ → ℕ} {k : ℕ} (hk : k ≤ L) (hu : IsRedB M (delB w k) L)
    {l l' : ℕ} (hl : l ≤ L) (hl' : l' ≤ L) (hlk : l ≠ k) (hl'k : l' ≠ k)
    (he : reflB M w l = reflB M w k) (he' : reflB M w l' = reflB M w k) : l = l' := by
  obtain ⟨h1, e1⟩ := refl_delB_col hk hl hlk he
  obtain ⟨h2, e2⟩ := refl_delB_col hk hl' hl'k he'
  have := hu.reflB_inj h1 h2 (e1.trans e2.symm)
  split_ifs at this <;> omega

lemma partnerB_eq {w : ℕ → ℕ} {k : ℕ} (hk : k ≤ L) (hu : IsRedB M (delB w k) L) {l : ℕ}
    (hl : l ≤ L) (hlk : l ≠ k) (he : reflB M w l = reflB M w k) : partnerB M L w k = l := by
  classical
  have h : ∃ l, l ≤ L ∧ l ≠ k ∧ reflB M w l = reflB M w k := ⟨l, hl, hlk, he⟩
  unfold partnerB
  rw [dif_pos h]
  obtain ⟨a1, a2, a3⟩ := Nat.find_spec h
  exact partner_unique hk hu a1 hl a2 hlk a3 he

/-! ### Wires that never move -/

lemma not_mem_invs_of_fixed {V : Equiv.Perm (Fin (2 * M))} {c : ℕ}
    (hV : ∀ q : Fin (2 * M), c ≤ q.val → V q = q) {x z : Fin (2 * M)} (hz : c ≤ z.val)
    (hxz : x ≠ z) : sortPair x z ∉ invs V := by
  have hVs : ∀ q : Fin (2 * M), c ≤ q.val → V.symm q = q := by
    intro q hq
    apply V.injective
    rw [Equiv.apply_symm_apply, hV q hq]
  rw [mem_invs_sortPair hxz, hVs z hz]
  by_cases hx : c ≤ x.val
  · rw [hVs x hx]
    rcases lt_or_gt_of_ne hxz with h | h
    · simp only [h, true_iff, not_lt]
      exact h.le
    · simp only [h, iff_true]
      exact not_lt.2 h.le |> fun h' => by
        intro h''
        exact absurd h (not_lt.2 h''.le)
  · have hlt : (V.symm x).val < c := by
      by_contra h
      have := hV _ (by omega : c ≤ (V.symm x).val)
      rw [Equiv.apply_symm_apply] at this
      have e := congrArg Fin.val this
      omega
    have h1 : x < z := by rw [Fin.lt_def]; omega
    simp only [h1, true_iff, not_lt, Fin.le_def]
    omega

/-- **Letters of a reduced word stay below the wires its product fixes.** -/
lemma IsRedB.fixed_states {a : ℕ → ℕ} (h : IsRedB M a L) {c : ℕ} (hMc : M < c)
    (hV : ∀ q : Fin (2 * M), c ≤ q.val → prodB M a L q = q) :
    ∀ t, t ≤ L → (∀ q : Fin (2 * M), c ≤ q.val → prodB M a t q = q) ∧
      (t < L → a t = 0 ∨ M + a t < c) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨fun q _ => by rw [prodB_zero]; rfl, fun _ => ?_⟩
    by_contra hc
    push_neg at hc
    obtain ⟨h0, hMt⟩ := hc
    have hd : 0 < a 0 := Nat.pos_of_ne_zero h0
    have hdM := h.lt 0 (by omega)
    have hmem : sortPair (prodB M a 0 ⟨M - 1 + a 0, by omega⟩)
        (prodB M a 0 ⟨M - 1 + a 0 + 1, by omega⟩) ∈ invs (prodB M a L) := by
      rw [h.mem_invs le_rfl]
      refine ⟨0, by omega, ?_⟩
      rw [reflB_pos hd hdM]
      rw [cp_swap_mul_swap]
      · exact mem_insert_self _ _
      all_goals
        exact fun e => absurd (congrArg Fin.val ((prodB M a 0).injective e)) (by simp <;> omega)
    simp only [prodB_zero, Equiv.Perm.one_apply] at hmem
    exact not_mem_invs_of_fixed hV (x := ⟨M - 1 + a 0, by omega⟩)
      (z := ⟨M - 1 + a 0 + 1, by omega⟩) (by simp <;> omega)
      (fun e => absurd (congrArg Fin.val e) (by simp)) hmem
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hdM := h.lt t (by omega)
    have hbound : a t = 0 ∨ M + a t < c := ih2 (by omega)
    refine ⟨fun q hq => ?_, fun htL => ?_⟩
    · rw [prodB_succ, Equiv.Perm.mul_apply]
      have hτ : tau M (a t) q = q := by
        apply Fin.ext
        rcases Nat.eq_zero_or_pos (a t) with h0 | hd
        · rw [h0, tau_zero_val (by omega)]
          split_ifs <;> omega
        · rw [tau_val hd hdM]
          split_ifs <;> omega
      rw [hτ, ih1 q hq]
    · by_contra hc
      push_neg at hc
      obtain ⟨h0, hMt⟩ := hc
      have hd : 0 < a (t + 1) := Nat.pos_of_ne_zero h0
      have hdM' := h.lt (t + 1) htL
      set Q := prodB M a (t + 1)
      have hQfix : ∀ q : Fin (2 * M), c ≤ q.val → Q q = q := by
        intro q hq
        show prodB M a (t + 1) q = q
        rw [prodB_succ, Equiv.Perm.mul_apply]
        have hτ : tau M (a t) q = q := by
          apply Fin.ext
          rcases Nat.eq_zero_or_pos (a t) with h0 | hd
          · rw [h0, tau_zero_val (by omega)]
            split_ifs <;> omega
          · rw [tau_val hd hdM]
            split_ifs <;> omega
        rw [hτ, ih1 q hq]
      have hmem : sortPair (Q ⟨M - 1 + a (t + 1), by omega⟩)
          (Q ⟨M - 1 + a (t + 1) + 1, by omega⟩) ∈ invs (prodB M a L) := by
        rw [h.mem_invs le_rfl]
        refine ⟨t + 1, by omega, ?_⟩
        rw [reflB_pos hd hdM']
        rw [cp_swap_mul_swap]
        · exact mem_insert_self _ _
        all_goals exact fun e => absurd (congrArg Fin.val (Q.injective e)) (by simp <;> omega)
      rw [hQfix ⟨M - 1 + a (t + 1) + 1, by omega⟩ (by simp <;> omega)] at hmem
      exact not_mem_invs_of_fixed hV (by simp <;> omega)
        (fun e => absurd (congrArg Fin.val (Q.injective (e.trans
          (hQfix ⟨M - 1 + a (t + 1) + 1, by omega⟩ (by simp <;> omega)).symm))) (by simp)) hmem

/-! ### The invariant -/

/-- The bump invariant for the state `(w, k)`: deleting column `k` leaves a reduced word of `V`
(of length `L`), and the upper swap of column `k` (a letter `≥ 1`) moves the wire `J` up. -/
structure BInv (M L : ℕ) (V : Equiv.Perm (Fin (2 * M))) (J : Fin (2 * M)) (w : ℕ → ℕ)
    (k : ℕ) : Prop where
  hk : k ≤ L
  red : IsRedB M (delB w k) L
  fin : prodB M (delB w k) L = V
  pos : 0 < w k
  ltM : w k < M
  wire : ((prodB M w k).symm J).val = M - 1 + w k

variable {V : Equiv.Perm (Fin (2 * M))} {J : Fin (2 * M)}

namespace BInv

variable {w : ℕ → ℕ} {k : ℕ} (h : BInv M L V J w k)
include h

lemma wire_eq : prodB M w k ⟨M - 1 + w k, by have := h.ltM; omega⟩ = J := by
  have := h.wire
  apply (prodB M w k).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Fin.ext this.symm

lemma letters : ∀ u, u < L + 1 → w u < M :=
  letters_of_delB h.hk h.red.lt h.ltM

/-- When `w` is reduced: the wire above `J` in column `k` does not cross `J` in the deleted
word. -/
lemma not_mem_of_red (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hred : IsRedB M w (L + 1))
    {y : Fin (2 * M)} (hy : ((prodB M w k).symm y).val = M - 1 + w k + 1) :
    sortPair J y ∉ invs V := by
  intro hmem
  have hkM := h.ltM
  have hw := h.wire_eq
  have hy' : prodB M w k ⟨M - 1 + w k + 1, by omega⟩ = y := by
    apply (prodB M w k).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext hy.symm
  have eV : invs V = invs (prodB M (delB w k) L) := by rw [h.fin]
  rw [eV, ← hw, ← hy'] at hmem
  rw [eV, ← hw] at hJJ
  obtain ⟨l, hl, hlk, -, -, -, -, he⟩ := exists_partner h.hk h.red h.pos h.ltM hJJ hmem
  exact hlk (hred.reflB_inj (by omega) (by have := h.hk; omega) he)

/-- When `w` is reduced, its product is `V` relabelled by the reflection of column `k`. -/
lemma prod_of_red : prodB M w (L + 1) = reflB M w k * V := by
  rw [prodB_delB_succ h.hk, h.fin]

end BInv

/-- **One step of the bump.** -/
theorem bump_step (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {w : ℕ → ℕ} {k : ℕ}
    (h : BInv M L V J w k) (hnot : ¬ IsRedB M w (L + 1)) :
    partnerB M L w k ≤ L ∧ partnerB M L w k ≠ k ∧
      reflB M w (partnerB M L w k) = reflB M w k ∧
      BInv M L V J (pushB w (partnerB M L w k)) (partnerB M L w k) := by
  have hw := h.wire_eq
  have hmem := mem_invs_of_not_red h.hk h.red h.pos h.ltM hnot
  have hJJ' := hJJ
  rw [← h.fin, ← hw] at hJJ'
  obtain ⟨l, hl, hlk, hlpos, hlM, hJl, hyl, he⟩ := exists_partner h.hk h.red h.pos h.ltM hJJ' hmem
  have hp : partnerB M L w k = l := partnerB_eq h.hk h.red hl hlk he
  rw [hp]
  refine ⟨hl, hlk, he, ?_⟩
  -- the letter in column `l` is a letter of the deleted word, so it is below `M - 1`
  have hkL := h.hk
  have hfix := h.red.fixed_states (c := 2 * M - 1) (by omega) (by rw [h.fin]; exact htop)
  have hlu : w l = 0 ∨ M + w l < 2 * M - 1 := by
    rcases lt_or_gt_of_ne hlk with h1 | h1
    · have := (hfix l (by omega)).2 (by omega)
      rwa [delB_of_lt h1] at this
    · have := (hfix (l - 1) (by omega)).2 (by omega)
      rwa [delB_of_ge (by omega), Nat.sub_add_cancel (by omega)] at this
  have hlM' : w l + 1 < M := by omega
  have hdel : delB (pushB w l) l = delB w l := delB_pushB w l
  have hlet := h.letters
  have hfin' : prodB M (delB w l) L = V := by
    have e1 := prodB_delB_succ (M := M) (a := w) (k := l) (t := L) hl
    have e2 := prodB_delB_succ (M := M) (a := w) (k := k) (t := L) h.hk
    rw [e1, he, h.fin] at e2
    exact mul_left_cancel e2
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdel]
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases lt_or_ge u l with h1 | h1
      · rw [delB_of_lt h1]; exact hlet u (by omega)
      · rw [delB_of_ge h1]; exact hlet (u + 1) (by omega)
    · rw [hfin', ← h.fin, h.red.card]
      have s1 := swB_delB (a := w) (k := k) h.hk
      have s2 := swB_delB (a := w) (k := l) hl
      have n1 : nsw (w k) = 2 := by unfold nsw; rw [if_neg (by have := h.pos; omega)]
      have n2 : nsw (w l) = 2 := by unfold nsw; rw [if_neg (by omega)]
      omega
  · rw [hdel, hfin']
  · rw [pushB_self]; omega
  · rw [pushB_self]; exact hlM'
  · rw [prodB_pushB_of_le le_rfl, pushB_self]
    rw [hw] at hJl
    rw [hJl]
    omega

/-! ### Iterating -/

open Classical in
/-- One step of the bump: stop if the word is reduced, else push the partner column. -/
noncomputable def bstep (M L : ℕ) (st : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  if IsRedB M st.1 (L + 1) then st
  else (pushB st.1 (partnerB M L st.1 st.2), partnerB M L st.1 st.2)

lemma bstep_of_red {st : (ℕ → ℕ) × ℕ} (h : IsRedB M st.1 (L + 1)) : bstep M L st = st := by
  unfold bstep
  rw [if_pos h]

lemma bstep_of_not {st : (ℕ → ℕ) × ℕ} (h : ¬ IsRedB M st.1 (L + 1)) :
    bstep M L st = (pushB st.1 (partnerB M L st.1 st.2), partnerB M L st.1 st.2) := by
  unfold bstep
  rw [if_neg h]

/-- The sum of the letters. -/
def lsum (L : ℕ) (w : ℕ → ℕ) : ℕ := ∑ u ∈ range (L + 1), w u

lemma lsum_pushB {w : ℕ → ℕ} {l : ℕ} (hl : l ≤ L) : lsum L (pushB w l) = lsum L w + 1 := by
  unfold lsum
  have : ∀ x, pushB w l x = w x + (if x = l then 1 else 0) := by
    intro x
    by_cases hx : x = l
    · subst hx; rw [pushB_self, if_pos rfl]
    · rw [pushB_of_ne hx, if_neg hx, Nat.add_zero]
  rw [sum_congr rfl (fun x _ => this x), sum_add_distrib, sum_ite_eq',
    if_pos (mem_range.2 (by omega))]

lemma lsum_le {w : ℕ → ℕ} (hw : ∀ u, u < L + 1 → w u < M) : lsum L w ≤ (L + 1) * M := by
  unfold lsum
  calc ∑ u ∈ range (L + 1), w u ≤ ∑ u ∈ range (L + 1), M :=
        sum_le_sum fun u hu => (hw u (mem_range.1 hu)).le
    _ = (L + 1) * M := by simp

/-- Along the iteration the invariant holds, and until the word is reduced, the letter sum grows by
one per step. -/
lemma bstep_iter (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {st : (ℕ → ℕ) × ℕ}
    (h : BInv M L V J st.1 st.2) :
    ∀ n, BInv M L V J ((bstep M L)^[n] st).1 ((bstep M L)^[n] st).2 ∧
      (IsRedB M ((bstep M L)^[n] st).1 (L + 1) ∨
        lsum L ((bstep M L)^[n] st).1 = lsum L st.1 + n) := by
  intro n
  induction n with
  | zero => exact ⟨h, Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Function.iterate_succ_apply']
    set s := (bstep M L)^[n] st
    by_cases hr : IsRedB M s.1 (L + 1)
    · unfold bstep
      rw [if_pos hr]
      exact ⟨ih1, Or.inl hr⟩
    · obtain ⟨hl, -, -, hinv⟩ := bump_step hJJ hM htop ih1 hr
      unfold bstep
      rw [if_neg hr]
      refine ⟨hinv, Or.inr ?_⟩
      rcases ih2 with h' | h'
      · exact absurd h' hr
      · simp only
        rw [lsum_pushB hl, h']
        ring

/-- **The bump terminates**: after `(L + 1) M + 1` steps the word is reduced. -/
lemma bstep_red (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {st : (ℕ → ℕ) × ℕ}
    (h : BInv M L V J st.1 st.2) :
    IsRedB M ((bstep M L)^[(L + 1) * M + 1] st).1 (L + 1) := by
  obtain ⟨h1, h2⟩ := bstep_iter hJJ hM htop h ((L + 1) * M + 1)
  rcases h2 with h2 | h2
  · exact h2
  · have := lsum_le h1.letters
    omega

/-! ### The first push -/

/-- **The initial state.** If `J` and its mirror cross in the reduced word `a` of `X`, with no wire
ending between them, then the first push gives a state satisfying the invariant for
`V = (J̄ J) · X`. -/
theorem base_state {a : ℕ → ℕ} (ha : IsRedB M a (L + 1)) {X : Equiv.Perm (Fin (2 * M))}
    (hX : prodB M a (L + 1) = X) (hM : 1 < M) (hJM : M ≤ J.val)
    (hJinv : sortPair (Fin.rev J) J ∈ invs X)
    (hc : ∀ γ, Fin.rev J < γ → γ < J → ¬ (X.symm J < X.symm γ ∧ X.symm γ < X.symm (Fin.rev J))) :
    ∃ c0, c0 ≤ L ∧ a c0 = 0 ∧ sortPair (Fin.rev J) J ∈ cp (reflB M a c0) ∧
      BInv M L (Equiv.swap (Fin.rev J) J * X) J (pushB a c0) c0 := by
  have hrJ : Fin.rev J < J := by rw [Fin.lt_def, Fin.val_rev]; have := J.isLt; omega
  have hne : Fin.rev J ≠ J := ne_of_lt hrJ
  rw [← hX] at hJinv
  obtain ⟨c0, hc0, hcp⟩ := (ha.mem_invs le_rfl).1 hJinv
  set Q := prodB M a c0
  have hQs : IsSymm Q := isSymm_prodB M a c0
  have hrevpos : (Q.symm (Fin.rev J)).val = 2 * M - 1 - (Q.symm J).val := by
    rw [hQs.symm_rev, Fin.val_rev]; omega
  have hstat : sortPair (Fin.rev J) J ∉ invs Q := by
    rw [ha.mem_invs_iff_lt hc0 (by omega) hcp]
    exact lt_irrefl _
  rw [mem_invs_sortPair hne] at hstat
  have hbelow : Q.symm (Fin.rev J) < Q.symm J := by
    have hne' : Q.symm (Fin.rev J) ≠ Q.symm J := fun e => hne (Q.symm.injective e)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact h
    · exact absurd ⟨fun _ => h, fun _ => hrJ⟩ hstat
  have hdM := ha.lt c0 hc0
  have ha0 : a c0 = 0 := by
    by_contra h0
    have hd : 0 < a c0 := Nat.pos_of_ne_zero h0
    have key : ∀ q q' : Fin (2 * M), Fin.rev J = Q q → J = Q q' →
        (Q.symm J).val + (Q.symm (Fin.rev J)).val = q.val + q'.val := by
      intro q q' h1 h2
      rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      ring
    have hsum : (Q.symm J).val + (Q.symm (Fin.rev J)).val = 2 * M - 1 := by
      have := (Q.symm J).isLt
      omega
    rcases mem_cp_reflB_pos hd hdM hcp with (⟨e1, e2⟩ | ⟨e1, e2⟩) | (⟨e1, e2⟩ | ⟨e1, e2⟩) <;>
      · have := key _ _ e1 e2
        simp only at this
        omega
  rcases mem_cp_reflB_zero (by omega) ha0 hne hcp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  swap
  · exfalso
    rw [e1, e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.lt_def] at hbelow
    simp at hbelow
  have hJpos : (Q.symm J).val = M := by
    rw [e2, Equiv.symm_apply_apply]; simp; omega
  have hrefl : reflB M a c0 = Equiv.swap (Fin.rev J) J := by
    rw [reflB_zero (by omega) ha0, ← e1, ← e2]
  have hfin : prodB M (delB a c0) L = Equiv.swap (Fin.rev J) J * X := by
    have := prodB_delB_succ (M := M) (a := a) (k := c0) (t := L) (by omega)
    rw [hrefl, hX] at this
    rw [this, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hXinv : X.symm J < X.symm (Fin.rev J) := by
    rw [hX] at hJinv
    exact ((mem_invs_sortPair hne).1 hJinv).1 hrJ
  have hcard := card_invs_swap_mul_add_one X hrJ hXinv hc
  refine ⟨c0, by omega, ha0, hcp, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [delB_pushB]
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases lt_or_ge u c0 with h1 | h1
      · rw [delB_of_lt h1]; exact ha.lt u (by omega)
      · rw [delB_of_ge h1]; exact ha.lt (u + 1) (by omega)
    · rw [hfin]
      have s1 := swB_delB (a := a) (k := c0) (L := L) (by omega)
      rw [ha0] at s1
      have h2 := ha.card
      rw [hX] at h2
      unfold nsw at s1
      simp only [if_pos] at s1
      omega
  · rw [delB_pushB, hfin]
  · rw [pushB_self]; omega
  · rw [pushB_self]; omega
  · rw [prodB_pushB_of_le le_rfl, pushB_self, ha0]
    show (Q.symm J).val = _
    rw [hJpos]
    omega

/-! ### Running the bump backwards -/

/-- Decrease the letter in column `l` by one. -/
def unpushB (w : ℕ → ℕ) (l : ℕ) : ℕ → ℕ := Function.update w l (w l - 1)

lemma unpushB_pushB (w : ℕ → ℕ) (l : ℕ) : unpushB (pushB w l) l = w := by
  funext u
  unfold unpushB pushB
  by_cases h : u = l
  · subst h
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- One step backwards. -/
noncomputable def rstep (M L : ℕ) (st : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ :=
  (unpushB st.1 st.2, partnerB M L (unpushB st.1 st.2) st.2)

lemma rstep_bstep (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {st : (ℕ → ℕ) × ℕ}
    (h : BInv M L V J st.1 st.2) (hnot : ¬ IsRedB M st.1 (L + 1)) :
    rstep M L (bstep M L st) = st ∧ unpushB (bstep M L st).1 (bstep M L st).2 = st.1 := by
  obtain ⟨hl, hlk, he, hinv⟩ := bump_step hJJ hM htop h hnot
  have hb : bstep M L st = (pushB st.1 (partnerB M L st.1 st.2), partnerB M L st.1 st.2) := by
    unfold bstep
    rw [if_neg hnot]
  rw [hb]
  refine ⟨?_, unpushB_pushB _ _⟩
  unfold rstep
  simp only [unpushB_pushB]
  have hred := hinv.red
  rw [delB_pushB] at hred
  rw [partnerB_eq hl hred h.hk (Ne.symm hlk) he.symm]

/-- Once the word is reduced the iteration stops. -/
lemma bstep_iter_stop {st : (ℕ → ℕ) × ℕ} (h : IsRedB M st.1 (L + 1)) (n : ℕ) :
    (bstep M L)^[n] st = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold bstep
    rw [if_pos h]

/-- The first time the word is reduced. -/
noncomputable def btime (M L : ℕ) (st : (ℕ → ℕ) × ℕ) : ℕ := by
  classical exact
    if h : ∃ n, IsRedB M ((bstep M L)^[n] st).1 (L + 1) then Nat.find h else 0

lemma btime_spec (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {st : (ℕ → ℕ) × ℕ}
    (h : BInv M L V J st.1 st.2) :
    IsRedB M ((bstep M L)^[btime M L st] st).1 (L + 1) ∧
      (∀ n, n < btime M L st → ¬ IsRedB M ((bstep M L)^[n] st).1 (L + 1)) ∧
      (bstep M L)^[(L + 1) * M + 1] st = (bstep M L)^[btime M L st] st := by
  classical
  have hex : ∃ n, IsRedB M ((bstep M L)^[n] st).1 (L + 1) := ⟨_, bstep_red hJJ hM htop h⟩
  have e : btime M L st = Nat.find hex := by unfold btime; rw [dif_pos hex]
  refine ⟨by rw [e]; exact Nat.find_spec hex,
    fun n hn => by rw [e] at hn; exact Nat.find_min hex hn,
    ?_⟩
  have hle : btime M L st ≤ (L + 1) * M + 1 := by
    rw [e]; exact Nat.find_min' hex (bstep_red hJJ hM htop h)
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply,
    bstep_iter_stop (by rw [e]; exact Nat.find_spec hex)]

/-- Running the trace backwards from its end. -/
lemma rstep_trace (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {st : (ℕ → ℕ) × ℕ}
    (h : BInv M L V J st.1 st.2) :
    ∀ i, i ≤ btime M L st →
      (rstep M L)^[i] ((bstep M L)^[btime M L st] st) = (bstep M L)^[btime M L st - i] st := by
  intro i hi
  obtain ⟨-, hnr, -⟩ := btime_spec hJJ hM htop h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    set n := btime M L st - (i + 1)
    have hn : btime M L st - i = n + 1 := by omega
    rw [hn, Function.iterate_succ_apply']
    have hinv := (bstep_iter hJJ hM htop h n).1
    exact (rstep_bstep hJJ hM htop hinv (hnr n (by omega))).1

lemma bump_inj_aux (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {a a' : ℕ → ℕ} {c c' : ℕ}
    (ha : IsRedB M a (L + 1))
    (h : BInv M L V J (pushB a c) c) (h' : BInv M L V J (pushB a' c') c')
    (hTT : btime M L (pushB a c, c) ≤ btime M L (pushB a' c', c'))
    (e : (bstep M L)^[btime M L (pushB a c, c)] (pushB a c, c) =
      (bstep M L)^[btime M L (pushB a' c', c')] (pushB a' c', c')) : a = a' := by
  set st : (ℕ → ℕ) × ℕ := (pushB a c, c) with hst
  set st' : (ℕ → ℕ) × ℕ := (pushB a' c', c') with hst'
  set T := btime M L st
  set T' := btime M L st'
  obtain ⟨-, hnr', -⟩ := btime_spec hJJ hM htop (st := st') h'
  have r1 := rstep_trace hJJ hM htop (st := st) h T le_rfl
  have r2 := rstep_trace hJJ hM htop (st := st') h' T hTT
  rw [e, r2, Nat.sub_self, Function.iterate_zero, id] at r1
  -- now `r1 : tr' (T' - T) = st`
  have hua : unpushB st.1 st.2 = a := unpushB_pushB a c
  have hua' : unpushB st'.1 st'.2 = a' := unpushB_pushB a' c'
  rcases Nat.eq_zero_or_pos (T' - T) with h0 | hpos
  · rw [h0, Function.iterate_zero, id] at r1
    rw [← hua, ← hua', r1]
  · exfalso
    set d := T' - T
    have hd : d = (d - 1) + 1 := by omega
    rw [hd, Function.iterate_succ_apply'] at r1
    have hinv := (bstep_iter hJJ hM htop (st := st') h' (d - 1)).1
    have hnot := hnr' (d - 1) (by omega)
    have := (rstep_bstep hJJ hM htop hinv hnot).2
    rw [r1, hua] at this
    exact hnot (this ▸ ha)

/-- **The bump is injective** on initial states coming from reduced words. -/
theorem bump_inj (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {a a' : ℕ → ℕ} {c c' : ℕ}
    (ha : IsRedB M a (L + 1)) (ha' : IsRedB M a' (L + 1))
    (h : BInv M L V J (pushB a c) c) (h' : BInv M L V J (pushB a' c') c')
    (e : (bstep M L)^[(L + 1) * M + 1] (pushB a c, c) =
      (bstep M L)^[(L + 1) * M + 1] (pushB a' c', c')) : a = a' := by
  obtain ⟨-, -, e1⟩ := btime_spec hJJ hM htop (st := (pushB a c, c)) h
  obtain ⟨-, -, e2⟩ := btime_spec hJJ hM htop (st := (pushB a' c', c')) h'
  rw [e1, e2] at e
  rcases le_total (btime M L (pushB a c, c)) (btime M L (pushB a' c', c')) with hTT | hTT
  · exact bump_inj_aux hJJ hM htop ha h h' hTT e
  · exact (bump_inj_aux hJJ hM htop ha' h' h hTT e.symm).symm

/-! ### Descents -/

lemma adj_eq_reflB {a : ℕ → ℕ} {t : ℕ} (h : a t = a (t + 1)) : reflB M a (t + 1) = reflB M a t := by
  unfold reflB
  rw [prodB_succ, ← h]
  group

lemma IsRedB.adj_ne {a : ℕ → ℕ} (h : IsRedB M a L) {t : ℕ} (ht : t + 1 < L) : a t ≠ a (t + 1) := by
  intro e
  have := h.reflB_inj (by omega) (by omega) (adj_eq_reflB e)
  omega

/-- The descent invariant: adjacent letters compare as in `a`, except for one possible equal pair
next to the moving column. -/
def DInv (L : ℕ) (a w : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ t, t + 1 ≤ L → (w t ≠ w (t + 1) → (w t < w (t + 1) ↔ a t < a (t + 1))) ∧
    (w t = w (t + 1) → (t = k ∧ a t < a (t + 1)) ∨ (t + 1 = k ∧ a (t + 1) < a t))

lemma dinv_base {a : ℕ → ℕ} (ha : IsRedB M a (L + 1)) {c : ℕ} (hc : a c = 0) :
    DInv L a (pushB a c) c := by
  intro t ht
  have hne := ha.adj_ne (t := t) (by omega)
  by_cases h1 : t = c
  · subst h1
    rw [pushB_self, pushB_of_ne (by omega)]
    rw [hc] at hne ⊢
    constructor
    · intro h'; constructor <;> intro _ <;> omega
    · intro h; left; exact ⟨rfl, by omega⟩
  · by_cases h2 : t + 1 = c
    · subst h2
      rw [pushB_self, pushB_of_ne h1]
      rw [hc] at hne ⊢
      constructor
      · intro h'; constructor <;> intro _ <;> omega
      · intro h; right; exact ⟨rfl, by omega⟩
    · rw [pushB_of_ne h1, pushB_of_ne h2]
      exact ⟨fun _ => Iff.rfl, fun h => absurd h hne⟩

lemma dinv_final {a w : ℕ → ℕ} {k : ℕ} (hD : DInv L a w k) (hred : IsRedB M w (L + 1)) :
    ∀ t, t + 1 ≤ L → (w t < w (t + 1) ↔ a t < a (t + 1)) :=
  fun t ht => (hD t ht).1 (hred.adj_ne (by omega))

lemma dinv_step (hJJ : sortPair (Fin.rev J) J ∉ invs V) (hM : 1 < M)
    (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → V q = q) {a w : ℕ → ℕ} {k : ℕ}
    (hadj : ∀ t, t + 1 ≤ L → a t ≠ a (t + 1)) (hD : DInv L a w k) (hB : BInv M L V J w k)
    (hnot : ¬ IsRedB M w (L + 1)) : DInv L a (pushB w (partnerB M L w k)) (partnerB M L w k) := by
  obtain ⟨hl, hlk, -, -⟩ := bump_step hJJ hM htop hB hnot
  have hkL := hB.hk
  -- an equal pair next to `k` forces the partner
  have hR : ∀ t, t + 1 ≤ L → w t = w (t + 1) →
      (t = k → partnerB M L w k = k + 1) ∧ (t + 1 = k → partnerB M L w k = k - 1) := by
    intro t ht he
    constructor
    · rintro rfl
      exact partnerB_eq hB.hk hB.red ht (by omega) (adj_eq_reflB he)
    · intro htk
      subst htk
      exact partnerB_eq hB.hk hB.red (by omega) (by omega)
        (by rw [Nat.add_sub_cancel]; exact (adj_eq_reflB he).symm)
  generalize partnerB M L w k = l at hl hlk hR ⊢
  intro t ht
  have hDt := hD t ht
  have hat := hadj t ht
  by_cases h1 : t = l
  · subst h1
    rw [pushB_self, pushB_of_ne (by omega)]
    rcases lt_trichotomy (w t) (w (t + 1)) with h | h | h
    · have := (hDt.1 (ne_of_lt h)).1 h
      constructor
      · intro h'; constructor <;> intro _ <;> omega
      · intro he; left; exact ⟨rfl, this⟩
    · rcases hDt.2 h with ⟨htk, -⟩ | ⟨htk, hlt⟩
      · exact absurd htk hlk
      · constructor
        · intro _; constructor <;> intro h' <;> omega
        · intro he; omega
    · have := hDt.1 (ne_of_gt h)
      have h' : ¬ a t < a (t + 1) := fun h'' => absurd (this.2 h'') (by omega)
      constructor
      · intro _; constructor <;> intro h'' <;> [omega; exact absurd h'' h']
      · intro he; omega
  · by_cases h2 : t + 1 = l
    · subst h2
      rw [pushB_self, pushB_of_ne h1]
      rcases lt_trichotomy (w t) (w (t + 1)) with h | h | h
      · have := (hDt.1 (ne_of_lt h)).1 h
        constructor
        · intro _; constructor <;> intro _ <;> omega
        · intro he; omega
      · rcases hDt.2 h with ⟨htk, hlt⟩ | ⟨htk, -⟩
        · constructor
          · intro _; constructor <;> intro _ <;> omega
          · intro he; omega
        · exact absurd htk hlk
      · have h' : ¬ a t < a (t + 1) := fun h'' => absurd ((hDt.1 (ne_of_gt h)).2 h'') (by omega)
        have h'' : a (t + 1) < a t := by omega
        constructor
        · intro _; constructor <;> intro h3 <;> [omega; exact absurd h3 h']
        · intro he; right; exact ⟨rfl, h''⟩
    · rw [pushB_of_ne h1, pushB_of_ne h2]
      refine ⟨hDt.1, fun he => ?_⟩
      exfalso
      rcases hDt.2 he with ⟨htk, -⟩ | ⟨htk, -⟩
      · exact h2 (by have := (hR t ht he).1 htk; omega)
      · exact h1 (by have := (hR t ht he).2 htk; omega)

/-! ### The bump as a map on reduced words -/

open Classical in
/-- The column where `J` crosses its mirror. -/
noncomputable def bcol (M L : ℕ) (J : Fin (2 * M)) (a : ℕ → ℕ) : ℕ :=
  if h : ∃ t, t ≤ L ∧ sortPair (Fin.rev J) J ∈ cp (reflB M a t) then Nat.find h else 0

/-- The final state of the bump started at the crossing of `J` with its mirror. -/
noncomputable def bfinal (M L : ℕ) (J : Fin (2 * M)) (a : ℕ → ℕ) : (ℕ → ℕ) × ℕ :=
  (bstep M L)^[(L + 1) * M + 1] (pushB a (bcol M L J a), bcol M L J a)

section Map

variable {X : Equiv.Perm (Fin (2 * M))} (hM : 1 < M) (hJM : M ≤ J.val)
  (hJinv : sortPair (Fin.rev J) J ∈ invs X)
  (hc : ∀ γ, Fin.rev J < γ → γ < J → ¬ (X.symm J < X.symm γ ∧ X.symm γ < X.symm (Fin.rev J)))
  (hJJ : sortPair (Fin.rev J) J ∉ invs (Equiv.swap (Fin.rev J) J * X))
  (htop : ∀ q : Fin (2 * M), 2 * M - 1 ≤ q.val → (Equiv.swap (Fin.rev J) J * X) q = q)
include hM hJM hJinv hc hJJ htop

lemma bcol_spec {a : ℕ → ℕ} (ha : IsRedB M a (L + 1)) (hX : prodB M a (L + 1) = X) :
    BInv M L (Equiv.swap (Fin.rev J) J * X) J (pushB a (bcol M L J a)) (bcol M L J a) := by
  classical
  obtain ⟨c0, hc0, -, hcp, hB⟩ := base_state ha hX hM hJM hJinv hc
  have hex : ∃ t, t ≤ L ∧ sortPair (Fin.rev J) J ∈ cp (reflB M a t) := ⟨c0, hc0, hcp⟩
  have e : bcol M L J a = c0 := by
    unfold bcol
    rw [dif_pos hex]
    obtain ⟨h1, h2⟩ := Nat.find_spec hex
    exact ha.col_unique (by omega) (by omega) h2 hcp
  rw [e]
  exact hB

/-- **The bump map**: the output is a reduced word, the final state satisfies the invariant, and the
ascents are those of the input. -/
theorem bfinal_spec {a : ℕ → ℕ} (ha : IsRedB M a (L + 1)) (hX : prodB M a (L + 1) = X) :
    IsRedB M (bfinal M L J a).1 (L + 1) ∧
      BInv M L (Equiv.swap (Fin.rev J) J * X) J (bfinal M L J a).1 (bfinal M L J a).2 ∧
      ∀ t, t + 1 ≤ L → ((bfinal M L J a).1 t < (bfinal M L J a).1 (t + 1) ↔ a t < a (t + 1)) := by
  have hB := bcol_spec hM hJM hJinv hc hJJ htop ha hX
  set st : (ℕ → ℕ) × ℕ := (pushB a (bcol M L J a), bcol M L J a)
  have hred := bstep_red hJJ hM htop (st := st) hB
  have hinv := (bstep_iter hJJ hM htop (st := st) hB ((L + 1) * M + 1)).1
  refine ⟨hred, hinv, ?_⟩
  have ha0 : a (bcol M L J a) = 0 := by
    obtain ⟨c0, hc0, ha0, hcp, -⟩ := base_state ha hX hM hJM hJinv hc
    have hex : ∃ t, t ≤ L ∧ sortPair (Fin.rev J) J ∈ cp (reflB M a t) := ⟨c0, hc0, hcp⟩
    have e : bcol M L J a = c0 := by
      classical
      unfold bcol
      rw [dif_pos hex]
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      exact ha.col_unique (by omega) (by omega) h2 hcp
    rw [e]; exact ha0
  have hadj : ∀ t, t + 1 ≤ L → a t ≠ a (t + 1) := fun t ht => ha.adj_ne (by omega)
  have hD : ∀ n, DInv L a ((bstep M L)^[n] st).1 ((bstep M L)^[n] st).2 := by
    intro n
    induction n with
    | zero => exact dinv_base ha ha0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hBn := (bstep_iter hJJ hM htop (st := st) hB n).1
      by_cases hr : IsRedB M ((bstep M L)^[n] st).1 (L + 1)
      · rw [bstep_of_red hr]
        exact ih
      · rw [bstep_of_not hr]
        exact dinv_step hJJ hM htop hadj ih hBn hr
  exact dinv_final (hD _) hred

/-- **The bump map is injective.** -/
theorem bfinal_inj {a a' : ℕ → ℕ} (ha : IsRedB M a (L + 1)) (hX : prodB M a (L + 1) = X)
    (ha' : IsRedB M a' (L + 1)) (hX' : prodB M a' (L + 1) = X)
    (e : bfinal M L J a = bfinal M L J a') : a = a' :=
  bump_inj hJJ hM htop ha ha' (bcol_spec hM hJM hJinv hc hJJ htop ha hX)
    (bcol_spec hM hJM hJinv hc hJJ htop ha' hX') e

end Map

end ZetaLis.KStar
