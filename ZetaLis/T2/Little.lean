import ZetaLis.T2.Main
import ZetaLis.T2.Chain

/-!
# Step (C) of (T2): `HWLittle` is proved

A reduced word `b` of `w_0 ∈ B_N` (`RedB N`, ambient `N`) is moved to ambient `2N`, where it is a
reduced word of `x_0` (`isRedB_embed`). The chain `x_0 → ⋯ → x_N` (`chainW`) keeps reducedness and
ascents and is injective; a reduced word of `x_N = w_Gr` has no letter `0`, and subtracting `1`
from every letter gives a word in `RedA N` (`redA_of_final`). Hence `hwLittle : HWLittle N`.
-/

namespace ZetaLis.KStar

open Finset
open scoped symmDiff

/-! ### From ambient `N` to ambient `2N` -/

lemma tau_embed {N d : ℕ} (hd : d < N) (q : Fin (2 * (2 * N))) :
    (tau (2 * N) d q).val =
      if h : N ≤ q.val ∧ q.val < 3 * N then (tau N d ⟨q.val - N, by omega⟩).val + N
      else q.val := by
  have hN : 0 < N := by omega
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · rw [tau_zero_val (by omega)]
    split_ifs with h1 h2 h3 h4 <;> (try rw [tau_zero_val hN]) <;> (try simp only) <;>
      (try split_ifs) <;> omega
  · rw [tau_val hd0 (by omega)]
    split_ifs with h1 h2 h3 h4 h5 <;> (try rw [tau_val hd0 hd]) <;> (try simp only) <;>
      (try split_ifs) <;> omega

lemma prodB_embed {N : ℕ} {a : ℕ → ℕ} {t : ℕ} (ha : ∀ u, u < t → a u < N)
    (q : Fin (2 * (2 * N))) :
    (prodB (2 * N) a t q).val =
      if h : N ≤ q.val ∧ q.val < 3 * N then (prodB N a t ⟨q.val - N, by omega⟩).val + N
      else q.val := by
  induction t generalizing q with
  | zero =>
    rw [prodB_zero, prodB_zero]
    split_ifs <;> simp <;> omega
  | succ t ih =>
    rw [prodB_succ, Equiv.Perm.mul_apply, ih (fun u hu => ha u (by omega)), prodB_succ]
    simp only [Equiv.Perm.mul_apply]
    have hτ := tau_embed (ha t (by omega)) q
    by_cases h : N ≤ q.val ∧ q.val < 3 * N
    · have hτ' : N ≤ (tau (2 * N) (a t) q).val ∧ (tau (2 * N) (a t) q).val < 3 * N := by
        rw [hτ, dif_pos h]
        have := (tau N (a t) ⟨q.val - N, by omega⟩).isLt
        omega
      rw [dif_pos hτ', dif_pos h]
      congr 1
      exact congrArg (fun z => (prodB N a t z).val) (Fin.ext (by
        show (tau (2 * N) (a t) q).val - N = _
        rw [hτ, dif_pos h]
        simp))
    · rw [dif_neg h]
      have hq : tau (2 * N) (a t) q = q := Fin.ext (by rw [hτ, dif_neg h])
      rw [hq, dif_neg h]

/-- The product of a word of `RedB N`, moved to ambient `2N`, is `x_0`. -/
lemma prodB_extW_redB {N : ℕ} (hN : 1 ≤ N) {b : Fin (N * N) → Fin N} (hb : b ∈ RedB N) :
    prodB (2 * N) (extW N b) (N * N) = xP N 0 (Nat.zero_le _) := by
  rw [RedB, mem_filter] at hb
  have hprod : prodB N (extW N b) (N * N) = Fin.revPerm := by
    rw [← hb.2, List.map_ofFn]
    unfold prodB
    congr 1
    exact map_range_eq_ofFn _ _ fun i => by simp [extW_val]
  have hlt : ∀ u, u < N * N → extW N b u < N := by
    intro u hu
    rw [extW_of_lt b hu]
    exact (b ⟨u, hu⟩).isLt
  ext q
  rw [prodB_embed hlt, hprod, xP_val]
  unfold xv
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> simp [Fin.val_rev] at * <;> omega

/-! ### Counting inversions of `x_0` -/

lemma card_pairs_lt (N m : ℕ) :
    (((range (N + m)) ×ˢ (range (N + m))).filter fun p : ℕ × ℕ => N ≤ p.1 ∧ p.1 < p.2).card =
      ∑ i ∈ range m, i := by
  induction m with
  | zero =>
    rw [sum_range_zero, card_eq_zero, filter_eq_empty_iff]
    intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    omega
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    have e : (((range (N + (m + 1))) ×ˢ (range (N + (m + 1)))).filter
        fun p : ℕ × ℕ => N ≤ p.1 ∧ p.1 < p.2) =
        (((range (N + m)) ×ˢ (range (N + m))).filter fun p : ℕ × ℕ => N ≤ p.1 ∧ p.1 < p.2) ∪
          ((Ico N (N + m)) ×ˢ {N + m}) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_range, mem_union, mem_Ico, mem_singleton]
      omega
    rw [e, card_union_of_disjoint, card_product, card_singleton, Nat.card_Ico]
    · omega
    · rw [disjoint_left]
      intro p h1 h2
      simp only [mem_filter, mem_product, mem_range, mem_Ico, mem_singleton] at h1 h2
      omega

lemma card_invs_xP0 {N : ℕ} : (invs (xP N 0 (Nat.zero_le _))).card = N * (2 * N - 1) := by
  have e : invs (xP N 0 (Nat.zero_le _)) =
      (univ : Finset (Fin (2 * (2 * N)) × Fin (2 * (2 * N)))).filter
        fun p => N ≤ p.1.val ∧ p.1 < p.2 ∧ p.2.val < 3 * N := by
    ext p
    rw [mem_invs, mem_filter, Fin.lt_def, Fin.lt_def, xP_symm_val, xP_symm_val]
    simp only [mem_univ, true_and]
    have := p.1.isLt
    have := p.2.isLt
    unfold xv
    split_ifs <;> omega
  rw [e]
  have hinj : Set.InjOn (fun p : Fin (2 * (2 * N)) × Fin (2 * (2 * N)) => (p.1.val, p.2.val))
      ↑((univ : Finset (Fin (2 * (2 * N)) × Fin (2 * (2 * N)))).filter
        fun p => N ≤ p.1.val ∧ p.1 < p.2 ∧ p.2.val < 3 * N) := by
    intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [← card_image_of_injOn hinj]
  have e2 : ((univ : Finset (Fin (2 * (2 * N)) × Fin (2 * (2 * N)))).filter
        (fun p => N ≤ p.1.val ∧ p.1 < p.2 ∧ p.2.val < 3 * N)).image
        (fun p => (p.1.val, p.2.val)) =
      ((range (N + 2 * N)) ×ˢ (range (N + 2 * N))).filter fun p : ℕ × ℕ => N ≤ p.1 ∧ p.1 < p.2 := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, mem_range, Prod.mk.injEq,
      Fin.lt_def]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl, rfl⟩
      simp only at h1 h2 h3 ⊢
      omega
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), ⟨h3, h4, show y < 3 * N by omega⟩, rfl, rfl⟩
  rw [e2, card_pairs_lt]
  have := sum_range_id_mul_two (2 * N)
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have h3 : 2 * N * (2 * N - 1) = 2 * (N * (2 * N - 1)) := by ring
    omega

/-! ### Letters `0` and mirror pairs -/

/-- The number of letters `0` among the first `t`. -/
def nzero (a : ℕ → ℕ) (t : ℕ) : ℕ := ((range t).filter fun u => a u = 0).card

lemma swB_add_nzero (a : ℕ → ℕ) (t : ℕ) : swB a t + nzero a t = 2 * t := by
  induction t with
  | zero => simp [swB, nzero]
  | succ t ih =>
    rw [swB_succ]
    unfold nzero at ih ⊢
    rw [range_add_one, filter_insert]
    unfold nsw
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]; omega
    · omega

/-- The mirror pairs `{q̄, q}` in a set of pairs. -/
def mirrorPairs {m : ℕ} (S : Finset (Fin m × Fin m)) : Finset (Fin m × Fin m) :=
  S.filter fun p => p.1 = Fin.rev p.2

lemma card_mirror_cp {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (ht : a t < M) :
    (mirrorPairs (cp (reflB M a t))).card ≤ nzero a (t + 1) - nzero a t := by
  have hnz : nzero a (t + 1) = nzero a t + if a t = 0 then 1 else 0 := by
    unfold nzero
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  rw [hnz]
  rcases Nat.eq_zero_or_pos (a t) with h0 | hd
  · rw [if_pos h0]
    unfold mirrorPairs
    calc _ ≤ (cp (reflB M a t)).card := card_filter_le _ _
      _ = nsw (a t) := (invs_prodB_succ ht).2
      _ = _ := by unfold nsw; rw [if_pos h0]; omega
  · rw [if_neg (by omega), Nat.add_sub_cancel_left, Nat.le_zero, card_eq_zero,
      mirrorPairs, filter_eq_empty_iff]
    intro p hp hpm
    have hinj : ∀ q q' : Fin (2 * M), q.val ≠ q'.val → prodB M a t q ≠ prodB M a t q' :=
      fun q q' h e => h (congrArg Fin.val ((prodB M a t).injective e))
    rw [reflB_pos hd ht, cp_swap_mul_swap (hinj _ _ (by simp)) (hinj _ _ (by simp))
      (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega))
      (hinj _ _ (by simp; omega)), mem_insert, mem_singleton] at hp
    have hrev : ∀ q q' : Fin (2 * M), prodB M a t q = Fin.rev (prodB M a t q') →
        q.val + q'.val = 2 * M - 1 := by
      intro q q' h
      rw [← prodB_rev] at h
      have := congrArg Fin.val ((prodB M a t).injective h)
      rw [Fin.val_rev] at this
      have := q'.isLt
      omega
    rcases hp with rfl | rfl <;> unfold sortPair at hpm <;> split_ifs at hpm <;>
      have := hrev _ _ hpm <;> simp at this <;> omega

lemma card_mirror_symmDiff {m : ℕ} (A B : Finset (Fin m × Fin m)) :
    (mirrorPairs (A ∆ B)).card ≤ (mirrorPairs A).card + (mirrorPairs B).card := by
  unfold mirrorPairs
  calc _ ≤ ((A.filter fun p => p.1 = Fin.rev p.2) ∪
        (B.filter fun p => p.1 = Fin.rev p.2)).card := by
        apply card_le_card
        intro p hp
        rw [mem_filter, mem_symmDiff] at hp
        rw [mem_union, mem_filter, mem_filter]
        tauto
    _ ≤ _ := card_union_le _ _

lemma card_mirror_invs_le {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (ha : ∀ u, u < t → a u < M) :
    (mirrorPairs (invs (prodB M a t))).card ≤ nzero a t := by
  induction t with
  | zero => rw [prodB_zero, invs_one]; simp [mirrorPairs]
  | succ t ih =>
    rw [(invs_prodB_succ (ha t (by omega))).1]
    have h2 := card_mirror_cp (M := M) (a := a) (t := t) (ha t (by omega))
    have h3 := ih (fun u hu => ha u (by omega))
    have h4 : nzero a t ≤ nzero a (t + 1) := by
      unfold nzero
      exact card_le_card (filter_subset_filter _ (fun x hx => by
        rw [mem_range] at hx ⊢; omega))
    calc (mirrorPairs (invs (prodB M a t) ∆ cp (reflB M a t))).card
        ≤ (mirrorPairs (invs (prodB M a t))).card + (mirrorPairs (cp (reflB M a t))).card :=
          card_mirror_symmDiff _ _
      _ ≤ nzero a t + (nzero a (t + 1) - nzero a t) := Nat.add_le_add h3 h2
      _ = nzero a (t + 1) := by omega

lemma le_card_mirror_xP0 {N : ℕ} : N ≤ (mirrorPairs (invs (xP N 0 (Nat.zero_le _)))).card := by
  have hmap : ∀ i (hi : i < N), ((⟨N + N - 1 - i, by omega⟩ : Fin (2 * (2 * N))),
      (⟨2 * N + i, by omega⟩ : Fin (2 * (2 * N)))) ∈
        mirrorPairs (invs (xP N 0 (Nat.zero_le _))) := by
    intro i hi
    unfold mirrorPairs
    rw [mem_filter, mem_invs, Fin.lt_def, Fin.lt_def, xP_symm_val, xP_symm_val]
    refine ⟨⟨by simp only; omega, ?_⟩, Fin.ext (by simp [Fin.val_rev]; omega)⟩
    simp only
    unfold xv
    split_ifs <;> omega
  calc N = (univ : Finset (Fin N)).card := by simp
    _ ≤ _ := card_le_card_of_injOn (fun i : Fin N => ((⟨N + N - 1 - i.val, by omega⟩ :
          Fin (2 * (2 * N))), (⟨2 * N + i.val, by omega⟩ : Fin (2 * (2 * N)))))
        (fun i _ => hmap i.val i.isLt) (by
          intro i _ i' _ h
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          exact Fin.ext (by omega))

/-- **A word of `RedB N`, moved to ambient `2N`, is a reduced word of `x_0`.** -/
theorem isRedB_extW {N : ℕ} (hN : 1 ≤ N) {b : Fin (N * N) → Fin N} (hb : b ∈ RedB N) :
    IsRedB (2 * N) (extW N b) (N * N) := by
  have hlt : ∀ u, u < N * N → extW N b u < 2 * N := by
    intro u hu
    rw [extW_of_lt b hu]
    have := (b ⟨u, hu⟩).isLt
    omega
  refine ⟨hlt, ?_⟩
  have hp := prodB_extW_redB hN hb
  have h1 := card_invs_prodB_le hlt
  have h2 := card_mirror_invs_le hlt
  have h3 := swB_add_nzero (extW N b) (N * N)
  rw [hp] at h1 h2 ⊢
  have h4 := le_card_mirror_xP0 (N := N)
  rw [card_invs_xP0] at h1 ⊢
  have h5 : N * (2 * N - 1) + N = 2 * (N * N) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    · have : 2 * N - 1 + 1 = 2 * N := by omega
      calc N * (2 * N - 1) + N = N * (2 * N - 1 + 1) := by ring
        _ = 2 * (N * N) := by rw [this]; ring
  omega

/-! ### Reduced words of `x_N` -/

lemma xv_half {N z : ℕ} (hz : z < 4 * N) : (2 * N ≤ xv N N z ↔ 2 * N ≤ z) := by
  unfold xv
  split_ifs <;> omega

lemma no_mirror_xPN {N : ℕ} (z : Fin (2 * (2 * N))) :
    sortPair (Fin.rev z) z ∉ invs (xP N N le_rfl) := by
  have hz := z.isLt
  have hne : Fin.rev z ≠ z := by
    intro e; have := congrArg Fin.val e; rw [Fin.val_rev] at this; omega
  rw [mem_invs_sortPair hne, Fin.lt_def, Fin.lt_def, xP_symm_val, xP_symm_val, Fin.val_rev]
  have h1 := xv_half (N := N) (z := z.val) (by omega)
  have h2 := xv_half (N := N) (z := 2 * (2 * N) - (z.val + 1)) (by omega)
  have := xv_lt (N := N) (j := N) (q := z.val) le_rfl hz
  have := xv_lt (N := N) (j := N) (q := 2 * (2 * N) - (z.val + 1)) le_rfl (by omega)
  by_cases h : 2 * N ≤ z.val
  · have := h1.2 h
    have : ¬ 2 * N ≤ xv N N (2 * (2 * N) - (z.val + 1)) := fun h' => by have := h2.1 h'; omega
    omega
  · have : ¬ 2 * N ≤ xv N N z.val := fun h' => h (h1.1 h')
    have := h2.2 (by omega)
    omega

/-- A reduced word whose product inverts no mirror pair has no letter `0`. -/
lemma IsRedB.ne_zero {M : ℕ} {a : ℕ → ℕ} {L : ℕ} (h : IsRedB M a L)
    (hX : ∀ z, sortPair (Fin.rev z) z ∉ invs (prodB M a L)) : ∀ t, t < L → a t ≠ 0 := by
  intro t ht h0
  have hM : 0 < M := by have := h.lt t ht; omega
  apply hX (prodB M a t ⟨M - 1 + 1, by omega⟩)
  rw [h.mem_invs le_rfl]
  refine ⟨t, ht, ?_⟩
  have hrev : prodB M a t ⟨M - 1, by omega⟩ = Fin.rev (prodB M a t ⟨M - 1 + 1, by omega⟩) := by
    rw [← prodB_rev]; congr 1; apply Fin.ext; simp [Fin.val_rev]; omega
  rw [reflB_zero hM h0, cp_swap (fun e => absurd (congrArg Fin.val ((prodB M a t).injective e))
    (by simp)), mem_singleton, hrev]

/-- On the upper half, a word without `0` acts as a type-`A` word. -/
lemma prodB_upper {N : ℕ} {a : ℕ → ℕ} {t : ℕ} (ha : ∀ u, u < t → 1 ≤ a u ∧ a u < 2 * N)
    (q : Fin (2 * (2 * N))) (hq : 2 * N ≤ q.val) :
    (prodB (2 * N) a t q).val =
      2 * N + (piA N (fun u => a u - 1) t ⟨q.val - 2 * N, by omega⟩).val := by
  induction t generalizing q with
  | zero =>
    rw [prodB_zero, piA_zero]
    simp only [Equiv.Perm.one_apply]
    omega
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ha t (by omega)
    rw [prodB_succ, Equiv.Perm.mul_apply, piA_succ, Equiv.Perm.mul_apply]
    have hτ := tau_val (N := 2 * N) (d := a t) (by omega) h2 q
    have hτq : 2 * N ≤ (tau (2 * N) (a t) q).val := by rw [hτ]; split_ifs <;> omega
    rw [ih (fun u hu => ha u (by omega)) _ hτq]
    congr 1
    refine congrArg (fun z => (piA N (fun u => a u - 1) t z).val) (Fin.ext ?_)
    show (tau (2 * N) (a t) q).val - 2 * N = (tauA N (a t - 1) ⟨q.val - 2 * N, _⟩).val
    unfold tauA
    rw [dif_pos (by omega), swap_val, hτ]
    simp only
    split_ifs <;> omega

/-- **A reduced word of `x_N`, lowered by one, is a reduced word of `w_Gr`.** -/
lemma piA_of_final {N : ℕ} {a : ℕ → ℕ} (ha : IsRedB (2 * N) a (N * N))
    (hX : prodB (2 * N) a (N * N) = xP N N le_rfl) :
    (∀ u, u < N * N → 1 ≤ a u ∧ a u < 2 * N) ∧ piA N (fun u => a u - 1) (N * N) = rotN N := by
  have hnz := ha.ne_zero (by rw [hX]; exact no_mirror_xPN)
  have hlet : ∀ u, u < N * N → 1 ≤ a u ∧ a u < 2 * N :=
    fun u hu => ⟨Nat.pos_of_ne_zero (hnz u hu), ha.lt u hu⟩
  refine ⟨hlet, ?_⟩
  ext p
  have := prodB_upper hlet ⟨2 * N + p.val, by omega⟩ (by simp)
  rw [hX, xP_val] at this
  simp only [Nat.add_sub_cancel_left] at this
  have hp : (⟨p.val, by omega⟩ : Fin (2 * N)) = p := rfl
  rw [hp] at this
  have hr : ((rotN N) p).val = if p.val < N then p.val + N else p.val - N := rot_mod p.isLt
  rw [hr]
  unfold xv at this
  have hpl := p.isLt
  split_ifs at this ⊢ <;> omega

/-! ### Columns past the end are never pushed -/

lemma partnerB_le {M L : ℕ} {w : ℕ → ℕ} {k : ℕ} (hk : k ≤ L) : partnerB M L w k ≤ L := by
  classical
  unfold partnerB
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact hk

lemma bcol_le {M L : ℕ} {J : Fin (2 * M)} {a : ℕ → ℕ} : bcol M L J a ≤ L := by
  classical
  unfold bcol
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_le _

lemma bfinal_far {M L : ℕ} {J : Fin (2 * M)} {a : ℕ → ℕ} {t : ℕ} (ht : L < t) :
    (bfinal M L J a).1 t = a t := by
  have key : ∀ n, ((bstep M L)^[n] (pushB a (bcol M L J a), bcol M L J a)).2 ≤ L ∧
      ((bstep M L)^[n] (pushB a (bcol M L J a), bcol M L J a)).1 t = a t := by
    intro n
    induction n with
    | zero =>
      have := bcol_le (M := M) (L := L) (J := J) (a := a)
      exact ⟨bcol_le, pushB_of_ne (by omega)⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set st := (bstep M L)^[n] (pushB a (bcol M L J a), bcol M L J a)
      by_cases hr : IsRedB M st.1 (L + 1)
      · rw [bstep_of_red hr]; exact ih
      · rw [bstep_of_not hr]
        have hl := partnerB_le (M := M) (w := st.1) ih.1
        exact ⟨hl, by show pushB st.1 _ t = a t; rw [pushB_of_ne (by omega)]; exact ih.2⟩
  exact (key _).2

lemma chainW_far {N L : ℕ} (hN : 1 ≤ N) {a : ℕ → ℕ} {t : ℕ} (ht : L < t) :
    ∀ j, chainW N L hN j a t = a t := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j + 1 ≤ N
    · rw [chainW_succ hN h, bfinal_far ht, ih]
    · have e : chainW N L hN (j + 1) a = chainW N L hN j a := by
        show (if h : j + 1 ≤ N then _ else _) = _
        rw [dif_neg h]
      rw [e, ih]

/-! ### `HWLittle` -/

/-- **[HW, Proposition 18, Lemma 19], proved**: an ascent-preserving injection from the reduced
words of `w_0 ∈ B_N` to the reduced words of `w_Gr ∈ S_{2N}`. -/
theorem hwLittle (N : ℕ) : HWLittle N := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ i => absurd i.isLt (by simp), ?_, ?_, ?_⟩
    · intro b _
      rw [mem_coe, RedA, mem_filter]
      exact ⟨mem_univ _, Equiv.ext fun i => absurd i.isLt (by simp)⟩
    · intro b _ b' _ _
      funext i
      exact absurd i.isLt (by simp)
    · intro b _ i
      exact absurd i.isLt (by simp)
  set L := N * N - 1
  have hL : L + 1 = N * N := by have : 1 ≤ N * N := Nat.one_le_iff_ne_zero.2 (by positivity); omega
  -- the chain applied to the embedded word
  have spec : ∀ b ∈ RedB N, IsRedB (2 * N) (chainW N L hN N (extW N b)) (N * N) ∧
      prodB (2 * N) (chainW N L hN N (extW N b)) (N * N) = xP N N le_rfl ∧
      ∀ t, t + 1 ≤ L → (chainW N L hN N (extW N b) t < chainW N L hN N (extW N b) (t + 1) ↔
        extW N b t < extW N b (t + 1)) := by
    intro b hb
    have h1 := isRedB_extW hN hb
    have h2 := prodB_extW_redB hN hb
    rw [← hL] at h1 h2 ⊢
    exact chainW_spec hN h1 h2 N le_rfl
  have hfin : ∀ b ∈ RedB N, (∀ u, u < N * N → 1 ≤ chainW N L hN N (extW N b) u ∧
      chainW N L hN N (extW N b) u < 2 * N) ∧
      piA N (fun u => chainW N L hN N (extW N b) u - 1) (N * N) = rotN N :=
    fun b hb => piA_of_final (spec b hb).1 (spec b hb).2.1
  let f : (Fin (N * N) → Fin N) → (Fin (N * N) → Fin (2 * N - 1)) := fun b =>
    if hb : b ∈ RedB N then
      fun i => ⟨chainW N L hN N (extW N b) i - 1, by have := (hfin b hb).1 i i.isLt; omega⟩
    else fun _ => ⟨0, by omega⟩
  have hf : ∀ b (hb : b ∈ RedB N) (i : Fin (N * N)),
      ((f b) i).val = chainW N L hN N (extW N b) i - 1 := by
    intro b hb i
    simp only [f, dif_pos hb]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro b hb
    rw [mem_coe] at hb
    rw [mem_coe, RedA, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← (hfin b hb).2, List.map_ofFn]
    unfold piA
    symm
    congr 1
    exact map_range_eq_ofFn _ _ fun i => by
      show tauA N (chainW N L hN N (extW N b) i - 1) = tauA N ((f b) i).val
      rw [hf b hb i]
  · intro b hb b' hb' e
    rw [mem_coe] at hb hb'
    have heq : chainW N L hN N (extW N b) = chainW N L hN N (extW N b') := by
      funext t
      by_cases ht : t < N * N
      · have := congrArg (fun g => ((g ⟨t, ht⟩).val)) e
        simp only [hf b hb, hf b' hb'] at this
        have := (hfin b hb).1 t ht
        have := (hfin b' hb').1 t ht
        omega
      · rw [chainW_far hN (by omega), chainW_far hN (by omega), extW, extW, dif_neg ht, dif_neg ht]
    have h1 := isRedB_extW hN hb
    have h2 := prodB_extW_redB hN hb
    have h1' := isRedB_extW hN hb'
    have h2' := prodB_extW_redB hN hb'
    rw [← hL] at h1 h2 h1' h2'
    have := chainW_inj hN h1 h2 h1' h2' N le_rfl heq
    funext i
    have e' := congrArg (fun g => g i.val) this
    simp only [extW_val] at e'
    exact Fin.ext e'
  · intro b hb i j hij
    have hj := j.isLt
    have h3 := (spec b hb).2.2 i.val (by omega)
    have h4 := (hfin b hb).1 i.val i.isLt
    have h5 := (hfin b hb).1 j.val j.isLt
    rw [Fin.lt_def, Fin.lt_def, hf b hb, hf b hb]
    have e1 : extW N b i.val = (b i).val := extW_val b i
    have e2 : extW N b (i.val + 1) = (b j).val := by rw [← hij]; exact extW_val b j
    rw [e1, e2, ← hij] at h3
    omega

end ZetaLis.KStar

namespace ZetaLis

open Finset

variable {n : ℕ} [NeZero n] (K : Type*) [Field K]

/-- **The upper bound of (T2), proved**: at most `∏ (h+i+j-1)/(h+i+j-2)` centrally symmetric
`k`-triangulations of the `2n`-gon, for `1 ≤ k ≤ n - 1`. -/
theorem t2le {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : T2le n k :=
  KStar.t2le hk hkn (KStar.hwLittle _)

/-- **Theorem 3**, with no hypotheses. For `1 ≤ M ≤ n - 1` and every `γ`-compatible monomial
order, `in(I_{M+1}) = J_M` and the `(M+1)`-minors form a Gröbner basis of `I_{M+1}`. -/
theorem minors_groebner_basis {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3_of_HW K hM hMn hm (KStar.hwLittle _)

/-- **Theorem 2**, with no hypotheses: `ζ` and the length of the longest increasing subsequence are
equidistributed on `S_n`. -/
theorem zeta_lis_equidistributed (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card :=
  theorem2_of_HW KStar.hwLittle v

end ZetaLis
