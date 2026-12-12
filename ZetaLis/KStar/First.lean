import ZetaLis.KStar.Config

/-!
# The first step of [PS, Theorem 4.1]
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ}


/-- `exists_sorted_of_not_mem` with `1`-based natural indices. -/
lemma exists_sorted_nat {T : Finset (Seg n)} (hT : IsKTri k T) {x y : Fin (2 * n)} (hxy : x ≠ y)
    (hs : toSeg (x, y) ∉ T) :
    ∃ c d : ℕ → Fin (2 * n),
      (∀ i j, 1 ≤ i → i < j → j ≤ k →
        lift x (c i) < lift x (c j) ∧ lift x (d i) < lift x (d j)) ∧
      (∀ i, 1 ≤ i → i ≤ k →
        0 < lift x (c i) ∧ lift x (c i) < lift x y ∧ lift x y < lift x (d i)) ∧
      ∀ i, 1 ≤ i → i ≤ k → InE T (c i, d i) := by
  obtain ⟨c, d, hcm, hdm, hcd, hT'⟩ := exists_sorted_of_not_mem hT hxy hs
  refine ⟨fun i => if h : i - 1 < k then c ⟨i - 1, h⟩ else x,
    fun i => if h : i - 1 < k then d ⟨i - 1, h⟩ else x, ?_, ?_, ?_⟩
  · intro i j hi hij hj
    dsimp only
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
    have : (⟨i - 1, by omega⟩ : Fin k) < ⟨j - 1, by omega⟩ := by
      rw [Fin.mk_lt_mk]; omega
    exact ⟨hcm this, hdm this⟩
  · intro i hi hik
    dsimp only
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact hcd _
  · intro i hi hik
    dsimp only
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact hT' _

section Step

variable {T : Finset (Seg n)} {L : ℕ → Fin (2 * n)}

/-- A chord from `]v, b_1[` to `]w, u[` would complete the chords of `L` and `[v, w]` to a
`(k+1)`-crossing. -/
lemma not_chord_vb_wu (hT : NoCrossing k T) (hk : 1 ≤ k) (hp : Per k L) (hc : CircOrd k L)
    (hang : IsAngle T (L 0) (L k) (L (k + 1)))
    (hch : ∀ i, 1 ≤ i → i + 1 ≤ k → InE T (L i, L (i + k + 1))) {c d : Fin (2 * n)}
    (hcd : InE T (c, d)) (h1 : lift (L (k + 1)) (L 0) < lift (L (k + 1)) c)
    (h2 : lift (L (k + 1)) c < lift (L (k + 1)) (L 1))
    (h3 : lift (L (k + 1)) (L k) < lift (L (k + 1)) d) : False := by
  set l : List (Fin (2 * n) × Fin (2 * n)) :=
    List.ofFn (fun i : Fin (k - 1) => (L (i.val + 1 + k + 1), L (i.val + 1))) ++
      [(L 0, L k), (c, d)] with hl
  have hlen : l.length = k + 1 := by simp [hl]; omega
  have hmem : ∀ e ∈ l, InE T e := by
    intro e he
    rw [hl, List.mem_append, List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩ | he
    · exact inE_swap (hch _ (by omega) (by have := i.isLt; omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hang.1
      · exact hcd
  have hpw : l.Pairwise XC := by
    rw [hl, List.pairwise_append, List.pairwise_ofFn]
    refine ⟨fun i j hij => ?_, ?_, fun e he f hf => ?_⟩
    · have hij' : i.val < j.val := hij
      have := j.isLt
      exact xc_of_lt (L (k + 1)) (u_a_mono hp hc (by omega) (by omega))
        (by dsimp only
            have := u_a_v hp hc (i := j.val + 1) (by omega)
            have := u_v_b hp hc (i := i.val + 1) (by omega) (by omega)
            omega)
        (u_b_mono hp hc (by omega) (by omega))
    · rw [List.pairwise_pair]
      have hb1w : lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) (L k) := by
        rcases Nat.lt_or_ge 1 k with h | h
        · exact (u_b_mono hp hc h le_rfl).le
        · rw [show k = 1 by omega]
      exact xc_of_lt (L (k + 1)) h1 (by dsimp only; omega) h3
    · rw [List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he
      have hi := i.isLt
      have ha := u_a_v hp hc (i := i.val + 1) (by omega)
      have hb := u_v_b hp hc (i := i.val + 1) (by omega) (by omega)
      have hbw : lift (L (k + 1)) (L (i.val + 1)) < lift (L (k + 1)) (L k) :=
        u_b_mono hp hc (by omega) le_rfl
      have hb1 : lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) (L (i.val + 1)) := by
        rcases Nat.eq_zero_or_pos i.val with h | h
        · rw [h]
        · exact (u_b_mono hp hc (by omega) (by omega)).le
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact xc_of_lt (L (k + 1)) ha hb hbw
      · exact xc_of_lt (L (k + 1)) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
  have := length_le_of_pairwise hT l hmem hpw
  omega

/-- The angle at `v`: no chord from `v` to `]w, u[`. -/
lemma not_chord_v_wu (hk : 1 ≤ k) (hp : Per k L) (hc : CircOrd k L)
    (hang : IsAngle T (L 0) (L k) (L (k + 1))) {d : Fin (2 * n)} (hd : InE T (L 0, d))
    (h3 : lift (L (k + 1)) (L k) < lift (L (k + 1)) d) : False := by
  have hvw := u_v_b hp hc (i := k) hk le_rfl
  have e1 := lift_v_of_ge (k := k) (L := L) (t := d) (by omega)
  have e2 := lift_v_of_ge (k := k) (L := L) (t := L k) (by omega)
  have e3 := lift_v_of_lt (k := k) (L := L) (t := L (k + 1))
    (by rw [lift_self]; exact u_v_pos hp hc hk)
  rw [lift_self] at e3
  have hd2 := lift_lt (L (k + 1)) d
  apply hang.2.2.2 d (by omega) (by omega) hd


/-- Lifts from `v` of a competitor given by lifts from `u` (helper for the maximality
argument). -/
lemma isChainAt_farther_of_u {L : ℕ → Fin (2 * n)} (hk : 1 ≤ k) (hp : Per k L) (hc : CircOrd k L)
    {b' a' : ℕ → Fin (2 * n)}
    (hbQ : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L (k + 1)) (L 0) < lift (L (k + 1)) (b' i) ∧
      lift (L (k + 1)) (b' i) < lift (L (k + 1)) (L k))
    (hbm : ∀ i j, 1 ≤ i → i < j → j + 1 ≤ k → lift (L (k + 1)) (b' i) < lift (L (k + 1)) (b' j))
    (haQ : ∀ i, 1 ≤ i → i + 1 ≤ k → 0 < lift (L (k + 1)) (a' i) ∧
      lift (L (k + 1)) (a' i) < lift (L (k + 1)) (L 0))
    (ham : ∀ i j, 1 ≤ i → i < j → j + 1 ≤ k → lift (L (k + 1)) (a' i) < lift (L (k + 1)) (a' j))
    (hT : ∀ i, 1 ≤ i → i + 1 ≤ k → InE T (b' i, a' i))
    (hfb : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L (k + 1)) (L i) ≤ lift (L (k + 1)) (b' i))
    (hfa : ∀ i, 1 ≤ i → i + 1 ≤ k →
      lift (L (k + 1)) (a' i) ≤ lift (L (k + 1)) (L (i + k + 1))) :
    IsChainAt (k := k) T L b' a' ∧ Farther (k := k) L b' a' := by
  have hv0 := u_v_pos hp hc hk
  have hvw := u_v_b hp hc (i := k) hk le_rfl
  have ew := lift_v_of_ge (k := k) (L := L) (t := L k) hvw.le
  have eu := lift_v_of_lt (k := k) (L := L) (t := L (k + 1)) (by rw [lift_self]; exact hv0)
  rw [lift_self] at eu
  have eb : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L 0) (b' i) =
      lift (L (k + 1)) (b' i) - lift (L (k + 1)) (L 0) := fun i h1 h2 =>
    lift_v_of_ge (hbQ i h1 h2).1.le
  have ea : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L 0) (a' i) =
      2 * n + lift (L (k + 1)) (a' i) - lift (L (k + 1)) (L 0) := fun i h1 h2 =>
    lift_v_of_lt (haQ i h1 h2).2
  refine ⟨⟨fun i j hi hij hj => ?_, fun i hi hik => ?_, hT⟩, fun i hi hik => ?_⟩
  · rw [eb i hi (by omega), eb j (by omega) hj, ea i hi (by omega), ea j (by omega) hj]
    have h1 := hbm i j hi hij hj
    have h2 := ham i j hi hij hj
    have h3 := hbQ i hi (by omega)
    have h4 := hbQ j (by omega) hj
    have h5 := lift_lt (L (k + 1)) (a' i)
    have h6 := lift_lt (L (k + 1)) (a' j)
    have h7 := lift_lt (L (k + 1)) (L k)
    omega
  · rw [eb i hi hik, ea i hi hik, ew, eu]
    have h3 := hbQ i hi hik
    have h4 := haQ i hi hik
    have h7 := lift_lt (L (k + 1)) (L k)
    have h8 := lift_lt (L (k + 1)) (L 0)
    omega
  · have ebi := lift_v_of_ge (k := k) (L := L) (t := L i) (u_v_b hp hc hi (by omega)).le
    have eai := lift_v_of_lt (k := k) (L := L) (t := L (i + k + 1)) (u_a_v hp hc (by omega))
    rw [eb i hi hik, ea i hi hik, ebi, eai]
    have h3 := hbQ i hi hik
    have h4 := haQ i hi hik
    have h5 := hfb i hi hik
    have h6 := hfa i hi hik
    have h7 := u_v_b hp hc hi (by omega : i ≤ k)
    have h8 := u_a_pos hp hc hi hik
    have h9 := lift_lt (L (k + 1)) (L (i + k + 1))
    omega

/-- **First step of [PS, Theorem 4.1]**: in a valid configuration, `[u, b_1] ∈ T`. -/
theorem Valid.inE_first (hT : IsKTri k T) (hk : 1 ≤ k) (hV : Valid k T L) :
    InE T (L (k + 1), L 1) := by
  classical
  obtain ⟨hp, hc, hang, hch, hmax⟩ := hV
  have hub : L (k + 1) ≠ L 1 := by
    intro h
    have := hc 1 (k + 1) (by omega) (by omega)
    rw [h] at this
    exact lt_irrefl _ this
  by_contra hne
  have hnot : toSeg (L (k + 1), L 1) ∉ T := fun h => hne ⟨hub, h⟩
  obtain ⟨c, d, hcdm, hcdr, hcdT⟩ := exists_sorted_nat hT hub hnot
  have hv0 := u_v_pos hp hc hk
  have hvb1 := u_v_b hp hc (i := 1) le_rfl hk
  have hb1w : lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) (L k) := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact (u_b_mono hp hc h le_rfl).le
    · rw [show k = 1 by omega]
  -- Claim A: `d_k` is not beyond `w`
  have hA : lift (L (k + 1)) (d k) ≤ lift (L (k + 1)) (L k) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hc0, hc1, hd1⟩ := hcdr k hk le_rfl
    rcases lt_trichotomy (lift (L (k + 1)) (c k)) (lift (L (k + 1)) (L 0)) with h | h | h
    · set l : List (Fin (2 * n) × Fin (2 * n)) :=
        [(L (k + 1), L 0)] ++ List.ofFn (fun i : Fin k => (c (i.val + 1), d (i.val + 1)))
        with hl
      have hmem : ∀ e ∈ l, InE T e := by
        intro e he
        rw [hl, List.mem_append, List.mem_singleton, List.mem_ofFn] at he
        rcases he with rfl | ⟨i, rfl⟩
        · exact inE_swap hang.2.1
        · exact hcdT _ (by omega) (by have := i.isLt; omega)
      have hpw : l.Pairwise XC := by
        rw [hl, List.pairwise_append, List.pairwise_ofFn]
        refine ⟨by simp, fun i j hij => ?_, fun e he f hf => ?_⟩
        · have hij' : i.val < j.val := hij
          have := j.isLt
          have h1 := hcdm (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
          have h2 := hcdr (j.val + 1) (by omega) (by omega)
          have h3 := hcdr (i.val + 1) (by omega) (by omega)
          exact xc_of_lt (L (k + 1)) h1.1 (by dsimp only; omega) h1.2
        · rw [List.mem_singleton] at he
          rw [List.mem_ofFn] at hf
          obtain ⟨i, rfl⟩ := hf
          subst he
          have := i.isLt
          have h3 := hcdr (i.val + 1) (by omega) (by omega)
          have h4 : lift (L (k + 1)) (c (i.val + 1)) ≤ lift (L (k + 1)) (c k) := by
            rcases Nat.lt_or_ge (i.val + 1) k with h' | h'
            · exact (hcdm _ _ (by omega) h' le_rfl).1.le
            · rw [show i.val + 1 = k by omega]
          exact xc_of_lt (L (k + 1)) (by dsimp only; rw [lift_self]; omega)
            (by dsimp only; omega) (by dsimp only; omega)
      have := length_le_of_pairwise hT.1 l hmem hpw
      simp [hl] at this
    · have he : c k = L 0 := lift_injective _ h
      exact not_chord_v_wu hk hp hc hang (by rw [← he]; exact hcdT k hk le_rfl) hlt
    · exact not_chord_vb_wu hT.1 hk hp hc hang hch (hcdT k hk le_rfl) h hc1 hlt
  rcases Nat.lt_or_ge 1 k with hk2 | hk1
  swap
  · have : k = 1 := by omega
    subst this
    have := (hcdr 1 le_rfl le_rfl).2.2
    omega
  -- `k ≥ 2`: the index `ℓ`
  let P : ℕ → Prop := fun i =>
    ∀ j, 1 ≤ j → j ≤ i → lift (L (k + 1)) (L j) < lift (L (k + 1)) (d j)
  have hP1 : P 1 := fun j hj hj1 => by
    rw [show j = 1 by omega]
    exact (hcdr 1 le_rfl hk).2.2
  set ℓ := Nat.findGreatest P (k - 1) with hℓdef
  have hℓ1 : 1 ≤ ℓ := Nat.le_findGreatest (by omega) hP1
  have hℓk : ℓ ≤ k - 1 := Nat.findGreatest_le _
  have hPℓ : P ℓ := Nat.findGreatest_spec (m := 1) (by omega) hP1
  have hnext : ℓ + 1 ≤ k - 1 →
      lift (L (k + 1)) (d (ℓ + 1)) ≤ lift (L (k + 1)) (L (ℓ + 1)) := by
    intro h
    have hn := Nat.findGreatest_is_greatest (show ℓ < ℓ + 1 by omega) h
    by_contra hlt
    push Not at hlt
    apply hn
    intro j hj hjl
    rcases Nat.lt_or_ge j (ℓ + 1) with h' | h'
    · exact hPℓ j hj (by omega)
    · rw [show j = ℓ + 1 by omega]
      exact hlt
  -- `c_j ≤ a_j` for `j ≤ ℓ`
  have hca : ∀ j, 1 ≤ j → j ≤ ℓ →
      lift (L (k + 1)) (c j) ≤ lift (L (k + 1)) (L (j + k + 1)) := by
    intro j hj hjl
    by_contra hlt
    push Not at hlt
    set l : List (Fin (2 * n) × Fin (2 * n)) :=
      List.ofFn (fun i : Fin j => (L (i.val + 1 + k + 1), L (i.val + 1))) ++
        List.ofFn (fun i : Fin (k + 1 - j) => (c (j + i.val), d (j + i.val))) with hl
    have hmem : ∀ e ∈ l, InE T e := by
      intro e he
      rw [hl, List.mem_append, List.mem_ofFn, List.mem_ofFn] at he
      rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact inE_swap (hch _ (by omega) (by have := i.isLt; omega))
      · exact hcdT _ (by omega) (by have := i.isLt; omega)
    have hpw : l.Pairwise XC := by
      rw [hl, List.pairwise_append, List.pairwise_ofFn, List.pairwise_ofFn]
      refine ⟨fun i i' hii => ?_, fun i i' hii => ?_, fun e he f hf => ?_⟩
      · have hii' : i.val < i'.val := hii
        have := i'.isLt
        exact xc_of_lt (L (k + 1)) (u_a_mono hp hc (by omega) (by omega))
          (by dsimp only
              have := u_a_v hp hc (i := i'.val + 1) (by omega)
              have := u_v_b hp hc (i := i.val + 1) (by omega) (by omega)
              omega)
          (u_b_mono hp hc (by omega) (by omega))
      · have hii' : i.val < i'.val := hii
        have := i'.isLt
        have h1 := hcdm (j + i.val) (j + i'.val) (by omega) (by omega) (by omega)
        have h2 := hcdr (j + i'.val) (by omega) (by omega)
        have h3 := hcdr (j + i.val) (by omega) (by omega)
        exact xc_of_lt (L (k + 1)) h1.1 (by dsimp only; omega) h1.2
      · rw [List.mem_ofFn] at he hf
        obtain ⟨i, rfl⟩ := he
        obtain ⟨i', rfl⟩ := hf
        have hi := i.isLt
        have hi' := i'.isLt
        have ha1 : lift (L (k + 1)) (L (i.val + 1 + k + 1)) ≤
            lift (L (k + 1)) (L (j + k + 1)) := by
          rcases Nat.lt_or_ge (i.val + 1) j with h' | h'
          · exact (u_a_mono hp hc h' (by omega)).le
          · rw [show i.val + 1 = j by omega]
        have hc1 : lift (L (k + 1)) (c j) ≤ lift (L (k + 1)) (c (j + i'.val)) := by
          rcases Nat.eq_zero_or_pos i'.val with h' | h'
          · simp [h']
          · exact (hcdm _ _ (by omega) (by omega) (by omega)).1.le
        have hd1 : lift (L (k + 1)) (d j) ≤ lift (L (k + 1)) (d (j + i'.val)) := by
          rcases Nat.eq_zero_or_pos i'.val with h' | h'
          · simp [h']
          · exact (hcdm _ _ (by omega) (by omega) (by omega)).2.le
        have hb1 : lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) (L (i.val + 1)) := by
          rcases Nat.eq_zero_or_pos i.val with h' | h'
          · rw [h']
          · exact (u_b_mono hp hc (by omega) (by omega)).le
        have hbj : lift (L (k + 1)) (L (i.val + 1)) ≤ lift (L (k + 1)) (L j) := by
          rcases Nat.lt_or_ge (i.val + 1) j with h' | h'
          · exact (u_b_mono hp hc h' (by omega)).le
          · rw [show i.val + 1 = j by omega]
        have hdj := hPℓ j hj hjl
        have hcr := hcdr (j + i'.val) (by omega) (by omega)
        exact xc_of_lt (L (k + 1)) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
    have := length_le_of_pairwise hT.1 l hmem hpw
    simp only [hl, List.length_append, List.length_ofFn] at this
    omega
  -- the competitor
  let b' : ℕ → Fin (2 * n) := fun i => if i ≤ ℓ then d i else L i
  let a' : ℕ → Fin (2 * n) := fun i => if i ≤ ℓ then c i else L (i + k + 1)
  have hdk : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L (k + 1)) (d i) < lift (L (k + 1)) (L k) :=
    fun i hi hik => lt_of_lt_of_le (hcdm i k hi (by omega) le_rfl).2 hA
  obtain ⟨hchain, hfar⟩ := isChainAt_farther_of_u (T := T) (L := L) (b' := b') (a' := a') hk hp hc
    (fun i hi hik => by
      simp only [b']
      split_ifs with h
      · exact ⟨by have := (hcdr i hi (by omega)).2.2; omega, hdk i hi hik⟩
      · exact ⟨u_v_b hp hc hi (by omega), u_b_mono hp hc (by omega) le_rfl⟩)
    (fun i j hi hij hj => by
      simp only [b']
      split_ifs with h1 h2 h2
      · exact (hcdm i j hi hij (by omega)).2
      · have := hnext (by omega)
        have h3 : lift (L (k + 1)) (d i) < lift (L (k + 1)) (d (ℓ + 1)) :=
          (hcdm i (ℓ + 1) hi (by omega) (by omega)).2
        have h4 : lift (L (k + 1)) (L (ℓ + 1)) ≤ lift (L (k + 1)) (L j) := by
          rcases Nat.lt_or_ge (ℓ + 1) j with h' | h'
          · exact (u_b_mono hp hc h' (by omega)).le
          · rw [show j = ℓ + 1 by omega]
        omega
      · omega
      · exact u_b_mono hp hc hij (by omega))
    (fun i hi hik => by
      simp only [a']
      split_ifs with h
      · exact ⟨(hcdr i hi (by omega)).1, lt_of_le_of_lt (hca i hi h) (u_a_v hp hc hik)⟩
      · exact ⟨u_a_pos hp hc hi hik, u_a_v hp hc hik⟩)
    (fun i j hi hij hj => by
      simp only [a']
      split_ifs with h1 h2 h2
      · exact (hcdm i j hi hij (by omega)).1
      · exact lt_of_le_of_lt (hca i hi h1) (u_a_mono hp hc hij hj)
      · omega
      · exact u_a_mono hp hc hij hj)
    (fun i hi hik => by
      simp only [b', a']
      split_ifs with h
      · exact inE_swap (hcdT i hi (by omega))
      · exact hch i hi hik)
    (fun i hi hik => by
      simp only [b']
      split_ifs with h
      · exact (hPℓ i hi h).le
      · exact le_rfl)
    (fun i hi hik => by
      simp only [a']
      split_ifs with h
      · exact hca i hi h
      · exact le_rfl)
  have := (hmax b' a' hchain hfar 1 le_rfl hk2).1
  simp only [b', if_pos hℓ1] at this
  have h1 := (hcdr 1 le_rfl hk).2.2
  rw [this] at h1
  exact lt_irrefl _ h1

end Step

end ZetaLis.KStar
