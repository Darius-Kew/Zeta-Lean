import ZetaLis.KStar.First

/-!
# The second step of [PS, Theorem 4.1] and the star of a valid configuration
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)} {L : ℕ → Fin (2 * n)}

/-- Lifts from `b_1 = L 1` in terms of lifts from `u = L (k+1)`. -/
lemma lift_b1 {t : Fin (2 * n)} :
    lift (L 1) t = if lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) t
      then lift (L (k + 1)) t - lift (L (k + 1)) (L 1)
      else 2 * n + lift (L (k + 1)) t - lift (L (k + 1)) (L 1) :=
  lift_base (L (k + 1)) (L 1) t

/-- **The angle at `b_1`** (first step of [PS, Theorem 4.1], second part): no chord from `b_1`
to `]u, a_1[`. -/
theorem Valid.isAngle_next (hT : IsKTri k T) (hk : 2 ≤ k) (hV : Valid k T L) :
    IsAngle T (L 1) (L (k + 1)) (L (k + 2)) := by
  have hfirst := hV.inE_first hT (by omega)
  obtain ⟨hp, hc, hang, hch, hmax⟩ := hV
  have hrot := hc.rotate hp 1
  have hb1 := u_v_b hp hc (i := 1) le_rfl (by omega)
  have hv0 := u_v_pos hp hc (by omega)
  have ha1 := u_a_pos hp hc (i := 1) le_rfl (by omega)
  have ha1v := u_a_v hp hc (i := 1) (by omega)
  have hQb1 := lift_lt (L (k + 1)) (L 1)
  have e12 : 1 + k + 1 = k + 2 := by omega
  rw [e12] at ha1 ha1v
  have hch1 := hch 1 le_rfl (by omega)
  rw [e12] at hch1
  refine ⟨inE_swap hfirst, hch1, ?_, fun t ht1 ht2 htT => ?_⟩
  · have := hrot k (k + 1) (by omega) (by omega)
    simpa using this
  · -- in lifts from `u`, `0 < t < a_1`
    rw [lift_b1 (k := k), lift_b1 (k := k)] at ht1
    rw [lift_b1 (k := k), lift_b1 (k := k)] at ht2
    simp only [lift_self] at ht1
    have hQt := lift_lt (L (k + 1)) t
    have ha := lift_lt (L (k + 1)) (L (k + 2))
    have hpos : lift (L (k + 1)) t < lift (L (k + 1)) (L (k + 2)) ∧
        0 < lift (L (k + 1)) t := by
      split_ifs at ht1 ht2 <;> omega
    let a' : ℕ → Fin (2 * n) := fun i => if i = 1 then t else L (i + k + 1)
    obtain ⟨hchain, hfar⟩ := isChainAt_farther_of_u (T := T) (L := L) (b' := L) (a' := a')
      (by omega) hp hc
      (fun i hi hik => ⟨u_v_b hp hc hi (by omega), u_b_mono hp hc (by omega) le_rfl⟩)
      (fun i j hi hij hj => u_b_mono hp hc hij (by omega))
      (fun i hi hik => by
        simp only [a']
        split_ifs with h
        · subst h; exact ⟨hpos.2, by omega⟩
        · exact ⟨u_a_pos hp hc hi hik, u_a_v hp hc hik⟩)
      (fun i j hi hij hj => by
        simp only [a']
        split_ifs with h1 h2 h2
        · omega
        · subst h1
          have := u_a_mono hp hc (i := 1) (j := j) hij hj
          rw [e12] at this
          exact lt_trans hpos.1 this
        · omega
        · exact u_a_mono hp hc hij hj)
      (fun i hi hik => by
        simp only [a']
        split_ifs with h
        · subst h; exact htT
        · exact hch i hi hik)
      (fun i hi hik => le_rfl)
      (fun i hi hik => by
        simp only [a']
        split_ifs with h
        · subst h; rw [e12]; exact hpos.1.le
        · exact le_rfl)
    have := (hmax L a' hchain hfar 1 le_rfl (by omega)).2
    simp only [a', if_pos rfl] at this
    rw [this, e12] at hpos
    exact lt_irrefl _ hpos.1


lemma conv_b1 (t : Fin (2 * n)) :
    (lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) t ∧
        lift (L 1) t = lift (L (k + 1)) t - lift (L (k + 1)) (L 1)) ∨
      (lift (L (k + 1)) t < lift (L (k + 1)) (L 1) ∧
        lift (L 1) t = 2 * n + lift (L (k + 1)) t - lift (L (k + 1)) (L 1)) := by
  rw [lift_b1 (k := k)]
  by_cases h : lift (L (k + 1)) (L 1) ≤ lift (L (k + 1)) t
  · exact Or.inl ⟨h, by rw [if_pos h]⟩
  · exact Or.inr ⟨by omega, by rw [if_neg h]⟩

/-- **Second step of [PS, Theorem 4.1]**: the rotated configuration has no farther
competitor. -/
theorem Valid.max_next (hT : IsKTri k T) (hk : 2 ≤ k) (hV : Valid k T L)
    (d c : ℕ → Fin (2 * n)) (hch' : IsChainAt (k := k) T (fun i => L (i + 1)) d c)
    (hfar' : Farther (k := k) (fun i => L (i + 1)) d c) :
    ∀ i, 1 ≤ i → i + 1 ≤ k → d i = L (i + 1) ∧ c i = L (i + k + 1 + 1) := by
  have hfirst := hV.inE_first hT (by omega)
  obtain ⟨hp, hc, hang, hch, hmax⟩ := hV
  obtain ⟨hmono, hrange, hchord⟩ := hch'
  simp only [Nat.zero_add] at hmono hrange hfar'
  have hb1 := u_v_b hp hc (i := 1) le_rfl (by omega)
  have hv0 := u_v_pos hp hc (by omega)
  have hQb1 := lift_lt (L (k + 1)) (L 1)
  have hQw := lift_lt (L (k + 1)) (L k)
  have hb1w := u_b_mono hp hc (i := 1) (j := k) (by omega) le_rfl
  have e12 : 1 + k + 1 = k + 2 := by omega
  have ha1 := u_a_pos hp hc (i := 1) le_rfl (by omega)
  have ha1v := u_a_v hp hc (i := 1) (by omega)
  rw [e12] at ha1 ha1v
  have hu := conv_b1 (k := k) (L := L) (L (k + 1))
  have ha := conv_b1 (k := k) (L := L) (L (k + 2))
  rw [lift_self] at hu
  have ekk : k + 1 + 1 = k + 2 := by omega
  simp only [ekk] at hrange
  -- positions of the competitor in lifts from `u`
  have hd : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L (k + 1)) (L 1) < lift (L (k + 1)) (d i) ∧
      lift (L 1) (d i) = lift (L (k + 1)) (d i) - lift (L (k + 1)) (L 1) := by
    intro i hi hik
    have h := hrange i hi hik
    rcases conv_b1 (k := k) (L := L) (d i) with h' | h' <;> omega
  have hcc : ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L (k + 1)) (L (k + 2)) < lift (L (k + 1)) (c i) ∧
      lift (L (k + 1)) (c i) < lift (L (k + 1)) (L 1) ∧
      lift (L 1) (c i) = 2 * n + lift (L (k + 1)) (c i) - lift (L (k + 1)) (L 1) := by
    intro i hi hik
    have h := hrange i hi hik
    have := lift_lt (L (k + 1)) (c i)
    rcases conv_b1 (k := k) (L := L) (c i) with h' | h' <;> omega
  have hdm : ∀ i j, 1 ≤ i → i < j → j + 1 ≤ k →
      lift (L (k + 1)) (d i) < lift (L (k + 1)) (d j) := by
    intro i j hi hij hj
    have h := (hmono i j hi hij hj).1
    rw [(hd i hi (by omega)).2, (hd j (by omega) hj).2] at h
    have := (hd i hi (by omega)).1
    omega
  have hcm : ∀ i j, 1 ≤ i → i < j → j + 1 ≤ k →
      lift (L (k + 1)) (c i) < lift (L (k + 1)) (c j) := by
    intro i j hi hij hj
    have h := (hmono i j hi hij hj).2
    rw [(hcc i hi (by omega)).2.2, (hcc j (by omega) hj).2.2] at h
    have := lift_lt (L (k + 1)) (c i)
    have := lift_lt (L (k + 1)) (c j)
    omega
  have hfd : ∀ i, 1 ≤ i → i + 1 ≤ k →
      lift (L (k + 1)) (L (i + 1)) ≤ lift (L (k + 1)) (d i) := by
    intro i hi hik
    have h := (hfar' i hi hik).1
    have h2 := u_b_mono hp hc (i := 1) (j := i + 1) (by omega) (by omega)
    rcases conv_b1 (k := k) (L := L) (L (i + 1)) with h' | h'
    · rw [h'.2, (hd i hi hik).2] at h
      omega
    · omega
  have hfc : ∀ i, 1 ≤ i → i + 1 ≤ k →
      lift (L (k + 1)) (c i) ≤ lift (L (k + 1)) (L (i + k + 1 + 1)) := by
    intro i hi hik
    have h := (hfar' i hi hik).2
    have h2 : lift (L (k + 1)) (L (i + k + 1 + 1)) < lift (L (k + 1)) (L 1) := by
      rcases Nat.lt_or_ge (i + 1) k with h' | h'
      · have := u_a_v hp hc (i := i + 1) (by omega)
        rw [show i + 1 + k + 1 = i + k + 1 + 1 by omega] at this
        omega
      · rw [show i + k + 1 + 1 = 0 + (2 * k + 1) by omega, hp]
        exact hb1
    have h3 := lift_lt (L (k + 1)) (L (i + k + 1 + 1))
    rcases conv_b1 (k := k) (L := L) (L (i + k + 1 + 1)) with h' | h'
    · omega
    · rw [h'.2, (hcc i hi hik).2.2] at h
      have := lift_lt (L (k + 1)) (c i)
      omega
  -- (a) the last competitor chord ends at `w`
  have hdk : lift (L (k + 1)) (d (k - 1)) ≤ lift (L (k + 1)) (L k) := by
    by_contra hlt
    push Not at hlt
    have hdT := hchord (k - 1) (by omega) (by omega)
    obtain ⟨hc1, hc2, -⟩ := hcc (k - 1) (by omega) (by omega)
    rcases lt_trichotomy (lift (L (k + 1)) (c (k - 1))) (lift (L (k + 1)) (L 0)) with h | h | h
    · set l : List (Fin (2 * n) × Fin (2 * n)) :=
        [(L (k + 1), L 0), (L (k + 2), L 1)] ++
          List.ofFn (fun i : Fin (k - 1) => (c (i.val + 1), d (i.val + 1))) with hl
      have hmem : ∀ e ∈ l, InE T e := by
        intro e he
        rw [hl, List.mem_append, List.mem_ofFn] at he
        rcases he with he | ⟨i, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact inE_swap hang.2.1
          · have := hch 1 le_rfl (by omega)
            rw [e12] at this
            exact inE_swap this
        · exact inE_swap (hchord _ (by omega) (by have := i.isLt; omega))
      have hpw : l.Pairwise XC := by
        rw [hl, List.pairwise_append, List.pairwise_ofFn, List.pairwise_pair]
        refine ⟨xc_of_lt (L (k + 1)) (by dsimp only; rw [lift_self]; omega)
          (by dsimp only; omega) (by dsimp only; omega), fun i j hij => ?_,
          fun e he f hf => ?_⟩
        · have hij' : i.val < j.val := hij
          have := j.isLt
          have h1 := hcm (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
          have h2 := hdm (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
          have h3 := hcc (j.val + 1) (by omega) (by omega)
          have h4 := hd (i.val + 1) (by omega) (by omega)
          exact xc_of_lt (L (k + 1)) h1 (by dsimp only; omega) h2
        · rw [List.mem_ofFn] at hf
          obtain ⟨i, rfl⟩ := hf
          have := i.isLt
          have h3 := hcc (i.val + 1) (by omega) (by omega)
          have h4 := hd (i.val + 1) (by omega) (by omega)
          have h5 : lift (L (k + 1)) (c (i.val + 1)) ≤ lift (L (k + 1)) (c (k - 1)) := by
            rcases Nat.lt_or_ge (i.val + 1) (k - 1) with h' | h'
            · exact (hcm _ _ (by omega) h' (by omega)).le
            · rw [show i.val + 1 = k - 1 by omega]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact xc_of_lt (L (k + 1)) (by dsimp only; rw [lift_self]; omega)
              (by dsimp only; omega) (by dsimp only; omega)
          · exact xc_of_lt (L (k + 1)) (by dsimp only; omega) (by dsimp only; omega)
              (by dsimp only; omega)
      have := length_le_of_pairwise hT.1 l hmem hpw
      simp only [hl, List.length_append, List.length_cons, List.length_nil,
        List.length_ofFn] at this
      omega
    · have he : c (k - 1) = L 0 := lift_injective _ h
      have hdT' := inE_swap hdT
      rw [he] at hdT'
      exact not_chord_v_wu (by omega) hp hc hang hdT' hlt
    · exact not_chord_vb_wu hT.1 (by omega) hp hc hang hch (inE_swap hdT) h hc2 hlt
  have hdeq : d (k - 1) = L k := by
    have := hfd (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    exact lift_injective _ (le_antisymm hdk this)
  -- (c) the old configuration's competitor
  let b' : ℕ → Fin (2 * n) := fun i => if i = 1 then L i else d (i - 1)
  let a' : ℕ → Fin (2 * n) := fun i => if i = 1 then L (i + k + 1) else c (i - 1)
  have hdw : ∀ i, 1 ≤ i → i + 2 ≤ k → lift (L (k + 1)) (d i) < lift (L (k + 1)) (L k) := by
    intro i hi hik
    have := hdm i (k - 1) hi (by omega) (by omega)
    rw [hdeq] at this
    exact this
  obtain ⟨hchain, hfar⟩ := isChainAt_farther_of_u (T := T) (L := L) (b' := b') (a' := a')
    (by omega) hp hc
    (fun i hi hik => by
      simp only [b']
      split_ifs with h
      · subst h; exact ⟨hb1, hb1w⟩
      · exact ⟨by have := (hd (i - 1) (by omega) (by omega)).1; omega,
          hdw (i - 1) (by omega) (by omega)⟩)
    (fun i j hi hij hj => by
      simp only [b']
      split_ifs with h1 h2 h2
      · omega
      · subst h1; exact (hd (j - 1) (by omega) (by omega)).1
      · omega
      · exact hdm (i - 1) (j - 1) (by omega) (by omega) (by omega))
    (fun i hi hik => by
      simp only [a']
      split_ifs with h
      · subst h; exact ⟨u_a_pos hp hc le_rfl hik, u_a_v hp hc hik⟩
      · have h1 := (hcc (i - 1) (by omega) (by omega)).1
        have h2 := hfc (i - 1) (by omega) (by omega)
        rw [show i - 1 + k + 1 + 1 = i + k + 1 by omega] at h2
        exact ⟨by omega, lt_of_le_of_lt h2 (u_a_v hp hc hik)⟩)
    (fun i j hi hij hj => by
      simp only [a']
      split_ifs with h1 h2 h2
      · omega
      · subst h1
        have := (hcc (j - 1) (by omega) (by omega)).1
        rw [← e12] at this
        exact this
      · omega
      · exact hcm (i - 1) (j - 1) (by omega) (by omega) (by omega))
    (fun i hi hik => by
      simp only [b', a']
      split_ifs with h
      · subst h; exact hch 1 le_rfl hik
      · exact hchord (i - 1) (by omega) (by omega))
    (fun i hi hik => by
      simp only [b']
      split_ifs with h
      · exact le_rfl
      · have := hfd (i - 1) (by omega) (by omega)
        rwa [show i - 1 + 1 = i by omega] at this)
    (fun i hi hik => by
      simp only [a']
      split_ifs with h
      · exact le_rfl
      · have := hfc (i - 1) (by omega) (by omega)
        rwa [show i - 1 + k + 1 + 1 = i + k + 1 by omega] at this)
  have hold := hmax b' a' hchain hfar
  have hdold : ∀ j, 1 ≤ j → j + 2 ≤ k → d j = L (j + 1) ∧ c j = L (j + k + 1 + 1) := by
    intro j hj hjk
    have := hold (j + 1) (by omega) (by omega)
    simp only [b', a', if_neg (show j + 1 ≠ 1 by omega), Nat.add_sub_cancel] at this
    rw [show j + 1 + k + 1 = j + k + 1 + 1 by omega] at this
    exact this
  intro i hi hik
  rcases Nat.lt_or_ge (i + 1) k with h | h
  · exact hdold i hi (by omega)
  have hik' : i = k - 1 := by omega
  subst hik'
  refine ⟨by rw [hdeq, show k - 1 + 1 = k by omega], ?_⟩
  -- (d) the last chord starts at `v`
  have hv : L (k - 1 + k + 1 + 1) = L 0 := by
    rw [show k - 1 + k + 1 + 1 = 0 + (2 * k + 1) by omega, hp]
  rw [hv]
  by_contra hne
  have hcv : lift (L (k + 1)) (c (k - 1)) < lift (L (k + 1)) (L 0) := by
    have := hfc (k - 1) (by omega) (by omega)
    rw [hv] at this
    rcases lt_or_eq_of_le this with h' | h'
    · exact h'
    · exact absurd (lift_injective _ h') hne
  have hac : lift (L (k + 1)) (L (k - 1 + k + 1)) < lift (L (k + 1)) (c (k - 1)) := by
    rcases Nat.lt_or_ge 2 k with h' | h'
    · have h1 := (hdold (k - 2) (by omega) (by omega)).2
      have h2 := hcm (k - 2) (k - 1) (by omega) (by omega) (by omega)
      rw [h1, show k - 2 + k + 1 + 1 = k - 1 + k + 1 by omega] at h2
      exact h2
    · have := (hcc (k - 1) (by omega) (by omega)).1
      rw [show k - 1 + k + 1 = k + 2 by omega]
      exact this
  set l : List (Fin (2 * n) × Fin (2 * n)) :=
    List.ofFn (fun i : Fin (k - 1) => (L (i.val + 1 + k + 1), L (i.val + 1))) ++
      [(c (k - 1), L k), (L (k + 1), L 0)] with hl
  have hcw := hchord (k - 1) (by omega) (by omega)
  rw [hdeq] at hcw
  have hmem : ∀ e ∈ l, InE T e := by
    intro e he
    rw [hl, List.mem_append, List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩ | he
    · exact inE_swap (hch _ (by omega) (by have := i.isLt; omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact inE_swap hcw
      · exact inE_swap hang.2.1
  have hvw := u_v_b hp hc (i := k) (by omega) le_rfl
  have hpw : l.Pairwise XC := by
    rw [hl, List.pairwise_append, List.pairwise_ofFn, List.pairwise_pair]
    refine ⟨fun i j hij => ?_, (xc_of_lt (L (k + 1)) (by dsimp only; rw [lift_self]; omega)
      (by dsimp only; omega) (by dsimp only; omega)).symm, fun e he f hf => ?_⟩
    · have hij' : i.val < j.val := hij
      have := j.isLt
      exact xc_of_lt (L (k + 1)) (u_a_mono hp hc (by omega) (by omega))
        (by dsimp only
            have := u_a_v hp hc (i := j.val + 1) (by omega)
            have := u_v_b hp hc (i := i.val + 1) (by omega) (by omega)
            omega)
        (u_b_mono hp hc (by omega) (by omega))
    · rw [List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he
      have hi := i.isLt
      have ha := u_a_v hp hc (i := i.val + 1) (by omega)
      have hb := u_v_b hp hc (i := i.val + 1) (by omega) (by omega)
      have hbw : lift (L (k + 1)) (L (i.val + 1)) < lift (L (k + 1)) (L k) :=
        u_b_mono hp hc (by omega) le_rfl
      have hak : lift (L (k + 1)) (L (i.val + 1 + k + 1)) ≤
          lift (L (k + 1)) (L (k - 1 + k + 1)) := by
        rcases Nat.lt_or_ge (i.val + 1) (k - 1) with h' | h'
        · exact (u_a_mono hp hc h' (by omega)).le
        · rw [show i.val + 1 = k - 1 by omega]
      have ha0 := u_a_pos hp hc (i := i.val + 1) (by omega) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact xc_of_lt (L (k + 1)) (by dsimp only; omega) (by dsimp only; omega)
          (by dsimp only; omega)
      · exact (xc_of_lt (L (k + 1)) (by dsimp only; rw [lift_self]; omega)
          (by dsimp only; omega) (by dsimp only; omega)).symm
  have := length_le_of_pairwise hT.1 l hmem hpw
  simp only [hl, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn] at this
  omega

/-- A valid configuration rotates to a valid configuration ([PS, Theorem 4.1], end of the second
step). -/
theorem Valid.rotate (hT : IsKTri k T) (hk : 2 ≤ k) (hV : Valid k T L) :
    Valid k T (fun i => L (i + 1)) := by
  have hang' := hV.isAngle_next hT hk
  have hmx := hV.max_next hT hk
  obtain ⟨hp, hc, hang, hch, hmax⟩ := hV
  refine ⟨hp.add 1, hc.rotate hp 1, ?_, fun i hi hik => ?_, fun d c h1 h2 => hmx d c h1 h2⟩
  · simp only [Nat.zero_add]
    rwa [show k + 1 + 1 = k + 2 by omega]
  · show InE T (L (i + 1), L (i + k + 1 + 1))
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · have := hch (i + 1) (by omega) (by omega)
      rwa [show i + 1 + k + 1 = i + k + 1 + 1 by omega] at this
    · rw [show i + 1 = k by omega, show i + k + 1 + 1 = 0 + (2 * k + 1) by omega, hp]
      exact inE_swap hang.1

/-- **Every valid configuration is a star** ([PS, Theorem 4.1]): the first step, applied to the
`k` rotations of the configuration, gives the missing star edges. -/
theorem Valid.isStar (hT : IsKTri k T) (hk : 1 ≤ k) (hV : Valid k T L) : IsStar k T L := by
  have hrot : ∀ j, j + 1 ≤ k → Valid k T (fun i => L (i + j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hV
    | succ j ih =>
      intro hj
      have := (ih (by omega)).rotate hT (by omega)
      have e : (fun i => L (i + (j + 1))) = fun i => (fun i => L (i + j)) (i + 1) := by
        funext i
        simp only
        rw [show i + 1 + j = i + (j + 1) by omega]
      rw [e]
      exact this
  have hstep : ∀ j, j + 1 ≤ k → InE T (L (j + k + 1), L (j + 1)) := by
    intro j hj
    have := (hrot j hj).inE_first hT hk
    rwa [show k + 1 + j = j + k + 1 by omega, show 1 + j = j + 1 by omega] at this
  obtain ⟨hp, hc, hang, hch, -⟩ := hV
  refine ⟨hp, hc, fun i => ?_⟩
  have hm : 0 < 2 * k + 1 := by omega
  rw [hp.mod i, hp.mod (i + k), ← Nat.mod_add_mod]
  have hr := Nat.mod_lt i hm
  generalize i % (2 * k + 1) = r at hr ⊢
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · subst h0
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact hang.1
  rcases Nat.lt_or_ge k r with h1 | h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_ge (k + 1) r with h2 | h2
    · have := hch (r - k - 1) (by omega) (by omega)
      rw [show r - k - 1 + k + 1 = r by omega] at this
      rw [show r + k - (2 * k + 1) = r - k - 1 by omega]
      exact inE_swap this
    · rw [show r = k + 1 by omega, show k + 1 + k - (2 * k + 1) = 0 by omega]
      exact inE_swap hang.2.1
  · rw [Nat.mod_eq_of_lt (by omega)]
    have := hstep (r - 1) (by omega)
    rw [show r - 1 + k + 1 = r + k by omega, show r - 1 + 1 = r by omega] at this
    exact inE_swap this

end ZetaLis.KStar
