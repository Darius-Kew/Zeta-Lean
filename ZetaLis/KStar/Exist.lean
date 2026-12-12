import ZetaLis.KStar.Second

/-!
# Every relevant angle of a `k`-triangulation lies in a star ([PS, Theorem 4.1]): existence
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

variable (k) in
/-- Chords `[b i, a i]` (`1 ≤ i ≤ k - 1`) of `T` crossing the angle `(v; w, u)`, sorted. -/
def Chain (T : Finset (Seg n)) (v w u : Fin (2 * n)) (b a : ℕ → Fin (2 * n)) : Prop :=
  (∀ i j, 1 ≤ i → i < j → j + 1 ≤ k →
    lift v (b i) < lift v (b j) ∧ lift v (a i) < lift v (a j)) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ k → 0 < lift v (b i) ∧ lift v (b i) < lift v w ∧
    lift v u < lift v (a i)) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ k → InE T (b i, a i))

variable (k) in
/-- `(b', a')` is farther from `v` than `(b, a)`. -/
def Far (v : Fin (2 * n)) (b a b' a' : ℕ → Fin (2 * n)) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ k → lift v (b i) ≤ lift v (b' i) ∧ lift v (a' i) ≤ lift v (a i)

lemma Far.trans {v : Fin (2 * n)} {b a b' a' b'' a'' : ℕ → Fin (2 * n)}
    (h : Far k v b a b' a') (h' : Far k v b' a' b'' a'') : Far k v b a b'' a'' := fun i hi hik =>
  ⟨(h i hi hik).1.trans (h' i hi hik).1, (h' i hi hik).2.trans (h i hi hik).2⟩

lemma Far.refl (v : Fin (2 * n)) (b a : ℕ → Fin (2 * n)) : Far k v b a b a :=
  fun _ _ _ => ⟨le_rfl, le_rfl⟩

variable (k) in
/-- The potential `Σ_i (lift v (b i) + (2n - lift v (a i)))`. -/
def pot (v : Fin (2 * n)) (b a : ℕ → Fin (2 * n)) : ℕ :=
  ∑ i ∈ Icc 1 (k - 1), (lift v (b i) + (2 * n - lift v (a i)))

lemma pot_le (v : Fin (2 * n)) (b a : ℕ → Fin (2 * n)) : pot k v b a ≤ 4 * n * k := by
  unfold pot
  calc ∑ i ∈ Icc 1 (k - 1), (lift v (b i) + (2 * n - lift v (a i)))
      ≤ ∑ i ∈ Icc 1 (k - 1), 4 * n := by
        apply sum_le_sum
        intro i _
        have := lift_lt v (b i)
        omega
    _ = (k - 1) * (4 * n) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    _ ≤ 4 * n * k := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma pot_lt_of_far {v : Fin (2 * n)} {b a b' a' : ℕ → Fin (2 * n)} (h : Far k v b a b' a')
    {i : ℕ} (hi : 1 ≤ i) (hik : i + 1 ≤ k) (hne : b' i ≠ b i ∨ a' i ≠ a i) :
    pot k v b a < pot k v b' a' := by
  unfold pot
  apply sum_lt_sum
  · intro j hj
    rw [mem_Icc] at hj
    have := h j hj.1 (by omega)
    have := lift_lt v (a j)
    omega
  · refine ⟨i, mem_Icc.2 ⟨hi, by omega⟩, ?_⟩
    have h1 := h i hi hik
    have := lift_lt v (a i)
    rcases hne with hne | hne
    · have : lift v (b' i) ≠ lift v (b i) := fun e => hne (lift_injective v e)
      omega
    · have : lift v (a' i) ≠ lift v (a i) := fun e => hne (lift_injective v e)
      omega

/-- **A maximal (farthest) chain exists** above any chain. -/
lemma exists_max_chain {v w u : Fin (2 * n)} {b a : ℕ → Fin (2 * n)} (h : Chain k T v w u b a) :
    ∃ b' a', Chain k T v w u b' a' ∧ Far k v b a b' a' ∧
      ∀ b'' a'', Chain k T v w u b'' a'' → Far k v b' a' b'' a'' →
        ∀ i, 1 ≤ i → i + 1 ≤ k → b'' i = b' i ∧ a'' i = a' i := by
  classical
  induction hN : 4 * n * k - pot k v b a using Nat.strong_induction_on generalizing b a with
  | _ N ih =>
    by_cases hmax : ∀ b'' a'', Chain k T v w u b'' a'' → Far k v b a b'' a'' →
        ∀ i, 1 ≤ i → i + 1 ≤ k → b'' i = b i ∧ a'' i = a i
    · exact ⟨b, a, h, Far.refl v b a, hmax⟩
    · push Not at hmax
      obtain ⟨b'', a'', hch, hfar, i, hi, hik, hne⟩ := hmax
      have hlt := pot_lt_of_far hfar hi hik (by tauto)
      have hle := pot_le (k := k) v b'' a''
      obtain ⟨b', a', h1, h2, h3⟩ :=
        ih (4 * n * k - pot k v b'' a'') (by omega) hch rfl
      exact ⟨b', a', h1, hfar.trans h2, h3⟩

lemma circOrd_of_succ {L : ℕ → Fin (2 * n)}
    (h : ∀ i, i < 2 * k → lift (L 0) (L i) < lift (L 0) (L (i + 1))) : CircOrd k L := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge i j with h' | h'
    · exact lt_trans (ih h' (by omega)) (h j (by omega))
    · rw [show i = j by omega]
      exact h j (by omega)

variable (k) in
/-- The configuration `v, b_1, …, b_{k-1}, w, u, a_1, …, a_{k-1}` (periodic). -/
def mkL (v w u : Fin (2 * n)) (b a : ℕ → Fin (2 * n)) : ℕ → Fin (2 * n) := fun i =>
  if i % (2 * k + 1) = 0 then v
  else if i % (2 * k + 1) < k then b (i % (2 * k + 1))
  else if i % (2 * k + 1) = k then w
  else if i % (2 * k + 1) = k + 1 then u
  else a (i % (2 * k + 1) - k - 1)

section MkL

variable {v w u : Fin (2 * n)} {b a : ℕ → Fin (2 * n)}

lemma mkL_per : Per k (mkL k v w u b a) := by
  intro i
  simp only [mkL, Nat.add_mod_right]

lemma mkL_zero : mkL k v w u b a 0 = v := by simp [mkL]

lemma mkL_b {i : ℕ} (hi : 1 ≤ i) (hik : i < k) : mkL k v w u b a i = b i := by
  simp only [mkL, Nat.mod_eq_of_lt (show i < 2 * k + 1 by omega)]
  rw [if_neg (by omega), if_pos hik]

lemma mkL_k (hk : 1 ≤ k) : mkL k v w u b a k = w := by
  simp only [mkL, Nat.mod_eq_of_lt (show k < 2 * k + 1 by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_pos trivial]

lemma mkL_k1 (hk : 1 ≤ k) : mkL k v w u b a (k + 1) = u := by
  simp only [mkL, Nat.mod_eq_of_lt (show k + 1 < 2 * k + 1 by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]

lemma mkL_a {i : ℕ} (hi : 1 ≤ i) (hik : i < k) : mkL k v w u b a (i + k + 1) = a i := by
  simp only [mkL, Nat.mod_eq_of_lt (show i + k + 1 < 2 * k + 1 by omega)]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show i + k + 1 - k - 1 = i by omega]

end MkL

/-- A farthest chain on a relevant angle gives a valid configuration. -/
theorem valid_mkL (hk : 1 ≤ k) {v w u : Fin (2 * n)} (hang : IsAngle T v w u)
    {b a : ℕ → Fin (2 * n)} (hch : Chain k T v w u b a)
    (hmax : ∀ b'' a'', Chain k T v w u b'' a'' → Far k v b a b'' a'' →
      ∀ i, 1 ≤ i → i + 1 ≤ k → b'' i = b i ∧ a'' i = a i) :
    Valid k T (mkL k v w u b a) := by
  obtain ⟨hmono, hrange, hchord⟩ := hch
  have hw0 : 0 < lift v w := by
    have h := hang.1.1
    simp only at h
    exact Nat.pos_of_ne_zero (fun h' => h (lift_eq_zero_iff.1 h').symm)
  refine ⟨mkL_per, circOrd_of_succ fun i hi => ?_, ?_, fun i hi hik => ?_, fun b'' a'' h1 h2 => ?_⟩
  · rw [mkL_zero]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [mkL_zero, lift_self]
      rcases Nat.lt_or_ge 1 k with h | h
      · rw [mkL_b le_rfl h]; exact (hrange 1 le_rfl h).1
      · rw [show (0 + 1) = k by omega, mkL_k hk]; exact hw0
    rcases Nat.lt_or_ge (i + 1) k with h1 | h1
    · rw [mkL_b h0 (by omega), mkL_b (by omega) h1]
      exact (hmono i (i + 1) h0 (by omega) h1).1
    rcases Nat.lt_or_ge i k with h2 | h2
    · rw [mkL_b h0 h2, show i + 1 = k by omega, mkL_k hk]
      exact (hrange i h0 (by omega)).2.1
    rcases Nat.lt_or_ge i (k + 1) with h3 | h3
    · rw [show i = k by omega, mkL_k hk, mkL_k1 hk]
      exact hang.2.2.1
    rcases Nat.lt_or_ge i (k + 2) with h4 | h4
    · rw [show i = k + 1 by omega, mkL_k1 hk,
        show k + 1 + 1 = 1 + k + 1 by omega, mkL_a le_rfl (by omega)]
      exact (hrange 1 le_rfl (by omega)).2.2
    · rw [show i = (i - k - 1) + k + 1 by omega, mkL_a (by omega) (by omega),
        show i - k - 1 + k + 1 + 1 = (i - k - 1 + 1) + k + 1 by omega,
        mkL_a (by omega) (by omega)]
      exact (hmono _ _ (by omega) (by omega) (by omega)).2
  · rw [mkL_zero, mkL_k hk, mkL_k1 hk]
    exact hang
  · rw [mkL_b hi (by omega), mkL_a hi (by omega)]
    exact hchord i hi hik
  · have h1' : Chain k T v w u b'' a'' := by
      have e0 := mkL_zero (k := k) (v := v) (w := w) (u := u) (b := b) (a := a)
      have ek := mkL_k (k := k) (v := v) (w := w) (u := u) (b := b) (a := a) hk
      have ek1 := mkL_k1 (k := k) (v := v) (w := w) (u := u) (b := b) (a := a) hk
      unfold IsChainAt at h1
      rw [e0, ek, ek1] at h1
      exact h1
    have h2' : Far k v b a b'' a'' := by
      intro i hi hik
      have := h2 i hi hik
      rw [mkL_zero, mkL_b hi (by omega), mkL_a hi (by omega)] at this
      exact this
    intro i hi hik
    rw [mkL_b hi (by omega), mkL_a hi (by omega)]
    exact hmax b'' a'' h1' h2' i hi hik

lemma lift_succ_self (v : Fin (2 * n)) : lift v (v + 1) = 1 := by
  show ((v + 1) - v).val = 1
  rw [add_sub_cancel_left, Fin.val_one']
  have := NeZero.ne n
  exact Nat.mod_eq_of_lt (by omega)

lemma lift_add_one {u v : Fin (2 * n)} (h : v + 1 ≠ u) : lift u (v + 1) = lift u v + 1 := by
  have h1 := lift_succ_self v
  rw [lift_base u v (v + 1)] at h1
  have h2 := lift_lt u v
  have h3 : lift u (v + 1) ≠ 0 := fun e => h (lift_eq_zero_iff.1 e)
  split_ifs at h1 <;> omega

/-- **The main case of [PS, Theorem 4.1]**: if `[u, v + 1] ∉ T`, the angle `(v; w, u)` is the
angle of a valid configuration. -/
theorem exists_valid (hT : IsKTri k T) (hk : 1 ≤ k) {v w u : Fin (2 * n)}
    (hang : IsAngle T v w u) (hnot : toSeg (u, v + 1) ∉ T) :
    ∃ L, Valid k T L ∧ L 0 = v ∧ L k = w ∧ L (k + 1) = u := by
  have hw0 : 0 < lift v w := Nat.pos_of_ne_zero (fun h' => hang.1.1 (lift_eq_zero_iff.1 h').symm)
  have hwu := hang.2.2.1
  have hu1 : u ≠ v + 1 := by
    intro e
    have := lift_succ_self v
    rw [← e] at this
    omega
  obtain ⟨c, d, hcdm, hcdr, hcdT⟩ := exists_sorted_nat hT hu1 hnot
  have hvu : v ≠ u := fun e => hang.2.1.1 e
  have hQv : 0 < lift u v := Nat.pos_of_ne_zero (fun h' => hvu (lift_eq_zero_iff.1 h'))
  have hQv1 := lift_add_one (Ne.symm hu1)
  have hQlt := lift_lt u v
  have euv := lift_base u v u
  rw [lift_self, if_neg (by omega)] at euv
  -- `c_k = v`
  have hck : c k = v := by
    have h1 := (hcdr k hk le_rfl).2.1
    rw [hQv1] at h1
    rcases Nat.lt_or_ge (lift u (c k)) (lift u v) with h | h
    · exfalso
      set l : List (Fin (2 * n) × Fin (2 * n)) :=
        [(u, v)] ++ List.ofFn (fun i : Fin k => (c (i.val + 1), d (i.val + 1))) with hl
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
          exact xc_of_lt u h1.1 (by dsimp only; omega) h1.2
        · rw [List.mem_singleton] at he
          rw [List.mem_ofFn] at hf
          obtain ⟨i, rfl⟩ := hf
          subst he
          have := i.isLt
          have h3 := hcdr (i.val + 1) (by omega) (by omega)
          have h4 : lift u (c (i.val + 1)) ≤ lift u (c k) := by
            rcases Nat.lt_or_ge (i.val + 1) k with h' | h'
            · exact (hcdm _ _ (by omega) h' le_rfl).1.le
            · rw [show i.val + 1 = k by omega]
          exact xc_of_lt u (by dsimp only; rw [lift_self]; omega)
            (by dsimp only; omega) (by dsimp only; omega)
      have := length_le_of_pairwise hT.1 l hmem hpw
      simp [hl] at this
    · exact lift_injective u (by omega)
  -- `w` lies after `v` seen from `u`
  have ew := lift_base u v w
  have hvw : lift u v ≤ lift u w := by
    by_contra h
    rw [if_neg h] at ew
    have := lift_lt u w
    omega
  rw [if_pos hvw] at ew
  -- `d_k` is not beyond `w`
  have hdk : lift u (d k) ≤ lift u w := by
    by_contra hlt
    push Not at hlt
    have hvd : InE T (v, d k) := by rw [← hck]; exact hcdT k hk le_rfl
    have ed := lift_base u v (d k)
    have h1 := (hcdr k hk le_rfl).2.2
    rw [hQv1] at h1
    rw [if_pos (by omega)] at ed
    have := lift_lt u (d k)
    exact hang.2.2.2 (d k) (by omega) (by omega) hvd
  -- the chain `(d, c)`
  have hd : ∀ i, 1 ≤ i → i ≤ k → lift v (d i) = lift u (d i) - lift u v := by
    intro i hi hik
    have h1 := (hcdr i hi hik).2.2
    rw [hQv1] at h1
    rw [lift_base u v (d i), if_pos (by omega)]
  have hc : ∀ i, 1 ≤ i → i + 1 ≤ k → lift v (c i) = 2 * n + lift u (c i) - lift u v := by
    intro i hi hik
    have h1 := (hcdm i k hi (by omega) le_rfl).1
    rw [hck] at h1
    rw [lift_base u v (c i), if_neg (by omega)]
  have hch : Chain k T v w u d c := by
    refine ⟨fun i j hi hij hj => ?_, fun i hi hik => ?_, fun i hi hik => inE_swap (hcdT i hi
      (by omega))⟩
    · rw [hd i hi (by omega), hd j (by omega) (by omega), hc i hi (by omega), hc j (by omega) hj]
      have h1 := hcdm i j hi hij (by omega)
      have h2 := (hcdr i hi (by omega)).2.2
      rw [hQv1] at h2
      have := lift_lt u (c j)
      omega
    · rw [hd i hi (by omega), hc i hi hik, ew, euv]
      have h1 := hcdr i hi (by omega)
      rw [hQv1] at h1
      have h2 := (hcdm i k hi (by omega) le_rfl).2
      omega
  obtain ⟨b', a', h1, -, h3⟩ := exists_max_chain hch
  exact ⟨mkL k v w u b' a', valid_mkL hk hang h1 h3, mkL_zero, mkL_k hk, mkL_k1 hk⟩

end ZetaLis.KStar
