import ZetaLis.KStar.Exist

/-!
# Every relevant angle of a `k`-triangulation lies in a star ([PS, Theorem 4.1])
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

lemma lift_add_lift_eq {x y : Fin (2 * n)} (h : x ≠ y) : lift x y + lift y x = 2 * n := by
  have h1 := lift_base x y x
  rw [lift_self] at h1
  have hpos : 0 < lift x y := Nat.pos_of_ne_zero (fun h' => h (lift_eq_zero_iff.1 h').symm)
  rw [if_neg (by omega)] at h1
  have := lift_lt x y
  omega

variable (k) in
/-- The angle `(V; W, U)` is the angle at `L 0` of a star `L` of `T`. -/
def InStar (T : Finset (Seg n)) (V W U : Fin (2 * n)) : Prop :=
  ∃ L, IsStar k T L ∧ L 0 = V ∧ L k = W ∧ L (k + 1) = U

/-- If `[U, V + 1] ∈ T` and the angle `(U; V, V + 1)` lies in a star, so does `(V; W, U)`. -/
lemma inStar_of_next (hT : NoCrossing k T) {V W U : Fin (2 * n)} (hang : IsAngle T V W U)
    (h : InStar k T U V (V + 1)) : InStar k T V W U := by
  obtain ⟨L, hL, h0, hk, hk1⟩ := h
  have hL' := hL.rotate k
  refine ⟨fun i => L (i + k), hL', by simp [hk], ?_, ?_⟩
  · have hA := hL'.isAngle_zero hT
    simp only [Nat.zero_add] at hA
    have e : k + 1 + k = 0 + (2 * k + 1) := by omega
    rw [e, hL.1, h0, hk] at hA
    exact (hang.eq_left hA).symm
  · show L (k + 1 + k) = U
    rw [show k + 1 + k = 0 + (2 * k + 1) by omega, hL.1, h0]

lemma lift_add_one' (u x : Fin (2 * n)) (h : lift u x + 1 < 2 * n) :
    lift u (x + 1) = lift u x + 1 := by
  show (x + 1 - u).val = (x - u).val + 1
  rw [add_sub_right_comm, Fin.val_add, Fin.val_one']
  have := NeZero.ne n
  rw [Nat.mod_eq_of_lt (show 1 < 2 * n by omega)]
  exact Nat.mod_eq_of_lt h

/-- The sequence of angles in the reduction step of [PS, Theorem 4.1]. -/
def stp (v w u : Fin (2 * n)) : ℕ → Fin (2 * n) × Fin (2 * n) × Fin (2 * n)
  | 0 => (v, w, u)
  | j + 1 => ((stp v w u j).2.2, (stp v w u j).1, (stp v w u j).1 + 1)

lemma stp_lift (v w u : Fin (2 * n)) (i : ℕ) (h : lift u v + i + 1 < 2 * n) :
    lift u (stp v w u (2 * i)).1 = lift u v + i ∧ lift u (stp v w u (2 * i)).2.2 = i ∧
      lift u (stp v w u (2 * i + 1)).1 = i ∧
      lift u (stp v w u (2 * i + 1)).2.2 = lift u v + i + 1 := by
  induction i with
  | zero =>
    simp only [stp, Nat.add_zero, lift_self, true_and]
    exact lift_add_one' u v (by omega)
  | succ i ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
    have e1 : stp v w u (2 * (i + 1)) = ((stp v w u (2 * i + 1)).2.2, (stp v w u (2 * i + 1)).1,
        (stp v w u (2 * i + 1)).1 + 1) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]; rfl
    have e2 : stp v w u (2 * (i + 1) + 1) = ((stp v w u (2 * (i + 1))).2.2,
        (stp v w u (2 * (i + 1))).1, (stp v w u (2 * (i + 1))).1 + 1) := rfl
    have q1 : lift u (stp v w u (2 * (i + 1))).1 = lift u v + (i + 1) := by
      rw [e1]; simp only; omega
    have q2 : lift u (stp v w u (2 * (i + 1))).2.2 = i + 1 := by
      rw [e1]; simp only; rw [lift_add_one' u _ (by omega), h3]
    refine ⟨q1, q2, ?_, ?_⟩
    · rw [e2]; simp only; exact q2
    · rw [e2]; simp only; rw [lift_add_one' u _ (by omega), q1]

/-- **Every relevant angle of a `k`-triangulation is the angle of a star** ([PS,
Theorem 4.1]). -/
theorem exists_star (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {v w u : Fin (2 * n)}
    (hang : IsAngle T v w u) (hrel : k ≤ lift v w) (hrel' : lift v u + k ≤ 2 * n) :
    InStar k T v w u := by
  by_contra hno
  have hV1 : ∀ {V W U : Fin (2 * n)}, IsAngle T V W U → U ≠ V + 1 := by
    intro V W U hA e
    have h1 := lift_succ_self V
    have h2 := hA.2.2.1
    have h3 : 0 < lift V W := Nat.pos_of_ne_zero (fun h' => hA.1.1 (lift_eq_zero_iff.1 h').symm)
    rw [← e] at h1
    omega
  -- the invariant along the sequence of angles
  have key : ∀ j, IsAngle T (stp v w u j).1 (stp v w u j).2.1 (stp v w u j).2.2 ∧
      k ≤ lift (stp v w u j).1 (stp v w u j).2.1 ∧
      lift (stp v w u j).1 (stp v w u j).2.2 + k ≤ 2 * n ∧
      ¬ InStar k T (stp v w u j).1 (stp v w u j).2.1 (stp v w u j).2.2 ∧
      InE T ((stp v w u j).2.2, (stp v w u j).1 + 1) := by
    intro j
    induction j with
    | zero =>
      refine ⟨hang, hrel, hrel', hno, ?_⟩
      by_contra hne
      obtain ⟨L, hL, h0, hk', hk1⟩ := exists_valid hT hk hang (fun h => hne ⟨hV1 hang, h⟩)
      exact hno ⟨L, hL.isStar hT hk, h0, hk', hk1⟩
    | succ j ih =>
      obtain ⟨hA, hr1, hr2, hns, hE⟩ := ih
      set V := (stp v w u j).1
      set W := (stp v w u j).2.1
      set U := (stp v w u j).2.2
      have hsV : (stp v w u (j + 1)).1 = U := rfl
      have hsW : (stp v w u (j + 1)).2.1 = V := rfl
      have hsU : (stp v w u (j + 1)).2.2 = V + 1 := rfl
      rw [hsV, hsW, hsU]
      have hWU := hA.2.2.1
      have hVU : V ≠ U := hA.2.1.1
      have hUV := lift_add_lift_eq hVU
      have hU1 := lift_add_one (u := U) (Ne.symm (hV1 hA))
      have hA' : IsAngle T U V (V + 1) := by
        refine ⟨inE_swap hA.2.1, hE, by omega, fun t h1 h2 _ => by omega⟩
      have hr1' : k ≤ lift U V := by omega
      have hr2' : lift U (V + 1) + k ≤ 2 * n := by omega
      have hns' : ¬ InStar k T U V (V + 1) := fun h => hns (inStar_of_next hT.1 hA h)
      refine ⟨hA', hr1', hr2', hns', ?_⟩
      by_contra hne
      obtain ⟨L, hL, h0, hk', hk1⟩ := exists_valid hT hk hA' (fun h => hne ⟨hV1 hA', h⟩)
      exact hns' ⟨L, hL.isStar hT hk, h0, hk', hk1⟩
  have hvu : v ≠ u := hang.2.1.1
  have hsum := lift_add_lift_eq hvu
  have hwu := hang.2.2.1
  -- a `(k+1)`-crossing
  rcases Nat.lt_or_ge k (lift u v) with hDk | hDk
  · -- the chords `[u + i, v + i]`, from the odd steps
    let ch : ℕ → Fin (2 * n) × Fin (2 * n) := fun i =>
      if i = 0 then (u, v)
      else ((stp v w u (2 * (i - 1) + 1)).1 + 1, (stp v w u (2 * (i - 1) + 1)).2.2)
    have hpos : ∀ i, i ≤ k → lift u (ch i).1 = i ∧ lift u (ch i).2 = lift u v + i := by
      intro i hi
      simp only [ch]
      split_ifs with h
      · subst h; simp [lift_self]
      · obtain ⟨-, -, h3, h4⟩ := stp_lift v w u (i - 1) (by omega)
        rw [lift_add_one' u _ (by omega), h3, h4]
        constructor <;> omega
    set l := List.ofFn (fun i : Fin (k + 1) => ch i.val) with hl
    have hmem : ∀ e ∈ l, InE T e := by
      intro e he
      rw [hl, List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he
      simp only [ch]
      split_ifs with h
      · exact inE_swap hang.2.1
      · exact inE_swap (key _).2.2.2.2
    have hpw : l.Pairwise XC := by
      rw [hl, List.pairwise_ofFn]
      intro i j hij
      have hij' : i.val < j.val := hij
      have hi := i.isLt
      have hj := j.isLt
      have p1 := hpos i.val (by omega)
      have p2 := hpos j.val (by omega)
      exact xc_of_lt u (by omega) (by omega) (by omega)
    have := length_le_of_pairwise hT.1 l hmem hpw
    simp [hl] at this
  · -- the chords `[u + i, v + i + 1]`, from the even steps
    let ch : ℕ → Fin (2 * n) × Fin (2 * n) := fun i =>
      ((stp v w u (2 * i)).2.2, (stp v w u (2 * i)).1 + 1)
    have hpos : ∀ i, i ≤ k → lift u (ch i).1 = i ∧ lift u (ch i).2 = lift u v + i + 1 := by
      intro i hi
      obtain ⟨h1, h2, -, -⟩ := stp_lift v w u i (by omega)
      simp only [ch]
      rw [lift_add_one' u _ (by omega), h1, h2]
      exact ⟨rfl, rfl⟩
    set l := List.ofFn (fun i : Fin (k + 1) => ch i.val) with hl
    have hmem : ∀ e ∈ l, InE T e := by
      intro e he
      rw [hl, List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he
      exact (key _).2.2.2.2
    have hpw : l.Pairwise XC := by
      rw [hl, List.pairwise_ofFn]
      intro i j hij
      have hij' : i.val < j.val := hij
      have hi := i.isLt
      have hj := j.isLt
      have p1 := hpos i.val (by omega)
      have p2 := hpos j.val (by omega)
      exact xc_of_lt u (by omega) (by omega) (by omega)
    have := length_le_of_pairwise hT.1 l hmem hpw
    simp [hl] at this

end ZetaLis.KStar
