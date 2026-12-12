import ZetaLis.KStar.Bisector

/-!
# Existence of common bisectors ([PS, Theorem 3.5])

The parity argument of [PS, Theorem 3.5]: orient the edges of a star `R` along its star order
`R i → R (i + k)`, and say that a star `S` lies on the positive side of an oriented edge `x → y`
if fewer vertices of `S` lie on the open arc from `x` to `y` than on the open arc from `y` to `x`
(`opCnt`). For edges of `T` the two counts are never equal (`opCnt_ne`), if `S` lies on the
negative side of one edge it lies on the positive side of the next (`pos_next`), and since `2k+1`
is odd there are two consecutive positive edges. At their common vertex, the angle of `R`
contains the gap vertex of `S` (`bisector_of_pos`).
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

/-! ### Counting over a period -/

/-- Counting over a full period does not depend on the starting index. -/
lemma card_filter_shift (m : ℕ) (f : ℕ → Prop) [DecidablePred f] (hf : ∀ i, f (i + m) ↔ f i)
    (c : ℕ) : ((range m).filter fun j => f (j + c)).card = ((range m).filter f).card := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih, card_filter, card_filter]
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ j, g j = if f (j + c) then 1 else 0 := ⟨_, fun _ => rfl⟩
    have e1 : ∑ j ∈ range m, (if f (j + (c + 1)) then 1 else 0) = ∑ j ∈ range m, g (j + 1) :=
      sum_congr rfl fun j _ => by rw [hg, show j + 1 + c = j + (c + 1) by omega]
    have e2 : ∑ j ∈ range m, (if f (j + c) then 1 else 0) = ∑ j ∈ range m, g j :=
      sum_congr rfl fun j _ => (hg j).symm
    have h1 := sum_range_succ' g m
    have h2 := sum_range_succ g m
    have h3 : g m = g 0 := by
      rw [hg, hg, Nat.zero_add, show m + c = c + m by omega]
      exact if_congr (hf c) rfl rfl
    rw [e1, e2]
    omega

lemma card_filter_ge' {m lo hi : ℕ} {P : ℕ → Prop} [DecidablePred P] (hhi : hi < m)
    (h : ∀ j, lo ≤ j → j ≤ hi → P j) : hi + 1 - lo ≤ ((range m).filter P).card := by
  have hs : Icc lo hi ⊆ (range m).filter P := fun j hj => by
    rw [mem_Icc] at hj
    rw [mem_filter, mem_range]
    exact ⟨by omega, h j hj.1 hj.2⟩
  have := card_le_card hs
  rwa [Nat.card_Icc] at this

lemma card_filter_le' {m lo hi : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ j, j < m → P j → lo ≤ j ∧ j ≤ hi) : ((range m).filter P).card ≤ hi + 1 - lo := by
  have hs : (range m).filter P ⊆ Icc lo hi := fun j hj => by
    rw [mem_filter, mem_range] at hj
    rw [mem_Icc]
    exact h j hj.1 hj.2
  have := card_le_card hs
  rwa [Nat.card_Icc] at this

/-! ### Counting increasing sequences against a threshold -/

variable (k) in
/-- The number of `j ≤ 2k` with `0 < ℓ j < X`. -/
def Acnt (ℓ : ℕ → ℕ) (X : ℕ) : ℕ := ((range (2 * k + 1)).filter fun j => 0 < ℓ j ∧ ℓ j < X).card

variable (k) in
/-- The number of `j ≤ 2k` with `X < ℓ j`. -/
def Bcnt (ℓ : ℕ → ℕ) (X : ℕ) : ℕ := ((range (2 * k + 1)).filter fun j => X < ℓ j).card

section Mono

variable {ℓ : ℕ → ℕ} (hk : 1 ≤ k) (hm : ∀ i j, i < j → j ≤ 2 * k → ℓ i < ℓ j)
include hk hm

lemma mono_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * k) : ℓ i ≤ ℓ j := by
  rcases Nat.lt_or_ge i j with h | h
  · exact (hm i j h hj).le
  · rw [show i = j by omega]

lemma out_lt (h0 : 0 < ℓ 0) {X : ℕ} (h : ℓ k < X) : Bcnt k ℓ X < Acnt k ℓ X := by
  have a := card_filter_ge' (m := 2 * k + 1) (lo := 0) (hi := k)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) (by omega) fun j _ hj =>
      ⟨lt_of_lt_of_le h0 (mono_le hk hm (Nat.zero_le j) (by omega)),
        lt_of_le_of_lt (mono_le hk hm hj (by omega)) h⟩
  have b := card_filter_le' (m := 2 * k + 1) (lo := k + 1) (hi := 2 * k)
    (P := fun j => X < ℓ j) fun j hj hP => by
      refine ⟨?_, by omega⟩
      by_contra hc
      have := mono_le hk hm (show j ≤ k by omega) (by omega)
      omega
  unfold Acnt Bcnt
  omega

lemma out_gt (h0 : 0 < ℓ 0) {X : ℕ} (h : X < ℓ k) : Acnt k ℓ X < Bcnt k ℓ X := by
  have a := card_filter_le' (m := 2 * k + 1) (lo := 0) (hi := k - 1)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) fun j hj hP => by
      refine ⟨Nat.zero_le _, ?_⟩
      by_contra hc
      have := mono_le hk hm (show k ≤ j by omega) (by omega)
      omega
  have b := card_filter_ge' (m := 2 * k + 1) (lo := k) (hi := 2 * k)
    (P := fun j => X < ℓ j) (by omega) fun j hj hj' =>
      lt_of_lt_of_le h (mono_le hk hm hj hj')
  unfold Acnt Bcnt
  omega

lemma out_ge (h0 : 0 < ℓ 0) {X : ℕ} (h : ℓ k ≤ X) : Bcnt k ℓ X ≤ Acnt k ℓ X := by
  have a := card_filter_ge' (m := 2 * k + 1) (lo := 0) (hi := k - 1)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) (by omega) fun j _ hj =>
      ⟨lt_of_lt_of_le h0 (mono_le hk hm (Nat.zero_le j) (by omega)),
        lt_of_lt_of_le (hm j k (by omega) (by omega)) h⟩
  have b := card_filter_le' (m := 2 * k + 1) (lo := k + 1) (hi := 2 * k)
    (P := fun j => X < ℓ j) fun j hj hP => by
      refine ⟨?_, by omega⟩
      by_contra hc
      have := mono_le hk hm (show j ≤ k by omega) (by omega)
      omega
  unfold Acnt Bcnt
  omega

lemma out_le (h0 : 0 < ℓ 0) {X : ℕ} (h : X ≤ ℓ k) : Acnt k ℓ X ≤ Bcnt k ℓ X := by
  have a := card_filter_le' (m := 2 * k + 1) (lo := 0) (hi := k - 1)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) fun j hj hP => by
      refine ⟨Nat.zero_le _, ?_⟩
      by_contra hc
      have := mono_le hk hm (show k ≤ j by omega) (by omega)
      omega
  have b := card_filter_ge' (m := 2 * k + 1) (lo := k + 1) (hi := 2 * k)
    (P := fun j => X < ℓ j) (by omega) fun j hj hj' =>
      lt_of_le_of_lt h (hm k j (by omega) hj')
  unfold Acnt Bcnt
  omega

lemma in_le (h0 : ℓ 0 = 0) {X : ℕ} (h : X ≤ ℓ k) : Acnt k ℓ X < Bcnt k ℓ X := by
  have a := card_filter_le' (m := 2 * k + 1) (lo := 1) (hi := k - 1)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) fun j hj hP => by
      refine ⟨?_, ?_⟩
      · by_contra hc
        rw [show j = 0 by omega, h0] at hP
        omega
      · by_contra hc
        have := mono_le hk hm (show k ≤ j by omega) (by omega)
        omega
  have b := card_filter_ge' (m := 2 * k + 1) (lo := k + 1) (hi := 2 * k)
    (P := fun j => X < ℓ j) (by omega) fun j hj hj' =>
      lt_of_le_of_lt h (hm k j (by omega) hj')
  unfold Acnt Bcnt
  omega

lemma in_ge (h0 : ℓ 0 = 0) {X : ℕ} (h : ℓ (k + 1) ≤ X) : Bcnt k ℓ X < Acnt k ℓ X := by
  have a := card_filter_ge' (m := 2 * k + 1) (lo := 1) (hi := k)
    (P := fun j => 0 < ℓ j ∧ ℓ j < X) (by omega) fun j hj hj' => by
      refine ⟨?_, lt_of_lt_of_le (hm j (k + 1) (by omega) (by omega)) h⟩
      have := hm 0 j (by omega) (by omega)
      omega
  have b := card_filter_le' (m := 2 * k + 1) (lo := k + 2) (hi := 2 * k)
    (P := fun j => X < ℓ j) fun j hj hP => by
      refine ⟨?_, by omega⟩
      by_contra hc
      have := mono_le hk hm (show j ≤ k + 1 by omega) (by omega)
      omega
  unfold Acnt Bcnt
  omega

end Mono

/-! ### Vertices of a star on arcs -/

variable (k) in
/-- The number of vertices of the star `S` on the open clockwise arc from `x` to `y`. -/
def opCnt (S : ℕ → Fin (2 * n)) (x y : Fin (2 * n)) : ℕ :=
  ((range (2 * k + 1)).filter fun j => 0 < lift x (S j) ∧ lift x (S j) < lift x y).card

/-- The open arc from `y` back to `x`, seen from `x`. -/
lemma arc_back {x y t : Fin (2 * n)} (h : x ≠ y) :
    (0 < lift y t ∧ lift y t < lift y x) ↔ lift x y < lift x t := by
  rw [lift_base x y t, lift_base x y x, lift_self]
  have := lift_lt x t
  have := lift_lt x y
  have hp : 0 < lift x y := Nat.pos_of_ne_zero fun h' => h (lift_eq_zero_iff.1 h').symm
  split_ifs <;> omega

lemma opCnt_eq_A {S : ℕ → Fin (2 * n)} (hp : Per k S) (v x : Fin (2 * n)) (c : ℕ) :
    opCnt k S v x = Acnt k (fun j => lift v (S (j + c))) (lift v x) :=
  (card_filter_shift (2 * k + 1) (fun j => 0 < lift v (S j) ∧ lift v (S j) < lift v x)
    (fun i => by simp only [hp i]) c).symm

lemma opCnt_eq_B {S : ℕ → Fin (2 * n)} (hp : Per k S) {v x : Fin (2 * n)} (h : v ≠ x) (c : ℕ) :
    opCnt k S x v = Bcnt k (fun j => lift v (S (j + c))) (lift v x) := by
  unfold opCnt
  rw [filter_congr (fun j _ => arc_back (t := S j) h)]
  exact (card_filter_shift (2 * k + 1) (fun j => lift v x < lift v (S j))
    (fun i => by simp only [hp i]) c).symm

lemma opCnt_mono {S : ℕ → Fin (2 * n)} {x y x' y' : Fin (2 * n)}
    (h : ∀ t, 0 < lift x t → lift x t < lift x y → 0 < lift x' t ∧ lift x' t < lift x' y') :
    opCnt k S x y ≤ opCnt k S x' y' :=
  card_le_card fun j hj => by
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, h _ hj.2.1 hj.2.2⟩

/-- Positions of the vertices of a star seen from one of its vertices. -/
lemma pos_vertex {S : ℕ → Fin (2 * n)} (hp : Per k S) (hc : CircOrd k S) (c : ℕ) :
    ∀ i j, i < j → j ≤ 2 * k → lift (S c) (S (i + c)) < lift (S c) (S (j + c)) := by
  intro i j hij hj
  have := hc.rotate hp c i j hij hj
  simp only [Nat.zero_add] at this
  exact this

/-- **Every point outside a star lies in one of its gaps** ([PS, Lemma 3.1 (2)]). -/
lemma exists_inGap (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hp : Per k S) (hc : CircOrd k S)
    {v : Fin (2 * n)} (hv : ∀ j, S j ≠ v) : ∃ b, InGap k S b v := by
  have hv0 : 0 < lift (S 0) v :=
    Nat.pos_of_ne_zero fun h => hv 0 (lift_eq_zero_iff.1 h).symm
  have hspec : lift (S 0) (S (Nat.findGreatest (fun j => lift (S 0) (S j) < lift (S 0) v)
      (2 * k))) < lift (S 0) v :=
    Nat.findGreatest_spec (P := fun j => lift (S 0) (S j) < lift (S 0) v) (m := 0)
      (Nat.zero_le _) (by simp only [lift_self]; exact hv0)
  have hle := Nat.findGreatest_le (P := fun j => lift (S 0) (S j) < lift (S 0) v) (2 * k)
  have hmax : ∀ j, Nat.findGreatest (fun j => lift (S 0) (S j) < lift (S 0) v) (2 * k) < j →
      j ≤ 2 * k → ¬ lift (S 0) (S j) < lift (S 0) v := fun j h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun j => lift (S 0) (S j) < lift (S 0) v) h1 h2
  generalize Nat.findGreatest (fun j => lift (S 0) (S j) < lift (S 0) v) (2 * k) = c at *
  rcases Nat.lt_or_ge c (2 * k) with h | h
  · have h2 : lift (S 0) v < lift (S 0) (S (c + 1)) := by
      have := hmax (c + 1) (by omega) (by omega)
      have hne : lift (S 0) (S (c + 1)) ≠ lift (S 0) v := fun e => hv _ (lift_inj.1 e)
      omega
    rcases Nat.lt_or_ge c k with h' | h'
    · refine ⟨c + k + 1, (inGap_hi hp hc (by omega) (by omega) v).2 ?_⟩
      rw [show c + k + 1 - k - 1 = c by omega, show c + k + 1 - k = c + 1 by omega]
      exact ⟨hspec, h2⟩
    · refine ⟨c - k, (inGap_lo hp hc (by omega) v).2 ?_⟩
      rw [show c - k + k = c by omega]
      exact ⟨hspec, h2⟩
  · refine ⟨k, (inGap_mid hp hc hk v).2 ?_⟩
    rw [show 2 * k = c by omega]
    exact hspec

/-- Positions of the vertices of a star seen from a point in its gap at `S b`: starting from
`S (b + k + 1)` they increase, and `S b` is the middle one. -/
lemma pos_gap (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hp : Per k S) (hc : CircOrd k S)
    {b : ℕ} {v : Fin (2 * n)} (hg : InGap k S b v) {c : ℕ} (hcb : c = b + k + 1) :
    (∀ i j, i < j → j ≤ 2 * k → lift v (S (i + c)) < lift v (S (j + c))) ∧
      0 < lift v (S (0 + c)) ∧ S (k + c) = S b := by
  subst hcb
  have hp' := hp.add (b + k + 1)
  have hc' := hc.rotate hp (b + k + 1)
  have e0 : S (k + (b + k + 1)) = S b := by
    rw [show k + (b + k + 1) = b + (2 * k + 1) by omega, hp]
  have hg' : InGap k (fun i => S (i + (b + k + 1))) k v := by
    refine InGap.of_eq (L := S) (i := b) e0.symm ?_ ?_ hg
    · show S (b + k) = S (k + k + (b + k + 1))
      rw [show k + k + (b + k + 1) = b + k + (2 * k + 1) by omega, hp]
    · show S (b + k + 1) = S (k + k + 1 + (b + k + 1))
      rw [show k + k + 1 + (b + k + 1) = b + k + 1 + (2 * k + 1) by omega, hp]
  have hmid := (inGap_mid hp' hc' hk v).1 hg'
  simp only [Nat.zero_add] at hmid
  have hall : ∀ i, i ≤ 2 * k → lift (S (b + k + 1)) (S (i + (b + k + 1))) <
      lift (S (b + k + 1)) v := by
    intro i hi
    rcases Nat.lt_or_ge i (2 * k) with h | h
    · have := hc' i (2 * k) h le_rfl
      simp only [Nat.zero_add] at this
      omega
    · rw [show i = 2 * k by omega]
      exact hmid
  have conv : ∀ i, i ≤ 2 * k → lift v (S (i + (b + k + 1))) =
      2 * n + lift (S (b + k + 1)) (S (i + (b + k + 1))) - lift (S (b + k + 1)) v := by
    intro i hi
    rw [lift_base (S (b + k + 1)) v, if_neg (by have := hall i hi; omega)]
  refine ⟨fun i j hij hj => ?_, ?_, e0⟩
  · rw [conv i (by omega), conv j hj]
    have a1 := hc' i j hij hj
    simp only [Nat.zero_add] at a1
    have a2 := hall j hj
    have a3 := hall i (by omega)
    have a4 := lift_lt (S (b + k + 1)) v
    generalize lift (S (b + k + 1)) v = X at *
    generalize lift (S (b + k + 1)) (S (i + (b + k + 1))) = A at *
    generalize lift (S (b + k + 1)) (S (j + (b + k + 1))) = B at *
    omega
  · rw [conv 0 (by omega)]
    have := lift_lt (S (b + k + 1)) v
    omega

/-- Two angles of `T` at the same vertex are equal or have disjoint interiors. -/
lemma IsAngle.disj {v w u w' u' : Fin (2 * n)} (h : IsAngle T v w u) (h' : IsAngle T v w' u') :
    (w = w' ∧ u = u') ∨ lift v u ≤ lift v w' ∨ lift v u' ≤ lift v w := by
  rcases lt_trichotomy (lift v w) (lift v w') with hl | hl | hl
  · right; left
    by_contra hc
    push_neg at hc
    exact h.2.2.2 w' hl hc h'.1
  · left
    have e : w = w' := lift_inj.1 hl
    subst e
    exact ⟨rfl, h.eq_right h'⟩
  · right; right
    by_contra hc
    push_neg at hc
    exact h'.2.2.2 w hl hc h.1

/-! ### The parity argument -/

/-- **Sides are well defined** ([PS, Corollary 3.3]): a star `S` of `T` never has the same
number of vertices on both sides of an edge of `T`. -/
theorem opCnt_ne (hT : NoCrossing k T) (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hS : IsStar k T S)
    {x y : Fin (2 * n)} (hxy : InE T (x, y)) : opCnt k S x y ≠ opCnt k S y x := by
  have hne : x ≠ y := hxy.1
  by_cases hx : ∃ c, S c = x
  · obtain ⟨c, rfl⟩ := hx
    rw [opCnt_eq_A hS.1 _ _ c, opCnt_eq_B hS.1 hne c]
    have hm := pos_vertex hS.1 hS.2.1 c
    have h0 : (fun j => lift (S c) (S (j + c))) 0 = 0 := by simp [lift_self]
    have hang := hS.isAngle hT c
    rcases Nat.lt_or_ge (lift (S c) (S (k + c))) (lift (S c) y) with h1 | h1
    · rcases Nat.lt_or_ge (lift (S c) y) (lift (S c) (S (k + 1 + c))) with h2 | h2
      · exfalso
        exact hang.2.2.2 y (by rwa [Nat.add_comm c k])
          (by rwa [show c + k + 1 = k + 1 + c by omega]) hxy
      · exact (in_ge hk hm h0 h2).ne'
    · exact (in_le hk hm h0 h1).ne
  · push_neg at hx
    obtain ⟨b, hg⟩ := exists_inGap hk hS.1 hS.2.1 hx
    obtain ⟨hm, h0, hb⟩ := pos_gap hk hS.1 hS.2.1 hg (c := b + k + 1) rfl
    rw [opCnt_eq_A hS.1 _ _ (b + k + 1), opCnt_eq_B hS.1 hne (b + k + 1)]
    rcases lt_trichotomy (lift x (S (k + (b + k + 1)))) (lift x y) with h1 | h1 | h1
    · exact (out_lt hk hm h0 h1).ne'
    · exfalso
      rw [lift_inj, hb] at h1
      have hang := hS.isAngle hT b
      exact hang.2.2.2 x hg.1 hg.2 (by rw [h1]; exact inE_swap hxy)
    · exact (out_gt hk hm h0 h1).ne

/-- If `S` lies on the negative side of `R i → R (i+k)`, it lies on the positive side of
`R (i+k) → R (i+2k)` ([PS, proof of Theorem 3.5]). -/
lemma pos_next (hT : NoCrossing k T) (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)} (hR : IsStar k T R)
    (hS : IsStar k T S) (i : ℕ)
    (h : ¬ opCnt k S (R i) (R (i + k)) < opCnt k S (R (i + k)) (R i)) :
    opCnt k S (R (i + k)) (R (i + k + k)) < opCnt k S (R (i + k + k)) (R (i + k)) := by
  have hne := opCnt_ne hT hk hS (hR.edge i)
  have hlt : opCnt k S (R (i + k)) (R i) < opCnt k S (R i) (R (i + k)) := by omega
  have hm1 := pos_vertex hR.1 hR.2.1 (i + k)
  have hm2 := pos_vertex hR.1 hR.2.1 (i + k + k)
  have m1 : opCnt k S (R (i + k)) (R (i + k + k)) ≤ opCnt k S (R (i + k)) (R i) := by
    apply opCnt_mono
    intro t ht1 ht2
    refine ⟨ht1, lt_trans ht2 ?_⟩
    have := hm1 k (k + 1) (by omega) (by omega)
    rwa [show k + (i + k) = i + k + k by omega,
      show k + 1 + (i + k) = i + (2 * k + 1) by omega, hR.1] at this
  have m2 : opCnt k S (R i) (R (i + k)) ≤ opCnt k S (R (i + k + k)) (R (i + k)) := by
    apply opCnt_mono
    intro t ht1 ht2
    have a1 := hm2 0 1 (by omega) (by omega)
    have a2 := hm2 1 (k + 1) (by omega) (by omega)
    rw [Nat.zero_add, lift_self, show 1 + (i + k + k) = i + (2 * k + 1) by omega, hR.1] at a1
    rw [show 1 + (i + k + k) = i + (2 * k + 1) by omega, hR.1,
      show k + 1 + (i + k + k) = i + k + (2 * k + 1) by omega, hR.1] at a2
    have := (arc_base (R (i + k + k)) (R i) (R (i + k)) t a2).2 ⟨ht1, ht2⟩
    exact ⟨lt_trans a1 this.1, this.2⟩
  omega

/-- On an odd cycle, a predicate whose failure at `i` forces it at `i + k` holds at two
consecutive places `i`, `i + k` of the star order. -/
lemma exists_pos_pos {P : ℕ → Prop} (hP : ∀ i, P (i + (2 * k + 1)) ↔ P i)
    (h : ∀ i, ¬ P i → P (i + k)) : ∃ i, P i ∧ P (i + k) := by
  by_contra hno
  push_neg at hno
  have key : ∀ i, P (i + k) ↔ ¬ P i := fun i => ⟨fun h1 h2 => hno i h2 h1, h i⟩
  have step : ∀ i, P (i + 1) ↔ P i := by
    intro i
    have h1 := key (i + 1 + k)
    have h2 := key (i + 1)
    have h3 := hP i
    rw [show i + 1 + k + k = i + (2 * k + 1) by omega] at h1
    tauto
  have all : ∀ i, P i ↔ P 0 := by
    intro i
    induction i with
    | zero => exact Iff.rfl
    | succ i ih => rw [step, ih]
  have := key 0
  rw [Nat.zero_add, all k] at this
  tauto

/-- Two consecutive positive edges at `R (i + k)` give a common bisector, or a common angle. -/
lemma bisector_of_pos (hT : NoCrossing k T) (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)}
    (hR : IsStar k T R) (hS : IsStar k T S) (i : ℕ)
    (h1 : opCnt k S (R i) (R (i + k)) < opCnt k S (R (i + k)) (R i))
    (h2 : opCnt k S (R (i + k)) (R (i + k + k)) < opCnt k S (R (i + k + k)) (R (i + k))) :
    (∃ i j, R i = S j ∧ R (i + k) = S (j + k)) ∨ ∃ a b, InGap k R a (S b) ∧ InGap k S b (R a) := by
  have hu : R (i + k + k + 1) = R i := by
    rw [show i + k + k + 1 = i + (2 * k + 1) by omega, hR.1]
  have hRang := hR.isAngle hT (i + k)
  rw [hu] at hRang
  have hvu : R (i + k) ≠ R i := (hR.edge i).1.symm
  have hvw : R (i + k) ≠ R (i + k + k) := (hR.edge (i + k)).1
  by_cases hv : ∃ c, S c = R (i + k)
  · obtain ⟨c, hc⟩ := hv
    rw [opCnt_eq_B hS.1 hvu c, opCnt_eq_A hS.1 _ _ c] at h1
    rw [opCnt_eq_A hS.1 _ _ c, opCnt_eq_B hS.1 hvw c] at h2
    have hm := pos_vertex hS.1 hS.2.1 c
    rw [hc] at hm
    have h0 : (fun j => lift (R (i + k)) (S (j + c))) 0 = 0 := by simp [hc, lift_self]
    have hSang := hS.isAngle hT c
    rw [hc] at hSang
    rcases IsAngle.disj hRang hSang with ⟨e1, -⟩ | h | h
    · left
      exact ⟨i + k, c, hc.symm, e1⟩
    · exfalso
      rw [Nat.add_comm c k] at h
      exact absurd h1 (not_lt.2 (in_le hk hm h0 h).le)
    · exfalso
      rw [show c + k + 1 = k + 1 + c by omega] at h
      exact absurd h2 (not_lt.2 (in_ge hk hm h0 h).le)
  · push_neg at hv
    obtain ⟨b, hg⟩ := exists_inGap hk hS.1 hS.2.1 hv
    obtain ⟨hm, h0, hb⟩ := pos_gap hk hS.1 hS.2.1 hg (c := b + k + 1) rfl
    rw [opCnt_eq_B hS.1 hvu (b + k + 1), opCnt_eq_A hS.1 _ _ (b + k + 1)] at h1
    rw [opCnt_eq_A hS.1 _ _ (b + k + 1), opCnt_eq_B hS.1 hvw (b + k + 1)] at h2
    right
    refine ⟨i + k, b, ?_, hg⟩
    show lift (R (i + k)) (R (i + k + k)) < lift (R (i + k)) (S b) ∧
      lift (R (i + k)) (S b) < lift (R (i + k)) (R (i + k + k + 1))
    rw [hu, ← hb]
    constructor
    · by_contra hc
      push_neg at hc
      exact absurd h2 (not_lt.2 (out_ge hk hm h0 hc))
    · by_contra hc
      push_neg at hc
      exact absurd h1 (not_lt.2 (out_le hk hm h0 hc))

/-- **Existence of common bisectors** ([PS, Theorem 3.5]): two stars of a `(k+1)`-crossing-free
set either share an angle (and are then equal, `IsStar.eq_of_eq`) or have a common bisector. -/
theorem exists_bisector (hT : NoCrossing k T) (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)}
    (hR : IsStar k T R) (hS : IsStar k T S) :
    (∃ i j, R i = S j ∧ R (i + k) = S (j + k)) ∨ ∃ a b, InGap k R a (S b) ∧ InGap k S b (R a) := by
  obtain ⟨i, h1, h2⟩ := exists_pos_pos (k := k)
    (P := fun i => opCnt k S (R i) (R (i + k)) < opCnt k S (R (i + k)) (R i))
    (fun i => by
      simp only [show i + (2 * k + 1) + k = i + k + (2 * k + 1) by omega, hR.1 i, hR.1 (i + k)])
    (fun i h => pos_next hT hk hR hS i h)
  exact bisector_of_pos hT hk hR hS i h1 h2

end ZetaLis.KStar
