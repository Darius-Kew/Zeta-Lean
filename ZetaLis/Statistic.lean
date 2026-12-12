import ZetaLis.Basic

/-!
# The statistic `ζ` and ballot families (Section 2)

Definitions from Section 2 of the write-up:

* `ZetaLis.windowSeq t w`: the sequence `W_t(w)` of window values of the cells of `w` that do not
  wrap around the cut `t`, listed in increasing order of window position;
* `ZetaLis.lis`: the length of a longest strictly increasing subsequence of a list;
* `ZetaLis.zeta w = max_t LIS(W_t(w))`;
* `ZetaLis.IsBallotAt`, `ZetaLis.IsBallot`: ballot families;
* `ZetaLis.rot`, the rotation `rot(w) = c⁻¹ w c`, in the 0-based form `rot(w)(i) = w(i+1) - 1`.

The main statement is the characterisation (2.1) of `ζ` by ballot families,
`ZetaLis.le_zeta_iff`.

## Ballot families

The write-up describes a ballot family of size `k` at cut `t` as a set
`{(t + p_j, t + q_j)}` with `p_1 < ⋯ < p_k`, `q_1 < ⋯ < q_k` and `q_j ≥ p_j`. We use the
equivalent unindexed form: every cell is non-wrapping (`p ≤ q`), and for any two cells the order
of their window positions agrees with the order of their window values. This second condition
forces distinct positions and distinct values (`IsBallotAt.injOn_fst`, `IsBallotAt.injOn_snd`).
-/

namespace ZetaLis

open Finset

variable {n : ℕ}

/-! ### Ballot families -/

/-- `B` is a *ballot family at cut `t`* (Section 2): in window coordinates at `t`, every cell
`(p, q)` of `B` satisfies `p ≤ q`, and the window positions and window values of the cells of `B`
are in the same order. -/
def IsBallotAt (t : Fin n) (B : Finset (Cell n)) : Prop :=
  (∀ c ∈ B, win t c.1 ≤ win t c.2) ∧
    ∀ c ∈ B, ∀ c' ∈ B, (win t c.1 < win t c'.1 ↔ win t c.2 < win t c'.2)

/-- `B` is a *ballot family* if it is a ballot family at some cut (Section 2). -/
def IsBallot (B : Finset (Cell n)) : Prop := ∃ t, IsBallotAt t B

lemma IsBallotAt.subset {t : Fin n} {B B' : Finset (Cell n)} (h : IsBallotAt t B)
    (hB : B' ⊆ B) : IsBallotAt t B' :=
  ⟨fun c hc => h.1 c (hB hc), fun c hc c' hc' => h.2 c (hB hc) c' (hB hc')⟩

/-- Any subset of a ballot family is a ballot family (Section 2). -/
lemma IsBallot.subset {B B' : Finset (Cell n)} (h : IsBallot B) (hB : B' ⊆ B) : IsBallot B' :=
  let ⟨t, ht⟩ := h
  ⟨t, ht.subset hB⟩

/-- The cells of a ballot family have distinct positions. -/
lemma IsBallotAt.injOn_fst {t : Fin n} {B : Finset (Cell n)} (h : IsBallotAt t B) :
    Set.InjOn Prod.fst (B : Set (Cell n)) := by
  intro c hc c' hc' hcc'
  have h1 := h.2 c hc c' hc'
  have h2 := h.2 c' hc' c hc
  simp only [hcc', lt_irrefl, false_iff, not_lt] at h1 h2
  exact Prod.ext hcc' (win_injective t (le_antisymm h2 h1))

/-- The cells of a ballot family have distinct values. -/
lemma IsBallotAt.injOn_snd {t : Fin n} {B : Finset (Cell n)} (h : IsBallotAt t B) :
    Set.InjOn Prod.snd (B : Set (Cell n)) := by
  intro c hc c' hc' hcc'
  have h1 := h.2 c hc c' hc'
  have h2 := h.2 c' hc' c hc
  simp only [hcc', lt_irrefl, iff_false, not_lt] at h1 h2
  exact Prod.ext (win_injective t (le_antisymm h2 h1)) hcc'

/-! ### Permutations, windows and `ζ` -/

/-- The cells `supp(w) = {(i, w(i))}` of a permutation (Section 2). -/
def supp (w : Equiv.Perm (Fin n)) : Finset (Cell n) :=
  univ.image fun i => (i, w i)

lemma mem_supp {w : Equiv.Perm (Fin n)} {c : Cell n} : c ∈ supp w ↔ w c.1 = c.2 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := mem_image.1 h
    rfl
  · intro h
    exact mem_image.2 ⟨c.1, mem_univ _, by rw [h]⟩

/-- The window sequence `W_t(w)` (Section 2): for the window positions `p = 0, …, n-1` at the cut
`t` (that is, the positions `i = t + p`), keep the window value `q = (w(i) - t) mod n` when the
cell `(i, w(i))` is non-wrapping, i.e. when `q ≥ p`. -/
def windowSeq (t : Fin n) (w : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).filterMap fun p =>
    if p.val ≤ win t (w (t + p)) then some (win t (w (t + p))) else none

/-- The length of a longest strictly increasing subsequence of a list. -/
def lis (l : List ℕ) : ℕ :=
  ((l.sublists.filter fun s => s.Pairwise (· < ·)).map List.length).foldr max 0

/-- `ζ_t(w) = LIS(W_t(w))` (Section 2). -/
def zetaAt (t : Fin n) (w : Equiv.Perm (Fin n)) : ℕ := lis (windowSeq t w)

/-- The statistic `ζ(w) = max_t ζ_t(w)` (Section 2). -/
def zeta (w : Equiv.Perm (Fin n)) : ℕ := univ.sup fun t => zetaAt t w

/-- The classical statistic `LIS(w)`: the longest increasing subsequence of the one-line notation
`w(0) w(1) ⋯ w(n-1)`. -/
def lisPerm (w : Equiv.Perm (Fin n)) : ℕ := lis ((List.finRange n).map fun i => (w i).val)

/-! ### Rotation -/

/-- The rotation `rot(w) = c⁻¹ w c` with `c = (0 1 ⋯ n-1)`, i.e. `rot(w)(i) = w(i+1) - 1`
(Sections 1 and 2). -/
def rot [NeZero n] (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (Equiv.addRight 1).trans (w.trans (Equiv.subRight 1))

@[simp]
lemma rot_apply [NeZero n] (w : Equiv.Perm (Fin n)) (i : Fin n) : rot w i = w (i + 1) - 1 :=
  rfl

/-! ### The characterisation (2.1) -/

section ZetaBallot

/-- `k ≤ max L` (with `max [] = 0`). -/
lemma le_foldr_max_iff (k : ℕ) (L : List ℕ) : k ≤ L.foldr max 0 ↔ k = 0 ∨ ∃ x ∈ L, k ≤ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, le_max_iff, ih]
    constructor
    · rintro (h | h | ⟨x, hx, h⟩)
      · exact Or.inr ⟨a, List.mem_cons.2 (Or.inl rfl), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.1 hx with h' | hx
        · rw [h'] at h
          exact Or.inl h
        · exact Or.inr (Or.inr ⟨x, hx, h⟩)

/-- `LIS(l) ≥ k` if and only if `l` has a strictly increasing sublist of length `k`. -/
lemma le_lis_iff (l : List ℕ) (k : ℕ) :
    k ≤ lis l ↔ ∃ s : List ℕ, s.Sublist l ∧ s.Pairwise (· < ·) ∧ s.length = k := by
  unfold lis
  rw [le_foldr_max_iff]
  constructor
  · rintro (rfl | ⟨x, hx, hk⟩)
    · exact ⟨[], List.nil_sublist _, List.Pairwise.nil, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_filter] at hs
      refine ⟨s.take k, (List.take_sublist _ _).trans (List.mem_sublists.1 hs.1),
        List.Pairwise.sublist (List.take_sublist _ _) (of_decide_eq_true hs.2), ?_⟩
      rw [List.length_take]
      omega
  · rintro ⟨s, hs, hp, rfl⟩
    right
    exact ⟨s.length, List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_sublists.2 hs,
      decide_eq_true hp⟩, rfl⟩, le_rfl⟩

/-- In a pairwise list, two members are equal or related one way or the other. -/
lemma pairwise_mem_cases {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact Or.inl (ha.trans hb.symm)
    · rw [ha]
      exact Or.inr (Or.inl (h.1 _ hb))
    · rw [hb]
      exact Or.inr (Or.inr (h.1 _ ha))
    · exact ih h.2 ha hb

variable [NeZero n] (t : Fin n) (w : Equiv.Perm (Fin n))

/-- The value label `t + q` of window value `q` at the cut `t`. -/
def vq (q : ℕ) : Fin n := t + ⟨q % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The window position of the cell of `w` with window value `q`. -/
def pW (q : ℕ) : ℕ := win t (w.symm (vq t q))

/-- The cell of `w` with window value `q` at the cut `t`. -/
def cellq (q : ℕ) : Cell n := (w.symm (vq t q), vq t q)

lemma win_vq {q : ℕ} (hq : q < n) : win t (vq t q) = q := by
  unfold win vq
  rw [add_sub_cancel_left]
  exact Nat.mod_eq_of_lt hq

lemma vq_win (x : Fin n) : vq t (win t x) = x := by
  unfold vq win
  have : (⟨(x - t).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = x - t :=
    Fin.ext (Nat.mod_eq_of_lt (x - t).isLt)
  rw [this]
  abel

lemma win_add_self (p : Fin n) : win t (t + p) = p.val := by
  unfold win
  rw [add_sub_cancel_left]

lemma mem_windowSeq {q : ℕ} :
    q ∈ windowSeq t w ↔ ∃ p : Fin n, p.val ≤ win t (w (t + p)) ∧ win t (w (t + p)) = q := by
  unfold windowSeq
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, -, hp⟩
    by_cases h : p.val ≤ win t (w (t + p))
    · rw [if_pos h, Option.some_inj] at hp
      exact ⟨p, h, hp⟩
    · rw [if_neg h] at hp
      exact absurd hp (by simp)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, List.mem_finRange p, by rw [if_pos hp]⟩

lemma pW_of_eq {p : Fin n} {q : ℕ} (h : win t (w (t + p)) = q) : pW t w q = p.val := by
  unfold pW
  rw [← h, vq_win, Equiv.symm_apply_apply, win_add_self]

lemma lt_of_mem_windowSeq {q : ℕ} (hq : q ∈ windowSeq t w) : q < n := by
  obtain ⟨p, -, rfl⟩ := (mem_windowSeq t w).1 hq
  exact win_lt t _

lemma pW_le {q : ℕ} (hq : q ∈ windowSeq t w) : pW t w q ≤ q := by
  obtain ⟨p, hp, h⟩ := (mem_windowSeq t w).1 hq
  rw [pW_of_eq t w h, ← h]
  exact hp

/-- The window sequence lists its values in increasing order of window position. -/
lemma windowSeq_pairwise : (windowSeq t w).Pairwise fun a b => pW t w a < pW t w b := by
  unfold windowSeq
  rw [List.pairwise_filterMap]
  refine (List.sortedLT_finRange n).pairwise.imp ?_
  intro p p' hpp' b hb b' hb'
  have e : ∀ {r : Fin n} {c : ℕ},
      (if r.val ≤ win t (w (t + r)) then some (win t (w (t + r))) else none) = some c →
        win t (w (t + r)) = c := by
    intro r c hc
    by_cases h : r.val ≤ win t (w (t + r))
    · rw [if_pos h, Option.some_inj] at hc
      exact hc
    · rw [if_neg h] at hc
      exact absurd hc (by simp)
  rw [pW_of_eq t w (e hb), pW_of_eq t w (e hb')]
  exact hpp'

lemma windowSeq_nodup : (windowSeq t w).Nodup :=
  (windowSeq_pairwise t w).imp fun h => ne_of_apply_ne (pW t w) (ne_of_lt h)

lemma pW_of_mem_supp {c : Cell n} (hc : c ∈ supp w) : pW t w (win t c.2) = win t c.1 := by
  unfold pW
  rw [vq_win, ← mem_supp.1 hc, Equiv.symm_apply_apply]

lemma mem_windowSeq_of_mem_supp {c : Cell n} (hc : c ∈ supp w) (hnw : win t c.1 ≤ win t c.2) :
    win t c.2 ∈ windowSeq t w := by
  have e : t + (c.1 - t) = c.1 := by abel
  refine (mem_windowSeq t w).2 ⟨c.1 - t, ?_, ?_⟩
  · rw [e, mem_supp.1 hc]
    exact hnw
  · rw [e, mem_supp.1 hc]

/-- An increasing sublist of `W_t(w)` gives a ballot family at `t` in `supp(w)` (proof of
(2.1)). -/
lemma ballot_of_sublist {s : List ℕ} (hs : s.Sublist (windowSeq t w))
    (hp : s.Pairwise (· < ·)) :
    ∃ B ⊆ supp w, IsBallotAt t B ∧ B.card = s.length := by
  classical
  have hs' : s.Pairwise fun a b => a < b ∧ pW t w a < pW t w b :=
    hp.and ((windowSeq_pairwise t w).sublist hs)
  have hlt : ∀ q ∈ s, q < n := fun q hq => lt_of_mem_windowSeq t w (hs.subset hq)
  refine ⟨(s.map (cellq t w)).toFinset, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    exact mem_supp.2 (Equiv.apply_symm_apply w _)
  · intro c hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    show pW t w q ≤ win t (vq t q)
    rw [win_vq t (hlt q hq)]
    exact pW_le t w (hs.subset hq)
  · intro c hc c' hc'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc')
    show pW t w a < pW t w b ↔ win t (vq t a) < win t (vq t b)
    rw [win_vq t (hlt a ha), win_vq t (hlt b hb)]
    rcases pairwise_mem_cases hs' ha hb with h | h | h
    · simp [h]
    · exact ⟨fun _ => h.1, fun _ => h.2⟩
    · constructor <;> intro h' <;> omega
  · rw [List.toFinset_card_of_nodup, List.length_map]
    refine List.Nodup.map_on ?_ (hp.imp fun h => ne_of_lt h)
    intro a ha b hb hab
    have := congrArg (fun c : Cell n => win t c.2) hab
    simp only [cellq] at this
    rwa [win_vq t (hlt a ha), win_vq t (hlt b hb)] at this

/-- A ballot family at `t` in `supp(w)` gives an increasing sublist of `W_t(w)` (proof of
(2.1)). -/
lemma sublist_of_ballot {B : Finset (Cell n)} (hB : B ⊆ supp w) (hBt : IsBallotAt t B) :
    ∃ s : List ℕ, s.Sublist (windowSeq t w) ∧ s.Pairwise (· < ·) ∧ s.length = B.card := by
  classical
  refine ⟨(windowSeq t w).filter (· ∈ B.image fun c => win t c.2), List.filter_sublist, ?_, ?_⟩
  · refine ((windowSeq_pairwise t w).sublist List.filter_sublist).imp_of_mem ?_
    intro a b ha hb hab
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (of_decide_eq_true (List.mem_filter.1 ha).2)
    obtain ⟨c', hc', rfl⟩ := mem_image.1 (of_decide_eq_true (List.mem_filter.1 hb).2)
    rw [pW_of_mem_supp t w (hB hc), pW_of_mem_supp t w (hB hc')] at hab
    exact (hBt.2 c hc c' hc').1 hab
  · have hnd := (windowSeq_nodup t w).filter (fun x => decide (x ∈ B.image fun c => win t c.2))
    rw [← List.toFinset_card_of_nodup hnd]
    have : ((windowSeq t w).filter (· ∈ B.image fun c => win t c.2)).toFinset =
        B.image fun c => win t c.2 := by
      ext q
      rw [List.mem_toFinset, List.mem_filter]
      constructor
      · rintro ⟨-, h⟩
        exact of_decide_eq_true h
      · intro hq
        refine ⟨?_, decide_eq_true hq⟩
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hq
        exact mem_windowSeq_of_mem_supp t w (hB hc) (hBt.1 c hc)
    rw [this, card_image_of_injOn]
    intro c hc c' hc' h
    exact hBt.injOn_snd hc hc' (win_injective t h)

end ZetaBallot

/-- **(2.1)**: `ζ(w) ≥ k` if and only if `supp(w)` contains a ballot family of size `k`. -/
theorem le_zeta_iff [NeZero n] (w : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ zeta w ↔ ∃ B ⊆ supp w, IsBallot B ∧ B.card = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_le, true_iff]
    exact ⟨∅, empty_subset _, ⟨0, by simp [IsBallotAt]⟩, card_empty⟩
  unfold zeta
  rw [Finset.le_sup_iff (by simpa using hk)]
  simp only [mem_univ, true_and, zetaAt, le_lis_iff]
  constructor
  · rintro ⟨t, s, hs, hp, hlen⟩
    obtain ⟨B, hB, hBt, hcard⟩ := ballot_of_sublist t w hs hp
    exact ⟨B, hB, ⟨t, hBt⟩, hcard.trans hlen⟩
  · rintro ⟨B, hB, ⟨t, hBt⟩, rfl⟩
    exact ⟨t, sublist_of_ballot t w hB hBt⟩

end ZetaLis
