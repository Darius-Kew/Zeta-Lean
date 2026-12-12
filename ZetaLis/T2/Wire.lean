import ZetaLis.T2.TypeA

/-!
# Symmetric wiring diagrams of type-`B` words (towards (T2), step (C))

Words in the letters `d < M` act on the positions `Fin (2M)` by `tau M d`: the middle swap
`(M - 1, M)` for `d = 0`, two mirror swaps for `d ≥ 1`. The state after `t` letters is `prodB M a t`
(position `↦` wire). A word of length `L` is reduced (`IsRedB`) if its product has as many inverted
pairs of wires as the word has swaps; then every swap crosses a new pair, and the inverted pairs
are exactly the crossed pairs.

The reflection of column `t` is `reflB M a t = P_t · tau M (a t) · P_t⁻¹`: it exchanges the labels
of the wires crossed in column `t`, and `P_{t+1} = reflB M a t * P_t`.
-/

namespace ZetaLis.KStar

open Finset
open scoped symmDiff

/-! ### Pairs crossed by a permutation of labels -/

/-- The sorted pair `{x, y}`. -/
def sortPair {m : ℕ} (x y : Fin m) : Fin m × Fin m := if x < y then (x, y) else (y, x)

/-- The pairs `x < y` exchanged by `r`. -/
def cp {m : ℕ} (r : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ r p.1 = p.2

lemma mem_cp {m : ℕ} {r : Equiv.Perm (Fin m)} {p : Fin m × Fin m} :
    p ∈ cp r ↔ p.1 < p.2 ∧ r p.1 = p.2 := by
  unfold cp
  simp

lemma cp_swap {m : ℕ} {x y : Fin m} (h : x ≠ y) : cp (Equiv.swap x y) = {sortPair x y} := by
  have h' : x.val ≠ y.val := fun e => h (Fin.ext e)
  ext ⟨a, b⟩
  rw [mem_cp, mem_singleton, sortPair]
  simp only [Fin.lt_def, Prod.mk.injEq, Fin.ext_iff]
  rw [swap_val]
  split_ifs <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega

lemma cp_swap_mul_swap {m : ℕ} {x y z w : Fin m} (hxy : x ≠ y) (hzw : z ≠ w) (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    cp (Equiv.swap x y * Equiv.swap z w) = {sortPair x y, sortPair z w} := by
  have h1 : x.val ≠ y.val := fun e => hxy (Fin.ext e)
  have h2 : z.val ≠ w.val := fun e => hzw (Fin.ext e)
  have h3 : x.val ≠ z.val := fun e => hxz (Fin.ext e)
  have h4 : x.val ≠ w.val := fun e => hxw (Fin.ext e)
  have h5 : y.val ≠ z.val := fun e => hyz (Fin.ext e)
  have h6 : y.val ≠ w.val := fun e => hyw (Fin.ext e)
  ext ⟨a, b⟩
  rw [mem_cp, mem_insert, mem_singleton, sortPair, sortPair]
  simp only [Fin.lt_def, Prod.mk.injEq, Fin.ext_iff, Equiv.Perm.mul_apply]
  rw [swap_val, swap_val]
  split_ifs <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega

lemma sortPair_ne {m : ℕ} {x y z w : Fin m} (h : x ≠ z ∧ x ≠ w) : sortPair x y ≠ sortPair z w := by
  unfold sortPair
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> intro e <;> tauto

/-! ### Toggling inversions -/

lemma invs_mul_swap_symmDiff {m q : ℕ} (hq : q + 1 < m) (π : Equiv.Perm (Fin m)) :
    invs (π * Equiv.swap ⟨q, by omega⟩ ⟨q + 1, hq⟩) =
      invs π ∆ {sortPair (π ⟨q, by omega⟩) (π ⟨q + 1, hq⟩)} := by
  set s := Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨q + 1, hq⟩
  have hne : π ⟨q, by omega⟩ ≠ π ⟨q + 1, hq⟩ :=
    fun e => absurd (congrArg Fin.val (π.injective e)) (by simp)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨e, hn⟩ := invs_mul_swap hq π h
    rw [e, sortPair, if_pos h]
    ext x
    rw [mem_insert, mem_symmDiff, mem_singleton]
    constructor
    · rintro (rfl | hx)
      · exact Or.inr ⟨rfl, hn⟩
      · exact Or.inl ⟨hx, fun e => hn (e ▸ hx)⟩
    · rintro (⟨hx, -⟩ | ⟨rfl, -⟩)
      · exact Or.inr hx
      · exact Or.inl rfl
  · set π' := π * s
    have hσ : π' * s = π := by
      show π * s * s = π
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have h' : π' ⟨q, by omega⟩ < π' ⟨q + 1, hq⟩ := by
      show π (s ⟨q, by omega⟩) < π (s ⟨q + 1, hq⟩)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact h
    obtain ⟨e, hn⟩ := invs_mul_swap hq π' h'
    rw [hσ] at e
    have h1 : π' ⟨q, by omega⟩ = π ⟨q + 1, hq⟩ := by
      show π (s _) = _
      rw [Equiv.swap_apply_left]
    have h2 : π' ⟨q + 1, hq⟩ = π ⟨q, by omega⟩ := by
      show π (s _) = _
      rw [Equiv.swap_apply_right]
    rw [h1, h2] at e hn
    rw [sortPair, if_neg (not_lt.2 h.le)]
    show invs π' = _
    rw [e]
    ext x
    rw [mem_symmDiff, mem_singleton, mem_insert]
    constructor
    · intro hx
      exact Or.inl ⟨Or.inr hx, fun e' => hn (e' ▸ hx)⟩
    · rintro (⟨hx | hx, hne'⟩ | ⟨rfl, hx⟩)
      · exact absurd hx hne'
      · exact hx
      · exact absurd (Or.inl rfl) hx

lemma sortPair_comm {m : ℕ} {x y : Fin m} (h : x ≠ y) : sortPair x y = sortPair y x := by
  have h' : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold sortPair
  simp only [Fin.lt_def]
  split_ifs <;> simp only [Prod.mk.injEq, Fin.ext_iff] <;> omega

lemma swap_fin_congr {m q r : ℕ} (h : q + 1 = r) (hr : r < m) :
    Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨r, hr⟩ = Equiv.swap ⟨q, by omega⟩ ⟨q + 1, by omega⟩ := by
  subst h
  rfl

/-! ### Words and their states -/

/-- The state after the first `t` letters of `a`. -/
def prodB (M : ℕ) (a : ℕ → ℕ) (t : ℕ) : Equiv.Perm (Fin (2 * M)) :=
  ((List.range t).map fun u => tau M (a u)).prod

lemma prodB_zero (M : ℕ) (a : ℕ → ℕ) : prodB M a 0 = 1 := by
  simp [prodB]

lemma prodB_succ (M : ℕ) (a : ℕ → ℕ) (t : ℕ) : prodB M a (t + 1) = prodB M a t * tau M (a t) := by
  unfold prodB
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

lemma prodB_congr {M : ℕ} {a b : ℕ → ℕ} {t : ℕ} (h : ∀ u, u < t → a u = b u) :
    prodB M a t = prodB M b t := by
  unfold prodB
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [h u (List.mem_range.1 hu)]

/-- The reflection of column `t`: it exchanges the labels of the wires crossed there. -/
def reflB (M : ℕ) (a : ℕ → ℕ) (t : ℕ) : Equiv.Perm (Fin (2 * M)) :=
  prodB M a t * tau M (a t) * (prodB M a t)⁻¹

lemma prodB_succ' (M : ℕ) (a : ℕ → ℕ) (t : ℕ) :
    prodB M a (t + 1) = reflB M a t * prodB M a t := by
  rw [prodB_succ, reflB, inv_mul_cancel_right]

/-- The number of swaps of a letter. -/
def nsw (d : ℕ) : ℕ := if d = 0 then 1 else 2

/-- The number of swaps of the first `t` letters. -/
def swB (a : ℕ → ℕ) (t : ℕ) : ℕ := ∑ u ∈ range t, nsw (a u)

lemma swB_succ (a : ℕ → ℕ) (t : ℕ) : swB a (t + 1) = swB a t + nsw (a t) := by
  unfold swB
  rw [sum_range_succ]

/-- The two (or one) pairs of positions swapped by the letter `d`. -/
lemma tau_zero_eq {M : ℕ} (hM : 0 < M) :
    tau M 0 = Equiv.swap (⟨M - 1, by omega⟩ : Fin (2 * M)) ⟨M - 1 + 1, by omega⟩ := by
  unfold tau
  rw [dif_pos ⟨rfl, hM⟩]
  exact swap_fin_congr (by omega) _

lemma tau_pos_eq {M d : ℕ} (hd : 0 < d) (hdM : d < M) :
    tau M d = Equiv.swap (⟨M - 1 + d, by omega⟩ : Fin (2 * M)) ⟨M - 1 + d + 1, by omega⟩ *
      Equiv.swap ⟨M - 1 - d, by omega⟩ ⟨M - 1 - d + 1, by omega⟩ := by
  unfold tau
  rw [dif_neg (by omega), dif_pos ⟨hd, hdM⟩, swap_fin_congr (q := M - 1 + d) (by omega),
    Equiv.swap_comm (⟨M - d, _⟩ : Fin (2 * M)), swap_fin_congr (q := M - 1 - d) (by omega)]

/-- **Toggling.** A letter toggles exactly the pairs exchanged by its reflection. -/
lemma invs_mul_tau {M d : ℕ} (hdM : d < M) (π : Equiv.Perm (Fin (2 * M))) :
    invs (π * tau M d) = invs π ∆ cp (π * tau M d * π⁻¹) ∧
      (cp (π * tau M d * π⁻¹)).card = nsw d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [tau_zero_eq (by omega), ← Equiv.swap_apply_apply, invs_mul_swap_symmDiff,
      cp_swap (fun e => absurd (congrArg Fin.val (π.injective e)) (by simp)), card_singleton]
    exact ⟨rfl, rfl⟩
  · rw [tau_pos_eq hd hdM]
    set s1 := Equiv.swap (⟨M - 1 + d, by omega⟩ : Fin (2 * M)) ⟨M - 1 + d + 1, by omega⟩
    set s2 := Equiv.swap (⟨M - 1 - d, by omega⟩ : Fin (2 * M)) ⟨M - 1 - d + 1, by omega⟩
    have hconj : π * (s1 * s2) * π⁻¹ = (π * s1 * π⁻¹) * (π * s2 * π⁻¹) := by group
    have e1 : (π * s1) ⟨M - 1 - d, by omega⟩ = π ⟨M - 1 - d, by omega⟩ := by
      show π (s1 _) = _
      rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
    have e2 : (π * s1) ⟨M - 1 - d + 1, by omega⟩ = π ⟨M - 1 - d + 1, by omega⟩ := by
      show π (s1 _) = _
      rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega
    have hinj : ∀ x y : Fin (2 * M), x.val ≠ y.val → π x ≠ π y :=
      fun x y h e => h (congrArg Fin.val (π.injective e))
    have hcp : cp (π * (s1 * s2) * π⁻¹) =
        {sortPair (π ⟨M - 1 + d, by omega⟩) (π ⟨M - 1 + d + 1, by omega⟩),
          sortPair (π ⟨M - 1 - d, by omega⟩) (π ⟨M - 1 - d + 1, by omega⟩)} := by
      rw [hconj, ← Equiv.swap_apply_apply, ← Equiv.swap_apply_apply]
      exact cp_swap_mul_swap (hinj _ _ (by simp)) (hinj _ _ (by simp)) (hinj _ _ (by simp; omega))
        (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega))
    have hne : sortPair (π ⟨M - 1 + d, by omega⟩) (π ⟨M - 1 + d + 1, by omega⟩) ≠
        sortPair (π ⟨M - 1 - d, by omega⟩) (π ⟨M - 1 - d + 1, by omega⟩) :=
      sortPair_ne ⟨hinj _ _ (by simp; omega), hinj _ _ (by simp; omega)⟩
    refine ⟨?_, by rw [hcp, card_pair hne]; simp [nsw]; omega⟩
    rw [hcp, ← mul_assoc, invs_mul_swap_symmDiff, invs_mul_swap_symmDiff, e1, e2, symmDiff_assoc]
    congr 1
    ext x
    rw [mem_symmDiff, mem_singleton, mem_singleton, mem_insert, mem_singleton]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp [h]
    · rintro (h | h)
      · exact Or.inl ⟨h, fun h' => hne (h.symm.trans h')⟩
      · exact Or.inr ⟨h, fun h' => hne (h'.symm.trans h)⟩

lemma card_symmDiff_le {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card ≤ s.card + t.card :=
  (card_le_card symmDiff_subset_union).trans (card_union_le s t)

lemma disjoint_of_card_symmDiff {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s.card + t.card ≤ (s ∆ t).card) : Disjoint s t := by
  rw [← symmDiff_eq_union_iff]
  apply eq_of_subset_of_card_le symmDiff_subset_union
  exact (card_union_le s t).trans h

/-- One letter: toggling with the pairs of its reflection. -/
lemma invs_prodB_succ {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (ht : a t < M) :
    invs (prodB M a (t + 1)) = invs (prodB M a t) ∆ cp (reflB M a t) ∧
      (cp (reflB M a t)).card = nsw (a t) := by
  rw [prodB_succ]
  exact invs_mul_tau ht _

lemma card_invs_prodB_le {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (ha : ∀ u, u < t → a u < M) :
    (invs (prodB M a t)).card ≤ swB a t := by
  induction t with
  | zero => rw [prodB_zero, invs_one, card_empty]; exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨e, hc⟩ := invs_prodB_succ (ha t (by omega))
    rw [e, swB_succ]
    have := card_symmDiff_le (invs (prodB M a t)) (cp (reflB M a t))
    have := ih (fun u hu => ha u (by omega))
    omega

lemma card_invs_prodB_add {M : ℕ} {a : ℕ → ℕ} {t d : ℕ} (ha : ∀ u, u < t + d → a u < M) :
    (invs (prodB M a (t + d))).card + swB a t ≤ (invs (prodB M a t)).card + swB a (t + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨e, hc⟩ := invs_prodB_succ (M := M) (a := a) (t := t + d) (ha _ (by omega))
    rw [← Nat.add_assoc, e, swB_succ]
    have := card_symmDiff_le (invs (prodB M a (t + d))) (cp (reflB M a (t + d)))
    have := ih (fun u hu => ha u (by omega))
    omega

/-! ### Reduced words -/

/-- A reduced word of length `L`: letters `< M`, and as many inverted pairs as swaps. -/
structure IsRedB (M : ℕ) (a : ℕ → ℕ) (L : ℕ) : Prop where
  lt : ∀ u, u < L → a u < M
  card : (invs (prodB M a L)).card = swB a L

namespace IsRedB

variable {M : ℕ} {a : ℕ → ℕ} {L : ℕ} (h : IsRedB M a L)
include h

lemma card_prefix {t : ℕ} (ht : t ≤ L) : (invs (prodB M a t)).card = swB a t := by
  have h1 := card_invs_prodB_le (M := M) (a := a) (t := t) (fun u hu => h.lt u (by omega))
  have h2 := card_invs_prodB_add (M := M) (a := a) (t := t) (d := L - t)
    (fun u hu => h.lt u (by omega))
  rw [Nat.add_sub_cancel' ht, h.card] at h2
  omega

lemma disjoint_step {t : ℕ} (ht : t < L) :
    Disjoint (invs (prodB M a t)) (cp (reflB M a t)) := by
  obtain ⟨e, hc⟩ := invs_prodB_succ (h.lt t ht)
  have h1 := h.card_prefix ht.le
  have h2 := h.card_prefix (t := t + 1) ht
  rw [e, swB_succ] at h2
  apply disjoint_of_card_symmDiff
  omega

lemma invs_succ {t : ℕ} (ht : t < L) :
    invs (prodB M a (t + 1)) = invs (prodB M a t) ∪ cp (reflB M a t) := by
  rw [(invs_prodB_succ (h.lt t ht)).1, symmDiff_eq_union (h.disjoint_step ht)]

/-- In a reduced word, the inverted pairs after `t` letters are the pairs crossed before `t`. -/
lemma mem_invs {t : ℕ} (ht : t ≤ L) {x : Fin (2 * M) × Fin (2 * M)} :
    x ∈ invs (prodB M a t) ↔ ∃ u, u < t ∧ x ∈ cp (reflB M a u) := by
  induction t with
  | zero => rw [prodB_zero, invs_one]; simp
  | succ t ih =>
    rw [h.invs_succ (by omega), mem_union, ih (by omega)]
    constructor
    · rintro (⟨u, hu, hx⟩ | hx)
      · exact ⟨u, by omega, hx⟩
      · exact ⟨t, by omega, hx⟩
    · rintro ⟨u, hu, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · exact Or.inl ⟨u, hu, hx⟩
      · exact Or.inr hx

lemma invs_mono {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ L) :
    invs (prodB M a t) ⊆ invs (prodB M a t') := by
  intro x hx
  obtain ⟨u, hu, hxu⟩ := (h.mem_invs (by omega)).1 hx
  exact (h.mem_invs ht').2 ⟨u, by omega, hxu⟩

/-- In a reduced word, a pair is crossed in at most one column. -/
lemma col_unique {t t' : ℕ} (ht : t < L) (ht' : t' < L) {x : Fin (2 * M) × Fin (2 * M)}
    (hx : x ∈ cp (reflB M a t)) (hx' : x ∈ cp (reflB M a t')) : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : x ∈ invs (prodB M a t') := (h.mem_invs ht'.le).2 ⟨t, hlt, hx⟩
    exact disjoint_left.1 (h.disjoint_step ht') this hx'
  · have : x ∈ invs (prodB M a t) := (h.mem_invs ht.le).2 ⟨t', hlt, hx'⟩
    exact disjoint_left.1 (h.disjoint_step ht) this hx

end IsRedB

/-! ### Relabelling by a transposition -/

lemma symm_swap_mul_apply {m : ℕ} (X : Equiv.Perm (Fin m)) (α β z : Fin m) :
    (Equiv.swap α β * X).symm z = X.symm (Equiv.swap α β z) := by
  rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- The relabelling map used to compare inversion sets. -/
def relabelPair {m : ℕ} (α β : Fin m) (p : Fin m × Fin m) : Fin m × Fin m :=
  if Equiv.swap α β p.1 < Equiv.swap α β p.2 then (Equiv.swap α β p.1, Equiv.swap α β p.2) else p

lemma relabelPair_injOn {m : ℕ} (α β : Fin m) :
    Set.InjOn (relabelPair α β) {p | p.1 < p.2} := by
  intro p hp p' hp' e
  simp only [Set.mem_setOf_eq] at hp hp'
  unfold relabelPair at e
  split_ifs at e with h1 h2 h2
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext ((Equiv.swap α β).injective e.1) ((Equiv.swap α β).injective e.2)
  · exfalso
    apply h2
    rw [← e]
    simp only [Equiv.swap_apply_self]
    exact hp
  · exfalso
    apply h1
    rw [e]
    simp only [Equiv.swap_apply_self]
    exact hp'
  · exact e

lemma unordered_case {m : ℕ} (X : Equiv.Perm (Fin m)) {α β : Fin m} (hab : α < β)
    (hX : X.symm α < X.symm β) {p : Fin m × Fin m} (hp1 : p.1 < p.2)
    (hp2 : X.symm p.2 < X.symm p.1) (h : Equiv.swap α β p.2 ≤ Equiv.swap α β p.1) :
    X.symm (Equiv.swap α β p.2) < X.symm (Equiv.swap α β p.1) := by
  obtain ⟨x, y⟩ := p
  simp only at hp1 hp2 h ⊢
  have hne : α ≠ β := ne_of_lt hab
  by_cases hx : x = α
  · subst hx
    rw [Equiv.swap_apply_left] at h ⊢
    by_cases hy : y = β
    · subst hy
      exact absurd hp2 (not_lt.2 hX.le)
    · have hy' : y ≠ x := ne_of_gt hp1
      rw [Equiv.swap_apply_of_ne_of_ne hy' hy] at h ⊢
      exact hp2.trans hX
  · by_cases hx' : x = β
    · subst hx'
      have hy1 : y ≠ α := fun e => by subst e; exact absurd (hp1.trans hab) (lt_irrefl _)
      have hy2 : y ≠ x := ne_of_gt hp1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2] at h
      exact absurd (hab.trans hp1) (not_lt.2 h)
    · rw [Equiv.swap_apply_of_ne_of_ne hx hx'] at h ⊢
      by_cases hy : y = α
      · subst hy
        rw [Equiv.swap_apply_left] at h
        exact absurd ((hp1.trans hab)) (not_lt.2 h)
      · by_cases hy' : y = β
        · subst hy'
          rw [Equiv.swap_apply_right] at h ⊢
          exact hX.trans hp2
        · rw [Equiv.swap_apply_of_ne_of_ne hy hy'] at h
          exact absurd hp1 (not_lt.2 h)

/-- **Relabelling by a non-inverted pair creates inversions.** -/
lemma card_invs_lt_swap_mul {m : ℕ} (X : Equiv.Perm (Fin m)) {α β : Fin m} (hab : α < β)
    (hX : X.symm α < X.symm β) : (invs X).card < (invs (Equiv.swap α β * X)).card := by
  set Y := Equiv.swap α β * X
  have hY : ∀ z, Y.symm z = X.symm (Equiv.swap α β z) := symm_swap_mul_apply X α β
  have hab' : α.val < β.val := hab
  have hmem : (α, β) ∈ invs Y := by
    rw [mem_invs, hY, hY, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨hab, hX⟩
  have hsub : ((invs X).card) ≤ ((invs Y).erase (α, β)).card := by
    refine card_le_card_of_injOn (relabelPair α β) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_invs] at hp
      rw [mem_coe, mem_erase, mem_invs, hY, hY]
      obtain ⟨hp1, hp2⟩ := hp
      unfold relabelPair
      split_ifs with h
      · simp only [Equiv.swap_apply_self, ne_eq, Prod.mk.injEq]
        refine ⟨?_, h, hp2⟩
        rintro ⟨e1, e2⟩
        have := congrArg (Equiv.swap α β) e1
        have := congrArg (Equiv.swap α β) e2
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left, Equiv.swap_apply_right] at *
        subst_vars
        exact absurd hp1 (not_lt.2 hab.le)
      · refine ⟨?_, hp1, ?_⟩
        · rintro rfl
          exact absurd hp2 (not_lt.2 hX.le)
        · exact unordered_case X hab hX hp1 hp2 (not_lt.1 h)
    · exact (relabelPair_injOn α β).mono fun p hp => (mem_invs.1 hp).1
  rw [card_erase_of_mem hmem] at hsub
  have : 0 < (invs Y).card := card_pos.2 ⟨_, hmem⟩
  omega

lemma unordered_case' {m : ℕ} (X : Equiv.Perm (Fin m)) {α β : Fin m} (hab : α < β)
    (hc : ∀ γ, α < γ → γ < β → ¬ (X.symm β < X.symm γ ∧ X.symm γ < X.symm α))
    {p : Fin m × Fin m} (hp1 : p.1 < p.2) (hp2 : X.symm p.2 < X.symm p.1) (hpne : p ≠ (α, β))
    (h : Equiv.swap α β p.2 ≤ Equiv.swap α β p.1) :
    X.symm (Equiv.swap α β p.2) < X.symm (Equiv.swap α β p.1) := by
  obtain ⟨x, y⟩ := p
  simp only at hp1 hp2 h ⊢
  have hne : α ≠ β := ne_of_lt hab
  have hinj : ∀ u v : Fin m, u ≠ v → X.symm u ≠ X.symm v :=
    fun u v huv e => huv (X.symm.injective e)
  by_cases hx : x = α
  · subst hx
    rw [Equiv.swap_apply_left] at h ⊢
    by_cases hy : y = β
    · subst hy
      exact absurd rfl hpne
    · have hy' : y ≠ x := ne_of_gt hp1
      rw [Equiv.swap_apply_of_ne_of_ne hy' hy] at h ⊢
      have hyb : y < β := lt_of_le_of_ne h hy
      have := hc y hp1 hyb
      have hnb : ¬ X.symm β < X.symm y := fun h' => this ⟨h', hp2⟩
      exact lt_of_le_of_ne (not_lt.1 hnb) (hinj _ _ hy)
  · by_cases hx' : x = β
    · subst hx'
      have hy1 : y ≠ α := fun e => by subst e; exact absurd (hp1.trans hab) (lt_irrefl _)
      have hy2 : y ≠ x := ne_of_gt hp1
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2] at h
      exact absurd (hab.trans hp1) (not_lt.2 h)
    · rw [Equiv.swap_apply_of_ne_of_ne hx hx'] at h ⊢
      by_cases hy : y = α
      · subst hy
        rw [Equiv.swap_apply_left] at h
        exact absurd ((hp1.trans hab)) (not_lt.2 h)
      · by_cases hy' : y = β
        · subst hy'
          rw [Equiv.swap_apply_right] at h ⊢
          have hax : α < x := lt_of_le_of_ne h (Ne.symm hx)
          have := hc x hax hp1
          rcases lt_or_gt_of_ne (hinj α x (Ne.symm hx)) with h' | h'
          · exact h'
          · exact absurd ⟨hp2, h'⟩ this
        · rw [Equiv.swap_apply_of_ne_of_ne hy hy'] at h
          exact absurd hp1 (not_lt.2 h)

/-- **Relabelling by an inverted pair with nothing in between removes exactly one inversion.** -/
lemma card_invs_swap_mul_add_one {m : ℕ} (X : Equiv.Perm (Fin m)) {α β : Fin m} (hab : α < β)
    (hX : X.symm β < X.symm α)
    (hc : ∀ γ, α < γ → γ < β → ¬ (X.symm β < X.symm γ ∧ X.symm γ < X.symm α)) :
    (invs (Equiv.swap α β * X)).card + 1 = (invs X).card := by
  set Y := Equiv.swap α β * X
  have hY : ∀ z, Y.symm z = X.symm (Equiv.swap α β z) := symm_swap_mul_apply X α β
  have hXY : Equiv.swap α β * Y = X := by
    show Equiv.swap α β * (Equiv.swap α β * X) = X
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have h1 : (invs Y).card < (invs X).card := by
    have hY' : Y.symm α < Y.symm β := by
      rw [hY, hY, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hX
    have := card_invs_lt_swap_mul Y hab hY'
    rwa [hXY] at this
  have hmem : (α, β) ∈ invs X := mem_invs.2 ⟨hab, hX⟩
  have h2 : ((invs X).erase (α, β)).card ≤ (invs Y).card := by
    refine card_le_card_of_injOn (relabelPair α β) ?_ ?_
    · intro p hp
      rw [mem_coe, mem_erase, mem_invs] at hp
      rw [mem_coe, mem_invs, hY, hY]
      obtain ⟨hpne, hp1, hp2⟩ := hp
      unfold relabelPair
      split_ifs with h
      · simp only [Equiv.swap_apply_self]
        exact ⟨h, hp2⟩
      · exact ⟨hp1, unordered_case' X hab hc hp1 hp2 hpne (not_lt.1 h)⟩
    · exact (relabelPair_injOn α β).mono fun p hp => (mem_invs.1 (mem_of_mem_erase hp)).1
  rw [card_erase_of_mem hmem] at h2
  omega

/-! ### Mirror symmetry -/

lemma tau_rev (M d : ℕ) (q : Fin (2 * M)) : tau M d (Fin.rev q) = Fin.rev (tau M d q) := by
  apply Fin.ext
  rw [Fin.val_rev]
  have hq := q.isLt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · omega
    · rw [tau_zero_val hM, tau_zero_val hM, Fin.val_rev]
      split_ifs <;> omega
  · by_cases hdM : d < M
    · rw [tau_val hd hdM, tau_val hd hdM, Fin.val_rev]
      split_ifs <;> omega
    · have : tau M d = 1 := by
        unfold tau
        rw [dif_neg (by omega), dif_neg (by omega)]
      rw [this]
      simp

lemma prodB_rev (M : ℕ) (a : ℕ → ℕ) (t : ℕ) (q : Fin (2 * M)) :
    prodB M a t (Fin.rev q) = Fin.rev (prodB M a t q) := by
  induction t generalizing q with
  | zero => simp [prodB_zero]
  | succ t ih =>
    rw [prodB_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, tau_rev, ih]

lemma prodB_symm_rev (M : ℕ) (a : ℕ → ℕ) (t : ℕ) (q : Fin (2 * M)) :
    (prodB M a t).symm (Fin.rev q) = Fin.rev ((prodB M a t).symm q) := by
  apply (prodB M a t).injective
  rw [Equiv.apply_symm_apply, prodB_rev, Equiv.apply_symm_apply]

/-- A permutation commuting with the mirror. -/
def IsSymm {m : ℕ} (X : Equiv.Perm (Fin m)) : Prop := ∀ q, X (Fin.rev q) = Fin.rev (X q)

lemma IsSymm.symm_rev {m : ℕ} {X : Equiv.Perm (Fin m)} (hX : IsSymm X) (q : Fin m) :
    X.symm (Fin.rev q) = Fin.rev (X.symm q) := by
  apply X.injective
  rw [Equiv.apply_symm_apply, hX, Equiv.apply_symm_apply]

lemma isSymm_prodB (M : ℕ) (a : ℕ → ℕ) (t : ℕ) : IsSymm (prodB M a t) := prodB_rev M a t

/-- The inversions of a symmetric permutation are closed under the mirror. -/
lemma IsSymm.mem_invs_rev {m : ℕ} {X : Equiv.Perm (Fin m)} (hX : IsSymm X)
    {p : Fin m × Fin m} : (Fin.rev p.2, Fin.rev p.1) ∈ invs X ↔ p ∈ invs X := by
  rw [mem_invs, mem_invs, hX.symm_rev, hX.symm_rev]
  simp only [Fin.rev_lt_rev]

/-! ### Deleting a column -/

/-- The word `a` with column `k` deleted. -/
def delB (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := fun u => if u < k then a u else a (u + 1)

lemma delB_of_lt {a : ℕ → ℕ} {k u : ℕ} (h : u < k) : delB a k u = a u := if_pos h

lemma delB_of_ge {a : ℕ → ℕ} {k u : ℕ} (h : k ≤ u) : delB a k u = a (u + 1) := if_neg (by omega)

lemma prodB_delB_of_le {M : ℕ} {a : ℕ → ℕ} {k t : ℕ} (h : t ≤ k) :
    prodB M (delB a k) t = prodB M a t :=
  prodB_congr fun u hu => delB_of_lt (by omega)

/-- **Deletion relabels the rest of the diagram** by the reflection of the deleted column. -/
lemma prodB_delB_succ {M : ℕ} {a : ℕ → ℕ} {k t : ℕ} (h : k ≤ t) :
    prodB M a (t + 1) = reflB M a k * prodB M (delB a k) t := by
  induction t, h using Nat.le_induction with
  | base => rw [prodB_succ', prodB_delB_of_le le_rfl]
  | succ t hkt ih =>
    rw [prodB_succ, ih, prodB_succ, delB_of_ge hkt, mul_assoc]

lemma reflB_delB_of_lt {M : ℕ} {a : ℕ → ℕ} {k t : ℕ} (h : t < k) :
    reflB M (delB a k) t = reflB M a t := by
  unfold reflB
  rw [prodB_delB_of_le h.le, delB_of_lt h]

lemma reflB_delB_of_ge {M : ℕ} {a : ℕ → ℕ} {k t : ℕ} (h : k ≤ t) :
    reflB M a (t + 1) = reflB M a k * reflB M (delB a k) t * (reflB M a k)⁻¹ := by
  show prodB M a (t + 1) * tau M (a (t + 1)) * (prodB M a (t + 1))⁻¹ =
    reflB M a k * (prodB M (delB a k) t * tau M (delB a k t) * (prodB M (delB a k) t)⁻¹) *
      (reflB M a k)⁻¹
  rw [prodB_delB_succ h, delB_of_ge h]
  simp only [mul_inv_rev, mul_assoc]

lemma swB_delB {a : ℕ → ℕ} {k L : ℕ} (h : k ≤ L) :
    swB a (L + 1) = swB (delB a k) L + nsw (a k) := by
  induction L, h using Nat.le_induction with
  | base =>
    rw [swB_succ]
    congr 1
    unfold swB
    exact sum_congr rfl fun u hu => by rw [delB_of_lt (mem_range.1 hu)]
  | succ L hkL ih =>
    rw [swB_succ, ih, swB_succ, delB_of_ge hkL]
    ring

/-- Increase the letter in column `l` by one. -/
def pushB (a : ℕ → ℕ) (l : ℕ) : ℕ → ℕ := Function.update a l (a l + 1)

lemma delB_pushB (a : ℕ → ℕ) (l : ℕ) : delB (pushB a l) l = delB a l := by
  funext u
  unfold delB pushB
  split_ifs with h
  · rw [Function.update_of_ne (by omega)]
  · rw [Function.update_of_ne (by omega)]

lemma pushB_self (a : ℕ → ℕ) (l : ℕ) : pushB a l l = a l + 1 := by
  unfold pushB
  rw [Function.update_self]

lemma pushB_of_ne {a : ℕ → ℕ} {l u : ℕ} (h : u ≠ l) : pushB a l u = a u := by
  unfold pushB
  rw [Function.update_of_ne h]

lemma prodB_pushB_of_le {M : ℕ} {a : ℕ → ℕ} {l t : ℕ} (h : t ≤ l) :
    prodB M (pushB a l) t = prodB M a t :=
  prodB_congr fun u hu => pushB_of_ne (by omega)

/-! ### Reflections as products of swaps -/

lemma reflB_zero {M : ℕ} (hM : 0 < M) {a : ℕ → ℕ} {t : ℕ} (ht : a t = 0) :
    reflB M a t =
      Equiv.swap (prodB M a t ⟨M - 1, by omega⟩) (prodB M a t ⟨M - 1 + 1, by omega⟩) := by
  unfold reflB
  rw [ht, tau_zero_eq hM, Equiv.swap_apply_apply]

lemma reflB_pos {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (hd : 0 < a t) (hdM : a t < M) :
    reflB M a t = Equiv.swap (prodB M a t ⟨M - 1 + a t, by omega⟩)
        (prodB M a t ⟨M - 1 + a t + 1, by omega⟩) *
      Equiv.swap (prodB M a t ⟨M - 1 - a t, by omega⟩)
        (prodB M a t ⟨M - 1 - a t + 1, by omega⟩) := by
  unfold reflB
  rw [tau_pos_eq hd hdM, Equiv.swap_apply_apply, Equiv.swap_apply_apply]
  group

/-- The mirror of the upper swap of a letter `d ≥ 1`. -/
lemma prodB_low {M : ℕ} (a : ℕ → ℕ) (t : ℕ) {d : ℕ} (hd : 0 < d) (hdM : d < M) :
    prodB M a t ⟨M - 1 - d, by omega⟩ = Fin.rev (prodB M a t ⟨M - 1 + d + 1, by omega⟩) ∧
      prodB M a t ⟨M - 1 - d + 1, by omega⟩ = Fin.rev (prodB M a t ⟨M - 1 + d, by omega⟩) := by
  rw [← prodB_rev, ← prodB_rev]
  constructor <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_rev] <;> omega

/-! ### Lam's lemma -/

lemma mem_invs_sortPair {m : ℕ} {X : Equiv.Perm (Fin m)} {x y : Fin m} (hxy : x ≠ y) :
    sortPair x y ∈ invs X ↔ (x < y ↔ X.symm y < X.symm x) := by
  have hne : X.symm x ≠ X.symm y := fun e => hxy (X.symm.injective e)
  unfold sortPair
  split_ifs with h
  · rw [mem_invs]
    simp only [h, true_and, true_iff]
  · rw [mem_invs]
    simp only [h, false_iff, not_lt]
    have h' : y < x := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxy)
    constructor
    · rintro ⟨-, h2⟩
      exact h2.le
    · intro h2
      exact ⟨h', lt_of_le_of_ne h2 hne⟩

lemma mem_invs_congr {m : ℕ} {X X' : Equiv.Perm (Fin m)} {x y : Fin m} (hxy : x ≠ y)
    (hx : X.symm x = X'.symm x) (hy : X.symm y = X'.symm y) :
    sortPair x y ∈ invs X ↔ sortPair x y ∈ invs X' := by
  rw [mem_invs_sortPair hxy, mem_invs_sortPair hxy, hx, hy]

lemma card_lt_swap_of_not_mem {m : ℕ} (X : Equiv.Perm (Fin m)) {x y : Fin m} (hxy : x ≠ y)
    (h : sortPair x y ∉ invs X) : (invs X).card < (invs (Equiv.swap x y * X)).card := by
  have hne : X.symm x ≠ X.symm y := fun e => hxy (X.symm.injective e)
  rw [mem_invs_sortPair hxy] at h
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · have : X.symm x < X.symm y := by
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact h2
      · exact absurd ⟨fun _ => h2, fun _ => h1⟩ h
    exact card_invs_lt_swap_mul X h1 this
  · have : X.symm y < X.symm x := by
      rcases lt_or_gt_of_ne hne with h2 | h2
      · exact absurd ⟨fun h3 => absurd h3 (not_lt.2 h1.le), fun h3 => absurd h3 (not_lt.2 h2.le)⟩ h
      · exact h2
    rw [Equiv.swap_comm]
    exact card_invs_lt_swap_mul X h1 this

lemma IsSymm.mem_invs_sortPair_rev {m : ℕ} {X : Equiv.Perm (Fin m)} (hX : IsSymm X)
    {x y : Fin m} (hxy : x ≠ y) :
    sortPair (Fin.rev y) (Fin.rev x) ∈ invs X ↔ sortPair x y ∈ invs X := by
  have hxy' : Fin.rev y ≠ Fin.rev x := fun e => hxy (Fin.rev_injective e).symm
  rw [mem_invs_sortPair hxy, mem_invs_sortPair hxy', hX.symm_rev, hX.symm_rev, Fin.rev_lt_rev,
    Fin.rev_lt_rev]

lemma isSymm_prodB_delB (M : ℕ) (a : ℕ → ℕ) (k t : ℕ) : IsSymm (prodB M (delB a k) t) :=
  isSymm_prodB M _ t

lemma letters_of_delB {M : ℕ} {w : ℕ → ℕ} {k L : ℕ} (hk : k ≤ L)
    (h : ∀ u, u < L → delB w k u < M) (hkM : w k < M) : ∀ u, u < L + 1 → w u < M := by
  intro u hu
  rcases lt_trichotomy u k with h1 | rfl | h1
  · have := h u (by omega)
    rwa [delB_of_lt h1] at this
  · exact hkM
  · have := h (u - 1) (by omega)
    rwa [delB_of_ge (by omega), Nat.sub_add_cancel (by omega)] at this

/-- **Lam's lemma** (concrete form). If deleting column `k` (a letter `≥ 1`) of `w` leaves a
reduced word `u` but `w` is not reduced, then the two wires crossed by the upper swap of column `k`
are inverted at the end of `u`. -/
theorem mem_invs_of_not_red {M : ℕ} {w : ℕ → ℕ} {k L : ℕ} (hk : k ≤ L)
    (hu : IsRedB M (delB w k) L) (hg : 0 < w k) (hgM : w k < M) (hnot : ¬ IsRedB M w (L + 1)) :
    sortPair (prodB M w k ⟨M - 1 + w k, by omega⟩) (prodB M w k ⟨M - 1 + w k + 1, by omega⟩) ∈
      invs (prodB M (delB w k) L) := by
  by_contra hn
  set X := prodB M (delB w k) L
  set P := prodB M w k
  set g := w k
  have hinj : ∀ q q' : Fin (2 * M), q.val ≠ q'.val → P q ≠ P q' :=
    fun q q' h e => h (congrArg Fin.val (P.injective e))
  set x1 := P ⟨M - 1 + g, by omega⟩
  set x2 := P ⟨M - 1 + g + 1, by omega⟩
  set y1 := P ⟨M - 1 - g, by omega⟩
  set y2 := P ⟨M - 1 - g + 1, by omega⟩
  have hx12 : x1 ≠ x2 := hinj _ _ (by simp)
  have hy12 : y1 ≠ y2 := hinj _ _ (by simp)
  have hxy : x1 ≠ y1 ∧ x1 ≠ y2 ∧ x2 ≠ y1 ∧ x2 ≠ y2 :=
    ⟨hinj _ _ (by simp; omega), hinj _ _ (by simp; omega), hinj _ _ (by simp; omega),
      hinj _ _ (by simp; omega)⟩
  obtain ⟨ey1, ey2⟩ := prodB_low w k hg hgM
  have hXs : IsSymm X := isSymm_prodB M _ L
  have hny : sortPair y1 y2 ∉ invs X := by
    show sortPair (P _) (P _) ∉ _
    rw [ey1, ey2, hXs.mem_invs_sortPair_rev hx12]
    exact hn
  set X' := Equiv.swap y1 y2 * X
  have h1 : (invs X).card < (invs X').card := card_lt_swap_of_not_mem X hy12 hny
  have hX'x : ∀ z, z ≠ y1 → z ≠ y2 → X'.symm z = X.symm z := by
    intro z h1 h2
    rw [symm_swap_mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hnx : sortPair x1 x2 ∉ invs X' := by
    rwa [← mem_invs_congr hx12 (hX'x x1 hxy.1 hxy.2.1).symm (hX'x x2 hxy.2.2.1 hxy.2.2.2).symm]
  have h2 : (invs X').card < (invs (Equiv.swap x1 x2 * X')).card :=
    card_lt_swap_of_not_mem X' hx12 hnx
  have hfin : prodB M w (L + 1) = Equiv.swap x1 x2 * X' := by
    rw [prodB_delB_succ hk, reflB_pos hg hgM, mul_assoc]
  have hlet := letters_of_delB hk hu.lt hgM
  have hn2 : nsw g = 2 := by unfold nsw; rw [if_neg (by omega)]
  have hXc : (invs X).card = swB (delB w k) L := hu.card
  have hsw : swB w (L + 1) = (invs X).card + 2 := by rw [swB_delB hk, hXc, hn2]
  have hle : (invs (prodB M w (L + 1))).card ≤ swB w (L + 1) := card_invs_prodB_le hlet
  rw [hfin, hsw] at hle
  apply hnot
  refine ⟨hlet, ?_⟩
  rw [hfin, hsw]
  omega

/-- In a reduced word, the reflections of distinct columns differ. -/
lemma IsRedB.reflB_inj {M : ℕ} {a : ℕ → ℕ} {L : ℕ} (h : IsRedB M a L) {t t' : ℕ} (ht : t < L)
    (ht' : t' < L) (e : reflB M a t = reflB M a t') : t = t' := by
  obtain ⟨-, hc⟩ := invs_prodB_succ (h.lt t ht)
  have : 0 < (cp (reflB M a t)).card := by
    rw [hc]; unfold nsw; split_ifs <;> omega
  obtain ⟨x, hx⟩ := card_pos.1 this
  exact h.col_unique ht ht' hx (e ▸ hx)

/-- In a reduced word, a pair crossed in column `m` is inverted after `t` letters iff `m < t`. -/
lemma IsRedB.mem_invs_iff_lt {M : ℕ} {a : ℕ → ℕ} {L : ℕ} (h : IsRedB M a L) {m t : ℕ}
    (hm : m < L) (ht : t ≤ L) {x : Fin (2 * M) × Fin (2 * M)} (hx : x ∈ cp (reflB M a m)) :
    x ∈ invs (prodB M a t) ↔ m < t := by
  rw [h.mem_invs ht]
  constructor
  · rintro ⟨u, hu, hxu⟩
    rw [h.col_unique hm (by omega) hx hxu]
    exact hu
  · intro hmt
    exact ⟨m, hmt, hx⟩

lemma tau_tau (M d : ℕ) (q : Fin (2 * M)) : tau M d (tau M d q) = q := by
  apply Fin.ext
  have hq := q.isLt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos M with hM | hM
    · omega
    · rw [tau_zero_val hM, tau_zero_val hM]
      split_ifs <;> omega
  · by_cases hdM : d < M
    · rw [tau_val hd hdM, tau_val hd hdM]
      split_ifs <;> omega
    · have : tau M d = 1 := by
        unfold tau
        rw [dif_neg (by omega), dif_neg (by omega)]
      rw [this]
      simp

lemma reflB_reflB (M : ℕ) (a : ℕ → ℕ) (t : ℕ) (z : Fin (2 * M)) :
    reflB M a t (reflB M a t z) = z := by
  unfold reflB
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, tau_tau,
    Equiv.apply_symm_apply]

lemma reflB_symm_apply (M : ℕ) (a : ℕ → ℕ) (t : ℕ) (z : Fin (2 * M)) :
    (reflB M a t).symm z = reflB M a t z := by
  apply (reflB M a t).injective
  rw [Equiv.apply_symm_apply, reflB_reflB]

/-! ### The partner column -/

lemma sortPair_eq {m : ℕ} {x y x' y' : Fin m} (h : sortPair x y = sortPair x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  unfold sortPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> tauto

lemma mem_cp_reflB_zero {M : ℕ} (hM : 0 < M) {a : ℕ → ℕ} {t : ℕ} (ht : a t = 0)
    {x y : Fin (2 * M)} (hxy : x ≠ y) (h : sortPair x y ∈ cp (reflB M a t)) :
    (x = prodB M a t ⟨M - 1, by omega⟩ ∧ y = prodB M a t ⟨M - 1 + 1, by omega⟩) ∨
      (x = prodB M a t ⟨M - 1 + 1, by omega⟩ ∧ y = prodB M a t ⟨M - 1, by omega⟩) := by
  have hne : prodB M a t ⟨M - 1, by omega⟩ ≠ prodB M a t ⟨M - 1 + 1, by omega⟩ :=
    fun e => absurd (congrArg Fin.val ((prodB M a t).injective e)) (by simp)
  rw [reflB_zero hM ht, cp_swap hne, mem_singleton] at h
  exact sortPair_eq h

lemma mem_cp_reflB_pos {M : ℕ} {a : ℕ → ℕ} {t : ℕ} (hd : 0 < a t) (hdM : a t < M)
    {x y : Fin (2 * M)} (h : sortPair x y ∈ cp (reflB M a t)) :
    ((x = prodB M a t ⟨M - 1 + a t, by omega⟩ ∧ y = prodB M a t ⟨M - 1 + a t + 1, by omega⟩) ∨
      (x = prodB M a t ⟨M - 1 + a t + 1, by omega⟩ ∧ y = prodB M a t ⟨M - 1 + a t, by omega⟩)) ∨
    ((x = prodB M a t ⟨M - 1 - a t, by omega⟩ ∧ y = prodB M a t ⟨M - 1 - a t + 1, by omega⟩) ∨
      (x = prodB M a t ⟨M - 1 - a t + 1, by omega⟩ ∧ y = prodB M a t ⟨M - 1 - a t, by omega⟩)) := by
  have hinj : ∀ q q' : Fin (2 * M), q.val ≠ q'.val → prodB M a t q ≠ prodB M a t q' :=
    fun q q' h e => h (congrArg Fin.val ((prodB M a t).injective e))
  rw [reflB_pos hd hdM, cp_swap_mul_swap (hinj _ _ (by simp)) (hinj _ _ (by simp))
    (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega)) (hinj _ _ (by simp; omega))
    (hinj _ _ (by simp; omega)), mem_insert, mem_singleton] at h
  rcases h with h | h
  · exact Or.inl (sortPair_eq h)
  · exact Or.inr (sortPair_eq h)

/-- A wire that never crosses its mirror stays on the side where it is. -/
lemma side_const {M : ℕ} {X : Equiv.Perm (Fin (2 * M))} (hX : IsSymm X) {J : Fin (2 * M)}
    (h : sortPair (Fin.rev J) J ∉ invs X) : (M ≤ J.val ↔ M ≤ (X.symm J).val) := by
  have hne : Fin.rev J ≠ J := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_rev] at this
    omega
  rw [mem_invs_sortPair hne, hX.symm_rev] at h
  simp only [Fin.lt_def, Fin.val_rev] at h
  have := J.isLt
  have := (X.symm J).isLt
  omega

/-- **The partner of the moving crossing.** Suppose that deleting column `k` of `w` (a letter
`g ≥ 1`) leaves a reduced word `u`, that in column `k` the upper swap moves the wire `J` up across
`y`, that `J` never crosses its mirror in `u`, and that `J`, `y` cross in `u`. Then in `w` there is
another column `l` with the same reflection, where the upper swap moves `J` down across `y`. -/
theorem exists_partner {M : ℕ} {w : ℕ → ℕ} {k L : ℕ} (hk : k ≤ L) (hu : IsRedB M (delB w k) L)
    (hg : 0 < w k) (hgM : w k < M)
    (hJJ : sortPair (Fin.rev (prodB M w k ⟨M - 1 + w k, by omega⟩))
      (prodB M w k ⟨M - 1 + w k, by omega⟩) ∉ invs (prodB M (delB w k) L))
    (hmem : sortPair (prodB M w k ⟨M - 1 + w k, by omega⟩)
      (prodB M w k ⟨M - 1 + w k + 1, by omega⟩) ∈ invs (prodB M (delB w k) L)) :
    ∃ l, l ≤ L ∧ l ≠ k ∧ 0 < w l ∧ w l < M ∧
      ((prodB M w l).symm (prodB M w k ⟨M - 1 + w k, by omega⟩)).val = M - 1 + w l + 1 ∧
      ((prodB M w l).symm (prodB M w k ⟨M - 1 + w k + 1, by omega⟩)).val = M - 1 + w l ∧
      reflB M w l = reflB M w k := by
  set u := delB w k
  set P := prodB M w k
  set g := w k
  set J := P ⟨M - 1 + g, by omega⟩
  set y := P ⟨M - 1 + g + 1, by omega⟩
  have hPu : prodB M u k = P := prodB_delB_of_le le_rfl
  have hinjP : ∀ q q' : Fin (2 * M), q.val ≠ q'.val → P q ≠ P q' :=
    fun q q' h e => h (congrArg Fin.val (P.injective e))
  have hJy : J ≠ y := hinjP _ _ (by simp)
  obtain ⟨ly1, ly2⟩ := prodB_low w k hg hgM
  have hyrJ : y ≠ Fin.rev J := by
    show P _ ≠ Fin.rev (P _)
    rw [← ly2]
    exact hinjP _ _ (by simp; omega)
  -- `J` lives in the upper half of every state of `u`
  have hup : ∀ t, t ≤ L → M ≤ ((prodB M u t).symm J).val := by
    intro t ht
    have h1 : sortPair (Fin.rev J) J ∉ invs (prodB M u t) := fun h => hJJ (hu.invs_mono ht le_rfl h)
    have h2 : sortPair (Fin.rev J) J ∉ invs (prodB M u k) := fun h => hJJ (hu.invs_mono hk le_rfl h)
    have e1 := side_const (isSymm_prodB M u t) h1
    have e2 := side_const (isSymm_prodB M u k) h2
    have : (P.symm J).val = M - 1 + g := by
      show (P.symm (P _)).val = _
      rw [Equiv.symm_apply_apply]
    rw [hPu, this] at e2
    exact e1.1 (e2.2 (by omega))
  obtain ⟨m, hm, hcm⟩ := (hu.mem_invs le_rfl).1 hmem
  set Q := prodB M u m
  have hdM : u m < M := hu.lt m hm
  have hstat : ∀ t, t ≤ L → (sortPair J y ∈ invs (prodB M u t) ↔ m < t) :=
    fun t ht => hu.mem_invs_iff_lt hm ht hcm
  have hJk : P.symm J < P.symm y := by
    show P.symm (P _) < P.symm (P _)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.lt_def]
    simp
  -- the letter `u m` is at least `1`
  have hd : 0 < u m := by
    by_contra h0
    have h0' : u m = 0 := by omega
    rcases mem_cp_reflB_zero (by omega) h0' hJy hcm with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have := hup m hm.le
      rw [e1, Equiv.symm_apply_apply] at this
      simp at this
      omega
    · apply hyrJ
      rw [e1, e2, ← prodB_rev]
      congr 1
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
  have hupJ := hup m hm.le
  have hpair : (J = Q ⟨M - 1 + u m, by omega⟩ ∧ y = Q ⟨M - 1 + u m + 1, by omega⟩) ∨
      (J = Q ⟨M - 1 + u m + 1, by omega⟩ ∧ y = Q ⟨M - 1 + u m, by omega⟩) := by
    rcases mem_cp_reflB_pos hd hdM hcm with h | ⟨e1, -⟩ | ⟨e1, -⟩
    · exact h
    · rw [e1, Equiv.symm_apply_apply] at hupJ
      simp at hupJ
      omega
    · rw [e1, Equiv.symm_apply_apply] at hupJ
      simp at hupJ
      omega
  have hQ : ∀ q q' : Fin (2 * M), Q q = J → Q q' = y → (Q.symm y < Q.symm J ↔ q' < q) := by
    intro q q' h1 h2
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hrk : reflB M w k = Equiv.swap J y * Equiv.swap (Fin.rev y) (Fin.rev J) := by
    rw [reflB_pos hg hgM, ly1, ly2]
  rcases lt_or_ge m k with hmk | hmk
  · -- the partner comes first
    have hk' := (hstat k hk).2 hmk
    rw [hPu, mem_invs_sortPair hJy] at hk'
    have hJyl : y < J := by
      by_contra h
      have := hk'.1 (lt_of_le_of_ne (not_lt.1 h) hJy)
      exact absurd this (not_lt.2 hJk.le)
    have hm' := (hstat m hm.le)
    rw [mem_invs_sortPair hJy] at hm'
    have hbelow : Q.symm y < Q.symm J := by
      by_contra h
      apply (lt_irrefl m)
      apply hm'.1
      constructor
      · intro h'; exact absurd h' (not_lt.2 hJyl.le)
      · intro h'; exact absurd h' h
    have hJpos : J = Q ⟨M - 1 + u m + 1, by omega⟩ ∧ y = Q ⟨M - 1 + u m, by omega⟩ := by
      rcases hpair with ⟨e1, e2⟩ | h
      · exfalso
        rw [hQ _ _ e1.symm e2.symm] at hbelow
        simp [Fin.lt_def] at hbelow
      · exact h
    have hwm : w m = u m := (delB_of_lt hmk).symm
    have hPm : prodB M w m = Q := (prodB_delB_of_le hmk.le).symm
    refine ⟨m, by omega, by omega, hwm ▸ hd, hwm ▸ hdM, ?_, ?_, ?_⟩
    · show ((prodB M w m).symm J).val = _
      rw [hPm, hJpos.1, Equiv.symm_apply_apply, hwm]
    · show ((prodB M w m).symm y).val = _
      rw [hPm, hJpos.2, Equiv.symm_apply_apply, hwm]
    · rw [reflB_pos (hwm ▸ hd) (hwm ▸ hdM), hrk]
      obtain ⟨lm1, lm2⟩ := prodB_low w m (hwm ▸ hd) (hwm ▸ hdM)
      rw [lm1, lm2, hPm]
      simp only [hwm]
      rw [← hJpos.1, ← hJpos.2, Equiv.swap_comm J y, Equiv.swap_comm (Fin.rev y)]
  · -- the partner comes later
    have hk' := (hstat k hk)
    rw [hPu, mem_invs_sortPair hJy] at hk'
    have hJyl : J < y := by
      by_contra h
      apply (lt_irrefl m)
      have := hk'.1 ⟨fun h' => absurd h' h, fun h' => absurd h' (not_lt.2 hJk.le)⟩
      omega
    have hm' := (hstat m hm.le)
    rw [mem_invs_sortPair hJy] at hm'
    have habove : Q.symm J < Q.symm y := by
      have hne : Q.symm J ≠ Q.symm y := fun e => hJy (Q.symm.injective e)
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · apply absurd (lt_irrefl m)
        exact not_not.2 (hm'.1 ⟨fun _ => h, fun _ => hJyl⟩)
    have hJpos : J = Q ⟨M - 1 + u m, by omega⟩ ∧ y = Q ⟨M - 1 + u m + 1, by omega⟩ := by
      rcases hpair with h | ⟨e1, e2⟩
      · exact h
      · exfalso
        rw [e1, e2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at habove
        simp [Fin.lt_def] at habove
    have hwm : w (m + 1) = u m := (delB_of_ge hmk).symm
    have hPm : prodB M w (m + 1) = reflB M w k * Q := prodB_delB_succ hmk
    have hJrJ : J ≠ Fin.rev J := by
      intro e
      have := congrArg Fin.val e
      rw [Fin.val_rev] at this
      have := J.isLt
      omega
    have hyry : y ≠ Fin.rev y := by
      intro e
      have := congrArg Fin.val e
      rw [Fin.val_rev] at this
      have := y.isLt
      omega
    have hJry : J ≠ Fin.rev y := fun e => hyrJ (by
      have := congrArg Fin.rev e
      rw [Fin.rev_rev] at this
      exact this.symm)
    have hrJ : reflB M w k J = y := by
      have hin : Equiv.swap (Fin.rev y) (Fin.rev J) J = J := Equiv.swap_apply_of_ne_of_ne hJry hJrJ
      rw [hrk, Equiv.Perm.mul_apply, hin, Equiv.swap_apply_left]
    have hry : reflB M w k y = J := by
      have hin : Equiv.swap (Fin.rev y) (Fin.rev J) y = y := Equiv.swap_apply_of_ne_of_ne hyry hyrJ
      rw [hrk, Equiv.Perm.mul_apply, hin, Equiv.swap_apply_right]
    have hQs : ∀ z, (prodB M w (m + 1)).symm z = Q.symm ((reflB M w k).symm z) := by
      intro z
      rw [hPm, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    have hrs : ∀ z, (reflB M w k).symm z = reflB M w k z := reflB_symm_apply M w k
    refine ⟨m + 1, by omega, by omega, hwm ▸ hd, hwm ▸ hdM, ?_, ?_, ?_⟩
    · show ((prodB M w (m + 1)).symm J).val = _
      rw [hQs, hrs, hrJ, hJpos.2, Equiv.symm_apply_apply, hwm]
    · show ((prodB M w (m + 1)).symm y).val = _
      rw [hQs, hrs, hry, hJpos.1, Equiv.symm_apply_apply, hwm]
    · rw [reflB_pos (hwm ▸ hd) (hwm ▸ hdM), hrk]
      obtain ⟨lm1, lm2⟩ := prodB_low w (m + 1) (hwm ▸ hd) (hwm ▸ hdM)
      rw [lm1, lm2]
      simp only [hwm]
      rw [hPm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hJpos.1, ← hJpos.2, hrJ, hry,
        Equiv.swap_comm J y, Equiv.swap_comm (Fin.rev y)]

end ZetaLis.KStar
