import ZetaLis.T2.Inject

/-!
# Reduced words of the Grassmannian permutation (towards (T2), step (D))

The Grassmannian permutation `w_Gr = [N+1, …, 2N, 1, …, N]` of `S_{2N}` acts on positions as the
rotation `q ↦ q + N` (`rotN`). Let `a` be a word of length `N²` in the adjacent transpositions
`tauA N p = (p, p+1)` whose product is the rotation. Counting inversions shows:

* every letter crosses a left wire `u < N` with a right wire `v ≥ N` (`crossT_mem`);
* every such pair crosses exactly once (`crossT_inj`, `exists_crossT`), at the position
  `u + v - N` (`crossT_pos`);
* a right wire crosses the left wires `N - 1, …, 0` in this order, and a left wire crosses the
  right wires `N, …, 2N - 1` in this order (`crossT_lt_left`, `crossT_lt_right`).

Copies `s t` with increasing keys `s t · 2N + a t` (a subword of `(s_1 ⋯ s_{2N-1})^n`) give the
array `τ(u, v)` of the copies of the crossings of `u` and `N + v` (`tauArr`). It decreases strictly
down the columns and increases weakly along the rows, and it determines the word and the copies
(`eq_of_tauArr`). This is the type-`A` square of [HW, §5–6] in our own words.
-/

namespace ZetaLis.KStar

open Finset

/-- The adjacent transposition `(p, p+1)` of `Fin (2N)`. -/
def tauA (N p : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  if h : p + 1 < 2 * N then Equiv.swap ⟨p, by omega⟩ ⟨p + 1, h⟩ else 1

lemma rot_mod {N q : ℕ} (hq : q < 2 * N) :
    (q + N) % (2 * N) = if q < N then q + N else q - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma rot_mod_rot_mod {N q : ℕ} (hq : q < 2 * N) : ((q + N) % (2 * N) + N) % (2 * N) = q := by
  rw [rot_mod hq]
  split_ifs with h
  · rw [rot_mod (by omega), if_neg (by omega)]
    omega
  · rw [rot_mod (by omega), if_pos (by omega)]
    omega

/-- The rotation `q ↦ q + N` of `Fin (2N)`: the Grassmannian permutation `w_Gr` acting on
positions. -/
def rotN (N : ℕ) : Equiv.Perm (Fin (2 * N)) where
  toFun q := ⟨(q.val + N) % (2 * N), Nat.mod_lt _ (by have := q.isLt; omega)⟩
  invFun q := ⟨(q.val + N) % (2 * N), Nat.mod_lt _ (by have := q.isLt; omega)⟩
  left_inv q := Fin.ext (rot_mod_rot_mod q.isLt)
  right_inv q := Fin.ext (rot_mod_rot_mod q.isLt)

lemma rotN_symm_val {N : ℕ} (q : Fin (2 * N)) :
    ((rotN N).symm q).val = if q.val < N then q.val + N else q.val - N :=
  rot_mod q.isLt

/-! ### Inversions -/

/-- The inverted pairs of wires `x < y` of a permutation `π` (state: position `q` holds wire
`π q`), i.e. with `y` to the left of `x`. -/
def invs {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  univ.filter fun x => x.1 < x.2 ∧ π.symm x.2 < π.symm x.1

lemma mem_invs {m : ℕ} {π : Equiv.Perm (Fin m)} {x : Fin m × Fin m} :
    x ∈ invs π ↔ x.1 < x.2 ∧ π.symm x.2 < π.symm x.1 := by
  unfold invs
  simp

lemma swap_lt_iff {m q : ℕ} (hq : q + 1 < m) {p1 p2 : Fin m} (hne : p1 ≠ p2) :
    Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨q + 1, hq⟩ p1 <
      Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨q + 1, hq⟩ p2 ↔
      (p1 < p2 ∧ ¬ (p1.val = q ∧ p2.val = q + 1)) ∨ (p1.val = q + 1 ∧ p2.val = q) := by
  have hne' : p1.val ≠ p2.val := fun e => hne (Fin.ext e)
  rw [Fin.lt_def, Fin.lt_def, swap_val, swap_val]
  simp only
  split_ifs <;> omega

/-- Applying an adjacent transposition to a non-inverted adjacent pair creates exactly that
inversion. -/
lemma invs_mul_swap {m q : ℕ} (hq : q + 1 < m) (π : Equiv.Perm (Fin m))
    (h : π ⟨q, by omega⟩ < π ⟨q + 1, hq⟩) :
    invs (π * Equiv.swap ⟨q, by omega⟩ ⟨q + 1, hq⟩) =
      insert (π ⟨q, by omega⟩, π ⟨q + 1, hq⟩) (invs π) ∧
      (π ⟨q, by omega⟩, π ⟨q + 1, hq⟩) ∉ invs π := by
  set σ := Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨q + 1, hq⟩
  set u := π ⟨q, by omega⟩
  set v := π ⟨q + 1, hq⟩
  have hs : ∀ z, (π * σ).symm z = σ (π.symm z) := by
    intro z
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    rfl
  have hu : ∀ x, x = u ↔ (π.symm x).val = q := by
    intro x
    constructor
    · rintro rfl; simp [u]
    · intro e
      have e' : π.symm x = ⟨q, by omega⟩ := Fin.ext e
      calc x = π (π.symm x) := (π.apply_symm_apply x).symm
        _ = u := by rw [e']
  have hv : ∀ x, x = v ↔ (π.symm x).val = q + 1 := by
    intro x
    constructor
    · rintro rfl; simp [v]
    · intro e
      have e' : π.symm x = ⟨q + 1, hq⟩ := Fin.ext e
      calc x = π (π.symm x) := (π.apply_symm_apply x).symm
        _ = v := by rw [e']
  have huv : u < v := h
  refine ⟨?_, ?_⟩
  · ext ⟨x, y⟩
    rw [mem_insert, mem_invs, mem_invs, hs, hs, Prod.mk.injEq]
    simp only
    constructor
    · rintro ⟨h1, h2⟩
      have hne : π.symm y ≠ π.symm x := fun e => (ne_of_lt h1) (π.symm.injective e).symm
      rcases (swap_lt_iff hq hne).1 h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
      · right; exact ⟨h1, h3⟩
      · left; exact ⟨(hu x).2 h4, (hv y).2 h3⟩
    · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
      · refine ⟨huv, ?_⟩
        have hne : π.symm v ≠ π.symm u := fun e => (ne_of_lt huv) (π.symm.injective e).symm
        exact (swap_lt_iff hq hne).2 (Or.inr ⟨(hv v).1 rfl, (hu u).1 rfl⟩)
      · refine ⟨h1, ?_⟩
        have hne : π.symm y ≠ π.symm x := fun e => (ne_of_lt h1) (π.symm.injective e).symm
        refine (swap_lt_iff hq hne).2 (Or.inl ⟨h2, ?_⟩)
        rintro ⟨e1, e2⟩
        have ey := (hu y).2 e1
        have ex := (hv x).2 e2
        rw [ex, ey] at h1
        exact absurd huv (not_lt.2 h1.le)
  · rw [mem_invs]
    simp only
    intro h'
    have a1 := (hu u).1 rfl
    have a2 := (hv v).1 rfl
    rw [Fin.lt_def] at h'
    omega

/-- Applying an adjacent transposition to an inverted adjacent pair removes exactly that
inversion. -/
lemma card_invs_mul_swap_of_gt {m q : ℕ} (hq : q + 1 < m) (π : Equiv.Perm (Fin m))
    (h : π ⟨q + 1, hq⟩ < π ⟨q, by omega⟩) :
    (invs (π * Equiv.swap ⟨q, by omega⟩ ⟨q + 1, hq⟩)).card + 1 = (invs π).card := by
  set σ := Equiv.swap (⟨q, by omega⟩ : Fin m) ⟨q + 1, hq⟩
  set π' := π * σ
  have hσ : π' * σ = π := by
    show π * σ * σ = π
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have h' : π' ⟨q, by omega⟩ < π' ⟨q + 1, hq⟩ := by
    show π (σ ⟨q, by omega⟩) < π (σ ⟨q + 1, hq⟩)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h
  obtain ⟨e, hn⟩ := invs_mul_swap hq π' h'
  rw [hσ] at e
  rw [e, card_insert_of_notMem hn]

lemma card_invs_mul_tauA_le {N p : ℕ} (π : Equiv.Perm (Fin (2 * N))) :
    (invs (π * tauA N p)).card ≤ (invs π).card + 1 := by
  unfold tauA
  split_ifs with hq
  · rcases lt_or_gt_of_ne (show π ⟨p, by omega⟩ ≠ π ⟨p + 1, hq⟩ from
      fun e => absurd (congrArg Fin.val (π.injective e)) (by simp)) with h | h
    · rw [(invs_mul_swap hq π h).1, card_insert_of_notMem (invs_mul_swap hq π h).2]
    · have := card_invs_mul_swap_of_gt hq π h
      omega
  · rw [mul_one]
    omega

/-! ### Words -/

/-- The product of the first `t` letters of the word `a` (letters `p`, i.e. `(p, p+1)`). -/
def piA (N : ℕ) (a : ℕ → ℕ) (t : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  ((List.range t).map fun u => tauA N (a u)).prod

lemma piA_succ (N : ℕ) (a : ℕ → ℕ) (t : ℕ) : piA N a (t + 1) = piA N a t * tauA N (a t) := by
  unfold piA
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

lemma piA_zero (N : ℕ) (a : ℕ → ℕ) : piA N a 0 = 1 := by
  simp [piA]

lemma invs_one {m : ℕ} : invs (1 : Equiv.Perm (Fin m)) = ∅ := by
  ext x
  rw [mem_invs]
  simp only [notMem_empty, iff_false, not_and, not_lt]
  intro h
  exact h.le

lemma card_invs_piA_le (N : ℕ) (a : ℕ → ℕ) (t : ℕ) : (invs (piA N a t)).card ≤ t := by
  induction t with
  | zero => rw [piA_zero, invs_one, card_empty]
  | succ t ih =>
    rw [piA_succ]
    have := card_invs_mul_tauA_le (N := N) (p := a t) (piA N a t)
    omega

lemma card_invs_piA_add (N : ℕ) (a : ℕ → ℕ) (t d : ℕ) :
    (invs (piA N a (t + d))).card ≤ (invs (piA N a t)).card + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, piA_succ]
    have := card_invs_mul_tauA_le (N := N) (p := a (t + d)) (piA N a (t + d))
    omega

/-- The cross pairs: a left wire `x < N` and a right wire `y ≥ N`. -/
def crossPairs (N : ℕ) : Finset (Fin (2 * N) × Fin (2 * N)) :=
  (univ.filter fun x : Fin (2 * N) => x.val < N) ×ˢ (univ.filter fun y : Fin (2 * N) => N ≤ y.val)

lemma invs_rotN (N : ℕ) : invs (rotN N) = crossPairs N := by
  ext ⟨x, y⟩
  rw [mem_invs, crossPairs, mem_product, mem_filter, mem_filter, Fin.lt_def,
    Fin.lt_def, rotN_symm_val, rotN_symm_val]
  simp only [mem_univ, true_and]
  have := x.isLt
  have := y.isLt
  split_ifs <;> omega

lemma card_crossPairs (N : ℕ) : (crossPairs N).card = N * N := by
  unfold crossPairs
  rw [card_product]
  have h1 : (univ.filter fun x : Fin (2 * N) => x.val < N).card = N := by
    have : (univ.filter fun x : Fin (2 * N) => x.val < N) =
        (univ : Finset (Fin N)).map (Fin.castLEEmb (show N ≤ 2 * N by omega)) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      constructor
      · intro h; exact ⟨⟨p.val, h⟩, Fin.ext rfl⟩
      · rintro ⟨i, -, rfl⟩; exact i.isLt
    rw [this, card_map, card_univ, Fintype.card_fin]
  have h2 : (univ.filter fun y : Fin (2 * N) => N ≤ y.val).card = N := by
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * N))))
      (fun x : Fin (2 * N) => x.val < N)
    rw [h1, card_univ, Fintype.card_fin] at hc
    have e : (univ.filter fun y : Fin (2 * N) => N ≤ y.val) =
        univ.filter fun x : Fin (2 * N) => ¬ x.val < N := by
      ext; simp
    rw [e]; omega
  rw [h1, h2]

/-- The pair crossed by letter `t`. -/
def crossAt (N : ℕ) (a : ℕ → ℕ) (t : ℕ) (h : a t + 1 < 2 * N) : Fin (2 * N) × Fin (2 * N) :=
  (piA N a t ⟨a t, by omega⟩, piA N a t ⟨a t + 1, h⟩)

/-- The pair of wires crossed by letter `t`, as natural numbers. -/
def crossT (N : ℕ) (a : ℕ → ℕ) (t : ℕ) : ℕ × ℕ :=
  if h : a t + 1 < 2 * N then ((piA N a t ⟨a t, by omega⟩).val, (piA N a t ⟨a t + 1, h⟩).val)
  else (0, 0)

lemma crossT_eq {N : ℕ} {a : ℕ → ℕ} {t : ℕ} (h : a t + 1 < 2 * N) :
    crossT N a t = ((crossAt N a t h).1.val, (crossAt N a t h).2.val) := by
  unfold crossT crossAt
  rw [dif_pos h]

lemma pair_val_eq {m : ℕ} {x y : Fin m × Fin m} :
    ((x.1.val, x.2.val) : ℕ × ℕ) = (y.1.val, y.2.val) ↔ x = y := by
  constructor
  · intro h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  · rintro rfl
    rfl

lemma card_filter_symm {m : ℕ} (π : Equiv.Perm (Fin m)) (P : Fin m → Prop) [DecidablePred P] :
    (univ.filter fun w => P (π.symm w)).card = (univ.filter P).card := by
  apply card_bij (fun w _ => π.symm w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact hw
  · intro w _ w' _ h
    exact π.symm.injective h
  · intro q hq
    refine ⟨π q, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hq ⊢
    exact hq

lemma card_filter_fin_val {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun w : Fin m => P w.val).card = ((range m).filter P).card := by
  apply card_bij (fun w _ => w.val)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, mem_range] at hw ⊢
    exact ⟨w.isLt, hw⟩
  · intro w _ w' _ h
    exact Fin.ext h
  · intro x hx
    simp only [mem_filter, mem_range] at hx
    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩

lemma lex_key {B x y s s' : ℕ} (hx : x < B) (hy : y < B) :
    s * B + x < s' * B + y ↔ s < s' ∨ (s = s' ∧ x < y) := by
  constructor
  · intro h
    rcases lt_trichotomy s s' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have := Nat.mul_le_mul_right B (show s' + 1 ≤ s by omega)
      rw [add_one_mul] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_le_mul_right B (show s + 1 ≤ s' by omega)
      rw [add_one_mul] at this
      omega
    · omega

section Reduced

variable {N : ℕ} {a : ℕ → ℕ} (ha : ∀ u, u < N * N → a u + 1 < 2 * N)
  (hprod : piA N a (N * N) = rotN N)
include ha hprod

lemma card_invs_piA {t : ℕ} (ht : t ≤ N * N) : (invs (piA N a t)).card = t := by
  have h1 := card_invs_piA_le N a t
  have h2 := card_invs_piA_add N a t (N * N - t)
  rw [Nat.add_sub_cancel' ht, hprod, invs_rotN, card_crossPairs] at h2
  omega

/-- The wire at position `p` before letter `t`. -/
lemma step_lt {t : ℕ} (ht : t < N * N) :
    piA N a t ⟨a t, by have := ha t ht; omega⟩ < piA N a t ⟨a t + 1, ha t ht⟩ := by
  rcases lt_or_gt_of_ne (show piA N a t ⟨a t, by have := ha t ht; omega⟩ ≠
      piA N a t ⟨a t + 1, ha t ht⟩ from fun e => absurd (congrArg Fin.val
        ((piA N a t).injective e)) (by simp)) with h | h
  · exact h
  · exfalso
    have h1 := card_invs_mul_swap_of_gt (ha t ht) (piA N a t) h
    have h2 := card_invs_piA ha hprod (t := t + 1) (by omega)
    have h3 := card_invs_piA ha hprod (t := t) ht.le
    rw [piA_succ] at h2
    unfold tauA at h2
    rw [dif_pos (ha t ht)] at h2
    omega

lemma invs_piA_succ {t : ℕ} (ht : t < N * N) :
    invs (piA N a (t + 1)) = insert (crossAt N a t (ha t ht)) (invs (piA N a t)) ∧
      crossAt N a t (ha t ht) ∉ invs (piA N a t) := by
  rw [piA_succ]
  unfold tauA
  rw [dif_pos (ha t ht)]
  exact invs_mul_swap (ha t ht) (piA N a t) (step_lt ha hprod ht)

lemma invs_piA_mono {t d : ℕ} (h : t + d ≤ N * N) :
    invs (piA N a t) ⊆ invs (piA N a (t + d)) := by
  induction d with
  | zero => exact subset_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, (invs_piA_succ ha hprod (t := t + d) (by omega)).1]
    exact (ih (by omega)).trans (subset_insert _ _)

lemma invs_piA_subset {t : ℕ} (ht : t ≤ N * N) : invs (piA N a t) ⊆ crossPairs N := by
  have := invs_piA_mono ha hprod (t := t) (d := N * N - t) (by omega)
  rwa [Nat.add_sub_cancel' ht, hprod, invs_rotN] at this

lemma mem_invs_piA {t : ℕ} (ht : t ≤ N * N) {x : Fin (2 * N) × Fin (2 * N)} :
    x ∈ invs (piA N a t) ↔ ∃ t', t' < t ∧ crossT N a t' = (x.1.val, x.2.val) := by
  induction t with
  | zero =>
    rw [piA_zero, invs_one]
    simp
  | succ t ih =>
    rw [(invs_piA_succ ha hprod (t := t) (by omega)).1, mem_insert, ih (by omega)]
    constructor
    · rintro (rfl | ⟨t', ht', e⟩)
      · exact ⟨t, by omega, crossT_eq (ha t (by omega))⟩
      · exact ⟨t', by omega, e⟩
    · rintro ⟨t', ht', e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | rfl
      · exact Or.inr ⟨t', h, e⟩
      · left
        rw [crossT_eq (ha t' (by omega)), pair_val_eq] at e
        exact e.symm

/-- Every letter crosses a left wire `u < N` with a right wire `v ≥ N`. -/
lemma crossT_mem {t : ℕ} (ht : t < N * N) :
    (crossT N a t).1 < N ∧ N ≤ (crossT N a t).2 ∧ (crossT N a t).2 < 2 * N := by
  have h1 : crossAt N a t (ha t ht) ∈ invs (piA N a (t + 1)) := by
    rw [(invs_piA_succ ha hprod ht).1]
    exact mem_insert_self _ _
  have h2 := invs_piA_subset ha hprod (t := t + 1) (by omega) h1
  rw [crossPairs, mem_product, mem_filter, mem_filter] at h2
  rw [crossT_eq (ha t ht)]
  exact ⟨h2.1.2, h2.2.2, (crossAt N a t (ha t ht)).2.isLt⟩

/-- Two letters never cross the same pair of wires. -/
lemma crossT_inj {t t' : ℕ} (ht : t < N * N) (ht' : t' < N * N)
    (h : crossT N a t = crossT N a t') : t = t' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply (invs_piA_succ ha hprod ht').2
    rw [mem_invs_piA ha hprod ht'.le]
    exact ⟨t, hlt, by rw [h, crossT_eq (ha t' ht')]⟩
  · apply (invs_piA_succ ha hprod ht).2
    rw [mem_invs_piA ha hprod ht.le]
    exact ⟨t', hlt, by rw [← h, crossT_eq (ha t ht)]⟩

/-- Every left wire crosses every right wire. -/
lemma exists_crossT {u v : ℕ} (hu : u < N) (hv : N ≤ v) (hv' : v < 2 * N) :
    ∃ t, t < N * N ∧ crossT N a t = (u, v) := by
  have hx : ((⟨u, by omega⟩ : Fin (2 * N)), (⟨v, hv'⟩ : Fin (2 * N))) ∈
      invs (piA N a (N * N)) := by
    rw [hprod, invs_rotN, crossPairs, mem_product, mem_filter, mem_filter]
    exact ⟨⟨mem_univ _, hu⟩, mem_univ _, hv⟩
  exact (mem_invs_piA ha hprod le_rfl).1 hx

/-- Two left wires, or two right wires, never cross. -/
lemma symm_lt_of_same {t : ℕ} (ht : t ≤ N * N) {x y : Fin (2 * N)} (hxy : x < y)
    (hb : y.val < N ∨ N ≤ x.val) : (piA N a t).symm x < (piA N a t).symm y := by
  have hn : (x, y) ∉ invs (piA N a t) := by
    intro hm
    have := invs_piA_subset ha hprod ht hm
    rw [crossPairs, mem_product, mem_filter, mem_filter] at this
    have h1 := this.1.2
    have h2 := this.2.2
    rw [Fin.lt_def] at hxy
    simp only at h1 h2
    omega
  rw [mem_invs] at hn
  have := not_and.1 hn hxy
  rw [not_lt] at this
  rcases this.lt_or_eq with h | h
  · exact h
  · exact absurd ((piA N a t).symm.injective h) (ne_of_lt hxy)

lemma symm_crossT {t : ℕ} (ht : t < N * N) :
    ((piA N a t).symm ⟨(crossT N a t).1, by have := crossT_mem ha hprod ht; omega⟩).val = a t ∧
      ((piA N a t).symm ⟨(crossT N a t).2, (crossT_mem ha hprod ht).2.2⟩).val = a t + 1 := by
  have e := crossT_eq (ha t ht)
  unfold crossAt at e
  constructor
  · have : (⟨(crossT N a t).1, by have := crossT_mem ha hprod ht; omega⟩ : Fin (2 * N)) =
        piA N a t ⟨a t, by have := ha t ht; omega⟩ := Fin.ext (by
          show (crossT N a t).1 = _
          rw [e])
    rw [this, Equiv.symm_apply_apply]
  · have : (⟨(crossT N a t).2, (crossT_mem ha hprod ht).2.2⟩ : Fin (2 * N)) =
        piA N a t ⟨a t + 1, ha t ht⟩ := Fin.ext (by
          show (crossT N a t).2 = _
          rw [e])
    rw [this, Equiv.symm_apply_apply]

/-- A right wire crosses the left wires from right to left. -/
lemma crossT_lt_left {t t' u v : ℕ} (ht : t < N * N) (ht' : t' < N * N)
    (h : crossT N a t = (u + 1, v)) (h' : crossT N a t' = (u, v)) : t < t' := by
  obtain ⟨hu, hv, hv'⟩ := crossT_mem ha hprod ht
  rw [h] at hu hv hv'
  simp only at hu hv hv'
  obtain ⟨s1, s2⟩ := symm_crossT ha hprod ht'
  simp only [h'] at s1 s2
  have h1 := symm_lt_of_same ha hprod ht'.le (x := ⟨u, by omega⟩) (y := ⟨u + 1, by omega⟩)
    (by simp [Fin.lt_def]) (Or.inl hu)
  have h2 : ((piA N a t').symm ⟨u + 1, by omega⟩).val ≠ a t' + 1 := by
    intro e
    rw [← s2] at e
    have := congrArg Fin.val ((piA N a t').symm.injective (Fin.ext e))
    simp only at this
    omega
  rw [Fin.lt_def, s1] at h1
  have hm : ((⟨u + 1, by omega⟩ : Fin (2 * N)), (⟨v, hv'⟩ : Fin (2 * N))) ∈
      invs (piA N a t') := by
    rw [mem_invs]
    dsimp only
    refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
    rw [Fin.lt_def, s2]
    omega
  obtain ⟨t'', ht'', e''⟩ := (mem_invs_piA ha hprod ht'.le).1 hm
  have := crossT_inj ha hprod (by omega : t'' < N * N) ht (by rw [e'', h])
  omega

/-- A left wire crosses the right wires from left to right. -/
lemma crossT_lt_right {t t' u v : ℕ} (ht : t < N * N) (ht' : t' < N * N)
    (h : crossT N a t = (u, v)) (h' : crossT N a t' = (u, v + 1)) : t < t' := by
  obtain ⟨hu, hv, hv'⟩ := crossT_mem ha hprod ht
  obtain ⟨-, -, hv''⟩ := crossT_mem ha hprod ht'
  rw [h] at hu hv hv'
  rw [h'] at hv''
  simp only at hu hv hv' hv''
  obtain ⟨s1, s2⟩ := symm_crossT ha hprod ht'
  simp only [h'] at s1 s2
  have h1 := symm_lt_of_same ha hprod ht'.le (x := ⟨v, by omega⟩) (y := ⟨v + 1, by omega⟩)
    (by simp [Fin.lt_def]) (Or.inr hv)
  have h2 : ((piA N a t').symm ⟨v, by omega⟩).val ≠ a t' := by
    intro e
    rw [← s1] at e
    have := congrArg Fin.val ((piA N a t').symm.injective (Fin.ext e))
    simp only at this
    omega
  rw [Fin.lt_def, s2] at h1
  have hm : ((⟨u, by omega⟩ : Fin (2 * N)), (⟨v, by omega⟩ : Fin (2 * N))) ∈
      invs (piA N a t') := by
    rw [mem_invs]
    dsimp only
    refine ⟨by simp [Fin.lt_def]; omega, ?_⟩
    rw [Fin.lt_def, s1]
    omega
  obtain ⟨t'', ht'', e''⟩ := (mem_invs_piA ha hprod ht'.le).1 hm
  have := crossT_inj ha hprod (by omega : t'' < N * N) ht (by rw [e'', h])
  omega

/-- Letter `t` sits at position `u + v - N`, where `(u, v)` is the pair it crosses: the wires to
its left are the left wires `< u` and the right wires `< v`. -/
lemma crossT_pos {t : ℕ} (ht : t < N * N) :
    a t + N = (crossT N a t).1 + (crossT N a t).2 := by
  obtain ⟨hu, hv, hv'⟩ := crossT_mem ha hprod ht
  obtain ⟨s1, s2⟩ := symm_crossT ha hprod ht
  have hat := ha t ht
  set u := (crossT N a t).1 with hu_def
  set v := (crossT N a t).2 with hv_def
  have key : (univ.filter fun w : Fin (2 * N) => ((piA N a t).symm w).val < a t) =
      univ.filter fun w : Fin (2 * N) => w.val < u ∨ (N ≤ w.val ∧ w.val < v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and]
    rcases lt_trichotomy w.val u with h1 | h1 | h1
    · have := symm_lt_of_same ha hprod ht.le (x := w) (y := ⟨u, by omega⟩)
        (Fin.lt_def.2 h1) (Or.inl hu)
      rw [Fin.lt_def, s1] at this
      omega
    · have : w = ⟨u, by omega⟩ := Fin.ext h1
      rw [this, s1]
      simp only
      omega
    · rcases lt_or_ge w.val N with h2 | h2
      · have := symm_lt_of_same ha hprod ht.le (x := ⟨u, by omega⟩) (y := w)
          (Fin.lt_def.2 h1) (Or.inl h2)
        rw [Fin.lt_def, s1] at this
        omega
      · rcases lt_trichotomy w.val v with h3 | h3 | h3
        · have := symm_lt_of_same ha hprod ht.le (x := w) (y := ⟨v, hv'⟩)
            (Fin.lt_def.2 h3) (Or.inr h2)
          rw [Fin.lt_def, s2] at this
          have hne : ((piA N a t).symm w).val ≠ a t := by
            intro e
            rw [← s1] at e
            have := congrArg Fin.val ((piA N a t).symm.injective (Fin.ext e))
            simp only at this
            omega
          omega
        · have : w = ⟨v, hv'⟩ := Fin.ext h3
          rw [this, s2]
          simp only
          omega
        · have := symm_lt_of_same ha hprod ht.le (x := ⟨v, hv'⟩) (y := w)
            (Fin.lt_def.2 h3) (Or.inr hv)
          rw [Fin.lt_def, s2] at this
          omega
  have c1 := card_filter_symm (piA N a t) (fun q : Fin (2 * N) => q.val < a t)
  rw [key, Fin.card_filter_val_lt, card_filter_fin_val
    (fun x => x < u ∨ (N ≤ x ∧ x < v))] at c1
  have e : (range (2 * N)).filter (fun x => x < u ∨ (N ≤ x ∧ x < v)) = range u ∪ Ico N v := by
    ext x
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range u) (Ico N v) := by
    rw [disjoint_left]
    intro x h1 h2
    rw [mem_range] at h1
    rw [mem_Ico] at h2
    omega
  rw [e, card_union_of_disjoint hd, card_range, Nat.card_Ico] at c1
  omega

end Reduced

lemma key_inj {B x y s s' : ℕ} (hx : x < B) (hy : y < B) (h : s * B + x = s' * B + y) :
    s = s' ∧ x = y := by
  rcases lt_trichotomy (s * B + x) (s' * B + y) with h1 | h1 | h1
  · omega
  · rcases lt_trichotomy s s' with h2 | h2 | h2
    · have := (lex_key hx hy).2 (Or.inl h2)
      omega
    · subst h2
      omega
    · have := (lex_key hy hx).2 (Or.inl h2)
      omega
  · omega

/-! ### The array of copies -/

/-- The crossing time of the wires `u` and `v` (the unique `t` crossing them). -/
def tc (N : ℕ) (a : ℕ → ℕ) (u v : ℕ) : ℕ :=
  ((range (N * N)).filter fun t => crossT N a t = (u, v)).sum id

/-- The copy of the crossing of the left wire `u` and the right wire `N + v`. -/
def tauArr (N : ℕ) (a s : ℕ → ℕ) (u v : ℕ) : ℕ := s (tc N a u (N + v))

section Reduced

variable {N : ℕ} {a : ℕ → ℕ} (ha : ∀ u, u < N * N → a u + 1 < 2 * N)
  (hprod : piA N a (N * N) = rotN N)
include ha hprod

lemma tc_eq {t u v : ℕ} (ht : t < N * N) (h : crossT N a t = (u, v)) : tc N a u v = t := by
  have : (range (N * N)).filter (fun t => crossT N a t = (u, v)) = {t} := by
    ext t'
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact crossT_inj ha hprod h1 ht (h2.trans h.symm)
    · rintro rfl
      exact ⟨ht, h⟩
  unfold tc
  rw [this, sum_singleton]
  rfl

lemma tc_spec {u v : ℕ} (hu : u < N) (hv : N ≤ v) (hv' : v < 2 * N) :
    tc N a u v < N * N ∧ crossT N a (tc N a u v) = (u, v) := by
  obtain ⟨t, ht, h⟩ := exists_crossT ha hprod hu hv hv'
  rw [tc_eq ha hprod ht h]
  exact ⟨ht, h⟩

lemma a_tc {u v : ℕ} (hu : u < N) (hv : v < N) : a (tc N a u (N + v)) = u + v := by
  obtain ⟨h1, h2⟩ := tc_spec ha hprod hu (show N ≤ N + v by omega) (show N + v < 2 * N by omega)
  have := crossT_pos ha hprod h1
  rw [h2] at this
  simp only at this
  omega

variable {s : ℕ → ℕ}
  (hs : ∀ t t', t < t' → t' < N * N → s t * (2 * N) + a t < s t' * (2 * N) + a t')
include hs

/-- The copies decrease strictly down the columns. -/
lemma tauArr_lt_left {u v : ℕ} (hu : u + 1 < N) (hv : v < N) :
    tauArr N a s (u + 1) v < tauArr N a s u v := by
  obtain ⟨h1, h2⟩ := tc_spec ha hprod hu (show N ≤ N + v by omega) (show N + v < 2 * N by omega)
  obtain ⟨h1', h2'⟩ := tc_spec ha hprod (show u < N by omega) (show N ≤ N + v by omega)
    (show N + v < 2 * N by omega)
  have hlt := crossT_lt_left ha hprod h1 h1' h2 h2'
  have e1 := a_tc ha hprod hu hv
  have e2 := a_tc ha hprod (show u < N by omega) hv
  have := hs _ _ hlt h1'
  rw [lex_key (by have := ha _ h1; omega) (by have := ha _ h1'; omega)] at this
  unfold tauArr
  omega

/-- The copies increase weakly along the rows. -/
lemma tauArr_le_right {u v : ℕ} (hu : u < N) (hv : v + 1 < N) :
    tauArr N a s u v ≤ tauArr N a s u (v + 1) := by
  obtain ⟨h1, h2⟩ := tc_spec ha hprod hu (show N ≤ N + v by omega) (show N + v < 2 * N by omega)
  obtain ⟨h1', h2'⟩ := tc_spec ha hprod hu (show N ≤ N + v + 1 by omega)
    (show N + v + 1 < 2 * N by omega)
  have hlt := crossT_lt_right ha hprod h1 h1' h2 h2'
  have := hs _ _ hlt h1'
  rw [lex_key (by have := ha _ h1; omega) (by have := ha _ h1'; omega)] at this
  show s (tc N a u (N + v)) ≤ s (tc N a u (N + v + 1))
  omega

omit hs in
lemma tauArr_lt {n : ℕ} (hsn : ∀ t, t < N * N → s t < n) {u v : ℕ} (hu : u < N) (hv : v < N) :
    tauArr N a s u v < n :=
  hsn _ (tc_spec ha hprod hu (show N ≤ N + v by omega) (show N + v < 2 * N by omega)).1

/-- Every key `s t · 2N + a t` is a key `τ(u, v) · 2N + u + v` of the array. -/
lemma key_eq_tauArr {t : ℕ} (ht : t < N * N) :
    ∃ u v, u < N ∧ v < N ∧ s t = tauArr N a s u v ∧ a t = u + v := by
  obtain ⟨hu, hv, hv'⟩ := crossT_mem ha hprod ht
  refine ⟨(crossT N a t).1, (crossT N a t).2 - N, hu, by omega, ?_, ?_⟩
  · unfold tauArr
    rw [show N + ((crossT N a t).2 - N) = (crossT N a t).2 by omega,
      tc_eq ha hprod ht (u := (crossT N a t).1) (v := (crossT N a t).2) Prod.mk.eta.symm]
  · have := crossT_pos ha hprod ht
    omega

end Reduced

/-- **The array of copies determines the word and the copies.** -/
lemma eq_of_tauArr {N : ℕ} {a a' s s' : ℕ → ℕ} (ha : ∀ u, u < N * N → a u + 1 < 2 * N)
    (hprod : piA N a (N * N) = rotN N)
    (hs : ∀ t t', t < t' → t' < N * N → s t * (2 * N) + a t < s t' * (2 * N) + a t')
    (ha' : ∀ u, u < N * N → a' u + 1 < 2 * N) (hprod' : piA N a' (N * N) = rotN N)
    (hs' : ∀ t t', t < t' → t' < N * N → s' t * (2 * N) + a' t < s' t' * (2 * N) + a' t')
    (h : ∀ u v, u < N → v < N → tauArr N a s u v = tauArr N a' s' u v) {t : ℕ}
    (ht : t < N * N) : a t = a' t ∧ s t = s' t := by
  let f : Fin (N * N) → ℕ := fun t => s t * (2 * N) + a t
  let f' : Fin (N * N) → ℕ := fun t => s' t * (2 * N) + a' t
  have hf : StrictMono f := fun x y hxy => hs x y hxy y.isLt
  have hf' : StrictMono f' := fun x y hxy => hs' x y hxy y.isLt
  have sub : ∀ (a a' s s' : ℕ → ℕ), (∀ u, u < N * N → a u + 1 < 2 * N) →
      piA N a (N * N) = rotN N →
      (∀ t t', t < t' → t' < N * N → s t * (2 * N) + a t < s t' * (2 * N) + a t') →
      (∀ u, u < N * N → a' u + 1 < 2 * N) → piA N a' (N * N) = rotN N →
      (∀ u v, u < N → v < N → tauArr N a s u v = tauArr N a' s' u v) →
      ∀ t, t < N * N → ∃ t', t' < N * N ∧ s' t' = s t ∧ a' t' = a t := by
    intro a a' s s' ha hprod hs ha' hprod' h t ht
    obtain ⟨u, v, hu, hv, e1, e2⟩ := key_eq_tauArr ha hprod hs ht
    obtain ⟨h1, -⟩ := tc_spec ha' hprod' hu (show N ≤ N + v by omega)
      (show N + v < 2 * N by omega)
    refine ⟨tc N a' u (N + v), h1, ?_, ?_⟩
    · rw [e1, h u v hu hv]
      rfl
    · rw [a_tc ha' hprod' hu hv, e2]
  have hr : Set.range f = Set.range f' := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨t', ht', e1, e2⟩ := sub a a' s s' ha hprod hs ha' hprod' h t t.isLt
      exact ⟨⟨t', ht'⟩, by simp only [f, f', e1, e2]⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨t', ht', e1, e2⟩ := sub a' a s' s ha' hprod' hs' ha hprod
        (fun u v hu hv => (h u v hu hv).symm) t t.isLt
      exact ⟨⟨t', ht'⟩, by simp only [f, f', e1, e2]⟩
  have := congrFun ((hf.range_inj_of_wellFoundedLT hf').1 hr) ⟨t, ht⟩
  simp only [f, f'] at this
  have := key_inj (by have := ha t ht; omega) (by have := ha' t ht; omega) this
  exact ⟨this.2, this.1⟩

end ZetaLis.KStar
