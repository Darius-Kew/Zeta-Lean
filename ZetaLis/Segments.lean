import ZetaLis.Statistic

/-!
# The segment model (Section 7)

Label the vertices of a regular `2n`-gon clockwise by `ℤ/2n` (represented by `Fin (2 * n)`) and
let `ρ(x) = x + n` be the half-turn.

* `ZetaLis.Seg n`: segments, the 2-element subsets of `ℤ/2n` (sides of the polygon included).
* `ZetaLis.Crosses s s'`: the segments cross, i.e. their four endpoints are distinct and exactly
  one endpoint of `s'` lies on the open clockwise arc between the endpoints of `s`.
* `ZetaLis.IsCrossing C`: `C` is a set of pairwise crossing segments (a `|C|`-crossing).
* `ZetaLis.orbit s = {s, ρ s}` and `ZetaLis.SegOrbit n`, the half-turn orbits of segments.
* `ZetaLis.IsDFace k O`: the faces of the type-B generalized triangulation complex `D_{n,k}` of
  Soll and Welker: sets of orbits whose segments contain no `(k+1)`-crossing.
* `ZetaLis.phi`: the map `Φ` of Theorem 4 from cells to orbits.

Results:

* Lemma 7.1: `ZetaLis.phi_bijective`.
* Lemma 7.3 (ballot families give crossings): `ZetaLis.exists_crossing_of_isBallot`.
* Lemma 7.4: `ZetaLis.not_crosses_rhoSeg`.
* Lemmas 7.5 and 7.6 (flipping lemma; line crossings give ballot families), combined:
  `ZetaLis.exists_ballot_of_isCrossing`. The proof replaces the centres and half-lengths of
  Lemma 7.2 by lifts of the endpoints to the line, so Lemma 7.2 is not stated.
* **Theorem 4** (2): `ZetaLis.exists_ballot_iff_exists_crossing`; (3):
  `ZetaLis.isDeltaFace_iff_isDFace`; (4): `ZetaLis.le_zeta_iff_exists_crossing`.
-/

namespace ZetaLis

open Finset

variable {n : ℕ}

instance [NeZero n] : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

/-! ### Segments, crossings and the half-turn -/

variable (n) in
/-- A segment of the `2n`-gon: a 2-element subset of `ℤ/2n` (Section 7.1). -/
abbrev Seg := {e : Sym2 (Fin (2 * n)) // ¬ e.IsDiag}

/-- `y` lies on the open clockwise arc from `a` to `b`. -/
def OnArc (a b y : Fin (2 * n)) : Prop := 0 < (y - a).val ∧ (y - a).val < (b - a).val

/-- The chords `{a, b}` and `{a', b'}` cross: the four endpoints are distinct and exactly one of
`a'`, `b'` lies on the open clockwise arc from `a` to `b` (Section 7.1). -/
def CrossPts (a b a' b' : Fin (2 * n)) : Prop :=
  [a, b, a', b'].Nodup ∧
    ((OnArc a b a' ∧ ¬ OnArc a b b') ∨ (OnArc a b b' ∧ ¬ OnArc a b a'))

/-- Two segments cross (Section 7.1). -/
def Crosses (s s' : Seg n) : Prop :=
  ∃ a b a' b', s.1 = s(a, b) ∧ s'.1 = s(a', b') ∧ CrossPts a b a' b'

/-- `C` is a set of pairwise crossing segments, i.e. a `|C|`-crossing (Section 7.1). -/
def IsCrossing (C : Finset (Seg n)) : Prop := (C : Set (Seg n)).Pairwise Crosses

lemma IsCrossing.subset {C C' : Finset (Seg n)} (h : IsCrossing C) (hC : C' ⊆ C) :
    IsCrossing C' :=
  Set.Pairwise.mono (coe_subset.2 hC) h

/-- `U` contains no `(k+1)`-crossing. -/
def NoCrossing (k : ℕ) (U : Finset (Seg n)) : Prop := ∀ C ⊆ U, IsCrossing C → C.card ≤ k

lemma nodup_four {α : Type*} [DecidableEq α] {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : [a, b, c, d].Nodup := by
  simp [h1, h2, h3, h4, h5, h6]

/-- Compute `(y - x) mod N` from a representative of the difference. -/
lemma val_sub_of {N : ℕ} {x y : Fin N} {d : ℕ} (hd : d < N)
    (h : y.val = x.val + d ∨ y.val + N = x.val + d) : (y - x).val = d := by
  have := x.isLt
  have := y.isLt
  rw [val_sub_eq]
  split_ifs <;> omega

/-- Crossing is symmetric in the two chords. -/
lemma crossPts_symm {a b a' b' : Fin (2 * n)} (h : CrossPts a b a' b') : CrossPts a' b' a b := by
  obtain ⟨hnd, hx⟩ := h
  have h1 : a ≠ b := by rintro rfl; simp at hnd
  have h2 : a ≠ a' := by rintro rfl; simp at hnd
  have h3 : a ≠ b' := by rintro rfl; simp at hnd
  have h4 : b ≠ a' := by rintro rfl; simp at hnd
  have h5 : b ≠ b' := by rintro rfl; simp at hnd
  have h6 : a' ≠ b' := by rintro rfl; simp at hnd
  refine ⟨nodup_four h6 h2.symm h4.symm h3.symm h5.symm h1, ?_⟩
  have := a.isLt
  have := b.isLt
  have := a'.isLt
  have := b'.isLt
  rw [Ne, Fin.ext_iff] at h1 h2 h3 h4 h5 h6
  simp only [OnArc, val_sub_eq] at hx ⊢
  split_ifs at hx ⊢ <;> omega

lemma Crosses.symm {s s' : Seg n} (h : Crosses s s') : Crosses s' s := by
  obtain ⟨a, b, a', b', hs, hs', hc⟩ := h
  exact ⟨a', b', a, b, hs', hs, crossPts_symm hc⟩

/-- A segment does not cross itself. -/
lemma not_crosses_self (s : Seg n) : ¬ Crosses s s := by
  rintro ⟨a, b, a', b', hs, hs', hnd, -⟩
  rw [hs, Sym2.eq_iff] at hs'
  rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hnd

variable [NeZero n]

/-- The vertex `n` of the `2n`-gon. -/
def halfN : Fin (2 * n) := ⟨n, by have := NeZero.ne n; omega⟩

/-- The half-turn `ρ(x) = x + n` (Section 7.1). -/
def rho (x : Fin (2 * n)) : Fin (2 * n) := x + halfN

lemma rho_injective : Function.Injective (rho (n := n)) := add_left_injective _

/-- The half-turn of a segment. -/
def rhoSeg (s : Seg n) : Seg n :=
  ⟨s.1.map rho, by rw [Sym2.isDiag_map rho_injective]; exact s.2⟩

/-- The half-turn orbit `[s] = {s, ρ s}` of a segment (Section 7.1). -/
def orbit (s : Seg n) : Finset (Seg n) := {s, rhoSeg s}

variable (n) in
/-- The half-turn orbits of segments (Section 7.1). -/
abbrev SegOrbit := {o : Finset (Seg n) // ∃ s, o = orbit s}

/-- The segments in a set of orbits. -/
def segsOf (O : Finset (SegOrbit n)) : Finset (Seg n) := O.biUnion Subtype.val

/-- The faces of the complex `D_{n,k}` of Soll and Welker (Section 7.1): sets of orbits whose
segments contain no `(k+1)`-crossing. -/
def IsDFace (k : ℕ) (O : Finset (SegOrbit n)) : Prop := NoCrossing k (segsOf O)

/-! ### The map `Φ` -/

/-- The representative segment of `Φ(i, v)`: `{v, v + ℓ(i, v)}` with `ℓ(i,v) = n - d(i,v)`;
explicitly `{v, n + i}` if `v ≥ i` and `{v, i}` if `v < i` (Section 7.2). -/
def phiSeg : Cell n → Seg n
  | (i, v) =>
    ⟨s(⟨v.val, by have := v.isLt; omega⟩,
        ⟨if i.val ≤ v.val then n + i.val else i.val, by
          have := i.isLt; split_ifs <;> omega⟩), by
      rw [Sym2.mk_isDiag_iff, Fin.ext_iff]
      have := v.isLt
      show ¬ v.val = (if i.val ≤ v.val then n + i.val else i.val)
      split_ifs with h
      · omega
      · omega⟩

/-- The map `Φ` of Theorem 4 from cells to half-turn orbits of segments (Section 7.2). -/
def phi (c : Cell n) : SegOrbit n := ⟨orbit (phiSeg c), phiSeg c, rfl⟩

/-! ### Lemma 7.1 -/

omit [NeZero n] in
lemma pair_fst {α β : Type*} (a : α) (b : β) : (a, b).1 = a := rfl

omit [NeZero n] in
lemma pair_snd {α β : Type*} (a : α) (b : β) : (a, b).2 = b := rfl

lemma halfN_val : (halfN : Fin (2 * n)).val = n := rfl

lemma rho_val (x : Fin (2 * n)) : (rho x).val = if x.val < n then x.val + n else x.val - n := by
  have hx := x.isLt
  unfold rho
  rw [val_add_eq, halfN_val]
  split_ifs <;> omega

lemma rho_rho (x : Fin (2 * n)) : rho (rho x) = x := by
  have hx := x.isLt
  ext
  rw [rho_val, rho_val]
  split_ifs <;> omega

lemma rho_sub_rho (x y : Fin (2 * n)) : rho y - rho x = y - x := by
  unfold rho
  abel

lemma rhoSeg_rhoSeg (s : Seg n) : rhoSeg (rhoSeg s) = s := by
  rcases s with ⟨e, he⟩
  apply Subtype.ext
  induction e using Sym2.ind with
  | h x y => simp only [rhoSeg, Sym2.map_mk, rho_rho]

lemma orbit_rhoSeg (s : Seg n) : orbit (rhoSeg s) = orbit s := by
  rw [orbit, orbit, rhoSeg_rhoSeg, Finset.pair_comm]

/-- `x mod n` for a vertex `x` of the `2n`-gon. -/
def modN (x : Fin (2 * n)) : Fin n :=
  ⟨if x.val < n then x.val else x.val - n, by have := x.isLt; split_ifs <;> omega⟩

lemma modN_val (x : Fin (2 * n)) : (modN x).val = if x.val < n then x.val else x.val - n := rfl

lemma modN_rho (x : Fin (2 * n)) : modN (rho x) = modN x := by
  have hx := x.isLt
  ext
  rw [modN_val, modN_val, rho_val]
  split_ifs <;> omega

/-- The cell of the segment `{x, y}` (proof of Lemma 7.1): if the clockwise arc from `x` to `y`
has length at most `n`, its V-end is `x` and its P-end is `y`, and the cell is
`(P-end mod n, V-end mod n)`. -/
def cellOfPair (x y : Fin (2 * n)) : Cell n :=
  if (y - x).val ≤ n then (modN y, modN x) else (modN x, modN y)

lemma cellOfPair_comm (x y : Fin (2 * n)) : cellOfPair x y = cellOfPair y x := by
  have hx := x.isLt
  have hy := y.isLt
  unfold cellOfPair
  split_ifs with h1 h2 h2
  · simp only [val_sub_eq] at h1 h2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [pair_fst, pair_snd, modN_val] <;>
      split_ifs at h1 h2 ⊢ <;> omega
  · rfl
  · rfl
  · simp only [val_sub_eq] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- The cell `(P-end mod n, V-end mod n)` of a segment: the inverse of `Φ` (Lemma 7.1). -/
def cellOf (s : Seg n) : Cell n := Sym2.lift ⟨cellOfPair, cellOfPair_comm⟩ s.1

lemma cellOf_phiSeg (c : Cell n) : cellOf (phiSeg c) = c := by
  obtain ⟨i, v⟩ := c
  have hi := i.isLt
  have hv := v.isLt
  unfold cellOf
  simp only [phiSeg, Sym2.lift_mk]
  show cellOfPair _ _ = (i, v)
  generalize hV : (⟨v.val, by omega⟩ : Fin (2 * n)) = V
  generalize hE : (⟨if i.val ≤ v.val then n + i.val else i.val, by split_ifs <;> omega⟩ :
    Fin (2 * n)) = E
  have hVv : V.val = v.val := by rw [← hV]
  have hEv : E.val = if i.val ≤ v.val then n + i.val else i.val := by rw [← hE]
  unfold cellOfPair
  split_ifs with h <;> rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff, modN_val, modN_val] <;>
    rw [val_sub_eq] at h <;> simp only [hEv, hVv] at h ⊢ <;> split_ifs at h ⊢ <;> omega

lemma cellOf_rhoSeg (s : Seg n) : cellOf (rhoSeg s) = cellOf s := by
  rcases s with ⟨e, he⟩
  induction e using Sym2.ind with
  | h x y =>
    unfold cellOf rhoSeg
    simp only [Sym2.map_mk, Sym2.lift_mk]
    unfold cellOfPair
    rw [rho_sub_rho, modN_rho, modN_rho]

lemma phiSeg_cellOf (s : Seg n) : phiSeg (cellOf s) = s ∨ phiSeg (cellOf s) = rhoSeg s := by
  rcases s with ⟨e, he⟩
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x.val ≠ y.val := fun h => he (Sym2.mk_isDiag_iff.2 (Fin.ext h))
    have hx := x.isLt
    have hy := y.isLt
    simp only [Subtype.ext_iff, rhoSeg, cellOf, Sym2.lift_mk, Sym2.map_mk]
    show (phiSeg (cellOfPair x y)).1 = s(x, y) ∨ (phiSeg (cellOfPair x y)).1 = s(rho x, rho y)
    unfold cellOfPair
    split_ifs with h <;>
      simp only [phiSeg, Sym2.eq_iff, Fin.ext_iff, rho_val, modN_val, val_sub_eq] at h ⊢ <;>
      split_ifs at h ⊢ <;> omega

/-- **Lemma 7.1.** `Φ` is a bijection from the `n²` cells onto the `n²` orbits; its inverse sends
an orbit to `(P-end mod n, V-end mod n)` (`ZetaLis.cellOf`). -/
theorem phi_bijective : Function.Bijective (phi (n := n)) := by
  constructor
  · intro c c' h
    have hv : orbit (phiSeg c) = orbit (phiSeg c') := congrArg Subtype.val h
    have hmem : phiSeg c' ∈ orbit (phiSeg c) := by
      rw [hv]
      exact Finset.mem_insert_self _ _
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hmem
    have := cellOf_phiSeg c'
    rcases hmem with h1 | h1
    · rw [h1, cellOf_phiSeg] at this
      exact this
    · rw [h1, cellOf_rhoSeg, cellOf_phiSeg] at this
      exact this
  · rintro ⟨o, s, rfl⟩
    refine ⟨cellOf s, Subtype.ext ?_⟩
    show orbit (phiSeg (cellOf s)) = orbit s
    rcases phiSeg_cellOf s with h | h
    · rw [h]
    · rw [h, orbit_rhoSeg]

lemma phi_injective : Function.Injective (phi (n := n)) := phi_bijective.1

/-! ### Orbits and the half-turn -/

lemma mem_orbit_self (s : Seg n) : s ∈ orbit s := mem_insert_self _ _

lemma rhoSeg_mem_orbit (s : Seg n) : rhoSeg s ∈ orbit s :=
  mem_insert_of_mem (mem_singleton_self _)

lemma rhoSeg_injective : Function.Injective (rhoSeg (n := n)) := fun a b h => by
  rw [← rhoSeg_rhoSeg a, h, rhoSeg_rhoSeg]

lemma orbit_eq_of_mem {s s' : Seg n} (h : s ∈ orbit s') : orbit s = orbit s' := by
  simp only [orbit, mem_insert, mem_singleton] at h
  rcases h with h | h
  · rw [h]
  · rw [h, orbit_rhoSeg]

/-- The orbit of a segment, as an element of `SegOrbit n`. -/
def orbitOf (s : Seg n) : SegOrbit n := ⟨orbit s, s, rfl⟩

lemma orbitOf_eq_of_mem {o : SegOrbit n} {s : Seg n} (h : s ∈ o.1) : orbitOf s = o := by
  obtain ⟨_, s', rfl⟩ := o
  exact Subtype.ext (orbit_eq_of_mem h)

lemma rhoSeg_mem_of_mem {o : SegOrbit n} {s : Seg n} (h : s ∈ o.1) : rhoSeg s ∈ o.1 := by
  rw [← orbitOf_eq_of_mem h]
  exact rhoSeg_mem_orbit s

lemma onArc_rho {a b y : Fin (2 * n)} : OnArc (rho a) (rho b) (rho y) ↔ OnArc a b y := by
  unfold OnArc
  rw [rho_sub_rho, rho_sub_rho]

/-- The half-turn preserves crossings. -/
lemma crosses_rhoSeg {s s' : Seg n} (h : Crosses s s') : Crosses (rhoSeg s) (rhoSeg s') := by
  obtain ⟨a, b, a', b', hs, hs', hnd, hx⟩ := h
  refine ⟨rho a, rho b, rho a', rho b', ?_, ?_, hnd.map rho_injective, ?_⟩
  · show s.1.map rho = _
    rw [hs, Sym2.map_mk]
  · show s'.1.map rho = _
    rw [hs', Sym2.map_mk]
  · simp only [onArc_rho]
    exact hx

lemma IsCrossing.image_rhoSeg {C : Finset (Seg n)} (h : IsCrossing C) :
    IsCrossing (C.image rhoSeg) := by
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  exact crosses_rhoSeg (h (mem_coe.2 ha) (mem_coe.2 hb) fun hab => hne (by rw [hab]))

lemma segsOf_insert (o : SegOrbit n) (O : Finset (SegOrbit n)) :
    segsOf (insert o O) = o.1 ∪ segsOf O :=
  biUnion_insert

lemma mem_segsOf {O : Finset (SegOrbit n)} {s : Seg n} : s ∈ segsOf O ↔ ∃ o ∈ O, s ∈ o.1 :=
  mem_biUnion

/-! ### Lemma 7.3 -/

/-- The endpoint `t + q` of the segment of Lemma 7.3, for a value `v` with window coordinate
`q = (v - t) mod n`. -/
def ballotA (t v : Fin n) : Fin (2 * n) :=
  ⟨t.val + win t v, by have := win_lt t v; have := t.isLt; omega⟩

/-- The endpoint `t + n + p` (mod `2n`) of the segment of Lemma 7.3, for a position `i` with
window coordinate `p = (i - t) mod n`. -/
def ballotB (t i : Fin n) : Fin (2 * n) :=
  ⟨if t.val + win t i < n then t.val + n + win t i else t.val + win t i - n, by
    have := win_lt t i; have := t.isLt; split_ifs <;> omega⟩

lemma ballotA_val (t v : Fin n) : (ballotA t v).val = t.val + win t v := rfl

lemma ballotB_val (t i : Fin n) : (ballotB t i).val =
    if t.val + win t i < n then t.val + n + win t i else t.val + win t i - n := rfl

/-- The segment `s = {t + q, t + n + p}` of Lemma 7.3 for the cell `(i, v)`, where `p` and `q`
are its window coordinates at the cut `t`. -/
def ballotSeg (t : Fin n) : Cell n → Seg n
  | (i, v) =>
    ⟨s(ballotA t v, ballotB t i), by
      rw [Sym2.mk_isDiag_iff, Fin.ext_iff, ballotA_val, ballotB_val]
      have := win_lt t i
      have := win_lt t v
      have := t.isLt
      split_ifs <;> omega⟩

/-- The segment of Lemma 7.3 lies in `Φ(i, v)`. -/
lemma ballotSeg_mem (t i v : Fin n) (hc : win t i ≤ win t v) :
    ballotSeg t (i, v) = phiSeg (i, v) ∨ ballotSeg t (i, v) = rhoSeg (phiSeg (i, v)) := by
  have hi := i.isLt
  have hv := v.isLt
  have ht := t.isLt
  have hp : win t i = if t.val ≤ i.val then i.val - t.val else n + i.val - t.val :=
    val_sub_eq _ _
  have hq : win t v = if t.val ≤ v.val then v.val - t.val else n + v.val - t.val :=
    val_sub_eq _ _
  simp only [Subtype.ext_iff, ballotSeg, phiSeg, rhoSeg, Sym2.map_mk]
  generalize hV : (⟨v.val, by omega⟩ : Fin (2 * n)) = V
  generalize hE : (⟨if i.val ≤ v.val then n + i.val else i.val, by split_ifs <;> omega⟩ :
    Fin (2 * n)) = E
  have hVv : V.val = v.val := by rw [← hV]
  have hEv : E.val = if i.val ≤ v.val then n + i.val else i.val := by rw [← hE]
  simp only [Sym2.eq_iff, Fin.ext_iff, rho_val, ballotA_val, ballotB_val, hVv, hEv, hp, hq]
    at hc ⊢
  split_ifs at hc ⊢ <;> omega

/-- For two cells of a ballot family, with window coordinates `p < p'` and `q < q'`, the segments
of Lemma 7.3 cross. -/
lemma ballotSeg_crosses (t i v i' v' : Fin n) (hc : win t i ≤ win t v)
    (hc' : win t i' ≤ win t v') (hp : win t i < win t i') (hq : win t v < win t v') :
    Crosses (ballotSeg t (i, v)) (ballotSeg t (i', v')) := by
  refine ⟨ballotA t v, ballotB t i, ballotA t v', ballotB t i', rfl, rfl, ?_⟩
  have := win_lt t i
  have := win_lt t v
  have := win_lt t i'
  have := win_lt t v'
  have ht := t.isLt
  have e1 : (ballotA t v' - ballotA t v).val = win t v' - win t v :=
    val_sub_of (by omega) (by left; simp only [ballotA_val]; omega)
  have e2 : (ballotB t i - ballotA t v).val = n + win t i - win t v :=
    val_sub_of (by omega) (by simp only [ballotA_val, ballotB_val]; split_ifs <;> omega)
  have e3 : (ballotB t i' - ballotA t v).val = n + win t i' - win t v :=
    val_sub_of (by omega) (by simp only [ballotA_val, ballotB_val]; split_ifs <;> omega)
  refine ⟨nodup_four ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  rotate_right
  · unfold OnArc
    rw [e1, e2, e3]
    omega
  all_goals
    simp only [Ne, Fin.ext_iff, ballotA_val, ballotB_val]
    (try split_ifs) <;> omega

/-- **Lemma 7.3 (ballot families give crossings).** The segments
`s_j = {t + q_j, t + n + p_j} ∈ Φ(t + p_j, t + q_j)` of a ballot family pairwise cross. -/
theorem exists_crossing_of_isBallot {B : Finset (Cell n)} (hB : IsBallot B) :
    ∃ C ⊆ segsOf (B.image phi), IsCrossing C ∧ C.card = B.card := by
  obtain ⟨t, hnw, hord⟩ := hB
  have hcross : ∀ c ∈ B, ∀ c' ∈ B, c ≠ c' → Crosses (ballotSeg t c) (ballotSeg t c') := by
    intro c hc c' hc' hne
    have hpne : win t c.1 ≠ win t c'.1 := fun h =>
      hne ((IsBallotAt.injOn_fst ⟨hnw, hord⟩) hc hc' (win_injective t h))
    rcases lt_or_gt_of_ne hpne with h | h
    · exact ballotSeg_crosses t c.1 c.2 c'.1 c'.2 (hnw c hc) (hnw c' hc') h
        ((hord c hc c' hc').1 h)
    · exact (ballotSeg_crosses t c'.1 c'.2 c.1 c.2 (hnw c' hc') (hnw c hc) h
        ((hord c' hc' c hc).1 h)).symm
  refine ⟨B.image (ballotSeg t), ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    rw [segsOf, mem_biUnion]
    refine ⟨phi c, mem_image_of_mem _ hc, ?_⟩
    show ballotSeg t (c.1, c.2) ∈ orbit (phiSeg (c.1, c.2))
    rcases ballotSeg_mem t c.1 c.2 (hnw c hc) with h | h <;> rw [h] <;> simp [orbit]
  · intro s hs s' hs' hne
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_coe.1 hs)
    obtain ⟨c', hc', rfl⟩ := mem_image.1 (mem_coe.1 hs')
    exact hcross c hc c' hc' fun h => hne (by rw [h])
  · apply card_image_of_injOn
    intro c hc c' hc' h
    by_contra hne
    have := hcross c hc c' hc' hne
    rw [h] at this
    exact not_crosses_self _ this

/-- **Lemma 7.4.** The two segments of an orbit do not cross. -/
theorem not_crosses_rhoSeg (s : Seg n) : ¬ Crosses s (rhoSeg s) := by
  rintro ⟨a, b, a', b', hs, hs', hnd, hx⟩
  have h2 : (rhoSeg s).1 = s(rho a, rho b) := by
    show s.1.map rho = _
    rw [hs, Sym2.map_mk]
  rw [h2, Sym2.eq_iff] at hs'
  have hab : a ≠ b := by
    rintro rfl
    simp at hnd
  have hba' : b ≠ a' := by
    rintro rfl
    simp at hnd
  have hbb' : b ≠ b' := by
    rintro rfl
    simp at hnd
  have ha := a.isLt
  have hb := b.isLt
  rw [Ne, Fin.ext_iff] at hab hba' hbb'
  rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [OnArc, val_sub_eq, rho_val] at hx hba' hbb'
    split_ifs at hx hba' hbb' <;> omega

/-! ### Lemmas 7.5 and 7.6

Every segment has an arc `[V, P]` (V-end `V`, P-end `P`) of clockwise length between `1` and `n`
(`exists_arc`), and its cell is `(P mod n, V mod n)` (`cellOf_eq_of_arc`). The proof of
`exists_ballot_of_isCrossing` does not use centres and half-lengths (Lemma 7.2). Instead it
picks a base vertex `x` and works with the lifts `(z - x) mod 2n ∈ [0, 2n)` of the endpoints, on
which crossing becomes interleaving of intervals (`interleave_of_crosses`):

* `x` is a P-end, and the endpoint just before `x` clockwise is a V-end. Such a pair is found by
  minimising the clockwise distance from a V-end to a P-end; it plays the role of the point `θ`
  outside the tight arcs in the write-up's proof of Lemma 7.5.
* Relative to `x`, the segment with P-end `x` has its other endpoint at `≥ n`, and the segment
  whose V-end has the largest lift has its other endpoint at `< n`. Every segment crosses both,
  so every segment has one endpoint lift below `n` and one at or above `n` (`straddle_of`).
* Then the cells are a ballot family at the cut `x mod n` (`wc_le_of`, `wc_lt_iff_of`), as in
  the proof of Lemma 7.6.
-/

/-- `y` lies strictly between `A` and `B` on the line. -/
def Btw (A B y : ℕ) : Prop := (A < y ∧ y < B) ∨ (B < y ∧ y < A)

/-- The intervals with endpoints `{A, B}` and `{A', B'}` interleave on the line. -/
def Interleave (A B A' B' : ℕ) : Prop :=
  A ≠ B ∧ A ≠ A' ∧ A ≠ B' ∧ B ≠ A' ∧ B ≠ B' ∧ A' ≠ B' ∧ (Btw A B A' ↔ ¬ Btw A B B')

/-- The lift of a vertex relative to the base point `x`. -/
abbrev lift (x z : Fin (2 * n)) : ℕ := (z - x).val

lemma sub_val_lift (x a y : Fin (2 * n)) :
    (y - a).val = if lift x a ≤ lift x y then lift x y - lift x a
      else 2 * n + lift x y - lift x a := by
  rw [← sub_sub_sub_cancel_right y a x, val_sub_eq]

lemma lift_injective (x : Fin (2 * n)) : Function.Injective (lift x) := by
  intro a b h
  exact sub_left_injective (Fin.ext h)

lemma interleave_of_crossPts (x : Fin (2 * n)) {a b a' b' : Fin (2 * n)}
    (h : CrossPts a b a' b') :
    Interleave (lift x a) (lift x b) (lift x a') (lift x b') := by
  obtain ⟨hnd, hx⟩ := h
  have h1 : a ≠ b := by rintro rfl; simp at hnd
  have h2 : a ≠ a' := by rintro rfl; simp at hnd
  have h3 : a ≠ b' := by rintro rfl; simp at hnd
  have h4 : b ≠ a' := by rintro rfl; simp at hnd
  have h5 : b ≠ b' := by rintro rfl; simp at hnd
  have h6 : a' ≠ b' := by rintro rfl; simp at hnd
  have i1 := (lift_injective x).ne h1
  have i2 := (lift_injective x).ne h2
  have i3 := (lift_injective x).ne h3
  have i4 := (lift_injective x).ne h4
  have i5 := (lift_injective x).ne h5
  have i6 := (lift_injective x).ne h6
  have la := (a - x).isLt
  have lb := (b - x).isLt
  have la' := (a' - x).isLt
  have lb' := (b' - x).isLt
  unfold OnArc at hx
  rw [sub_val_lift x a a', sub_val_lift x a b', sub_val_lift x a b] at hx
  unfold Interleave Btw
  refine ⟨i1, i2, i3, i4, i5, i6, ?_⟩
  simp only [lift] at *
  split_ifs at hx <;> omega

lemma interleave_swap_left {A B A' B' : ℕ} (h : Interleave A B A' B') : Interleave B A A' B' := by
  unfold Interleave Btw at *
  omega

lemma interleave_swap_right {A B A' B' : ℕ} (h : Interleave A B A' B') :
    Interleave A B B' A' := by
  unfold Interleave Btw at *
  omega

omit [NeZero n] in
/-- Every segment has an arc `[V, P]` of clockwise length between `1` and `n`. -/
lemma exists_arc (s : Seg n) :
    ∃ V P : Fin (2 * n), s.1 = s(V, P) ∧ 1 ≤ (P - V).val ∧ (P - V).val ≤ n := by
  rcases s with ⟨e, he⟩
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : (b - a).val ≤ n
    · refine ⟨a, b, rfl, ?_, h⟩
      rw [val_sub_eq] at h ⊢
      split_ifs at h ⊢ <;> omega
    · refine ⟨b, a, Sym2.eq_swap, ?_, ?_⟩ <;> rw [val_sub_eq] at h ⊢ <;> split_ifs at h ⊢ <;> omega

lemma cellOf_eq_of_arc {s : Seg n} {V P : Fin (2 * n)} (h : s.1 = s(V, P))
    (hl : (P - V).val ≤ n) : cellOf s = (modN P, modN V) := by
  unfold cellOf
  rw [h, Sym2.lift_mk]
  show cellOfPair V P = _
  unfold cellOfPair
  simp only [hl, ↓reduceIte]

/-- Crossing segments, given by arcs, have interleaving lifts. -/
lemma interleave_of_crosses (x : Fin (2 * n)) {s s' : Seg n} {V P V' P' : Fin (2 * n)}
    (hs : s.1 = s(V, P)) (hs' : s'.1 = s(V', P')) (h : Crosses s s') :
    Interleave (lift x V) (lift x P) (lift x V') (lift x P') := by
  obtain ⟨a, b, a', b', ha, ha', hc⟩ := h
  have h1 := interleave_of_crossPts x hc
  rw [hs, Sym2.eq_iff] at ha
  rw [hs', Sym2.eq_iff] at ha'
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ha' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1
  · exact interleave_swap_right h1
  · exact interleave_swap_left h1
  · exact interleave_swap_left (interleave_swap_right h1)

/-- Window coordinates of `z mod n` at the cut `x mod n` are the lift of `z` mod `n`. -/
lemma win_modN (x z : Fin (2 * n)) :
    win (modN x) (modN z) = if lift x z < n then lift x z else lift x z - n := by
  have hx := x.isLt
  have hz := z.isLt
  unfold win lift
  rw [val_sub_eq, val_sub_eq, modN_val, modN_val]
  split_ifs <;> omega

/-- The arc condition on lifts: the clockwise arc from `v` to `p` has length in `[1, n]`. -/
def ArcLift (n v p : ℕ) : Prop := (v < p ∧ p ≤ v + n) ∨ (p < v ∧ p + n ≤ v)

lemma arcLift_of_arc (x : Fin (2 * n)) {V P : Fin (2 * n)} (h1 : 1 ≤ (P - V).val)
    (hn : (P - V).val ≤ n) : ArcLift n (lift x V) (lift x P) := by
  rw [sub_val_lift x V P] at h1 hn
  unfold ArcLift
  split_ifs at h1 hn <;> omega

/-- In the lift at the cut, every segment of the crossing has one endpoint below `n` and one
at or above `n`. Here `(v1, 0)` are the lifts of the segment whose P-end is the base point and
`(Y, p2)` those of the segment whose V-end `Y` is the largest lift. -/
lemma straddle_of {n v p v1 Y p2 : ℕ} (hp : p < 2 * n) (hv : v < 2 * n)
    (harc1 : ArcLift n v1 0) (harc2 : ArcLift n Y p2) (hmax : v ≤ Y ∧ p ≤ Y)
    (hc1 : (v = v1 ∧ p = 0) ∨ Interleave v p v1 0)
    (hc2 : (v = Y ∧ p = p2) ∨ Interleave v p Y p2) (hY : Y < 2 * n) :
    (v < n ∧ n ≤ p) ∨ (p < n ∧ n ≤ v) := by
  unfold ArcLift at harc1 harc2
  unfold Interleave Btw at hc1 hc2
  omega

/-- The window coordinate of a lift. -/
def wc (n z : ℕ) : ℕ := if z < n then z else z - n

/-- A straddling arc is non-wrapping at the cut. -/
lemma wc_le_of {n v p : ℕ} (harc : ArcLift n v p) (hs : (v < n ∧ n ≤ p) ∨ (p < n ∧ n ≤ v)) :
    wc n p ≤ wc n v := by
  unfold ArcLift at harc
  unfold wc
  split_ifs <;> omega

/-- Two interleaving straddling arcs have window positions and values in the same order. -/
lemma wc_lt_iff_of {n v p v' p' : ℕ} (hv : v < 2 * n) (hp : p < 2 * n) (hv' : v' < 2 * n)
    (hp' : p' < 2 * n) (harc : ArcLift n v p) (harc' : ArcLift n v' p')
    (hs : (v < n ∧ n ≤ p) ∨ (p < n ∧ n ≤ v)) (hs' : (v' < n ∧ n ≤ p') ∨ (p' < n ∧ n ≤ v'))
    (h : Interleave v p v' p') : wc n p < wc n p' ↔ wc n v < wc n v' := by
  unfold ArcLift at harc harc'
  unfold Interleave Btw at h
  unfold wc
  split_ifs <;> omega

lemma lift_self (x : Fin (2 * n)) : lift x x = 0 := by simp [lift]

/-- The cells of the segments of a crossing are distinct (Lemma 7.4). -/
lemma cellOf_injOn {C : Finset (Seg n)} (hcross : IsCrossing C) :
    Set.InjOn cellOf (C : Set (Seg n)) := by
  intro s hs s' hs' h
  by_contra hne
  have e1 : ∀ r : Seg n, r = phiSeg (cellOf r) ∨ r = rhoSeg (phiSeg (cellOf r)) := by
    intro r
    rcases phiSeg_cellOf r with h | h
    · exact Or.inl h.symm
    · right
      rw [h, rhoSeg_rhoSeg]
  have hc := hcross hs hs' hne
  rcases e1 s with h1 | h1 <;> rcases e1 s' with h2 | h2
  · exact hne (h1.trans (h ▸ h2.symm))
  · rw [h2, ← h, ← h1] at hc
    exact not_crosses_rhoSeg _ hc
  · rw [h1, h, ← h2] at hc
    exact not_crosses_rhoSeg _ hc.symm
  · exact hne (h1.trans (h ▸ h2.symm))

/-- **Lemmas 7.5 and 7.6 (flipping lemma; line crossings give ballot families).** If segments
`s_1, …, s_k` with `s_j ∈ Φ(f_j)` pairwise cross, then the cells `f_j` are distinct and form a
ballot family.

The cut is `x mod n` for a P-end `x` that immediately follows a V-end clockwise; see the section
docstring for how this replaces the covering argument (Claims A and B) of the write-up. -/
theorem exists_ballot_of_isCrossing {F : Finset (Cell n)} {C : Finset (Seg n)}
    (hC : C ⊆ segsOf (F.image phi)) (hcross : IsCrossing C) :
    ∃ B ⊆ F, IsBallot B ∧ B.card = C.card := by
  classical
  refine ⟨C.image cellOf, ?_, ?_, card_image_of_injOn (cellOf_injOn hcross)⟩
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    obtain ⟨o, ho, hso⟩ := mem_segsOf.1 (hC hs)
    obtain ⟨f, hf, rfl⟩ := mem_image.1 ho
    simp only [phi, orbit, mem_insert, mem_singleton] at hso
    rcases hso with rfl | rfl
    · rwa [cellOf_phiSeg]
    · rwa [cellOf_rhoSeg, cellOf_phiSeg]
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp [IsBallotAt]⟩
  choose V P hVP h1 hn using fun s : Seg n => exists_arc s
  obtain ⟨⟨s1, s2⟩, hmem, hmin⟩ :=
    (C ×ˢ C).exists_min_image (fun q => (P q.1 - V q.2).val) (hne.product hne)
  rw [mem_product] at hmem
  obtain ⟨hs1, hs2⟩ := hmem
  simp only at hs1 hs2
  set x := P s1 with hx
  have hcell : ∀ s, cellOf s = (modN (P s), modN (V s)) := fun s =>
    cellOf_eq_of_arc (hVP s) (hn s)
  have hcr : ∀ s ∈ C, ∀ s' ∈ C, s ≠ s' →
      Interleave (lift x (V s)) (lift x (P s)) (lift x (V s')) (lift x (P s')) :=
    fun s hs s' hs' hne => interleave_of_crosses x (hVP s) (hVP s') (hcross hs hs' hne)
  have harc : ∀ s, ArcLift n (lift x (V s)) (lift x (P s)) := fun s =>
    arcLift_of_arc x (h1 s) (hn s)
  have hlt : ∀ z : Fin (2 * n), lift x z < 2 * n := fun z => (z - x).isLt
  have hp1 : lift x (P s1) = 0 := lift_self x
  -- every V-end differs from the base point
  have hV0 : ∀ s ∈ C, lift x (V s) ≠ 0 := by
    intro s hs
    by_cases h : s = s1
    · subst h
      have := harc s
      unfold ArcLift at this
      omega
    · have := hcr s hs s1 hs1 h
      unfold Interleave at this
      omega
  -- the V-end of `s2` has the largest lift
  have hmax : ∀ s ∈ C, lift x (V s) ≤ lift x (V s2) ∧ lift x (P s) ≤ lift x (V s2) := by
    intro s hs
    have m1 := hmin (s1, s) (mem_product.2 ⟨hs1, hs⟩)
    have m2 := hmin (s, s2) (mem_product.2 ⟨hs, hs2⟩)
    simp only at m1 m2
    rw [sub_val_lift x (V s2) (P s1), sub_val_lift x (V s) (P s1)] at m1
    rw [sub_val_lift x (V s2) (P s1), sub_val_lift x (V s2) (P s)] at m2
    have := hV0 s hs
    have := hV0 s2 hs2
    have := hlt (P s)
    have := hlt (V s)
    have := hlt (V s2)
    rw [hp1] at m1 m2
    constructor
    · split_ifs at m1 <;> omega
    · split_ifs at m2 <;> omega
  have hstr : ∀ s ∈ C, (lift x (V s) < n ∧ n ≤ lift x (P s)) ∨
      (lift x (P s) < n ∧ n ≤ lift x (V s)) := by
    intro s hs
    have harc1 := harc s1
    rw [hp1] at harc1
    refine straddle_of (hlt _) (hlt _) harc1 (harc s2) (hmax s hs) ?_ ?_ (hlt _)
    · by_cases h : s = s1
      · subst h
        exact Or.inl ⟨rfl, hp1⟩
      · have := hcr s hs s1 hs1 h
        rw [hp1] at this
        exact Or.inr this
    · by_cases h : s = s2
      · subst h
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (hcr s hs s2 hs2 h)
  refine ⟨modN x, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    rw [hcell, win_modN, win_modN]
    exact wc_le_of (harc s) (hstr s hs)
  · intro c hc c' hc'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
    obtain ⟨s', hs', rfl⟩ := mem_image.1 hc'
    by_cases h : s = s'
    · subst h
      simp only [lt_irrefl]
    rw [hcell, hcell, win_modN, win_modN, win_modN, win_modN]
    exact wc_lt_iff_of (hlt _) (hlt _) (hlt _) (hlt _) (harc s) (harc s') (hstr s hs)
      (hstr s' hs') (hcr s hs s' hs' h)


/-- **Theorem 4 (2).** A set `F` of cells contains a ballot family of size `k` if and only if the
segments in the orbits `Φ(F)` include `k` pairwise crossing ones. -/
theorem exists_ballot_iff_exists_crossing (F : Finset (Cell n)) (k : ℕ) :
    (∃ B ⊆ F, IsBallot B ∧ B.card = k) ↔
      ∃ C ⊆ segsOf (F.image phi), IsCrossing C ∧ C.card = k := by
  constructor
  · rintro ⟨B, hBF, hB, rfl⟩
    obtain ⟨C, hC, hcross, hcard⟩ := exists_crossing_of_isBallot hB
    refine ⟨C, hC.trans ?_, hcross, hcard⟩
    exact biUnion_subset_biUnion_of_subset_left _ (image_subset_image hBF)
  · rintro ⟨C, hC, hcross, rfl⟩
    exact exists_ballot_of_isCrossing hC hcross

/-- **Theorem 4 (3).** `Φ` is an isomorphism from `Δ_M` onto `D_{n,M}`: a set of cells is a face
of `Δ_M` if and only if its image is a face of `D_{n,M}`. -/
theorem isDeltaFace_iff_isDFace (M : ℕ) (F : Finset (Cell n)) :
    (∀ B ⊆ F, IsBallot B → B.card ≤ M) ↔ IsDFace M (F.image phi) := by
  constructor
  · intro hF C hC hcross
    by_contra hlt
    push_neg at hlt
    obtain ⟨C', hC'C, hC'card⟩ := exists_subset_card_eq (show M + 1 ≤ C.card by omega)
    obtain ⟨B, hBF, hB, hBcard⟩ :=
      (exists_ballot_iff_exists_crossing F (M + 1)).2
        ⟨C', hC'C.trans hC, hcross.subset hC'C, hC'card⟩
    have := hF B hBF hB
    omega
  · intro hD B hBF hB
    by_contra hlt
    push_neg at hlt
    obtain ⟨B', hB'B, hB'card⟩ := exists_subset_card_eq (show M + 1 ≤ B.card by omega)
    obtain ⟨C, hC, hcross, hCcard⟩ :=
      (exists_ballot_iff_exists_crossing F (M + 1)).1
        ⟨B', hB'B.trans hBF, hB.subset hB'B, hB'card⟩
    have := hD C hC hcross
    omega

/-- **Theorem 4 (4).** `ζ(w)` is the largest number of pairwise crossing segments in the
centrally symmetric set of segments formed by the orbits `Φ(i, w(i))`. -/
theorem le_zeta_iff_exists_crossing (w : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ zeta w ↔ ∃ C ⊆ segsOf ((supp w).image phi), IsCrossing C ∧ C.card = k := by
  rw [le_zeta_iff, exists_ballot_iff_exists_crossing]

end ZetaLis
