import ZetaLis.Triangulations

/-!
# Cyclic order and crossings in lifted coordinates (towards (T1))
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n]

/-- A default segment `{0, 1}`. -/
def segDefault : Seg n :=
  ⟨s(0, 1), by
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := congrArg Fin.val h
    have hn := NeZero.ne n
    simp at this⟩

open Classical in
/-- The segment with endpoints `e.1`, `e.2` (a default segment if they coincide). -/
noncomputable def toSeg (e : Fin (2 * n) × Fin (2 * n)) : Seg n :=
  if h : e.1 = e.2 then segDefault else ⟨s(e.1, e.2), by rw [Sym2.mk_isDiag_iff]; exact h⟩

lemma toSeg_val {e : Fin (2 * n) × Fin (2 * n)} (h : e.1 ≠ e.2) : (toSeg e).1 = s(e.1, e.2) := by
  unfold toSeg
  rw [dif_neg h]

/-- `e` is a chord of `E`. -/
def InE (E : Finset (Seg n)) (e : Fin (2 * n) × Fin (2 * n)) : Prop := e.1 ≠ e.2 ∧ toSeg e ∈ E

/-- The chords `e` and `f` cross. -/
def XC (e f : Fin (2 * n) × Fin (2 * n)) : Prop :=
  e.1 ≠ e.2 ∧ f.1 ≠ f.2 ∧ Crosses (toSeg e) (toSeg f)

lemma lift_lt (x z : Fin (2 * n)) : lift x z < 2 * n := (z - x).isLt

lemma lift_self (x : Fin (2 * n)) : lift x x = 0 := by simp [lift]

lemma lift_eq_zero_iff {x z : Fin (2 * n)} : lift x z = 0 ↔ z = x := by
  constructor
  · intro h
    have : z - x = 0 := Fin.ext h
    exact sub_eq_zero.1 this
  · intro h
    rw [h]
    exact lift_self x

lemma lift_inj {x y z : Fin (2 * n)} : lift x y = lift x z ↔ y = z :=
  ⟨fun h => lift_injective x h, fun h => h ▸ rfl⟩

/-- Changing the base point. -/
lemma lift_base (x a y : Fin (2 * n)) :
    lift a y = if lift x a ≤ lift x y then lift x y - lift x a
      else 2 * n + lift x y - lift x a := sub_val_lift x a y

lemma interleave_symm {A B C D : ℕ} (h : Interleave A B C D) : Interleave C D A B := by
  unfold Interleave Btw at *
  omega

/-- Membership in an open arc, in lifted coordinates. -/
lemma onArc_iff (x : Fin (2 * n)) {a b c : Fin (2 * n)} :
    OnArc a b c ↔ (lift x a < lift x b ∧ lift x a < lift x c ∧ lift x c < lift x b) ∨
      (lift x b < lift x a ∧ (lift x a < lift x c ∨ lift x c < lift x b)) := by
  unfold OnArc
  rw [sub_val_lift x a c, sub_val_lift x a b]
  have := lift_lt x a
  have := lift_lt x b
  have := lift_lt x c
  have hac : lift x a = lift x c ↔ a = c := lift_inj
  have hab : lift x a = lift x b ↔ a = b := lift_inj
  by_cases h1 : lift x a ≤ lift x c <;> by_cases h2 : lift x a ≤ lift x b <;>
    simp only [h1, h2, if_true, if_false] <;> omega

/-- Crossing in lifted coordinates, for any base point. -/
lemma crossPts_of_interleave (x : Fin (2 * n)) {a b c d : Fin (2 * n)}
    (h : Interleave (lift x a) (lift x b) (lift x c) (lift x d)) : CrossPts a b c d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have d1 : a ≠ b := fun e => h1 (by rw [e])
  have d2 : a ≠ c := fun e => h2 (by rw [e])
  have d3 : a ≠ d := fun e => h3 (by rw [e])
  have d4 : b ≠ c := fun e => h4 (by rw [e])
  have d5 : b ≠ d := fun e => h5 (by rw [e])
  have d6 : c ≠ d := fun e => h6 (by rw [e])
  refine ⟨nodup_four d1 d2 d3 d4 d5 d6, ?_⟩
  rw [onArc_iff x, onArc_iff x]
  unfold Btw at h7
  generalize lift x a = A at *
  generalize lift x b = B at *
  generalize lift x c = C at *
  generalize lift x d = D at *
  omega

lemma xc_of_interleave (x : Fin (2 * n)) {e f : Fin (2 * n) × Fin (2 * n)}
    (h : Interleave (lift x e.1) (lift x e.2) (lift x f.1) (lift x f.2)) : XC e f := by
  have hc := crossPts_of_interleave x h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := h
  have d1 : e.1 ≠ e.2 := fun e' => h1 (by rw [e'])
  have d6 : f.1 ≠ f.2 := fun e' => h6 (by rw [e'])
  exact ⟨d1, d6, e.1, e.2, f.1, f.2, toSeg_val d1, toSeg_val d6, hc⟩

lemma interleave_of_xc (x : Fin (2 * n)) {e f : Fin (2 * n) × Fin (2 * n)} (h : XC e f) :
    Interleave (lift x e.1) (lift x e.2) (lift x f.1) (lift x f.2) := by
  obtain ⟨h1, h2, a, b, a', b', hs, hs', hc⟩ := h
  have hi := interleave_of_crossPts x hc
  rw [toSeg_val h1, Sym2.eq_iff] at hs
  rw [toSeg_val h2, Sym2.eq_iff] at hs'
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hi
  · exact interleave_swap_right hi
  · exact interleave_swap_left hi
  · exact interleave_swap_left (interleave_swap_right hi)

/-- The basic crossing pattern `A < C < B < D`. -/
lemma xc_of_lt (x : Fin (2 * n)) {e f : Fin (2 * n) × Fin (2 * n)}
    (h1 : lift x e.1 < lift x f.1) (h2 : lift x f.1 < lift x e.2) (h3 : lift x e.2 < lift x f.2) :
    XC e f :=
  xc_of_interleave x (by unfold Interleave Btw; omega)

lemma XC.symm {e f : Fin (2 * n) × Fin (2 * n)} (h : XC e f) : XC f e :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma not_xc_self (e : Fin (2 * n) × Fin (2 * n)) : ¬ XC e e := fun h => not_crosses_self _ h.2.2

/-- **A list of pairwise crossing chords of a `(k+1)`-crossing-free set has at most `k`
elements.** -/
lemma length_le_of_pairwise {k : ℕ} {E : Finset (Seg n)} (hE : NoCrossing k E)
    (l : List (Fin (2 * n) × Fin (2 * n))) (hmem : ∀ e ∈ l, InE E e) (hp : l.Pairwise XC) :
    l.length ≤ k := by
  classical
  have hp' : (l.map toSeg).Pairwise Crosses := by
    rw [List.pairwise_map]
    exact hp.imp fun h => h.2.2
  have hnd : (l.map toSeg).Nodup := hp'.imp fun h he => by subst he; exact not_crosses_self _ h
  have hsub : (l.map toSeg).toFinset ⊆ E := by
    intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨e, he, rfl⟩ := hs
    exact (hmem e he).2
  have hcross : IsCrossing (l.map toSeg).toFinset := by
    intro s hs t ht hst
    rw [Finset.mem_coe, List.mem_toFinset] at hs ht
    have h3 : (l.map toSeg).Pairwise fun s t => Crosses s t ∨ Crosses t s := hp'.imp Or.inl
    rcases @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ h3 _ hs _ ht hst with h | h
    · exact h
    · exact h.symm
  have := hE _ hsub hcross
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
  exact this

end ZetaLis.KStar

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n]

/-- `T` is a `k`-triangulation of the `2n`-gon: a maximal `(k+1)`-crossing-free set of
segments. -/
def IsKTri (k : ℕ) (T : Finset (Seg n)) : Prop :=
  NoCrossing k T ∧ ∀ s ∉ T, ¬ NoCrossing k (insert s T)

/-- A representative pair of endpoints of a segment. -/
noncomputable def ends (t : Seg n) : Fin (2 * n) × Fin (2 * n) := Quot.out t.1

lemma mk_ends (t : Seg n) : s((ends t).1, (ends t).2) = t.1 := Quot.out_eq t.1

lemma ends_ne (t : Seg n) : (ends t).1 ≠ (ends t).2 := by
  intro h
  apply t.2
  rw [← mk_ends t, Sym2.mk_isDiag_iff]
  exact h

lemma toSeg_ends (t : Seg n) : toSeg (ends t) = t :=
  Subtype.ext (by rw [toSeg_val (ends_ne t), mk_ends])

lemma toSeg_swap (e : Fin (2 * n) × Fin (2 * n)) : toSeg e.swap = toSeg e := by
  by_cases h : e.1 = e.2
  · unfold toSeg
    rw [dif_pos h, dif_pos (show e.swap.1 = e.swap.2 from h.symm)]
  · apply Subtype.ext
    rw [toSeg_val h, toSeg_val (show e.swap.1 ≠ e.swap.2 from Ne.symm h), Prod.fst_swap,
      Prod.snd_swap, Sym2.eq_swap]

lemma toSeg_eq_iff {e f : Fin (2 * n) × Fin (2 * n)} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    toSeg e = toSeg f ↔ e = f ∨ e = f.swap := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    rw [toSeg_val he, toSeg_val hf, Sym2.eq_iff] at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (rfl | rfl)
    · rfl
    · exact toSeg_swap f

lemma xc_swap_left {e f : Fin (2 * n) × Fin (2 * n)} (h : XC e f) : XC e.swap f :=
  ⟨Ne.symm h.1, h.2.1, by rw [toSeg_swap]; exact h.2.2⟩

lemma inE_swap {E : Finset (Seg n)} {e : Fin (2 * n) × Fin (2 * n)} (h : InE E e) : InE E e.swap :=
  ⟨Ne.symm h.1, by rw [toSeg_swap]; exact h.2⟩

/-- **Missing chords are blocked by sorted `k`-crossings.** If `[x, y] ∉ T`, there are chords
`[c_i, d_i] ∈ T` (`i < k`) with, in lifts from `x`,
`0 < c_0 < ⋯ < c_{k-1} < y < d_0 < ⋯ < d_{k-1}`. -/
lemma exists_sorted_of_not_mem {k : ℕ} {T : Finset (Seg n)} (hT : IsKTri k T)
    {x y : Fin (2 * n)} (hxy : x ≠ y) (hs : toSeg (x, y) ∉ T) :
    ∃ c d : Fin k → Fin (2 * n), StrictMono (fun i => lift x (c i)) ∧
      StrictMono (fun i => lift x (d i)) ∧
      (∀ i, 0 < lift x (c i) ∧ lift x (c i) < lift x y ∧ lift x y < lift x (d i)) ∧
      ∀ i, InE T (c i, d i) := by
  classical
  have hno := hT.2 _ hs
  unfold NoCrossing at hno
  push Not at hno
  obtain ⟨C, hCsub, hCcross, hCcard⟩ := hno
  have hsC : toSeg (x, y) ∈ C := by
    by_contra hsC
    have : C ⊆ T := fun t ht => by
      rcases mem_insert.1 (hCsub ht) with h | h
      · exact absurd (h ▸ ht) hsC
      · exact h
    have := hT.1 C this hCcross
    omega
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (show k ≤ (C.erase (toSeg (x, y))).card by
    rw [card_erase_of_mem hsC]; omega)
  have hDT : ∀ t ∈ D, t ∈ T := fun t ht => by
    have h1 := hDsub ht
    rcases mem_insert.1 (hCsub (mem_of_mem_erase h1)) with h | h
    · exact absurd h (ne_of_mem_erase h1)
    · exact h
  have hDcr : ∀ t ∈ D, XC (x, y) (ends t) := fun t ht => by
    have h1 := hDsub ht
    have := hCcross (mem_coe.2 hsC) (mem_coe.2 (mem_of_mem_erase h1)) (ne_of_mem_erase h1).symm
    exact ⟨hxy, ends_ne t, by rw [toSeg_ends]; exact this⟩
  have hDpw : ∀ t ∈ D, ∀ t' ∈ D, t ≠ t' → XC (ends t) (ends t') := fun t ht t' ht' hne => by
    have := hCcross (mem_coe.2 (mem_of_mem_erase (hDsub ht)))
      (mem_coe.2 (mem_of_mem_erase (hDsub ht'))) hne
    exact ⟨ends_ne t, ends_ne t', by rw [toSeg_ends, toSeg_ends]; exact this⟩
  -- orient each chord: low end in `(x, y)`, high end in `(y, x)`
  let lo : Seg n → Fin (2 * n) := fun t =>
    if lift x (ends t).1 < lift x y then (ends t).1 else (ends t).2
  let hi : Seg n → Fin (2 * n) := fun t =>
    if lift x (ends t).1 < lift x y then (ends t).2 else (ends t).1
  have horient : ∀ t ∈ D, 0 < lift x (lo t) ∧ lift x (lo t) < lift x y ∧
      lift x y < lift x (hi t) := by
    intro t ht
    have hi' := interleave_of_xc x (hDcr t ht)
    simp only [lift_self] at hi'
    simp only [lo, hi]
    unfold Interleave Btw at hi'
    split_ifs with h
    · generalize lift x (ends t).1 = A at *
      generalize lift x (ends t).2 = B at *
      generalize lift x y = Y at *
      omega
    · generalize lift x (ends t).1 = A at *
      generalize lift x (ends t).2 = B at *
      generalize lift x y = Y at *
      omega
  have hlohi : ∀ t, toSeg (lo t, hi t) = t := by
    intro t
    simp only [lo, hi]
    split_ifs
    · exact toSeg_ends t
    · rw [show ((ends t).2, (ends t).1) = (ends t).swap from rfl, toSeg_swap, toSeg_ends]
  have hlone : ∀ t ∈ D, lo t ≠ hi t := fun t ht e => by
    have h1 := horient t ht
    rw [e] at h1
    omega
  have hcr : ∀ t ∈ D, ∀ t' ∈ D, t ≠ t' → XC (lo t, hi t) (lo t', hi t') := by
    intro t ht t' ht' hne
    have h3 := (hDpw t ht t' ht' hne).2.2
    rw [toSeg_ends, toSeg_ends] at h3
    refine ⟨hlone t ht, hlone t' ht', ?_⟩
    rw [hlohi, hlohi]
    exact h3
  -- crossing chords are in the same order on both sides
  have hmono : ∀ t ∈ D, ∀ t' ∈ D, lift x (lo t) < lift x (lo t') →
      lift x (hi t) < lift x (hi t') := by
    intro t ht t' ht' hlt
    have hne : t ≠ t' := by rintro rfl; exact lt_irrefl _ hlt
    have hi' := interleave_of_xc x (hcr t ht t' ht' hne)
    have h1 := horient t ht
    have h2 := horient t' ht'
    unfold Interleave Btw at hi'
    simp only at hi'
    generalize lift x (lo t) = A at *
    generalize lift x (hi t) = B at *
    generalize lift x (lo t') = A' at *
    generalize lift x (hi t') = B' at *
    omega
  have hloinj : Set.InjOn (fun t => lift x (lo t)) D := by
    intro t ht t' ht' h
    by_contra hne
    exact (interleave_of_xc x (hcr t ht t' ht' hne)).2.1 h
  set P := D.image fun t => lift x (lo t)
  have hPcard : P.card = k := by rw [card_image_of_injOn hloinj, hDcard]
  let emb := P.orderEmbOfFin hPcard
  have hemb : ∀ i, ∃ t ∈ D, lift x (lo t) = emb i := fun i => by
    obtain ⟨t, ht, he⟩ := mem_image.1 (P.orderEmbOfFin_mem hPcard i)
    exact ⟨t, ht, he⟩
  choose tt htt hlt using hemb
  refine ⟨fun i => lo (tt i), fun i => hi (tt i), ?_, ?_, fun i => horient _ (htt i), ?_⟩
  · intro i j hij
    simp only [hlt]
    exact emb.strictMono hij
  · intro i j hij
    apply hmono _ (htt i) _ (htt j)
    rw [hlt, hlt]
    exact emb.strictMono hij
  · intro i
    have h1 := horient _ (htt i)
    exact ⟨fun e => by simp only at e; rw [e] at h1; omega, by
      show toSeg (lo (tt i), hi (tt i)) ∈ T
      rw [hlohi]
      exact hDT _ (htt i)⟩

end ZetaLis.KStar
