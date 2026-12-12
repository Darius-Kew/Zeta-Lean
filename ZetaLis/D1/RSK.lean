import Mathlib

/-!
# Row-strict RSK (towards (D1))

The variant of the Robinson–Schensted–Knuth correspondence used for (D1): row insertion
replaces the leftmost entry `≥ x` (`ZetaLis.RSK.rowIns`), so tableaux have strictly increasing
rows and weakly increasing columns (`ZetaLis.RSK.Valid`). A two-line array is sorted by row
index ascending and, within a row, by column index descending (`ZetaLis.RSK.ArrLE`); its column
indices are inserted into `P` and its row indices recorded in `Q` (`ZetaLis.RSK.rsk`).

* `ZetaLis.RSK.valid_ins`: insertion keeps tableaux valid.
* `ZetaLis.RSK.row_lt_row_ins`: inserting `x` and then `x' ≤ x` puts the second new cell in a
  strictly lower row (so equal row indices form a vertical strip in `Q`).
* `ZetaLis.RSK.ins_inj`: insertion is injective once the row of the new cell is known.
* `ZetaLis.RSK.rsk_inv`: `P` and `Q` are valid tableaux of the same shape.
* `ZetaLis.RSK.rsk_injective`: RSK is injective on sorted arrays.
-/

namespace ZetaLis.RSK

/-- Row insertion, row-strict version: `x` replaces the leftmost entry `≥ x`, which is bumped;
if there is none, `x` is appended. -/
def rowIns : List ℕ → ℕ → List ℕ × Option ℕ
  | [], x => ([x], none)
  | y :: ys, x => if x ≤ y then (x :: ys, some y) else (y :: (rowIns ys x).1, (rowIns ys x).2)

/-- Strictly increasing list. -/
abbrev Inc (r : List ℕ) : Prop := r.Pairwise (· < ·)

/-- Number of entries `< x`. -/
def pos (r : List ℕ) (x : ℕ) : ℕ := r.countP (· < x)

lemma pos_le (r : List ℕ) (x : ℕ) : pos r x ≤ r.length := List.countP_le_length

lemma lt_of_lt_pos {r : List ℕ} (hr : Inc r) {x c : ℕ} (hc : c < r.length) :
    r[c] < x ↔ c < pos r x := by
  induction r generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [Inc, List.pairwise_cons] at hr
    unfold pos
    rw [List.countP_cons]
    rcases c with _ | c
    · simp only [List.getElem_cons_zero]
      by_cases hyx : y < x
      · simp [hyx]
      · simp only [hyx, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, false_iff,
          not_lt, Nat.le_zero]
        -- all later entries are larger than `y`, hence `≥ x`
        have : ys.countP (· < x) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          have := hr.1 z hz
          simp only [decide_eq_true_eq]
          omega
        exact this
    · simp only [List.getElem_cons_succ, List.length_cons] at hc ⊢
      rw [ih hr.2 (by omega)]
      unfold pos
      by_cases hyx : y < x
      · simp [hyx]
      · have h0 : ys.countP (· < x) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          have := hr.1 z hz
          simp only [decide_eq_true_eq]
          omega
        simp [hyx, h0]

lemma rowIns_eq (r : List ℕ) (hr : Inc r) (x : ℕ) :
    rowIns r x = if h : pos r x < r.length then (r.set (pos r x) x, some r[pos r x])
      else (r ++ [x], none) := by
  induction r with
  | nil => simp [rowIns, pos]
  | cons y ys ih =>
    simp only [Inc, List.pairwise_cons] at hr
    unfold rowIns
    by_cases hxy : x ≤ y
    · have hp : pos (y :: ys) x = 0 := by
        unfold pos
        rw [List.countP_eq_zero]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simp; omega
        · have := hr.1 z hz
          simp
          omega
      rw [if_pos hxy, hp]
      simp
    · have hp : pos (y :: ys) x = pos ys x + 1 := by
        unfold pos
        rw [List.countP_cons]
        simp
        omega
      rw [if_neg hxy, ih hr.2, hp]
      by_cases h : pos ys x < ys.length
      · simp [h]
      · simp [h]

lemma rowIns_inc {r : List ℕ} (hr : Inc r) (x : ℕ) : Inc (rowIns r x).1 := by
  rw [rowIns_eq r hr]
  have key := fun c hc => lt_of_lt_pos (x := x) hr (c := c) hc
  split_ifs with h
  · simp only [Inc, List.pairwise_iff_getElem, List.length_set, List.getElem_set]
    rw [Inc, List.pairwise_iff_getElem] at hr
    intro i j hi hj hij
    have hij' := hr i j hi hj hij
    have ki := key i hi
    by_cases h1 : pos r x = i
    · have h2 : pos r x ≠ j := by omega
      rw [if_pos h1, if_neg h2]
      have hpj := hr (pos r x) j h hj (by omega)
      have kp := key (pos r x) h
      have : ¬ r[pos r x] < x := fun hh => by have := kp.1 hh; omega
      omega
    · by_cases h2 : pos r x = j
      · rw [if_neg h1, if_pos h2]
        exact ki.2 (by omega)
      · rw [if_neg h1, if_neg h2]
        exact hij'
  · simp only [Inc, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
      forall_eq, true_and]
    refine ⟨hr, fun a ha => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem ha
    exact (key c hc).2 (by omega)

lemma rowIns_ne_nil (r : List ℕ) (x : ℕ) : (rowIns r x).1 ≠ [] := by
  cases r with
  | nil => simp [rowIns]
  | cons y ys => unfold rowIns; split_ifs <;> simp

/-- `B` lies below `A`: it is not longer and dominates `A` entrywise. -/
def Below (A B : List ℕ) : Prop :=
  B.length ≤ A.length ∧ ∀ c (hB : c < B.length) (hA : c < A.length), A[c] ≤ B[c]

/-- A tableau with nonempty strictly increasing rows, each lying below the previous one
(so columns are weakly increasing). -/
def Valid (T : List (List ℕ)) : Prop := (∀ r ∈ T, r ≠ [] ∧ Inc r) ∧ T.IsChain Below

/-- Insertion into a tableau; returns the new tableau and the row of the new cell. -/
def ins : List (List ℕ) → ℕ → List (List ℕ) × ℕ
  | [], x => ([[x]], 0)
  | r :: rs, x =>
    match (rowIns r x).2 with
    | none => ((rowIns r x).1 :: rs, 0)
    | some y => ((rowIns r x).1 :: (ins rs y).1, (ins rs y).2 + 1)

lemma rowIns_some {r : List ℕ} (hr : Inc r) {x y : ℕ} (h : (rowIns r x).2 = some y) :
    ∃ p, ∃ hp : p < r.length, (rowIns r x).1 = r.set p x ∧ r[p] = y ∧
      ∀ c (hc : c < r.length), r[c] < x ↔ c < p := by
  have key := fun c hc => lt_of_lt_pos (x := x) hr (c := c) hc
  rw [rowIns_eq r hr] at h ⊢
  split_ifs at h ⊢ with hp
  simp only [Option.some.injEq] at h
  exact ⟨pos r x, hp, rfl, h, key⟩

lemma rowIns_none {r : List ℕ} (hr : Inc r) {x : ℕ} (h : (rowIns r x).2 = none) :
    (rowIns r x).1 = r ++ [x] ∧ ∀ c (hc : c < r.length), r[c] < x := by
  have key := fun c hc => lt_of_lt_pos (x := x) hr (c := c) hc
  rw [rowIns_eq r hr] at h ⊢
  split_ifs at h ⊢ with hp
  all_goals first
    | (simp at h; done)
    | exact ⟨rfl, fun c hc => (key c hc).2 (by have := pos_le r x; omega)⟩

lemma rowIns_cases (r : List ℕ) (x : ℕ) :
    (rowIns r x).2 = none ∨ ∃ y, (rowIns r x).2 = some y := by
  cases (rowIns r x).2 <;> simp

lemma inc_lt {r : List ℕ} (hr : Inc r) {i j : ℕ} (hi : i < r.length) (hj : j < r.length)
    (hij : i < j) : r[i] < r[j] := by
  rw [Inc, List.pairwise_iff_getElem] at hr
  exact hr i j hi hj hij

lemma below_rowIns_none {A B : List ℕ} (hA : Inc A) (h : Below A B) {x : ℕ}
    (hx : (rowIns A x).2 = none) : Below (rowIns A x).1 B := by
  obtain ⟨e, -⟩ := rowIns_none hA hx
  rw [e]
  refine ⟨by simp; have := h.1; omega, fun c hB hA' => ?_⟩
  rw [List.getElem_append_left (by have := h.1; omega)]
  exact h.2 c hB _

lemma below_rowIns_some {A B : List ℕ} (hA : Inc A) (hB : Inc B) (h : Below A B) {x y : ℕ}
    (hx : (rowIns A x).2 = some y) : Below (rowIns A x).1 (rowIns B y).1 := by
  obtain ⟨p, hpA, eA, hy, keyA⟩ := rowIns_some hA hx
  have hxp : x ≤ y := by
    have := (keyA p hpA).not.2 (lt_irrefl _)
    omega
  rw [eA]
  rcases rowIns_cases B y with hB0 | ⟨z, hBz⟩
  · obtain ⟨eB, keyB⟩ := rowIns_none hB hB0
    rw [eB]
    -- `B` is entirely below `y`, so it is shorter than `p + 1`
    have hlen : B.length ≤ p := by
      by_contra hlt
      push Not at hlt
      have := h.2 p hlt hpA
      have := keyB p hlt
      omega
    refine ⟨by simp only [List.length_set, List.length_append, List.length_singleton]; omega,
      fun c hc1 hc2 => ?_⟩
    simp only [List.length_set, List.length_append, List.length_singleton] at hc1 hc2
    simp only [List.getElem_set]
    by_cases hcB : c < B.length
    · rw [List.getElem_append_left hcB]
      split_ifs with h1
      · subst h1
        omega
      · exact h.2 c hcB hc2
    · have hc : c = B.length := by omega
      subst hc
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      split_ifs with h1
      · omega
      · have := (keyA B.length hc2).2 (by omega)
        omega
  · obtain ⟨q, hqB, eB, hz, keyB⟩ := rowIns_some hB hBz
    rw [eB]
    have hqp : q ≤ p := by
      by_cases hpB : p < B.length
      · have := h.2 p hpB hpA
        by_contra hlt
        push Not at hlt
        have := (keyB p hpB).2 hlt
        omega
      · omega
    refine ⟨by simp only [List.length_set]; have := h.1; omega, fun c hc1 hc2 => ?_⟩
    simp only [List.length_set] at hc1 hc2
    simp only [List.getElem_set]
    by_cases h1 : p = c
    · by_cases h2 : q = c
      · rw [if_pos h1, if_pos h2]
        exact hxp
      · rw [if_pos h1, if_neg h2]
        subst h1
        have := h.2 p hc1 hc2
        omega
    · by_cases h2 : q = c
      · rw [if_neg h1, if_pos h2]
        subst h2
        have := (keyA q hc2).2 (by omega)
        omega
      · rw [if_neg h1, if_neg h2]
        exact h.2 c hc1 hc2

lemma below_rowIns_singleton {A : List ℕ} (hA : Inc A) {x y : ℕ}
    (hx : (rowIns A x).2 = some y) : Below (rowIns A x).1 [y] := by
  obtain ⟨p, hpA, eA, hy, keyA⟩ := rowIns_some hA hx
  have hxp : x ≤ y := by
    have := (keyA p hpA).not.2 (lt_irrefl _)
    omega
  rw [eA]
  refine ⟨by simp; omega, fun c hc1 hc2 => ?_⟩
  simp only [List.length_singleton] at hc1
  have hc : c = 0 := by omega
  subst hc
  simp only [List.getElem_set, List.getElem_singleton]
  split_ifs with h1
  · exact hxp
  · have := (keyA 0 (by omega)).2 (by omega)
    have := inc_lt hA (i := 0) (j := p) (by omega) hpA (by omega)
    omega

lemma ins_cons_none {r : List ℕ} {rs : List (List ℕ)} {x : ℕ} (h : (rowIns r x).2 = none) :
    ins (r :: rs) x = ((rowIns r x).1 :: rs, 0) := by
  simp only [ins, h]

lemma ins_cons_some {r : List ℕ} {rs : List (List ℕ)} {x y : ℕ} (h : (rowIns r x).2 = some y) :
    ins (r :: rs) x = ((rowIns r x).1 :: (ins rs y).1, (ins rs y).2 + 1) := by
  simp only [ins, h]

lemma ins_head (r : List ℕ) (rs : List (List ℕ)) (x : ℕ) :
    ∃ rest, (ins (r :: rs) x).1 = (rowIns r x).1 :: rest := by
  unfold ins
  split <;> exact ⟨_, rfl⟩

lemma valid_ins {T : List (List ℕ)} (hT : Valid T) (x : ℕ) : Valid (ins T x).1 := by
  induction T generalizing x with
  | nil =>
    refine ⟨?_, List.isChain_singleton _⟩
    simp [ins, Inc]
  | cons r rs ih =>
    obtain ⟨hrows, hchain⟩ := hT
    have hr := hrows r (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr'),
      hchain.tail⟩
    unfold ins
    split
    · rename_i hnone
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨rowIns_ne_nil _ _, rowIns_inc hr.2 _⟩
        · exact hrows r' (List.mem_cons_of_mem _ hr')
      · cases rs with
        | nil => exact List.isChain_singleton _
        | cons r₂ rs₂ =>
          rw [List.isChain_cons_cons] at hchain ⊢
          exact ⟨below_rowIns_none hr.2 hchain.1 hnone, hchain.2⟩
    · rename_i y hsome
      have ihy := ih hrs y
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨rowIns_ne_nil _ _, rowIns_inc hr.2 _⟩
        · exact ihy.1 r' hr'
      · cases rs with
        | nil =>
          simp only [ins]
          exact List.isChain_pair.2 (below_rowIns_singleton hr.2 hsome)
        | cons r₂ rs₂ =>
          obtain ⟨rest, hrest⟩ := ins_head r₂ rs₂ y
          have hr₂ := hrows r₂ (by simp)
          rw [List.isChain_cons_cons] at hchain
          rw [hrest] at ihy ⊢
          rw [List.isChain_cons_cons]
          exact ⟨below_rowIns_some hr.2 hr₂.2 hchain.1 hsome, ihy.2⟩

/-! ### Shapes -/

/-- Add one cell to row `k` of a shape (a new row if `k` is past the end). -/
def incAt : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | a :: as, 0 => (a + 1) :: as
  | a :: as, k + 1 => a :: incAt as k

/-- Append `i` at the end of row `k` (a new row if `k` is past the end). -/
def addAt : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], _, i => [[i]]
  | r :: rs, 0, i => (r ++ [i]) :: rs
  | r :: rs, k + 1, i => r :: addAt rs k i

lemma shape_addAt (Q : List (List ℕ)) (k i : ℕ) :
    (addAt Q k i).map List.length = incAt (Q.map List.length) k := by
  induction Q generalizing k with
  | nil => simp [addAt, incAt]
  | cons r rs ih => cases k <;> simp [addAt, incAt, ih]

lemma shape_ins {T : List (List ℕ)} (hT : Valid T) (x : ℕ) :
    (ins T x).1.map List.length = incAt (T.map List.length) (ins T x).2 := by
  induction T generalizing x with
  | nil => simp [ins, incAt]
  | cons r rs ih =>
    have hr := hT.1 r (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hT.1 r' (List.mem_cons_of_mem _ hr'), hT.2.tail⟩
    unfold ins
    split
    · rename_i hnone
      obtain ⟨e, -⟩ := rowIns_none hr.2 hnone
      simp [incAt, e]
    · rename_i y hsome
      obtain ⟨p, hp, e, -, -⟩ := rowIns_some hr.2 hsome
      simp [incAt, e, ih hrs y]

lemma ins_ne_nil (T : List (List ℕ)) (x : ℕ) : (ins T x).1 ≠ [] := by
  cases T with
  | nil => simp [ins]
  | cons r rs => unfold ins; split <;> simp

/-! ### The vertical strip lemma -/

lemma rowIns_some_of_le {r : List ℕ} (hr : Inc r) {x z : ℕ} (hz : z ∈ r) (hxz : x ≤ z) :
    ∃ y, (rowIns r x).2 = some y := by
  rcases rowIns_cases r x with h | h
  · obtain ⟨-, hlt⟩ := rowIns_none hr h
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hz
    have := hlt c hc
    omega
  · exact h

/-- Inserting `x` and then `x' ≤ x` creates the second new cell in a strictly lower row. -/
lemma row_lt_row_ins {T : List (List ℕ)} (hT : Valid T) {x x' : ℕ} (hx : x' ≤ x) :
    (ins T x).2 < (ins (ins T x).1 x').2 := by
  induction T generalizing x x' with
  | nil =>
    simp only [ins]
    have : rowIns [x] x' = ([x'], some x) := by simp [rowIns, hx]
    simp [this]
  | cons r rs ih =>
    have hr := hT.1 r (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hT.1 r' (List.mem_cons_of_mem _ hr'), hT.2.tail⟩
    have hr' : Inc (rowIns r x).1 := rowIns_inc hr.2 x
    rcases rowIns_cases r x with hnone | ⟨y, hsome⟩
    · obtain ⟨e, -⟩ := rowIns_none hr.2 hnone
      obtain ⟨y', hy'⟩ := rowIns_some_of_le hr' (z := x) (by rw [e]; simp) hx
      rw [ins_cons_none hnone, ins_cons_some hy']
      simp
    · obtain ⟨p, hp, e, hpy, keyA⟩ := rowIns_some hr.2 hsome
      have h1 := ins_cons_some (rs := rs) hsome
      have hxy : x ≤ y := by
        have := (keyA p hp).not.2 (lt_irrefl _)
        omega
      have hxmem : x ∈ (rowIns r x).1 := by rw [e]; exact List.mem_set hp x
      obtain ⟨y', hy'⟩ := rowIns_some_of_le hr' hxmem hx
      -- `y' ≤ y`
      have hyy : y' ≤ y := by
        obtain ⟨p', hp', e', hpy', key'⟩ := rowIns_some hr' hy'
        have hlen : (rowIns r x).1.length = r.length := by rw [e]; simp
        have hp'p : p' ≤ p := by
          by_contra hlt
          push Not at hlt
          have hpr : p < (rowIns r x).1.length := by omega
          have := (key' p hpr).2 hlt
          have h2 : (rowIns r x).1[p] = x := by simp [e]
          omega
        rw [← hpy']
        by_cases hpp : p' = p
        · subst hpp
          have h2 : (rowIns r x).1[p'] = x := by simp [e]
          rw [h2]
          exact hxy
        · have h2 : (rowIns r x).1[p'] = r[p'] := by
            simp only [e, List.getElem_set]
            rw [if_neg (Ne.symm hpp)]
          rw [h2]
          have := (keyA p' (by omega)).2 (by omega)
          omega
      rw [h1]
      show (ins rs y).2 + 1 < (ins ((rowIns r x).1 :: (ins rs y).1) x').2
      rw [ins_cons_some hy']
      have := ih hrs hyy
      omega

/-! ### Injectivity of insertion -/

lemma rowIns_inj {r u : List ℕ} (hr : Inc r) (hu : Inc u) {x y b : ℕ}
    (hrx : (rowIns r x).2 = some b) (huy : (rowIns u y).2 = some b)
    (h : (rowIns r x).1 = (rowIns u y).1) : r = u ∧ x = y := by
  obtain ⟨p, hp, e, hpb, keyA⟩ := rowIns_some hr hrx
  obtain ⟨q, hq, e', hqb, keyB⟩ := rowIns_some hu huy
  have hinc := rowIns_inc hr x
  rw [h] at hinc
  set r' := (rowIns u y).1 with hr'
  have hlen : r.length = u.length := by
    have h1 : r'.length = r.length := by rw [← h, e]; simp
    have h2 : r'.length = u.length := by rw [e']; simp
    omega
  -- characterise `p` (and `q`) inside `r'`
  have charp : ∀ c (hc : c < r'.length), r'[c] ≤ b ↔ c ≤ p := by
    intro c hc
    have hcr : c < r.length := by rw [← h, e] at hc; simpa using hc
    have : r'[c] = if p = c then x else r[c] := by
      simp only [← h, e, List.getElem_set]
    rw [this]
    have hxb : x ≤ b := by
      have := (keyA p hp).not.2 (lt_irrefl _)
      omega
    split_ifs with h1
    · subst h1; simp [hxb]
    · rcases lt_or_gt_of_ne h1 with h2 | h2
      · have := inc_lt hr hp hcr h2
        constructor <;> intro <;> omega
      · have := (keyA c hcr).2 h2
        constructor <;> intro <;> omega
  have charq : ∀ c (hc : c < r'.length), r'[c] ≤ b ↔ c ≤ q := by
    intro c hc
    have hcu : c < u.length := by rw [e'] at hc; simpa using hc
    have : r'[c] = if q = c then y else u[c] := by
      simp only [e', List.getElem_set]
    rw [this]
    have hyb : y ≤ b := by
      have := (keyB q hq).not.2 (lt_irrefl _)
      omega
    split_ifs with h1
    · subst h1; simp [hyb]
    · rcases lt_or_gt_of_ne h1 with h2 | h2
      · have := inc_lt hu hq hcu h2
        constructor <;> intro <;> omega
      · have := (keyB c hcu).2 h2
        constructor <;> intro <;> omega
  have hr'len : r'.length = r.length := by rw [← h, e]; simp
  have hpq : p = q := by
    have h1 := (charp p (by omega)).2 le_rfl
    have h2 := (charq p (by omega)).1 h1
    have h3 := (charq q (by omega)).2 le_rfl
    have h4 := (charp q (by omega)).1 h3
    omega
  subst hpq
  have hx : x = y := by
    have h1 : r'[p] = x := by simp [← h, e]
    have h2 : r'[p] = y := by simp [e']
    omega
  subst hx
  refine ⟨?_, rfl⟩
  have h1 : r = r'.set p b := by rw [← h, e, List.set_set, ← hpb, List.set_getElem_self]
  have h2 : u = r'.set p b := by rw [e', List.set_set, ← hqb, List.set_getElem_self]
  rw [h1, h2]

/-- Insertion is injective once the row of the new cell is known. -/
lemma ins_inj {T U : List (List ℕ)} (hT : Valid T) (hU : Valid U) {x y : ℕ}
    (h : ins T x = ins U y) : T = U ∧ x = y := by
  induction T generalizing U x y with
  | nil =>
    cases U with
    | nil => simp [ins] at h; exact ⟨rfl, h⟩
    | cons u us =>
      exfalso
      have hu := hU.1 u (List.mem_cons_self ..)
      simp only [ins] at h
      revert h
      unfold ins
      split
      · rename_i hnone
        obtain ⟨e, -⟩ := rowIns_none hu.2 hnone
        intro h
        have h2 := congrArg (fun p => (p.1.headD []).length) h
        simp [e] at h2
        exact hu.1 h2
      · intro h
        have := congrArg (fun p => p.2) h
        simp at this
  | cons r rs ih =>
    have hr := hT.1 r (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hT.1 r' (List.mem_cons_of_mem _ hr'), hT.2.tail⟩
    cases U with
    | nil =>
      exfalso
      revert h
      unfold ins
      split
      · rename_i hnone
        obtain ⟨e, -⟩ := rowIns_none hr.2 hnone
        intro h
        have h2 := congrArg (fun p => (p.1.headD []).length) h
        simp [e] at h2
        exact hr.1 h2
      · intro h
        have := congrArg (fun p => p.2) h
        simp at this
    | cons u us =>
      have hu := hU.1 u (List.mem_cons_self ..)
      have hus : Valid us := ⟨fun r' hr' => hU.1 r' (List.mem_cons_of_mem _ hr'), hU.2.tail⟩
      revert h
      unfold ins
      rcases rowIns_cases r x with hrn | ⟨b, hrb⟩ <;> rcases rowIns_cases u y with hun | ⟨b', hub⟩
      · rw [hrn, hun]
        intro h
        simp only [Prod.mk.injEq, List.cons.injEq] at h
        obtain ⟨⟨h1, h2⟩, -⟩ := h
        obtain ⟨e1, -⟩ := rowIns_none hr.2 hrn
        obtain ⟨e2, -⟩ := rowIns_none hu.2 hun
        rw [e1, e2] at h1
        obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
        simp only [List.cons.injEq, and_true] at h4
        exact ⟨by rw [h3, h2], h4⟩
      · rw [hrn, hub]
        intro h
        have := congrArg (fun p => p.2) h
        simp at this
      · rw [hrb, hun]
        intro h
        have := congrArg (fun p => p.2) h
        simp at this
      · rw [hrb, hub]
        intro h
        simp only [Prod.mk.injEq, List.cons.injEq, add_left_inj] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        obtain ⟨hrsus, hbb⟩ := ih hrs hus (Prod.ext h2 h3)
        subst hbb
        obtain ⟨hru, hxy⟩ := rowIns_inj hr.2 hu.2 hrb hub h1
        exact ⟨by rw [hru, hrsus], hxy⟩

/-! ### RSK -/

/-- One RSK step: insert the column index `j` into `P` and record the row index `i` in `Q`. -/
def step (PQ : List (List ℕ) × List (List ℕ)) (ij : ℕ × ℕ) : List (List ℕ) × List (List ℕ) :=
  ((ins PQ.1 ij.2).1, addAt PQ.2 (ins PQ.1 ij.2).2 ij.1)

/-- RSK of a two-line array. -/
def rsk (w : List (ℕ × ℕ)) : List (List ℕ) × List (List ℕ) := w.foldl step ([], [])

lemma rsk_snoc (v : List (ℕ × ℕ)) (ij : ℕ × ℕ) : rsk (v ++ [ij]) = step (rsk v) ij := by
  simp [rsk, List.foldl_append]

/-- The order of a two-line array: rows weakly increasing, and columns weakly decreasing within
a row. -/
def ArrLE (p p' : ℕ × ℕ) : Prop := p.1 < p'.1 ∨ (p.1 = p'.1 ∧ p'.2 ≤ p.2)

lemma isChain_ge_of_valid {T : List (List ℕ)} (hT : Valid T) :
    (T.map List.length).IsChain (· ≥ ·) := by
  obtain ⟨-, h⟩ := hT
  induction T with
  | nil => simp
  | cons r rs ih =>
    cases rs with
    | nil => simp
    | cons r₂ rs₂ =>
      rw [List.isChain_cons_cons] at h
      simp only [List.map_cons, List.isChain_cons_cons]
      exact ⟨h.1.1, by simpa using ih h.2⟩

lemma below_append {A B : List ℕ} (h : Below A B) (i : ℕ) : Below (A ++ [i]) B :=
  ⟨by simp; have := h.1; omega, fun c hB hA => by
    rw [List.getElem_append_left (by have := h.1; omega)]; exact h.2 c hB _⟩

lemma below_append_right {A B : List ℕ} (h : Below A B) {i : ℕ} (hlen : B.length < A.length)
    (hi : ∀ z ∈ A, z ≤ i) : Below A (B ++ [i]) := by
  refine ⟨by simp; omega, fun c hB hA => ?_⟩
  simp only [List.length_append, List.length_singleton] at hB
  by_cases hc : c < B.length
  · rw [List.getElem_append_left hc]
    exact h.2 c hc hA
  · have : c = B.length := by omega
    subst this
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact hi _ (List.getElem_mem _)

lemma inc_append {r : List ℕ} (hr : Inc r) {i : ℕ} (hi : ∀ z ∈ r, z < i) : Inc (r ++ [i]) := by
  simp only [Inc, List.pairwise_append, List.pairwise_singleton, List.mem_singleton,
    forall_eq, true_and]
  exact ⟨hr, hi⟩

/-- Recording a new cell keeps the recording tableau valid. -/
lemma valid_addAt {Q : List (List ℕ)} (hQ : Valid Q) {k i : ℕ}
    (hle : ∀ r ∈ Q, ∀ z ∈ r, z ≤ i) (hrow : ∀ (h : k < Q.length), ∀ z ∈ Q[k], z < i)
    (hshape : ((addAt Q k i).map List.length).IsChain (· ≥ ·)) : Valid (addAt Q k i) := by
  induction Q generalizing k with
  | nil =>
    refine ⟨?_, List.isChain_singleton _⟩
    simp [addAt, Inc]
  | cons r rs ih =>
    have hr := hQ.1 r (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hQ.1 r' (List.mem_cons_of_mem _ hr'), hQ.2.tail⟩
    cases k with
    | zero =>
      simp only [addAt]
      have hri : ∀ z ∈ r, z < i := hrow (by simp)
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨by simp, inc_append hr.2 hri⟩
        · exact hQ.1 r' (List.mem_cons_of_mem _ hr')
      · cases rs with
        | nil => exact List.isChain_singleton _
        | cons r₂ rs₂ =>
          have h := hQ.2
          rw [List.isChain_cons_cons] at h ⊢
          exact ⟨below_append h.1 i, h.2⟩
    | succ k =>
      simp only [addAt] at hshape ⊢
      have ih' := ih hrs (fun r' hr' => hle r' (List.mem_cons_of_mem _ hr'))
        (fun h z hz => hrow (by simp; omega) z (by simpa using hz)) (by
          simp only [List.map_cons] at hshape
          exact hshape.tail)
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact hr
        · exact ih'.1 r' hr'
      · cases rs with
        | nil =>
          simp only [addAt]
          refine List.isChain_pair.2 ⟨by simp; exact List.length_pos_of_ne_nil hr.1,
            fun c hB hA => ?_⟩
          simp only [List.length_singleton] at hB
          have : c = 0 := by omega
          subst this
          exact hle r (List.mem_cons_self ..) _ (List.getElem_mem _)
        | cons r₂ rs₂ =>
          have h := hQ.2
          rw [List.isChain_cons_cons] at h
          cases k with
          | zero =>
            simp only [addAt] at ih' hshape ⊢
            rw [List.isChain_cons_cons]
            refine ⟨below_append_right h.1 ?_ (hle r (List.mem_cons_self ..)), ih'.2⟩
            simp only [List.map_cons, List.length_append, List.length_singleton,
              List.isChain_cons_cons] at hshape
            omega
          | succ k =>
            simp only [addAt] at ih' ⊢
            rw [List.isChain_cons_cons]
            exact ⟨h.1, ih'.2⟩

/-- The invariant of RSK on a sorted array, after the step `(i, j)` that created a cell in row
`k`. -/
def Inv (P Q : List (List ℕ)) (i j k : ℕ) : Prop :=
  Valid P ∧ Valid Q ∧ P.map List.length = Q.map List.length ∧
    (∀ r ∈ Q, ∀ z ∈ r, z ≤ i) ∧
    (∀ k' (h : k' < Q.length), i ∈ Q[k'] → k' ≤ k) ∧
    (∃ (h : k < Q.length), i ∈ Q[k]) ∧
    ∃ T, Valid T ∧ ins T j = (P, k)

lemma mem_addAt_self (Q : List (List ℕ)) {k : ℕ} (hk : k ≤ Q.length) (i : ℕ) :
    ∃ (h : k < (addAt Q k i).length), i ∈ (addAt Q k i)[k] := by
  induction Q generalizing k with
  | nil =>
    have : k = 0 := by simpa using hk
    subst this
    simp [addAt]
  | cons r rs ih =>
    cases k with
    | zero => simp [addAt]
    | succ k =>
      obtain ⟨h, hm⟩ := ih (k := k) (by simpa using hk)
      exact ⟨by simp [addAt]; omega, by simpa [addAt] using hm⟩

lemma mem_addAt {Q : List (List ℕ)} {k i : ℕ} {k' : ℕ} (h' : k' < (addAt Q k i).length)
    {z : ℕ} (hz : z ∈ (addAt Q k i)[k']) :
    (z = i ∧ k' = min k Q.length) ∨ ∃ (h : k' < Q.length), z ∈ Q[k'] := by
  induction Q generalizing k k' with
  | nil =>
    have hk' : k' = 0 := by simp [addAt] at h'; omega
    subst hk'
    simp [addAt] at hz
    left
    exact ⟨hz, by simp⟩
  | cons r rs ih =>
    cases k with
    | zero =>
      cases k' with
      | zero =>
        simp only [addAt, List.getElem_cons_zero, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | hz
        · right; exact ⟨by simp, by simpa using hz⟩
        · left; exact ⟨hz, by simp⟩
      | succ k' =>
        right
        simp only [addAt, List.length_cons] at h' hz
        exact ⟨by simp; omega, by simpa using hz⟩
    | succ k =>
      cases k' with
      | zero =>
        right
        simp only [addAt, List.getElem_cons_zero] at hz
        exact ⟨by simp, by simpa using hz⟩
      | succ k' =>
        simp only [addAt, List.length_cons] at h' hz
        rcases ih (k := k) (k' := k') (by omega) hz with ⟨h1, h2⟩ | ⟨h, hz'⟩
        · left
          refine ⟨h1, ?_⟩
          simp only [List.length_cons]
          omega
        · right
          exact ⟨by simp; omega, by simpa using hz'⟩

lemma length_addAt (Q : List (List ℕ)) (k i : ℕ) :
    (addAt Q k i).length = if k < Q.length then Q.length else Q.length + 1 := by
  induction Q generalizing k with
  | nil => simp [addAt]
  | cons r rs ih =>
    cases k with
    | zero => simp [addAt]
    | succ k => simp only [addAt, List.length_cons, ih]; split_ifs <;> omega

lemma ins_row_le (T : List (List ℕ)) (x : ℕ) : (ins T x).2 ≤ T.length := by
  induction T generalizing x with
  | nil => simp [ins]
  | cons r rs ih =>
    unfold ins
    split
    · simp
    · simp only [List.length_cons]; have := ih ‹_›; omega

lemma inv_step {P Q : List (List ℕ)} {i₀ j₀ k₀ : ℕ} (hI : Inv P Q i₀ j₀ k₀) {i j : ℕ}
    (hij : ArrLE (i₀, j₀) (i, j)) :
    Inv (step (P, Q) (i, j)).1 (step (P, Q) (i, j)).2 i j (ins P j).2 := by
  obtain ⟨hP, hQ, hsh, hle, hocc, -, T, hT, hTP⟩ := hI
  simp only [step]
  set k := (ins P j).2 with hk
  have hPlen : P.length = Q.length := by
    have := congrArg List.length hsh; simpa using this
  have hkle : k ≤ Q.length := by rw [← hPlen]; exact ins_row_le P j
  -- the new row is strictly below every row containing `i₀ = i`
  have hstrip : i₀ = i → k₀ < k := by
    intro hii
    rcases hij with h | ⟨-, hj⟩
    · omega
    · have := row_lt_row_ins hT hj
      rw [hTP] at this
      exact this
  have hrowk : ∀ (h : k < Q.length), ∀ z ∈ Q[k], z < i := by
    intro h z hz
    have := hle _ (List.getElem_mem _) z hz
    rcases hij with h1 | ⟨h1, -⟩
    · omega
    · subst h1
      rcases lt_or_eq_of_le this with h2 | h2
      · exact h2
      · subst h2
        have := hocc k h hz
        have := hstrip rfl
        omega
  have hshP := shape_ins hP j
  have hshQ := shape_addAt Q k i
  have hshape : (addAt Q k i).map List.length = (ins P j).1.map List.length := by
    rw [hshQ, hshP, hsh]
  refine ⟨valid_ins hP j, valid_addAt hQ (fun r hr z hz => ?_) hrowk ?_, hshape.symm, ?_, ?_,
    ?_, P, hP, rfl⟩
  · have := hle r hr z hz
    rcases hij with h1 | ⟨h1, -⟩ <;> omega
  · rw [hshape]
    exact isChain_ge_of_valid (valid_ins hP j)
  · intro r hr z hz
    obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hr
    rcases mem_addAt hk' hz with ⟨rfl, -⟩ | ⟨h, hz'⟩
    · exact le_rfl
    · have := hle _ (List.getElem_mem _) z hz'
      rcases hij with h1 | ⟨h1, -⟩ <;> omega
  · intro k' hk' hz
    rcases mem_addAt hk' hz with ⟨-, h2⟩ | ⟨h, hz'⟩
    · omega
    · rcases hij with h1 | ⟨h1, -⟩
      · have := hle _ (List.getElem_mem _) i hz'
        omega
      · subst h1
        have := hocc k' h hz'
        have := hstrip rfl
        omega
  · exact mem_addAt_self Q hkle i

lemma rsk_inv (v : List (ℕ × ℕ)) (i j : ℕ) (hw : (v ++ [(i, j)]).Pairwise ArrLE) :
    Inv (rsk (v ++ [(i, j)])).1 (rsk (v ++ [(i, j)])).2 i j (ins (rsk v).1 j).2 := by
  induction v using List.reverseRecOn generalizing i j with
  | nil =>
    simp only [List.nil_append, rsk, List.foldl_cons, List.foldl_nil, step, ins, addAt]
    refine ⟨⟨by simp [Inc], List.isChain_singleton _⟩, ⟨by simp [Inc], List.isChain_singleton _⟩,
      rfl, by simp, by simp, by simp, [], ⟨by simp, List.isChain_nil⟩, rfl⟩
  | append_singleton u ij₀ ih =>
    obtain ⟨i₀, j₀⟩ := ij₀
    have hu : (u ++ [(i₀, j₀)]).Pairwise ArrLE := by
      rw [List.append_assoc] at hw
      exact List.Pairwise.sublist (by simp) hw
    have hle : ArrLE (i₀, j₀) (i, j) := by
      rw [List.pairwise_append] at hw
      exact hw.2.2 _ (by simp) _ (by simp)
    have h := inv_step (ih i₀ j₀ hu) hle
    rw [rsk_snoc (u ++ [(i₀, j₀)])]
    exact h

lemma valid_rsk_fst (w : List (ℕ × ℕ)) : Valid (rsk w).1 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨by simp [rsk], List.isChain_nil⟩
  | append_singleton v ij ih =>
    rw [rsk_snoc]
    exact valid_ins ih _

lemma shape_rsk (w : List (ℕ × ℕ)) : (rsk w).1.map List.length = (rsk w).2.map List.length := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk]
  | append_singleton v ij ih =>
    rw [rsk_snoc]
    simp only [step]
    rw [shape_ins (valid_rsk_fst v), shape_addAt, ih]

lemma addAt_inj {A B : List (List ℕ)} (hsh : A.map List.length = B.map List.length) {k i : ℕ}
    (h : addAt A k i = addAt B k i) : A = B := by
  induction A generalizing B k with
  | nil => cases B with
    | nil => rfl
    | cons b bs => simp at hsh
  | cons a as ih =>
    cases B with
    | nil => simp at hsh
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hsh
      cases k with
      | zero =>
        simp only [addAt, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        rw [List.append_inj' h1 rfl |>.1, h2]
      | succ k =>
        simp only [addAt, List.cons.injEq] at h
        rw [h.1, ih hsh.2 h.2]

lemma rsk_ne_nil {v : List (ℕ × ℕ)} {ij : ℕ × ℕ} : (rsk (v ++ [ij])).2 ≠ [] := by
  rw [rsk_snoc]
  simp only [step]
  cases (rsk v).2 with
  | nil => simp [addAt]
  | cons r rs => cases (ins (rsk v).1 ij.2).2 <;> simp [addAt]

/-- **RSK is injective** on sorted two-line arrays. -/
theorem rsk_injective {w w' : List (ℕ × ℕ)} (hw : w.Pairwise ArrLE) (hw' : w'.Pairwise ArrLE)
    (h : rsk w = rsk w') : w = w' := by
  induction w using List.reverseRecOn generalizing w' with
  | nil =>
    induction w' using List.reverseRecOn with
    | nil => rfl
    | append_singleton v' ij' _ =>
      exfalso
      have := congrArg Prod.snd h
      simp only [rsk, List.foldl_nil] at this
      exact rsk_ne_nil this.symm
  | append_singleton v ij ih =>
    induction w' using List.reverseRecOn with
    | nil =>
      exfalso
      have := congrArg Prod.snd h
      simp only [rsk, List.foldl_nil] at this
      exact rsk_ne_nil this
    | append_singleton v' ij' _ =>
      obtain ⟨i, j⟩ := ij
      obtain ⟨i', j'⟩ := ij'
      have hv : v.Pairwise ArrLE := List.Pairwise.sublist (by simp) hw
      have hv' : v'.Pairwise ArrLE := List.Pairwise.sublist (by simp) hw'
      obtain ⟨-, -, -, hle, hocc, ⟨hk, hmem⟩, -⟩ := rsk_inv v i j hw
      obtain ⟨-, -, -, hle', hocc', ⟨hk', hmem'⟩, -⟩ := rsk_inv v' i' j' hw'
      have hQeq := congrArg Prod.snd h
      have hmem2 := List.getElem_of_eq hQeq hk ▸ hmem
      rw [hQeq] at hle hocc hk
      clear hmem
      -- the last row index `i` is the largest entry of `Q`
      have hii : i = i' := by
        have h1 := hle' _ (List.getElem_mem _) i hmem2
        have h2 := hle _ (List.getElem_mem _) i' hmem'
        omega
      subst hii
      -- the last new cell is the lowest row containing `i`
      have hkk : (ins (rsk v).1 j).2 = (ins (rsk v').1 j').2 := by
        have h1 := hocc' _ hk hmem2
        have h2 := hocc _ hk' hmem'
        omega
      rw [rsk_snoc, rsk_snoc] at h
      simp only [step, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hP, hj⟩ := ins_inj (valid_rsk_fst v) (valid_rsk_fst v') (Prod.ext h1 hkk)
      subst hj
      have hsh : (rsk v).2.map List.length = (rsk v').2.map List.length := by
        rw [← shape_rsk, ← shape_rsk, hP]
      rw [hkk] at h2
      have hQ := addAt_inj hsh h2
      have := ih hv hv' (Prod.ext hP hQ)
      rw [this]

/-! ### The first row and increasing subsequences -/

lemma headD_ins (T : List (List ℕ)) (x : ℕ) :
    (ins T x).1.headD [] = (rowIns (T.headD []) x).1 := by
  cases T with
  | nil => simp [ins, rowIns]
  | cons r rs => unfold ins; split <;> simp

/-- The insertion tableau of a word. -/
def insTab (u : List ℕ) : List (List ℕ) := u.foldl (fun T x => (ins T x).1) []

lemma insTab_snoc (u : List ℕ) (x : ℕ) : insTab (u ++ [x]) = (ins (insTab u) x).1 := by
  simp [insTab, List.foldl_append]

lemma valid_insTab (u : List ℕ) : Valid (insTab u) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨by simp [insTab], List.isChain_nil⟩
  | append_singleton v y ihv => rw [insTab_snoc]; exact valid_ins ihv y

lemma fst_rsk (w : List (ℕ × ℕ)) : (rsk w).1 = insTab (w.map Prod.snd) := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk, insTab]
  | append_singleton v ij ih =>
    rw [rsk_snoc, List.map_append, List.map_singleton, insTab_snoc, ← ih]; rfl

lemma le_last_of_pairwise {s : List ℕ} (hs : s.Pairwise (· < ·)) {a : ℕ}
    (ha : s.getLast? = some a) : ∀ z ∈ s, z ≤ a := by
  induction s using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton t b _ =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at ha
    subst ha
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · rw [List.pairwise_append] at hs
      exact (hs.2.2 z hz _ (by simp)).le
    · simp at hz; omega

lemma inc_headD {T : List (List ℕ)} (hT : Valid T) : Inc (T.headD []) := by
  cases T with
  | nil => simp [Inc]
  | cons r₀ rs => exact (hT.1 r₀ (by simp)).2

/-- Patience sorting: the `c`-th entry of the first row ends a strictly increasing subsequence
of length `c + 1`. -/
lemma patience (u : List ℕ) :
    ∀ c (hc : c < ((insTab u).headD []).length),
      ∃ s : List ℕ, s.Sublist u ∧ s.Pairwise (· < ·) ∧ s.length = c + 1 ∧
        s.getLast? = some (((insTab u).headD [])[c]) := by
  induction u using List.reverseRecOn with
  | nil => simp [insTab]
  | append_singleton u x ih =>
    have hr : Inc ((insTab u).headD []) := inc_headD (valid_insTab u)
    have ext : ∀ p (hp : p ≤ ((insTab u).headD []).length),
        (p = 0 ∨ ∃ (h : p - 1 < ((insTab u).headD []).length),
          ((insTab u).headD [])[p - 1] < x) →
        ∃ s : List ℕ, s.Sublist (u ++ [x]) ∧ s.Pairwise (· < ·) ∧ s.length = p + 1 ∧
          s.getLast? = some x := by
      intro p hp hcase
      rcases Nat.eq_zero_or_pos p with h0 | hpos
      · subst h0
        exact ⟨[x], by simp, by simp, rfl, rfl⟩
      · rcases hcase with h0 | ⟨h, hlt⟩
        · omega
        obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih (p - 1) h
        refine ⟨s ++ [x], hs1.append (List.Sublist.refl _), ?_, by simp; omega, by simp⟩
        rw [List.pairwise_append]
        refine ⟨hs2, by simp, fun z hz y hy => ?_⟩
        simp at hy
        subst hy
        have := le_last_of_pairwise hs2 hs4 z hz
        omega
    have hhd : (insTab (u ++ [x])).headD [] = (rowIns ((insTab u).headD []) x).1 := by
      rw [insTab_snoc, headD_ins]
    intro c hc
    simp only [hhd] at hc ⊢
    rcases rowIns_cases ((insTab u).headD []) x with hnone | ⟨y, hsome⟩
    · obtain ⟨e, hlt⟩ := rowIns_none hr hnone
      simp only [e, List.length_append, List.length_singleton] at hc ⊢
      by_cases hcr : c < ((insTab u).headD []).length
      · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih c hcr
        refine ⟨s, hs1.trans (List.sublist_append_left _ _), hs2, hs3, ?_⟩
        rw [List.getElem_append_left hcr]
        exact hs4
      · have hc' : c = ((insTab u).headD []).length := by omega
        subst hc'
        obtain ⟨s, hs⟩ := ext _ le_rfl (by
          rcases Nat.eq_zero_or_pos ((insTab u).headD []).length with h | h
          · left; exact h
          · right; exact ⟨by omega, hlt _ _⟩)
        refine ⟨s, hs.1, hs.2.1, hs.2.2.1, ?_⟩
        rw [List.getElem_append_right le_rfl]
        simpa using hs.2.2.2
    · obtain ⟨p, hp, e, hpy, keyA⟩ := rowIns_some hr hsome
      simp only [e, List.length_set] at hc ⊢
      by_cases hcp : c = p
      · subst hcp
        obtain ⟨s, hs⟩ := ext c hp.le (by
          rcases Nat.eq_zero_or_pos c with h | h
          · left; exact h
          · right; exact ⟨by omega, (keyA (c - 1) (by omega)).2 (by omega)⟩)
        refine ⟨s, hs.1, hs.2.1, hs.2.2.1, ?_⟩
        simp only [List.getElem_set_self]
        exact hs.2.2.2
      · obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih c hc
        refine ⟨s, hs1.trans (List.sublist_append_left _ _), hs2, hs3, ?_⟩
        rw [List.getElem_set_ne (Ne.symm hcp)]
        exact hs4

/-- If every strictly increasing subsequence of the column word has length at most `M`, every
row of `P` has length at most `M`. -/
theorem length_le_of_lis {w : List (ℕ × ℕ)} {M : ℕ}
    (hM : ∀ s : List ℕ, s.Sublist (w.map Prod.snd) → s.Pairwise (· < ·) → s.length ≤ M) :
    ∀ r ∈ (rsk w).1, r.length ≤ M := by
  rw [fst_rsk]
  have hT := valid_insTab (w.map Prod.snd)
  have hhead : ((insTab (w.map Prod.snd)).headD []).length ≤ M := by
    rcases Nat.eq_zero_or_pos ((insTab (w.map Prod.snd)).headD []).length with h | h
    · omega
    · obtain ⟨s, hs1, hs2, hs3, -⟩ :=
        patience (w.map Prod.snd) (((insTab (w.map Prod.snd)).headD []).length - 1) (by omega)
      have := hM s hs1 hs2
      omega
  intro r hr
  have hch := isChain_ge_of_valid hT
  generalize insTab (w.map Prod.snd) = T at hr hhead hch
  cases T with
  | nil => simp at hr
  | cons r₀ rs =>
    simp only [List.headD_cons] at hhead
    have := List.isChain_iff_pairwise.1 hch
    rcases List.mem_cons.1 hr with h | h
    · subst h; exact hhead
    · simp only [List.map_cons, List.pairwise_cons] at this
      have := this.1 r.length (List.mem_map_of_mem h)
      omega

end ZetaLis.RSK
