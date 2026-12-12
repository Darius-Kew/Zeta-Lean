import ZetaLis.D1.RSK

/-!
# Columns of tableaux, entries and sizes (towards (D1))

* `ZetaLis.RSK.eq_of_countP`: a valid tableau is determined by the numbers of times each value
  occurs in each column.
* `ZetaLis.RSK.lt_of_mem_rsk_fst`, `ZetaLis.RSK.lt_of_mem_rsk_snd`: bounds on the entries of the
  RSK tableaux.
* `ZetaLis.RSK.sum_length_rsk`: the RSK tableaux have as many cells as the array has entries.
-/

namespace ZetaLis.RSK

lemma below_trans {A B C : List ℕ} (h1 : Below A B) (h2 : Below B C) : Below A C :=
  ⟨h2.1.trans h1.1, fun c hC hA =>
    (h1.2 c (by have := h2.1; omega) hA).trans (h2.2 c hC (by have := h2.1; omega))⟩

instance : Trans Below Below Below := ⟨below_trans⟩

lemma pairwise_below {T : List (List ℕ)} (hT : Valid T) : T.Pairwise Below :=
  hT.2.pairwise

/-- Column `l` of a tableau, from top to bottom. -/
def col (T : List (List ℕ)) (l : ℕ) : List ℕ := T.filterMap (·[l]?)

lemma getElem?_col {T : List (List ℕ)} (hT : T.Pairwise Below) (l k : ℕ) :
    (col T l)[k]? = T[k]?.bind (·[l]?) := by
  induction T generalizing k with
  | nil => simp [col]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hT
    by_cases hl : l < r.length
    · have : col (r :: rs) l = r[l] :: col rs l := by
        simp [col, List.getElem?_eq_getElem hl]
      rw [this]
      cases k with
      | zero => simp [List.getElem?_eq_getElem hl]
      | succ k => simp [ih hT.2]
    · have hnil : col rs l = [] := by
        rw [col, List.filterMap_eq_nil_iff]
        intro B hB
        have := (hT.1 B hB).1
        exact List.getElem?_eq_none (by omega)
      have : col (r :: rs) l = [] := by
        simp only [col, List.filterMap_cons, List.getElem?_eq_none (by omega : r.length ≤ l)]
        exact hnil
      rw [this]
      cases k with
      | zero => simp [List.getElem?_eq_none (by omega : r.length ≤ l)]
      | succ k =>
        simp only [List.getElem?_nil, List.getElem?_cons_succ]
        cases h : rs[k]? with
        | none => rfl
        | some B =>
          have hB := hT.1 B (List.mem_of_getElem? h)
          simp only [Option.bind_some]
          exact (List.getElem?_eq_none (by have := hB.1; omega)).symm

lemma col_pairwise {T : List (List ℕ)} (hT : T.Pairwise Below) (l : ℕ) :
    (col T l).Pairwise (· ≤ ·) := by
  induction T with
  | nil => simp [col]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hT
    by_cases hl : l < r.length
    · have : col (r :: rs) l = r[l] :: col rs l := by
        simp [col, List.getElem?_eq_getElem hl]
      rw [this, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hT.2⟩
      obtain ⟨B, hB, hBz⟩ := List.mem_filterMap.1 hz
      have hb := hT.1 B hB
      have hlB : l < B.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hBz
        simp at hBz
      rw [List.getElem?_eq_getElem hlB, Option.some.injEq] at hBz
      rw [← hBz]
      exact hb.2 l hlB hl
    · have : col (r :: rs) l = col rs l := by
        simp [col, List.getElem?_eq_none (by omega : r.length ≤ l)]
      rw [this]
      exact ih hT.2

lemma count_col (T : List (List ℕ)) (l q : ℕ) :
    (col T l).count q = T.countP (fun r => decide (r[l]? = some q)) := by
  induction T with
  | nil => simp [col]
  | cons r rs ih =>
    rw [List.countP_cons, ← ih]
    simp only [col, List.filterMap_cons]
    cases r[l]? with
    | none => simp
    | some z => by_cases h : z = q <;> simp [h]

/-- **A valid tableau is determined by its column contents.** -/
theorem eq_of_countP {T U : List (List ℕ)} (hT : Valid T) (hU : Valid U)
    (h : ∀ l q : ℕ, T.countP (fun r => decide (r[l]? = some q)) =
      U.countP (fun r => decide (r[l]? = some q))) :
    T = U := by
  have hcol : ∀ l, col T l = col U l := by
    intro l
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (col_pairwise (pairwise_below hT) l) (col_pairwise (pairwise_below hU) l) ?_
    rw [List.perm_iff_count]
    intro q
    rw [count_col, count_col, h]
  have hk : ∀ k l : ℕ, T[k]?.bind (·[l]?) = U[k]?.bind (·[l]?) := by
    intro k l
    rw [← getElem?_col (pairwise_below hT), ← getElem?_col (pairwise_below hU), hcol]
  apply List.ext_getElem?
  intro k
  have h0 := hk k 0
  cases hTk : T[k]? with
  | none =>
    cases hUk : U[k]? with
    | none => rfl
    | some u =>
      exfalso
      have hu := (hU.1 u (List.mem_of_getElem? hUk)).1
      rw [hTk, hUk] at h0
      cases u with
      | nil => exact hu rfl
      | cons x xs => simp at h0
  | some r =>
    cases hUk : U[k]? with
    | none =>
      exfalso
      have hr := (hT.1 r (List.mem_of_getElem? hTk)).1
      rw [hTk, hUk] at h0
      cases r with
      | nil => exact hr rfl
      | cons x xs => simp at h0
    | some u =>
      congr 1
      apply List.ext_getElem?
      intro l
      have := hk k l
      rw [hTk, hUk] at this
      simpa using this

/-! ### Entries -/

lemma mem_rowIns {r : List ℕ} (hr : Inc r) {x z : ℕ} (hz : z ∈ (rowIns r x).1) :
    z ∈ r ∨ z = x := by
  rcases rowIns_cases r x with h | ⟨y, h⟩
  · obtain ⟨e, -⟩ := rowIns_none hr h
    rw [e] at hz
    simpa using hz
  · obtain ⟨p, hp, e, -, -⟩ := rowIns_some hr h
    rw [e] at hz
    exact List.mem_or_eq_of_mem_set hz

lemma mem_rowIns_bump {r : List ℕ} (hr : Inc r) {x y : ℕ} (h : (rowIns r x).2 = some y) :
    y ∈ r := by
  obtain ⟨p, hp, -, rfl, -⟩ := rowIns_some hr h
  exact List.getElem_mem _

/-- The entries of `ins T x` are entries of `T` or `x`. -/
lemma mem_ins {T : List (List ℕ)} (hT : Valid T) {x : ℕ} {r : List ℕ} (hr : r ∈ (ins T x).1)
    {z : ℕ} (hz : z ∈ r) : (∃ r' ∈ T, z ∈ r') ∨ z = x := by
  induction T generalizing x r with
  | nil =>
    simp only [ins, List.mem_singleton] at hr
    subst hr
    simp at hz
    exact Or.inr hz
  | cons r₀ rs ih =>
    have hr₀ := hT.1 r₀ (List.mem_cons_self ..)
    have hrs : Valid rs := ⟨fun r' hr' => hT.1 r' (List.mem_cons_of_mem _ hr'), hT.2.tail⟩
    rcases rowIns_cases r₀ x with h | ⟨y, h⟩
    · rw [ins_cons_none h] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rcases mem_rowIns hr₀.2 hz with h1 | h1
        · exact Or.inl ⟨r₀, List.mem_cons_self .., h1⟩
        · exact Or.inr h1
      · exact Or.inl ⟨r, List.mem_cons_of_mem _ hr, hz⟩
    · rw [ins_cons_some h] at hr
      rcases List.mem_cons.1 hr with rfl | hr
      · rcases mem_rowIns hr₀.2 hz with h1 | h1
        · exact Or.inl ⟨r₀, List.mem_cons_self .., h1⟩
        · exact Or.inr h1
      · rcases ih hrs hr hz with ⟨r', hr', h1⟩ | h1
        · exact Or.inl ⟨r', List.mem_cons_of_mem _ hr', h1⟩
        · subst h1
          exact Or.inl ⟨r₀, List.mem_cons_self .., mem_rowIns_bump hr₀.2 h⟩

lemma lt_of_mem_rsk_fst {w : List (ℕ × ℕ)} {n : ℕ} (hw : ∀ p ∈ w, p.2 < n) :
    ∀ r ∈ (rsk w).1, ∀ z ∈ r, z < n := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk]
  | append_singleton v ij ih =>
    have ih' := ih fun p hp => hw p (by simp [hp])
    rw [rsk_snoc]
    intro r hr z hz
    rcases mem_ins (valid_rsk_fst v) hr hz with ⟨r', hr', h1⟩ | h1
    · exact ih' r' hr' z h1
    · subst h1
      exact hw ij (by simp)

lemma lt_of_mem_rsk_snd {w : List (ℕ × ℕ)} {n : ℕ} (hw : ∀ p ∈ w, p.1 < n) :
    ∀ r ∈ (rsk w).2, ∀ z ∈ r, z < n := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk]
  | append_singleton v ij ih =>
    have ih' := ih fun p hp => hw p (by simp [hp])
    rw [rsk_snoc]
    intro r hr z hz
    obtain ⟨k', hk', rfl⟩ := List.getElem_of_mem hr
    rcases mem_addAt hk' hz with ⟨h1, -⟩ | ⟨h, hz'⟩
    · subst h1
      exact hw ij (by simp)
    · exact ih' _ (List.getElem_mem _) z hz'

lemma valid_rsk_snd {w : List (ℕ × ℕ)} (hw : w.Pairwise ArrLE) : Valid (rsk w).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨by simp [rsk], List.isChain_nil⟩
  | append_singleton v ij _ =>
    exact (rsk_inv v ij.1 ij.2 hw).2.1

/-! ### Sizes -/

lemma sum_incAt (s : List ℕ) (k : ℕ) : (incAt s k).sum = s.sum + 1 := by
  induction s generalizing k with
  | nil => simp [incAt]
  | cons a as ih =>
    cases k with
    | zero => simp [incAt]; omega
    | succ k => simp [incAt, ih]; omega

lemma sum_length_rsk (w : List (ℕ × ℕ)) : ((rsk w).1.map List.length).sum = w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [rsk]
  | append_singleton v ij ih =>
    rw [rsk_snoc]
    simp only [step]
    rw [shape_ins (valid_rsk_fst v), sum_incAt, ih]
    simp

end ZetaLis.RSK
