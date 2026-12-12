import ZetaLis.Algebra.Determinantal

/-!
# Leading terms of minors (Section 6)

* `ZetaLis.IsPartialPerm F`: `F` is a partial permutation (distinct positions, distinct values).
  A partial permutation with position set `P` and value set `Q` is the graph of a bijection
  `P → Q`.
* `ZetaLis.energy F = Σ_{(i,v) ∈ F} γ(i, v)`.
* **Lemma 6.1 (energy lemma)** `ZetaLis.energy_lemma`.
* **Lemma 6.2 (cycle lemma)** `ZetaLis.cycle_lemma`.
* **Corollary 6.3** `ZetaLis.exists_ballot_min_energy`, `ZetaLis.isMinEnergy_iff_isBallot`.
* **Proposition 6.4** `ZetaLis.degree_minor_ballot` and its consequence
  `ZetaLis.ballotIdeal_le_initialIdeal`: `J_M ⊆ in_≻(I_{M+1})`.
-/

namespace ZetaLis

open MvPolynomial Finset

open scoped MonomialOrder

variable {n : ℕ}

/-- A *partial permutation*: a set of cells with distinct positions and distinct values
(Section 6). -/
def IsPartialPerm (F : Finset (Cell n)) : Prop :=
  Set.InjOn Prod.fst (F : Set (Cell n)) ∧ Set.InjOn Prod.snd (F : Set (Cell n))

/-- The position set of a set of cells. -/
def positions (F : Finset (Cell n)) : Finset (Fin n) := F.image Prod.fst

/-- The value set of a set of cells. -/
def values (F : Finset (Cell n)) : Finset (Fin n) := F.image Prod.snd

/-- The energy `E(F) = Σ_{(i,v) ∈ F} γ(i, v)` (Section 6). -/
def energy (F : Finset (Cell n)) : ℕ := ∑ c ∈ F, gamma c

lemma IsBallot.isPartialPerm {B : Finset (Cell n)} (hB : IsBallot B) : IsPartialPerm B :=
  let ⟨_, ht⟩ := hB
  ⟨ht.injOn_fst, ht.injOn_snd⟩

lemma IsPartialPerm.card_positions {F : Finset (Cell n)} (hF : IsPartialPerm F) :
    (positions F).card = F.card :=
  card_image_of_injOn hF.1

lemma IsPartialPerm.card_values {F : Finset (Cell n)} (hF : IsPartialPerm F) :
    (values F).card = F.card :=
  card_image_of_injOn hF.2

lemma IsPartialPerm.card_positions_eq_card_values {F : Finset (Cell n)} (hF : IsPartialPerm F) :
    (positions F).card = (values F).card := by
  rw [hF.card_positions, hF.card_values]

/-! ### Lemma 6.1

The write-up proves Lemma 6.1 with the rearrangement inequality, which needs the lifted values in
sorted order. Here we use a sorting-free form of the same argument. In window coordinates at the
cut `t`, a cell `(p, q)` costs `(q̂ - p)²`, where `q̂ = q` or `q + n` is the lifted value
(`ZetaLis.liftT`). Since `(q̂ - p)²` counts the points `(x, y)` of the square `[p, q̂)²`,

  `E(F) = Σ_{x, y} #{cells of F whose interval [p, q̂) contains x and y}`  (`energy_eq_sum`).

For a ballot family the count at `(x, y)` is at most `#{p ≤ min(x,y)} - #{q ≤ max(x,y)}`
(`cov_ballot_le`); for any partial permutation with the same positions and values it is at least
that (`cov_ge`), because `q̂ ≥ q`. Comparing termwise gives `E(B) ≤ E(F)`. If equality holds,
the count vanishes for `F` at `(n-1, n-1)`, so no value of `F` is lifted, and the counts at
`(p, q - 1)` show that every cell of `F` pairs a position and a value of the same rank, so
`F = B`. -/

section EnergyLemma

variable (t : Fin n)

/-- The lifted window value `q̂` of a cell at the cut `t`: `q` if `q ≥ p`, and `q + n`
otherwise. Then `d(i, v) = q̂ - p`. -/
def liftT (c : Cell n) : ℕ := if win t c.1 ≤ win t c.2 then win t c.2 else win t c.2 + n

lemma liftT_le (c : Cell n) : liftT t c ≤ 2 * n := by
  have := win_lt t c.2
  unfold liftT
  split_ifs <;> omega

lemma snd_le_liftT (c : Cell n) : win t c.2 ≤ liftT t c := by
  unfold liftT
  split_ifs <;> omega

lemma liftT_of_le {c : Cell n} (h : win t c.1 ≤ win t c.2) : liftT t c = win t c.2 := by
  unfold liftT
  rw [if_pos h]

lemma gamma_eq_liftT (c : Cell n) : gamma c = (liftT t c - win t c.1) ^ 2 := by
  unfold gamma liftT
  rw [disp_eq_win t c]
  split_ifs <;> congr 1 <;> omega

/-- The number of cells of `F` whose lifted interval `[p, q̂)` contains both `x` and `y`. -/
def cov (F : Finset (Cell n)) (x y : ℕ) : ℕ :=
  (F.filter fun c => win t c.1 ≤ x ∧ x < liftT t c ∧ win t c.1 ≤ y ∧ y < liftT t c).card

lemma card_box_filter (P T : ℕ) (hT : T ≤ 2 * n) :
    ((range (2 * n) ×ˢ range (2 * n)).filter fun z : ℕ × ℕ =>
      P ≤ z.1 ∧ z.1 < T ∧ P ≤ z.2 ∧ z.2 < T).card = (T - P) ^ 2 := by
  have : ((range (2 * n) ×ˢ range (2 * n)).filter fun z : ℕ × ℕ =>
      P ≤ z.1 ∧ z.1 < T ∧ P ≤ z.2 ∧ z.2 < T) = Ico P T ×ˢ Ico P T := by
    ext z
    simp only [mem_filter, mem_product, mem_range, mem_Ico]
    constructor
    · intro h
      omega
    · intro h
      omega
  rw [this, card_product, Nat.card_Ico, sq]

/-- The energy as a sum of coverage counts over the square `[0, 2n)²`. -/
lemma energy_eq_sum (F : Finset (Cell n)) :
    energy F = ∑ z ∈ range (2 * n) ×ˢ range (2 * n), cov t F z.1 z.2 := by
  unfold energy cov
  rw [sum_congr rfl fun c _ => (gamma_eq_liftT t c).trans
    (card_box_filter (win t c.1) (liftT t c) (liftT_le t c)).symm]
  simp only [card_filter]
  exact sum_comm

/-- For a ballot family, the coverage count at `(x, y)` is at most
`#{p ≤ x, p ≤ y} - #{q ≤ x or q ≤ y}`. -/
lemma cov_ballot_le {B : Finset (Cell n)} (hB : IsBallotAt t B) (x y : ℕ) :
    cov t B x y ≤ (B.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y).card -
      (B.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y).card := by
  set Sa := B.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y with hSa
  set Sb := B.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y with hSb
  have hcov : (B.filter fun c => win t c.1 ≤ x ∧ x < liftT t c ∧ win t c.1 ≤ y ∧
      y < liftT t c) = Sa \ Sb := by
    ext c
    rw [mem_filter, mem_sdiff, hSa, hSb, mem_filter, mem_filter]
    constructor
    · rintro ⟨hc, h1, h2, h3, h4⟩
      rw [liftT_of_le t (hB.1 c hc)] at h2 h4
      exact ⟨⟨hc, h1, h3⟩, fun h => by have := h.2; omega⟩
    · rintro ⟨⟨hc, h1, h3⟩, h⟩
      rw [liftT_of_le t (hB.1 c hc)]
      have : ¬ (win t c.2 ≤ x ∨ win t c.2 ≤ y) := fun h' => h ⟨hc, h'⟩
      exact ⟨hc, h1, by omega, h3, by omega⟩
  unfold cov
  rw [hcov]
  by_cases hsub : Sb ⊆ Sa
  · rw [card_sdiff_of_subset hsub]
  · have : Sa ⊆ Sb := by
      intro c hc
      by_contra hcb
      obtain ⟨c', hc'b, hc'a⟩ := not_subset.1 hsub
      rw [hSa, mem_filter] at hc hc'a
      rw [hSb, mem_filter] at hcb hc'b
      have hcb' : ¬ (win t c.2 ≤ x ∨ win t c.2 ≤ y) := fun h => hcb ⟨hc.1, h⟩
      have hc'a' : ¬ (win t c'.1 ≤ x ∧ win t c'.1 ≤ y) := fun h => hc'a ⟨hc'b.1, h⟩
      have h1 := hc.2
      have h2 := hc'b.2
      have hlt : win t c.1 < win t c'.1 := by omega
      have := (hB.2 c hc.1 c' hc'b.1).1 hlt
      omega
    rw [sdiff_eq_empty_iff_subset.2 this, card_empty]
    exact Nat.zero_le _

/-- For any set of cells, the coverage count at `(x, y)` is at least
`#{p ≤ x, p ≤ y} - #{q ≤ x or q ≤ y}`, since `q ≤ q̂`. -/
lemma cov_ge (F : Finset (Cell n)) (x y : ℕ) :
    (F.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y).card -
      (F.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y).card ≤ cov t F x y := by
  have h1 : (F.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y) ⊆
      (F.filter fun c => win t c.1 ≤ x ∧ x < liftT t c ∧ win t c.1 ≤ y ∧ y < liftT t c) ∪
        (F.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y) := by
    intro c hc
    rw [mem_filter] at hc
    rw [mem_union, mem_filter, mem_filter]
    have := snd_le_liftT t c
    by_cases h : x < liftT t c ∧ y < liftT t c
    · exact Or.inl ⟨hc.1, hc.2.1, h.1, hc.2.2, h.2⟩
    · exact Or.inr ⟨hc.1, by omega⟩
  have := (card_le_card h1).trans (card_union_le _ _)
  unfold cov
  omega

end EnergyLemma

lemma card_filter_fst {F : Finset (Cell n)} (hF : Set.InjOn Prod.fst (F : Set (Cell n)))
    (P : Fin n → Prop) [DecidablePred P] :
    (F.filter fun c => P c.1).card = ((positions F).filter P).card := by
  rw [positions, filter_image, card_image_of_injOn (hF.mono (coe_subset.2 (filter_subset _ _)))]

lemma card_filter_snd {F : Finset (Cell n)} (hF : Set.InjOn Prod.snd (F : Set (Cell n)))
    (P : Fin n → Prop) [DecidablePred P] :
    (F.filter fun c => P c.2).card = ((values F).filter P).card := by
  rw [values, filter_image, card_image_of_injOn (hF.mono (coe_subset.2 (filter_subset _ _)))]

/-- In a ballot family, a value is determined by its rank. -/
lemma eq_of_rank_snd_eq {t : Fin n} {B : Finset (Cell n)} (hB : IsBallotAt t B) {b b' : Cell n}
    (hb : b ∈ B) (hb' : b' ∈ B)
    (h : (B.filter fun x => win t x.2 ≤ win t b.2).card =
      (B.filter fun x => win t x.2 ≤ win t b'.2).card) : b = b' := by
  have key : ∀ {a a' : Cell n}, a ∈ B → a' ∈ B → win t a.2 < win t a'.2 →
      (B.filter fun x => win t x.2 ≤ win t a.2).card <
        (B.filter fun x => win t x.2 ≤ win t a'.2).card := by
    intro a a' ha ha' hlt
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨a', mem_filter.2 ⟨ha', le_rfl⟩, fun h' => ?_⟩
      have := (mem_filter.1 h').2
      omega
    · intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, by omega⟩
  rcases lt_trichotomy (win t b.2) (win t b'.2) with hlt | heq | hgt
  · have := key hb hb' hlt
    omega
  · exact hB.injOn_snd hb hb' (win_injective t heq)
  · have := key hb' hb hgt
    omega

set_option maxHeartbeats 800000 in
/-- **Lemma 6.1 (energy lemma).** A ballot family `B` is the unique bijection between its
position set and its value set of minimum energy. -/
theorem energy_lemma {B F : Finset (Cell n)} (hB : IsBallot B) (hF : IsPartialPerm F)
    (hP : positions F = positions B) (hQ : values F = values B) :
    energy B ≤ energy F ∧ (energy F = energy B → F = B) := by
  classical
  obtain ⟨t, htB⟩ := hB
  have hBpp : IsPartialPerm B := ⟨htB.injOn_fst, htB.injOn_snd⟩
  have hA : ∀ x y : ℕ, (F.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y).card =
      (B.filter fun c => win t c.1 ≤ x ∧ win t c.1 ≤ y).card := fun x y => by
    have e1 := card_filter_fst hF.1 (fun i : Fin n => win t i ≤ x ∧ win t i ≤ y)
    have e2 := card_filter_fst hBpp.1 (fun i : Fin n => win t i ≤ x ∧ win t i ≤ y)
    rw [hP] at e1
    exact e1.trans e2.symm
  have hV : ∀ x y : ℕ, (F.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y).card =
      (B.filter fun c => win t c.2 ≤ x ∨ win t c.2 ≤ y).card := fun x y => by
    have e1 := card_filter_snd hF.2 (fun i : Fin n => win t i ≤ x ∨ win t i ≤ y)
    have e2 := card_filter_snd hBpp.2 (fun i : Fin n => win t i ≤ x ∨ win t i ≤ y)
    rw [hQ] at e1
    exact e1.trans e2.symm
  have hle : ∀ z ∈ range (2 * n) ×ˢ range (2 * n), cov t B z.1 z.2 ≤ cov t F z.1 z.2 := by
    intro z _
    have h1 := cov_ballot_le t htB z.1 z.2
    have h2 := cov_ge t F z.1 z.2
    have h3 := hA z.1 z.2
    have h4 := hV z.1 z.2
    omega
  refine ⟨?_, fun heq => ?_⟩
  · rw [energy_eq_sum t B, energy_eq_sum t F]
    exact sum_le_sum hle
  -- Equality: the coverage counts agree everywhere.
  have hall : ∀ x y, x < 2 * n → y < 2 * n → cov t F x y = cov t B x y := by
    have hsum : ∑ z ∈ range (2 * n) ×ˢ range (2 * n), cov t B z.1 z.2 =
        ∑ z ∈ range (2 * n) ×ˢ range (2 * n), cov t F z.1 z.2 := by
      rw [← energy_eq_sum t B, ← energy_eq_sum t F, heq]
    have := (sum_eq_sum_iff_of_le hle).1 hsum
    intro x y hx hy
    exact (this (x, y) (mem_product.2 ⟨mem_range.2 hx, mem_range.2 hy⟩)).symm
  have hn : 0 < n := by
    have := t.isLt
    omega
  -- No value of `F` is lifted.
  have hB0 : cov t B (n - 1) (n - 1) = 0 := by
    unfold cov
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc h
    have := win_lt t c.2
    rw [liftT_of_le t (htB.1 c hc)] at h
    omega
  have hnolift : ∀ c ∈ F, win t c.1 ≤ win t c.2 := by
    intro c hc
    by_contra hlift
    have hpos : 0 < cov t F (n - 1) (n - 1) := by
      unfold cov
      apply card_pos.2
      refine ⟨c, mem_filter.2 ⟨hc, ?_⟩⟩
      have := win_lt t c.1
      have := win_lt t c.2
      unfold liftT
      rw [if_neg hlift]
      omega
    have := hall (n - 1) (n - 1) (by omega) (by omega)
    omega
  -- Every cell of `F` has value rank at most its position rank.
  have hR1 : ∀ c ∈ F, (B.filter fun b => win t b.2 ≤ win t c.2).card ≤
      (B.filter fun b => win t b.1 ≤ win t c.1).card := by
    intro c hc
    have hpq := hnolift c hc
    rcases Nat.lt_or_ge (win t c.1) (win t c.2) with hlt | hge
    · have hcovF : 1 ≤ cov t F (win t c.1) (win t c.2 - 1) := by
        unfold cov
        apply card_pos.2
        refine ⟨c, mem_filter.2 ⟨hc, ?_⟩⟩
        rw [liftT_of_le t hpq]
        omega
      have hq := win_lt t c.2
      have hcovB := hall (win t c.1) (win t c.2 - 1) (by have := win_lt t c.1; omega) (by omega)
      have hb := cov_ballot_le t htB (win t c.1) (win t c.2 - 1)
      have hSa : (B.filter fun b => win t b.1 ≤ win t c.1 ∧ win t b.1 ≤ win t c.2 - 1).card ≤
          (B.filter fun b => win t b.1 ≤ win t c.1).card := by
        apply card_le_card
        intro b hb
        rw [mem_filter] at hb ⊢
        exact ⟨hb.1, hb.2.1⟩
      have hSb : (B.filter fun b => win t b.2 ≤ win t c.2).card ≤
          (B.filter fun b => win t b.2 ≤ win t c.1 ∨ win t b.2 ≤ win t c.2 - 1).card + 1 := by
        have hsub : (B.filter fun b => win t b.2 ≤ win t c.2) ⊆
            (B.filter fun b => win t b.2 ≤ win t c.1 ∨ win t b.2 ≤ win t c.2 - 1) ∪
              (B.filter fun b => win t b.2 = win t c.2) := by
          intro b hb
          rw [mem_filter] at hb
          rw [mem_union, mem_filter, mem_filter]
          by_cases h : win t b.2 = win t c.2
          · exact Or.inr ⟨hb.1, h⟩
          · exact Or.inl ⟨hb.1, by omega⟩
        have hone : (B.filter fun b => win t b.2 = win t c.2).card ≤ 1 := by
          rw [card_le_one]
          intro a ha a' ha'
          rw [mem_filter] at ha ha'
          exact htB.injOn_snd ha.1 ha'.1 (win_injective t (ha.2.trans ha'.2.symm))
        have := (card_le_card hsub).trans (card_union_le _ _)
        omega
      omega
    · apply card_le_card
      intro b hb
      rw [mem_filter] at hb ⊢
      have := htB.1 b hb.1
      exact ⟨hb.1, by omega⟩
  -- The rank sums agree.
  have hrankB : ∀ c ∈ B, (B.filter fun b => win t b.2 ≤ win t c.2).card =
      (B.filter fun b => win t b.1 ≤ win t c.1).card := by
    intro c hc
    congr 1
    apply filter_congr
    intro b hb
    have h := htB.2 c hc b hb
    exact ⟨fun h1 => not_lt.1 fun h' => not_lt.2 h1 (h.1 h'),
      fun h1 => not_lt.1 fun h' => not_lt.2 h1 (h.2 h')⟩
  have hsum : ∑ c ∈ F, (B.filter fun b => win t b.2 ≤ win t c.2).card =
      ∑ c ∈ F, (B.filter fun b => win t b.1 ≤ win t c.1).card := by
    have e1 : ∑ v ∈ values F, (B.filter fun b => win t b.2 ≤ win t v).card =
        ∑ c ∈ F, (B.filter fun b => win t b.2 ≤ win t c.2).card := sum_image hF.2
    have e2 : ∑ v ∈ values B, (B.filter fun b => win t b.2 ≤ win t v).card =
        ∑ c ∈ B, (B.filter fun b => win t b.2 ≤ win t c.2).card := sum_image hBpp.2
    have e3 : ∑ v ∈ positions F, (B.filter fun b => win t b.1 ≤ win t v).card =
        ∑ c ∈ F, (B.filter fun b => win t b.1 ≤ win t c.1).card := sum_image hF.1
    have e4 : ∑ v ∈ positions B, (B.filter fun b => win t b.1 ≤ win t v).card =
        ∑ c ∈ B, (B.filter fun b => win t b.1 ≤ win t c.1).card := sum_image hBpp.1
    have s1 : ∑ c ∈ F, (B.filter fun b => win t b.2 ≤ win t c.2).card =
        ∑ c ∈ B, (B.filter fun b => win t b.2 ≤ win t c.2).card := by
      rw [← e1, ← e2, hQ]
    have s2 : ∑ c ∈ F, (B.filter fun b => win t b.1 ≤ win t c.1).card =
        ∑ c ∈ B, (B.filter fun b => win t b.1 ≤ win t c.1).card := by
      rw [← e3, ← e4, hP]
    rw [s1, s2]
    exact sum_congr rfl hrankB
  have hR3 := (sum_eq_sum_iff_of_le hR1).1 hsum
  -- Hence `F ⊆ B`.
  have hsub : F ⊆ B := by
    intro c hc
    obtain ⟨b, hb, hbc⟩ : ∃ b ∈ B, b.1 = c.1 := by
      have : c.1 ∈ positions B := hP ▸ mem_image_of_mem _ hc
      obtain ⟨b, hb, h⟩ := mem_image.1 this
      exact ⟨b, hb, h⟩
    obtain ⟨b', hb', hb'c⟩ : ∃ b' ∈ B, b'.2 = c.2 := by
      have : c.2 ∈ values B := hQ ▸ mem_image_of_mem _ hc
      obtain ⟨b', hb', h⟩ := mem_image.1 this
      exact ⟨b', hb', h⟩
    have e1 := hR3 c hc
    have e2 := hrankB b hb
    rw [hbc] at e2
    rw [← hb'c] at e1
    have hbb' : b = b' := eq_of_rank_snd_eq htB hb hb' (e2.trans e1.symm)
    have : c = b := Prod.ext hbc.symm (by rw [hbb', hb'c])
    rw [this]
    exact hb
  have hcard : B.card ≤ F.card := by
    rw [← hF.card_positions, ← hBpp.card_positions, hP]
  exact eq_of_subset_of_card_le hsub hcard

/-! ### Lemma 6.2

We choose the cut `t` minimising `Φ(t) = Σ_{p ∈ P} (p - t) mod n - Σ_{q ∈ Q} (q - t) mod n`.
Moving the cut forward by `x + 1` changes `Φ` by `n` times the number of positions minus the
number of values in the window `[0, x]`, so at the minimising cut every window `[0, x]` contains at
least as many positions as values (`exists_cut_prefix`). This is the cycle lemma of Dvoretzky and
Motzkin in the form used in the write-up. Pairing positions and values of equal rank then gives the
ballot family. -/

/-- The rank of `a` in `A`, ordered by window coordinate at the cut `t`. -/
def wrank (t : Fin n) (A : Finset (Fin n)) (a : Fin n) : ℕ :=
  (A.filter fun a' => win t a' ≤ win t a).card

lemma wrank_lt {t : Fin n} {A : Finset (Fin n)} {a a' : Fin n} (ha : a ∈ A) (ha' : a' ∈ A)
    (h : win t a < win t a') : wrank t A a < wrank t A a' := by
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨a', mem_filter.2 ⟨ha', le_rfl⟩, fun h' => ?_⟩
    have := (mem_filter.1 h').2
    omega
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, by omega⟩

lemma wrank_lt_iff {t : Fin n} {A : Finset (Fin n)} {a a' : Fin n} (ha : a ∈ A) (ha' : a' ∈ A) :
    wrank t A a < wrank t A a' ↔ win t a < win t a' := by
  constructor
  · intro h
    rcases lt_trichotomy (win t a) (win t a') with h1 | h1 | h1
    · exact h1
    · rw [win_injective t h1] at h
      omega
    · have := wrank_lt ha' ha h1
      omega
  · exact wrank_lt ha ha'

lemma wrank_injOn (t : Fin n) (A : Finset (Fin n)) : Set.InjOn (wrank t A) (A : Set (Fin n)) := by
  intro a ha a' ha' h
  rcases lt_trichotomy (win t a) (win t a') with h1 | h1 | h1
  · have := wrank_lt ha ha' h1
    omega
  · exact win_injective t h1
  · have := wrank_lt ha' ha h1
    omega

lemma wrank_mem {t : Fin n} {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    wrank t A a ∈ Icc 1 A.card := by
  rw [mem_Icc]
  exact ⟨card_pos.2 ⟨a, mem_filter.2 ⟨ha, le_rfl⟩⟩, card_le_card (filter_subset _ _)⟩

lemma exists_wrank_eq (t : Fin n) (A : Finset (Fin n)) {r : ℕ} (hr : r ∈ Icc 1 A.card) :
    ∃ a ∈ A, wrank t A a = r := by
  have hsurj := surjOn_of_injOn_of_card_le (wrank t A) (fun a ha => wrank_mem ha)
    (wrank_injOn t A) (by simp)
  obtain ⟨a, ha, h⟩ := hsurj hr
  exact ⟨a, ha, h⟩

lemma win_shift (t a : Fin n) (x : ℕ) (hx : x + 1 < n) :
    win (t + ⟨x + 1, hx⟩) a + (x + 1) = win t a + if win t a ≤ x then n else 0 := by
  have ha := a.isLt
  have ht := t.isLt
  have h1 := val_sub_eq a t
  have h2 := val_sub_eq a (t + ⟨x + 1, hx⟩)
  have h3 := val_add_eq t (⟨x + 1, hx⟩ : Fin n)
  simp only [Fin.val_mk] at h3
  unfold win
  rw [h2]
  generalize (t + ⟨x + 1, hx⟩).val = T at h3 ⊢
  generalize (a - t).val = W at h1 ⊢
  split_ifs at h1 h3 ⊢ <;> omega

/-- There is a cut at which every window `[0, x]` contains at least as many positions of `P` as
values of `Q` (proof of Lemma 6.2). -/
lemma exists_cut_prefix [NeZero n] (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    ∃ t : Fin n, ∀ x : ℕ,
      (Q.filter fun q => win t q ≤ x).card ≤ (P.filter fun p => win t p ≤ x).card := by
  obtain ⟨t, -, ht⟩ := exists_min_image univ
    (fun t : Fin n => (∑ p ∈ P, (win t p : ℤ)) - ∑ q ∈ Q, (win t q : ℤ)) univ_nonempty
  refine ⟨t, fun x => ?_⟩
  by_cases hx : x + 1 < n
  · have key : ∀ A : Finset (Fin n), ∑ a ∈ A, win (t + ⟨x + 1, hx⟩) a + A.card * (x + 1) =
        ∑ a ∈ A, win t a + (A.filter fun a => win t a ≤ x).card * n := by
      intro A
      have e1 : ∑ a ∈ A, (win (t + ⟨x + 1, hx⟩) a + (x + 1)) =
          ∑ a ∈ A, win (t + ⟨x + 1, hx⟩) a + A.card * (x + 1) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
      have e2 : ∑ a ∈ A, (win t a + if win t a ≤ x then n else 0) =
          ∑ a ∈ A, win t a + (A.filter fun a => win t a ≤ x).card * n := by
        rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      rw [← e1, ← e2]
      exact sum_congr rfl (fun a _ => win_shift t a x hx)
    have hP' := key P
    have hQ' := key Q
    rw [h] at hP'
    have hmin : (∑ p ∈ P, (win t p : ℤ)) - ∑ q ∈ Q, (win t q : ℤ) ≤
        (∑ p ∈ P, (win (t + ⟨x + 1, hx⟩) p : ℤ)) - ∑ q ∈ Q, (win (t + ⟨x + 1, hx⟩) q : ℤ) :=
      ht _ (mem_univ _)
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at hmin
    have hn : 0 < n := by omega
    have hmul : (Q.filter fun q => win t q ≤ x).card * n ≤
        (P.filter fun p => win t p ≤ x).card * n := by
      omega
    exact Nat.le_of_mul_le_mul_right hmul hn
  · rw [filter_true_of_mem, filter_true_of_mem, h]
    · intro p _
      have := win_lt t p
      omega
    · intro q _
      have := win_lt t q
      omega

/-- **Lemma 6.2 (cycle lemma).** For `P, Q ⊆ ℤ/n` of the same size there is a ballot family with
positions `P` and values `Q`. -/
theorem cycle_lemma [NeZero n] (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    ∃ B, IsBallot B ∧ positions B = P ∧ values B = Q := by
  classical
  obtain ⟨t, ht⟩ := exists_cut_prefix P Q h
  set B := (P ×ˢ Q).filter fun c => wrank t P c.1 = wrank t Q c.2 with hB
  have hmemB : ∀ c, c ∈ B ↔ c.1 ∈ P ∧ c.2 ∈ Q ∧ wrank t P c.1 = wrank t Q c.2 := by
    intro c
    rw [hB, mem_filter, mem_product, and_assoc]
  refine ⟨B, ⟨t, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    obtain ⟨hp, hq, hr⟩ := (hmemB c).1 hc
    by_contra hlt
    push_neg at hlt
    have h1 := ht (win t c.2)
    have h2 : (P.filter fun p => win t p ≤ win t c.2).card < wrank t P c.1 := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · refine ⟨c.1, mem_filter.2 ⟨hp, le_rfl⟩, fun h' => ?_⟩
        have := (mem_filter.1 h').2
        omega
      · intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, by omega⟩
    unfold wrank at hr h2
    omega
  · intro c hc c' hc'
    obtain ⟨hp, hq, hr⟩ := (hmemB c).1 hc
    obtain ⟨hp', hq', hr'⟩ := (hmemB c').1 hc'
    rw [← wrank_lt_iff hp hp', ← wrank_lt_iff hq hq', hr, hr']
  · ext p
    simp only [positions, mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ((hmemB c).1 hc).1
    · intro hp
      obtain ⟨q, hq, hrq⟩ := exists_wrank_eq t Q (r := wrank t P p) (by
        rw [← h]
        exact wrank_mem hp)
      exact ⟨(p, q), (hmemB _).2 ⟨hp, hq, hrq.symm⟩, rfl⟩
  · ext q
    simp only [values, mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ((hmemB c).1 hc).2.1
    · intro hq
      obtain ⟨p, hp, hrp⟩ := exists_wrank_eq t P (r := wrank t Q q) (by
        rw [h]
        exact wrank_mem hq)
      exact ⟨(p, q), (hmemB _).2 ⟨hp, hq, hrp⟩, rfl⟩

/-- **Corollary 6.3 (a).** For `P, Q` of the same size there is exactly one bijection `P → Q` of
minimum energy, and it is a ballot family: the ballot family `B` of Lemma 6.2 has strictly smaller
energy than every other partial permutation with positions `P` and values `Q`. -/
theorem exists_ballot_min_energy [NeZero n] (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    ∃ B, IsBallot B ∧ positions B = P ∧ values B = Q ∧
      ∀ F, IsPartialPerm F → positions F = P → values F = Q → F ≠ B → energy B < energy F := by
  obtain ⟨B, hB, hP, hQ⟩ := cycle_lemma P Q h
  refine ⟨B, hB, hP, hQ, fun F hF hFP hFQ hne => ?_⟩
  obtain ⟨hle, heq⟩ := energy_lemma hB hF (hFP.trans hP.symm) (hFQ.trans hQ.symm)
  exact lt_of_le_of_ne hle fun h' => hne (heq h'.symm)

/-- `F` is the minimum-energy bijection between its own positions and values: every other
partial permutation with the same positions and values has strictly larger energy. -/
def IsMinEnergy (F : Finset (Cell n)) : Prop :=
  ∀ F', IsPartialPerm F' → positions F' = positions F → values F' = values F → F' ≠ F →
    energy F < energy F'

/-- **Corollary 6.3 (b).** A partial permutation is the minimum-energy bijection between its own
positions and values if and only if it is a ballot family. -/
theorem isMinEnergy_iff_isBallot [NeZero n] {F : Finset (Cell n)} (hF : IsPartialPerm F) :
    IsMinEnergy F ↔ IsBallot F := by
  constructor
  · intro hmin
    obtain ⟨B, hB, hP, hQ, -⟩ :=
      exists_ballot_min_energy (positions F) (values F) hF.card_positions_eq_card_values
    by_contra hFB
    have hne : B ≠ F := fun h => hFB (h ▸ hB)
    have h1 := hmin B hB.isPartialPerm hP hQ hne
    have h2 := (energy_lemma hB hF hP.symm hQ.symm).1
    omega
  · intro hB F' hF' hP hQ hne
    obtain ⟨hle, heq⟩ := energy_lemma hB hF' hP hQ
    exact lt_of_le_of_ne hle fun h' => hne (heq h'.symm)

/-! ### Proposition 6.4 -/

variable {K : Type*} [Field K]

/-- The cells `(P_{τ(i)}, Q_i)` of the term of `det G[P, Q]` indexed by the permutation `τ`. -/
def minorCells (P Q : Finset (Fin n)) (h : P.card = Q.card) (τ : Equiv.Perm (Fin P.card)) :
    Finset (Cell n) :=
  univ.image fun i => (P.orderEmbOfFin rfl (τ i), Q.orderEmbOfFin h.symm i)

lemma minorCells_injective_aux (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) :
    Function.Injective fun i => (P.orderEmbOfFin rfl (τ i), Q.orderEmbOfFin h.symm i) :=
  fun _ _ hij => (Q.orderEmbOfFin h.symm).injective (congrArg Prod.snd hij)

lemma card_minorCells (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) : (minorCells P Q h τ).card = P.card := by
  rw [minorCells, card_image_of_injective _ (minorCells_injective_aux P Q h τ), card_univ,
    Fintype.card_fin]

lemma positions_minorCells (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) : positions (minorCells P Q h τ) = P := by
  unfold positions minorCells
  rw [image_image]
  calc univ.image (fun i => P.orderEmbOfFin rfl (τ i)) =
        (univ.image τ).image (P.orderEmbOfFin rfl) := image_image.symm
    _ = P := by rw [image_univ_equiv, image_orderEmbOfFin_univ]

lemma values_minorCells (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) : values (minorCells P Q h τ) = Q := by
  unfold values minorCells
  rw [image_image]
  exact image_orderEmbOfFin_univ Q h.symm

lemma minorCells_isPartialPerm (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) : IsPartialPerm (minorCells P Q h τ) := by
  constructor
  · intro c hc c' hc' hcc'
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hc')
    have : i = j := τ.injective ((P.orderEmbOfFin rfl).injective hcc')
    rw [this]
  · intro c hc c' hc' hcc'
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
    obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hc')
    have : i = j := (Q.orderEmbOfFin h.symm).injective hcc'
    rw [this]

lemma minorCells_inj {P Q : Finset (Fin n)} {h : P.card = Q.card}
    {τ τ' : Equiv.Perm (Fin P.card)} (hτ : minorCells P Q h τ = minorCells P Q h τ') :
    τ = τ' := by
  apply Equiv.ext
  intro i
  have hmem : (P.orderEmbOfFin rfl (τ i), Q.orderEmbOfFin h.symm i) ∈ minorCells P Q h τ' := by
    rw [← hτ]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, -, hj⟩ := mem_image.1 hmem
  have hji : j = i := (Q.orderEmbOfFin h.symm).injective (congrArg Prod.snd hj)
  subst hji
  exact ((P.orderEmbOfFin rfl).injective (congrArg Prod.fst hj)).symm

/-- Every partial permutation `B` is the set of cells of one term of the minor on its positions
and values. -/
lemma exists_minorCells_eq {B : Finset (Cell n)} (hB : IsPartialPerm B) :
    ∃ τ : Equiv.Perm (Fin (positions B).card),
      minorCells (positions B) (values B) hB.card_positions_eq_card_values τ = B := by
  classical
  have hPQ := hB.card_positions_eq_card_values
  have hval : ∀ i : Fin (positions B).card,
      ∃ b ∈ B, b.2 = (values B).orderEmbOfFin hPQ.symm i := by
    intro i
    obtain ⟨b, hb, h⟩ := mem_image.1 ((values B).orderEmbOfFin_mem hPQ.symm i)
    exact ⟨b, hb, h⟩
  choose g hgB hg2 using hval
  have hpos : ∀ i, (g i).1 ∈ positions B := fun i => mem_image_of_mem _ (hgB i)
  let f : Fin (positions B).card → Fin (positions B).card :=
    fun i => ((positions B).orderIsoOfFin rfl).symm ⟨(g i).1, hpos i⟩
  have hf : ∀ i, (positions B).orderEmbOfFin rfl (f i) = (g i).1 := by
    intro i
    rw [← coe_orderIsoOfFin_apply]
    simp [f]
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 : (g i).1 = (g j).1 := by rw [← hf i, ← hf j, hij]
    have h2 : g i = g j := hB.1 (hgB i) (hgB j) h1
    apply ((values B).orderEmbOfFin hPQ.symm).injective
    rw [← hg2 i, ← hg2 j, h2]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
  apply eq_of_subset_of_card_le
  · intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.1 hc
    show ((positions B).orderEmbOfFin rfl (f i), (values B).orderEmbOfFin hPQ.symm i) ∈ B
    rw [hf i, ← hg2 i]
    exact hgB i
  · rw [card_minorCells, hB.card_positions]

/-- The `γ`-weight of a squarefree monomial is the energy of its support. -/
lemma gammaWeight_sqExp (F : Finset (Cell n)) : gammaWeight (sqExp F) = energy F := by
  unfold gammaWeight sqExp energy
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  simp [Finsupp.weight_single]

/-- The expansion `det G[P, Q] = Σ_τ sign(τ) ∏_i G_{P_{τ(i)}, Q_i}`, with each term written as a
monomial. -/
lemma minor_eq_sum (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    minor K n P Q h = ∑ τ : Equiv.Perm (Fin P.card),
      monomial (sqExp (minorCells P Q h τ)) (((Equiv.Perm.sign τ : ℤ) : K)) := by
  unfold minor
  rw [Matrix.det_apply]
  apply sum_congr rfl
  intro τ _
  have hprod : ∏ i, (genericMatrix K n).submatrix (P.orderEmbOfFin rfl) (Q.orderEmbOfFin h.symm)
      (τ i) i = monomial (sqExp (minorCells P Q h τ)) (1 : K) := by
    simp only [Matrix.submatrix_apply, genericMatrix, Matrix.of_apply]
    rw [sqExp, minorCells, monomial_sum_one,
      prod_image fun x _ y _ hxy => minorCells_injective_aux P Q h τ hxy]
    try rfl
  rw [hprod, Units.smul_def, smul_monomial, zsmul_eq_mul, mul_one]

/-- **Proposition 6.4.** Let `m` be a `γ`-compatible monomial order and `B` a ballot family with
positions `P` and values `Q`. Then the minor `det G[P, Q]` is nonzero and its `m`-leading monomial
is `∏_{(i,v) ∈ B} G_{iv}`.

Proof: the terms of the minor are the monomials of the bijections `P → Q`, with coefficients
`±1`. Their `γ`-weights are their energies, and by Lemma 6.1 the term of `B` has strictly
smaller energy than every other term, hence is the largest for `m`. -/
theorem degree_minor_ballot [NeZero n] {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    {B : Finset (Cell n)} (hB : IsBallot B) :
    minor K n (positions B) (values B) hB.isPartialPerm.card_positions_eq_card_values ≠ 0 ∧
      m.degree (minor K n (positions B) (values B)
        hB.isPartialPerm.card_positions_eq_card_values) = sqExp B := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := exists_minorCells_eq hB.isPartialPerm
  rw [minor_eq_sum]
  have hlt : ∀ τ, τ ≠ τ₀ → sqExp (minorCells (positions B) (values B)
      hB.isPartialPerm.card_positions_eq_card_values τ) ≺[m] sqExp B := by
    intro τ hτ
    apply hm
    · rw [degree_sqExp, degree_sqExp, card_minorCells, hB.isPartialPerm.card_positions]
    · rw [gammaWeight_sqExp, gammaWeight_sqExp]
      obtain ⟨hle, heq⟩ := energy_lemma hB (minorCells_isPartialPerm _ _ _ τ)
        (positions_minorCells _ _ _ τ) (values_minorCells _ _ _ τ)
      exact lt_of_le_of_ne hle fun h' => hτ (minorCells_inj ((heq h'.symm).trans hτ₀.symm))
  have hne : ∀ τ, τ ≠ τ₀ → sqExp (minorCells (positions B) (values B)
      hB.isPartialPerm.card_positions_eq_card_values τ) ≠ sqExp B := fun τ hτ heq =>
    hτ (minorCells_inj ((sqExp_injective heq).trans hτ₀.symm))
  have hcoeff : (∑ τ : Equiv.Perm (Fin (positions B).card),
      monomial (sqExp (minorCells (positions B) (values B)
        hB.isPartialPerm.card_positions_eq_card_values τ))
        (((Equiv.Perm.sign τ : ℤ) : K))).coeff (sqExp B) = ((Equiv.Perm.sign τ₀ : ℤ) : K) := by
    rw [coeff_sum, sum_eq_single τ₀]
    · rw [coeff_monomial, hτ₀, if_pos rfl]
    · intro τ _ hτ
      rw [coeff_monomial, if_neg (hne τ hτ)]
    · intro h'
      exact absurd (mem_univ τ₀) h'
  have hsign : ((Equiv.Perm.sign τ₀ : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h1 | h1 <;> rw [h1] <;> simp
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, MvPolynomial.coeff_zero] at hcoeff
    exact hsign hcoeff.symm
  apply m.toSyn.injective
  apply le_antisymm
  · refine (MonomialOrder.degree_sum_le (m := m)).trans
      (Finset.sup_le fun τ _ => (MonomialOrder.degree_monomial_le _).trans ?_)
    by_cases hτ : τ = τ₀
    · exact le_of_eq (by rw [hτ, hτ₀])
    · exact (hlt τ hτ).le
  · apply MonomialOrder.le_degree (m := m)
    rw [mem_support_iff, hcoeff]
    exact hsign

/-- **Proposition 6.4, consequence.** `J_M ⊆ in_m(I_{M+1})` for every `γ`-compatible `m`. -/
theorem ballotIdeal_le_initialIdeal [NeZero n] {m : MonomialOrder (Cell n)}
    (hm : IsGammaCompatible m) (M : ℕ) :
    ballotIdeal K n M ≤ initialIdeal m (minorIdeal K n (M + 1)) := by
  apply Ideal.span_le.2
  rintro _ ⟨_, ⟨B, ⟨hB, hcard⟩, rfl⟩, rfl⟩
  obtain ⟨hne, hdeg⟩ := degree_minor_ballot (K := K) hm hB
  have hmem : minor K n (positions B) (values B) hB.isPartialPerm.card_positions_eq_card_values ∈
      minorIdeal K n (M + 1) :=
    Ideal.subset_span ⟨_, _, _, by rw [hB.isPartialPerm.card_positions, hcard], rfl⟩
  have := monomial_degree_mem_initialIdeal (m := m) hmem hne
  rw [hdeg] at this
  exact this

/-- Every ballot monomial of size `M + 1` is the leading monomial of a nonzero `(M+1)`-minor. -/
lemma sqExp_mem_degree_minors [NeZero n] {m : MonomialOrder (Cell n)}
    (hm : IsGammaCompatible m) {M : ℕ} {B : Finset (Cell n)} (hB : IsBallot B)
    (hcard : B.card = M + 1) :
    sqExp B ∈ m.degree '' (minors K n (M + 1) \ {0}) := by
  obtain ⟨hne, hdeg⟩ := degree_minor_ballot (K := K) hm hB
  exact ⟨_, ⟨⟨_, _, _, by rw [hB.isPartialPerm.card_positions, hcard], rfl⟩, hne⟩, hdeg⟩

end ZetaLis
