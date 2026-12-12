import ZetaLis.Imported

/-!
# Facets of `D_{n,k}` and their number (Section 8)

* **Lemma 8.1** `ZetaLis.natCard_dFacets_eq`: the facets of `D_{n,k}` are exactly the (sets of
  orbits of) centrally symmetric `k`-triangulations of the `2n`-gon.
  `ZetaLis.natCard_dFaces_card_eq` combines it with the purity of `D_{n,k}`.
* `ZetaLis.dPure_of_T1`: (T1) implies purity of `D_{n,k}` (Section 8). Short orbits lie in no
  `(k+1)`-crossing, so `D_{n,k}` is the join of `D*_{n,k}` with the simplex on the `nk` short
  orbits.
* **Lemma 8.2** `ZetaLis.tripleProd_eq_degreeFormula`: the count in (T2) equals the degree in
  (D2).

(T2) is stated with the product formula of [HW, Theorem 6], so MacMahon's formula is not needed:
the product over `h` telescopes to the double product
`∏_{i,j} (i + j + k - 1) / (i + j - 1)` of the write-up, and Lemma 8.2 is proved from there.
-/

namespace ZetaLis

open Finset

variable {n : ℕ} [NeZero n]

/-- A facet of `D_{n,k}`: a maximal face. -/
def IsDFacet (k : ℕ) (O : Finset (SegOrbit n)) : Prop :=
  IsDFace k O ∧ ∀ O', O ⊆ O' → IsDFace k O' → O' = O

/-! ### Lemma 8.1 -/

lemma segsOf_isRhoInvariant (O : Finset (SegOrbit n)) : IsRhoInvariant (segsOf O) := by
  intro s hs
  obtain ⟨o, ho, hso⟩ := mem_segsOf.1 hs
  exact mem_segsOf.2 ⟨o, ho, rhoSeg_mem_of_mem hso⟩

lemma segsOf_image_orbitOf {U : Finset (Seg n)} (hU : IsRhoInvariant U) :
    segsOf (U.image orbitOf) = U := by
  ext x
  rw [mem_segsOf]
  constructor
  · rintro ⟨o, ho, hx⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ho
    simp only [orbitOf, orbit, mem_insert, mem_singleton] at hx
    rcases hx with h | h
    · rw [h]
      exact hs
    · rw [h]
      exact hU _ hs
  · intro hx
    exact ⟨orbitOf x, mem_image_of_mem _ hx, mem_orbit_self x⟩

lemma image_orbitOf_segsOf (O : Finset (SegOrbit n)) : (segsOf O).image orbitOf = O := by
  ext o
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨o', ho', hso'⟩ := mem_segsOf.1 hs
    rw [orbitOf_eq_of_mem hso']
    exact ho'
  · intro ho
    obtain ⟨_, s, rfl⟩ := o
    exact ⟨s, mem_segsOf.2 ⟨_, ho, mem_orbit_self s⟩, rfl⟩

/-- If `U` is `ρ`-invariant and `U ∪ {s}` has no `(k+1)`-crossing, then neither has
`U ∪ {s, ρ s}`: a crossing cannot contain both `s` and `ρ s` (Lemma 7.4), and a crossing
containing `ρ s` is the half-turn of one containing `s` (proof of Lemma 8.1). -/
lemma noCrossing_insert_rhoSeg {k : ℕ} {U : Finset (Seg n)} (hU : IsRhoInvariant U) {s : Seg n}
    (h : NoCrossing k (insert s U)) : NoCrossing k (insert s (insert (rhoSeg s) U)) := by
  intro C hC hcross
  by_cases hr : rhoSeg s ∈ C
  · by_cases hs : s ∈ C ∧ s ≠ rhoSeg s
    · exact absurd (hcross (mem_coe.2 hs.1) (mem_coe.2 hr) hs.2) (not_crosses_rhoSeg s)
    · have hsub : C.image rhoSeg ⊆ insert s U := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        rcases mem_insert.1 (hC hy) with h1 | h1
        · have hsr : s = rhoSeg s := by
            by_contra hne
            exact hs ⟨h1 ▸ hy, hne⟩
          rw [h1, ← hsr]
          exact mem_insert_self _ _
        · rcases mem_insert.1 h1 with h2 | h2
          · rw [h2, rhoSeg_rhoSeg]
            exact mem_insert_self _ _
          · exact mem_insert_of_mem (hU _ h2)
      have := h _ hsub hcross.image_rhoSeg
      rwa [card_image_of_injective _ rhoSeg_injective] at this
  · apply h C _ hcross
    intro x hx
    rcases mem_insert.1 (hC hx) with h1 | h1
    · rw [h1]
      exact mem_insert_self _ _
    · rcases mem_insert.1 h1 with h2 | h2
      · exact absurd (h2 ▸ hx) hr
      · exact mem_insert_of_mem h2

/-- The union of the orbits of a facet of `D_{n,k}` is a centrally symmetric
`k`-triangulation (proof of Lemma 8.1). -/
lemma isCSTriangulation_segsOf {k : ℕ} {O : Finset (SegOrbit n)} (hO : IsDFacet k O) :
    IsCSTriangulation k (segsOf O) := by
  refine ⟨segsOf_isRhoInvariant O, hO.1, fun s hs hno => ?_⟩
  have hface : IsDFace k (insert (orbitOf s) O) := by
    unfold IsDFace
    have hset : segsOf (insert (orbitOf s) O) = insert s (insert (rhoSeg s) (segsOf O)) := by
      rw [segsOf_insert]
      ext x
      simp only [orbitOf, orbit, mem_union, mem_insert, mem_singleton, or_assoc]
    rw [hset]
    exact noCrossing_insert_rhoSeg (segsOf_isRhoInvariant O) hno
  have heq := hO.2 _ (subset_insert _ _) hface
  apply hs
  rw [← heq]
  exact mem_segsOf.2 ⟨orbitOf s, mem_insert_self _ _, mem_orbit_self s⟩

/-- The orbits of a centrally symmetric `k`-triangulation form a facet of `D_{n,k}` (proof of
Lemma 8.1). -/
lemma isDFacet_image_orbitOf {k : ℕ} {U : Finset (Seg n)} (hU : IsCSTriangulation k U) :
    IsDFacet k (U.image orbitOf) := by
  have hseg : segsOf (U.image orbitOf) = U := segsOf_image_orbitOf hU.1
  refine ⟨by unfold IsDFace; rw [hseg]; exact hU.2.1, fun O' hsub hO' => ?_⟩
  refine Subset.antisymm ?_ hsub
  intro o ho
  obtain ⟨_, s, rfl⟩ := o
  by_contra hno
  have hsU : s ∉ U := fun h => hno (mem_image.2 ⟨s, h, rfl⟩)
  apply hU.2.2 s hsU
  intro C hC hcross
  apply hO' C _ hcross
  intro x hx
  rcases mem_insert.1 (hC hx) with h | h
  · rw [h]
    exact mem_segsOf.2 ⟨_, ho, mem_orbit_self s⟩
  · rw [← hseg] at h
    exact biUnion_subset_biUnion_of_subset_left _ hsub h

/-- **Lemma 8.1.** Taking the union of the orbits is a bijection from the facets of `D_{n,k}` onto
the centrally symmetric `k`-triangulations of the `2n`-gon. -/
theorem natCard_dFacets_eq (k : ℕ) :
    Nat.card {O : Finset (SegOrbit n) // IsDFacet k O} =
      Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} := by
  apply Nat.card_congr
  exact
    { toFun := fun O => ⟨segsOf O.1, isCSTriangulation_segsOf O.2⟩
      invFun := fun U => ⟨U.1.image orbitOf, isDFacet_image_orbitOf U.2⟩
      left_inv := fun O => Subtype.ext (image_orbitOf_segsOf O.1)
      right_inv := fun U => Subtype.ext (segsOf_image_orbitOf U.2.1) }

/-- When `D_{n,k}` is pure, its facets are its faces with `2nk - k²` vertices, so these are
counted by the centrally symmetric `k`-triangulations. -/
theorem natCard_dFaces_card_eq {k : ℕ} (hT1 : DPure n k) :
    Nat.card {O : Finset (SegOrbit n) // IsDFace k O ∧ O.card = dimD n k} =
      Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} := by
  rw [← natCard_dFacets_eq]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro O
  constructor
  · rintro ⟨hO, hcard⟩
    refine ⟨hO, fun O' hsub hO' => ?_⟩
    have := hT1.1 O' hO'
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro ⟨hO, hmax⟩
    obtain ⟨O', hsub, hO', hcard⟩ := hT1.2 O hO
    rw [← hmax O' hsub hO']
    exact ⟨hO', hcard⟩

/-! ### Purity of `D_{n,k}` from (T1) -/

lemma IsShort.halfTurn {k : ℕ} {s : Seg n} (h : IsShort k s) : IsShort k (rhoSeg s) := by
  obtain ⟨a, b, hs, hle⟩ := h
  refine ⟨rho a, rho b, ?_, by rw [rho_sub_rho]; exact hle⟩
  show s.1.map rho = _
  rw [hs, Sym2.map_mk]

lemma isShort_rhoSeg_iff {k : ℕ} {s : Seg n} : IsShort k (rhoSeg s) ↔ IsShort k s :=
  ⟨fun h => by simpa only [rhoSeg_rhoSeg] using h.halfTurn, IsShort.halfTurn⟩

/-- The cyclic length of `Φ(i, v)` is `ℓ(i, v) = n - d(i, v)`, so `Φ(i, v)` is short if and only
if `n - d(i, v) ≤ k`. -/
lemma isShort_phiSeg_iff {k : ℕ} (hk : k < n) (c : Cell n) :
    IsShort k (phiSeg c) ↔ n - disp c ≤ k := by
  obtain ⟨i, v⟩ := c
  have hi := i.isLt
  have hv := v.isLt
  have hd : disp (i, v) = if i.val ≤ v.val then v.val - i.val else n + v.val - i.val :=
    val_sub_eq _ _
  rw [hd]
  unfold IsShort
  simp only [phiSeg]
  generalize hV : (⟨v.val, by omega⟩ : Fin (2 * n)) = V
  generalize hE : (⟨if i.val ≤ v.val then n + i.val else i.val, by split_ifs <;> omega⟩ :
    Fin (2 * n)) = E
  have hVv : V.val = v.val := by rw [← hV]
  have hEv : E.val = if i.val ≤ v.val then n + i.val else i.val := by rw [← hE]
  constructor
  · rintro ⟨a, b, hab, hle⟩
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2, val_sub_eq] at hle <;>
      simp only [hVv, hEv] at hle <;> split_ifs at hle ⊢ <;> omega
  · intro h
    refine ⟨V, E, rfl, ?_⟩
    rw [val_sub_eq]
    simp only [hVv, hEv]
    split_ifs at h ⊢ <;> omega

lemma mem_orbit_phiSeg_cellOf (s : Seg n) : s ∈ orbit (phiSeg (cellOf s)) := by
  rcases phiSeg_cellOf s with h | h
  · rw [h]
    exact mem_orbit_self s
  · rw [h, orbit_rhoSeg]
    exact mem_orbit_self s

/-- A ballot family containing a cell of displacement `d` has at most `n - d` cells: at most `p`
cells lie before it and at most `n - 1 - q` after it, in window coordinates `(p, q)`. -/
lemma card_le_of_isBallot {B : Finset (Cell n)} (hB : IsBallot B) {c : Cell n} (hc : c ∈ B) :
    B.card ≤ n - disp c := by
  classical
  obtain ⟨t, hnw, hord⟩ := hB
  have hinj1 : Set.InjOn (fun c' : Cell n => win t c'.1) B := fun x hx y hy h =>
    (IsBallotAt.injOn_fst ⟨hnw, hord⟩) hx hy (win_injective t h)
  have hinj2 : Set.InjOn (fun c' : Cell n => win t c'.2) B := fun x hx y hy h =>
    (IsBallotAt.injOn_snd ⟨hnw, hord⟩) hx hy (win_injective t h)
  set L := B.filter (fun c' => win t c'.1 < win t c.1) with hL
  set R := B.filter (fun c' => win t c.2 < win t c'.2) with hR
  have hsub : B ⊆ L ∪ {c} ∪ R := by
    intro x hx
    rcases lt_trichotomy (win t x.1) (win t c.1) with h | h | h
    · simp [hL, hx, h]
    · have : x = c := hinj1 hx hc h
      simp [this]
    · have := (hord c hc x hx).1 h
      simp [hR, hx, this]
  have hLc : L.card ≤ win t c.1 := by
    calc L.card = (L.image fun c' => win t c'.1).card :=
          (card_image_of_injOn (hinj1.mono (coe_subset.2 (filter_subset _ _)))).symm
      _ ≤ (range (win t c.1)).card := by
          apply card_le_card
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          rw [hL, mem_filter] at hx
          exact mem_range.2 hx.2
      _ = win t c.1 := card_range _
  have hRc : R.card ≤ n - 1 - win t c.2 := by
    calc R.card = (R.image fun c' => win t c'.2).card :=
          (card_image_of_injOn (hinj2.mono (coe_subset.2 (filter_subset _ _)))).symm
      _ ≤ (Ioo (win t c.2) n).card := by
          apply card_le_card
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          rw [hR, mem_filter] at hx
          exact mem_Ioo.2 ⟨hx.2, win_lt t x.2⟩
      _ = n - 1 - win t c.2 := by
          rw [Nat.card_Ioo]
          omega
  have hcard := card_le_card hsub
  have h3 := card_union_le (L ∪ {c}) R
  have h4 := card_union_le L {c}
  rw [card_singleton] at h4
  have hd := disp_eq_win t c
  have hpq := hnw c hc
  rw [if_pos hpq] at hd
  have := win_lt t c.2
  omega

/-- A crossing that contains a short segment has at most `k` segments (Section 8). -/
lemma card_le_of_isShort {k : ℕ} (hk : k < n) {C : Finset (Seg n)} (hcross : IsCrossing C)
    {s : Seg n} (hs : s ∈ C) (hshort : IsShort k s) : C.card ≤ k := by
  classical
  have hCF : C ⊆ segsOf ((C.image cellOf).image phi) := by
    intro x hx
    exact mem_segsOf.2 ⟨phi (cellOf x), mem_image_of_mem _ (mem_image_of_mem _ hx),
      mem_orbit_phiSeg_cellOf x⟩
  obtain ⟨B, hBF, hB, hBcard⟩ := exists_ballot_of_isCrossing hCF hcross
  have hFC : (C.image cellOf).card ≤ C.card := card_image_le
  have hBeq : B = C.image cellOf := eq_of_subset_of_card_le hBF (by omega)
  have hcB : cellOf s ∈ B := by
    rw [hBeq]
    exact mem_image_of_mem _ hs
  have h1 := card_le_of_isBallot hB hcB
  have h2 : n - disp (cellOf s) ≤ k := by
    rw [← isShort_phiSeg_iff hk]
    rcases phiSeg_cellOf s with h | h
    · rw [h]
      exact hshort
    · rw [h]
      exact hshort.halfTurn
  omega

/-- An orbit is *short* if it contains a short segment; then both of its segments are short. -/
def IsShortOrbit (k : ℕ) (o : SegOrbit n) : Prop := ∃ s ∈ o.1, IsShort k s

lemma IsShortOrbit.isShort {k : ℕ} {o : SegOrbit n} (h : IsShortOrbit k o) :
    ∀ s ∈ o.1, IsShort k s := by
  obtain ⟨s', hs', hshort⟩ := h
  intro s hs
  have h1 : orbit s = orbit s' :=
    congrArg Subtype.val ((orbitOf_eq_of_mem hs).trans (orbitOf_eq_of_mem hs').symm)
  have h2 : s ∈ orbit s' := by
    rw [← h1]
    exact mem_orbit_self s
  simp only [orbit, mem_insert, mem_singleton] at h2
  rcases h2 with h | h
  · rw [h]
    exact hshort
  · rw [h]
    exact hshort.halfTurn

lemma isShortOrbit_phi_iff {k : ℕ} (hk : k < n) (c : Cell n) :
    IsShortOrbit k (phi c) ↔ n - disp c ≤ k := by
  rw [← isShort_phiSeg_iff hk]
  constructor
  · rintro ⟨s, hs, hshort⟩
    simp only [phi, orbit, mem_insert, mem_singleton] at hs
    rcases hs with h | h
    · rw [h] at hshort
      exact hshort
    · rw [h] at hshort
      exact isShort_rhoSeg_iff.1 hshort
  · intro h
    exact ⟨phiSeg c, mem_orbit_self _, h⟩

variable (n) in
/-- The cells `c` with `n - d(c) ≤ k`; under `Φ` they correspond to the short orbits. -/
def shortCells (k : ℕ) : Finset (Cell n) := univ.filter fun c => n - disp c ≤ k

variable (n) in
/-- The short orbits, the vertex set of the simplex factor in `D_{n,k} = D*_{n,k} ⋆ 2^{K_{n,k}}`. -/
def shortOrbits (k : ℕ) : Finset (SegOrbit n) := (shortCells n k).image phi

lemma mem_shortOrbits {k : ℕ} (hk : k < n) {o : SegOrbit n} :
    o ∈ shortOrbits n k ↔ IsShortOrbit k o := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := mem_image.1 h
    exact (isShortOrbit_phi_iff hk c).2 (mem_filter.1 hc).2
  · intro h
    obtain ⟨c, rfl⟩ := phi_bijective.2 o
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (isShortOrbit_phi_iff hk c).1 h⟩)

omit [NeZero n] in
/-- The displacements `d` with `n - d ≤ k`, numbered from `0`. -/
def finShortEquiv {k : ℕ} (hk : k ≤ n) : {d : Fin n // n - d.val ≤ k} ≃ Fin k where
  toFun d := ⟨d.1.val - (n - k), by have := d.1.isLt; have := d.2; omega⟩
  invFun j := ⟨⟨n - k + j.val, by have := j.isLt; omega⟩, by
    show n - (n - k + j.val) ≤ k
    omega⟩
  left_inv d := by
    apply Subtype.ext
    apply Fin.ext
    show n - k + (d.1.val - (n - k)) = d.1.val
    have := d.1.isLt
    have := d.2
    omega
  right_inv j := by
    apply Fin.ext
    show n - k + j.val - (n - k) = j.val
    omega

omit [NeZero n] in
lemma card_fin_short {k : ℕ} (hk : k ≤ n) : Fintype.card {d : Fin n // n - d.val ≤ k} = k :=
  (Fintype.card_congr (finShortEquiv hk)).trans (Fintype.card_fin k)

/-- Cells with `n - d ≤ k`, as pairs (position, displacement). -/
def shortCellEquiv (k : ℕ) :
    {c : Cell n // n - disp c ≤ k} ≃ Fin n × {d : Fin n // n - d.val ≤ k} where
  toFun c := (c.1.1, ⟨c.1.2 - c.1.1, c.2⟩)
  invFun p := ⟨(p.1, p.2.1 + p.1), by
    show n - ((p.2.1 + p.1) - p.1).val ≤ k
    rw [add_sub_cancel_right]
    exact p.2.2⟩
  left_inv c := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv p := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))

/-- There are `nk` cells with `n - d ≤ k`: `k` displacements for each position. -/
lemma card_shortCells {k : ℕ} (hk : k ≤ n) : (shortCells n k).card = n * k := by
  unfold shortCells
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (shortCellEquiv k), Fintype.card_prod, Fintype.card_fin,
    card_fin_short hk]

lemma card_shortOrbits {k : ℕ} (hk : k < n) : (shortOrbits n k).card = n * k := by
  rw [shortOrbits, card_image_of_injective _ phi_injective, card_shortCells hk.le]

omit [NeZero n] in
lemma dimD_eq_add {k : ℕ} (hk : k ≤ n) : dimD n k = k * (n - k) + n * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold dimD
  rw [Nat.add_sub_cancel_left]
  have : 2 * (k + m) * k = k ^ 2 + (k * m + (k + m) * k) := by ring
  rw [this, Nat.add_sub_cancel_left]

/-- **(T1) implies purity of `D_{n,k}`** (Section 8). The short orbits lie in no
`(k+1)`-crossing, so `D_{n,k}` is the join of `D*_{n,k}` with the simplex on the `nk` short
orbits, and `k(n-k) + nk = 2nk - k²`. -/
theorem dPure_of_T1 {k : ℕ} (hk : k < n) (hT1 : T1 n k) : DPure n k := by
  classical
  have P1 : ∀ O : Finset (SegOrbit n), IsDFace k O →
      IsDStarFace k (O.filter fun o => ¬ IsShortOrbit k o) := by
    intro O hO
    refine ⟨fun o ho s hs hshort => (mem_filter.1 ho).2 ⟨s, hs, hshort⟩, ?_⟩
    intro C hC hcross
    exact hO C (hC.trans (biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _))) hcross
  have P2 : ∀ G : Finset (SegOrbit n), IsDFace k G → IsDFace k (G ∪ shortOrbits n k) := by
    intro G hG C hC hcross
    by_cases hsh : ∃ s ∈ C, IsShort k s
    · obtain ⟨s, hs, hshort⟩ := hsh
      exact card_le_of_isShort hk hcross hs hshort
    · push_neg at hsh
      apply hG C _ hcross
      intro x hx
      obtain ⟨o, ho, hxo⟩ := mem_segsOf.1 (hC hx)
      rcases mem_union.1 ho with ho | ho
      · exact mem_segsOf.2 ⟨o, ho, hxo⟩
      · exact absurd (((mem_shortOrbits hk).1 ho).isShort x hxo) (hsh x hx)
  have hdim := dimD_eq_add hk.le
  have hSh := card_shortOrbits (n := n) hk
  have hcover : ∀ O : Finset (SegOrbit n),
      O ⊆ (O.filter fun o => ¬ IsShortOrbit k o) ∪ shortOrbits n k := by
    intro O o ho
    by_cases h : IsShortOrbit k o
    · exact mem_union_right _ ((mem_shortOrbits hk).2 h)
    · exact mem_union_left _ (mem_filter.2 ⟨ho, h⟩)
  refine ⟨fun O hO => ?_, fun O hO => ?_⟩
  · have h1 := hT1.1 _ (P1 O hO)
    have h2 := (card_le_card (hcover O)).trans (card_union_le _ _)
    omega
  · obtain ⟨G, hG0, hG, hGcard⟩ := hT1.2 _ (P1 O hO)
    have hdisj : Disjoint G (shortOrbits n k) := by
      rw [disjoint_left]
      intro o hoG hoS
      obtain ⟨s, hs, hshort⟩ := (mem_shortOrbits hk).1 hoS
      exact hG.1 o hoG s hs hshort
    refine ⟨G ∪ shortOrbits n k, (hcover O).trans (union_subset_union hG0 subset_rfl),
      P2 G hG.2, ?_⟩
    rw [card_union_eq_card_add_card.2 hdisj, hGcard, hSh, hdim]

/-- `∏_{j<r} (a + j + 1) / (b + j + 1) = (a + r)! b! / (a! (b + r)!)`. -/
lemma prod_range_div_eq (a b r : ℕ) :
    ∏ j ∈ range r, ((a + j + 1 : ℚ) / (b + j + 1)) =
      ((a + r).factorial * b.factorial : ℚ) / (a.factorial * (b + r).factorial) := by
  induction r with
  | zero =>
    simp only [prod_range_zero, add_zero]
    rw [div_self]
    have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hb : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    exact mul_ne_zero ha hb
  | succ r ih =>
    rw [prod_range_succ, ih, show a + (r + 1) = (a + r) + 1 by omega,
      show b + (r + 1) = (b + r) + 1 by omega, Nat.factorial_succ (a + r),
      Nat.factorial_succ (b + r)]
    have ha : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hbr : ((b + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h1 : (b : ℚ) + r + 1 ≠ 0 := by positivity
    push_cast
    field_simp

omit [NeZero n] in
/-- The double product `∏_{i,j=1}^{n-k} (i + j + k - 1) / (i + j - 1)` of the proof of Lemma 8.2
equals `∏_{i=0}^{n-k-1} (n+i)! i! / ((k+i)! (n-k+i)!)`. -/
theorem doubleProd_eq_degreeFormula {k : ℕ} (hk : k ≤ n) :
    ∏ i ∈ range (n - k), ∏ j ∈ range (n - k), ((i + j + k + 1 : ℚ) / (i + j + 1)) =
      degreeFormula n k := by
  unfold degreeFormula
  apply prod_congr rfl
  intro i _
  calc ∏ j ∈ range (n - k), ((i + j + k + 1 : ℚ) / (i + j + 1))
      = ∏ j ∈ range (n - k), ((((i + k : ℕ) : ℚ) + j + 1) / (i + j + 1)) := by
        apply prod_congr rfl
        intro j _
        push_cast
        ring
    _ = (((i + k) + (n - k)).factorial * i.factorial : ℚ) /
          ((i + k).factorial * (i + (n - k)).factorial) := prod_range_div_eq _ _ _
    _ = ((n + i).factorial * i.factorial : ℚ) / ((k + i).factorial * (n - k + i).factorial) := by
        rw [show i + k + (n - k) = n + i by omega, show i + (n - k) = n - k + i by omega,
          Nat.add_comm i k]

omit [NeZero n] in
/-- The product over `h` in (T2) telescopes:
`∏_{h<k} (h + c + 2) / (h + c + 1) = (k + c + 1) / (c + 1)`. -/
lemma prod_range_telescope (c : ℚ) (hc : 0 ≤ c) (k : ℕ) :
    ∏ h ∈ range k, (((h : ℚ) + c + 2) / (h + c + 1)) = (k + c + 1) / (c + 1) := by
  induction k with
  | zero =>
    simp only [prod_range_zero, Nat.cast_zero, zero_add]
    rw [div_self (by linarith)]
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h1 : c + 1 ≠ 0 := by linarith
    have h2 : (k : ℚ) + c + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    try ring

omit [NeZero n] in
/-- **Lemma 8.2.** The count `∏_{h=1}^{k} ∏_{i,j=1}^{n-k} (h+i+j-1)/(h+i+j-2)` of (T2) equals the
degree `∏_{i=0}^{n-k-1} (n+i)! i! / ((k+i)! (n-k+i)!)` of (D2). -/
theorem tripleProd_eq_degreeFormula {k : ℕ} (hk : k ≤ n) :
    ∏ h ∈ range k, ∏ i ∈ range (n - k), ∏ j ∈ range (n - k),
      ((h + i + j + 2 : ℚ) / (h + i + j + 1)) = degreeFormula n k := by
  rw [← doubleProd_eq_degreeFormula hk]
  conv_lhs => rw [prod_comm]
  apply prod_congr rfl
  intro i _
  conv_lhs => rw [prod_comm]
  apply prod_congr rfl
  intro j _
  have := prod_range_telescope ((i : ℚ) + j) (by positivity) k
  calc ∏ h ∈ range k, ((h + i + j + 2 : ℚ) / (h + i + j + 1))
      = ∏ h ∈ range k, (((h : ℚ) + (i + j) + 2) / (h + (i + j) + 1)) := by
        apply prod_congr rfl
        intro h _
        ring_nf
    _ = (i + j + k + 1 : ℚ) / (i + j + 1) := by
        rw [this]
        ring_nf

end ZetaLis
