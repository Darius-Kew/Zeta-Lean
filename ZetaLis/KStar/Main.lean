import ZetaLis.KStar.Diam
import ZetaLis.D1.Main

/-!
# (T1): purity of `D*_{n,k}`

**`ZetaLis.t1`** proves `ZetaLis.T1 n k` for every `k`, following Pilaud–Santos [PS] for the
type-A counts and a half-turn argument for the diameters:

* a `k`-triangulation of the `2n`-gon has `2n - 2k` stars and `k (2n - 2k - 1)` relevant
  (non-short) edges (`ZetaLis.KStar.card_stars`, `ZetaLis.KStar.card_relSegs`; [PS,
  Corollary 4.4]);
* a centrally symmetric one has exactly `k` diameters (`ZetaLis.KStar.card_diam`);
* so the number of half-turn orbits of its relevant edges is `(k (2n - 2k - 1) + k) / 2 =
  k (n - k)` (`ZetaLis.card_relOrbits`).

Every face of `D*_{n,k}` extends to a facet of `D_{n,k}`, i.e. a centrally symmetric
`k`-triangulation (Lemma 8.1), whose non-short orbits form a face of `D*_{n,k}` with `k (n - k)`
vertices. With (D1) also proved, Theorems 2 and 3 follow from the upper bound of (T2) alone
(`ZetaLis.theorem3_of_T2`, `ZetaLis.theorem2_of_T2`).
-/

namespace ZetaLis

open Finset KStar

variable {n : ℕ} [NeZero n]

/-- Every face of `D_{n,k}` lies in a facet. -/
lemma exists_dFacet_supset {k : ℕ} {O : Finset (SegOrbit n)} (hO : IsDFace k O) :
    ∃ F, O ⊆ F ∧ IsDFacet k F := by
  classical
  obtain ⟨F, hF, hmax⟩ := (univ.filter fun F : Finset (SegOrbit n) =>
    O ⊆ F ∧ IsDFace k F).exists_max_image card ⟨O, mem_filter.2 ⟨mem_univ _, subset_rfl, hO⟩⟩
  rw [mem_filter] at hF
  refine ⟨F, hF.2.1, hF.2.2, fun F' hFF' hF' => ?_⟩
  exact (eq_of_subset_of_card_le hFF'
    (hmax F' (mem_filter.2 ⟨mem_univ _, hF.2.1.trans hFF', hF'⟩))).symm

/-- Counting orbits: for a `ρ`-invariant set of segments,
`2 · #orbits = #segments + #diameters`. -/
lemma two_mul_card_orbits {W : Finset (Seg n)} (hW : IsRhoInvariant W) :
    2 * (W.image orbitOf).card = W.card + (W.filter fun s => rhoSeg s = s).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := orbitOf) (t := W.image orbitOf)
      (fun s hs => mem_image_of_mem _ hs),
    card_eq_sum_card_fiberwise (f := orbitOf) (s := W.filter fun s => rhoSeg s = s)
      (t := W.image orbitOf) (fun s hs => mem_image_of_mem _ (mem_filter.1 hs).1),
    ← sum_add_distrib, sum_const_nat (m := 2), Nat.mul_comm]
  intro o ho
  obtain ⟨s, hs, rfl⟩ := mem_image.1 ho
  have hfib : W.filter (fun x => orbitOf x = orbitOf s) = {s, rhoSeg s} := by
    ext x
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hx⟩
      have h1 : orbit x = orbit s := congrArg Subtype.val hx
      have h2 : x ∈ orbit s := by
        rw [← h1]
        exact mem_orbit_self x
      simpa [orbit] using h2
    · rintro (rfl | rfl)
      · exact ⟨hs, rfl⟩
      · exact ⟨hW _ hs, Subtype.ext (orbit_rhoSeg s)⟩
  rw [filter_comm, hfib]
  by_cases h : rhoSeg s = s
  · have e : ({s, rhoSeg s} : Finset (Seg n)) = {s} := by
      rw [h]
      exact insert_eq_of_mem (mem_singleton_self s)
    rw [e, filter_singleton, if_pos h, card_singleton]
  · rw [card_pair (Ne.symm h)]
    have : ({s, rhoSeg s} : Finset (Seg n)).filter (fun x => rhoSeg x = x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h
      · rw [rhoSeg_rhoSeg]
        exact fun e => h e.symm
    rw [this, card_empty]

/-- Diameters are not short. -/
lemma not_isShort_of_diam {k : ℕ} (hkn : k < n) {s : Seg n} (h : rhoSeg s = s) :
    ¬ IsShort k s := by
  have e1 := diam_ends h
  rw [← toSeg_ends s, isShort_toSeg_iff (ends_ne s), e1, lift_rho_right]
  have := lift_add_lift_eq (rho_ne (ends s).1)
  rw [lift_rho_right] at this
  omega

/-- **The non-short orbits of a centrally symmetric `k`-triangulation**: there are `k(n-k)` of
them. -/
theorem card_relOrbits {k : ℕ} {U : Finset (Seg n)} (hU : IsCSTriangulation k U) (hk : 1 ≤ k)
    (hkn : k < n) : ((relSegs k U).image orbitOf).card = k * (n - k) := by
  classical
  have hK : IsKTri k U := ⟨hU.2.1, hU.2.2⟩
  have hW : IsRhoInvariant (relSegs k U) := fun s hs => by
    rw [mem_relSegs] at hs ⊢
    exact ⟨hU.1 _ hs.1, fun h => hs.2 (isShort_rhoSeg_iff.1 h)⟩
  have hD : (relSegs k U).filter (fun s => rhoSeg s = s) = U.filter (fun s => rhoSeg s = s) := by
    ext s
    rw [mem_filter, mem_filter, mem_relSegs]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, not_isShort_of_diam hkn h.2⟩, h.2⟩⟩
  have := two_mul_card_orbits hW
  rw [hD, card_diam hK hU.1 hk hkn, card_relSegs hK hk hkn] at this
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
  rw [show 2 * (k + d + 1) - 2 * k - 1 = 2 * d + 1 by omega] at this
  rw [show k + d + 1 - k = d + 1 by omega]
  nlinarith

/-- The empty set of orbits is a face of `D*_{n,k}`. -/
lemma isDStarFace_empty (k : ℕ) : IsDStarFace k (∅ : Finset (SegOrbit n)) := by
  refine ⟨fun o ho => by simp at ho, fun C hC _ => ?_⟩
  have : C = ∅ := subset_empty.1 (by simpa [segsOf] using hC)
  rw [this, card_empty]
  exact Nat.zero_le _

/-- **(T1)** [SW, Corollary 7]: `D*_{n,k}` is pure of dimension `k (n - k) - 1`. -/
theorem t1 (k : ℕ) : T1 n k := by
  classical
  -- if every face of `D*_{n,k}` is empty, (T1) holds when `k (n - k) = 0`
  have triv : (∀ O : Finset (SegOrbit n), IsDStarFace k O → O = ∅) → k * (n - k) = 0 →
      T1 n k := by
    intro hempty h0
    refine ⟨fun O hO => by rw [hempty O hO, h0]; rfl, fun O hO => ⟨O, subset_rfl, hO, ?_⟩⟩
    rw [hempty O hO, h0]
    rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine triv (fun O hO => ?_) (by simp)
    by_contra hne
    obtain ⟨o, ho⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨_, s, rfl⟩ := o
    have hs : s ∈ segsOf O := mem_segsOf.2 ⟨_, ho, mem_orbit_self s⟩
    have := hO.2 {s} (singleton_subset_iff.2 hs) (by simp [IsCrossing])
    simp at this
  rcases Nat.lt_or_ge k n with hkn | hkn
  swap
  · refine triv (fun O hO => ?_) (by rw [Nat.sub_eq_zero_of_le hkn, Nat.mul_zero])
    by_contra hne
    obtain ⟨o, ho⟩ := nonempty_iff_ne_empty.2 hne
    obtain ⟨_, s, rfl⟩ := o
    apply hO.1 _ ho s (mem_orbit_self s)
    rw [← toSeg_ends s, isShort_toSeg_iff (ends_ne s)]
    have := lift_add_lift_eq (ends_ne s)
    omega
  -- the main case `1 ≤ k < n`
  have key : ∀ O : Finset (SegOrbit n), IsDStarFace k O → ∃ O', O ⊆ O' ∧ IsDStarFace k O' ∧
      O'.card = k * (n - k) := by
    intro O hO
    obtain ⟨F, hOF, hF⟩ := exists_dFacet_supset hO.2
    have hU := isCSTriangulation_segsOf hF
    refine ⟨(relSegs k (segsOf F)).image orbitOf, ?_, ⟨?_, ?_⟩, card_relOrbits hU hk hkn⟩
    · intro o ho
      obtain ⟨_, s, rfl⟩ := o
      have hs : s ∈ relSegs k (segsOf F) := mem_relSegs.2
        ⟨mem_segsOf.2 ⟨_, hOF ho, mem_orbit_self s⟩, hO.1 _ ho s (mem_orbit_self s)⟩
      exact mem_image.2 ⟨s, hs, rfl⟩
    · intro o ho x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ho
      have hns := (mem_relSegs.1 hs).2
      simp only [orbitOf, orbit, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hns
      · exact fun h => hns (isShort_rhoSeg_iff.1 h)
    · intro C hC hcross
      apply hU.2.1 C _ hcross
      intro x hx
      obtain ⟨o, ho, hxo⟩ := mem_segsOf.1 (hC hx)
      obtain ⟨s, hs, rfl⟩ := mem_image.1 ho
      have hsU := (mem_relSegs.1 hs).1
      simp only [orbitOf, orbit, mem_insert, mem_singleton] at hxo
      rcases hxo with rfl | rfl
      · exact hsU
      · exact hU.1 _ hsU
  refine ⟨fun O hO => ?_, key⟩
  obtain ⟨O', hOO', -, hcard⟩ := key O hO
  rw [← hcard]
  exact card_le_card hOO'

/-- Purity of `D_{n,k}` (Section 8), from (T1). -/
theorem dPure {k : ℕ} (hk : k < n) : DPure n k := dPure_of_T1 hk (t1 k)

variable (K : Type*) [Field K]

/-- **Theorem 3 from (T2)** (its upper bound `T2le`). For `1 ≤ M ≤ n - 1` and every
`γ`-compatible order, `in(I_{M+1}) = J_M` and the `(M+1)`-minors form a Gröbner basis. -/
theorem theorem3_of_T2 {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m) (hT2 : T2le n M) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3_of_T1_T2 K hM hMn hm (t1 M) hT2

/-- **Theorem 2 from (T2)** (its upper bound `T2le`). `ζ` and the length of the longest
increasing subsequence are equidistributed on `S_n`. -/
theorem theorem2_of_T2 (hyp : ∀ M, 1 ≤ M → M < n → T2le n M) (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card :=
  theorem2_of_T1_T2 (fun M hM hMn => ⟨t1 M, hyp M hM hMn⟩) v

end ZetaLis
