import ZetaLis.Energy
import ZetaLis.Triangulations

/-!
# Proof of Theorem 3 (Section 9)

**Theorem 3 (Gröbner basis).** Let `1 ≤ M ≤ n - 1` and let `m` be a `γ`-compatible monomial
order, for example the order `≻` of Section 3 (`ZetaLis.cyclicOrder`). Then the `(M+1)`-minors of
the generic matrix form a Gröbner basis of `I_{M+1}` for `m`, and `in_m(I_{M+1}) = J_M`.

The imported facts (T1), (T2) and (D2) are explicit hypotheses (see `ZetaLis.Imported`). Only the
upper-bound half of (T2) is needed (`ZetaLis.T2le`).

The proof follows Section 9:

1. *Containment*: `J ⊆ in(I)` (Proposition 6.4, `ZetaLis.ballotIdeal_le_initialIdeal`).
2. *Equal multiplicities*: by Theorem 4 and (T1) (via `ZetaLis.dPure_of_T1`), `Δ_M` is pure of
   dimension `D - 1` (`ZetaLis.deltaFace_card_le`, `ZetaLis.exists_deltaFacet`); by Lemmas 8.1,
   8.2 and (T2) it has `e(S/I)` facets (`ZetaLis.natCard_deltaFacets`).
3. *Equality*: a monomial `x^A ∈ in(I) \ J` would give, for large `t`, at least
   `binom(t - |A| - 1, D - 1)` monomials of degree `t` that are standard for `J` but not for
   `in(I)`.
4. *Contradiction*: comparing the growth of the Hilbert functions
   (`ZetaLis.multiplicity_le`) gives `e(S/I) ≤ e(S/J) - 1`.
-/

namespace ZetaLis

open MvPolynomial Finset Filter Topology

open scoped MonomialOrder

/-! ### The multiplicity comparison (steps 4 and 5 of Section 9) -/

/-- Let `h` and `g` be functions `ℕ → ℕ` with `h(t) / t^{D-1} → e / (D-1)!`. Suppose that
`h(t) + binom(t - A - 1, D - 1) ≤ g(t)` for large `t`, and
`g(t) ≤ f t^{D-1} / (D-1)! + c t^{D-2}` for `t ≥ 1`. Then `e ≤ f - 1`. -/
theorem multiplicity_le {D : ℕ} (hD : 2 ≤ D) {h g : ℕ → ℕ} {e f c : ℝ} {A T : ℕ}
    (hh : Tendsto (fun t : ℕ => (h t : ℝ) / (t : ℝ) ^ (D - 1)) atTop
      (𝓝 (e / (D - 1).factorial)))
    (hhg : ∀ t ≥ T, h t + (t - A - 1).choose (D - 1) ≤ g t)
    (hg : ∀ t ≥ 1, (g t : ℝ) ≤
      f * (t : ℝ) ^ (D - 1) / (D - 1).factorial + c * (t : ℝ) ^ (D - 2)) :
    e ≤ f - 1 := by
  obtain ⟨s, hs⟩ : ∃ s, D - 1 = s + 1 := ⟨D - 2, by omega⟩
  have hD2 : D - 2 = s := by omega
  rw [hs] at hh hhg hg
  rw [hD2] at hg
  have hfac : (0 : ℝ) < ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq : Tendsto (fun t : ℕ => ((t : ℝ) - ((A + s + 1 : ℕ) : ℝ)) / t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 : ℝ) - ((A + s + 1 : ℕ) : ℝ) / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    show (1 : ℝ) - ((A + s + 1 : ℕ) : ℝ) / t = ((t : ℝ) - ((A + s + 1 : ℕ) : ℝ)) / t
    field_simp
  have hu : Tendsto (fun t : ℕ => f / ((s + 1).factorial : ℝ) + c / t -
      (((t : ℝ) - ((A + s + 1 : ℕ) : ℝ)) / t) ^ (s + 1) / ((s + 1).factorial : ℝ)) atTop
      (𝓝 (f / ((s + 1).factorial : ℝ) + 0 - 1 ^ (s + 1) / ((s + 1).factorial : ℝ))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)).sub
      ((hq.pow (s + 1)).div_const _)
  have hev : ∀ᶠ t : ℕ in atTop, (h t : ℝ) / (t : ℝ) ^ (s + 1) ≤
      f / ((s + 1).factorial : ℝ) + c / t -
        (((t : ℝ) - ((A + s + 1 : ℕ) : ℝ)) / t) ^ (s + 1) / ((s + 1).factorial : ℝ) := by
    filter_upwards [eventually_ge_atTop (max T (A + s + 2))] with t ht
    have htT : T ≤ t := le_of_max_le_left ht
    have htb : A + s + 2 ≤ t := le_of_max_le_right ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have ht0 : (t : ℝ) ≠ 0 := htpos.ne'
    have hF0 : ((s + 1).factorial : ℝ) ≠ 0 := hfac.ne'
    have h1 : (h t : ℝ) + ((t - A - 1).choose (s + 1) : ℝ) ≤ g t := by
      exact_mod_cast hhg t htT
    have h2 := hg t (by omega)
    have h3 := Nat.pow_le_choose (α := ℝ) (s + 1) (t - A - 1)
    have h4 : ((t - A - 1 + 1 - (s + 1) : ℕ) : ℝ) = (t : ℝ) - ((A + s + 1 : ℕ) : ℝ) := by
      rw [show t - A - 1 + 1 - (s + 1) = t - (A + s + 1) by omega, Nat.cast_sub (by omega)]
    simp only [Nat.cast_pow, h4] at h3
    have key : (h t : ℝ) ≤ f * (t : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) + c * (t : ℝ) ^ s -
        ((t : ℝ) - ((A + s + 1 : ℕ) : ℝ)) ^ (s + 1) / ((s + 1).factorial : ℝ) := by
      linarith
    rw [div_le_iff₀ (pow_pos htpos _)]
    refine key.trans (le_of_eq ?_)
    rw [div_pow]
    field_simp
    ring
  have hlim := le_of_tendsto_of_tendsto hh hu hev
  rw [add_zero, one_pow, ← sub_div] at hlim
  exact (div_le_div_iff_of_pos_right hfac).1 hlim

variable {n : ℕ} [NeZero n]

lemma two_le_dimD {M : ℕ} (hM : 1 ≤ M) (hMn : M < n) : 2 ≤ dimD n M := by
  obtain ⟨p, rfl⟩ : ∃ p, n = M + 1 + p := ⟨n - M - 1, by omega⟩
  unfold dimD
  have : 2 * (M + 1 + p) * M = M ^ 2 + (M ^ 2 + 2 * M + 2 * p * M) := by ring
  rw [this, Nat.add_sub_cancel_left]
  omega

/-! ### Transporting faces along `Φ` -/

/-- `Φ` on sets of cells, as an equivalence `Finset (Cell n) ≃ Finset (SegOrbit n)`. -/
noncomputable def phiFinset : Finset (Cell n) ≃ Finset (SegOrbit n) :=
  (Equiv.ofBijective phi phi_bijective).finsetCongr

lemma phiFinset_apply (F : Finset (Cell n)) : phiFinset F = F.image phi := by
  rw [phiFinset, Equiv.finsetCongr_apply, map_eq_image]
  rfl

lemma card_phiFinset (F : Finset (Cell n)) : (phiFinset F).card = F.card := by
  rw [phiFinset, Equiv.finsetCongr_apply, card_map]

lemma phiFinset_subset_iff {F G : Finset (Cell n)} : phiFinset F ⊆ phiFinset G ↔ F ⊆ G := by
  rw [phiFinset, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, map_subset_map]

lemma isDeltaFace_iff_phi (M : ℕ) (F : Finset (Cell n)) :
    IsDeltaFace M F ↔ IsDFace M (phiFinset F) := by
  rw [phiFinset_apply]
  exact isDeltaFace_iff_isDFace M F

/-- Purity of `Δ_M`, first half: every face has at most `D = 2nM - M²` cells (Theorem 4 and
purity of `D_{n,M}`). -/
theorem deltaFace_card_le {M : ℕ} (hT1 : DPure n M) {F : Finset (Cell n)} (hF : IsDeltaFace M F) :
    F.card ≤ dimD n M := by
  have := hT1.1 _ ((isDeltaFace_iff_phi M F).1 hF)
  rwa [card_phiFinset] at this

/-- Purity of `Δ_M`, second half: every face lies in a face with `D = 2nM - M²` cells
(Theorem 4 and purity of `D_{n,M}`). -/
theorem exists_deltaFacet {M : ℕ} (hT1 : DPure n M) {F : Finset (Cell n)} (hF : IsDeltaFace M F) :
    ∃ G, F ⊆ G ∧ IsDeltaFace M G ∧ G.card = dimD n M := by
  obtain ⟨O', hsub, hO', hcard⟩ := hT1.2 _ ((isDeltaFace_iff_phi M F).1 hF)
  refine ⟨phiFinset.symm O', ?_, ?_, ?_⟩
  · rw [← phiFinset_subset_iff, Equiv.apply_symm_apply]
    exact hsub
  · rw [isDeltaFace_iff_phi, Equiv.apply_symm_apply]
    exact hO'
  · rw [← card_phiFinset, Equiv.apply_symm_apply]
    exact hcard

/-- The number of facets of `Δ_M` is the degree `e(S/I_{M+1})` of (D2)
(Theorem 4, Lemma 8.1, purity of `D_{n,M}`, (T2) and Lemma 8.2). -/
theorem natCard_deltaFacets {M : ℕ} (hM : M ≤ n) (hT1 : DPure n M) (hT2 : T2 n M) :
    (Nat.card {F : Finset (Cell n) // IsDeltaFace M F ∧ F.card = dimD n M} : ℚ) =
      degreeFormula n M := by
  have e1 : Nat.card {F : Finset (Cell n) // IsDeltaFace M F ∧ F.card = dimD n M} =
      Nat.card {O : Finset (SegOrbit n) // IsDFace M O ∧ O.card = dimD n M} :=
    Nat.card_congr (phiFinset.subtypeEquiv fun F => by
      rw [isDeltaFace_iff_phi, card_phiFinset])
  rw [e1, natCard_dFaces_card_eq hT1, hT2, tripleProd_eq_degreeFormula hM]

/-- The number of facets of `Δ_M` is at most the degree `e(S/I_{M+1})`, from the upper-bound half
of (T2). -/
theorem natCard_deltaFacets_le {M : ℕ} (hM : M ≤ n) (hT1 : DPure n M) (hT2 : T2le n M) :
    (Nat.card {F : Finset (Cell n) // IsDeltaFace M F ∧ F.card = dimD n M} : ℚ) ≤
      degreeFormula n M := by
  have e1 : Nat.card {F : Finset (Cell n) // IsDeltaFace M F ∧ F.card = dimD n M} =
      Nat.card {O : Finset (SegOrbit n) // IsDFace M O ∧ O.card = dimD n M} :=
    Nat.card_congr (phiFinset.subtypeEquiv fun F => by
      rw [isDeltaFace_iff_phi, card_phiFinset])
  rw [e1, natCard_dFaces_card_eq hT1, ← tripleProd_eq_degreeFormula hM]
  exact hT2

/-! ### Theorem 3 -/

variable (n) in
open Classical in
/-- The nonempty faces of `Δ_M`. -/
noncomputable def deltaFaces (M : ℕ) : Finset (Finset (Cell n)) :=
  (univ : Finset (Finset (Cell n))).filter fun F => IsDeltaFace M F ∧ F.Nonempty

variable (n) in
open Classical in
/-- The number of monomials of degree `t` whose support is a face of `Δ_M`, i.e. the number of
standard monomials of `J_M` in degree `t`. -/
noncomputable def faceCount (M t : ℕ) : ℕ :=
  ((monomialsDeg (Cell n) t).filter fun b => IsDeltaFace M b.support).card

variable (K : Type*) [Field K]

/-- The key step of Section 9 (steps 3–5): `in_m(I_{M+1}) ⊆ J_M`. -/
theorem initialIdeal_le_ballotIdeal {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD2 : D2 K n M) :
    initialIdeal m (minorIdeal K n (M + 1)) ≤ ballotIdeal K n M := by
  classical
  have hD : 2 ≤ dimD n M := two_le_dimD hM hMn
  have hJ := ballotIdeal_le_initialIdeal (K := K) hm M
  have hP : DPure n M := dPure_of_T1 hMn hT1
  by_contra hle
  -- Step 3: a leading monomial `x^a ∈ in(I)` outside `J`, and a facet containing its support.
  obtain ⟨a, ha, haJ⟩ : ∃ a ∈ leadingExps m (minorIdeal K n (M + 1)),
      monomial a (1 : K) ∉ ballotIdeal K n M := by
    by_contra h
    push_neg at h
    apply hle
    apply Ideal.span_le.2
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  have haI : monomial a (1 : K) ∈ initialIdeal m (minorIdeal K n (M + 1)) :=
    monomial_mem_initialIdeal_iff.2 ⟨a, ha, le_rfl⟩
  have haface : IsDeltaFace M a.support := by
    by_contra h
    exact haJ (monomial_mem_ballotIdeal_iff.2 h)
  obtain ⟨Fa, hsub, hFa, hFacard⟩ := exists_deltaFacet hP haface
  have hFane : Fa.Nonempty := card_pos.1 (by omega)
  -- Step 4: `H_{S/I}(t) + binom(t - |a| - 1, D - 1) ≤ H_{S/J}(t)`.
  have hhg : ∀ t ≥ a.degree + 1,
      hilbertFn K (minorIdeal K n (M + 1)) t + (t - a.degree - 1).choose (dimD n M - 1) ≤
        faceCount n M t := by
    intro t ht
    have hmac : hilbertFn K (minorIdeal K n (M + 1)) t = stdCount m (minorIdeal K n (M + 1)) t :=
      hilbertFn_eq_stdCount m (minors K n (M + 1)) (minors_isHomogeneous _) t
    rw [hmac, stdCount_eq_card]
    unfold faceCount
    set S1 := (monomialsDeg (Cell n) t).filter
      fun b => monomial b (1 : K) ∉ initialIdeal m (minorIdeal K n (M + 1)) with hS1
    set E := ((monomialsDeg (Cell n) (t - a.degree)).filter fun b => b.support = Fa).image
      fun b => a + b with hE
    have hS1sub : S1 ⊆ (monomialsDeg (Cell n) t).filter fun b => IsDeltaFace M b.support := by
      intro b hb
      rw [hS1, mem_filter] at hb
      refine mem_filter.2 ⟨hb.1, ?_⟩
      by_contra h
      exact hb.2 (hJ (monomial_mem_ballotIdeal_iff.2 h))
    have hEsub : E ⊆ (monomialsDeg (Cell n) t).filter fun b => IsDeltaFace M b.support := by
      intro b hb
      rw [hE, mem_image] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      rw [mem_filter, mem_monomialsDeg] at hb'
      refine mem_filter.2 ⟨?_, ?_⟩
      · rw [mem_monomialsDeg, map_add, hb'.1]
        omega
      · rw [Finsupp.support_add_eq_union, hb'.2, union_eq_right.2 hsub]
        exact hFa
    have hdisj : Disjoint S1 E := by
      rw [disjoint_left]
      intro b hb hbE
      rw [hS1, mem_filter] at hb
      rw [hE, mem_image] at hbE
      obtain ⟨b', -, rfl⟩ := hbE
      exact hb.2 (monomial_mem_initialIdeal_of_le haI le_self_add)
    have hEcard : E.card = (t - a.degree - 1).choose (dimD n M - 1) := by
      rw [hE, card_image_of_injective _ (add_right_injective a),
        card_support_eq Fa hFane (by omega), hFacard]
    rw [← hEcard, ← card_union_eq_card_add_card.2 hdisj]
    exact card_le_card (union_subset hS1sub hEsub)
  -- Step 5: `H_{S/J}(t) ≤ #facets · t^{D-1} / (D-1)! + #faces · t^{D-2}`.
  have hg : ∀ t ≥ 1, (faceCount n M t : ℝ) ≤
      (((deltaFaces n M).filter fun F => F.card = dimD n M).card : ℝ) *
          (t : ℝ) ^ (dimD n M - 1) / (dimD n M - 1).factorial +
        ((deltaFaces n M).card : ℝ) * (t : ℝ) ^ (dimD n M - 2) := by
    intro t ht
    have hcount : faceCount n M t = ∑ F ∈ deltaFaces n M, (t - 1).choose (F.card - 1) :=
      card_face_monomials (IsDeltaFace M) ht
    rw [hcount, Nat.cast_sum]
    have hterm : ∀ F ∈ deltaFaces n M, (((t - 1).choose (F.card - 1) : ℕ) : ℝ) ≤
        (if F.card = dimD n M then (t : ℝ) ^ (dimD n M - 1) / (dimD n M - 1).factorial else 0) +
          (t : ℝ) ^ (dimD n M - 2) := by
      intro F hF
      unfold deltaFaces at hF
      have hFface : IsDeltaFace M F := (mem_filter.1 hF).2.1
      have hFle := deltaFace_card_le hP hFface
      have htpow : (0 : ℝ) ≤ (t : ℝ) ^ (dimD n M - 2) := by positivity
      split_ifs with hFD
      · rw [hFD]
        have h1 : (((t - 1).choose (dimD n M - 1) : ℕ) : ℝ) ≤
            ((t - 1 : ℕ) : ℝ) ^ (dimD n M - 1) / (dimD n M - 1).factorial := by
          exact_mod_cast Nat.choose_le_pow_div (α := ℝ) (dimD n M - 1) (t - 1)
        have h2 : ((t - 1 : ℕ) : ℝ) ^ (dimD n M - 1) ≤ (t : ℝ) ^ (dimD n M - 1) := by
          apply pow_le_pow_left₀ (Nat.cast_nonneg _)
          exact_mod_cast Nat.sub_le t 1
        have h3 : ((t - 1 : ℕ) : ℝ) ^ (dimD n M - 1) / (dimD n M - 1).factorial ≤
            (t : ℝ) ^ (dimD n M - 1) / (dimD n M - 1).factorial :=
          div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
        linarith
      · rw [zero_add]
        have h1 : (t - 1).choose (F.card - 1) ≤ t ^ (dimD n M - 2) :=
          calc (t - 1).choose (F.card - 1) ≤ (t - 1) ^ (F.card - 1) := Nat.choose_le_pow _ _
            _ ≤ t ^ (F.card - 1) := Nat.pow_le_pow_left (Nat.sub_le t 1) _
            _ ≤ t ^ (dimD n M - 2) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h1
    refine (sum_le_sum hterm).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    ring
  -- The comparison.
  have hcmp := multiplicity_le hD hD2 hhg hg
  have hfacets : (((deltaFaces n M).filter fun F => F.card = dimD n M).card : ℝ) ≤
      (degreeFormula n M : ℝ) := by
    have h1 := natCard_deltaFacets_le (n := n) hMn.le hP hT2
    have h2 : Nat.card {F : Finset (Cell n) // IsDeltaFace M F ∧ F.card = dimD n M} =
        ((deltaFaces n M).filter fun F => F.card = dimD n M).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext F
      simp only [deltaFaces, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hF, hcard⟩
        exact ⟨⟨hF, card_pos.1 (by omega)⟩, hcard⟩
      · rintro ⟨⟨hF, -⟩, hcard⟩
        exact ⟨hF, hcard⟩
    rw [h2] at h1
    exact_mod_cast h1
  linarith

/-- **Theorem 3 (Gröbner basis).** Let `1 ≤ M ≤ n - 1` and let `m` be a `γ`-compatible monomial
order. Assume (T1), (T2) (only its upper bound `T2le`) and (D2). Then `in_m(I_{M+1}) = J_M`,
and the `(M+1)`-minors form a Gröbner basis of `I_{M+1}` for `m`. -/
theorem theorem3 {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD2 : D2 K n M) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) := by
  have heq : initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M :=
    le_antisymm (initialIdeal_le_ballotIdeal K hM hMn hm hT1 hT2 hD2)
      (ballotIdeal_le_initialIdeal hm M)
  refine ⟨heq, ?_⟩
  unfold IsGroebnerBasis
  refine ⟨Ideal.subset_span, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.2
    rintro _ ⟨_, ⟨f, ⟨hf, hf0⟩, rfl⟩, rfl⟩
    exact monomial_degree_mem_initialIdeal (Ideal.subset_span hf) hf0
  · rw [heq]
    apply Ideal.span_le.2
    rintro _ ⟨_, ⟨B, ⟨hB, hcard⟩, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨_, sqExp_mem_degree_minors hm hB hcard, rfl⟩

/-- **Theorem 3, equivalent form.** A monomial is standard for `in_m(I_{M+1})` if and only if its
support contains no ballot family of size `M + 1`. -/
theorem monomial_mem_initialIdeal_iff_ballot {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD2 : D2 K n M) (a : Cell n →₀ ℕ) :
    monomial a (1 : K) ∉ initialIdeal m (minorIdeal K n (M + 1)) ↔
      ∀ B ⊆ a.support, IsBallot B → B.card ≤ M := by
  rw [(theorem3 K hM hMn hm hT1 hT2 hD2).1, monomial_mem_ballotIdeal_iff, not_not]
  rfl

/-- **Theorem 3 for the order `≻` of Section 3.** -/
theorem theorem3_cyclicOrder {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD2 : D2 K n M) :
    initialIdeal (cyclicOrder n) (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis (cyclicOrder n) (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3 K hM hMn cyclicOrder_isGammaCompatible hT1 hT2 hD2

end ZetaLis
