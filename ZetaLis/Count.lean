import ZetaLis.T2.Little
import ZetaLis.Equidistribution

/-!
# Consequences of Theorem 3: the count (T2) and contingency tables

* **`ZetaLis.t2`**: the number of centrally symmetric `k`-triangulations of the `2n`-gon is
  `∏_{h ≤ k} ∏_{i, j ≤ n-k} (h+i+j-1)/(h+i+j-2)`, for `1 ≤ k ≤ n - 1` ([HW, Theorem 6],
  [RS, Theorem 7.1]). The proof of Theorem 3 only uses the upper bound; conversely Theorem 3 gives
  `in(I_{k+1}) = J_k`, so the Hilbert functions of `S/I_{k+1}` and of the Stanley–Reisner ring of
  `Δ_k` agree, and comparing their leading terms shows that `Δ_k ≅ D_{n,k}` has exactly
  `degreeFormula n k` facets (Remark 6.5 of the paper, Corollary 9.3 of the write-up).
* **`ZetaLis.card_ballotFree_eq_card_diagFree`**: for every multidegree `δ` (row sums `δ.1`,
  column sums `δ.2`), the nonnegative integer matrices of multidegree `δ` whose support contains no
  ballot family of size `M + 1` are as many as those whose support contains no diagonal family of
  size `M + 1` (Remark 6.6 of the paper, Section 11.1 of the write-up). Both count the standard
  monomials of `I_{M+1}` of multidegree `δ`, for `≻` and for `lexCell`.
-/

namespace ZetaLis

open MvPolynomial Finset Filter Topology

variable {n : ℕ} [NeZero n]

/-! ### The number of centrally symmetric `k`-triangulations -/

/-- **(T2)**, the full count, from Theorem 3 and the upper bound `T2le`. -/
theorem t2 {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : T2 n k := by
  classical
  have hD : 2 ≤ dimD n k := two_le_dimD hk hkn
  have hP : DPure n k := dPure_of_T1 hkn (t1 k)
  have hGB := (minors_groebner_basis ℚ hk hkn (cyclicOrder_isGammaCompatible (n := n))).1
  -- The Hilbert function of `S/I_{k+1}` counts the monomials whose support is a face of `Δ_k`.
  have hH : ∀ t, 1 ≤ t → (hilbertFn ℚ (minorIdeal ℚ n (k + 1)) t : ℝ) =
      ∑ F ∈ deltaFaces n k, (((t - 1).choose (F.card - 1) : ℕ) : ℝ) := by
    intro t ht
    have h1 : hilbertFn ℚ (minorIdeal ℚ n (k + 1)) t =
        stdCount (cyclicOrder n) (minorIdeal ℚ n (k + 1)) t :=
      hilbertFn_eq_stdCount (cyclicOrder n) (minors ℚ n (k + 1)) (minors_isHomogeneous _) t
    have h2 : stdCount (cyclicOrder n) (minorIdeal ℚ n (k + 1)) t = faceCount n k t := by
      rw [stdCount_eq_card]
      unfold faceCount
      congr 1
      ext a
      simp only [mem_filter]
      rw [hGB, monomial_mem_ballotIdeal_iff, not_not]
    have h3 : faceCount n k t = ∑ F ∈ deltaFaces n k, (t - 1).choose (F.card - 1) :=
      card_face_monomials (IsDeltaFace k) ht
    rw [h1, h2, h3, Nat.cast_sum]
  -- Two limits of `H(t) / t^{D-1}`.
  have hlim1 : Tendsto (fun t : ℕ => (hilbertFn ℚ (minorIdeal ℚ n (k + 1)) t : ℝ) /
      (t : ℝ) ^ (dimD n k - 1)) atTop (𝓝 ((degreeFormula n k : ℝ) / (dimD n k - 1).factorial)) :=
    D2_of_D1' ℚ hk hkn (d1 ℚ n k)
  have hlim2 := tendsto_sum_choose (D := dimD n k) (by omega) (deltaFaces n k) (fun F hF => by
    simp only [deltaFaces, mem_filter, mem_univ, true_and] at hF
    exact ⟨deltaFace_card_le hP hF.1, hF.2⟩)
  have hlim1' : Tendsto (fun t : ℕ => (∑ F ∈ deltaFaces n k,
      (((t - 1).choose (F.card - 1) : ℕ) : ℝ)) / (t : ℝ) ^ (dimD n k - 1)) atTop
      (𝓝 ((degreeFormula n k : ℝ) / (dimD n k - 1).factorial)) := by
    refine hlim1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [hH t ht]
  have hfac : ((dimD n k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hdeg : (degreeFormula n k : ℝ) =
      (((deltaFaces n k).filter fun F => F.card = dimD n k).card : ℝ) :=
    (div_left_inj' hfac).1 (tendsto_nhds_unique hlim1' hlim2)
  -- Transfer the facet count of `Δ_k` to centrally symmetric `k`-triangulations.
  have hN : Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} =
      ((deltaFaces n k).filter fun F => F.card = dimD n k).card := by
    have e1 : Nat.card {F : Finset (Cell n) // IsDeltaFace k F ∧ F.card = dimD n k} =
        Nat.card {O : Finset (SegOrbit n) // IsDFace k O ∧ O.card = dimD n k} :=
      Nat.card_congr (phiFinset.subtypeEquiv fun F => by
        rw [isDeltaFace_iff_phi, card_phiFinset])
    have e2 : Nat.card {F : Finset (Cell n) // IsDeltaFace k F ∧ F.card = dimD n k} =
        ((deltaFaces n k).filter fun F => F.card = dimD n k).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext F
      simp only [deltaFaces, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hF, hcard⟩
        exact ⟨⟨hF, card_pos.1 (by omega)⟩, hcard⟩
      · rintro ⟨⟨hF, -⟩, hcard⟩
        exact ⟨hF, hcard⟩
    rw [← natCard_dFaces_card_eq hP, ← e1, e2]
  unfold T2
  rw [tripleProd_eq_degreeFormula hkn.le, hN]
  have key : ((((deltaFaces n k).filter fun F => F.card = dimD n k).card : ℚ) : ℝ) =
      ((degreeFormula n k : ℚ) : ℝ) := by
    rw [Rat.cast_natCast]
    exact hdeg.symm
  exact Rat.cast_injective key

/-! ### Contingency tables -/

open Classical in
/-- The monomials of multidegree `δ`: row sums `δ.1` and column sums `δ.2`. -/
noncomputable def monomialsMultideg (δ : (Fin n → ℕ) × (Fin n → ℕ)) : Finset (Cell n →₀ ℕ) :=
  (monomialsDeg (Cell n) (∑ i, δ.1 i)).filter fun a => Finsupp.weight (multiW n) a = δ

lemma mem_monomialsMultideg {δ : (Fin n → ℕ) × (Fin n → ℕ)} {a : Cell n →₀ ℕ} :
    a ∈ monomialsMultideg δ ↔ Finsupp.weight (multiW n) a = δ := by
  rw [monomialsMultideg, mem_filter, mem_monomialsDeg]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    subst h
    simp only [weight_multiW, Finsupp.degree_eq_sum, Fintype.sum_prod_type]

open Classical in
/-- **Contingency tables** (Remark 6.6 of the paper). For `1 ≤ M ≤ n - 1` and every multidegree
`δ`, as many monomials of multidegree `δ` have a support without ballot family of size `M + 1` as
have a support without diagonal family of size `M + 1`. -/
theorem card_ballotFree_eq_card_diagFree {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    (δ : (Fin n → ℕ) × (Fin n → ℕ)) :
    ((monomialsMultideg δ).filter fun a => IsDeltaFace M a.support).card =
      ((monomialsMultideg δ).filter fun a => IsDiagFace M a.support).card := by
  classical
  have hD : ∀ a, a ∈ monomialsMultideg δ ↔ Finsupp.weight (multiW n) a = δ :=
    fun a => mem_monomialsMultideg
  have h1 := finrank_weighted_eq_card_std (K := ℚ) (cyclicOrder n) (multiW n)
    (minors ℚ n (M + 1)) (minors_isWeightedHomogeneous ℚ _) δ (monomialsMultideg δ) hD
  have h2 := finrank_weighted_eq_card_std (K := ℚ) (lexCell n) (multiW n)
    (minors ℚ n (M + 1)) (minors_isWeightedHomogeneous ℚ _) δ (monomialsMultideg δ) hD
  have hGB := (minors_groebner_basis ℚ hM hMn (cyclicOrder_isGammaCompatible (n := n))).1
  have e1 : ((monomialsMultideg δ).filter fun a => IsDeltaFace M a.support) =
      (monomialsMultideg δ).filter fun a =>
        monomial a (1 : ℚ) ∉ initialIdeal (cyclicOrder n) (Ideal.span (minors ℚ n (M + 1))) := by
    ext a
    simp only [mem_filter]
    rw [show Ideal.span (minors ℚ n (M + 1)) = minorIdeal ℚ n (M + 1) from rfl, hGB,
      monomial_mem_ballotIdeal_iff, not_not]
  have e2 : ((monomialsMultideg δ).filter fun a => IsDiagFace M a.support) =
      (monomialsMultideg δ).filter fun a =>
        monomial a (1 : ℚ) ∉ initialIdeal (lexCell n) (Ideal.span (minors ℚ n (M + 1))) := by
    ext a
    simp only [mem_filter]
    rw [show Ideal.span (minors ℚ n (M + 1)) = minorIdeal ℚ n (M + 1) from rfl,
      monomial_mem_initialIdeal_iff_not_isDiagFace ℚ (lexCell_isDiagonalOrder ℚ) M a, not_not]
  rw [e1, e2, ← h1, ← h2]

end ZetaLis
