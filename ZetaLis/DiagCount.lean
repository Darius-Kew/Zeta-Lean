import ZetaLis.Diagonal
import ZetaLis.Combinatorics.PathDet

/-!
# The facet count of the diagonal complex, and (D2)

* `ZetaLis.diagCount`: **`DiagCount n M` holds** for `M ≤ n` ([BC, Proposition 6.4 and the proof
  of Theorem 6.5]): the faces of the diagonal complex with `2nM - M²` cells are counted by the
  product formula `ZetaLis.degreeFormula n M`. The proof transfers the faces to lattice
  coordinates (`ZetaLis.natCard_diagFacets_eq`), identifies them with families of non-intersecting
  paths (`ZetaLis.LGV.card_maxLFaces`), counts these by the Lindström–Gessel–Viennot lemma
  (`ZetaLis.LGV.lgv`, with `ZetaLis.LGV.perm_eq_one_of_not_bad`) and evaluates the determinant
  (`ZetaLis.LGV.det_pathMatrix_src_snk`).
* `ZetaLis.D2_of_D1'`: (D1) implies (D2).
* `ZetaLis.theorem3_of_T1_T2_D1`, `ZetaLis.theorem2_of_T1_T2_D1`: Theorems 3 and 2 from (T1),
  (T2) and (D1) only.
-/

namespace ZetaLis

open Finset LGV

variable {n : ℕ}

/-- Lattice coordinates `(i, n - 1 - j)` of the cell `(i, j)`. -/
def toLat (c : Cell n) : ℕ × ℕ := (c.1.val, n - 1 - c.2.val)

lemma toLat_injective : Function.Injective (toLat (n := n)) := by
  intro c c' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [toLat] at h1 h2
  have := c.2.isLt
  have := c'.2.isLt
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))

lemma SE_toLat {c c' : Cell n} : SE (toLat c) (toLat c') ↔ c.1 < c'.1 ∧ c.2 < c'.2 := by
  have := c.2.isLt
  have := c'.2.isLt
  simp only [SE, toLat, Fin.lt_def]
  omega

lemma isDiagonal_iff_isSEChain {B : Finset (Cell n)} :
    IsDiagonal B ↔ IsSEChain (B.image toLat) := by
  classical
  constructor
  · intro hB p hp p' hp' hne
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hp'
    have hcc : c ≠ c' := fun h => hne (by rw [h])
    rw [SE_toLat, SE_toLat]
    have h1 := hB c hc c' hc'
    have h2 := hB c' hc' c hc
    rcases lt_trichotomy c.1 c'.1 with h | h | h
    · exact Or.inl ⟨h, h1.1 h⟩
    · exfalso
      apply hcc
      simp only [h, lt_irrefl, false_iff, not_lt] at h1 h2
      exact Prod.ext h (le_antisymm h2 h1)
    · exact Or.inr ⟨h, h2.1 h⟩
  · intro hC c hc c' hc'
    by_cases hcc : c = c'
    · rw [hcc]
      simp only [lt_irrefl]
    · rcases hC _ (mem_image_of_mem _ hc) _ (mem_image_of_mem _ hc')
        (fun h => hcc (toLat_injective h)) with h | h <;> rw [SE_toLat] at h
      · exact ⟨fun _ => h.2, fun _ => h.1⟩
      · exact ⟨fun h' => absurd h' (not_lt.2 h.1.le), fun h' => absurd h' (not_lt.2 h.2.le)⟩

lemma isDiagFace_iff_lFace {M : ℕ} {F : Finset (Cell n)} :
    IsDiagFace M F ↔ LFace n M (F.image toLat) := by
  classical
  have hbox : ∀ p ∈ F.image toLat, p.1 < n ∧ p.2 < n := by
    intro p hp
    obtain ⟨c, -, rfl⟩ := mem_image.1 hp
    have := c.1.isLt
    have := c.2.isLt
    simp only [toLat]
    omega
  constructor
  · intro hF
    refine ⟨hbox, fun C hC hchain => ?_⟩
    set B := F.filter fun c => toLat c ∈ C
    have hBC : B.image toLat = C := by
      ext p
      simp only [mem_image, mem_filter, B]
      constructor
      · rintro ⟨c, ⟨-, hc⟩, rfl⟩
        exact hc
      · intro hp
        obtain ⟨c, hc, rfl⟩ := mem_image.1 (hC hp)
        exact ⟨c, ⟨hc, hp⟩, rfl⟩
    have hB := hF B (filter_subset _ _) (isDiagonal_iff_isSEChain.2 (hBC ▸ hchain))
    rw [← hBC, card_image_of_injective _ toLat_injective]
    exact hB
  · intro hF B hBF hB
    have := hF.2 (B.image toLat) (image_subset_image hBF) (isDiagonal_iff_isSEChain.1 hB)
    rwa [card_image_of_injective _ toLat_injective] at this

open Classical in
lemma natCard_diagFacets_eq {M : ℕ} :
    Nat.card {F : Finset (Cell n) // IsDiagFace M F ∧ F.card = dimD n M} =
      ((box n).powerset.filter fun G => LFace n M G ∧ G.card = 2 * n * M - M ^ 2).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun F _ => F.image toLat) ?_ ?_ ?_
  · intro F hF
    rw [mem_filter] at hF
    have hl := isDiagFace_iff_lFace.1 hF.2.1
    refine mem_filter.2 ⟨mem_powerset.2 fun p hp => ?_, hl, ?_⟩
    · have := hl.1 p hp
      exact mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2⟩
    · rw [card_image_of_injective _ toLat_injective, hF.2.2]
      rfl
  · intro F _ F' _ h
    exact image_injective toLat_injective h
  · intro G hG
    rw [mem_filter, mem_powerset] at hG
    set F := univ.filter fun c : Cell n => toLat c ∈ G
    have hFG : F.image toLat = G := by
      ext p
      simp only [mem_image, mem_filter, mem_univ, true_and, F]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact hc
      · intro hp
        have := mem_product.1 (hG.1 hp)
        rw [mem_range, mem_range] at this
        refine ⟨(⟨p.1, this.1⟩, ⟨n - 1 - p.2, by omega⟩), ?_, ?_⟩
        · convert hp using 1
          simp only [toLat]
          ext <;> simp <;> omega
        · simp only [toLat]
          ext <;> simp <;> omega
    refine ⟨F, mem_filter.2 ⟨mem_univ _, isDiagFace_iff_lFace.2 (hFG ▸ hG.2.1), ?_⟩, hFG⟩
    rw [← card_image_of_injective F toLat_injective, hFG, hG.2.2]
    rfl

open Classical in
/-- **The facet count of the diagonal complex** ([BC, Proposition 6.4, Theorem 6.5]), proved. -/
theorem diagCount {M : ℕ} (hMn : M ≤ n) : DiagCount n M := by
  unfold DiagCount
  rw [natCard_diagFacets_eq, ← card_maxLFaces hMn]
  have hlgv := lgv (src M) (snk n M) (src_le_snk hMn)
  have hsum : ∑ x ∈ (fams (src M) (snk n M)).filter (fun x => ¬ Bad (src M) (snk n M) x),
      (Equiv.Perm.sign x.1 : ℤ) =
      ((fams (src M) (snk n M)).filter fun x => ¬ Bad (src M) (snk n M) x).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_congr rfl
    intro x hx
    rw [mem_filter] at hx
    rw [perm_eq_one_of_not_bad hMn hx.1 hx.2]
    simp
  rw [hsum] at hlgv
  have := det_pathMatrix_src_snk (n := n) hMn
  rw [hlgv] at this
  exact_mod_cast this

variable (K : Type*) [Field K]

/-- **(D1) implies (D2)** for `1 ≤ M ≤ n - 1`. -/
theorem D2_of_D1' {M : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hD1 : D1 K n M) : D2 K n M :=
  D2_of_D1 K hM hMn hD1 (diagCount hMn.le)

/-- **Theorem 3 from (T1), (T2) and (D1).** -/
theorem theorem3_of_T1_T2_D1 [NeZero n] {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD1 : D1 K n M) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3 K hM hMn hm hT1 hT2 (D2_of_D1' K hM hMn hD1)

/-- **Theorem 2 from (T1), (T2) and (D1).** -/
theorem theorem2_of_T1_T2_D1 [NeZero n]
    (hyp : ∀ M, 1 ≤ M → M < n → T1 n M ∧ T2le n M ∧ D1 K n M) (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card :=
  theorem2_of_D1 K (fun M hM hMn =>
    let ⟨hT1, hT2, hD1⟩ := hyp M hM hMn
    ⟨hT1, hT2, hD1, diagCount hMn.le⟩) v

end ZetaLis
