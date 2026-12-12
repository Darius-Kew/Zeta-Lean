import ZetaLis.Equidistribution

/-!
# The diagonal complex and (D2) from (D1)

The diagonal complex `Δ^d_M` (`ZetaLis.IsDiagFace M`) has as faces the sets of cells with no
diagonal family of size `M + 1`. By (D1) its Stanley–Reisner ideal is `in(I_{M+1})` for the
lexicographic order `lexCell` ([BC, §6]).

* `ZetaLis.card_le_of_isDiagFace`: every face of `Δ^d_M` has at most `2nM - M²` cells. Mirsky's
  argument: the minimal cells of a face form an antichain in the grid, which has at most
  `2(n - a) - 1` cells in `[a, n)²` because `j - i` is injective on it, and removing them lowers
  the length of the longest diagonal family by one.
* `ZetaLis.tendsto_sum_choose`: the leading term of a Stanley–Reisner Hilbert function
  `Σ_F binom(t-1, |F|-1)` is `#{faces of size D} · t^{D-1} / (D-1)!` when all faces have at most
  `D` cells.
* `ZetaLis.hilbertFn_eq_diagFaceCount`: under (D1), `H_{S/I_{M+1}}(t)` is the number of monomials
  of degree `t` whose support is a face of `Δ^d_M`.
* `ZetaLis.D2_of_D1`: (D1) and the facet count `ZetaLis.DiagCount` imply (D2).
* `ZetaLis.theorem3_of_D1`, `ZetaLis.theorem2_of_D1`: Theorems 3 and 2 from (T1), (T2), (D1) and
  `DiagCount`.
-/

namespace ZetaLis

open MvPolynomial Finset Filter Topology

open scoped MonomialOrder

variable {n : ℕ}

/-! ### The dimension of `Δ^d_M` -/

/-- `c` is strictly below `c'` in both coordinates. -/
def SBelow (c c' : Cell n) : Prop := c.1 < c'.1 ∧ c.2 < c'.2

lemma isDiagonal_insert_of_below {B : Finset (Cell n)} (hB : IsDiagonal B) {d : Cell n}
    (hd : ∀ b ∈ B, SBelow d b) : IsDiagonal (insert d B) := by
  intro c hc c' hc'
  rw [mem_insert] at hc hc'
  rcases hc with rfl | hc <;> rcases hc' with rfl | hc'
  · simp only [lt_irrefl]
  · exact ⟨fun _ => (hd c' hc').2, fun _ => (hd c' hc').1⟩
  · have := hd c hc
    exact ⟨fun h => absurd h (not_lt.2 this.1.le), fun h => absurd h (not_lt.2 this.2.le)⟩
  · exact hB c hc c' hc'

/-- An antichain in the grid `[a, n)²` has at most `2(n - a) - 1` cells. -/
lemma card_antichain_le {A : Finset (Cell n)} {a : ℕ}
    (hA : ∀ c ∈ A, a ≤ c.1.val ∧ a ≤ c.2.val)
    (hanti : ∀ c ∈ A, ∀ c' ∈ A, ¬ SBelow c c') : A.card ≤ 2 * (n - a) - 1 := by
  have hinj : Set.InjOn (fun c : Cell n => c.2.val + n - c.1.val) (A : Set (Cell n)) := by
    intro c hc c' hc' h
    have h1 := c.1.isLt
    have h2 := c'.1.isLt
    simp only at h
    by_contra hne
    have hne' : c.1 ≠ c'.1 := by
      intro h1'
      apply hne
      refine Prod.ext h1' (Fin.ext ?_)
      rw [Fin.ext_iff] at h1'
      omega
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · refine hanti c hc c' hc' ⟨hlt, ?_⟩
      rw [Fin.lt_def] at hlt ⊢
      omega
    · refine hanti c' hc' c hc ⟨hlt, ?_⟩
      rw [Fin.lt_def] at hlt ⊢
      omega
  have hsub : A.image (fun c : Cell n => c.2.val + n - c.1.val) ⊆ Icc (a + 1) (2 * n - 1 - a) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    have := hA c hc
    have := c.1.isLt
    have := c.2.isLt
    rw [mem_Icc]
    omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at this
  omega

/-- A set of cells in `[a, n)²` with no diagonal family of size `k + 1` has at most
`Σ_{r<k} (2(n - a - r) - 1)` cells (Mirsky's decomposition into antichains). -/
lemma card_le_of_isDiagFace_aux (k : ℕ) :
    ∀ (a : ℕ) (F : Finset (Cell n)), a + k ≤ n → (∀ c ∈ F, a ≤ c.1.val ∧ a ≤ c.2.val) →
      IsDiagFace k F → F.card ≤ ∑ r ∈ range k, (2 * (n - a - r) - 1) := by
  classical
  induction k with
  | zero =>
    intro a F _ _ hF
    rw [range_zero, sum_empty, Nat.le_zero, card_eq_zero]
    by_contra hne
    obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 hne
    have := hF {c} (singleton_subset_iff.2 hc) (by intro x hx y hy; simp_all)
    simp at this
  | succ k ih =>
    intro a F hak hF hface
    set A := F.filter fun c => ∀ d ∈ F, ¬ SBelow d c with hAdef
    set F' := F.filter fun c => ∃ d ∈ F, SBelow d c with hF'def
    have hsplit : F.card = A.card + F'.card := by
      rw [hAdef, hF'def, ← card_union_of_disjoint]
      · congr 1
        ext c
        simp only [mem_union, mem_filter]
        constructor
        · intro hc
          by_cases h : ∀ d ∈ F, ¬ SBelow d c
          · exact Or.inl ⟨hc, h⟩
          · push Not at h
            exact Or.inr ⟨hc, h⟩
        · rintro (⟨hc, -⟩ | ⟨hc, -⟩) <;> exact hc
      · rw [disjoint_filter]
        intro c _ h1 ⟨d, hd, hdc⟩
        exact h1 d hd hdc
    have hA : A.card ≤ 2 * (n - a) - 1 := by
      apply card_antichain_le (a := a)
      · intro c hc
        exact hF c (mem_filter.1 hc).1
      · intro c hc c' hc'
        exact (mem_filter.1 hc').2 c (mem_filter.1 hc).1
    have hF'pos : ∀ c ∈ F', a + 1 ≤ c.1.val ∧ a + 1 ≤ c.2.val := by
      intro c hc
      obtain ⟨hcF, d, hd, hdc⟩ := mem_filter.1 hc
      have := hF d hd
      have h1 : d.1.val < c.1.val := hdc.1
      have h2 : d.2.val < c.2.val := hdc.2
      omega
    have hF'face : IsDiagFace k F' := by
      intro B hBF' hB
      by_contra hlt
      push Not at hlt
      have hBne : B.Nonempty := card_pos.1 (by omega)
      obtain ⟨c₀, hc₀, hmin⟩ := B.exists_min_image (fun c => c.1) hBne
      obtain ⟨-, d₀, hd₀, hd₀c⟩ := mem_filter.1 (hBF' hc₀)
      have hbelow : (F.filter fun d => SBelow d c₀).Nonempty := ⟨d₀, mem_filter.2 ⟨hd₀, hd₀c⟩⟩
      obtain ⟨d, hd, hdmin⟩ := (F.filter fun d => SBelow d c₀).exists_min_image
        (fun d => d.1.val + d.2.val) hbelow
      obtain ⟨hdF, hdc⟩ := mem_filter.1 hd
      have hdA : ∀ e ∈ F, ¬ SBelow e d := by
        intro e he hed
        have := hdmin e (mem_filter.2 ⟨he, hed.1.trans hdc.1, hed.2.trans hdc.2⟩)
        have h1 : e.1.val < d.1.val := hed.1
        have h2 : e.2.val < d.2.val := hed.2
        omega
      have hdB : d ∉ B := by
        intro hdB
        obtain ⟨-, e, he, hed⟩ := mem_filter.1 (hBF' hdB)
        exact hdA e he hed
      have hdb : ∀ b ∈ B, SBelow d b := by
        intro b hb
        have h1 := hmin b hb
        have h2 := hB c₀ hc₀ b hb
        rcases eq_or_lt_of_le h1 with h | h
        · have h3 := hB b hb c₀ hc₀
          have hb2 : b.2 = c₀.2 := by
            rw [h] at h2 h3
            simp only [lt_irrefl, false_iff, not_lt] at h2 h3
            exact le_antisymm h2 h3
          have : b = c₀ := Prod.ext h.symm hb2
          rw [this]
          exact hdc
        · exact ⟨hdc.1.trans h, hdc.2.trans (h2.1 h)⟩
      have := hface (insert d B) (insert_subset hdF fun b hb => (mem_filter.1 (hBF' hb)).1)
        (isDiagonal_insert_of_below hB hdb)
      rw [card_insert_of_notMem hdB] at this
      omega
    have hF' := ih (a + 1) F' (by omega) hF'pos hF'face
    rw [hsplit, sum_range_succ']
    simp only [Nat.sub_zero]
    have e : ∀ r ∈ range k, 2 * (n - (a + 1) - r) - 1 = 2 * (n - a - (r + 1)) - 1 := by
      intro r _
      congr 2
      omega
    rw [sum_congr rfl e] at hF'
    omega

lemma sum_range_two_mul_sub (M : ℕ) (hM : M ≤ n) :
    ∑ r ∈ range M, (2 * (n - r) - 1) + M ^ 2 = 2 * n * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have := ih (by omega)
    have h2 : 2 * (n - M) - 1 = 2 * n - 2 * M - 1 := by omega
    rw [h2]
    have h3 : 2 * M + 1 ≤ 2 * n := by omega
    zify [h3, (by omega : 2 * M ≤ 2 * n), (by omega : 1 ≤ 2 * n - 2 * M)] at this ⊢
    nlinarith

/-- **Dimension of the diagonal complex.** For `M ≤ n`, a set of cells with no diagonal family of
size `M + 1` has at most `2nM - M²` cells. -/
theorem card_le_of_isDiagFace {M : ℕ} (hM : M ≤ n) {F : Finset (Cell n)}
    (hF : IsDiagFace M F) : F.card ≤ dimD n M := by
  have h := card_le_of_isDiagFace_aux M 0 F (by omega)
    (fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩) hF
  simp only [Nat.sub_zero] at h
  have := sum_range_two_mul_sub M hM
  unfold dimD
  omega

/-! ### Leading term of a Stanley–Reisner Hilbert function -/

/-- `binom(t-1, j) / t^j → 1/j!`. -/
lemma tendsto_choose_div_pow_self (j : ℕ) :
    Tendsto (fun t : ℕ => ((t - 1).choose j : ℝ) / (t : ℝ) ^ j) atTop (𝓝 (1 / j.factorial)) := by
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  -- lower bound ((t - j)/t)^j / j!
  have hq : Tendsto (fun t : ℕ => ((t : ℝ) - j) / t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 : ℝ) - (j : ℝ) / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  have hlow : Tendsto (fun t : ℕ => (((t : ℝ) - j) / t) ^ j / j.factorial) atTop
      (𝓝 (1 / j.factorial)) := by
    have := (hq.pow j).div_const (j.factorial : ℝ)
    rwa [one_pow] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (j + 1)] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h3 := Nat.pow_le_choose (α := ℝ) j (t - 1)
    have h4 : ((t - 1 + 1 - j : ℕ) : ℝ) = (t : ℝ) - j := by
      rw [show t - 1 + 1 - j = t - j by omega, Nat.cast_sub (by omega)]
    rw [h4] at h3
    rw [div_pow, div_div, le_div_iff₀ (pow_pos htpos _)]
    calc ((t : ℝ) - j) ^ j / ((t : ℝ) ^ j * j.factorial) * (t : ℝ) ^ j
        = ((t : ℝ) - j) ^ j / j.factorial := by field_simp
      _ ≤ _ := h3
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have h1 := Nat.choose_le_pow_div (α := ℝ) j (t - 1)
    have h2 : ((t - 1 : ℕ) : ℝ) ^ j ≤ (t : ℝ) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le t 1) _
    rw [div_le_iff₀ (pow_pos htpos _), one_div, inv_mul_eq_div]
    calc ((t - 1).choose j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ j / j.factorial := by exact_mod_cast h1
      _ ≤ (t : ℝ) ^ j / j.factorial := div_le_div_of_nonneg_right h2 hfac.le

/-- `binom(t-1, j) / t^D → 0` for `j < D`. -/
lemma tendsto_choose_div_pow_of_lt {j D : ℕ} (h : j < D) :
    Tendsto (fun t : ℕ => ((t - 1).choose j : ℝ) / (t : ℝ) ^ D) atTop (𝓝 0) := by
  have h1 := tendsto_choose_div_pow_self j
  have h2 : Tendsto (fun t : ℕ => ((t : ℝ) ^ (D - j))⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℕ => ((t : ℝ) ^ (D - j))) atTop atTop :=
      (tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
    exact this.inv_tendsto_atTop
  have := h1.mul h2
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show D = j + (D - j) by omega, pow_add]
  field_simp
  rw [show j + (D - j) - j = D - j by omega]

/-- **Leading term of a Stanley–Reisner Hilbert function.** If all sets in `S` have at most `D`
elements and are nonempty, then `Σ_{F ∈ S} binom(t-1, |F|-1) / t^{D-1} → #{F ∈ S : |F| = D} /
(D-1)!`. -/
theorem tendsto_sum_choose {σ : Type*} {D : ℕ} (hD : 1 ≤ D) (S : Finset (Finset σ))
    (hS : ∀ F ∈ S, F.card ≤ D ∧ F.Nonempty) :
    Tendsto (fun t : ℕ => (∑ F ∈ S, ((t - 1).choose (F.card - 1) : ℝ)) / (t : ℝ) ^ (D - 1))
      atTop (𝓝 ((S.filter fun F => F.card = D).card / (D - 1).factorial)) := by
  classical
  have hterm : ∀ F ∈ S, Tendsto (fun t : ℕ => ((t - 1).choose (F.card - 1) : ℝ) /
      (t : ℝ) ^ (D - 1)) atTop (𝓝 (if F.card = D then 1 / ((D - 1).factorial : ℝ) else 0)) := by
    intro F hF
    obtain ⟨hle, hne⟩ := hS F hF
    have hpos := hne.card_pos
    split_ifs with h
    · rw [h]
      exact tendsto_choose_div_pow_self (D - 1)
    · exact tendsto_choose_div_pow_of_lt (by omega)
  have := tendsto_finsetSum S hterm
  simp only [← sum_div] at this
  convert this using 2
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one_div]

/-! ### `in(I_{M+1})` for the lexicographic order, under (D1) -/

lemma IsDiagonal.subset {B B' : Finset (Cell n)} (hB : IsDiagonal B) (h : B' ⊆ B) :
    IsDiagonal B' := fun c hc c' hc' => hB c (h hc) c' (h hc')

lemma IsDiagonal.isPartialPerm {B : Finset (Cell n)} (hB : IsDiagonal B) : IsPartialPerm B := by
  constructor
  · intro c hc c' hc' h
    have h1 := hB c hc c' hc'
    have h2 := hB c' hc' c hc
    simp only [h, lt_irrefl, false_iff, not_lt] at h1 h2
    exact Prod.ext h (le_antisymm h2 h1)
  · intro c hc c' hc' h
    have h1 := hB c hc c' hc'
    have h2 := hB c' hc' c hc
    simp only [h, lt_irrefl, iff_false, not_lt] at h1 h2
    exact Prod.ext (le_antisymm h2 h1) h

lemma isDiagonal_mainDiagonal (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    IsDiagonal (mainDiagonal P Q h) := by
  intro c hc c' hc'
  obtain ⟨i, -, rfl⟩ := mem_image.1 hc
  obtain ⟨j, -, rfl⟩ := mem_image.1 hc'
  simp only [OrderEmbedding.lt_iff_lt]

/-- A diagonal family is the main diagonal of the minor on its own rows and columns. -/
lemma IsDiagonal.eq_mainDiagonal {B : Finset (Cell n)} (hB : IsDiagonal B) :
    mainDiagonal (positions B) (values B) hB.isPartialPerm.card_positions_eq_card_values = B := by
  obtain ⟨τ, hτ⟩ := exists_minorCells_eq hB.isPartialPerm
  set p := (positions B).orderEmbOfFin rfl
  set q := (values B).orderEmbOfFin hB.isPartialPerm.card_positions_eq_card_values.symm
  have hmono : StrictMono fun i => p (τ i) := by
    intro i j hij
    have hi : (p (τ i), q i) ∈ B := (Finset.ext_iff.1 hτ _).1 (mem_image_of_mem _ (mem_univ i))
    have hj : (p (τ j), q j) ∈ B := (Finset.ext_iff.1 hτ _).1 (mem_image_of_mem _ (mem_univ j))
    exact (hB _ hi _ hj).2 (q.strictMono hij)
  have he := orderEmbOfFin_unique (s := positions B) rfl
    (fun i => (positions B).orderEmbOfFin_mem rfl (τ i)) hmono
  have hτ1 : τ = 1 := by
    ext i
    have := congrFun he i
    exact congrArg Fin.val (p.injective this)
  rw [mainDiagonal_eq, ← hτ1, hτ]

lemma card_mainDiagonal (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    (mainDiagonal P Q h).card = P.card := card_minorCells P Q h 1

variable (K : Type*) [Field K]

/-- Under (D1), a monomial lies in `in(I_{M+1})` for the lexicographic order if and only if its
support is not a face of `Δ^d_M`. -/
lemma monomial_mem_initialIdeal_lex_iff {M : ℕ} (hD1 : D1 K n M) (a : Cell n →₀ ℕ) :
    monomial a (1 : K) ∈ initialIdeal (lexCell n) (minorIdeal K n (M + 1)) ↔
      ¬ IsDiagFace M a.support := by
  classical
  rw [← (hD1 (lexCell n) (lexCell_isDiagonalOrder K)).2, mem_ideal_span_monomial_image,
    support_monomial]
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq]
  constructor
  · rintro ⟨_, ⟨f, ⟨⟨P, Q, h, hP, rfl⟩, -⟩, rfl⟩, hle⟩ hface
    rw [lexCell_isDiagonalOrder K P Q h, sqExp_le_iff] at hle
    have := hface _ hle (isDiagonal_mainDiagonal P Q h)
    rw [card_mainDiagonal] at this
    omega
  · intro hface
    unfold IsDiagFace at hface
    push Not at hface
    obtain ⟨B, hBa, hB, hcard⟩ := hface
    obtain ⟨B', hB'B, hB'card⟩ := exists_subset_card_eq (show M + 1 ≤ B.card by omega)
    have hB' := hB.subset hB'B
    have hP : (positions B').card = M + 1 := by
      rw [hB'.isPartialPerm.card_positions, hB'card]
    have hlt := fun τ (hτ : τ ≠ 1) => sqExp_minorCells_lt_one (positions B') (values B')
      hB'.isPartialPerm.card_positions_eq_card_values τ hτ
    have hne := (degree_minor_of_lt (m := lexCell n) K 1 hlt).1
    refine ⟨_, ⟨_, ⟨⟨_, _, _, hP, rfl⟩, hne⟩, rfl⟩, ?_⟩
    rw [lexCell_isDiagonalOrder K, hB'.eq_mainDiagonal, sqExp_le_iff]
    exact hB'B.trans hBa

lemma IsDiagFace.mono {M : ℕ} {F G : Finset (Cell n)} (hG : IsDiagFace M G) (hFG : F ⊆ G) :
    IsDiagFace M F :=
  fun B hB hBd => hG B (hB.trans hFG) hBd

variable (n) in
open Classical in
/-- The nonempty faces of `Δ^d_M`. -/
noncomputable def diagFaces (M : ℕ) : Finset (Finset (Cell n)) :=
  (univ : Finset (Finset (Cell n))).filter fun F => IsDiagFace M F ∧ F.Nonempty

/-- Under (D1), the Hilbert function of `S/I_{M+1}` in degree `t ≥ 1` is
`Σ_{∅ ≠ F ∈ Δ^d_M} binom(t-1, |F|-1)` (Macaulay's theorem and the Stanley–Reisner count). -/
theorem hilbertFn_eq_diagFaceCount {M : ℕ} (hD1 : D1 K n M) {t : ℕ} (ht : 1 ≤ t) :
    hilbertFn K (minorIdeal K n (M + 1)) t =
      ∑ F ∈ diagFaces n M, (t - 1).choose (F.card - 1) := by
  classical
  rw [minorIdeal, hilbertFn_eq_stdCount (lexCell n) (minors K n (M + 1))
    (minors_isHomogeneous _) t, stdCount_eq_card, ← minorIdeal]
  have : ((monomialsDeg (Cell n) t).filter fun a =>
      monomial a (1 : K) ∉ initialIdeal (lexCell n) (minorIdeal K n (M + 1))) =
      (monomialsDeg (Cell n) t).filter fun a => IsDiagFace M a.support := by
    apply filter_congr
    intro a _
    rw [monomial_mem_initialIdeal_lex_iff K hD1, not_not]
  rw [this, card_face_monomials (IsDiagFace M) ht]
  rfl

/-- **(D2) from (D1).** For `1 ≤ M ≤ n - 1`, (D1) and the facet count of the diagonal complex
(`ZetaLis.DiagCount`) imply (D2). -/
theorem D2_of_D1 {M : ℕ} (hM : 1 ≤ M) (hMn : M < n) (hD1 : D1 K n M) (hcount : DiagCount n M) :
    D2 K n M := by
  classical
  have hD : 2 ≤ dimD n M := by
    have : NeZero n := ⟨by omega⟩
    exact two_le_dimD hM hMn
  have hS : ∀ F ∈ diagFaces n M, F.card ≤ dimD n M ∧ F.Nonempty := by
    intro F hF
    simp only [diagFaces, mem_filter, mem_univ, true_and] at hF
    exact ⟨card_le_of_isDiagFace hMn.le hF.1, hF.2⟩
  have hlim := tendsto_sum_choose (by omega : 1 ≤ dimD n M) (diagFaces n M) hS
  have hcard : (((diagFaces n M).filter fun F => F.card = dimD n M).card : ℝ) =
      (degreeFormula n M : ℝ) := by
    have h2 : Nat.card {F : Finset (Cell n) // IsDiagFace M F ∧ F.card = dimD n M} =
        ((diagFaces n M).filter fun F => F.card = dimD n M).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext F
      simp only [diagFaces, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hF, hc⟩
        exact ⟨⟨hF, card_pos.1 (by omega)⟩, hc⟩
      · rintro ⟨⟨hF, -⟩, hc⟩
        exact ⟨hF, hc⟩
    unfold DiagCount at hcount
    rw [h2] at hcount
    have h3 := congrArg (Rat.cast : ℚ → ℝ) hcount
    push_cast at h3
    exact h3
  rw [hcard] at hlim
  unfold D2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [hilbertFn_eq_diagFaceCount K hD1 ht]
  push_cast
  rfl

/-- **Theorem 3 from (T1), (T2), (D1) and the facet count of `Δ^d_M`.** -/
theorem theorem3_of_D1 [NeZero n] {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD1 : D1 K n M) (hcount : DiagCount n M) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3 K hM hMn hm hT1 hT2 (D2_of_D1 K hM hMn hD1 hcount)

/-- **Theorem 2 from (T1), (T2), (D1) and the facet count of `Δ^d_M`.** -/
theorem theorem2_of_D1 [NeZero n]
    (hyp : ∀ M, 1 ≤ M → M < n → T1 n M ∧ T2le n M ∧ D1 K n M ∧ DiagCount n M) (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card :=
  theorem2 K (fun M hM hMn =>
    let ⟨hT1, hT2, hD1, hc⟩ := hyp M hM hMn
    ⟨hT1, hT2, hD1, D2_of_D1 K hM hMn hD1 hc⟩) v

end ZetaLis
