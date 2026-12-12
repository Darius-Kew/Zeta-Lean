import ZetaLis.MainTheorem

/-!
# Proof of Theorem 2 (Section 10)

**Theorem 2 (equidistribution).** For all `n ≥ 1` and all `v`,
`#{w ∈ S_n : ζ(w) = v} = #{w ∈ S_n : LIS(w) = v}` (`ZetaLis.theorem2`), assuming the imported
facts (T1), (T2), (D1) and (D2) for `1 ≤ M ≤ n - 1`.

The proof follows Section 10. Fix `1 ≤ M ≤ n - 1` and let `I = I_{M+1}`.

* The ring `S` is graded by multidegree (row sums, column sums), the weight `ZetaLis.multiW`, and
  minors are homogeneous for it (`ZetaLis.minor_isWeightedHomogeneous`).
* **(D3)** The monomials of multidegree `(1^n; 1^n)` are the `g_w = ∏_i G_{i,w(i)}`
  (`ZetaLis.weight_eq_one_iff`).
* By Macaulay's theorem in this grading (`ZetaLis.finrank_weighted_eq_card_std`), for every
  monomial order the number of standard `g_w` is `dim_K (S/I)_{(1^n;1^n)}`
  (`ZetaLis.card_std_permExp`).
* For the order `≻` of Section 3, Theorem 3 and (2.1) give: `g_w` is standard if and only if
  `ζ(w) ≤ M` (`ZetaLis.permExp_std_cyclic_iff`).
* For the lexicographic order of (D1), which is diagonal (`ZetaLis.lexCell_isDiagonalOrder`),
  (D1) gives: `g_w` is standard if and only if `LIS(w) ≤ M`, which is (5.1)
  (`ZetaLis.permExp_std_lex_iff`).
* Hence `#{ζ ≤ M} = #{LIS ≤ M}` (`ZetaLis.card_zeta_le_eq`). For `M = 0` and `M ≥ n` both sides
  are `0` and `n!`, and taking differences in `M` gives Theorem 2.

The second equality of Theorem 2 (with `Σ (f^λ)²`, Schensted's theorem) is not formalised.
-/

namespace ZetaLis

open MvPolynomial Finset

open scoped MonomialOrder

variable {n : ℕ}

variable (n) in
/-- The multidegree weight: the variable `G_{iv}` has weight `(e_i, e_v)`, so a monomial has as
weight its vector of row sums and its vector of column sums (Section 5.1). -/
def multiW : Cell n → (Fin n → ℕ) × (Fin n → ℕ) := fun c => (Pi.single c.1 1, Pi.single c.2 1)

lemma weight_sqExp {M : Type*} [AddCommMonoid M] (w : Cell n → M) (F : Finset (Cell n)) :
    Finsupp.weight w (sqExp F) = ∑ c ∈ F, w c := by
  rw [sqExp, map_sum]
  simp [Finsupp.weight_single]

lemma weight_multiW (a : Cell n →₀ ℕ) :
    Finsupp.weight (multiW n) a = (fun i => ∑ v, a (i, v), fun v => ∑ i, a (i, v)) := by
  rw [Finsupp.weight_eq_sum]
  ext x
  · simp only [Prod.fst_sum, Prod.smul_fst, multiW, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp only [Prod.snd_sum, Prod.smul_snd, multiW, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

variable (K : Type*) [Field K]

/-- Minors are homogeneous for the multidegree. -/
lemma minor_isWeightedHomogeneous (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    IsWeightedHomogeneous (multiW n) (minor K n P Q h)
      (∑ i : Fin P.card, multiW n (P.orderEmbOfFin rfl i, Q.orderEmbOfFin h.symm i)) := by
  rw [minor_eq_sum]
  apply IsWeightedHomogeneous.sum
  intro τ _
  apply isWeightedHomogeneous_monomial
  rw [weight_sqExp, minorCells, sum_image fun x _ y _ hxy => minorCells_injective_aux P Q h τ hxy]
  simp only [multiW, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  refine ⟨Equiv.sum_comp τ (fun i => Pi.single (P.orderEmbOfFin rfl i) 1), ?_⟩
  trivial

lemma minors_isWeightedHomogeneous (r : ℕ) :
    ∀ f ∈ minors K n r, ∃ d, IsWeightedHomogeneous (multiW n) f d := by
  rintro f ⟨P, Q, h, -, rfl⟩
  exact ⟨_, minor_isWeightedHomogeneous K P Q h⟩

/-- The exponent `∏_i G_{i, w(i)}` of the monomial `g_w` (D3). -/
noncomputable def permExp (w : Equiv.Perm (Fin n)) : Cell n →₀ ℕ := sqExp (supp w)

lemma permExp_injective : Function.Injective (permExp (n := n)) := by
  intro w w' h
  have h1 : supp w = supp w' := sqExp_injective h
  ext i
  have : (i, w i) ∈ supp w' := by rw [← h1]; exact mem_supp.2 rfl
  rw [mem_supp.1 this]

/-- **(D3)** The monomials of multidegree `(1^n; 1^n)` are exactly the `g_w`. -/
lemma weight_eq_one_iff (a : Cell n →₀ ℕ) :
    Finsupp.weight (multiW n) a = (1, 1) ↔ ∃ w, a = permExp w := by
  classical
  rw [weight_multiW]
  constructor
  · intro ha
    have hrow : ∀ i, ∑ v, a (i, v) = 1 := fun i => congrFun (congrArg Prod.fst ha) i
    have hcol : ∀ v, ∑ i, a (i, v) = 1 := fun v => congrFun (congrArg Prod.snd ha) v
    have hle : ∀ i v, a (i, v) ≤ 1 := fun i v => (hrow i) ▸
      Finset.single_le_sum (f := fun v => a (i, v)) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have hex : ∀ i, ∃ v, a (i, v) = 1 := by
      intro i
      by_contra H
      push Not at H
      have : ∑ v, a (i, v) = 0 := Finset.sum_eq_zero fun v _ => by
        have := hle i v
        have := H v
        omega
      rw [hrow i] at this
      exact one_ne_zero this
    choose f hf using hex
    have huniq : ∀ i v, a (i, v) = 1 → v = f i := by
      intro i v hv
      by_contra hne
      have h2 : a (i, v) + a (i, f i) ≤ ∑ v', a (i, v') := by
        rw [← Finset.sum_pair (f := fun v' => a (i, v')) hne]
        exact Finset.sum_le_sum_of_subset (subset_univ _)
      rw [hrow i, hv, hf i] at h2
      omega
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h2 : a (i, f i) + a (j, f i) ≤ ∑ i', a (i', f i) := by
        rw [← Finset.sum_pair (f := fun i' => a (i', f i)) hne]
        exact Finset.sum_le_sum_of_subset (subset_univ _)
      rw [hcol (f i), hf i, hij, hf j] at h2
      omega
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
    ext ⟨i, v⟩
    rw [permExp, sqExp_apply]
    simp only [mem_supp, Equiv.ofBijective_apply]
    split_ifs with h
    · rw [← h]
      exact hf i
    · have := hle i v
      have : a (i, v) ≠ 1 := fun h1 => h (huniq i v h1).symm
      omega
  · rintro ⟨w, rfl⟩
    ext x
    · simp only [permExp, sqExp_apply, mem_supp, Pi.one_apply]
      rw [Finset.sum_eq_single (w x)] <;> simp_all [eq_comm]
    · simp only [permExp, sqExp_apply, mem_supp, Pi.one_apply]
      rw [Finset.sum_eq_single (w.symm x)]
      · simp
      · intro b _ hb
        have : w b ≠ x := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · simp

/-! ### The lexicographic order is diagonal -/

lemma lexCell_lt_iff {a b : Cell n →₀ ℕ} :
    a ≺[lexCell n] b ↔ ∃ c : Cell n, (∀ c', toLex c' < toLex c → a c' = b c') ∧ a c < b c := by
  change toLex (Finsupp.domCongr toLex a) < toLex (Finsupp.domCongr toLex b) ↔ _
  rw [Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨i, hi, hlt⟩
    refine ⟨ofLex i, fun c' hc' => ?_, ?_⟩
    · have := hi (toLex c') hc'
      simpa using this
    · simpa using hlt
  · rintro ⟨c, hc, hlt⟩
    refine ⟨toLex c, fun j hj => ?_, ?_⟩
    · have := hc (ofLex j) hj
      simpa using this
    · simpa using hlt

lemma mem_minorCells {P Q : Finset (Fin n)} {h : P.card = Q.card} {τ : Equiv.Perm (Fin P.card)}
    {c : Cell n} : c ∈ minorCells P Q h τ ↔
      ∃ i, (P.orderEmbOfFin rfl (τ i), Q.orderEmbOfFin h.symm i) = c := by
  simp [minorCells]

/-- For the lexicographic order of (D1), the main diagonal of a minor is larger than every other
term. -/
lemma sqExp_minorCells_lt_one (P Q : Finset (Fin n)) (h : P.card = Q.card)
    (τ : Equiv.Perm (Fin P.card)) (hτ : τ ≠ 1) :
    sqExp (minorCells P Q h τ) ≺[lexCell n] sqExp (minorCells P Q h 1) := by
  classical
  set p := P.orderEmbOfFin rfl
  set q := Q.orderEmbOfFin h.symm
  have hex : (univ.filter fun i => τ i ≠ i).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ i := by
      by_contra H
      push Not at H
      exact hτ (Equiv.ext H)
    exact ⟨i, by simp [hi]⟩
  set r := (univ.filter fun i => τ i ≠ i).min' hex
  have hr : τ r ≠ r := (mem_filter.1 (min'_mem _ hex)).2
  have hlt : ∀ i, i < r → τ i = i := fun i hi => by
    by_contra H
    exact absurd (min'_le _ i (by simp [H])) (not_le.2 hi)
  rw [lexCell_lt_iff]
  refine ⟨(p r, q r), ?_, ?_⟩
  · intro c' hc'
    rw [Prod.Lex.toLex_lt_toLex] at hc'
    rw [sqExp_apply, sqExp_apply]
    have key : c' ∈ minorCells P Q h τ ↔ c' ∈ minorCells P Q h 1 := by
      rw [mem_minorCells, mem_minorCells]
      constructor
      · rintro ⟨i, rfl⟩
        rcases hc' with hc' | ⟨hc1, hc2⟩
        · have h1 : τ i < r := p.lt_iff_lt.1 hc'
          have h2 : τ i = i := τ.injective (hlt _ h1)
          exact ⟨i, by rw [h2, Equiv.Perm.one_apply]⟩
        · have h1 : i < r := q.lt_iff_lt.1 hc2
          have h2 : τ i = r := p.injective hc1
          rw [hlt i h1] at h2
          exact absurd h2 (ne_of_lt h1)
      · rintro ⟨i, rfl⟩
        rw [Equiv.Perm.one_apply] at hc' ⊢
        rcases hc' with hc' | ⟨hc1, hc2⟩
        · have h1 : i < r := p.lt_iff_lt.1 hc'
          exact ⟨i, by rw [hlt i h1]⟩
        · have h2 : i = r := p.injective hc1
          rw [h2] at hc2
          exact absurd hc2 (lt_irrefl _)
    simp only [key]
  · rw [sqExp_apply, sqExp_apply]
    have h1 : (p r, q r) ∈ minorCells P Q h 1 := mem_minorCells.2 ⟨r, rfl⟩
    have h2 : (p r, q r) ∉ minorCells P Q h τ := by
      rw [mem_minorCells]
      rintro ⟨i, hi⟩
      have hir : i = r := q.injective (congrArg Prod.snd hi)
      subst hir
      exact hr (p.injective (congrArg Prod.fst hi))
    simp [h1, h2]

/-- If one term of a minor is larger than all other terms, it is the leading term. -/
lemma degree_minor_of_lt {m : MonomialOrder (Cell n)} {P Q : Finset (Fin n)}
    {h : P.card = Q.card} (τ₀ : Equiv.Perm (Fin P.card))
    (hlt : ∀ τ, τ ≠ τ₀ → sqExp (minorCells P Q h τ) ≺[m] sqExp (minorCells P Q h τ₀)) :
    minor K n P Q h ≠ 0 ∧ m.degree (minor K n P Q h) = sqExp (minorCells P Q h τ₀) := by
  classical
  rw [minor_eq_sum]
  have hne : ∀ τ, τ ≠ τ₀ → sqExp (minorCells P Q h τ) ≠ sqExp (minorCells P Q h τ₀) :=
    fun τ hτ heq => hτ (minorCells_inj (sqExp_injective heq))
  have hcoeff : (∑ τ : Equiv.Perm (Fin P.card),
      monomial (sqExp (minorCells P Q h τ)) (((Equiv.Perm.sign τ : ℤ) : K))).coeff
        (sqExp (minorCells P Q h τ₀)) = ((Equiv.Perm.sign τ₀ : ℤ) : K) := by
    rw [coeff_sum, sum_eq_single τ₀]
    · simp only [coeff_monomial, ↓reduceIte]
    · intro τ _ hτ
      simp only [coeff_monomial, hne τ hτ, ↓reduceIte]
    · intro h'
      exact absurd (mem_univ τ₀) h'
  have hsign : ((Equiv.Perm.sign τ₀ : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ₀) with h1 | h1 <;> rw [h1] <;> simp
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0] at hcoeff
    exact hsign (hcoeff.symm.trans (by simp))
  apply m.toSyn.injective
  apply le_antisymm
  · refine (MonomialOrder.degree_sum_le (m := m)).trans
      (Finset.sup_le fun τ _ => (MonomialOrder.degree_monomial_le _).trans ?_)
    by_cases hτ : τ = τ₀
    · rw [hτ]
    · exact (hlt τ hτ).le
  · apply MonomialOrder.le_degree (m := m)
    rw [mem_support_iff, hcoeff]
    exact hsign

lemma mainDiagonal_eq (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    mainDiagonal P Q h = minorCells P Q h 1 := rfl

/-- The lexicographic order `lexCell` of (D1) is a diagonal term order. -/
theorem lexCell_isDiagonalOrder : IsDiagonalOrder K (lexCell n) := by
  intro P Q h
  rw [mainDiagonal_eq]
  exact (degree_minor_of_lt K 1 fun τ hτ => sqExp_minorCells_lt_one P Q h τ hτ).2

/-! ### Increasing subsequences and main diagonals -/

/-- `LIS(w) ≥ k` if and only if `w` is increasing on some `k` positions. -/
lemma le_lisPerm_iff (w : Equiv.Perm (Fin n)) (k : ℕ) :
    k ≤ lisPerm w ↔ ∃ g : Fin k → Fin n, StrictMono g ∧ StrictMono fun j => w (g j) := by
  unfold lisPerm
  rw [le_lis_iff]
  set l := (List.finRange n).map fun i => (w i).val with hl
  have hlen : l.length = n := by simp [hl]
  have hget : ∀ i : Fin l.length, l.get i = (w (Fin.cast hlen i)).val := by
    intro i
    simp [hl]
    rfl
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hs
    refine ⟨fun j => Fin.cast hlen (f j), fun i j hij => ?_, fun i j hij => ?_⟩
    · exact f.lt_iff_lt.2 hij
    · have := List.pairwise_iff_get.1 hp i j hij
      rw [hf, hf, hget, hget] at this
      exact this
  · rintro ⟨g, hg, hwg⟩
    refine ⟨List.ofFn fun j => (w (g j)).val, ?_, ?_, by simp⟩
    · rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      refine ⟨OrderEmbedding.ofStrictMono
        (fun j => Fin.cast hlen.symm (g (Fin.cast (List.length_ofFn) j))) ?_, ?_⟩
      · intro i j hij
        exact hg hij
      · intro ix
        rw [hget]
        simp
        rfl
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact hwg hij

/-- `supp(w)` contains the main diagonal of an `(M+1)`-minor if and only if `LIS(w) ≥ M + 1`. -/
lemma exists_mainDiagonal_subset_iff (w : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ (P Q : Finset (Fin n)) (h : P.card = Q.card), P.card = k ∧ mainDiagonal P Q h ⊆ supp w) ↔
      k ≤ lisPerm w := by
  rw [le_lisPerm_iff]
  constructor
  · rintro ⟨P, Q, h, hk, hsub⟩
    have hval : ∀ j : Fin P.card, w (P.orderEmbOfFin rfl j) = Q.orderEmbOfFin h.symm j := by
      intro j
      have := hsub (mem_image_of_mem _ (mem_univ j))
      exact mem_supp.1 this
    subst hk
    refine ⟨fun j => P.orderEmbOfFin rfl j, (P.orderEmbOfFin rfl).strictMono, ?_⟩
    intro i j hij
    simp only [hval]
    exact (Q.orderEmbOfFin h.symm).strictMono hij
  · rintro ⟨g, hg, hwg⟩
    classical
    have hP : (univ.image g).card = k := by
      rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
    have hQ : (univ.image fun j => w (g j)).card = k := by
      rw [card_image_of_injective _ hwg.injective, card_univ, Fintype.card_fin]
    refine ⟨univ.image g, univ.image fun j => w (g j), hP.trans hQ.symm, hP, ?_⟩
    have e1 := orderEmbOfFin_unique (s := univ.image g) rfl
      (f := fun j => g (Fin.cast hP j)) (fun x => mem_image_of_mem _ (mem_univ _))
      (fun i j hij => hg hij)
    have e2 := orderEmbOfFin_unique (s := univ.image fun j => w (g j)) (hP.trans hQ.symm).symm
      (f := fun j => w (g (Fin.cast hP j))) (fun x => mem_image_of_mem _ (mem_univ _))
      (fun i j hij => hwg hij)
    intro c hc
    obtain ⟨j, -, rfl⟩ := mem_image.1 hc
    rw [mem_supp]
    have h1 : g (Fin.cast hP j) = (univ.image g).orderEmbOfFin rfl j := congrFun e1 j
    have h2 : w (g (Fin.cast hP j)) =
        (univ.image fun j => w (g j)).orderEmbOfFin (hP.trans hQ.symm).symm j := congrFun e2 j
    rw [← h1, ← h2]

/-! ### Standard monomials in multidegree `(1^n; 1^n)` -/

lemma support_permExp (w : Equiv.Perm (Fin n)) : (permExp w).support = supp w :=
  support_sqExp _

/-- Under (D1), `g_w` is standard for the diagonal order `lexCell` if and only if
`LIS(w) ≤ M` (Section 5.3, (D3)). -/
lemma permExp_std_lex_iff {M : ℕ} (hD1 : D1 K n M) (w : Equiv.Perm (Fin n)) :
    monomial (permExp w) (1 : K) ∉ initialIdeal (lexCell n) (minorIdeal K n (M + 1)) ↔
      lisPerm w ≤ M := by
  classical
  have hmem : monomial (permExp w) (1 : K) ∈ initialIdeal (lexCell n) (minorIdeal K n (M + 1)) ↔
      M + 1 ≤ lisPerm w := by
    rw [← (hD1 (lexCell n) (lexCell_isDiagonalOrder K)).2, mem_ideal_span_monomial_image,
      support_monomial, ← exists_mainDiagonal_subset_iff]
    simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨_, ⟨f, ⟨⟨P, Q, h, hP, rfl⟩, -⟩, rfl⟩, hle⟩
      refine ⟨P, Q, h, hP, ?_⟩
      rw [lexCell_isDiagonalOrder K P Q h, permExp, sqExp_le_iff, support_sqExp] at hle
      exact hle
    · rintro ⟨P, Q, h, hP, hsub⟩
      have hne := (degree_minor_of_lt (m := lexCell n) K 1
        fun τ hτ => sqExp_minorCells_lt_one P Q h τ hτ).1
      refine ⟨_, ⟨minor K n P Q h, ⟨⟨P, Q, h, hP, rfl⟩, hne⟩, rfl⟩, ?_⟩
      rw [lexCell_isDiagonalOrder K P Q h, permExp, sqExp_le_iff, support_sqExp]
      exact hsub
  rw [hmem]
  omega

/-- `ζ(w) ≤ M` if and only if `supp(w)` contains no ballot family of size `M + 1`. -/
lemma zeta_le_iff [NeZero n] (w : Equiv.Perm (Fin n)) (M : ℕ) :
    zeta w ≤ M ↔ ∀ B ⊆ supp w, IsBallot B → B.card ≤ M := by
  constructor
  · intro h B hB hBal
    have := (le_zeta_iff w B.card).2 ⟨B, hB, hBal, rfl⟩
    omega
  · intro h
    by_contra hlt
    obtain ⟨B, hB, hBal, hcard⟩ := (le_zeta_iff w (M + 1)).1 (by omega)
    have := h B hB hBal
    omega

/-- By Theorem 3, `g_w` is standard for the order `≻` if and only if `ζ(w) ≤ M`. -/
lemma permExp_std_cyclic_iff [NeZero n] {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD2 : D2 K n M) (w : Equiv.Perm (Fin n)) :
    monomial (permExp w) (1 : K) ∉ initialIdeal (cyclicOrder n) (minorIdeal K n (M + 1)) ↔
      zeta w ≤ M := by
  rw [monomial_mem_initialIdeal_iff_ballot K hM hMn cyclicOrder_isGammaCompatible hT1 hT2 hD2,
    support_permExp, zeta_le_iff]

/-! ### Theorem 2 -/

open Classical in
/-- The number of permutations whose `g_w` is standard is `dim_K (S/I_{M+1})_{(1^n;1^n)}`, for
every monomial order (Macaulay's theorem in the multigrading). -/
lemma card_std_permExp (m : MonomialOrder (Cell n)) (M : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) =>
        monomial (permExp w) (1 : K) ∉ initialIdeal m (minorIdeal K n (M + 1))).card =
      Module.finrank K (weightedHomogeneousSubmodule K (multiW n) (1, 1) ⧸
        (Submodule.restrictScalars K (minorIdeal K n (M + 1))).comap
          (weightedHomogeneousSubmodule K (multiW n) (1, 1)).subtype) := by
  classical
  have hD : ∀ a, a ∈ univ.image permExp ↔ Finsupp.weight (multiW n) a = (1, 1) := by
    intro a
    rw [weight_eq_one_iff, mem_image]
    simp only [mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
  rw [minorIdeal, finrank_weighted_eq_card_std m (multiW n) (minors K n (M + 1))
    (minors_isWeightedHomogeneous K _) (1, 1) _ hD, filter_image,
    card_image_of_injective _ permExp_injective]

/-- **Section 10.** For `1 ≤ M ≤ n - 1`, assuming (T1), (T2), (D1) and (D2),
`#{w : ζ(w) ≤ M} = #{w : LIS(w) ≤ M}`. -/
theorem card_zeta_le_eq [NeZero n] {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    (hT1 : T1 n M) (hT2 : T2le n M) (hD1 : D1 K n M) (hD2 : D2 K n M) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w ≤ M).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w ≤ M).card := by
  classical
  have e1 : (univ.filter fun w : Equiv.Perm (Fin n) => zeta w ≤ M) = univ.filter fun w =>
      monomial (permExp w) (1 : K) ∉ initialIdeal (cyclicOrder n) (minorIdeal K n (M + 1)) :=
    filter_congr fun w _ => (permExp_std_cyclic_iff K hM hMn hT1 hT2 hD2 w).symm
  have e2 : (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w ≤ M) = univ.filter fun w =>
      monomial (permExp w) (1 : K) ∉ initialIdeal (lexCell n) (minorIdeal K n (M + 1)) :=
    filter_congr fun w _ => (permExp_std_lex_iff K hD1 w).symm
  rw [e1, e2, card_std_permExp, card_std_permExp]

lemma zeta_le_n [NeZero n] (w : Equiv.Perm (Fin n)) : zeta w ≤ n := by
  obtain ⟨B, -, ⟨t, ht⟩, hcard⟩ := (le_zeta_iff w (zeta w)).1 le_rfl
  rw [← hcard]
  calc B.card ≤ (univ : Finset (Fin n)).card :=
        card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ht.injOn_fst
    _ = n := by rw [card_univ, Fintype.card_fin]

lemma one_le_zeta [NeZero n] (w : Equiv.Perm (Fin n)) : 1 ≤ zeta w := by
  refine (le_zeta_iff w 1).2 ⟨{(0, w 0)}, ?_, ⟨0, ?_, ?_⟩, card_singleton _⟩
  · rw [singleton_subset_iff]
    exact mem_supp.2 rfl
  · intro c hc
    rw [mem_singleton] at hc
    subst hc
    simp [win]
  · intro c hc c' hc'
    rw [mem_singleton] at hc hc'
    subst hc hc'
    simp only [lt_irrefl]

lemma lisPerm_le_n (w : Equiv.Perm (Fin n)) : lisPerm w ≤ n := by
  obtain ⟨g, hg, -⟩ := (le_lisPerm_iff w (lisPerm w)).1 le_rfl
  simpa using Fintype.card_le_of_injective g hg.injective

lemma one_le_lisPerm [NeZero n] (w : Equiv.Perm (Fin n)) : 1 ≤ lisPerm w :=
  (le_lisPerm_iff w 1).2 ⟨fun _ => 0, fun i j h => absurd h (by omega),
    fun i j h => absurd h (by omega)⟩

/-- Equal cumulative counts give equal counts. -/
lemma card_eq_of_card_le_eq {α : Type*} [Fintype α] (f g : α → ℕ)
    (h : ∀ M, (univ.filter fun x => f x ≤ M).card = (univ.filter fun x => g x ≤ M).card)
    (v : ℕ) : (univ.filter fun x => f x = v).card = (univ.filter fun x => g x = v).card := by
  classical
  have split : ∀ (f : α → ℕ) (v : ℕ), (univ.filter fun x => f x ≤ v + 1).card =
      (univ.filter fun x => f x ≤ v).card + (univ.filter fun x => f x = v + 1).card := by
    intro f v
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro x _ h1 h2
      omega
  rcases v with _ | v
  · have e : ∀ f : α → ℕ, (univ.filter fun x => f x = 0) = univ.filter fun x => f x ≤ 0 := by
      intro f
      ext x
      simp
    rw [e, e, h]
  · have := split f v
    have := split g v
    have := h v
    have := h (v + 1)
    omega

/-- **Theorem 2 (equidistribution).** Assume (T1), (T2), (D1) and (D2) for every
`1 ≤ M ≤ n - 1`. Then for every `v`, `#{w ∈ S_n : ζ(w) = v} = #{w ∈ S_n : LIS(w) = v}`. -/
theorem theorem2 [NeZero n]
    (hyp : ∀ M, 1 ≤ M → M < n → T1 n M ∧ T2le n M ∧ D1 K n M ∧ D2 K n M) (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card := by
  apply card_eq_of_card_le_eq
  intro M
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [filter_false_of_mem fun w _ => by have := one_le_zeta w; omega,
      filter_false_of_mem fun w _ => by have := one_le_lisPerm w; omega]
  rcases lt_or_ge M n with hMn | hMn
  · obtain ⟨hT1, hT2, hD1, hD2⟩ := hyp M hM hMn
    exact card_zeta_le_eq K hM hMn hT1 hT2 hD1 hD2
  · rw [filter_true_of_mem fun w _ => (zeta_le_n w).trans hMn,
      filter_true_of_mem fun w _ => (lisPerm_le_n w).trans hMn]

end ZetaLis
