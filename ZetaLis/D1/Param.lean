import ZetaLis.Algebra.Determinantal

/-!
# The parametrisation `G = Y Z` and leading terms of minors (towards (D1))

Let `Y` be a generic `n × M` matrix and `Z` a generic `M × n` matrix, with entries the variables
`y(i, l)` and `z(l, q)` of `K[Y, Z]` (`ZetaLis.D1.YZVar`). The algebra map
`φ : K[G] → K[Y, Z]`, `G ↦ Y Z` (`ZetaLis.D1.phi`), kills every minor of size `> M`
(`ZetaLis.D1.phi_gminor_eq_zero`, `ZetaLis.D1.phi_minorIdeal`).

With the lexicographic order `ZetaLis.D1.ordYZ` (the `z` variables first, by `(l, q)`, then the
`y` variables, by `(i, l)`), the leading monomial of `φ(det G[I, J])` for a minor of size `k ≤ M`
with increasing `I, J` is `∏_{c<k} z(c, J_c) y(I_c, c)` (`ZetaLis.D1.degree_phi_gminor`). The
proof expands `det (Y_I Z_J)` by Cauchy–Binet (`ZetaLis.D1.det_mul_eq_sum`): the terms are indexed
by an injective colouring `κ` of the rows and a permutation `σ`, and the diagonal term dominates
(`ZetaLis.D1.E_lt`).
-/

namespace ZetaLis.D1

open MvPolynomial Finset Matrix

open scoped MonomialOrder

variable (n M : ℕ)

/-- The variables of `K[Y, Z]`: `inl (i, l)` is `y(i, l)` and `inr (l, q)` is `z(l, q)`. -/
def YZVar := (Fin n × Fin M) ⊕ (Fin M × Fin n)

instance : DecidableEq (YZVar n M) :=
  inferInstanceAs (DecidableEq ((Fin n × Fin M) ⊕ (Fin M × Fin n)))
instance : Fintype (YZVar n M) :=
  inferInstanceAs (Fintype ((Fin n × Fin M) ⊕ (Fin M × Fin n)))

variable {n M}

/-- The variable `y(i, l)`. -/
def yv (i : Fin n) (l : Fin M) : YZVar n M := Sum.inl (i, l)
/-- The variable `z(l, q)`. -/
def zv (l : Fin M) (q : Fin n) : YZVar n M := Sum.inr (l, q)

/-- The order key: all `z` variables come first, `z(l, q)` by `(l, q)`, then `y(i, l)` by
`(i, l)`. -/
def key : YZVar n M → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | .inr (l, q) => toLex (0, toLex (l.val, q.val))
  | .inl (i, l) => toLex (1, toLex (i.val, l.val))

lemma key_injective : Function.Injective (key (n := n) (M := M)) := by
  rintro (⟨i, l⟩ | ⟨l, q⟩) (⟨i', l'⟩ | ⟨l', q'⟩) h <;>
    simp only [key, toLex_inj, Prod.mk.injEq] at h
  · obtain ⟨-, h1, h2⟩ := h
    rw [Fin.ext h1, Fin.ext h2]
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · obtain ⟨-, h1, h2⟩ := h
    rw [Fin.ext h1, Fin.ext h2]

instance : LinearOrder (YZVar n M) := LinearOrder.lift' key key_injective

lemma lt_iff_key {v w : YZVar n M} : v < w ↔ key v < key w := Iff.rfl

lemma zv_lt_zv {l l' : Fin M} {q q' : Fin n} :
    zv l q < zv l' q' ↔ l < l' ∨ (l = l' ∧ q < q') := by
  rw [lt_iff_key]
  simp only [zv, key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or,
    Fin.lt_def, Fin.ext_iff]

lemma yv_lt_yv {i i' : Fin n} {l l' : Fin M} :
    yv i l < yv i' l' ↔ i < i' ∨ (i = i' ∧ l < l') := by
  rw [lt_iff_key]
  simp only [yv, key, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or,
    Fin.lt_def, Fin.ext_iff]

lemma zv_lt_yv (l : Fin M) (q i : Fin n) (l' : Fin M) : zv l q < yv i l' := by
  rw [lt_iff_key]
  simp only [zv, yv, key, Prod.Lex.toLex_lt_toLex]
  left
  decide

instance : WellFoundedGT (YZVar n M) := Finite.to_wellFoundedGT

/-- The lexicographic monomial order on `K[Y, Z]`. -/
noncomputable def ordYZ : MonomialOrder (YZVar n M) := MonomialOrder.lex

lemma ordYZ_lt_iff {e e' : YZVar n M →₀ ℕ} :
    e ≺[ordYZ] e' ↔ ∃ v, (∀ w, w < v → e w = e' w) ∧ e v < e' v := by
  show toLex e < toLex e' ↔ _
  rw [Finsupp.Lex.lt_iff]
  rfl

/-- **Cauchy–Binet expansion.** `det (A B) = Σ_κ (∏_i B (κ i) i) · det (A[:, κ])`. -/
lemma det_mul_eq_sum {R : Type*} [CommRing R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R)
    (B : Matrix (Fin m) (Fin k) R) :
    (A * B).det = ∑ κ : Fin k → Fin m,
      (∏ i, B (κ i) i) * (Matrix.of fun r i => A r (κ i)).det := by
  have hexp : ∀ σ : Equiv.Perm (Fin k), ∏ i, (A * B) (σ i) i =
      ∑ κ : Fin k → Fin m, ∏ i, (A (σ i) (κ i) * B (κ i) i) := by
    intro σ
    simp_rw [Matrix.mul_apply]
    exact Fintype.prod_sum fun i l => A (σ i) l * B l i
  rw [det_apply]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro κ _
  rw [det_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]
  ring

lemma det_cols_eq_zero {R : Type*} [CommRing R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R)
    {κ : Fin k → Fin m} (hκ : ¬ Function.Injective κ) :
    (Matrix.of fun r i => A r (κ i)).det = 0 := by
  simp only [Function.Injective, not_forall] at hκ
  obtain ⟨i, j, hij, hne⟩ := hκ
  exact det_zero_of_column_eq hne fun r => by simp [hij]

/-! ### The parametrisation `G ↦ Y Z` -/

variable (K : Type*) [Field K]

variable (n M) in
/-- `φ : K[G] → K[Y, Z]`, `G_{ij} ↦ Σ_l y(i, l) z(l, j)`. -/
noncomputable def phi : MvPolynomial (Cell n) K →ₐ[K] MvPolynomial (YZVar n M) K :=
  aeval fun c => ∑ l : Fin M, X (yv c.1 l) * X (zv l c.2)

/-- The minor of the generic matrix with rows `I r` and columns `J s`. -/
noncomputable def gminor {k : ℕ} (I J : Fin k → Fin n) : MvPolynomial (Cell n) K :=
  (Matrix.of fun r s => X (I r, J s)).det

variable (M) in
/-- The `k × M` matrix `Y[I, :]`. -/
noncomputable def Ymat {k : ℕ} (I : Fin k → Fin n) :
    Matrix (Fin k) (Fin M) (MvPolynomial (YZVar n M) K) :=
  Matrix.of fun r l => X (yv (I r) l)

variable (M) in
/-- The `M × k` matrix `Z[:, J]`. -/
noncomputable def Zmat {k : ℕ} (J : Fin k → Fin n) :
    Matrix (Fin M) (Fin k) (MvPolynomial (YZVar n M) K) :=
  Matrix.of fun l s => X (zv l (J s))

lemma phi_gminor {k : ℕ} (I J : Fin k → Fin n) :
    phi n M K (gminor K I J) = (Ymat M K I * Zmat M K J).det := by
  unfold gminor
  rw [AlgHom.map_det]
  congr 1
  refine Matrix.ext fun r s => ?_
  simp [phi, Matrix.mul_apply, Ymat, Zmat]

/-- `φ` kills the `(M + 1)`-minors: `Y Z` has rank at most `M`. -/
lemma phi_gminor_eq_zero {k : ℕ} (hk : M < k) (I J : Fin k → Fin n) :
    phi n M K (gminor K I J) = 0 := by
  rw [phi_gminor, det_mul_eq_sum]
  apply sum_eq_zero
  intro κ _
  rw [det_cols_eq_zero _ (fun h => by
    have := Fintype.card_le_of_injective κ h
    simp at this
    omega), mul_zero]

lemma minor_eq_gminor (P Q : Finset (Fin n)) (h : P.card = Q.card) :
    minor K n P Q h = gminor K (P.orderEmbOfFin rfl) (Q.orderEmbOfFin h.symm) := by
  unfold minor gminor genericMatrix
  rfl

lemma phi_minorIdeal : (minorIdeal K n (M + 1)).map (phi n M K) = ⊥ := by
  rw [minorIdeal, Ideal.map_span, Ideal.span_eq_bot]
  rintro _ ⟨f, ⟨P, Q, h, hP, rfl⟩, rfl⟩
  rw [minor_eq_gminor]
  exact phi_gminor_eq_zero K (by omega) _ _

/-! ### Leading terms -/

/-- A polynomial with one dominant term. -/
lemma degree_of_dominant {τ ι : Type*} (m : MonomialOrder τ) (s : Finset ι) (c : ι → K)
    (E : ι → τ →₀ ℕ) {x₀ : ι} (hx₀ : x₀ ∈ s) (hc : c x₀ ≠ 0)
    (hlt : ∀ x ∈ s, x ≠ x₀ → E x ≺[m] E x₀) :
    (∑ x ∈ s, c x • monomial (E x) (1 : K)) ≠ 0 ∧
      m.degree (∑ x ∈ s, c x • monomial (E x) (1 : K)) = E x₀ := by
  classical
  have hcoeff : (∑ x ∈ s, c x • monomial (E x) (1 : K)).coeff (E x₀) = c x₀ := by
    rw [coeff_sum, sum_eq_single x₀]
    · simp
    · intro x hx hne
      have : E x ≠ E x₀ := fun h => by
        have := hlt x hx hne
        rw [h] at this
        exact lt_irrefl _ this
      simp [coeff_monomial, this]
    · intro h
      exact absurd hx₀ h
  have hne : (∑ x ∈ s, c x • monomial (E x) (1 : K)) ≠ 0 := fun h => by
    rw [h, MvPolynomial.coeff_zero] at hcoeff
    exact hc hcoeff.symm
  refine ⟨hne, ?_⟩
  apply m.toSyn.injective
  apply le_antisymm
  · show m.degree _ ≼[m] E x₀
    rw [MonomialOrder.degree_le_iff]
    intro e he
    rw [mem_support_iff, coeff_sum] at he
    obtain ⟨x, hx, hxe⟩ := exists_ne_zero_of_sum_ne_zero he
    have hEx : E x = e := by
      by_contra h
      simp [coeff_monomial, h] at hxe
    rw [← hEx]
    by_cases hxx : x = x₀
    · rw [hxx]
    · exact (hlt x hx hxx).le
  · apply MonomialOrder.le_degree
    rw [mem_support_iff, hcoeff]
    exact hc

lemma sum_single_apply {ι τ : Type*} [Fintype ι] [DecidableEq τ] (f : ι → τ) (v : τ) :
    (∑ i, Finsupp.single (f i) 1 : τ →₀ ℕ) v = (univ.filter fun i => f i = v).card := by
  classical
  rw [Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [sum_boole]
  simp

variable {k : ℕ}

/-- Exponent of the `z`-part of the term `κ`. -/
noncomputable def Ez (J : Fin k → Fin n) (κ : Fin k → Fin M) : YZVar n M →₀ ℕ :=
  ∑ i, Finsupp.single (zv (κ i) (J i)) 1

/-- Exponent of the `y`-part of the term `(κ, σ)`. -/
noncomputable def Ey (I : Fin k → Fin n) (κ : Fin k → Fin M) (σ : Equiv.Perm (Fin k)) :
    YZVar n M →₀ ℕ :=
  ∑ i, Finsupp.single (yv (I (σ i)) (κ i)) 1

lemma Ez_zv (J : Fin k → Fin n) (κ : Fin k → Fin M) (l : Fin M) (q : Fin n) :
    Ez J κ (zv l q) = (univ.filter fun i => κ i = l ∧ J i = q).card := by
  classical
  rw [Ez, sum_single_apply]
  congr 1
  apply filter_congr
  intro i _
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

lemma Ez_yv (J : Fin k → Fin n) (κ : Fin k → Fin M) (p : Fin n) (l : Fin M) :
    Ez J κ (yv p l) = 0 := by
  classical
  rw [Ez, sum_single_apply]
  simp [zv, yv]

lemma Ey_zv (I : Fin k → Fin n) (κ : Fin k → Fin M) (σ : Equiv.Perm (Fin k)) (l : Fin M)
    (q : Fin n) : Ey I κ σ (zv l q) = 0 := by
  classical
  rw [Ey, sum_single_apply]
  simp [zv, yv]

lemma Ey_yv (I : Fin k → Fin n) (κ : Fin k → Fin M) (σ : Equiv.Perm (Fin k)) (p : Fin n)
    (l : Fin M) : Ey I κ σ (yv p l) = (univ.filter fun i => I (σ i) = p ∧ κ i = l).card := by
  classical
  rw [Ey, sum_single_apply]
  congr 1
  apply filter_congr
  intro i _
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

lemma YZVar.cases (v : YZVar n M) : (∃ p l, v = yv p l) ∨ ∃ l q, v = zv l q := by
  rcases v with ⟨p, l⟩ | ⟨l, q⟩
  · exact Or.inl ⟨p, l, rfl⟩
  · exact Or.inr ⟨l, q, rfl⟩

/-- The `(κ, σ)` term is dominated by the diagonal term `(κ*, 1)`. -/
lemma E_lt (hk : k ≤ M) {I J : Fin k → Fin n} (hI : StrictMono I) (hJ : StrictMono J)
    {κ : Fin k → Fin M} (hκ : Function.Injective κ) {σ : Equiv.Perm (Fin k)}
    (hne : (κ, σ) ≠ (Fin.castLE hk, 1)) :
    Ez J κ + Ey I κ σ ≺[ordYZ] Ez J (Fin.castLE hk) + Ey I (Fin.castLE hk) 1 := by
  classical
  rw [ordYZ_lt_iff]
  by_cases hκs : κ = Fin.castLE hk
  · subst hκs
    have hσ : σ ≠ 1 := fun h => hne (by rw [h])
    have hex : (univ.filter fun i => σ i ≠ i).Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra H
        push Not at H
        exact hσ (Equiv.ext H)
      exact ⟨i, by simp [hi]⟩
    set i₀ := (univ.filter fun i => σ i ≠ i).min' hex
    have hσ₀ : σ i₀ ≠ i₀ := (mem_filter.1 (min'_mem _ hex)).2
    have hfix : ∀ i, i < i₀ → σ i = i := fun i hi => by
      by_contra H
      exact absurd (min'_le _ i (by simp [H])) (not_le.2 hi)
    refine ⟨yv (I i₀) (Fin.castLE hk i₀), fun w hw => ?_, ?_⟩
    · rcases YZVar.cases w with ⟨p, l, rfl⟩ | ⟨l, q, rfl⟩
      · rw [yv_lt_yv] at hw
        simp only [Finsupp.add_apply, Ez_yv, Ey_yv, zero_add]
        have key : ∀ i, (I (σ i) = p ∧ Fin.castLE hk i = l) ↔
            (I ((1 : Equiv.Perm (Fin k)) i) = p ∧ Fin.castLE hk i = l) := by
          intro i
          rw [Equiv.Perm.one_apply]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_cases hi : i < i₀
            · rwa [hfix i hi] at h1
            · exfalso
              push Not at hi
              have hl : l.val = i.val := by rw [← h2]; rfl
              rcases hw with hw | ⟨hw1, hw2⟩
              · have h3 : σ i < i₀ := hI.lt_iff_lt.1 (h1 ▸ hw)
                have h4 := hfix _ h3
                have : σ i = i := σ.injective h4
                rw [this] at h3
                exact absurd h3 (not_lt.2 hi)
              · rw [Fin.lt_def] at hw2
                simp only [Fin.coe_castLE] at hw2
                rw [Fin.le_def] at hi
                omega
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_cases hi : i < i₀
            · rwa [hfix i hi]
            · exfalso
              push Not at hi
              have hl : l.val = i.val := by rw [← h2]; rfl
              rcases hw with hw | ⟨hw1, hw2⟩
              · have h3 : i < i₀ := hI.lt_iff_lt.1 (h1 ▸ hw)
                exact absurd h3 (not_lt.2 hi)
              · rw [Fin.lt_def] at hw2
                simp only [Fin.coe_castLE] at hw2
                rw [Fin.le_def] at hi
                omega
        simp only [key]
      · simp only [Finsupp.add_apply, Ey_zv]
    · simp only [Finsupp.add_apply, Ez_yv, Ey_yv, zero_add]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, by simp, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro h1
        exact absurd (hI.injective h1) hσ₀
      · intro i
        simp only [mem_filter, mem_univ, true_and, Equiv.Perm.one_apply, and_imp]
        intro h1 h2
        have hii : i = i₀ := Fin.castLE_injective hk h2
        subst hii
        exact absurd (hI.injective h1) hσ₀
  · have hex : (univ.filter fun i => κ i ≠ Fin.castLE hk i).Nonempty := by
      obtain ⟨i, hi⟩ : ∃ i, κ i ≠ Fin.castLE hk i := by
        by_contra H
        push Not at H
        exact hκs (funext H)
      exact ⟨i, by simp [hi]⟩
    set i₀ := (univ.filter fun i => κ i ≠ Fin.castLE hk i).min' hex
    have hκ₀ : κ i₀ ≠ Fin.castLE hk i₀ := (mem_filter.1 (min'_mem _ hex)).2
    have hagree : ∀ i, i < i₀ → κ i = Fin.castLE hk i := fun i hi => by
      by_contra H
      exact absurd (min'_le _ i (by simp [H])) (not_le.2 hi)
    refine ⟨zv (Fin.castLE hk i₀) (J i₀), fun w hw => ?_, ?_⟩
    · rcases YZVar.cases w with ⟨p, l, rfl⟩ | ⟨l, q, rfl⟩
      · exact absurd hw (not_lt.2 (zv_lt_yv _ _ _ _).le)
      · rw [zv_lt_zv] at hw
        simp only [Finsupp.add_apply, Ez_zv, Ey_zv, add_zero]
        have key : ∀ i, (κ i = l ∧ J i = q) ↔ (Fin.castLE hk i = l ∧ J i = q) := by
          intro i
          by_cases hi : i < i₀
          · rw [hagree i hi]
          · push Not at hi
            constructor
            · rintro ⟨h1, h2⟩
              exfalso
              rcases hw with hw | ⟨hw1, hw2⟩
              · have hlk : l.val < k := by
                  rw [Fin.lt_def] at hw
                  simp only [Fin.coe_castLE] at hw
                  omega
                have hl' : κ ⟨l.val, hlk⟩ = l := by
                  rw [hagree ⟨l.val, hlk⟩ (by
                    rw [Fin.lt_def] at hw ⊢
                    simp only [Fin.coe_castLE] at hw
                    exact hw)]
                  ext
                  rfl
                have := hκ (h1.trans hl'.symm)
                rw [this, Fin.le_def] at hi
                rw [Fin.lt_def] at hw
                simp only [Fin.coe_castLE] at hw
                simp only at hi
                omega
              · have := hJ.lt_iff_lt.1 (h2 ▸ hw2)
                exact absurd this (not_lt.2 hi)
            · rintro ⟨h1, h2⟩
              exfalso
              rcases hw with hw | ⟨hw1, hw2⟩
              · rw [← h1, Fin.lt_def] at hw
                simp only [Fin.coe_castLE] at hw
                rw [Fin.le_def] at hi
                omega
              · have := hJ.lt_iff_lt.1 (h2 ▸ hw2)
                exact absurd this (not_lt.2 hi)
        simp only [key]
    · simp only [Finsupp.add_apply, Ez_zv, Ey_zv, add_zero]
      apply card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i₀, by simp, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_and]
        intro h1
        exact absurd h1 hκ₀
      · intro i
        simp only [mem_filter, mem_univ, true_and, and_imp]
        intro h1 h2
        have hii : i = i₀ := hJ.injective h2
        subst hii
        exact absurd h1 hκ₀

lemma prod_X_eq_monomial {τ ι : Type*} [Fintype ι] (v : ι → τ) :
    (∏ i, X (v i) : MvPolynomial τ K) = monomial (∑ i, Finsupp.single (v i) 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- `φ(det G[I, J])` as a signed sum of monomials over injective `κ` and permutations `σ`. -/
lemma phi_gminor_expand (I J : Fin k → Fin n) :
    phi n M K (gminor K I J) =
      ∑ x ∈ (univ.filter fun κ : Fin k → Fin M => Function.Injective κ) ×ˢ
          (univ : Finset (Equiv.Perm (Fin k))),
        (((Equiv.Perm.sign x.2 : ℤ) : K)) • monomial (Ez J x.1 + Ey I x.1 x.2) (1 : K) := by
  classical
  rw [phi_gminor, det_mul_eq_sum, ← sum_filter_of_ne (p := fun κ => Function.Injective κ)
    (fun κ _ h => by
      by_contra hκ
      apply h
      rw [det_cols_eq_zero _ hκ, mul_zero])]
  rw [sum_product]
  apply sum_congr rfl
  intro κ _
  have hz : ∏ i, Zmat M K J (κ i) i = monomial (Ez J κ) 1 := by
    simp only [Zmat, of_apply]
    exact prod_X_eq_monomial K _
  rw [hz, det_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro σ _
  have hy : ∏ i, (Matrix.of fun r i => Ymat M K I r (κ i)) (σ i) i = monomial (Ey I κ σ) 1 := by
    simp only [Ymat, of_apply]
    exact prod_X_eq_monomial K _
  rw [hy, Units.smul_def, zsmul_eq_mul, smul_eq_C_mul, ← mul_assoc, mul_comm (monomial _ _),
    mul_assoc, monomial_mul_monomial, mul_one, Int.cast_comm]
  exact mul_comm _ _

variable (M) in
/-- The leading exponent `∏_{c<k} z(c, J_c) y(I_c, c)` of `φ(det G[I, J])`. -/
noncomputable def Estar (hk : k ≤ M) (I J : Fin k → Fin n) : YZVar n M →₀ ℕ :=
  Ez J (Fin.castLE hk) + Ey I (Fin.castLE hk) 1

/-- **Leading term of `φ` of a minor.** For `k ≤ M` and increasing `I, J`, `φ(det G[I, J])` is
nonzero with leading exponent `Estar`. -/
theorem degree_phi_gminor (hk : k ≤ M) {I J : Fin k → Fin n} (hI : StrictMono I)
    (hJ : StrictMono J) :
    phi n M K (gminor K I J) ≠ 0 ∧ ordYZ.degree (phi n M K (gminor K I J)) = Estar M hk I J := by
  rw [phi_gminor_expand]
  refine degree_of_dominant K ordYZ
    ((univ.filter fun κ : Fin k → Fin M => Function.Injective κ) ×ˢ
      (univ : Finset (Equiv.Perm (Fin k))))
    (fun x => ((Equiv.Perm.sign x.2 : ℤ) : K)) (fun x => Ez J x.1 + Ey I x.1 x.2)
    (x₀ := (Fin.castLE hk, 1)) ?_ ?_ ?_
  · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
    exact Fin.castLE_injective hk
  · simp
  · rintro ⟨κ, σ⟩ hx hne
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hx
    exact E_lt hk hI hJ hx hne

end ZetaLis.D1

