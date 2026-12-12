import ZetaLis.Algebra.Determinantal

/-!
# The monomial orders of Sections 3 and 5.3

* `ZetaLis.transportOrder e m`: a monomial order transported along a bijection of the variables.
* `ZetaLis.lexCell n`: the lexicographic order with
  `G_{00} > G_{01} > ⋯ > G_{0,n-1} > G_{10} > ⋯ > G_{n-1,n-1}`, used in (D1).
* `ZetaLis.cyclicOrder n`: the order `≻` of Section 3. It compares the weights
  `ω(i, v) = N - γ(i, v)` first, with `N = n² > (n-1)²`, and breaks ties with `lexCell n`.
* `ZetaLis.cyclicOrder_isGammaCompatible`: `≻` is `γ`-compatible, so Theorem 3 applies to it.
-/

namespace ZetaLis

open MvPolynomial

open scoped MonomialOrder

section Transport

variable {σ τ : Type*}

/-- Transport a monomial order on `τ` to `σ` along a bijection `e : σ ≃ τ`. -/
noncomputable def transportOrder (e : σ ≃ τ) (m : MonomialOrder τ) : MonomialOrder σ where
  syn := m.syn
  toSyn := (Finsupp.domCongr e).trans m.toSyn
  toSyn_monotone := by
    intro a b h
    show m.toSyn (Finsupp.domCongr e a) ≤ m.toSyn (Finsupp.domCongr e b)
    apply m.toSyn_monotone
    rw [Finsupp.le_def] at h ⊢
    intro x
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    exact h _

lemma transportOrder_toSyn (e : σ ≃ τ) (m : MonomialOrder τ) (a : σ →₀ ℕ) :
    (transportOrder e m).toSyn a = m.toSyn (Finsupp.domCongr e a) := rfl

end Transport

variable {n : ℕ}

variable (n) in
/-- The lexicographic order of (D1): the variables are ordered row by row,
`G_{00} > G_{01} > ⋯ > G_{0,n-1} > G_{10} > ⋯ > G_{n-1,n-1}`. -/
noncomputable def lexCell : MonomialOrder (Cell n) :=
  transportOrder toLex (MonomialOrder.lex (σ := Fin n ×ₗ Fin n))

/-- The weight `ω(i, v) = N - γ(i, v)` of Section 3, with `N = n²`. Since `γ(i, v) ≤ (n-1)²`,
`ω` is positive. -/
def omegaW (c : Cell n) : ℕ := n ^ 2 - gamma c

lemma gamma_lt (c : Cell n) : gamma c < n ^ 2 :=
  Nat.pow_lt_pow_left (disp_lt c) (by norm_num)

/-- `ω(A) + γ(A) = N · deg(A)`. -/
lemma omegaW_add_gammaWeight (a : Cell n →₀ ℕ) :
    Finsupp.weight (fun c : Cell n => omegaW c) a + gammaWeight a = n ^ 2 * a.degree := by
  unfold gammaWeight
  rw [Finsupp.weight_eq_sum, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have := gamma_lt c
  simp only [omegaW, smul_eq_mul]
  rw [← mul_add, Nat.sub_add_cancel this.le, mul_comm]

variable (n) in
/-- Type synonym carrying the order `≻` of Section 3. -/
def CycSyn := Cell n →₀ ℕ

namespace CycSyn

noncomputable instance : AddCommMonoid (CycSyn n) :=
  inferInstanceAs (AddCommMonoid (Cell n →₀ ℕ))

/-- The comparison key of `≻`: first the `ω`-weight, then the lexicographic tie-break. -/
noncomputable def key (a : CycSyn n) : ℕ ×ₗ (lexCell n).syn :=
  toLex (Finsupp.weight (fun c : Cell n => omegaW c) (a : Cell n →₀ ℕ),
    (lexCell n).toSyn (a : Cell n →₀ ℕ))

lemma key_injective : Function.Injective (key (n := n)) := by
  intro a b h
  have h2 := congrArg (fun p => (ofLex p).2) h
  exact (lexCell n).toSyn.injective h2

noncomputable instance : LinearOrder (CycSyn n) := LinearOrder.lift' key key_injective

lemma le_iff_key {a b : CycSyn n} : a ≤ b ↔ key a ≤ key b := Iff.rfl

lemma lt_iff_key {a b : CycSyn n} : a < b ↔ key a < key b := Iff.rfl

lemma key_le_iff {a b : CycSyn n} :
    key a ≤ key b ↔
      Finsupp.weight (fun c : Cell n => omegaW c) (a : Cell n →₀ ℕ) <
          Finsupp.weight (fun c : Cell n => omegaW c) (b : Cell n →₀ ℕ) ∨
        Finsupp.weight (fun c : Cell n => omegaW c) (a : Cell n →₀ ℕ) =
            Finsupp.weight (fun c : Cell n => omegaW c) (b : Cell n →₀ ℕ) ∧
          (lexCell n).toSyn (a : Cell n →₀ ℕ) ≤ (lexCell n).toSyn (b : Cell n →₀ ℕ) :=
  Prod.Lex.toLex_le_toLex

lemma key_lt_iff {a b : CycSyn n} :
    key a < key b ↔
      Finsupp.weight (fun c : Cell n => omegaW c) (a : Cell n →₀ ℕ) <
          Finsupp.weight (fun c : Cell n => omegaW c) (b : Cell n →₀ ℕ) ∨
        Finsupp.weight (fun c : Cell n => omegaW c) (a : Cell n →₀ ℕ) =
            Finsupp.weight (fun c : Cell n => omegaW c) (b : Cell n →₀ ℕ) ∧
          (lexCell n).toSyn (a : Cell n →₀ ℕ) < (lexCell n).toSyn (b : Cell n →₀ ℕ) :=
  Prod.Lex.toLex_lt_toLex

/-- `ω` is additive on `CycSyn`. -/
lemma weight_add (x y : CycSyn n) :
    Finsupp.weight (fun c : Cell n => omegaW c) ((x + y : CycSyn n) : Cell n →₀ ℕ) =
      Finsupp.weight (fun c : Cell n => omegaW c) (x : Cell n →₀ ℕ) +
        Finsupp.weight (fun c : Cell n => omegaW c) (y : Cell n →₀ ℕ) :=
  map_add (Finsupp.weight (fun c : Cell n => omegaW c)) (x : Cell n →₀ ℕ) y

/-- The tie-break is additive on `CycSyn`. -/
lemma toSyn_add (x y : CycSyn n) :
    (lexCell n).toSyn ((x + y : CycSyn n) : Cell n →₀ ℕ) =
      (lexCell n).toSyn (x : Cell n →₀ ℕ) + (lexCell n).toSyn (y : Cell n →₀ ℕ) :=
  map_add (lexCell n).toSyn (x : Cell n →₀ ℕ) y

instance : IsOrderedAddMonoid (CycSyn n) where
  add_le_add_left a b h c := by
    rw [le_iff_key, key_le_iff] at h ⊢
    rw [weight_add, weight_add, toSyn_add, toSyn_add]
    rcases h with h | ⟨h1, h2⟩
    · left
      omega
    · right
      exact ⟨by omega, add_le_add h2 le_rfl⟩

instance : WellFoundedLT (CycSyn n) :=
  StrictMono.wellFoundedLT (f := key) fun _ _ h => h

end CycSyn

variable (n) in
/-- The monomial order `≻` of Section 3: compare `ω`-weights first (larger is bigger), with
`ω(i, v) = n² - γ(i, v)`, and break ties lexicographically. -/
noncomputable def cyclicOrder : MonomialOrder (Cell n) where
  syn := CycSyn n
  toSyn := { toEquiv := Equiv.refl _, map_add' := fun _ _ => rfl }
  toSyn_monotone := by
    intro a b h
    show CycSyn.key a ≤ CycSyn.key b
    refine CycSyn.key_le_iff.2 ?_
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le h).symm⟩
    have hw : Finsupp.weight (fun c : Cell n => omegaW c) (a + d) =
        Finsupp.weight (fun c : Cell n => omegaW c) a +
          Finsupp.weight (fun c : Cell n => omegaW c) d := map_add _ _ _
    have hlex : (lexCell n).toSyn a ≤ (lexCell n).toSyn (a + d) :=
      (lexCell n).toSyn_monotone le_self_add
    rcases Nat.eq_zero_or_pos (Finsupp.weight (fun c : Cell n => omegaW c) d) with h0 | h0
    · right
      exact ⟨by omega, hlex⟩
    · left
      omega

/-- The order `≻` of Section 3 is `γ`-compatible. -/
theorem cyclicOrder_isGammaCompatible : IsGammaCompatible (cyclicOrder n) := by
  intro a b hdeg hγ
  show CycSyn.key a < CycSyn.key b
  refine CycSyn.key_lt_iff.2 ?_
  left
  have ha := omegaW_add_gammaWeight a
  have hb := omegaW_add_gammaWeight b
  rw [hdeg] at ha
  generalize n ^ 2 * b.degree = N at ha hb
  omega

end ZetaLis
