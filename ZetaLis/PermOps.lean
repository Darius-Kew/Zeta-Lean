import ZetaLis.Count
import ZetaLis.D1.Main
import ZetaLis.Rotation

/-!
# Corollary C of the paper: a rotation-invariant basis of permutation operators

Let `V = K^M` with basis `e_0, …, e_{M-1}`, and let `S_n` act on `V^{⊗n}` by permuting tensor
factors. In the basis `e_b = e_{b(0)} ⊗ ⋯ ⊗ e_{b(n-1)}`, `b : Fin n → Fin M`, the operator `P_w`
sends `e_b` to `e_{b ∘ w}`; we work with its matrix `ZetaLis.permOp K M w`, whose entry in row `α`
and column `β` is `1` if `α = β ∘ w` and `0` otherwise.

* **`ZetaLis.linearIndependent_permOp`**: for `M ≥ 1`, the `P_w` with `ζ(w) ≤ M` are linearly
  independent.
* **`ZetaLis.span_permOp_zeta`**: they span the same space as all the `P_w`.
* **`ZetaLis.permOp_rot`**: `P_{rot w} = P_c P_w P_c⁻¹`, so conjugation by `P_c` permutes this
  basis (`ζ` is rotation invariant).
* **`ZetaLis.trace_conjPermSpan`**: the trace of `X ↦ P_c^d X P_c^{-d}` on the span `A_M` of the
  `P_w` is the number of `w` with `ζ(w) ≤ M` and `rot^d(w) = w`.

Not formalized: that `A_M = End_{GL(V)}(V^{⊗n})` (the first fundamental theorem of invariant theory
for `GL(V)`), and the evaluation of the trace in the last item as `Σ_λ χ^λ(c^d)²` (Schur–Weyl
duality and Springer's theorem), which turn the last item into the cyclic sieving statement of
Corollary C(b).

Proof of the first two items, for `1 ≤ M < n`. Let `φ : K[G] → K[Y, Z]`, `G ↦ Y Z`
(`ZetaLis.D1.phi`). Then `φ(g_w) = Σ_α ∏_i y(i, α i) z(α i, w i)`, so the coefficient of
`∏_i y(i, α i) ∏_j z(β j, j)` in `φ(Σ_w x_w g_w)` is the `(α, β)` entry of `Σ_w x_w P_w`
(`ZetaLis.toOp`, `ZetaLis.toOp_permExp`, `ZetaLis.phi_sum_eq_zero`).

* `φ` kills `I_{M+1}`, and the lower bound of (D1) shows that, in each degree, nothing else:
  `ZetaLis.mem_minorIdeal_of_phi_eq_zero`.
* Independence: if `Σ x_w P_w = 0` with all `ζ(w) ≤ M`, then `φ(Σ x_w g_w) = 0`, so
  `Σ x_w g_w ∈ I_{M+1}`; but the `g_w` with `ζ(w) ≤ M` are standard for the order `≻`
  (Theorem B), so `x = 0`.
* Spanning: every `g_u` is congruent modulo `I_{M+1}` to a combination of standard monomials of
  multidegree `(1^n; 1^n)`, that is, of `g_w` with `ζ(w) ≤ M`; apply `toOp`.

For `M ≥ n` all `ζ(w) ≤ M`, and the `P_w` are independent because `e_β ↦ e_{β ∘ w}` with `β`
injective distinguishes them.
-/

namespace ZetaLis

open MvPolynomial Finset

open scoped MonomialOrder

variable {n : ℕ} (K : Type*) [Field K] (M : ℕ)

/-! ### The operators `P_w` -/

/-- The matrix of `P_w : e_β ↦ e_{β ∘ w}` on `(K^M)^{⊗n}`: the entry in row `α` and column `β` is
`1` if `α = β ∘ w` and `0` otherwise. -/
def permOp (w : Equiv.Perm (Fin n)) : Matrix (Fin n → Fin M) (Fin n → Fin M) K :=
  Matrix.of fun α β => if α = β ∘ w then 1 else 0

lemma permOp_apply (w : Equiv.Perm (Fin n)) (α β : Fin n → Fin M) :
    permOp K M w α β = if α = β ∘ w then 1 else 0 := rfl

/-- `P_u P_w = P_{w u}`. -/
lemma permOp_mul (u w : Equiv.Perm (Fin n)) :
    permOp K M u * permOp K M w = permOp K M (w * u) := by
  ext α β
  simp only [Matrix.mul_apply, permOp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' univ (β ∘ w)]
  simp only [mem_univ, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_assoc]
  split_ifs <;> simp_all

lemma permOp_one : permOp K M (1 : Equiv.Perm (Fin n)) = 1 := by
  ext α β
  simp [permOp_apply, Matrix.one_apply]

lemma permOp_conj (g w : Equiv.Perm (Fin n)) :
    permOp K M g * permOp K M w * permOp K M g⁻¹ = permOp K M (g⁻¹ * w * g) := by
  rw [permOp_mul, permOp_mul, mul_assoc]

variable [NeZero n]

/-- The long cycle `c : i ↦ i + 1`. -/
def cyc : Equiv.Perm (Fin n) := Equiv.addRight 1

lemma rot_eq_conj (w : Equiv.Perm (Fin n)) : rot w = cyc⁻¹ * w * cyc := by
  ext i
  simp [rot_apply, cyc, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, sub_eq_add_neg]

lemma rot_iterate_eq (d : ℕ) (w : Equiv.Perm (Fin n)) :
    rot^[d] w = (cyc ^ d)⁻¹ * w * cyc ^ d := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, rot_eq_conj, pow_succ']
    group

/-- Conjugation by `P_c` acts on the `P_w` as rotation: `P_{rot w} = P_c P_w P_c⁻¹`. -/
theorem permOp_rot (w : Equiv.Perm (Fin n)) :
    permOp K M (rot w) = permOp K M cyc * permOp K M w * permOp K M cyc⁻¹ := by
  rw [permOp_mul, permOp_mul, rot_eq_conj, mul_assoc]

/-! ### The parametrisation `G = Y Z` and the matrix entries of `Σ x_w P_w` -/

open D1

variable {M} in
/-- The exponent of `∏_i y(i, α i) ∏_j z(β j, j)` in `K[Y, Z]`. -/
noncomputable def mexp (α β : Fin n → Fin M) : YZVar n M →₀ ℕ :=
  ∑ i, Finsupp.single (yv i (α i)) 1 + ∑ j, Finsupp.single (zv (β j) j) 1

variable {M}

omit [NeZero n] in
lemma yv_eq_yv_iff {i i' : Fin n} {l l' : Fin M} : yv i l = yv i' l' ↔ i = i' ∧ l = l' := by
  constructor
  · intro h
    have h' : ((i, l) : Fin n × Fin M) = (i', l') := Sum.inl.inj h
    exact Prod.mk.inj h'
  · rintro ⟨rfl, rfl⟩
    rfl

omit [NeZero n] in
lemma zv_eq_zv_iff {l l' : Fin M} {j j' : Fin n} : zv l j = zv l' j' ↔ l = l' ∧ j = j' := by
  constructor
  · intro h
    have h' : ((l, j) : Fin M × Fin n) = (l', j') := Sum.inr.inj h
    exact Prod.mk.inj h'
  · rintro ⟨rfl, rfl⟩
    rfl

omit [NeZero n] in
lemma zv_ne_yv (l l' : Fin M) (i j : Fin n) : zv l j ≠ yv i l' := Sum.inr_ne_inl

omit [NeZero n] in
lemma mexp_yv (α β : Fin n → Fin M) (i : Fin n) (l : Fin M) :
    mexp α β (yv i l) = if α i = l then 1 else 0 := by
  classical
  simp only [mexp, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply]
  have h1 : (∑ i', if yv i' (α i') = yv i l then (1 : ℕ) else 0) = if α i = l then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun i' _ hi' => if_neg fun h => hi' (yv_eq_yv_iff.1 h).1)
      (by simp)]
    simp only [yv_eq_yv_iff, true_and]
  have h2 : (∑ j, if zv (β j) j = yv i l then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (zv_ne_yv _ _ _ _)
  rw [h1, h2, add_zero]

omit [NeZero n] in
lemma mexp_zv (α β : Fin n → Fin M) (l : Fin M) (j : Fin n) :
    mexp α β (zv l j) = if β j = l then 1 else 0 := by
  classical
  simp only [mexp, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply]
  have h1 : (∑ i, if yv i (α i) = zv l j then (1 : ℕ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg fun h => zv_ne_yv _ _ _ _ h.symm
  have h2 : (∑ j', if zv (β j') j' = zv l j then (1 : ℕ) else 0) = if β j = l then 1 else 0 := by
    rw [Finset.sum_eq_single j (fun j' _ hj' => if_neg fun h => hj' (zv_eq_zv_iff.1 h).2)
      (by simp)]
    simp only [zv_eq_zv_iff, and_true]
  rw [h1, h2, zero_add]

omit [NeZero n] in
lemma mexp_inj {α β α' β' : Fin n → Fin M} (h : mexp α β = mexp α' β') : α = α' ∧ β = β' := by
  constructor
  · funext i
    have := congrArg (fun e => e (yv i (α i))) h
    simp only [mexp_yv, ↓reduceIte] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    exact one_ne_zero this
  · funext j
    have := congrArg (fun e => e (zv (β j) j)) h
    simp only [mexp_zv, ↓reduceIte] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    exact one_ne_zero this

variable (M)

omit [NeZero n] in
lemma permExp_eq_sum (w : Equiv.Perm (Fin n)) :
    permExp w = ∑ i, Finsupp.single (i, w i) 1 := by
  classical
  rw [permExp, sqExp, supp, Finset.sum_image]
  intro i _ j _ h
  exact (Prod.mk.inj h).1

omit [NeZero n] in
/-- `φ(g_w) = Σ_α ∏_i y(i, α i) z(α i, w i)`. -/
lemma phi_permExp (w : Equiv.Perm (Fin n)) :
    D1.phi n M K (monomial (permExp w) (1 : K)) =
      ∑ α : Fin n → Fin M, monomial (mexp α (α ∘ w.symm)) 1 := by
  classical
  rw [permExp_eq_sum, ← prod_X_eq_monomial, map_prod]
  simp only [D1.phi, aeval_X]
  rw [Finset.prod_univ_sum (fun _ => (univ : Finset (Fin M))), Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib, prod_X_eq_monomial, prod_X_eq_monomial, monomial_mul_monomial, one_mul,
    mexp]
  congr 2
  rw [← Equiv.sum_comp w (fun j => Finsupp.single (zv ((α ∘ w.symm) j) j) 1)]
  simp

variable {M}

lemma coeff_phi_permExp (w : Equiv.Perm (Fin n)) (e : YZVar n M →₀ ℕ) :
    (D1.phi n M K (monomial (permExp w) (1 : K))).coeff e =
      if ∃ α β, e = mexp α β ∧ α = β ∘ w then 1 else 0 := by
  classical
  rw [phi_permExp, coeff_sum]
  simp only [coeff_monomial]
  split_ifs with h
  · obtain ⟨α, β, rfl, hα⟩ := h
    rw [Finset.sum_eq_single α]
    · rw [if_pos]
      rw [hα]
      congr 1
      funext j
      simp
    · intro α' _ hne
      rw [if_neg]
      intro h'
      exact hne (mexp_inj h').1
    · simp
  · apply Finset.sum_eq_zero
    intro α _
    rw [if_neg]
    rintro rfl
    exact h ⟨α, α ∘ w.symm, rfl, by funext i; simp⟩

variable (M)

/-- `f ↦ (coefficient of ∏_i y(i, α i) ∏_j z(β j, j) in φ(f))_{α, β}`. -/
noncomputable def toOp :
    MvPolynomial (Cell n) K →ₗ[K] Matrix (Fin n → Fin M) (Fin n → Fin M) K where
  toFun f := Matrix.of fun α β => (D1.phi n M K f).coeff (mexp α β)
  map_add' f g := by
    ext α β
    simp [map_add, AddMonoidAlgebra.coeff_add]
  map_smul' c f := by
    ext α β
    simp [map_smul, MvPolynomial.coeff_smul]

lemma toOp_permExp (w : Equiv.Perm (Fin n)) :
    toOp K M (monomial (permExp w) (1 : K)) = permOp K M w := by
  ext α β
  simp only [toOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, coeff_phi_permExp,
    permOp_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨α', β', h, hα'⟩
    obtain ⟨rfl, rfl⟩ := mexp_inj h
    exact hα'
  · intro h
    exact ⟨α, β, rfl, h⟩

variable {M}

omit [NeZero n] in
lemma toOp_eq_zero_of_mem {f : MvPolynomial (Cell n) K} (hf : f ∈ minorIdeal K n (M + 1)) :
    toOp K M f = 0 := by
  have : D1.phi n M K f = 0 := by
    have h := Ideal.mem_map_of_mem (D1.phi n M K) hf
    rw [phi_minorIdeal] at h
    exact (Submodule.mem_bot K).1 h
  ext α β
  simp [toOp, this]

/-- If `Σ x_w P_w = 0`, then `φ(Σ x_w g_w) = 0`. -/
lemma phi_sum_eq_zero {ι : Type*} [Fintype ι] (u : ι → Equiv.Perm (Fin n)) (x : ι → K)
    (h : ∑ i, x i • permOp K M (u i) = 0) :
    D1.phi n M K (∑ i, x i • monomial (permExp (u i)) (1 : K)) = 0 := by
  classical
  ext e
  simp only [map_sum, map_smul, coeff_sum, MvPolynomial.coeff_smul, coeff_phi_permExp,
    smul_eq_mul, AddMonoidAlgebra.coeff_zero]
  by_cases he : ∃ α β, e = mexp α β
  · obtain ⟨α, β, rfl⟩ := he
    have h' := congrArg (fun A => A α β) h
    simp only [Matrix.sum_apply, Matrix.smul_apply, permOp_apply, smul_eq_mul,
      Matrix.zero_apply] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h'
    congr 1
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨α', β', hm, hα'⟩
      obtain ⟨rfl, rfl⟩ := mexp_inj hm
      exact hα'
    · intro hα
      exact ⟨α, β, rfl, hα⟩
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg, mul_zero]
    rintro ⟨α, β, rfl, -⟩
    exact he ⟨α, β, rfl⟩

/-! ### `φ` has kernel `I_{M+1}` in each degree -/

omit [NeZero n] in
open Classical in
/-- A homogeneous polynomial killed by `φ : G ↦ Y Z` lies in `I_{M+1}`. -/
theorem mem_minorIdeal_of_phi_eq_zero {t : ℕ} {f : MvPolynomial (Cell n) K}
    (hf : f ∈ homogeneousSubmodule (Cell n) K t) (h0 : D1.phi n M K f = 0) :
    f ∈ minorIdeal K n (M + 1) := by
  classical
  set D := (monomialsDeg (Cell n) t).filter fun a : Cell n →₀ ℕ => IsDiagFace M a.support
  set V := homogeneousSubmodule (Cell n) K t
  set N := (Submodule.restrictScalars K (minorIdeal K n (M + 1))).comap V.subtype
  have : Module.Finite K V := finite_homogeneousSubmodule t
  -- `dim V/N = #D`
  have hdim : Module.finrank K (V ⧸ N) = D.card := by
    have h := hilbertFn_eq_stdCount (K := K) (lexCell n) (minors K n (M + 1))
      (minors_isHomogeneous _) t
    rw [stdCount_eq_card] at h
    have : ((monomialsDeg (Cell n) t).filter fun a =>
        monomial a (1 : K) ∉ initialIdeal (lexCell n) (Ideal.span (minors K n (M + 1)))) = D := by
      apply filter_congr
      intro a _
      rw [show Ideal.span (minors K n (M + 1)) = minorIdeal K n (M + 1) from rfl,
        monomial_mem_initialIdeal_lex_iff K (d1 K n M), not_not]
    rw [this] at h
    exact h
  -- the map `V/N → K[Y, Z]` induced by `φ`
  have hN : N ≤ LinearMap.ker ((D1.phi n M K).toLinearMap ∘ₗ V.subtype) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    have h := Ideal.mem_map_of_mem (D1.phi n M K) (show (x : MvPolynomial (Cell n) K) ∈
      minorIdeal K n (M + 1) by simpa [N] using hx)
    rw [phi_minorIdeal] at h
    exact (Submodule.mem_bot K).1 h
  set ψ := N.liftQ _ hN
  -- its range contains `#D` linearly independent vectors
  obtain ⟨B, hBV, hli⟩ := exists_linearIndependent_phi K M t
  have hmem : ∀ a, D1.phi n M K (B a) ∈ LinearMap.range ψ := fun a =>
    ⟨Submodule.Quotient.mk ⟨B a, hBV a⟩, by simp [ψ]⟩
  have hli' : LinearIndependent K fun a => (⟨D1.phi n M K (B a), hmem a⟩ : LinearMap.range ψ) :=
    LinearIndependent.of_comp (LinearMap.range ψ).subtype hli
  have hrange : D.card ≤ Module.finrank K (LinearMap.range ψ) := by
    have := hli'.fintype_card_le_finrank
    rwa [Fintype.card_coe] at this
  have hker : LinearMap.ker ψ = ⊥ := by
    have := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hdim] at this
    have hk : Module.finrank K (LinearMap.ker ψ) = 0 := by
      have := LinearMap.finrank_range_le ψ
      omega
    exact Submodule.finrank_eq_zero.1 hk
  have hx : Submodule.Quotient.mk (⟨f, hf⟩ : V) ∈ LinearMap.ker ψ := by
    rw [LinearMap.mem_ker]
    simpa [ψ] using h0
  rw [hker, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hx
  simpa [N] using hx

/-! ### Standard monomials of multidegree `(1^n; 1^n)` for the order `≻` -/

lemma permExp_std_iff {M : ℕ} (hM : 1 ≤ M) (hMn : M < n) (w : Equiv.Perm (Fin n)) :
    monomial (permExp w) (1 : K) ∉ initialIdeal (cyclicOrder n) (minorIdeal K n (M + 1)) ↔
      zeta w ≤ M := by
  rw [(minors_groebner_basis K hM hMn (cyclicOrder_isGammaCompatible (n := n))).1,
    monomial_mem_ballotIdeal_iff, not_not, support_permExp, zeta_le_iff]
  rfl

omit [NeZero n] in
lemma permExp_isHomogeneous (w : Equiv.Perm (Fin n)) :
    (monomial (permExp w) (1 : K)).IsHomogeneous n := by
  apply isHomogeneous_monomial
  rw [permExp, degree_sqExp, supp, card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),
    card_univ, Fintype.card_fin]

/-! ### Corollary C(a) -/

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- **Corollary C(a), independence.** For `M ≥ 1`, the operators `P_w` with `ζ(w) ≤ M` are linearly
independent. -/
theorem linearIndependent_permOp {M : ℕ} (hM : 1 ≤ M) :
    LinearIndependent K fun w : {w : Equiv.Perm (Fin n) // zeta w ≤ M} => permOp K M w.1 := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  rcases lt_or_ge M n with hMn | hnM
  · -- `M < n`: through `φ` and Theorem B
    have hphi := phi_sum_eq_zero K (fun i : {w : Equiv.Perm (Fin n) // zeta w ≤ M} => i.1) g hg
    have hfV : (∑ i : {w : Equiv.Perm (Fin n) // zeta w ≤ M}, g i • monomial (permExp i.1) (1 : K))
        ∈ homogeneousSubmodule (Cell n) K n :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        ((mem_homogeneousSubmodule _ _).2 (permExp_isHomogeneous K i.1))
    have hfI := mem_minorIdeal_of_phi_eq_zero K hfV hphi
    have hf0 : (∑ i : {w : Equiv.Perm (Fin n) // zeta w ≤ M},
        g i • monomial (permExp i.1) (1 : K)) = 0 := by
      refine eq_zero_of_mem_of_support_std (m := cyclicOrder n) hfI fun c hc => ?_
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 (support_sum hc)
      have hci : c = permExp i.1 := by
        have := support_smul hi
        rw [support_monomial, if_neg one_ne_zero, mem_singleton] at this
        exact this
      rw [hci]
      exact (permExp_std_iff K hM hMn i.1).2 i.2
    have := congrArg (fun p => p.coeff (permExp u.1)) hf0
    simp only [coeff_sum, MvPolynomial.coeff_smul, coeff_monomial, smul_eq_mul,
      AddMonoidAlgebra.coeff_zero, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_eq_single u] at this
    · simpa using this
    · intro i _ hiu
      rw [if_neg]
      intro h
      exact hiu (Subtype.ext (permExp_injective h))
    · simp
  · -- `M ≥ n`: evaluate on `e_β` with `β` injective
    have hβ : Function.Injective (Fin.castLE hnM : Fin n → Fin M) := Fin.castLE_injective hnM
    have := congrArg (fun A => A ((Fin.castLE hnM : Fin n → Fin M) ∘ u.1) (Fin.castLE hnM)) hg
    simp only [Matrix.sum_apply, Matrix.smul_apply, permOp_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Matrix.zero_apply] at this
    rw [Finset.sum_eq_single u] at this
    · simpa using this
    · intro i _ hiu
      rw [if_neg]
      intro h
      apply hiu
      apply Subtype.ext
      apply Equiv.ext
      intro k
      exact (hβ (congrFun h k)).symm
    · simp

/-- **Corollary C(a), spanning.** For `M ≥ 1`, the `P_w` with `ζ(w) ≤ M` span the same space as
all the `P_w`. -/
theorem span_permOp_zeta {M : ℕ} (hM : 1 ≤ M) :
    Submodule.span K (Set.range fun w : {w : Equiv.Perm (Fin n) // zeta w ≤ M} => permOp K M w.1) =
      Submodule.span K (Set.range (permOp K M)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨w, rfl⟩
    exact ⟨w.1, rfl⟩
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  rcases lt_or_ge M n with hMn | hnM
  · set I := minorIdeal K n (M + 1)
    have hI : I.IsHomogeneous (weightedHomogeneousSubmodule K (multiW n)) :=
      Ideal.homogeneous_span _ _ fun f hf =>
        let ⟨d, hd⟩ := minors_isWeightedHomogeneous K (M + 1) f hf
        ⟨d, (mem_weightedHomogeneousSubmodule K _ d f).2 hd⟩
    obtain ⟨r, hr, hrstd⟩ := exists_sub_mem_std (cyclicOrder n) I (monomial (permExp u) (1 : K))
    set r' := weightedHomogeneousComponent (multiW n) ((1, 1) : (Fin n → ℕ) × (Fin n → ℕ)) r
    have hu : weightedHomogeneousComponent (multiW n) ((1, 1) : (Fin n → ℕ) × (Fin n → ℕ))
        (monomial (permExp u) (1 : K)) = monomial (permExp u) 1 :=
      weightedHomogeneousComponent_eq_self
        (isWeightedHomogeneous_monomial _ _ _ ((weight_eq_one_iff _).2 ⟨u, rfl⟩))
    have hdiff : monomial (permExp u) (1 : K) - r' ∈ I := by
      have := weightedHomogeneousComponent_mem_of_mem K (multiW n) hI hr (1, 1)
      rwa [map_sub, hu] at this
    have heq : toOp K M (monomial (permExp u) (1 : K)) = toOp K M r' := by
      rw [← sub_eq_zero, ← map_sub]
      exact toOp_eq_zero_of_mem K hdiff
    rw [← toOp_permExp K M u, heq, r'.as_sum, map_sum]
    refine Submodule.sum_mem _ fun c hc => ?_
    have hc' := mem_support_iff.1 hc
    rw [coeff_weightedHomogeneousComponent] at hc'
    split_ifs at hc' with hw
    · obtain ⟨w, rfl⟩ := (weight_eq_one_iff _).1 hw
      have hstd := hrstd (permExp w) (mem_support_iff.2 hc')
      have hz := (permExp_std_iff K hM hMn w).1 hstd
      rw [show monomial (permExp w) (r'.coeff (permExp w)) =
          r'.coeff (permExp w) • monomial (permExp w) (1 : K) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, toOp_permExp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨w, hz⟩, rfl⟩)
    · exact absurd rfl hc'
  · exact Submodule.subset_span ⟨⟨u, (zeta_le_n u).trans hnM⟩, rfl⟩

/-! ### Conjugation by `P_c^d` and its trace -/

variable (M)

/-- The span `A_M` of the operators `P_w` on `(K^M)^{⊗n}`. -/
def permSpan : Submodule K (Matrix (Fin n → Fin M) (Fin n → Fin M) K) :=
  Submodule.span K (Set.range (permOp K M))

/-- Conjugation by `P_g`, `X ↦ P_g X P_g⁻¹`. -/
noncomputable def conjOp (g : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin M) (Fin n → Fin M) K →ₗ[K] Matrix (Fin n → Fin M) (Fin n → Fin M) K :=
  LinearMap.mulLeft K (permOp K M g) ∘ₗ LinearMap.mulRight K (permOp K M g⁻¹)

omit [NeZero n] in
lemma conjOp_permOp (g w : Equiv.Perm (Fin n)) :
    conjOp K M g (permOp K M w) = permOp K M (g⁻¹ * w * g) := by
  rw [conjOp, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    ← mul_assoc, permOp_conj]

lemma conjOp_mapsTo (g : Equiv.Perm (Fin n)) :
    ∀ x ∈ permSpan K M, conjOp K M g x ∈ permSpan K M := by
  have : permSpan K M ≤ (permSpan K M).comap (conjOp K M g) := by
    rw [permSpan, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, conjOp_permOp]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact fun x hx => this hx

/-- Conjugation by `P_c^d`, restricted to `A_M`. -/
noncomputable def conjPermSpan (d : ℕ) : permSpan (n := n) K M →ₗ[K] permSpan (n := n) K M :=
  (conjOp K M (cyc ^ d)).restrict (conjOp_mapsTo K M (cyc ^ d))

/-- **The character of rotation on `A_M`.** For `M ≥ 1`, the trace of `X ↦ P_c^d X P_c^{-d}` on the
span `A_M` of the `P_w` is the number of `w` with `ζ(w) ≤ M` and `rot^d(w) = w`. Combined with
the (not formalized) evaluation of this trace by Schur–Weyl duality and Springer's theorem, this is
Corollary C(b). -/
theorem trace_conjPermSpan {M : ℕ} (hM : 1 ≤ M) (d : ℕ) :
    LinearMap.trace K (permSpan (n := n) K M) (conjPermSpan (n := n) K M d) =
      ((univ.filter fun w : Equiv.Perm (Fin n) => zeta w ≤ M ∧ rot^[d] w = w).card : K) := by
  classical
  set ι := {w : Equiv.Perm (Fin n) // zeta w ≤ M}
  set v : ι → Matrix (Fin n → Fin M) (Fin n → Fin M) K := fun w => permOp K M w.1
  have hli : LinearIndependent K v := linearIndependent_permOp K hM
  set b : Module.Basis ι K (permSpan K M) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (span_permOp_zeta K hM))
  have hb : ∀ i, (b i : Matrix (Fin n → Fin M) (Fin n → Fin M) K) = permOp K M i.1 := by
    intro i
    simp only [b, Module.Basis.map_apply, Module.Basis.span_apply]
    rfl
  have hrotζ : ∀ w : Equiv.Perm (Fin n), zeta (rot^[d] w) = zeta w := by
    intro w
    induction d generalizing w with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply, ih, zeta_rot]
  set σ : ι → ι := fun i => ⟨rot^[d] i.1, (hrotζ i.1).le.trans i.2⟩
  have hσ : ∀ i, conjPermSpan K M d (b i) = b (σ i) := by
    intro i
    apply Subtype.ext
    simp only [conjPermSpan, LinearMap.restrict_apply, hb, conjOp_permOp, σ, rot_iterate_eq]
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, hσ, Module.Basis.repr_self,
    Finsupp.single_apply]
  rw [Finset.sum_boole]
  congr 1
  have : (univ.filter fun w : Equiv.Perm (Fin n) => zeta w ≤ M ∧ rot^[d] w = w) =
      ((univ.filter fun i : ι => σ i = i).map (Function.Embedding.subtype _)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hz, hr⟩
      exact ⟨⟨w, hz⟩, Subtype.ext hr, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.2, congrArg Subtype.val hi⟩
  rw [this, card_map]

end ZetaLis
