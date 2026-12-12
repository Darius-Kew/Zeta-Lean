import ZetaLis.Algebra.InitialIdeal
import ZetaLis.D1.Param
import ZetaLis.D1.Array

/-!
# The lower bound for the Hilbert function (towards (D1))

For a monomial `x^a` of degree `t` whose support contains no diagonal family of size `M + 1`,
RSK applied to its two-line array gives tableaux `(P, Q)` with rows of length at most `M`. The
product of the minors `det G[Q_k, P_k]` over the rows `k` (`ZetaLis.D1.bitab`) has image under
`φ` with leading exponent recording the column contents of `P` and `Q`
(`ZetaLis.D1.degree_phi_bitab`). These leading exponents are distinct, so the images are linearly
independent, and since `φ` kills `I_{M+1}` the bitableaux are linearly independent modulo
`I_{M+1}`.

* `ZetaLis.D1.card_diagFree_le_hilbertFn`: `#{x^a of degree t with no diagonal (M+1)-family in
  its support} ≤ dim_K (S/I_{M+1})_t`.
-/

namespace ZetaLis.D1

open MvPolynomial Finset RSK

open scoped MonomialOrder

variable {K : Type*} [Field K] {n M : ℕ}

/-! ### Homogeneity of minors -/

lemma gminor_isHomogeneous {k : ℕ} (I J : Fin k → Fin n) :
    (gminor K I J).IsHomogeneous k := by
  unfold gminor
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro τ _
  have hprod : (∏ i, (Matrix.of fun r s => (X (I r, J s) : MvPolynomial (Cell n) K)) (τ i) i
      ).IsHomogeneous k := by
    have := IsHomogeneous.prod (s := univ)
      (φ := fun i => (Matrix.of fun r s => (X (I r, J s) : MvPolynomial (Cell n) K)) (τ i) i)
      (n := fun _ => 1) (fun i _ => by
        simp only [Matrix.of_apply]
        exact isHomogeneous_X K _)
    simpa using this
  rw [Units.smul_def]
  exact (mem_homogeneousSubmodule _ _).1
    (zsmul_mem ((mem_homogeneousSubmodule _ _).2 hprod) _)

/-! ### The minor on two lists -/

variable (K) in
/-- The minor `det G[p, q]` with rows the entries of `p` and columns the entries of `q`, if the
lists have the same length and entries `< n` (and `1` otherwise). -/
noncomputable def lminor (p q : List ℕ) : MvPolynomial (Cell n) K :=
  if h : p.length = q.length ∧ (∀ z ∈ p, z < n) ∧ (∀ z ∈ q, z < n) then
    gminor K (fun c : Fin p.length => (⟨p[c], h.2.1 _ (List.getElem_mem _)⟩ : Fin n))
      (fun c : Fin p.length => (⟨q[c.val]'(h.1 ▸ c.2), h.2.2 _ (List.getElem_mem _)⟩ : Fin n))
  else 1

/-- Values of `Ez` at the diagonal colouring. -/
lemma Ez_castLE_zv {k : ℕ} (hk : k ≤ M) (J : Fin k → Fin n) (l : Fin M) (q : Fin n) :
    Ez J (Fin.castLE hk) (zv l q) =
      if h : l.val < k then (if J ⟨l.val, h⟩ = q then 1 else 0) else 0 := by
  classical
  rw [Ez_zv, card_filter]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single ⟨l.val, h1⟩]
    · simp [h2]
    · intro i _ hi
      have : Fin.castLE hk i ≠ l := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : ¬ (Fin.castLE hk i = l ∧ J i = q) := by
      rintro ⟨h3, h4⟩
      have : i = ⟨l.val, h1⟩ := Fin.ext (by simpa using congrArg Fin.val h3)
      subst this
      exact h2 h4
    simp [this]
  · apply Finset.sum_eq_zero
    intro i _
    have : Fin.castLE hk i ≠ l := fun h => h1 (by rw [← h]; exact i.isLt)
    simp [this]

/-- Values of `Ey` at the diagonal colouring. -/
lemma Ey_castLE_yv {k : ℕ} (hk : k ≤ M) (I : Fin k → Fin n) (p : Fin n) (l : Fin M) :
    Ey I (Fin.castLE hk) 1 (yv p l) =
      if h : l.val < k then (if I ⟨l.val, h⟩ = p then 1 else 0) else 0 := by
  classical
  rw [Ey_yv, card_filter]
  simp only [Equiv.Perm.coe_one, id_eq]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single ⟨l.val, h1⟩]
    · simp [h2]
    · intro i _ hi
      have : Fin.castLE hk i ≠ l := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : ¬ (I i = p ∧ Fin.castLE hk i = l) := by
      rintro ⟨h3, h4⟩
      have : i = ⟨l.val, h1⟩ := Fin.ext (by simpa using congrArg Fin.val h4)
      subst this
      exact h2 h3
    simp [this]
  · apply Finset.sum_eq_zero
    intro i _
    have : Fin.castLE hk i ≠ l := fun h => h1 (by rw [← h]; exact i.isLt)
    simp [this]

lemma strictMono_of_inc {p : List ℕ} (hp : Inc p) {n : ℕ} (hpn : ∀ z ∈ p, z < n) :
    StrictMono (fun c : Fin p.length => (⟨p[c], hpn _ (List.getElem_mem _)⟩ : Fin n)) := by
  intro c c' h
  simp only [Fin.mk_lt_mk]
  exact inc_lt hp c.isLt c'.isLt h

/-- **Leading term of `φ` of a row minor.** -/
lemma degree_phi_lminor {p q : List ℕ} (hlen : p.length = q.length) (hp : Inc p) (hq : Inc q)
    (hpn : ∀ z ∈ p, z < n) (hqn : ∀ z ∈ q, z < n) (hM : p.length ≤ M) :
    phi n M K (lminor K p q) ≠ 0 ∧
      (∀ l q', ordYZ.degree (phi n M K (lminor K p q)) (zv l q') =
        if q[l.val]? = some q'.val then 1 else 0) ∧
      (∀ p' l, ordYZ.degree (phi n M K (lminor K p q)) (yv p' l) =
        if p[l.val]? = some p'.val then 1 else 0) ∧
      (lminor (n := n) K p q).IsHomogeneous q.length := by
  have h : p.length = q.length ∧ (∀ z ∈ p, z < n) ∧ (∀ z ∈ q, z < n) := ⟨hlen, hpn, hqn⟩
  have hJ : StrictMono (fun c : Fin p.length =>
      (⟨q[c.val]'(h.1 ▸ c.2), h.2.2 _ (List.getElem_mem _)⟩ : Fin n)) := by
    intro c c' hcc
    simp only [Fin.mk_lt_mk]
    exact inc_lt hq _ _ hcc
  obtain ⟨hne, hdeg⟩ := degree_phi_gminor (K := K) hM (strictMono_of_inc hp hpn) hJ
  unfold lminor
  rw [dif_pos h]
  refine ⟨hne, fun l q' => ?_, fun p' l => ?_, ?_⟩
  · rw [hdeg, Estar, Finsupp.add_apply, Ey_zv, add_zero, Ez_castLE_zv]
    by_cases h1 : l.val < p.length
    · have e : q[l.val]? = some (q[l.val]'(by omega)) := List.getElem?_eq_getElem _
      rw [dif_pos h1, e]
      simp only [Option.some.injEq, Fin.ext_iff]
    · have e : q[l.val]? = none := List.getElem?_eq_none (by omega)
      rw [dif_neg h1, e]
      simp
  · rw [hdeg, Estar, Finsupp.add_apply, Ez_yv, zero_add, Ey_castLE_yv]
    by_cases h1 : l.val < p.length
    · have e : p[l.val]? = some (p[l.val]'h1) := List.getElem?_eq_getElem _
      rw [dif_pos h1, e]
      simp only [Option.some.injEq, Fin.ext_iff, Fin.getElem_fin]
    · have e : p[l.val]? = none := List.getElem?_eq_none (by omega)
      rw [dif_neg h1, e]
      simp
  · rw [← hlen]
    exact gminor_isHomogeneous _ _

/-! ### Bitableaux -/

/-- Rows of a tableau for the bitableau: strictly increasing, of length `≤ M`, with entries
`< n`. -/
def GoodRows (n M : ℕ) (T : List (List ℕ)) : Prop :=
  ∀ r ∈ T, Inc r ∧ r.length ≤ M ∧ ∀ z ∈ r, z < n

variable (K) in
/-- The bitableau `∏_k det G[Q_k, P_k]`. -/
noncomputable def bitab (Q P : List (List ℕ)) : MvPolynomial (Cell n) K :=
  (List.zipWith (lminor K) Q P).prod

/-- **Leading term of `φ` of a bitableau**: it records the column contents of `P` (in the `z`
variables) and of `Q` (in the `y` variables). -/
theorem degree_phi_bitab {Q P : List (List ℕ)} (hsh : Q.map List.length = P.map List.length)
    (hQ : GoodRows n M Q) (hP : GoodRows n M P) :
    phi n M K (bitab K Q P) ≠ 0 ∧
      (∀ l q', ordYZ.degree (phi n M K (bitab K Q P)) (zv l q') =
        P.countP fun r => decide (r[l.val]? = some q'.val)) ∧
      (∀ p' l, ordYZ.degree (phi n M K (bitab K Q P)) (yv p' l) =
        Q.countP fun r => decide (r[l.val]? = some p'.val)) ∧
      (bitab (n := n) K Q P).IsHomogeneous (P.map List.length).sum := by
  induction Q generalizing P with
  | nil =>
    cases P with
    | nil =>
      simp only [bitab, List.zipWith_nil_left, List.prod_nil, map_one, ne_eq, one_ne_zero,
        not_false_eq_true, MonomialOrder.degree_one, Finsupp.coe_zero, Pi.zero_apply,
        List.countP_nil, implies_true, List.map_nil, List.sum_nil, true_and]
      exact isHomogeneous_one _ _
    | cons r rs => simp at hsh
  | cons q qs ih =>
    cases P with
    | nil => simp at hsh
    | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at hsh
      have hq := hQ q (List.mem_cons_self ..)
      have hp := hP p (List.mem_cons_self ..)
      obtain ⟨hne1, hz1, hy1, hh1⟩ := degree_phi_lminor (K := K) (M := M) hsh.1 hq.1 hp.1
        hq.2.2 hp.2.2 hq.2.1
      obtain ⟨hne2, hz2, hy2, hh2⟩ := ih (P := ps) hsh.2
        (fun r hr => hQ r (List.mem_cons_of_mem _ hr))
        (fun r hr => hP r (List.mem_cons_of_mem _ hr))
      have hb : bitab (n := n) K (q :: qs) (p :: ps) =
          lminor (n := n) K q p * bitab (n := n) K qs ps := by
        simp [bitab]
      rw [hb, map_mul]
      refine ⟨mul_ne_zero hne1 hne2, fun l q' => ?_, fun p' l => ?_, ?_⟩
      · rw [MonomialOrder.degree_mul hne1 hne2, Finsupp.add_apply, hz1, hz2, List.countP_cons,
          add_comm]
        simp
      · rw [MonomialOrder.degree_mul hne1 hne2, Finsupp.add_apply, hy1, hy2, List.countP_cons,
          add_comm]
        simp
      · simp only [List.map_cons, List.sum_cons]
        exact hh1.mul hh2

/-! ### Linear independence -/

lemma linearIndependent_of_degree {τ ι : Type*} [Fintype ι] (m : MonomialOrder τ)
    (f : ι → MvPolynomial τ K) (hf : ∀ i, f i ≠ 0)
    (hinj : Function.Injective fun i => m.degree (f i)) : LinearIndependent K f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  set S := univ.filter fun i => g i ≠ 0
  have hS : S.Nonempty := let ⟨i, hi⟩ := hne; ⟨i, by simp [S, hi]⟩
  obtain ⟨i₀, hi₀, hmax⟩ := S.exists_max_image (fun i => m.toSyn (m.degree (f i))) hS
  have hcoeff := congrArg (fun p => p.coeff (m.degree (f i₀))) hg
  simp only [coeff_sum, coeff_smul, AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀] at hcoeff
  · have hg0 : g i₀ ≠ 0 := by simpa [S] using hi₀
    have hlc : (f i₀).coeff (m.degree (f i₀)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 (hf i₀)
    exact smul_ne_zero hg0 hlc hcoeff
  · intro i _ hii
    by_cases hgi : g i = 0
    · simp [hgi]
    · have hle := hmax i (by simp [S, hgi])
      have hlt : m.toSyn (m.degree (f i)) < m.toSyn (m.degree (f i₀)) :=
        lt_of_le_of_ne hle fun h => hii (hinj (m.toSyn.injective h))
      rw [m.coeff_eq_zero_of_lt hlt, smul_zero]
  · simp

/-! ### The lower bound -/

lemma goodRows_rsk_arr {a : Cell n →₀ ℕ} (ha : IsDiagFace M a.support) :
    GoodRows n M (rsk (arr a)).1 ∧ GoodRows n M (rsk (arr a)).2 := by
  have hP : ∀ r ∈ (rsk (arr a)).1, r.length ≤ M :=
    length_le_of_lis (length_le_of_isDiagFace ha)
  have hPn := lt_of_mem_rsk_fst (n := n) (w := arr a) fun p hp => (lt_of_mem_arr hp).2
  have hQn := lt_of_mem_rsk_snd (n := n) (w := arr a) fun p hp => (lt_of_mem_arr hp).1
  have hvP := valid_rsk_fst (arr a)
  have hvQ := valid_rsk_snd (pairwise_arr a)
  refine ⟨fun r hr => ⟨(hvP.1 r hr).2, hP r hr, hPn r hr⟩,
    fun r hr => ⟨(hvQ.1 r hr).2, ?_, hQn r hr⟩⟩
  have : r.length ∈ (rsk (arr a)).1.map List.length := by
    rw [shape_rsk]
    exact List.mem_map_of_mem hr
  obtain ⟨r', hr', he⟩ := List.mem_map.1 this
  rw [← he]
  exact hP r' hr'

lemma countP_eq_zero_of_goodRows {T : List (List ℕ)} (hT : GoodRows n M T) {l q : ℕ}
    (h : M ≤ l ∨ n ≤ q) : T.countP (fun r => decide (r[l]? = some q)) = 0 := by
  rw [List.countP_eq_zero]
  intro r hr
  simp only [decide_eq_true_eq]
  intro hrl
  have hlt : l < r.length := by
    by_contra h'
    rw [List.getElem?_eq_none (by omega)] at hrl
    simp at hrl
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hrl
  have h1 := (hT r hr).2.1
  have h2 := (hT r hr).2.2 _ (List.getElem_mem hlt)
  omega

lemma finite_homogeneousSubmodule (t : ℕ) :
    Module.Finite K (homogeneousSubmodule (Cell n) K t) := by
  classical
  have h : homogeneousSubmodule (Cell n) K t ≤
      restrictSupport K ((monomialsDeg (Cell n) t : Finset _) : Set (Cell n →₀ ℕ)) := by
    intro x hx
    rw [mem_restrictSupport_iff]
    intro c hc
    rw [mem_homogeneousSubmodule] at hx
    have := hx (mem_support_iff.1 (Finset.mem_coe.1 hc))
    rw [Finset.mem_coe, mem_monomialsDeg, Finsupp.degree_eq_weight_one]
    exact this
  have : Module.Finite K (restrictSupport K
      ((monomialsDeg (Cell n) t : Finset _) : Set (Cell n →₀ ℕ))) :=
    Module.Finite.of_basis (basisRestrictSupport K _)
  exact Submodule.finiteDimensional_of_le h

variable (K M) in
open Classical in
/-- For every monomial of degree `t` whose support is a face of the diagonal complex `Δ^d_M`
there is a homogeneous polynomial of degree `t` (a product of minors, `ZetaLis.D1.bitab`) such
that the images of these polynomials under `φ` are linearly independent. -/
theorem exists_linearIndependent_phi (t : ℕ) :
    ∃ B : ((monomialsDeg (Cell n) t).filter fun a : Cell n →₀ ℕ => IsDiagFace M a.support) →
        MvPolynomial (Cell n) K,
      (∀ a, B a ∈ homogeneousSubmodule (Cell n) K t) ∧
        LinearIndependent K fun a => phi n M K (B a) := by
  classical
  set D := (monomialsDeg (Cell n) t).filter fun a : Cell n →₀ ℕ => IsDiagFace M a.support
  set V := homogeneousSubmodule (Cell n) K t
  have hfacts : ∀ a : D, GoodRows n M (rsk (arr a.1)).1 ∧ GoodRows n M (rsk (arr a.1)).2 :=
    fun a => goodRows_rsk_arr (mem_filter.1 a.2).2
  have hsh : ∀ a : Cell n →₀ ℕ, (rsk (arr a)).2.map List.length =
      (rsk (arr a)).1.map List.length := fun a => (shape_rsk _).symm
  set B : D → MvPolynomial (Cell n) K := fun a => bitab K (rsk (arr a.1)).2 (rsk (arr a.1)).1
  have hdeg := fun a : D => degree_phi_bitab (K := K) (hsh a.1) (hfacts a).2 (hfacts a).1
  have hBV : ∀ a : D, B a ∈ V := by
    intro a
    have h := (hdeg a).2.2.2
    rw [sum_length_rsk, length_arr, (mem_monomialsDeg.1 (mem_filter.1 a.2).1)] at h
    exact (mem_homogeneousSubmodule _ _).2 h
  -- the images of the bitableaux under `φ` are linearly independent
  have hinj : Function.Injective fun a : D => ordYZ.degree (phi n M K (B a)) := by
    intro a a' h
    simp only at h
    have hz : ∀ l q : ℕ, (rsk (arr a.1)).1.countP (fun r => decide (r[l]? = some q)) =
        (rsk (arr a'.1)).1.countP (fun r => decide (r[l]? = some q)) := by
      intro l q
      by_cases hlq : l < M ∧ q < n
      · have h1 := (hdeg a).2.1 ⟨l, hlq.1⟩ ⟨q, hlq.2⟩
        have h2 := (hdeg a').2.1 ⟨l, hlq.1⟩ ⟨q, hlq.2⟩
        simp only at h1 h2
        rw [← h1, ← h2, h]
      · rw [countP_eq_zero_of_goodRows (hfacts a).1 (by omega),
          countP_eq_zero_of_goodRows (hfacts a').1 (by omega)]
    have hy : ∀ l p : ℕ, (rsk (arr a.1)).2.countP (fun r => decide (r[l]? = some p)) =
        (rsk (arr a'.1)).2.countP (fun r => decide (r[l]? = some p)) := by
      intro l p
      by_cases hlp : l < M ∧ p < n
      · have h1 := (hdeg a).2.2.1 ⟨p, hlp.2⟩ ⟨l, hlp.1⟩
        have h2 := (hdeg a').2.2.1 ⟨p, hlp.2⟩ ⟨l, hlp.1⟩
        simp only at h1 h2
        rw [← h1, ← h2, h]
      · rw [countP_eq_zero_of_goodRows (hfacts a).2 (by omega),
          countP_eq_zero_of_goodRows (hfacts a').2 (by omega)]
    have hP := eq_of_countP (valid_rsk_fst _) (valid_rsk_fst _) hz
    have hQ := eq_of_countP (valid_rsk_snd (pairwise_arr _)) (valid_rsk_snd (pairwise_arr _)) hy
    have := rsk_injective (pairwise_arr a.1) (pairwise_arr a'.1) (Prod.ext hP hQ)
    exact Subtype.ext (arr_injective this)
  exact ⟨B, hBV, linearIndependent_of_degree (K := K) ordYZ (fun a : D => phi n M K (B a))
    (fun a => (hdeg a).1) hinj⟩

variable (K M) in
open Classical in
/-- **The lower bound.** The number of monomials of degree `t` whose support is a face of the
diagonal complex `Δ^d_M` is at most `dim_K (S/I_{M+1})_t`. -/
theorem card_diagFree_le_hilbertFn (t : ℕ) :
    ((monomialsDeg (Cell n) t).filter fun a : Cell n →₀ ℕ => IsDiagFace M a.support).card ≤
      hilbertFn K (minorIdeal K n (M + 1)) t := by
  classical
  set D := (monomialsDeg (Cell n) t).filter fun a : Cell n →₀ ℕ => IsDiagFace M a.support
  set V := homogeneousSubmodule (Cell n) K t
  set N := (Submodule.restrictScalars K (minorIdeal K n (M + 1))).comap V.subtype
  have : Module.Finite K V := finite_homogeneousSubmodule t
  obtain ⟨B, hBV, hli⟩ := exists_linearIndependent_phi K M t
  set v : D → V ⧸ N := fun a => Submodule.Quotient.mk ⟨B a, hBV a⟩
  have hker : minorIdeal K n (M + 1) ≤ RingHom.ker (phi n M K) :=
    (Ideal.map_eq_bot_iff_le_ker _).1 (phi_minorIdeal K)
  have hv : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : (∑ a, g a • (⟨B a, hBV a⟩ : V)) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
      exact hg
    have hI : (∑ a, g a • B a) ∈ minorIdeal K n (M + 1) := by
      simpa [N] using hmem
    have h0 : ∑ a, g a • phi n M K (B a) = 0 := by
      have := hker hI
      rw [RingHom.mem_ker, map_sum] at this
      simpa [map_smul] using this
    exact (Fintype.linearIndependent_iff.1 hli) g h0
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  exact this

end ZetaLis.D1
