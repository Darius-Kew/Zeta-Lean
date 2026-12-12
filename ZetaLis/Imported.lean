import ZetaLis.Segments
import ZetaLis.Algebra.Orders

/-!
# Results imported from the literature (Sections 5.3 and 8)

The proof of Theorem 3 first used published results as black boxes. They are stated here as
propositions and passed to the theorems that use them as explicit hypotheses. Nothing here is an
`axiom`, and every one that the main theorems use is now proved (see below).

Each statement follows the cited source as closely as the Lean setting allows. Theorem numbers
refer to the arXiv versions of the sources.

* `ZetaLis.T1 n k` — **(T1) Purity**: Soll–Welker [SW, Corollary 7], the reduced complex
  `D*_{n,k}` is pure of dimension `k(n-k) - 1`. **Proved** in `ZetaLis.KStar.Main`
  (`ZetaLis.t1`), with the `k`-stars of Pilaud–Santos [PS] instead of the route of [SW]: a
  `k`-triangulation of the `2n`-gon has `k(2n-2k-1)` relevant edges [PS, Corollary 4.4], and a
  centrally symmetric one has exactly `k` diameters (`ZetaLis.KStar.card_diam`).
* `ZetaLis.T2 n k` — **(T2) Number of facets**: Hamaker–Williams [HW, Theorem 6]. [HW] attribute
  the count to Rubey–Stump [RS, Theorem 7.1], who prove [SW, Conjecture 13] by a bijection with
  symmetric fans of Dyck paths; [HW, Theorem 2] gives a bijection with plane partitions. The
  number of centrally symmetric `k`-triangulations of a `2(m+k)`-gon is
  `∏_{h=1}^{k} ∏_{i=1}^{m} ∏_{j=1}^{m} (h+i+j-1)/(h+i+j-2)`, which is MacMahon's product for the
  plane partitions in an `m × m × k` box. Only the upper bound `ZetaLis.T2le` is used; it is
  **proved** (`ZetaLis.t2le`, in `ZetaLis.T2.Little`). The proof reduces it to an ascent-preserving
  injection from reduced words of `w_0 ∈ B_N` to reduced words of `w_Gr ∈ S_{2N}`
  (`ZetaLis.KStar.HWLittle`, the content of [HW, Proposition 18, Lemma 19]), which is proved with
  a chain of `N` type-`B` Little bumps of our own (`ZetaLis.KStar.hwLittle`).
* `ZetaLis.D1 K n M` — **(D1) Diagonal Gröbner basis**: Bruns–Conca [BC, Theorem 5.3]; also
  Sturmfels [Stu1, Theorem 1] for the anti-diagonal convention. **Proved** in `ZetaLis.D1.Main`
  (`ZetaLis.d1`).
* `ZetaLis.D2 K n M` — **(D2) Dimension and degree**: Bruns–Conca [BC, Theorems 6.5 and 6.8],
  after Herzog–Trung [HT].
* `ZetaLis.DiagCount n M` — the combinatorial content of the proof of [BC, Theorem 6.5]: the
  diagonal complex `Δ^d_M` has `∏_{i=0}^{n-M-1} (n+i)! i! / ((M+i)! (n-M+i)!)` faces with
  `2nM - M²` cells ([BC, Proposition 6.4]: they are the families of non-intersecting lattice paths,
  counted by the Gessel–Viennot determinant). Together with (D1) it implies (D2)
  (`ZetaLis.D2_of_D1`). `DiagCount` is **proved** in `ZetaLis.DiagCount` (`ZetaLis.diagCount`), so
  Theorems 2 and 3 hold under (T1), (T2) and (D1) alone (`ZetaLis.theorem2_of_T1_T2_D1`,
  `ZetaLis.theorem3_of_T1_T2_D1`). With (D1) and (T1) proved, they hold under `T2le` alone
  (`ZetaLis.theorem2_of_T2`, `ZetaLis.theorem3_of_T2`). With `T2le` proved, they hold with no
  hypotheses: `ZetaLis.zeta_lis_equidistributed` and `ZetaLis.minors_groebner_basis`.

## Notes on the formulations

* (T1). [SW] split `D_{n,k} = D*_{n,k} ⋆ 2^{K_{n,k}}`, where `K_{n,k}` is the set of orbits of
  *short* segments, of cyclic length at most `k`, which lie in no `(k+1)`-crossing. Their
  Corollary 7 is about `D*_{n,k}`, and `T1` states exactly that. The form used in Section 9
  (purity of `D_{n,k}` itself, of dimension `2nk - k² - 1`) is `ZetaLis.DPure`, derived in
  `ZetaLis.dPure_of_T1`. (The printed definition of `Γ_{n,k}` in [SW, §2] reads
  `n - k ≤ |j - i| ≤ k`; this is a misprint for `|j - i| ≤ k` or `|j - i| ≥ n - k`, i.e. cyclic
  length at most `k`, as the surrounding text and the dimension count show.)
* (T2). [HW] count `k`-triangulations as maximal sets of *diagonals*; our segments also include
  the sides of the polygon. Sides cross nothing, so every maximal set contains all of them, and the
  two counts agree. Stating the product formula directly means MacMahon's formula is not needed.
* (D1). [BC] call a term order *diagonal* if the initial monomial of every minor is its main
  diagonal (`ZetaLis.IsDiagonalOrder`), and prove that for every such order the `t`-minors form a
  Gröbner basis of `I_t`. (D1) is used for Theorem 2 (Section 10), not for Theorem 3.
* (D2). [BC, Theorem 6.8] gives the Hilbert series of `S/I_t` as `P(z)/(1-z)^d` with
  `d = (2n+1-t)(t-1)` the Krull dimension, and [BC, Theorem 6.5] shows that `P(1)`, the
  multiplicity, is `∏_{i=0}^{n-t} binom(n+i, t-1) / binom(t+i-1, t-1)`. For `t = M + 1` this is
  `d = 2nM - M²` and `ZetaLis.degreeFormula n M`. It follows that the Hilbert function satisfies
  `H(t)/t^{d-1} → P(1)/(d-1)!`, and this limit is the form that Section 9 uses and that `D2`
  states. The other parts of (D2) (that `S/I` is a domain, and that its Hilbert function does not
  depend on `K`) are not used by Theorem 3.
-/

namespace ZetaLis

open Filter Topology Finset

variable {n : ℕ}

/-- `U` is invariant under the half-turn `ρ`. -/
def IsRhoInvariant [NeZero n] (U : Finset (Seg n)) : Prop := ∀ s ∈ U, rhoSeg s ∈ U

/-- `U` is a *centrally symmetric `k`-triangulation* of the `2n`-gon ([HW, Definition 5],
Section 8): it is `ρ`-invariant and it is a maximal set of segments containing no
`(k+1)`-crossing. -/
def IsCSTriangulation [NeZero n] (k : ℕ) (U : Finset (Seg n)) : Prop :=
  IsRhoInvariant U ∧ NoCrossing k U ∧ ∀ s ∉ U, ¬ NoCrossing k (insert s U)

/-- A segment is *short* (for `k`) if its cyclic length is at most `k`: it is `{a, b}` with the
clockwise arc from `a` to `b` of length at most `k`. These are the segments of `Γ_{2n,k}` in
[SW]. -/
def IsShort (k : ℕ) (s : Seg n) : Prop := ∃ a b, s.1 = s(a, b) ∧ (b - a).val ≤ k

/-- The faces of the reduced complex `D*_{n,k}` of [SW, §3]: faces of `D_{n,k}` all of whose
orbits consist of segments that are not short. -/
def IsDStarFace [NeZero n] (k : ℕ) (O : Finset (SegOrbit n)) : Prop :=
  (∀ o ∈ O, ∀ s ∈ o.1, ¬ IsShort k s) ∧ IsDFace k O

variable (n) in
/-- **(T1) Purity** [SW, Corollary 7]. For `1 ≤ k ≤ n - 1`, the complex `D*_{n,k}` is pure of
dimension `k(n-k) - 1`: every face has at most `k(n-k)` vertices, and every face is contained in
a face with exactly `k(n-k)` vertices. -/
def T1 [NeZero n] (k : ℕ) : Prop :=
  (∀ O : Finset (SegOrbit n), IsDStarFace k O → O.card ≤ k * (n - k)) ∧
    ∀ O : Finset (SegOrbit n), IsDStarFace k O →
      ∃ O' : Finset (SegOrbit n), O ⊆ O' ∧ IsDStarFace k O' ∧ O'.card = k * (n - k)

variable (n) in
/-- Purity of `D_{n,k}` itself, of dimension `2nk - k² - 1` (Section 8): every face has at most
`2nk - k²` vertices, and every face is contained in a face with exactly `2nk - k²` vertices.
This is (T1) together with the join decomposition `D_{n,k} = D*_{n,k} ⋆ 2^{K_{n,k}}`
(`ZetaLis.dPure_of_T1` in `ZetaLis.Triangulations`). -/
def DPure [NeZero n] (k : ℕ) : Prop :=
  (∀ O : Finset (SegOrbit n), IsDFace k O → O.card ≤ dimD n k) ∧
    ∀ O : Finset (SegOrbit n), IsDFace k O →
      ∃ O' : Finset (SegOrbit n), O ⊆ O' ∧ IsDFace k O' ∧ O'.card = dimD n k

variable (n) in
/-- **(T2) Number of facets** [HW, Theorem 6], [RS, Theorem 7.1]. For `1 ≤ k ≤ n - 1`, the
number of centrally symmetric `k`-triangulations of the `2n`-gon is
`∏_{h=1}^{k} ∏_{i=1}^{n-k} ∏_{j=1}^{n-k} (h+i+j-1)/(h+i+j-2)`, written here with indices starting
at `0`. -/
def T2 [NeZero n] (k : ℕ) : Prop :=
  (Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} : ℚ) =
    ∏ h ∈ range k, ∏ i ∈ range (n - k), ∏ j ∈ range (n - k),
      ((h + i + j + 2 : ℚ) / (h + i + j + 1))

variable (n) in
/-- The upper-bound half of (T2): at most `∏ (h+i+j-1)/(h+i+j-2)` centrally symmetric
`k`-triangulations. This is the only part of (T2) that the proof of Theorem 3 uses (Section 9,
step 5); the lower bound then follows from Theorem 3. -/
def T2le [NeZero n] (k : ℕ) : Prop :=
  (Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} : ℚ) ≤
    ∏ h ∈ range k, ∏ i ∈ range (n - k), ∏ j ∈ range (n - k),
      ((h + i + j + 2 : ℚ) / (h + i + j + 1))

lemma T2.le [NeZero n] {k : ℕ} (h : T2 n k) : T2le n k := le_of_eq h

/-- The cells `(P_j, Q_j)` of the main diagonal of the minor `det G[P, Q]`. -/
def mainDiagonal (P Q : Finset (Fin n)) (h : P.card = Q.card) : Finset (Cell n) :=
  univ.image fun j : Fin P.card => (P.orderEmbOfFin rfl j, Q.orderEmbOfFin h.symm j)

/-- A *diagonal term order* [BC, §5]: the leading monomial of every minor is its main
diagonal. -/
def IsDiagonalOrder (K : Type*) [Field K] (m : MonomialOrder (Cell n)) : Prop :=
  ∀ (P Q : Finset (Fin n)) (h : P.card = Q.card),
    m.degree (minor K n P Q h) = sqExp (mainDiagonal P Q h)

/-- **(D1) Diagonal Gröbner basis** [BC, Theorem 5.3], [Stu1, Theorem 1]. For every diagonal term
order, the `(M+1)`-minors form a Gröbner basis of `I_{M+1}`. Used for Theorem 2 (Section 10), not
for Theorem 3. -/
def D1 (K : Type*) [Field K] (n M : ℕ) : Prop :=
  ∀ m : MonomialOrder.{0, 0} (Cell n), IsDiagonalOrder K m →
    IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1))

/-- **(D2) Dimension and degree** [BC, Theorems 6.5 and 6.8], [HT]. For `1 ≤ M ≤ n - 1`,
`S/I_{M+1}` has dimension `D = 2nM - M²` and multiplicity `e = ∏_{i=0}^{n-M-1} (n+i)! i! /
((M+i)! (n-M+i)!)`, in the form `H_{S/I}(t) / t^{D-1} → e / (D-1)!` (see the module docstring). -/
def D2 (K : Type*) [Field K] (n M : ℕ) : Prop :=
  Tendsto (fun t : ℕ => (hilbertFn K (minorIdeal K n (M + 1)) t : ℝ) / (t : ℝ) ^ (dimD n M - 1))
    atTop (𝓝 ((degreeFormula n M : ℝ) / (dimD n M - 1).factorial))

variable (n) in
/-- **The facet count of the diagonal complex** [BC, Proposition 6.4 and the proof of
Theorem 6.5], [HT]. For `1 ≤ M ≤ n - 1`, the number of sets of cells with no diagonal family of
size `M + 1` and with `2nM - M²` cells is `∏_{i=0}^{n-M-1} (n+i)! i! / ((M+i)! (n-M+i)!)`.
[BC] identify these sets with the families of `M` non-intersecting lattice paths and count them
with the Gessel–Viennot determinant. This is a purely combinatorial statement; with (D1) it gives
(D2) (`ZetaLis.D2_of_D1`). It is proved for `M ≤ n` as `ZetaLis.diagCount`. -/
def DiagCount (M : ℕ) : Prop :=
  (Nat.card {F : Finset (Cell n) // IsDiagFace M F ∧ F.card = dimD n M} : ℚ) = degreeFormula n M

end ZetaLis
