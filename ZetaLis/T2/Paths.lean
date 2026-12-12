import ZetaLis.DiagCount

/-!
# Arrays in an `N × N × k` box as non-intersecting paths (towards (T2), step (D))

An array `τ(u, v)` (`u, v < N`) with values `< n = N + k`, strictly decreasing down the columns
and weakly increasing along the rows, is a plane partition `τ(u, v) + u + 1 - N` in an
`N × N × k` box. Its level curves give `k` non-intersecting lattice paths from the sources `(r, 0)`
to the sinks `(n - 1, n - 1 - r)` of `ZetaLis.DiagCount`. Path `r` goes up to level `k - 1`,
follows the curve `{τ(u, v) + u + r + 1 < n}` through `2N` levels, then goes right. So there are at
most `degreeFormula n k` such arrays (`card_le_of_isArr`).
-/

namespace ZetaLis.KStar

open Finset LGV

/-! ### Monotone functions and counts -/

lemma mono_of_succ {m : ℕ} {f : ℕ → ℕ} (h : ∀ i, i + 1 < m → f i ≤ f (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : f i ≤ f j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · exact (ih (by omega) (by omega)).trans (h j hj)
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

lemma anti_of_succ {m : ℕ} {f : ℕ → ℕ} (h : ∀ i, i + 1 < m → f (i + 1) + 1 ≤ f i) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : f j + (j - i) ≤ f i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · have := ih (by omega) (by omega)
      have := h j hj
      omega
    · obtain rfl : i = j + 1 := by omega
      simp

/-- Two weakly increasing sequences with the same number of terms below every bound agree. -/
lemma eq_of_count {m : ℕ} {f g : ℕ → ℕ} (hf : ∀ i, i + 1 < m → f i ≤ f (i + 1))
    (hg : ∀ i, i + 1 < m → g i ≤ g (i + 1))
    (h : ∀ c, ((range m).filter fun i => f i < c).card = ((range m).filter fun i => g i < c).card)
    {i : ℕ} (hi : i < m) : f i = g i := by
  have key : ∀ (f g : ℕ → ℕ), (∀ i, i + 1 < m → f i ≤ f (i + 1)) →
      (∀ i, i + 1 < m → g i ≤ g (i + 1)) →
      (∀ c, ((range m).filter fun i => f i < c).card =
        ((range m).filter fun i => g i < c).card) →
      ∀ i, i < m → ¬ f i < g i := by
    intro f g hf hg h i hi hlt
    have h1 : range (i + 1) ⊆ (range m).filter fun j => f j < f i + 1 := by
      intro j hj
      rw [mem_range] at hj
      rw [mem_filter, mem_range]
      exact ⟨by omega, Nat.lt_succ_of_le (mono_of_succ hf (by omega) hi)⟩
    have h2 : ((range m).filter fun j => g j < f i + 1) ⊆ range i := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [mem_range]
      by_contra hji
      have := mono_of_succ hg (not_lt.1 hji) hj.1
      omega
    have c1 := card_le_card h1
    have c2 := card_le_card h2
    rw [card_range] at c1 c2
    have := h (f i + 1)
    omega
  rcases lt_trichotomy (f i) (g i) with h1 | h1 | h1
  · exact absurd h1 (key f g hf hg h i hi)
  · exact h1
  · exact absurd h1 (key g f hg hf (fun c => (h c).symm) i hi)

/-! ### Arrays -/

/-- An array `τ(u, v)`, `u, v < N`, with values `< n`, strictly decreasing down the columns and
weakly increasing along the rows. -/
structure IsArr (n N : ℕ) (τ : ℕ → ℕ → ℕ) : Prop where
  col : ∀ u v, u + 1 < N → v < N → τ (u + 1) v < τ u v
  row : ∀ u v, u < N → v + 1 < N → τ u v ≤ τ u (v + 1)
  lt : ∀ u v, u < N → v < N → τ u v < n

variable {n k N : ℕ} {τ : ℕ → ℕ → ℕ}

lemma IsArr.anti (hτ : IsArr n N τ) {u u' v : ℕ} (huu : u ≤ u') (hu : u' < N) (hv : v < N) :
    τ u' v + (u' - u) ≤ τ u v :=
  anti_of_succ (f := fun u => τ u v) (fun i hi => hτ.col i v hi hv) huu hu

lemma IsArr.lower (hτ : IsArr n N τ) {u v : ℕ} (hu : u < N) (hv : v < N) : N ≤ τ u v + u + 1 := by
  have := hτ.anti (u := u) (u' := N - 1) (by omega) (by omega) hv
  omega

lemma IsArr.upper (hτ : IsArr n N τ) {u v : ℕ} (hu : u < N) (hv : v < N) : τ u v + u < n := by
  have := hτ.anti (u := 0) (u' := u) (by omega) hu hv
  have := hτ.lt 0 v (by omega) hv
  omega

variable (n N) in
/-- The row lengths `λ_r(u) = #{v : τ(u, v) + u + r + 1 < n}` of the level-`r` curve. -/
def lam (τ : ℕ → ℕ → ℕ) (r u : ℕ) : ℕ := ((range N).filter fun v => τ u v + u + r + 1 < n).card

lemma lam_le (r u : ℕ) : lam n N τ r u ≤ N := by
  unfold lam
  exact (card_filter_le _ _).trans (card_range N).le

lemma lam_mono (hτ : IsArr n N τ) (r : ℕ) {u : ℕ} (hu : u + 1 < N) :
    lam n N τ r u ≤ lam n N τ r (u + 1) := by
  unfold lam
  apply card_le_card
  intro v hv
  rw [mem_filter, mem_range] at hv ⊢
  have := hτ.col u v hu hv.1
  exact ⟨hv.1, by omega⟩

lemma lam_anti {r q : ℕ} (hrq : r ≤ q) (u : ℕ) : lam n N τ q u ≤ lam n N τ r u := by
  unfold lam
  apply card_le_card
  intro v hv
  rw [mem_filter] at hv ⊢
  exact ⟨hv.1, by omega⟩

lemma step_strictMono (hτ : IsArr n N τ) (r : ℕ) {u u' : ℕ} (huu : u < u') (hu : u' < N) :
    u + lam n N τ r u < u' + lam n N τ r u' := by
  have := mono_of_succ (f := lam n N τ r) (fun i hi => lam_mono hτ r hi) huu.le hu
  omega

variable (n k N) in
/-- The right steps of path `r`: through the level curve `λ_r`, then straight to the sink. -/
def rset (τ : ℕ → ℕ → ℕ) (r : ℕ) : Finset ℕ :=
  (range N).image (fun u => k - 1 + u + lam n N τ r u) ∪
    (range (k - 1 - r)).image (fun j => k - 1 + 2 * N + j)

lemma disj_rset (r : ℕ) : Disjoint ((range N).image (fun u => k - 1 + u + lam n N τ r u))
    ((range (k - 1 - r)).image (fun j => k - 1 + 2 * N + j)) := by
  rw [disjoint_left]
  intro x h1 h2
  obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
  obtain ⟨j, -, e⟩ := mem_image.1 h2
  rw [mem_range] at hu
  have := lam_le (n := n) (N := N) (τ := τ) r u
  omega

lemma card_rset (hτ : IsArr n N τ) (hN : N + k = n) {r : ℕ} (hr : r < k) :
    (rset n k N τ r).card = n - 1 - r := by
  unfold rset
  rw [card_union_of_disjoint (disj_rset r), card_image_of_injOn, card_image_of_injective _
    (add_right_injective _), card_range, card_range]
  · omega
  · intro u hu u' hu' e
    simp only [coe_range, Set.mem_Iio] at hu hu'
    simp only at e
    rcases lt_trichotomy u u' with h | h | h
    · have := step_strictMono hτ r h hu'
      omega
    · exact h
    · have := step_strictMono hτ r h hu
      omega

lemma rset_sub (hN : N + k = n) {r : ℕ} (hr : r < k) :
    rset n k N τ r ⊆ Ico r (2 * n - 2 - r) := by
  intro x hx
  rw [mem_Ico]
  rcases mem_union.1 hx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_image.1 h
    rw [mem_range] at hu
    have := lam_le (n := n) (N := N) (τ := τ) r u
    omega
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 h
    rw [mem_range] at hj
    omega

lemma card_filter_image_add (m c ℓ : ℕ) :
    (((range m).image fun j => c + j).filter (· < ℓ)).card = min m (ℓ - c) := by
  rw [filter_image, card_image_of_injective _ (add_right_injective _)]
  have : (range m).filter (fun j => c + j < ℓ) = range (min m (ℓ - c)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

/-- The `x`-coordinate of path `r` at level `ℓ`. -/
lemma pathFn_rset (hτ : IsArr n N τ) (r ℓ : ℕ) :
    pathFn (r, 0) (rset n k N τ r) ℓ =
      r + ((range N).filter fun u => k - 1 + u + lam n N τ r u < ℓ).card +
        min (k - 1 - r) (ℓ - (k - 1 + 2 * N)) := by
  unfold pathFn rset
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (disj_rset r)),
    filter_image, card_image_of_injOn, card_filter_image_add]
  · simp only
    omega
  · intro u hu u' hu' e
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hu hu'
    simp only at e
    rcases lt_trichotomy u u' with h | h | h
    · have := step_strictMono hτ r h hu'.1
      omega
    · exact h
    · have := step_strictMono hτ r h hu.1
      omega

variable (n k N) in
/-- The family of paths of the array `τ`. -/
def arrFam (τ : ℕ → ℕ → ℕ) : Fam k := ⟨1, fun r => pathFn (src k r) (rset n k N τ r.val)⟩

lemma arrFam_mem (hτ : IsArr n N τ) (hN : N + k = n) : arrFam n k N τ ∈ fams (src k) (snk n k) := by
  classical
  simp only [fams, arrFam, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset]
  intro r
  unfold lpath
  refine mem_image.2 ⟨rset n k N τ r.val, mem_powersetCard.2 ⟨?_, ?_⟩, rfl⟩
  · rw [lev_src, lev_snk (by omega)]
    exact rset_sub hN r.isLt
  · rw [card_rset hτ hN r.isLt]
    simp [src, snk]

lemma arrFam_lt (hτ : IsArr n N τ) (hN : N + k = n) {r q : Fin k} (hrq : r < q) {ℓ : ℕ}
    (hℓ : ℓ ≤ 2 * n - 2 - q.val) : (arrFam n k N τ).2 r ℓ < (arrFam n k N τ).2 q ℓ := by
  simp only [arrFam, src]
  rw [pathFn_rset hτ, pathFn_rset hτ]
  have hC : ((range N).filter fun u => k - 1 + u + lam n N τ r u < ℓ).card ≤
      ((range N).filter fun u => k - 1 + u + lam n N τ q u < ℓ).card := by
    apply card_le_card
    intro u hu
    rw [mem_filter] at hu ⊢
    have := lam_anti (n := n) (N := N) (τ := τ) (Fin.le_def.1 hrq.le) u
    exact ⟨hu.1, by omega⟩
  have := q.isLt
  rw [Fin.lt_def] at hrq
  omega

lemma arrFam_not_bad (hτ : IsArr n N τ) (hN : N + k = n) :
    ¬ Bad (src k) (snk n k) (arrFam n k N τ) := by
  rintro ⟨r, q, hrq, ℓ, ⟨-, h1⟩, ⟨-, h2⟩, e⟩
  simp only [arrFam, Equiv.Perm.one_apply] at h1 h2
  rw [lev_snk (by omega)] at h1 h2
  rcases lt_or_gt_of_ne hrq with h | h
  · have := arrFam_lt hτ hN h h2
    exact absurd e (ne_of_lt this)
  · have := arrFam_lt hτ hN h h1
    exact absurd e.symm (ne_of_lt this)

/-- **The paths determine the array.** -/
lemma eq_of_arrFam {τ' : ℕ → ℕ → ℕ} (hτ : IsArr n N τ) (hτ' : IsArr n N τ') (hN : N + k = n)
    (h : arrFam n k N τ = arrFam n k N τ') {u v : ℕ} (hu : u < N) (hv : v < N) :
    τ u v = τ' u v := by
  -- the level curves agree
  have hlam : ∀ r, r < k → ∀ u, u < N → lam n N τ r u = lam n N τ' r u := by
    intro r hr u hu
    have hc : ∀ c, ((range N).filter fun u => u + lam n N τ r u < c).card =
        ((range N).filter fun u => u + lam n N τ' r u < c).card := by
      intro c
      have e := congrArg (fun x : Fam k => x.2 ⟨r, hr⟩ (k - 1 + c)) h
      simp only [arrFam, src] at e
      rw [pathFn_rset hτ, pathFn_rset hτ'] at e
      have e1 : ((range N).filter fun u => k - 1 + u + lam n N τ r u < k - 1 + c) =
          (range N).filter fun u => u + lam n N τ r u < c := by
        apply filter_congr
        intro u _
        omega
      have e2 : ((range N).filter fun u => k - 1 + u + lam n N τ' r u < k - 1 + c) =
          (range N).filter fun u => u + lam n N τ' r u < c := by
        apply filter_congr
        intro u _
        omega
      rw [e1, e2] at e
      omega
    have := eq_of_count (f := fun u => u + lam n N τ r u) (g := fun u => u + lam n N τ' r u)
      (fun i hi => by have := lam_mono hτ r hi; omega)
      (fun i hi => by have := lam_mono hτ' r hi; omega) hc hu
    omega
  -- hence the rows agree
  have hc : ∀ c, ((range N).filter fun v => τ u v < c).card =
      ((range N).filter fun v => τ' u v < c).card := by
    intro c
    by_cases h1 : c + u + 1 ≤ N
    · rw [filter_false_of_mem, filter_false_of_mem]
      · intro v hv
        rw [mem_range] at hv
        have := hτ'.lower hu hv
        omega
      · intro v hv
        rw [mem_range] at hv
        have := hτ.lower hu hv
        omega
    by_cases h2 : n ≤ c + u
    · rw [filter_true_of_mem, filter_true_of_mem]
      · intro v hv
        rw [mem_range] at hv
        have := hτ'.upper hu hv
        omega
      · intro v hv
        rw [mem_range] at hv
        have := hτ.upper hu hv
        omega
    have := hlam (n - 1 - u - c) (by omega) u hu
    unfold lam at this
    have e1 : ((range N).filter fun v => τ u v + u + (n - 1 - u - c) + 1 < n) =
        (range N).filter fun v => τ u v < c := by
      apply filter_congr
      intro v _
      omega
    have e2 : ((range N).filter fun v => τ' u v + u + (n - 1 - u - c) + 1 < n) =
        (range N).filter fun v => τ' u v < c := by
      apply filter_congr
      intro v _
      omega
    rwa [e1, e2] at this
  exact eq_of_count (fun i hi => hτ.row u i hu hi) (fun i hi => hτ'.row u i hu hi) hc hv

open Classical in
/-- The number of non-intersecting path families of `ZetaLis.DiagCount` ([BC, Theorem 6.5]). -/
lemma card_nonBad (hkn : k ≤ n) :
    ((((fams (src k) (snk n k)).filter fun x => ¬ Bad (src k) (snk n k) x).card : ℕ) : ℚ) =
      degreeFormula n k := by
  have hlgv := lgv (src k) (snk n k) (src_le_snk hkn)
  have hsum : ∑ x ∈ (fams (src k) (snk n k)).filter (fun x => ¬ Bad (src k) (snk n k) x),
      (Equiv.Perm.sign x.1 : ℤ) =
      ((fams (src k) (snk n k)).filter fun x => ¬ Bad (src k) (snk n k) x).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_congr rfl
    intro x hx
    rw [mem_filter] at hx
    rw [perm_eq_one_of_not_bad hkn hx.1 hx.2]
    simp
  rw [hsum] at hlgv
  have := det_pathMatrix_src_snk (n := n) hkn
  rw [hlgv] at this
  exact_mod_cast this

/-- **At most `degreeFormula n k` arrays.** If `φ` sends the elements of `S` injectively to
arrays (`ZetaLis.KStar.IsArr`), then `#S ≤ degreeFormula n k`. -/
theorem card_le_of_isArr {α : Type*} (hN : N + k = n) (S : Finset α) (φ : α → ℕ → ℕ → ℕ)
    (hφ : ∀ x ∈ S, IsArr n N (φ x))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, (∀ u v, u < N → v < N → φ x u v = φ y u v) → x = y) :
    (S.card : ℚ) ≤ degreeFormula n k := by
  classical
  rw [← card_nonBad (show k ≤ n by omega)]
  exact_mod_cast card_le_card_of_injOn (fun x => arrFam n k N (φ x))
    (fun x hx => mem_filter.2 ⟨arrFam_mem (hφ x hx) hN, arrFam_not_bad (hφ x hx) hN⟩)
    (fun x hx y hy e => hinj x hx y hy fun u v hu hv =>
      eq_of_arrFam (hφ x hx) (hφ y hy) hN e hu hv)

end ZetaLis.KStar
