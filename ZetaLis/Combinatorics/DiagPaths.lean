import ZetaLis.Combinatorics.LGV

/-!
# Maximum faces of the diagonal complex as families of non-intersecting paths

Lattice coordinates: the cell `(i, j)` of the `n × n` grid is the lattice point `(i, n - 1 - j)`,
so that a diagonal family (rows and columns increasing) becomes an `SE`-chain (`x` increasing,
`y` decreasing). `ZetaLis.LGV.LFace n M` is the diagonal complex `Δ^d_M` in these coordinates.

* `ZetaLis.LGV.perm_eq_one_of_not_bad`: vertex-disjoint paths from the sources `(r, 0)` to the
  sinks `(n - 1, n - 1 - s)` connect `r` to `r` (two paths that never meet keep their order,
  `ZetaLis.LGV.lt_of_noMeet`).
* `ZetaLis.LGV.card_maxLFaces`: [BC, Proposition 6.4]. The faces with `2nM - M²` cells are exactly
  the unions of the vertex sets of such families, and the family is determined by the union.
  The family of a face is read off from Mirsky's rank function (`ZetaLis.LGV.rk`): the cells of
  rank `t` form the `t`-th path.
-/

namespace ZetaLis.LGV

open Finset

lemma IsPath.step_le {a b : ℕ × ℕ} {f : ℕ → ℕ} (hf : IsPath a b f) (s : ℕ) :
    f (s + 1) ≤ f s + 1 := by
  rcases hf.2.2 s with h | h <;> omega

/-- Two paths that never meet keep their order. -/
lemma lt_of_noMeet {f g : ℕ → ℕ} (hf : ∀ s, f (s + 1) ≤ f s + 1) (hg : Monotone g) {s₁ s₂ : ℕ}
    (h12 : s₁ ≤ s₂) (hlt : f s₁ < g s₁) (hno : ∀ s, s₁ ≤ s → s ≤ s₂ → f s ≠ g s) :
    f s₂ < g s₂ := by
  induction s₂, h12 using Nat.le_induction with
  | base => exact hlt
  | succ s hs ih =>
    have h1 := ih fun t ht1 ht2 => hno t ht1 (by omega)
    have h2 := hf s
    have h3 : g s ≤ g (s + 1) := hg (Nat.le_succ s)
    have h4 := hno (s + 1) (by omega) le_rfl
    omega

variable {n M : ℕ}

variable (n M) in
/-- The sources `(r, 0)`. -/
def src (r : Fin M) : ℕ × ℕ := (r.val, 0)

variable (n M) in
/-- The sinks `(n - 1, n - 1 - s)`. -/
def snk (s : Fin M) : ℕ × ℕ := (n - 1, n - 1 - s.val)

lemma lev_src (r : Fin M) : lev (src M r) = r.val := by simp [lev, src]

lemma lev_snk (hMn : M ≤ n) (s : Fin M) : lev (snk n M s) = 2 * n - 2 - s.val := by
  have := s.isLt
  simp only [lev, snk]
  omega

lemma src_le_snk (hMn : M ≤ n) (r s : Fin M) : (src M r).1 ≤ (snk n M s).1 := by
  have := r.isLt
  simp only [src, snk]
  omega

/-- **Planarity.** A family of pairwise vertex-disjoint paths from the sources `(r, 0)` to the
sinks `(n - 1, n - 1 - s)` connects each source to the sink with the same index. -/
lemma perm_eq_one_of_not_bad (hMn : M ≤ n) {x : Fam M} (hx : x ∈ fams (src M) (snk n M))
    (hbad : ¬ Bad (src M) (snk n M) x) : x.1 = 1 := by
  simp only [fams, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset] at hx
  have hpath : ∀ r, IsPath (src M r) (snk n M (x.1 r)) (x.2 r) := fun r =>
    isPath_of_mem (src_le_snk hMn _ _) (hx r)
  have hmono : StrictMono x.1 := by
    intro r r' hrr'
    by_contra hle
    push Not at hle
    have hne : x.1 r' ≠ x.1 r := fun e => (ne_of_lt hrr') (x.1.injective e).symm
    have hlt : x.1 r' < x.1 r := lt_of_le_of_ne hle hne
    have hr := r.isLt
    have hr' := r'.isLt
    have hσ := (x.1 r).isLt
    have hσ' := (x.1 r').isLt
    rw [Fin.lt_def] at hrr' hlt
    have hf := hpath r
    have hg := hpath r'
    -- at level r', (x.2 r') is at its start and (x.2 r) is to its left
    have hg0 : (x.2 r') r' = r' := hg.1 r' (by rw [lev_src])
    have hf0 : (x.2 r) r' ≤ r' := by
      have h1 := hf.le_add r.val (r'.val - r.val)
      have h2 : r.val + (r'.val - r.val) = r'.val := by omega
      rw [h2, hf.1 r.val (by rw [lev_src])] at h1
      simp only [src] at h1
      omega
    set L := 2 * n - 2 - (x.1 r).val
    have hno : ∀ s, r'.val ≤ s → s ≤ L → (x.2 r) s ≠ (x.2 r') s := by
      intro s h1 h2 heq
      apply hbad
      refine ⟨r, r', ne_of_lt (Fin.lt_def.2 hrr'), s, ⟨?_, ?_⟩, ⟨?_, ?_⟩, heq⟩
      · rw [lev_src]; omega
      · rw [lev_snk hMn]; omega
      · rw [lev_src]; omega
      · rw [lev_snk hMn]; omega
    have hstart : (x.2 r) r' < (x.2 r') r' := by
      rw [hg0]
      refine lt_of_le_of_ne hf0 fun h => hno r' le_rfl (by omega) (by rw [h, hg0])
    have hend := lt_of_noMeet hf.step_le hg.mono (show r'.val ≤ L by omega) hstart hno
    have hfL : (x.2 r) L = n - 1 := hf.2.1 L (by rw [lev_snk hMn])
    have hgL : (x.2 r') L ≤ n - 1 := by
      have := hg.mono (show L ≤ lev (snk n M (x.1 r')) by rw [lev_snk hMn]; omega)
      rwa [hg.2.1 _ le_rfl] at this
    omega
  have hid : ⇑x.1 = id := (StrictMono.range_inj_of_wellFoundedLT hmono strictMono_id).1
    (by rw [Set.range_id]; exact x.1.surjective.range_eq)
  exact Equiv.ext (congrFun hid)

/-! ### Vertex sets and faces of the lattice diagonal complex -/

/-- `c'` lies strictly to the right of and strictly below `c`. -/
def SE (c c' : ℕ × ℕ) : Prop := c.1 < c'.1 ∧ c'.2 < c.2

/-- A chain for `SE`: any two distinct elements are `SE`-related. -/
def IsSEChain (C : Finset (ℕ × ℕ)) : Prop := ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → SE c c' ∨ SE c' c

variable (n M) in
/-- Faces of the diagonal complex in lattice coordinates: subsets of the box `[0, n)²` containing
no `SE`-chain with `M + 1` elements. -/
def LFace (G : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ G, c.1 < n ∧ c.2 < n) ∧ ∀ C ⊆ G, IsSEChain C → C.card ≤ M

/-- The vertices of a path between the levels `r` and `L`. -/
def verts (f : ℕ → ℕ) (r L : ℕ) : Finset (ℕ × ℕ) := (Icc r L).image fun s => (f s, s - f s)

/-- The paths of a family from the sources to the sinks with the identity permutation. -/
lemma isPath_of_mem_fams (hMn : M ≤ n) {x : Fam M} (hx : x ∈ fams (src M) (snk n M)) (r : Fin M) :
    IsPath (src M r) (snk n M (x.1 r)) (x.2 r) := by
  simp only [fams, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset] at hx
  exact isPath_of_mem (src_le_snk hMn _ _) (hx r)

/-- The basic estimates on a path from `(r, 0)` to `(n - 1, n - 1 - r)`. -/
lemma path_bounds (hMn : M ≤ n) {r : Fin M} {f : ℕ → ℕ} (hf : IsPath (src M r) (snk n M r) f)
    {s : ℕ} (hs1 : r.val ≤ s) (hs2 : s ≤ 2 * n - 2 - r.val) :
    f s ≤ s ∧ f s ≤ n - 1 ∧ s - f s ≤ n - 1 - r.val ∧ r.val ≤ f s := by
  have hr := r.isLt
  have h0 : f r.val = r.val := hf.1 r.val (by rw [lev_src])
  have hL : f (2 * n - 2 - r.val) = n - 1 := hf.2.1 _ (by rw [lev_snk hMn])
  have h1 := hf.le_add r.val (s - r.val)
  rw [h0, show r.val + (s - r.val) = s by omega] at h1
  have h2 := hf.mono hs2
  have h3 := hf.le_add s (2 * n - 2 - r.val - s)
  rw [show s + (2 * n - 2 - r.val - s) = 2 * n - 2 - r.val by omega, hL] at h3
  have h4 := hf.mono hs1
  rw [h0, hL] at *
  omega

lemma card_verts (hMn : M ≤ n) {r : Fin M} {f : ℕ → ℕ} (hf : IsPath (src M r) (snk n M r) f) :
    (verts f r (2 * n - 2 - r.val)).card = 2 * n - 1 - 2 * r.val := by
  have hr := r.isLt
  rw [verts, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro s hs t ht h
    simp only [coe_Icc, Set.mem_Icc] at hs ht
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    simp only at e1 e2
    have := (path_bounds hMn hf hs.1 hs.2).1
    have := (path_bounds hMn hf ht.1 ht.2).1
    omega

/-- Two vertices of a path are never `SE`-related. -/
lemma not_SE_verts (hMn : M ≤ n) {r : Fin M} {f : ℕ → ℕ} (hf : IsPath (src M r) (snk n M r) f)
    {c c' : ℕ × ℕ} (hc : c ∈ verts f r (2 * n - 2 - r.val))
    (hc' : c' ∈ verts f r (2 * n - 2 - r.val)) : ¬ SE c c' := by
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hc
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hc'
  rw [mem_Icc] at hs ht
  have b1 := path_bounds hMn hf hs.1 hs.2
  have b2 := path_bounds hMn hf ht.1 ht.2
  rintro ⟨h1, h2⟩
  simp only at h1 h2
  rcases le_total s t with hst | hst
  · have := hf.le_add s (t - s)
    rw [show s + (t - s) = t by omega] at this
    omega
  · have := hf.mono hst
    omega

variable (n M) in
/-- The union of the vertex sets of a family. -/
def famUnion (x : Fam M) : Finset (ℕ × ℕ) :=
  univ.biUnion fun r : Fin M => verts (x.2 r) r (2 * n - 2 - r.val)

lemma mem_verts {f : ℕ → ℕ} {r L : ℕ} {c : ℕ × ℕ} :
    c ∈ verts f r L ↔ ∃ s, r ≤ s ∧ s ≤ L ∧ (f s, s - f s) = c := by
  simp [verts, and_assoc]

section NI

variable (hMn : M ≤ n) {x : Fam M} (hx : x ∈ fams (src M) (snk n M))
  (hbad : ¬ Bad (src M) (snk n M) x)
include hMn hx hbad

lemma isPath_NI (r : Fin M) : IsPath (src M r) (snk n M r) (x.2 r) := by
  have := isPath_of_mem_fams hMn hx r
  rwa [perm_eq_one_of_not_bad hMn hx hbad, Equiv.Perm.one_apply] at this

lemma noMeet_NI {r q : Fin M} (hrq : r ≠ q) {s : ℕ} (h1 : r.val ≤ s) (h2 : s ≤ 2 * n - 2 - r.val)
    (h3 : q.val ≤ s) (h4 : s ≤ 2 * n - 2 - q.val) : x.2 r s ≠ x.2 q s := by
  intro heq
  apply hbad
  have h1' := perm_eq_one_of_not_bad hMn hx hbad
  refine ⟨r, q, hrq, s, ⟨?_, ?_⟩, ⟨?_, ?_⟩, heq⟩ <;>
    simp only [h1', Equiv.Perm.one_apply, lev_src, lev_snk hMn] <;> omega

lemma disjoint_verts_NI {r q : Fin M} (hrq : r ≠ q) :
    Disjoint (verts (x.2 r) r (2 * n - 2 - r.val)) (verts (x.2 q) q (2 * n - 2 - q.val)) := by
  rw [disjoint_left]
  intro c hc hc'
  obtain ⟨s, hs1, hs2, rfl⟩ := mem_verts.1 hc
  obtain ⟨t, ht1, ht2, he⟩ := mem_verts.1 hc'
  have b1 := path_bounds hMn (isPath_NI hMn hx hbad r) hs1 hs2
  have b2 := path_bounds hMn (isPath_NI hMn hx hbad q) ht1 ht2
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp only at e1 e2
  have hst : t = s := by omega
  subst hst
  exact noMeet_NI hMn hx hbad hrq hs1 hs2 ht1 ht2 e1.symm

lemma card_famUnion_NI : (famUnion n M x).card = 2 * n * M - M ^ 2 := by
  classical
  rw [famUnion, card_biUnion fun r _ q _ hrq => disjoint_verts_NI hMn hx hbad hrq]
  rw [sum_congr rfl fun r _ => card_verts hMn (isPath_NI hMn hx hbad r)]
  rw [Fin.sum_univ_eq_sum_range (fun r => 2 * n - 1 - 2 * r) M]
  have key : ∀ m, m ≤ n → ∑ r ∈ range m, (2 * n - 1 - 2 * r) + m ^ 2 = 2 * n * m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have := ih (by omega)
      have h3 : 2 * m + 1 ≤ 2 * n := by omega
      zify [h3, (by omega : 2 * m ≤ 2 * n - 1), (by omega : 1 ≤ 2 * n)] at this ⊢
      nlinarith
  have := key M hMn
  omega

lemma lface_famUnion_NI : LFace n M (famUnion n M x) := by
  classical
  constructor
  · intro c hc
    obtain ⟨r, -, hc⟩ := mem_biUnion.1 hc
    obtain ⟨s, hs1, hs2, rfl⟩ := mem_verts.1 hc
    have b := path_bounds hMn (isPath_NI hMn hx hbad r) hs1 hs2
    have := r.isLt
    simp only
    omega
  · intro C hC hchain
    calc C.card = (univ.biUnion fun r : Fin M =>
          C.filter (· ∈ verts (x.2 r) r (2 * n - 2 - r.val))).card := by
          congr 1
          ext c
          simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          constructor
          · intro hc
            obtain ⟨r, -, hr⟩ := mem_biUnion.1 (hC hc)
            exact ⟨r, hc, hr⟩
          · rintro ⟨r, hc, -⟩
            exact hc
      _ ≤ ∑ r : Fin M, (C.filter (· ∈ verts (x.2 r) r (2 * n - 2 - r.val))).card :=
          card_biUnion_le
      _ ≤ ∑ _r : Fin M, 1 := by
          apply sum_le_sum
          intro r _
          rw [card_le_one]
          intro c hc c' hc'
          rw [mem_filter] at hc hc'
          by_contra hne
          rcases hchain c hc.1 c' hc'.1 hne with h | h
          · exact not_SE_verts hMn (isPath_NI hMn hx hbad r) hc.2 hc'.2 h
          · exact not_SE_verts hMn (isPath_NI hMn hx hbad r) hc'.2 hc.2 h
      _ = M := by simp

/-- At each level, the paths of a vertex-disjoint family are ordered by their index. -/
lemma lt_of_lt_NI {r q : Fin M} (hrq : r < q) {s : ℕ} (h1 : q.val ≤ s)
    (h2 : s ≤ 2 * n - 2 - q.val) : x.2 r s < x.2 q s := by
  have hr := isPath_NI hMn hx hbad r
  have hq := isPath_NI hMn hx hbad q
  rw [Fin.lt_def] at hrq
  have hq0 : x.2 q q.val = q.val := hq.1 q.val (by rw [lev_src])
  have hr0 : x.2 r q.val ≤ q.val := by
    have h := hr.le_add r.val (q.val - r.val)
    rw [show r.val + (q.val - r.val) = q.val by omega, hr.1 r.val (by rw [lev_src])] at h
    simp only [src] at h
    omega
  have hno : ∀ t, q.val ≤ t → t ≤ s → x.2 r t ≠ x.2 q t := fun t ht1 ht2 =>
    noMeet_NI hMn hx hbad (ne_of_lt (Fin.lt_def.2 hrq)) (by omega) (by omega) ht1 (by omega)
  have hstart : x.2 r q.val < x.2 q q.val :=
    lt_of_le_of_ne (by rw [hq0]; exact hr0) (hno q.val le_rfl h1)
  exact lt_of_noMeet hr.step_le hq.mono h1 hstart hno

lemma mem_famUnion_level {X s : ℕ} :
    (X ≤ s ∧ (X, s - X) ∈ famUnion n M x) ↔
      ∃ r : Fin M, r.val ≤ s ∧ s ≤ 2 * n - 2 - r.val ∧ x.2 r s = X := by
  classical
  constructor
  · rintro ⟨hX, hmem⟩
    obtain ⟨r, -, hc⟩ := mem_biUnion.1 hmem
    obtain ⟨t, ht1, ht2, he⟩ := mem_verts.1 hc
    have b := path_bounds hMn (isPath_NI hMn hx hbad r) ht1 ht2
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only at e1 e2
    have hts : t = s := by omega
    subst hts
    exact ⟨r, ht1, ht2, e1⟩
  · rintro ⟨r, h1, h2, rfl⟩
    have b := path_bounds hMn (isPath_NI hMn hx hbad r) h1 h2
    exact ⟨b.1, mem_biUnion.2 ⟨r, mem_univ _, mem_verts.2 ⟨s, h1, h2, rfl⟩⟩⟩

end NI

open Classical in
/-- A family of vertex-disjoint paths is determined by the union of its vertex sets. -/
lemma famUnion_injOn (hMn : M ≤ n) :
    Set.InjOn (famUnion n M)
      ((fams (src M) (snk n M)).filter fun x => ¬ Bad (src M) (snk n M) x) := by
  classical
  intro x hx x' hx' heq
  rw [coe_filter, Set.mem_setOf_eq] at hx hx'
  have e := perm_eq_one_of_not_bad hMn hx.1 hx.2
  have e' := perm_eq_one_of_not_bad hMn hx'.1 hx'.2
  obtain ⟨σ, P⟩ := x
  obtain ⟨σ', P'⟩ := x'
  simp only at e e'
  subst e e'
  suffices hPP : P = P' by rw [hPP]
  funext r s
  have hP : IsPath (src M r) (snk n M r) (P r) := isPath_NI hMn hx.1 hx.2 r
  have hP' : IsPath (src M r) (snk n M r) (P' r) := isPath_NI hMn hx'.1 hx'.2 r
  by_cases hs1 : r.val ≤ s
  · by_cases hs2 : s ≤ 2 * n - 2 - r.val
    · -- compare the two families at level `s`
      let I := {q : Fin M // q.val ≤ s ∧ s ≤ 2 * n - 2 - q.val}
      let f : I → ℕ := fun q => P q.1 s
      let g : I → ℕ := fun q => P' q.1 s
      have hf : StrictMono f := fun q q' h =>
        lt_of_lt_NI hMn hx.1 hx.2 h q'.2.1 q'.2.2
      have hg : StrictMono g := fun q q' h =>
        lt_of_lt_NI hMn hx'.1 hx'.2 h q'.2.1 q'.2.2
      have hrange : Set.range f = Set.range g := by
        ext X
        have A := mem_famUnion_level hMn hx.1 hx.2 (X := X) (s := s)
        have B := mem_famUnion_level hMn hx'.1 hx'.2 (X := X) (s := s)
        rw [heq] at A
        have C := A.symm.trans B
        constructor
        · rintro ⟨⟨q, hq1, hq2⟩, hqX⟩
          obtain ⟨q', h1', h2', h3'⟩ := C.1 ⟨q, hq1, hq2, hqX⟩
          exact ⟨⟨q', h1', h2'⟩, h3'⟩
        · rintro ⟨⟨q, hq1, hq2⟩, hqX⟩
          obtain ⟨q', h1', h2', h3'⟩ := C.2 ⟨q, hq1, hq2, hqX⟩
          exact ⟨⟨q', h1', h2'⟩, h3'⟩
      have := congrFun ((StrictMono.range_inj_of_wellFoundedLT hf hg).1 hrange) ⟨r, hs1, hs2⟩
      exact this
    · push Not at hs2
      rw [hP.2.1 s (by rw [lev_snk hMn]; omega), hP'.2.1 s (by rw [lev_snk hMn]; omega)]
  · push Not at hs1
    rw [hP.1 s (by rw [lev_src]; omega), hP'.1 s (by rw [lev_src]; omega)]

/-! ### Maximum faces are unions of vertex-disjoint path families -/

section Rank

/-- The rank of `c` in `G`: the largest size of an `SE`-chain in `G` lying strictly north-west of
`c` (Mirsky's decomposition). -/
noncomputable def rk (G : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ := by
  classical
  exact (G.powerset.filter fun C => IsSEChain C ∧ ∀ e ∈ C, SE e c).sup card

lemma SE.trans {c c' c'' : ℕ × ℕ} (h : SE c c') (h' : SE c' c'') : SE c c'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma SE.irrefl (c : ℕ × ℕ) : ¬ SE c c := fun h => lt_irrefl _ h.1

lemma exists_chain_rk (G : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    ∃ C ⊆ G, IsSEChain C ∧ (∀ e ∈ C, SE e c) ∧ C.card = rk G c := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_mem_eq_sup
    (G.powerset.filter fun C => IsSEChain C ∧ ∀ e ∈ C, SE e c)
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun _ h => absurd h (notMem_empty _),
      fun _ h => absurd h (notMem_empty _)⟩⟩ card
  rw [mem_filter, mem_powerset] at hC
  refine ⟨C, hC.1, hC.2.1, hC.2.2, ?_⟩
  rw [rk]
  convert hcard.symm

lemma card_le_rk {G C : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hCG : C ⊆ G) (hC : IsSEChain C)
    (hCc : ∀ e ∈ C, SE e c) : C.card ≤ rk G c := by
  classical
  rw [rk]
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hCG, hC, hCc⟩)

lemma isSEChain_insert {C : Finset (ℕ × ℕ)} (hC : IsSEChain C) {c : ℕ × ℕ}
    (hc : ∀ e ∈ C, SE e c) : IsSEChain (insert c C) := by
  intro e he e' he' hne
  rw [mem_insert] at he he'
  rcases he with rfl | he <;> rcases he' with rfl | he'
  · exact absurd rfl hne
  · exact Or.inr (hc e' he')
  · exact Or.inl (hc e he)
  · exact hC e he e' he' hne

/-- In a face, ranks are below `M`. -/
lemma rk_lt {G : Finset (ℕ × ℕ)} (hG : LFace n M G) {c : ℕ × ℕ} (hc : c ∈ G) : rk G c < M := by
  obtain ⟨C, hCG, hC, hCc, hcard⟩ := exists_chain_rk G c
  have hcC : c ∉ C := fun h => SE.irrefl c (hCc c h)
  have := hG.2 (insert c C) (insert_subset hc hCG) (isSEChain_insert hC hCc)
  rw [card_insert_of_notMem hcC] at this
  omega

/-- Ranks increase along `SE`. -/
lemma rk_lt_rk {G : Finset (ℕ × ℕ)} {c c' : ℕ × ℕ} (hc : c ∈ G) (h : SE c c') :
    rk G c < rk G c' := by
  obtain ⟨C, hCG, hC, hCc, hcard⟩ := exists_chain_rk G c
  have hcC : c ∉ C := fun h => SE.irrefl c (hCc c h)
  have := card_le_rk (insert_subset hc hCG) (isSEChain_insert hC hCc) (c := c') (by
    intro e he
    rw [mem_insert] at he
    rcases he with rfl | he
    · exact h
    · exact (hCc e he).trans h)
  rw [card_insert_of_notMem hcC] at this
  omega

/-- A cell of rank `t` has `x ≥ t` and `y ≤ n - 1 - t`. -/
lemma rk_le_coords {G : Finset (ℕ × ℕ)} (hG : LFace n M G) {c : ℕ × ℕ} (hc : c ∈ G) :
    rk G c ≤ c.1 ∧ rk G c + c.2 + 1 ≤ n := by
  classical
  obtain ⟨C, hCG, hC, hCc, hcard⟩ := exists_chain_rk G c
  have hinj1 : Set.InjOn Prod.fst (C : Set (ℕ × ℕ)) := by
    intro e he e' he' h
    by_contra hne
    rcases hC e he e' he' hne with h' | h' <;> simp only [SE] at h' <;> omega
  have hinj2 : Set.InjOn Prod.snd (C : Set (ℕ × ℕ)) := by
    intro e he e' he' h
    by_contra hne
    rcases hC e he e' he' hne with h' | h' <;> simp only [SE] at h' <;> omega
  have hcn := (hG.1 c hc).2
  constructor
  · have := card_le_card_of_injOn Prod.fst (t := range c.1) (fun e he => by
      rw [mem_coe, mem_range]; exact (hCc e he).1) hinj1
    rw [card_range] at this
    omega
  · have := card_le_card_of_injOn Prod.snd (t := Ioo c.2 n) (fun e he => by
      rw [mem_coe, mem_Ioo]
      exact ⟨(hCc e he).2, (hG.1 e (hCG he)).2⟩) hinj2
    rw [Nat.card_Ioo] at this
    omega

end Rank

section Levels

variable {G : Finset (ℕ × ℕ)}

/-- The cells of rank `t`. -/
noncomputable def levelSet (G : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact G.filter fun c => rk G c = t

lemma mem_levelSet {t : ℕ} {c : ℕ × ℕ} : c ∈ levelSet G t ↔ c ∈ G ∧ rk G c = t := by
  classical
  simp [levelSet]

lemma eq_of_levelSet {t : ℕ} {c c' : ℕ × ℕ} (hc : c ∈ levelSet G t) (hc' : c' ∈ levelSet G t)
    (h : c.1 + c.2 = c'.1 + c'.2) : c = c' := by
  rw [mem_levelSet] at hc hc'
  by_contra hne
  rcases lt_trichotomy c.1 c'.1 with h1 | h1 | h1
  · have := rk_lt_rk hc.1 (show SE c c' from ⟨h1, by omega⟩)
    omega
  · exact hne (Prod.ext h1 (by omega))
  · have := rk_lt_rk hc'.1 (show SE c' c from ⟨h1, by omega⟩)
    omega

lemma level_mem_Icc (hG : LFace n M G) {t : ℕ} {c : ℕ × ℕ} (hc : c ∈ levelSet G t) :
    t ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ 2 * n - 2 - t := by
  rw [mem_levelSet] at hc
  have := rk_le_coords hG hc.1
  have := hG.1 c hc.1
  rw [hc.2] at *
  omega

lemma card_levelSet_le (hG : LFace n M G) (t : ℕ) :
    (levelSet G t).card ≤ 2 * n - 1 - 2 * t := by
  classical
  have hsub : (levelSet G t).image (fun c => c.1 + c.2) ⊆ Icc t (2 * n - 2 - t) := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    exact mem_Icc.2 (level_mem_Icc hG hc)
  have h1 := card_le_card hsub
  rw [card_image_of_injOn (fun c hc c' hc' h => eq_of_levelSet hc hc' h), Nat.card_Icc] at h1
  by_cases ht : 2 * t + 1 ≤ 2 * n
  · omega
  · -- no cell has rank `t` then
    have : levelSet G t = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro c hc
      have := rk_le_coords hG (mem_levelSet.1 hc).1
      rw [(mem_levelSet.1 hc).2] at this
      omega
    rw [this, card_empty]
    exact Nat.zero_le _

lemma sum_two_mul_sub (m : ℕ) (hm : m ≤ n) :
    ∑ r ∈ range m, (2 * n - 1 - 2 * r) + m ^ 2 = 2 * n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have := ih (by omega)
    have h3 : 2 * m + 1 ≤ 2 * n := by omega
    zify [h3, (by omega : 2 * m ≤ 2 * n - 1), (by omega : 1 ≤ 2 * n)] at this ⊢
    nlinarith

/-- In a maximum face every rank level has the largest possible size. -/
lemma card_levelSet_eq (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2)
    {t : ℕ} (ht : t < M) : (levelSet G t).card = 2 * n - 1 - 2 * t := by
  classical
  have hunion : G = (range M).biUnion fun t => levelSet G t := by
    ext c
    simp only [mem_biUnion, mem_range, mem_levelSet]
    constructor
    · intro hc
      exact ⟨rk G c, rk_lt hG hc, hc, rfl⟩
    · rintro ⟨_, _, hc, _⟩
      exact hc
  have hdisj : ∀ t ∈ range M, ∀ t' ∈ range M, t ≠ t' →
      Disjoint (levelSet G t) (levelSet G t') := by
    intro t _ t' _ htt'
    rw [disjoint_left]
    intro c hc hc'
    rw [mem_levelSet] at hc hc'
    exact htt' (hc.2.symm.trans hc'.2)
  have hsum : ∑ t ∈ range M, (levelSet G t).card = ∑ t ∈ range M, (2 * n - 1 - 2 * t) := by
    have h1 : ∑ t ∈ range M, (levelSet G t).card = G.card := by
      conv_rhs => rw [hunion]
      rw [card_biUnion hdisj]
    have h2 := sum_two_mul_sub M hMn
    omega
  exact (sum_eq_sum_iff_of_le fun t _ => card_levelSet_le hG t).1 hsum t (mem_range.2 ht)

lemma exists_levelSet_of_level (hMn : M ≤ n) (hG : LFace n M G)
    (hcard : G.card = 2 * n * M - M ^ 2) {t : ℕ} (ht : t < M) {s : ℕ} (hs1 : t ≤ s)
    (hs2 : s ≤ 2 * n - 2 - t) : ∃ c ∈ levelSet G t, c.1 + c.2 = s := by
  classical
  have hsub : (levelSet G t).image (fun c => c.1 + c.2) ⊆ Icc t (2 * n - 2 - t) := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hs
    exact mem_Icc.2 (level_mem_Icc hG hc)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn (fun c hc c' hc' h => eq_of_levelSet hc hc' h),
      card_levelSet_eq hMn hG hcard ht, Nat.card_Icc]
    omega)
  have : s ∈ (levelSet G t).image (fun c => c.1 + c.2) := by
    rw [heq]
    exact mem_Icc.2 ⟨hs1, hs2⟩
  obtain ⟨c, hc, hcs⟩ := mem_image.1 this
  exact ⟨c, hc, hcs⟩

/-- Cells of the same rank at consecutive levels are adjacent. -/
lemma step_levelSet {t : ℕ} {c c' : ℕ × ℕ} (hc : c ∈ levelSet G t) (hc' : c' ∈ levelSet G t)
    (h : c'.1 + c'.2 = c.1 + c.2 + 1) : c'.1 = c.1 ∨ c'.1 = c.1 + 1 := by
  rw [mem_levelSet] at hc hc'
  by_contra hne
  push Not at hne
  rcases lt_or_gt_of_ne hne.1 with h1 | h1
  · have := rk_lt_rk hc'.1 (show SE c' c from ⟨h1, by omega⟩)
    omega
  · have := rk_lt_rk hc.1 (show SE c c' from ⟨by omega, by omega⟩)
    omega

variable (n) in
/-- The path through the cells of rank `t`, as an `x`-coordinate function of the level. -/
noncomputable def pathOf (G : Finset (ℕ × ℕ)) (t s : ℕ) : ℕ := by
  classical
  exact ((levelSet G t).filter fun c => c.1 + c.2 = max t (min s (2 * n - 2 - t)))
    |>.sum Prod.fst

lemma pathOf_eq {t s : ℕ} {c : ℕ × ℕ} (hc : c ∈ levelSet G t)
    (hcs : c.1 + c.2 = max t (min s (2 * n - 2 - t))) : pathOf n G t s = c.1 := by
  classical
  unfold pathOf
  have : ((levelSet G t).filter fun c => c.1 + c.2 = max t (min s (2 * n - 2 - t))) = {c} := by
    ext c'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hc', hc's⟩
      exact eq_of_levelSet hc' hc (hc's.trans hcs.symm)
    · rintro rfl
      exact ⟨hc, hcs⟩
  convert sum_singleton Prod.fst c

lemma isPath_pathOf (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2)
    (t : Fin M) : IsPath (src M t) (snk n M t) (pathOf n G t) := by
  have ht := t.isLt
  have hcell : ∀ s, ∃ c ∈ levelSet G t, c.1 + c.2 = max t.val (min s (2 * n - 2 - t.val)) ∧
      pathOf n G t s = c.1 := by
    intro s
    obtain ⟨c, hc, hcs⟩ := exists_levelSet_of_level hMn hG hcard ht
      (s := max t.val (min s (2 * n - 2 - t.val))) (le_max_left _ _) (by omega)
    exact ⟨c, hc, hcs, pathOf_eq hc hcs⟩
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · rw [lev_src] at hs
    obtain ⟨c, hc, hcs, hp⟩ := hcell s
    have := rk_le_coords hG (mem_levelSet.1 hc).1
    rw [(mem_levelSet.1 hc).2] at this
    simp only [src]
    omega
  · rw [lev_snk hMn] at hs
    obtain ⟨c, hc, hcs, hp⟩ := hcell s
    have := rk_le_coords hG (mem_levelSet.1 hc).1
    have := hG.1 c (mem_levelSet.1 hc).1
    rw [(mem_levelSet.1 hc).2] at *
    simp only [snk]
    omega
  · obtain ⟨c, hc, hcs, hp⟩ := hcell s
    obtain ⟨c', hc', hc's, hp'⟩ := hcell (s + 1)
    rw [hp, hp']
    by_cases h1 : s + 1 ≤ t.val ∨ 2 * n - 2 - t.val ≤ s
    · left
      have : c' = c := eq_of_levelSet hc' hc (by rw [hc's, hcs]; omega)
      rw [this]
    · exact step_levelSet hc hc' (by rw [hc's, hcs]; omega)

end Levels

section Count

variable (n) in
/-- The box `[0, n)²`. -/
def box : Finset (ℕ × ℕ) := range n ×ˢ range n

/-- The family of paths through the rank levels of a maximum face. -/
noncomputable def famOf (G : Finset (ℕ × ℕ)) : Fam M := ⟨1, fun r => pathOf n G r⟩

variable {G : Finset (ℕ × ℕ)}

lemma famOf_mem (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2) :
    famOf (n := n) (M := M) G ∈ fams (src M) (snk n M) := by
  simp only [fams, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset]
  intro r
  exact mem_of_isPath (src_le_snk hMn _ _) (isPath_pathOf hMn hG hcard r)

lemma cell_pathOf (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2)
    (t : Fin M) {s : ℕ} (hs1 : t.val ≤ s) (hs2 : s ≤ 2 * n - 2 - t.val) :
    (pathOf n G t s, s - pathOf n G t s) ∈ levelSet G t := by
  obtain ⟨c, hc, hcs⟩ := exists_levelSet_of_level hMn hG hcard t.isLt hs1 hs2
  have hp := pathOf_eq hc (show c.1 + c.2 = max t.val (min s (2 * n - 2 - t.val)) by omega)
  rw [hp]
  convert hc using 1
  ext
  · rfl
  · simp only
    omega

lemma famOf_not_bad (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2) :
    ¬ Bad (src M) (snk n M) (famOf (n := n) (M := M) G) := by
  rintro ⟨r, q, hrq, s, ⟨h1, h2⟩, ⟨h3, h4⟩, heq⟩
  simp only [famOf, Equiv.Perm.one_apply, lev_src, lev_snk hMn] at h1 h2 h3 h4 heq
  have c1 := cell_pathOf hMn hG hcard r h1 h2
  have c2 := cell_pathOf hMn hG hcard q h3 h4
  rw [heq] at c1
  have e1 := (mem_levelSet.1 c1).2
  have e2 := (mem_levelSet.1 c2).2
  exact hrq (Fin.ext (e1.symm.trans e2))

lemma famUnion_famOf (hMn : M ≤ n) (hG : LFace n M G) (hcard : G.card = 2 * n * M - M ^ 2) :
    famUnion n M (famOf (n := n) (M := M) G) = G := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨r, -, hc⟩ := mem_biUnion.1 hc
    obtain ⟨s, hs1, hs2, rfl⟩ := mem_verts.1 hc
    exact (mem_levelSet.1 (cell_pathOf hMn hG hcard r hs1 hs2)).1
  · intro hc
    have hrk := rk_lt hG hc
    obtain ⟨t, ht⟩ : ∃ t : Fin M, t.val = rk G c := ⟨⟨rk G c, hrk⟩, rfl⟩
    have hct : c ∈ levelSet G t := mem_levelSet.2 ⟨hc, ht.symm⟩
    have hlev := level_mem_Icc hG hct
    refine mem_biUnion.2 ⟨t, mem_univ _, mem_verts.2 ⟨c.1 + c.2, hlev.1, hlev.2, ?_⟩⟩
    have hp := pathOf_eq (n := n) hct (s := c.1 + c.2) (by omega)
    show (pathOf n G t (c.1 + c.2), c.1 + c.2 - pathOf n G t (c.1 + c.2)) = c
    rw [hp]
    ext
    · rfl
    · simp

open Classical in
/-- **Maximum faces of the diagonal complex are families of non-intersecting paths**
([BC, Proposition 6.4]), in lattice coordinates: the faces of size `2nM - M²` correspond
bijectively to the families of vertex-disjoint paths from `(r, 0)` to `(n - 1, n - 1 - r)`. -/
theorem card_maxLFaces (hMn : M ≤ n) :
    ((fams (src M) (snk n M)).filter fun x => ¬ Bad (src M) (snk n M) x).card =
      ((box n).powerset.filter fun G => LFace n M G ∧ G.card = 2 * n * M - M ^ 2).card := by
  refine card_bij (fun x _ => famUnion n M x) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx
    have hf := lface_famUnion_NI hMn hx.1 hx.2
    refine mem_filter.2 ⟨mem_powerset.2 fun c hc => ?_, hf, card_famUnion_NI hMn hx.1 hx.2⟩
    have := hf.1 c hc
    exact mem_product.2 ⟨mem_range.2 this.1, mem_range.2 this.2⟩
  · intro x hx x' hx' h
    exact famUnion_injOn hMn (mem_coe.2 hx) (mem_coe.2 hx') h
  · intro G hG
    rw [mem_filter] at hG
    exact ⟨famOf G, mem_filter.2 ⟨famOf_mem hMn hG.2.1 hG.2.2, famOf_not_bad hMn hG.2.1 hG.2.2⟩,
      famUnion_famOf hMn hG.2.1 hG.2.2⟩

end Count

end ZetaLis.LGV
