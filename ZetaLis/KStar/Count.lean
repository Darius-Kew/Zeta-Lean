import ZetaLis.KStar.Sides

/-!
# Counting stars (towards (T1))

Every relevant angle of a `k`-triangulation lies in exactly one star ([PS, Theorem 4.1]), so the
number of relevant angles is `(2k+1)` times the number of stars.
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

/-! ### Short chords and angles containing a point -/

lemma ne_of_lift_pos {x y : Fin (2 * n)} (h : 0 < lift x y) : x ≠ y := by
  rintro rfl
  rw [lift_self] at h
  exact lt_irrefl _ h

lemma lift_add_fin (x c : Fin (2 * n)) : lift x (x + c) = c.val := by
  simp [lift]

/-- Chords of length at most `k` lie in every `k`-triangulation. -/
lemma inE_of_short (hT : IsKTri k T) (hkn : k < n) {x y : Fin (2 * n)} (hxy : x ≠ y)
    (h : lift x y ≤ k) : InE T (x, y) := by
  refine ⟨hxy, ?_⟩
  by_contra hs
  apply hT.2 _ hs
  intro C hC hcross
  by_cases hsC : toSeg (x, y) ∈ C
  · exact card_le_of_isShort hkn hcross hsC ⟨x, y, toSeg_val hxy, h⟩
  · refine hT.1 C (fun t ht => ?_) hcross
    rcases mem_insert.1 (hC ht) with h' | h'
    · exact absurd (h' ▸ ht) hsC
    · exact h'

/-- The vertex `k` steps after `x`, and the one `k` steps before it, are neighbours of `x`. -/
lemma inE_add_k (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) (x : Fin (2 * n)) :
    InE T (x, x + ⟨k, by omega⟩) ∧ InE T (x, x + ⟨2 * n - k, by omega⟩) := by
  have h1 := lift_add_fin x ⟨k, by omega⟩
  have h2 := lift_add_fin x ⟨2 * n - k, by omega⟩
  simp only at h1 h2
  constructor
  · exact inE_of_short hT hkn (ne_of_lift_pos (by omega)) (by omega)
  · have hne : x ≠ x + ⟨2 * n - k, by omega⟩ := ne_of_lift_pos (by omega)
    have := lift_add_lift_eq hne
    exact inE_swap (inE_of_short hT hkn hne.symm (by omega))

/-- **The angle of `T` at `r` containing a point `t`.** -/
lemma exists_angle (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {r t : Fin (2 * n)}
    (ht1 : k < lift r t) (ht2 : lift r t + k < 2 * n) (hnot : ¬ InE T (r, t)) :
    ∃ w u, IsAngle T r w u ∧ lift r w < lift r t ∧ lift r t < lift r u ∧ k ≤ lift r w ∧
      lift r u + k ≤ 2 * n := by
  classical
  obtain ⟨hp, hm⟩ := inE_add_k hT hk hkn r
  have lp := lift_add_fin r ⟨k, by omega⟩
  have lm := lift_add_fin r ⟨2 * n - k, by omega⟩
  simp only at lp lm
  obtain ⟨w, hw, hwmax⟩ :=
    (univ.filter fun x => InE T (r, x) ∧ lift r x < lift r t).exists_max_image (lift r)
      ⟨_, mem_filter.2 ⟨mem_univ _, hp, by omega⟩⟩
  obtain ⟨u, hu, humin⟩ :=
    (univ.filter fun x => InE T (r, x) ∧ lift r t < lift r x).exists_min_image (lift r)
      ⟨_, mem_filter.2 ⟨mem_univ _, hm, by omega⟩⟩
  rw [mem_filter] at hw hu
  have hwk := hwmax _ (mem_filter.2 ⟨mem_univ _, hp, by omega⟩)
  have hum := humin _ (mem_filter.2 ⟨mem_univ _, hm, by omega⟩)
  refine ⟨w, u, ⟨hw.2.1, hu.2.1, by omega, fun x h1 h2 hx => ?_⟩, hw.2.2, hu.2.2, by omega,
    by omega⟩
  rcases lt_trichotomy (lift r x) (lift r t) with h | h | h
  · have := hwmax x (mem_filter.2 ⟨mem_univ _, hx, h⟩)
    omega
  · rw [lift_inj] at h
    exact hnot (h ▸ hx)
  · have := humin x (mem_filter.2 ⟨mem_univ _, hx, h⟩)
    omega

/-- A chord of `T` from `v` of length at least `k`, not the last one before `v - k`, is the first
edge of a relevant angle. -/
lemma exists_next (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {v w : Fin (2 * n)}
    (hw : InE T (v, w)) (h2 : lift v w + k < 2 * n) :
    ∃ u, IsAngle T v w u ∧ lift v u + k ≤ 2 * n := by
  classical
  have hm := (inE_add_k hT hk hkn v).2
  have lm := lift_add_fin v ⟨2 * n - k, by omega⟩
  simp only at lm
  obtain ⟨u, hu, humin⟩ :=
    (univ.filter fun x => InE T (v, x) ∧ lift v w < lift v x).exists_min_image (lift v)
      ⟨_, mem_filter.2 ⟨mem_univ _, hm, by omega⟩⟩
  rw [mem_filter] at hu
  have hum := humin _ (mem_filter.2 ⟨mem_univ _, hm, by omega⟩)
  refine ⟨u, ⟨hw, hu.2.1, hu.2.2, fun x h1 h2 hx => ?_⟩, by omega⟩
  have := humin x (mem_filter.2 ⟨mem_univ _, hx, h1⟩)
  omega

/-! ### Angle sets of stars -/

variable (k) in
/-- The angles `(L i, L (i + k))` of a star (vertex, first edge). -/
def angSet (L : ℕ → Fin (2 * n)) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  (range (2 * k + 1)).image fun i => (L i, L (i + k))

lemma mem_angSet {L : ℕ → Fin (2 * n)} (hp : Per k L) {v w : Fin (2 * n)} :
    (v, w) ∈ angSet k L ↔ ∃ i, L i = v ∧ L (i + k) = w := by
  unfold angSet
  rw [mem_image]
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i, (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨i % (2 * k + 1), mem_range.2 (Nat.mod_lt _ (by omega)), Prod.ext ?_ ?_⟩
    · rw [← h1]
      exact hp.congr (Nat.mod_mod _ _)
    · rw [← h2]
      exact hp.congr (Nat.mod_add_mod _ _ _)

lemma CircOrd.inj {L : ℕ → Fin (2 * n)} (hc : CircOrd k L) {i j : ℕ} (hi : i ≤ 2 * k)
    (hj : j ≤ 2 * k) (h : L i = L j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have := hc i j hij hj
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact hij
  · have := hc j i hij hi
    rw [h] at this
    exact absurd this (lt_irrefl _)

lemma card_angSet {L : ℕ → Fin (2 * n)} (hc : CircOrd k L) : (angSet k L).card = 2 * k + 1 := by
  unfold angSet
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  rw [coe_range, Set.mem_Iio] at hi hj
  exact hc.inj (by omega) (by omega) (Prod.ext_iff.1 h).1

lemma angSet_rotate {L : ℕ → Fin (2 * n)} (hp : Per k L) (c : ℕ) :
    angSet k (fun i => L (i + c)) = angSet k L := by
  ext ⟨v, w⟩
  rw [mem_angSet (hp.add c), mem_angSet hp]
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨i + c, h1, by rw [show i + c + k = i + k + c by omega]; exact h2⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(i + 2 * k * c) % (2 * k + 1), ?_, ?_⟩
    · show L (_ + c) = v
      rw [← h1]
      have := hp.congr (mod_rot k c i 0)
      simpa using this
    · show L (_ + k + c) = w
      rw [← h2]
      exact hp.congr (mod_rot k c i k)

/-- Stars sharing an angle have the same angles. -/
lemma angSet_eq (hT : NoCrossing k T) {L L' : ℕ → Fin (2 * n)} (h : IsStar k T L)
    (h' : IsStar k T L') {i j : ℕ} (e0 : L i = L' j) (e1 : L (i + k) = L' (j + k)) :
    angSet k L = angSet k L' := by
  have := IsStar.eq_of_eq hT (h.rotate i) (h'.rotate j) (by simpa using e0)
    (by simpa [Nat.add_comm] using e1)
  rw [← angSet_rotate h.1 i, ← angSet_rotate h'.1 j]
  congr 1
  funext t
  exact this t

/-- Stars with the same angles are rotations of each other. -/
lemma exists_rotate_of_mem {L L' : ℕ → Fin (2 * n)} (hT : NoCrossing k T) (h : IsStar k T L)
    (h' : IsStar k T L') (he : angSet k L = angSet k L') :
    ∃ a, ∀ t, L' t = L (t + a) := by
  have : (L' 0, L' k) ∈ angSet k L := by
    rw [he, mem_angSet h'.1]
    exact ⟨0, rfl, by rw [Nat.zero_add]⟩
  obtain ⟨a, h1, h2⟩ := (mem_angSet h.1).1 this
  refine ⟨a, fun t => (IsStar.eq_of_eq hT (h.rotate a) h' (by simpa using h1)
    (by simpa [Nat.add_comm] using h2) t).symm⟩

lemma strict_lower {ℓ : ℕ → ℕ} {M : ℕ} (hm : ∀ i j, i < j → j ≤ M → ℓ i < ℓ j) :
    ∀ j, j ≤ M → ℓ 0 + j ≤ ℓ j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have := hm j (j + 1) (by omega) hj
    have := ih (by omega)
    omega

lemma strict_upper {ℓ : ℕ → ℕ} {M : ℕ} (hm : ∀ i j, i < j → j ≤ M → ℓ i < ℓ j) :
    ∀ j, j ≤ M → ℓ j + (M - j) ≤ ℓ M := by
  intro j hj
  induction h : M - j generalizing j with
  | zero => rw [show j = M by omega]; simp
  | succ d ih =>
    have := hm j (j + 1) (by omega) (by omega)
    have := ih (j + 1) (by omega) (by omega)
    omega

/-- Angles of stars are relevant. -/
lemma IsStar.rel (hk : 1 ≤ k) {L : ℕ → Fin (2 * n)} (h : IsStar k T L) (i : ℕ) :
    k ≤ lift (L i) (L (i + k)) ∧ lift (L i) (L (i + k + 1)) + k ≤ 2 * n := by
  have hm := pos_vertex h.1 h.2.1 i
  have a1 := strict_lower hm k (by omega)
  have a2 := strict_upper hm (k + 1) (by omega)
  have a3 := lift_lt (L i) (L (2 * k + i))
  simp only [Nat.zero_add, lift_self] at a1
  rw [show k + i = i + k by omega] at a1
  rw [show k + 1 + i = i + k + 1 by omega] at a2
  omega

/-! ### Relevant angles and stars -/

variable (k T) in
/-- The relevant angles of `T`, as pairs (vertex, first edge). -/
noncomputable def RelAng : Finset (Fin (2 * n) × Fin (2 * n)) := by
  classical exact univ.filter fun p =>
    ∃ u, IsAngle T p.1 p.2 u ∧ k ≤ lift p.1 p.2 ∧ lift p.1 u + k ≤ 2 * n

variable (k T) in
/-- The stars of `T`, as sets of angles. -/
noncomputable def Stars : Finset (Finset (Fin (2 * n) × Fin (2 * n))) := by
  classical exact (RelAng k T).powerset.filter fun X => ∃ L, IsStar k T L ∧ X = angSet k L

lemma mem_RelAng {p : Fin (2 * n) × Fin (2 * n)} : p ∈ RelAng k T ↔
    ∃ u, IsAngle T p.1 p.2 u ∧ k ≤ lift p.1 p.2 ∧ lift p.1 u + k ≤ 2 * n := by
  classical
  unfold RelAng
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma angSet_subset (hT : NoCrossing k T) (hk : 1 ≤ k) {L : ℕ → Fin (2 * n)} (h : IsStar k T L) :
    angSet k L ⊆ RelAng k T := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := mem_image.1 hp
  rw [mem_RelAng]
  exact ⟨_, h.isAngle hT i, h.rel hk i⟩

lemma mem_Stars (hT : NoCrossing k T) (hk : 1 ≤ k) {X : Finset (Fin (2 * n) × Fin (2 * n))} :
    X ∈ Stars k T ↔ ∃ L, IsStar k T L ∧ X = angSet k L := by
  classical
  unfold Stars
  rw [mem_filter, mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨L, hL, rfl⟩
    exact ⟨angSet_subset hT hk hL, L, hL, rfl⟩

/-- **Counting angles by stars**: `#(relevant angles) = (2k+1) · #(stars)`. -/
theorem card_relAng (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) :
    (RelAng k T).card = (2 * k + 1) * (Stars k T).card := by
  have hU : RelAng k T = (Stars k T).biUnion id := by
    ext p
    rw [mem_biUnion]
    constructor
    · intro hp
      obtain ⟨u, hA, h1, h2⟩ := mem_RelAng.1 hp
      obtain ⟨L, hL, h0, hk', -⟩ := exists_star hT hk hkn hA h1 h2
      refine ⟨angSet k L, (mem_Stars hT.1 hk).2 ⟨L, hL, rfl⟩, ?_⟩
      show p ∈ angSet k L
      rw [show p = (p.1, p.2) from rfl, mem_angSet hL.1]
      exact ⟨0, h0, by rw [Nat.zero_add]; exact hk'⟩
    · rintro ⟨X, hX, hp⟩
      obtain ⟨L, hL, rfl⟩ := (mem_Stars hT.1 hk).1 hX
      exact angSet_subset hT.1 hk hL hp
  rw [hU, card_biUnion]
  · rw [sum_const_nat (m := 2 * k + 1), Nat.mul_comm]
    intro X hX
    obtain ⟨L, hL, rfl⟩ := (mem_Stars hT.1 hk).1 hX
    exact card_angSet hL.2.1
  · intro X hX Y hY hXY
    obtain ⟨L, hL, rfl⟩ := (mem_Stars hT.1 hk).1 hX
    obtain ⟨L', hL', rfl⟩ := (mem_Stars hT.1 hk).1 hY
    rw [Function.onFun, id, id, disjoint_left]
    rintro ⟨v, w⟩ h1 h2
    obtain ⟨i, e0, e1⟩ := (mem_angSet hL.1).1 h1
    obtain ⟨j, f0, f1⟩ := (mem_angSet hL'.1).1 h2
    exact hXY (angSet_eq hT.1 hL hL' (e0.trans f0.symm) (e1.trans f1.symm))

/-! ### Gaps and vertices -/

lemma lift_flip {x y t : Fin (2 * n)} (h1 : 0 < lift x t) (h2 : lift x t < lift x y) :
    lift t y < lift t x := by
  rw [lift_base x t y, lift_base x t x, lift_self, if_pos h2.le, if_neg (by omega)]
  have := lift_lt x y
  omega

/-- A point in a gap of a star is not a vertex of it. -/
lemma not_vertex_of_inGap (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hp : Per k S) (hc : CircOrd k S)
    {b : ℕ} {t : Fin (2 * n)} (hg : InGap k S b t) (j : ℕ) : S j ≠ t := by
  obtain ⟨hm, h0, -⟩ := pos_gap hk hp hc hg (c := b + k + 1) rfl
  intro e
  have hi := Nat.mod_lt (j + 2 * k * (b + k + 1)) (show 0 < 2 * k + 1 by omega)
  have e' := hp.congr (mod_rot k (b + k + 1) j 0)
  simp only [Nat.add_zero] at e'
  have := lt_of_lt_of_le h0 (mono_le hk hm (Nat.zero_le _)
    (show (j + 2 * k * (b + k + 1)) % (2 * k + 1) ≤ 2 * k by omega))
  rw [e', e, lift_self] at this
  exact lt_irrefl _ this

/-- **A point lies in at most one gap of a star.** -/
lemma inGap_unique (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hp : Per k S) (hc : CircOrd k S)
    {b b' : ℕ} {t : Fin (2 * n)} (hg : InGap k S b t) (hg' : InGap k S b' t) : S b = S b' := by
  obtain ⟨hm, -, hb⟩ := pos_gap hk hp hc hg (c := b + k + 1) rfl
  have hj := Nat.mod_lt (b' + k + 2 * k * (b + k + 1)) (show 0 < 2 * k + 1 by omega)
  have ej := mod_rot k (b + k + 1) (b' + k) 0
  simp only [Nat.add_zero] at ej
  generalize (b' + k + 2 * k * (b + k + 1)) % (2 * k + 1) = j at hj ej
  have e1 : S (j + (b + k + 1)) = S (b' + k) := hp.congr ej
  have e2 : S (j + 1 + (b + k + 1)) = S (b' + k + 1) := hp.congr (by
    rw [show j + 1 + (b + k + 1) = j + (b + k + 1) + 1 by omega]
    exact Nat.ModEq.add_right 1 ej)
  have hflip := (inGap_iff_arc hp hc hk t).1 hg'
  have hf := lift_flip hflip.1 hflip.2
  rw [← e1, ← e2] at hf
  rcases Nat.lt_or_ge j (2 * k) with h | h
  · exact absurd (hm j (j + 1) (by omega) (by omega)) (not_lt.2 hf.le)
  · have hj2 : j = 2 * k := by omega
    subst hj2
    rw [← hb]
    apply hp.congr
    have := Nat.ModEq.add_right (k + 1) ej
    rw [show 2 * k + (b + k + 1) + (k + 1) = (k + (b + k + 1)) + (2 * k + 1) by omega,
      show b' + k + (k + 1) = b' + (2 * k + 1) by omega] at this
    simpa [Nat.ModEq, Nat.add_mod_right] using this

variable (k) in
/-- The vertex set of a star. -/
def vert (S : ℕ → Fin (2 * n)) : Finset (Fin (2 * n)) := (range (2 * k + 1)).image S

lemma mem_vert {S : ℕ → Fin (2 * n)} (hp : Per k S) {x : Fin (2 * n)} :
    x ∈ vert k S ↔ ∃ j, S j = x := by
  unfold vert
  rw [mem_image]
  constructor
  · rintro ⟨j, -, h⟩
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨j % (2 * k + 1), mem_range.2 (Nat.mod_lt _ (by omega)),
      by rw [← h]; exact hp.congr (Nat.mod_mod _ _)⟩

lemma card_vert {S : ℕ → Fin (2 * n)} (hc : CircOrd k S) : (vert k S).card = 2 * k + 1 := by
  unfold vert
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  rw [coe_range, Set.mem_Iio] at hi hj
  exact hc.inj (by omega) (by omega) h

/-- For a vertex `r` outside a star `S`, a star whose angle at `r` contains the gap vertex of
`S` ([PS, Corollary 4.3 (1)]). -/
lemma exists_star_bisector (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {S : ℕ → Fin (2 * n)}
    (hS : IsStar k T S) {r : Fin (2 * n)} (hr : ∀ j, S j ≠ r) :
    ∃ R : ℕ → Fin (2 * n), ∃ b, IsStar k T R ∧ R 0 = r ∧ InGap k R 0 (S b) ∧ InGap k S b r := by
  obtain ⟨b, hg⟩ := exists_inGap hk hS.1 hS.2.1 hr
  obtain ⟨hm, h0, hb⟩ := pos_gap hk hS.1 hS.2.1 hg (c := b + k + 1) rfl
  have a1 := strict_lower hm k (by omega)
  have a2 := strict_upper hm k (by omega)
  have a3 := lift_lt r (S (2 * k + (b + k + 1)))
  rw [hb] at a1 a2
  have hnot : ¬ InE T (r, S b) := fun h => (hS.isAngle hT.1 b).2.2.2 r hg.1 hg.2 (inE_swap h)
  obtain ⟨w, u, hA, hw, hu, h1, h2⟩ :=
    exists_angle hT hk hkn (t := S b) (by omega) (by omega) hnot
  obtain ⟨L, hL, e0, ek, ek1⟩ := exists_star hT hk hkn hA h1 h2
  refine ⟨L, b, hL, e0, ?_, hg⟩
  show lift (L 0) (L (0 + k)) < lift (L 0) (S b) ∧ lift (L 0) (S b) < lift (L 0) (L (0 + k + 1))
  rw [Nat.zero_add, e0, ek, ek1]
  exact ⟨hw, hu⟩

/-- **The number of stars** ([PS, Corollary 4.4]): a `k`-triangulation of the `2n`-gon has
`2n - 2k` stars. Fixing one star `S`, the vertices outside `S` correspond to the other stars
through their common bisectors with `S`. -/
theorem card_stars (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {S : ℕ → Fin (2 * n)}
    (hS : IsStar k T S) : (Stars k T).card = 2 * n - 2 * k := by
  classical
  have hX₀ : angSet k S ∈ Stars k T := (mem_Stars hT.1 hk).2 ⟨S, hS, rfl⟩
  have hex : ∀ r, (∀ j, S j ≠ r) → ∃ R : ℕ → Fin (2 * n), ∃ b, IsStar k T R ∧ R 0 = r ∧
      InGap k R 0 (S b) ∧ InGap k S b r := fun r hr => exists_star_bisector hT hk hkn hS hr
  choose Rf bf hRf using hex
  have hr : ∀ r ∈ univ \ vert k S, ∀ j, S j ≠ r := fun r hr j e =>
    (mem_sdiff.1 hr).2 ((mem_vert hS.1).2 ⟨j, e⟩)
  have key : (univ \ vert k S).card = ((Stars k T).erase (angSet k S)).card := by
    refine card_bij (fun r hr' => angSet k (Rf r (hr r hr'))) ?_ ?_ ?_
    · intro r hr'
      obtain ⟨hR, h0, -, -⟩ := hRf r (hr r hr')
      refine mem_erase.2 ⟨fun he => ?_, (mem_Stars hT.1 hk).2 ⟨_, hR, rfl⟩⟩
      have hmem : (Rf r (hr r hr') 0, Rf r (hr r hr') k) ∈ angSet k S := by
        rw [← he, mem_angSet hR.1]
        exact ⟨0, rfl, by rw [Nat.zero_add]⟩
      obtain ⟨j, hj, -⟩ := (mem_angSet hS.1).1 hmem
      exact hr r hr' j (hj.trans h0)
    · intro r₁ h₁ r₂ h₂ he
      obtain ⟨hR₁, e₁, g₁, g₁'⟩ := hRf r₁ (hr r₁ h₁)
      obtain ⟨hR₂, e₂, g₂, g₂'⟩ := hRf r₂ (hr r₂ h₂)
      obtain ⟨a, ha⟩ := exists_rotate_of_mem hT.1 hR₁ hR₂ he
      have g3 : InGap k (Rf r₁ (hr r₁ h₁)) a (S (bf r₂ (hr r₂ h₂))) :=
        InGap.of_eq (L := Rf r₂ (hr r₂ h₂)) (i := 0) (by rw [ha 0, Nat.zero_add])
          (by rw [ha, Nat.zero_add, Nat.add_comm]) (by rw [ha, Nat.zero_add,
            show k + 1 + a = a + k + 1 by omega]) g₂
      have g4 : InGap k S (bf r₂ (hr r₂ h₂)) (Rf r₁ (hr r₁ h₁) a) := by
        rw [← Nat.zero_add a, ← ha 0, e₂]
        exact g₂'
      have := (bisector_unique' hT.1 hk hR₁ hS g₁ (by rw [e₁]; exact g₁') g3 g4).1
      rw [← Nat.zero_add a, ← ha 0, e₁, e₂] at this
      exact this.symm
    · intro X hX
      obtain ⟨hne, hX⟩ := mem_erase.1 hX
      obtain ⟨R, hR, rfl⟩ := (mem_Stars hT.1 hk).1 hX
      rcases exists_bisector hT.1 hk hR hS with ⟨i, j, e0, e1⟩ | ⟨a, b, g1, g2⟩
      · exact absurd (angSet_eq hT.1 hR hS e0 e1) hne
      have hra : R a ∈ univ \ vert k S := mem_sdiff.2 ⟨mem_univ _, fun h => by
        obtain ⟨j, hj⟩ := (mem_vert hS.1).1 h
        exact not_vertex_of_inGap hk hS.1 hS.2.1 g2 j hj⟩
      refine ⟨R a, hra, ?_⟩
      obtain ⟨hR', e0, g3, g4⟩ := hRf (R a) (hr _ hra)
      set R' := Rf (R a) (hr _ hra)
      have hSb := inGap_unique hk hS.1 hS.2.1 g2 g4
      rw [← hSb] at g3
      have hA := hR.isAngle hT.1 a
      have hA' := hR'.isAngle hT.1 0
      rw [e0, Nat.zero_add] at hA'
      unfold InGap at g1 g3
      rw [e0, Nat.zero_add] at g3
      rcases IsAngle.disj hA hA' with ⟨e1, -⟩ | h | h
      · exact (angSet_eq hT.1 hR hR' (i := a) (j := 0) e0.symm
          (by rw [Nat.zero_add]; exact e1)).symm
      · omega
      · omega
  rw [card_univ_diff, Fintype.card_fin, card_vert hS.2.1,
    card_erase_of_mem hX₀] at key
  have := card_pos.2 ⟨_, hX₀⟩
  omega

/-! ### Relevant angles and relevant edges -/

lemma mem_relAng_iff (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) {p : Fin (2 * n) × Fin (2 * n)} :
    p ∈ RelAng k T ↔ InE T p ∧ k ≤ lift p.1 p.2 ∧ lift p.1 p.2 + k < 2 * n := by
  rw [mem_RelAng]
  constructor
  · rintro ⟨u, hA, h1, h2⟩
    exact ⟨hA.1, h1, by have := hA.2.2.1; omega⟩
  · rintro ⟨hE, h1, h2⟩
    obtain ⟨u, hA, hu⟩ := exists_next hT hk hkn hE h2
    exact ⟨u, hA, h1, hu⟩

/-- A chord is short iff one of its two arcs has length at most `k`. -/
lemma isShort_toSeg_iff {p : Fin (2 * n) × Fin (2 * n)} (hp : p.1 ≠ p.2) :
    IsShort k (toSeg p) ↔ lift p.1 p.2 ≤ k ∨ lift p.2 p.1 ≤ k := by
  constructor
  · rintro ⟨a, b, hab, hk⟩
    rw [toSeg_val hp, Sym2.eq_iff] at hab
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      show (p.2 - p.1).val ≤ k
      rw [h1, h2]
      exact hk
    · right
      show (p.1 - p.2).val ≤ k
      rw [h1, h2]
      exact hk
  · rintro (h | h)
    · exact ⟨p.1, p.2, toSeg_val hp, h⟩
    · exact ⟨p.2, p.1, by rw [toSeg_val hp, Sym2.eq_swap], h⟩

lemma not_isShort_iff {p : Fin (2 * n) × Fin (2 * n)} (hp : p.1 ≠ p.2) :
    ¬ IsShort k (toSeg p) ↔ k < lift p.1 p.2 ∧ lift p.1 p.2 + k < 2 * n := by
  rw [isShort_toSeg_iff hp]
  have := lift_add_lift_eq hp
  omega

/-- The relevant (non-short) segments of `T`. -/
noncomputable def relSegs (k : ℕ) (T : Finset (Seg n)) : Finset (Seg n) := by
  classical exact T.filter fun s => ¬ IsShort k s

lemma mem_relSegs {s : Seg n} : s ∈ relSegs k T ↔ s ∈ T ∧ ¬ IsShort k s := by
  classical
  unfold relSegs
  rw [mem_filter]

/-- Ordered pairs of endpoints of relevant edges: twice as many as relevant edges. -/
lemma card_relPairs :
    (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 ≠ p.2 ∧ toSeg p ∈ relSegs k T).card =
      2 * (relSegs k T).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := toSeg) (t := relSegs k T)
    (fun p hp => (mem_filter.1 hp).2.2)]
  rw [sum_const_nat (m := 2), Nat.mul_comm]
  intro s hs
  have hfib : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 ≠ p.2 ∧
      toSeg p ∈ relSegs k T).filter (fun p => toSeg p = s) = {ends s, (ends s).swap} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hp, -⟩, rfl⟩
      have := (toSeg_eq_iff hp (ends_ne (toSeg p))).1 (toSeg_ends _).symm
      exact this
    · rintro (rfl | rfl)
      · exact ⟨⟨ends_ne s, by rw [toSeg_ends]; exact hs⟩, toSeg_ends s⟩
      · exact ⟨⟨Ne.symm (ends_ne s), by rw [toSeg_swap, toSeg_ends]; exact hs⟩,
          by rw [toSeg_swap, toSeg_ends]⟩
  rw [hfib, card_pair]
  intro h
  exact ends_ne s (congrArg Prod.fst h)

/-- **The number of relevant edges** ([PS, Corollary 4.4]): a `k`-triangulation of the
`2n`-gon has `k (2n - 2k - 1)` relevant (non-short) edges. -/
theorem card_relSegs (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n) :
    (relSegs k T).card = k * (2 * n - 2 * k - 1) := by
  classical
  -- a star exists
  have c0 := lift_add_fin (0 : Fin (2 * n)) ⟨k, by omega⟩
  simp only at c0
  have h0 : ((0 : Fin (2 * n)), (0 : Fin (2 * n)) + ⟨k, by omega⟩) ∈ RelAng k T :=
    (mem_relAng_iff hT hk hkn).2 ⟨(inE_add_k hT hk hkn 0).1, by simp only; omega,
      by simp only; omega⟩
  obtain ⟨u, hA, h1, h2⟩ := mem_RelAng.1 h0
  obtain ⟨S, hS, -, -, -⟩ := exists_star hT hk hkn hA h1 h2
  have hcount := card_relAng hT hk hkn
  rw [card_stars hT hk hkn hS] at hcount
  -- split the relevant angles by the length of the first edge
  have hsplit : RelAng k T = (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      lift p.1 p.2 = k) ∪ (univ.filter fun p : Fin (2 * n) × Fin (2 * n) =>
      p.1 ≠ p.2 ∧ toSeg p ∈ relSegs k T) := by
    ext p
    rw [mem_relAng_iff hT hk hkn, mem_union, mem_filter, mem_filter, mem_relSegs]
    constructor
    · rintro ⟨hE, h1, h2⟩
      rcases Nat.lt_or_ge k (lift p.1 p.2) with h | h
      · exact Or.inr ⟨mem_univ _, hE.1, hE.2, (not_isShort_iff hE.1).2 ⟨h, h2⟩⟩
      · exact Or.inl ⟨mem_univ _, by omega⟩
    · rintro (⟨-, h⟩ | ⟨-, hp, hE, hs⟩)
      · have hp : p.1 ≠ p.2 := ne_of_lift_pos (by omega)
        exact ⟨inE_of_short hT hkn hp (by omega), by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := (not_isShort_iff hp).1 hs
        exact ⟨⟨hp, hE⟩, h1.le, h2⟩
  have hdisj : Disjoint (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => lift p.1 p.2 = k)
      (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => p.1 ≠ p.2 ∧ toSeg p ∈ relSegs k T) := by
    rw [disjoint_filter]
    rintro p - h ⟨hp, hs⟩
    exact (mem_relSegs.1 hs).2 ((isShort_toSeg_iff hp).2 (Or.inl h.le))
  have hK : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => lift p.1 p.2 = k).card = 2 * n := by
    have : (univ.filter fun p : Fin (2 * n) × Fin (2 * n) => lift p.1 p.2 = k) =
        univ.image fun v : Fin (2 * n) => (v, v + ⟨k, by omega⟩) := by
      ext ⟨v, w⟩
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨v, mem_univ _, ?_⟩
        have e : lift v (v + ⟨k, by omega⟩) = k := lift_add_fin v ⟨k, by omega⟩
        have : lift v w = lift v (v + ⟨k, by omega⟩) := by rw [e]; exact h
        rw [lift_inj] at this
        rw [this]
      · rintro ⟨v', -, he⟩
        rw [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨mem_univ _, lift_add_fin _ _⟩
    rw [this, card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).1),
      card_univ, Fintype.card_fin]
  rw [hsplit, card_union_of_disjoint hdisj, hK, card_relPairs] at hcount
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
  rw [show 2 * (k + d + 1) - 2 * k = 2 * d + 2 by omega] at hcount
  rw [show 2 * (k + d + 1) - 2 * k - 1 = 2 * d + 1 by omega]
  nlinarith

end ZetaLis.KStar
