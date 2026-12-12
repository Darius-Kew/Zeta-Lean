import ZetaLis.T2.Network

/-!
# From centrally symmetric `k`-triangulations to subwords of `(s_0 ⋯ s_{N-1})^n`

Letters of the word `Q = (s_0 ⋯ s_{N-1})^n` are indexed by `t < n N`, with `t = r N + d` the letter
`s_d` of copy `r`. A subset `G` of the letters defines the product `wprodG G` of its letters in
order. For a centrally symmetric `k`-triangulation `U`, the letters `t` whose segment
`[r + d, n + r]` is not in `U` form a set `gU U` of `N²` letters with product `w_0`, and `U` is
determined by `gU U` (`natCard_csTri_le`).
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {U : Finset (Seg n)}

/-- The letter at index `t` of `Q`, if it belongs to `G`. -/
noncomputable def letterAt {N : ℕ} (G : Finset (Fin (n * N))) (t : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  by classical exact if h : t < n * N then (if (⟨t, h⟩ : Fin (n * N)) ∈ G then tau N (t % N) else 1)
    else 1

/-- The product of the letters of `G`, in the order of `Q`. -/
noncomputable def wprodG {N : ℕ} (G : Finset (Fin (n * N))) : Equiv.Perm (Fin (2 * N)) :=
  ((List.range (n * N)).map (letterAt G)).prod

/-- The segment of the letter `t = r N + d`: `[r + d, n + r]`. -/
def segOf (N t : ℕ) : Fin (2 * n) × Fin (2 * n) := (vtx (t / N + t % N), vtx (n + t / N))

variable (U) in
open Classical in
/-- The letters whose segment is not in `U`. -/
noncomputable def gU (N : ℕ) : Finset (Fin (n * N)) :=
  univ.filter fun t => ¬ InE U (segOf N t.val)

lemma prod_range_mul {M : Type*} [Monoid M] (f : ℕ → M) (a N : ℕ) :
    ((List.range (a * N)).map f).prod =
      ((List.range a).map fun r => ((List.range N).map fun d => f (r * N + d)).prod).prod := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) * N = a * N + N by ring, List.range_add, List.map_append, List.prod_append,
      ih, List.range_succ, List.map_append, List.prod_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rfl

/-! ### Letters and segment orbits -/

lemma lift_inj_left {x x' z : Fin (2 * n)} (h : lift x z = lift x' z) : x = x' := by
  have : z - x = z - x' := Fin.ext h
  exact sub_right_injective this

lemma vtx_of_val (y : Fin (2 * n)) : vtx y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)

lemma segOf_mk {N r d : ℕ} (hd : d < N) :
    segOf (n := n) N (r * N + d) = (vtx (r + d), vtx (n + r)) := by
  have h1 : (r * N + d) / N = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have h2 : (r * N + d) % N = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  unfold segOf
  rw [h1, h2]

lemma segOf_lift {N : ℕ} (hN : N + k = n) (t : Fin (n * N)) :
    lift (segOf (n := n) N t.val).1 (segOf N t.val).2 = n - t.val % N := by
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd t.isLt (by simp)
    · exact h
  have hd := Nat.mod_lt t.val hN0
  have hr : t.val / N < n := Nat.div_lt_of_lt_mul (calc t.val < n * N := t.isLt
    _ = N * n := Nat.mul_comm _ _)
  unfold segOf
  rw [lift_vtx (by omega) (by omega)]
  omega

lemma segOf_ne {N : ℕ} (hN : N + k = n) (t : Fin (n * N)) :
    (segOf (n := n) N t.val).1 ≠ (segOf N t.val).2 := by
  intro e
  have := segOf_lift hN t
  rw [e, lift_self] at this
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact absurd t.isLt (by simp)
  have := Nat.mod_lt t.val hN0
  omega

lemma segOf_not_short {N : ℕ} (hN : N + k = n) (t : Fin (n * N)) :
    ¬ IsShort k (toSeg (segOf (n := n) N t.val)) := by
  rw [not_isShort_iff (segOf_ne hN t), segOf_lift hN t]
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; exact absurd t.isLt (by simp)
  have := Nat.mod_lt t.val hN0
  omega

/-- Every relevant segment is the segment of a letter, or its half-turn. -/
lemma exists_letter {N : ℕ} (hN : N + k = n) (s : Seg n) (hs : ¬ IsShort k s) :
    ∃ t : Fin (n * N), toSeg (segOf N t.val) = s ∨ rhoSeg (toSeg (segOf N t.val)) = s := by
  have key : ∀ x y : Fin (2 * n), n ≤ y.val → k < lift x y → lift x y ≤ n →
      ∃ t : Fin (n * N), segOf N t.val = (x, y) := by
    intro x y hy h1 h2
    refine ⟨⟨(y.val - n) * N + (n - lift x y), ?_⟩, ?_⟩
    · have := y.isLt
      have h3 : y.val - n + 1 ≤ n := by omega
      have h4 : n - lift x y < N := by omega
      calc (y.val - n) * N + (n - lift x y) < (y.val - n) * N + N := by omega
        _ = (y.val - n + 1) * N := by ring
        _ ≤ n * N := Nat.mul_le_mul_right _ h3
    · simp only
      rw [segOf_mk (by omega)]
      have ey : vtx (n := n) (n + (y.val - n)) = y := by
        rw [show n + (y.val - n) = y.val by omega, vtx_of_val]
      have hl : lift (vtx (n := n) ((y.val - n) + (n - lift x y))) (vtx (n + (y.val - n))) =
          lift x y := by
        rw [lift_vtx (by omega) (by have := y.isLt; omega)]; omega
      rw [ey] at hl ⊢
      rw [lift_inj_left hl]
  have key2 : ∀ x y : Fin (2 * n), x ≠ y → k < lift x y → lift x y ≤ n →
      ∃ t : Fin (n * N), toSeg (segOf N t.val) = toSeg (x, y) ∨
        rhoSeg (toSeg (segOf N t.val)) = toSeg (x, y) := by
    intro x y hxy h1 h2
    rcases Nat.lt_or_ge y.val n with hy | hy
    · have hy' : n ≤ (rho y).val := by rw [rho_val, if_pos hy]; omega
      obtain ⟨t, ht⟩ := key (rho x) (rho y) hy' (by rwa [lift_rho]) (by rwa [lift_rho])
      refine ⟨t, Or.inr ?_⟩
      rw [ht, toSeg_rho hxy]
      exact rhoSeg_rhoSeg _
    · obtain ⟨t, ht⟩ := key x y hy h1 h2
      exact ⟨t, Or.inl (by rw [ht])⟩
  have hab := ends_ne s
  rw [← toSeg_ends s] at hs ⊢
  obtain ⟨h1, h2⟩ := (not_isShort_iff hab).1 hs
  have hsum := lift_add_lift_eq hab
  rcases Nat.lt_or_ge n (lift (ends s).1 (ends s).2) with h | h
  · obtain ⟨t, ht⟩ := key2 (ends s).2 (ends s).1 hab.symm (by omega) (by omega)
    rw [← toSeg_swap (ends s)]
    exact ⟨t, ht⟩
  · exact key2 _ _ hab h1 h

/-- The orbit of the segment of a letter. -/
noncomputable def theta (N : ℕ) (t : Fin (n * N)) : SegOrbit n := orbitOf (toSeg (segOf N t.val))

lemma isShortOrbit_orbitOf {s : Seg n} : IsShortOrbit k (orbitOf s) ↔ IsShort k s := by
  constructor
  · intro h
    exact h.isShort s (mem_orbit_self s)
  · intro h
    exact ⟨s, mem_orbit_self s, h⟩

lemma orbitOf_rhoSeg (s : Seg n) : orbitOf (rhoSeg s) = orbitOf s :=
  Subtype.ext (orbit_rhoSeg s)

open Classical in
lemma card_nonShortOrbits (hkn : k < n) :
    (univ.filter fun o : SegOrbit n => ¬ IsShortOrbit k o).card = n * n - n * k := by
  classical
  have h1 : (univ.filter fun o : SegOrbit n => IsShortOrbit k o) = shortOrbits n k := by
    ext o
    rw [mem_filter, mem_shortOrbits hkn]
    simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (SegOrbit n)))
    (fun o => IsShortOrbit k o)
  rw [h1, card_shortOrbits hkn, card_univ,
    ← Fintype.card_of_bijective (phi_bijective (n := n)), Fintype.card_prod,
    Fintype.card_fin] at h2
  omega

open Classical in
lemma image_theta {N : ℕ} (hN : N + k = n) :
    (univ : Finset (Fin (n * N))).image (theta N) =
      univ.filter fun o : SegOrbit n => ¬ IsShortOrbit k o := by
  classical
  ext o
  rw [mem_image, mem_filter]
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨mem_univ _, by rw [theta, isShortOrbit_orbitOf]; exact segOf_not_short hN t⟩
  · rintro ⟨-, ho⟩
    obtain ⟨_, s, rfl⟩ := o
    have hs : ¬ IsShort k s := fun h => ho ⟨s, mem_orbit_self s, h⟩
    obtain ⟨t, ht | ht⟩ := exists_letter hN s hs
    · exact ⟨t, mem_univ _, by rw [theta, ht]; rfl⟩
    · exact ⟨t, mem_univ _, by rw [theta, ← orbitOf_rhoSeg, ht]; rfl⟩

lemma theta_injective {N : ℕ} (hkn : k < n) (hN : N + k = n) :
    Function.Injective (theta (n := n) N) := by
  classical
  have hc := card_nonShortOrbits (n := n) hkn
  rw [← image_theta hN] at hc
  have : (univ : Finset (Fin (n * N))).card = n * n - n * k := by
    rw [card_univ, Fintype.card_fin]
    rw [← hN]; ring_nf; omega
  intro a b hab
  have hinj := card_image_iff.1 (hc.trans this.symm)
  exact hinj (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab

section Inject

variable (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n) {N : ℕ} (hN : N + k = n)
include hU hk hkn hN

lemma wprodG_gU : wprodG (gU U N) = prefProdU U N n := by
  unfold wprodG prefProdU copyProdU
  rw [prod_range_mul]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [List.mem_range] at hd
  have h1 : (r * N + d) / N = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have h2 : (r * N + d) % N = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  have hlt : r * N + d < n * N := by nlinarith
  classical
  unfold letterAt letterU gU segOf
  rw [dif_pos hlt]
  simp only [mem_filter, mem_univ, true_and, h1, h2]
  split_ifs <;> rfl

/-- **The duality, in terms of letter sets.** -/
theorem wprodG_gU_eq_rev : wprodG (gU U N) = Fin.revPerm := by
  rw [wprodG_gU hU hk hkn hN, prefProdU_eq_rev hU hk hkn hN]

end Inject

lemma short_mem (hU : IsCSTriangulation k U) (hkn : k < n) {s : Seg n} (hs : IsShort k s) :
    s ∈ U := by
  have hT : IsKTri k U := ⟨hU.2.1, hU.2.2⟩
  rw [← toSeg_ends s] at hs ⊢
  rcases (isShort_toSeg_iff (ends_ne s)).1 hs with h | h
  · exact (inE_of_short hT hkn (ends_ne s) h).2
  · rw [← toSeg_swap]
    exact (inE_of_short hT hkn (ends_ne s).symm h).2

lemma mem_iff_of_letter (hρ : IsRhoInvariant U) {N : ℕ} {s : Seg n} {t : Fin (n * N)}
    (h : toSeg (segOf N t.val) = s ∨ rhoSeg (toSeg (segOf N t.val)) = s) :
    s ∈ U ↔ toSeg (segOf N t.val) ∈ U := by
  rcases h with h | h
  · rw [h]
  · rw [← h]
    exact ⟨fun h' => by have := hρ _ h'; rwa [rhoSeg_rhoSeg] at this, fun h' => hρ _ h'⟩

open Classical in
lemma card_letters_mem (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n) {N : ℕ}
    (hN : N + k = n) :
    (univ.filter fun t : Fin (n * N) => InE U (segOf N t.val)).card = k * N := by
  have hinj := theta_injective (n := n) hkn hN
  have himg : (univ.filter fun t : Fin (n * N) => InE U (segOf N t.val)).image (theta N) =
      (relSegs k U).image orbitOf := by
    ext o
    rw [mem_image, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_filter] at ht
      exact ⟨_, mem_relSegs.2 ⟨ht.2.2, segOf_not_short hN t⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsU, hsh⟩ := mem_relSegs.1 hs
      obtain ⟨t, ht⟩ := exists_letter hN s hsh
      refine ⟨t, mem_filter.2 ⟨mem_univ _, segOf_ne hN t,
        (mem_iff_of_letter hU.1 ht).1 hsU⟩, ?_⟩
      rcases ht with ht | ht
      · rw [theta, ht]
      · rw [theta, ← ht, orbitOf_rhoSeg]
  rw [← card_image_of_injective _ hinj, himg, card_relOrbits hU hk hkn]
  rw [← hN, Nat.add_sub_cancel]

lemma card_gU (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n) {N : ℕ}
    (hN : N + k = n) : (gU U N).card = N * N := by
  classical
  have h1 := card_letters_mem hU hk hkn hN
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n * N))))
    (fun t => InE U (segOf N t.val))
  rw [h1, card_univ, Fintype.card_fin] at h2
  have e : gU U N = univ.filter fun t : Fin (n * N) => ¬ InE U (segOf N t.val) := by
    unfold gU
    congr
  rw [e]
  have h3 : n * N = N * N + k * N := by rw [← hN]; ring
  omega

lemma gU_injective {U U' : Finset (Seg n)} (hU : IsCSTriangulation k U)
    (hU' : IsCSTriangulation k U') (hkn : k < n) {N : ℕ} (hN : N + k = n)
    (h : gU U N = gU U' N) : U = U' := by
  classical
  have key : ∀ t : Fin (n * N), InE U (segOf N t.val) ↔ InE U' (segOf N t.val) := by
    intro t
    have := congrArg (fun G => t ∈ G) h
    simp only [gU, mem_filter, mem_univ, true_and, eq_iff_iff, not_iff_not] at this
    exact this
  have sub : ∀ {V V' : Finset (Seg n)}, IsCSTriangulation k V → IsCSTriangulation k V' →
      (∀ t : Fin (n * N), InE V (segOf N t.val) → InE V' (segOf N t.val)) → V ⊆ V' := by
    intro V V' hV hV' hk' s hs
    by_cases hsh : IsShort k s
    · exact short_mem hV' hkn hsh
    · obtain ⟨t, ht⟩ := exists_letter hN s hsh
      have h1 := (mem_iff_of_letter hV.1 ht).1 hs
      have h2 := hk' t ⟨segOf_ne hN t, h1⟩
      exact (mem_iff_of_letter hV'.1 ht).2 h2.2
  exact Subset.antisymm (sub hU hU' fun t => (key t).1) (sub hU' hU fun t => (key t).2)

/-- **Step (A) of the plan for (T2).** The number of centrally symmetric `k`-triangulations of the
`2n`-gon is at most the number of sets of `N²` letters of `(s_0 ⋯ s_{N-1})^n` (`N = n - k`) whose
product is the longest element of `B_N`. -/
theorem natCard_csTri_le (hk : 1 ≤ k) (hkn : k < n) {N : ℕ} (hN : N + k = n) :
    Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} ≤
      ((univ : Finset (Finset (Fin (n * N)))).filter fun G =>
        G.card = N * N ∧ wprodG G = Fin.revPerm).card := by
  classical
  let S := (univ : Finset (Finset (Fin (n * N)))).filter fun G =>
    G.card = N * N ∧ wprodG G = Fin.revPerm
  let f : {U : Finset (Seg n) // IsCSTriangulation k U} → S := fun U =>
    ⟨gU U.1 N, mem_filter.2 ⟨mem_univ _, card_gU U.2 hk hkn hN,
      wprodG_gU_eq_rev U.2 hk hkn hN⟩⟩
  have hf : Function.Injective f := by
    intro U U' h
    exact Subtype.ext (gU_injective U.2 U'.2 hkn hN (congrArg Subtype.val h))
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] at this
  exact this

end ZetaLis.KStar
