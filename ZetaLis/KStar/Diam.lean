import ZetaLis.KStar.Count

/-!
# Diameters of centrally symmetric `k`-triangulations (towards (T1))

A `ρ`-invariant `k`-triangulation of the `2n`-gon contains exactly `k` diameters. The diameters
of `T` pairwise cross, so there are at most `k`. Conversely, for a diameter `[p, ρ p]` not in
`T`, the star `L_p` whose angle at `p` contains `ρ p` and its half-turn `ρ L_p` have `[p, ρ p]` as
common bisector. By uniqueness of common bisectors the stars `L_p` (`p < n`) and `ρ L_q`
(`q < n`) are pairwise distinct, so `2 · #(missing diameters) ≤ #(stars) = 2n - 2k`.
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {U : Finset (Seg n)}

/-! ### The half-turn on chords and stars -/

lemma lift_rho (x y : Fin (2 * n)) : lift (rho x) (rho y) = lift x y := by
  unfold lift
  rw [rho_sub_rho]

lemma lift_rho_right (x : Fin (2 * n)) : lift x (rho x) = n := by
  unfold lift rho
  rw [add_sub_cancel_left]
  rfl

lemma rho_ne (x : Fin (2 * n)) : rho x ≠ x := fun h => by
  have := lift_rho_right x
  rw [h, lift_self] at this
  exact NeZero.ne n this.symm

lemma toSeg_rho {a b : Fin (2 * n)} (h : a ≠ b) :
    toSeg (rho a, rho b) = rhoSeg (toSeg (a, b)) := by
  apply Subtype.ext
  rw [toSeg_val (show rho a ≠ rho b from fun e => h (rho_injective e))]
  show s(rho a, rho b) = (toSeg (a, b)).1.map rho
  rw [toSeg_val h, Sym2.map_mk]

lemma InE.rho (hρ : IsRhoInvariant U) {e : Fin (2 * n) × Fin (2 * n)} (h : InE U e) :
    InE U (rho e.1, rho e.2) :=
  ⟨fun e' => h.1 (rho_injective e'), by rw [toSeg_rho h.1]; exact hρ _ h.2⟩

lemma IsStar.rho (hρ : IsRhoInvariant U) {L : ℕ → Fin (2 * n)} (h : IsStar k U L) :
    IsStar k U (fun i => rho (L i)) :=
  ⟨fun i => by simp only [h.1 i], fun i j hij hj => by
    simp only [lift_rho]
    exact h.2.1 i j hij hj, fun i => (h.2.2 i).rho hρ⟩

lemma InGap.rho {L : ℕ → Fin (2 * n)} {i : ℕ} {t : Fin (2 * n)} (h : InGap k L i t) :
    InGap k (fun j => rho (L j)) i (rho t) := by
  unfold InGap at *
  simp only [lift_rho]
  exact h

/-- Transport of gaps along a rotation. -/
lemma InGap.rot {L L' : ℕ → Fin (2 * n)} {a : ℕ} (ha : ∀ t, L' t = L (t + a))
    {t : Fin (2 * n)} (h : InGap k L' 0 t) : InGap k L a t :=
  InGap.of_eq (by rw [ha, Nat.zero_add]) (by rw [ha, Nat.zero_add, Nat.add_comm])
    (by rw [ha, Nat.zero_add, show k + 1 + a = a + k + 1 by omega]) h

/-! ### Diameters -/

/-- A `ρ`-invariant segment is a diameter `[a, ρ a]`. -/
lemma diam_ends {s : Seg n} (h : rhoSeg s = s) : (ends s).2 = rho (ends s).1 := by
  have := congrArg Subtype.val h
  rw [show (rhoSeg s).1 = s.1.map rho from rfl, ← mk_ends s, Sym2.map_mk,
    Sym2.eq_iff] at this
  rcases this with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (rho_ne _)
  · exact h1.symm

lemma rhoSeg_diam (a : Fin (2 * n)) : rhoSeg (toSeg (a, rho a)) = toSeg (a, rho a) := by
  rw [← toSeg_rho (rho_ne a).symm, rho_rho, ← toSeg_swap]
  rfl

lemma lift_rho_left (x y : Fin (2 * n)) :
    lift x (rho y) = if lift x y < n then lift x y + n else lift x y - n := by
  have hl := lift_lt x y
  unfold lift rho
  rw [show y + halfN - x = (y - x) + halfN by abel, Fin.val_add]
  show ((y - x).val + n) % (2 * n) = _
  unfold lift at hl
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **Distinct diameters cross.** -/
lemma xc_diam {a a' : Fin (2 * n)} (h1 : a' ≠ a) (h2 : a' ≠ rho a) :
    XC (a, rho a) (a', rho a') ∨ XC (a, rho a) (rho a', a') := by
  have hd := lift_rho_right a
  have hpos : 0 < lift a a' := Nat.pos_of_ne_zero fun h => h1 (lift_eq_zero_iff.1 h)
  have hne : lift a a' ≠ n := fun h => h2 (lift_inj.1 (h.trans hd.symm))
  have hr := lift_rho_left a a'
  have hl := lift_lt a a'
  rcases Nat.lt_or_ge (lift a a') n with h | h
  · rw [if_pos h] at hr
    left
    exact xc_of_lt a (by simp only [lift_self]; omega) (by simp only; omega)
      (by simp only; omega)
  · rw [if_neg (by omega)] at hr
    right
    exact xc_of_lt a (by simp only [lift_self]; omega) (by simp only; omega)
      (by simp only; omega)

/-! ### The number of diameters -/

/-- The common bisector `[L 0, ρ (L 0)]` of `L` and `ρ L` is unique. -/
lemma bisector_rho_unique (hU : NoCrossing k U) (hρ : IsRhoInvariant U) (hk : 1 ≤ k)
    {L : ℕ → Fin (2 * n)} (hL : IsStar k U L) (h1 : InGap k L 0 (rho (L 0)))
    (h2 : InGap k (fun i => rho (L i)) 0 (L 0)) {a : ℕ} (h3 : InGap k L a (rho (L a)))
    (h4 : InGap k (fun i => rho (L i)) a (L a)) : L a = L 0 :=
  (bisector_unique' (S := fun i => rho (L i)) hU hk hL (hL.rho hρ) h1 h2 h3 h4).1

lemma card_lt_n : (univ.filter fun p : Fin (2 * n) => p.val < n).card = n := by
  have : (univ.filter fun p : Fin (2 * n) => p.val < n) =
      (univ : Finset (Fin n)).map (Fin.castLEEmb (show n ≤ 2 * n by omega)) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h
      exact ⟨⟨p.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨i, -, rfl⟩
      exact i.isLt
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- **A centrally symmetric `k`-triangulation has exactly `k` diameters.** -/
theorem card_diam (hU : IsKTri k U) (hρ : IsRhoInvariant U) (hk : 1 ≤ k) (hkn : k < n) :
    (U.filter fun s => rhoSeg s = s).card = k := by
  classical
  -- at most `k`: diameters pairwise cross
  have hle : (U.filter fun s => rhoSeg s = s).card ≤ k := by
    apply hU.1 _ (filter_subset _ _)
    intro s hs s' hs' hne
    have e1 := diam_ends (mem_filter.1 (mem_coe.1 hs)).2
    have e2 := diam_ends (mem_filter.1 (mem_coe.1 hs')).2
    have hsa : toSeg ((ends s).1, rho (ends s).1) = s := by rw [← e1]; exact toSeg_ends s
    have hsa' : toSeg ((ends s').1, rho (ends s').1) = s' := by rw [← e2]; exact toSeg_ends s'
    have h1 : (ends s').1 ≠ (ends s).1 := fun e => hne (by rw [← hsa, ← hsa', e])
    have h2 : (ends s').1 ≠ rho (ends s).1 := fun e => hne (by
      rw [← hsa, ← hsa', e, rho_rho, ← toSeg_swap]
      rfl)
    rcases xc_diam h1 h2 with h | h
    · rw [← hsa, ← hsa']
      exact h.2.2
    · rw [← hsa, ← hsa', ← toSeg_swap ((ends s').1, rho (ends s').1)]
      exact h.2.2
  -- the stars `L_p`
  have hex : ∀ p : Fin (2 * n), ¬ InE U (p, rho p) →
      ∃ L, IsStar k U L ∧ L 0 = p ∧ InGap k L 0 (rho p) := by
    intro p hp
    have hl := lift_rho_right p
    obtain ⟨w, u, hA, hw, hu, h1, h2⟩ :=
      exists_angle hU hk hkn (t := rho p) (by omega) (by omega) hp
    obtain ⟨L, hL, e0, ek, ek1⟩ := exists_star hU hk hkn hA h1 h2
    refine ⟨L, hL, e0, ?_⟩
    show lift (L 0) (L (0 + k)) < lift (L 0) (rho p) ∧
      lift (L 0) (rho p) < lift (L 0) (L (0 + k + 1))
    rw [Nat.zero_add, e0, ek, ek1]
    exact ⟨hw, hu⟩
  choose Lf hLf using hex
  have hbis : ∀ p (hp : ¬ InE U (p, rho p)), InGap k (Lf p hp) 0 (rho (Lf p hp 0)) ∧
      InGap k (fun i => rho (Lf p hp i)) 0 (Lf p hp 0) := by
    intro p hp
    obtain ⟨-, e0, g⟩ := hLf p hp
    refine ⟨by rw [e0]; exact g, ?_⟩
    have := g.rho
    rw [rho_rho] at this
    rw [e0]
    exact this
  -- two rotation lemmas
  have hinj : ∀ p hp q hq (a : ℕ), (∀ t, Lf q hq t = Lf p hp (t + a)) → q = p := by
    intro p hp q hq a ha
    obtain ⟨hL, e0, -⟩ := hLf p hp
    obtain ⟨-, f0, -⟩ := hLf q hq
    have g3 : InGap k (Lf p hp) a (rho (Lf p hp a)) := by
      have := (hbis q hq).1.rot ha
      rwa [ha 0, Nat.zero_add] at this
    have g4 : InGap k (fun i => rho (Lf p hp i)) a (Lf p hp a) := by
      have := (hbis q hq).2.rot (L := fun i => rho (Lf p hp i)) (fun t => by rw [ha])
      rwa [ha 0, Nat.zero_add] at this
    have := bisector_rho_unique hU.1 hρ hk hL (hbis p hp).1 (hbis p hp).2 g3 g4
    calc q = Lf q hq 0 := f0.symm
      _ = Lf p hp (0 + a) := ha 0
      _ = Lf p hp a := by rw [Nat.zero_add]
      _ = Lf p hp 0 := this
      _ = p := e0
  have hcross : ∀ p hp q hq (a : ℕ), (∀ t, rho (Lf q hq t) = Lf p hp (t + a)) →
      rho q = p := by
    intro p hp q hq a ha
    obtain ⟨hL, e0, -⟩ := hLf p hp
    obtain ⟨-, f0, -⟩ := hLf q hq
    have ha' : ∀ t, Lf q hq t = rho (Lf p hp (t + a)) := fun t => by rw [← ha, rho_rho]
    have g3 : InGap k (Lf p hp) a (rho (Lf p hp a)) := by
      have := (hbis q hq).2.rot (L := Lf p hp) ha
      rwa [ha' 0, Nat.zero_add] at this
    have g4 : InGap k (fun i => rho (Lf p hp i)) a (Lf p hp a) := by
      have := (hbis q hq).1.rot (L := fun i => rho (Lf p hp i)) ha'
      rwa [ha' 0, Nat.zero_add, rho_rho] at this
    have := bisector_rho_unique hU.1 hρ hk hL (hbis p hp).1 (hbis p hp).2 g3 g4
    calc rho q = rho (Lf q hq 0) := by rw [f0]
      _ = Lf p hp (0 + a) := ha 0
      _ = Lf p hp a := by rw [Nat.zero_add]
      _ = Lf p hp 0 := this
      _ = p := e0
  -- the two families of stars
  set P := univ.filter fun p : Fin (2 * n) => p.val < n ∧ ¬ InE U (p, rho p) with hPdef
  have hP : ∀ p ∈ P, ¬ InE U (p, rho p) := fun p hp => (mem_filter.1 hp).2.2
  have hPn : ∀ p ∈ P, p.val < n := fun p hp => (mem_filter.1 hp).2.1
  let F : Fin (2 * n) → Finset (Fin (2 * n) × Fin (2 * n)) := fun p =>
    if h : ¬ InE U (p, rho p) then angSet k (Lf p h) else ∅
  let G : Fin (2 * n) → Finset (Fin (2 * n) × Fin (2 * n)) := fun p =>
    if h : ¬ InE U (p, rho p) then angSet k (fun i => rho (Lf p h i)) else ∅
  have hF : ∀ p (h : ¬ InE U (p, rho p)), F p = angSet k (Lf p h) := fun p h => dif_pos h
  have hG : ∀ p (h : ¬ InE U (p, rho p)), G p = angSet k (fun i => rho (Lf p h i)) :=
    fun p h => dif_pos h
  have hFi : Set.InjOn F P := by
    intro p hp q hq he
    rw [hF p (hP p hp), hF q (hP q hq)] at he
    obtain ⟨a, ha⟩ := exists_rotate_of_mem hU.1 (hLf p (hP p hp)).1 (hLf q (hP q hq)).1 he
    exact (hinj p _ q _ a ha).symm
  have hGi : Set.InjOn G P := by
    intro p hp q hq he
    rw [hG p (hP p hp), hG q (hP q hq)] at he
    obtain ⟨a, ha⟩ := exists_rotate_of_mem hU.1 ((hLf p (hP p hp)).1.rho hρ)
      ((hLf q (hP q hq)).1.rho hρ) he
    exact (hinj p _ q _ a fun t => rho_injective (ha t)).symm
  have hdisj : Disjoint (P.image F) (P.image G) := by
    rw [disjoint_left]
    intro X hX hX'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
    obtain ⟨q, hq, he⟩ := mem_image.1 hX'
    rw [hF p (hP p hp), hG q (hP q hq)] at he
    obtain ⟨a, ha⟩ := exists_rotate_of_mem hU.1 (hLf p (hP p hp)).1
      ((hLf q (hP q hq)).1.rho hρ) he.symm
    have := hcross p _ q _ a ha
    have h1 := hPn p hp
    have h2 := hPn q hq
    have h3 := rho_val q
    rw [if_pos h2, this] at h3
    omega
  have hsub : P.image F ∪ P.image G ⊆ Stars k U := by
    intro X hX
    rcases mem_union.1 hX with hX | hX
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
      rw [hF p (hP p hp)]
      exact (mem_Stars hU.1 hk).2 ⟨_, (hLf p (hP p hp)).1, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hX
      rw [hG p (hP p hp)]
      exact (mem_Stars hU.1 hk).2 ⟨_, (hLf p (hP p hp)).1.rho hρ, rfl⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hFi, card_image_of_injOn hGi] at hcard
  -- a star exists, so there are `2n - 2k` of them
  have c0 := lift_add_fin (0 : Fin (2 * n)) ⟨k, by omega⟩
  simp only at c0
  have h0 : ((0 : Fin (2 * n)), (0 : Fin (2 * n)) + ⟨k, by omega⟩) ∈ RelAng k U :=
    (mem_relAng_iff hU hk hkn).2 ⟨(inE_add_k hU hk hkn 0).1, by simp only; omega,
      by simp only; omega⟩
  obtain ⟨u, hA, h1, h2⟩ := mem_RelAng.1 h0
  obtain ⟨S, hS, -, -, -⟩ := exists_star hU hk hkn hA h1 h2
  rw [card_stars hU hk hkn hS] at hcard
  -- the diameters in `U` correspond to `p < n` with `[p, ρ p] ∈ U`
  have hD : ((univ.filter fun p : Fin (2 * n) => p.val < n).filter
      fun p => InE U (p, rho p)).card = (U.filter fun s => rhoSeg s = s).card := by
    refine card_bij (fun p _ => toSeg (p, rho p)) ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨hp.2.2, rhoSeg_diam p⟩
    · intro p hp q hq he
      rw [mem_filter, mem_filter] at hp hq
      rcases (toSeg_eq_iff (rho_ne p).symm (rho_ne q).symm).1 he with h | h
      · exact (Prod.mk.injEq _ _ _ _ ▸ h).1
      · have e : p = rho q := (Prod.mk.injEq _ _ _ _ ▸ h).1
        have := rho_val q
        rw [if_pos hq.1.2, ← e] at this
        omega
    · intro s hs
      rw [mem_filter] at hs
      have e1 := diam_ends hs.2
      have hsa : toSeg ((ends s).1, rho (ends s).1) = s := by rw [← e1]; exact toSeg_ends s
      have hin : InE U ((ends s).1, rho (ends s).1) := ⟨(rho_ne _).symm, by rw [hsa]; exact hs.1⟩
      rcases Nat.lt_or_ge (ends s).1.val n with h | h
      · exact ⟨(ends s).1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hin⟩, hsa⟩
      · refine ⟨rho (ends s).1, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
        · have := rho_val (ends s).1
          rw [if_neg (by omega)] at this
          have := (ends s).1.isLt
          omega
        · rw [rho_rho]
          exact inE_swap hin
        · rw [rho_rho, ← toSeg_swap]
          exact hsa
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun p : Fin (2 * n) => p.val < n) (fun p => InE U (p, rho p))
  rw [card_lt_n, hD, filter_filter] at hsplit
  have hPeq : P.card = ((univ.filter fun p : Fin (2 * n) => p.val < n ∧
      ¬ InE U (p, rho p))).card := rfl
  rw [← hPeq] at hsplit
  omega

end ZetaLis.KStar
