import Mathlib

/-!
# Lattice paths and the Lindström–Gessel–Viennot lemma

Step 3 groundwork for `ZetaLis.DiagCount` ([BC, proof of Theorem 6.5], which counts the facets of
the diagonal complex with the Gessel–Viennot determinant).

* Lattice points `(x, y) ∈ ℕ × ℕ` with level `x + y`; a path from `a` to `b` with unit steps right
  and up is recorded as its `x`-coordinate as a function of the level (`ZetaLis.LGV.lpath`),
  constant before `lev a` and after `lev b`. There are `binom(lev b - lev a, b.1 - a.1)` of them
  (`ZetaLis.LGV.card_lpath`).
* `ZetaLis.LGV.lgv`: **the Lindström–Gessel–Viennot lemma**. For sources `a r` and sinks `b s`, the
  determinant of the path matrix `(e(a_r, b_s))` is the signed number of families of pairwise
  vertex-disjoint paths `a_r → b_{σ(r)}`. The proof is the usual sign-reversing involution: swap
  the tails of the first path that meets another one, at its first meeting point, with the
  smallest path it meets there.
-/

namespace ZetaLis.LGV

open Finset

/-- The level `x + y` of a lattice point. -/
def lev (a : ℕ × ℕ) : ℕ := a.1 + a.2

/-- The `x`-coordinate function of the path from `a` whose right steps leave the levels in `R`. -/
def pathFn (a : ℕ × ℕ) (R : Finset ℕ) (s : ℕ) : ℕ := a.1 + (R.filter (· < s)).card

open Classical in
/-- The lattice paths from `a` to `b` with unit steps right and up, each given by its
`x`-coordinate as a function of the level (constant before `lev a` and after `lev b`). -/
noncomputable def lpath (a b : ℕ × ℕ) : Finset (ℕ → ℕ) :=
  ((Ico (lev a) (lev b)).powersetCard (b.1 - a.1)).image (pathFn a)

/-- The path predicate: constant `a.1` up to level `lev a`, constant `b.1` from level `lev b` on,
and steps of `0` or `1`. -/
def IsPath (a b : ℕ × ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ s, s ≤ lev a → f s = a.1) ∧ (∀ s, lev b ≤ s → f s = b.1) ∧
    ∀ s, f (s + 1) = f s ∨ f (s + 1) = f s + 1

lemma filter_lt_succ (R : Finset ℕ) (s : ℕ) :
    (R.filter (· < s + 1)).card = (R.filter (· < s)).card + if s ∈ R then 1 else 0 := by
  have : R.filter (· < s + 1) = (R.filter (· < s)) ∪ R.filter (· = s) := by
    ext x
    simp only [mem_filter, mem_union]
    by_cases hx : x ∈ R <;> simp only [hx, true_and, false_and, or_false]
    omega
  rw [this, card_union_of_disjoint]
  · congr 1
    rw [filter_eq' R s]
    split_ifs <;> simp
  · rw [disjoint_filter]
    intro x _ h1 h2
    omega

lemma pathFn_succ (a : ℕ × ℕ) (R : Finset ℕ) (s : ℕ) :
    pathFn a R (s + 1) = pathFn a R s + if s ∈ R then 1 else 0 := by
  unfold pathFn
  rw [filter_lt_succ]
  ring

lemma pathFn_of_le {a : ℕ × ℕ} {R : Finset ℕ} {s : ℕ} (hR : ∀ x ∈ R, s ≤ x) :
    pathFn a R s = a.1 := by
  unfold pathFn
  rw [add_eq_left, card_eq_zero, filter_eq_empty_iff]
  intro x hx
  have := hR x hx
  omega

lemma pathFn_of_ge {a : ℕ × ℕ} {R : Finset ℕ} {s : ℕ} (hR : ∀ x ∈ R, x < s) :
    pathFn a R s = a.1 + R.card := by
  unfold pathFn
  rw [filter_true_of_mem hR]

lemma pathFn_injOn (a b : ℕ × ℕ) :
    Set.InjOn (pathFn a) ((Ico (lev a) (lev b)).powersetCard (b.1 - a.1) : Set (Finset ℕ)) := by
  intro R _ R' _ h
  ext s
  have e1 := pathFn_succ a R s
  have e2 := pathFn_succ a R' s
  rw [h] at e1
  rw [e1] at e2
  split_ifs at e2 with h1 h2 h2 <;> simp_all

lemma card_lpath (a b : ℕ × ℕ) :
    (lpath a b).card = (lev b - lev a).choose (b.1 - a.1) := by
  classical
  rw [lpath, card_image_of_injOn (pathFn_injOn a b), card_powersetCard, Nat.card_Ico]

lemma isPath_of_mem {a b : ℕ × ℕ} (hab : a.1 ≤ b.1) {f : ℕ → ℕ} (hf : f ∈ lpath a b) :
    IsPath a b f := by
  classical
  obtain ⟨R, hR, rfl⟩ := mem_image.1 hf
  rw [mem_powersetCard] at hR
  obtain ⟨hsub, hcard⟩ := hR
  have hmem : ∀ x ∈ R, lev a ≤ x ∧ x < lev b := fun x hx => mem_Ico.1 (hsub hx)
  refine ⟨fun s hs => pathFn_of_le fun x hx => (hs.trans (hmem x hx).1), fun s hs => ?_, ?_⟩
  · rw [pathFn_of_ge fun x hx => lt_of_lt_of_le (hmem x hx).2 hs, hcard]
    omega
  · intro s
    rw [pathFn_succ]
    split_ifs <;> simp

lemma mem_of_isPath {a b : ℕ × ℕ} (hab : a.1 ≤ b.1) {f : ℕ → ℕ}
    (hf : IsPath a b f) : f ∈ lpath a b := by
  classical
  obtain ⟨h1, h2, h3⟩ := hf
  set R := (Ico (lev a) (lev b)).filter fun s => f (s + 1) = f s + 1 with hRdef
  have key : ∀ s, pathFn a R s = f s := by
    intro s
    induction s with
    | zero =>
      rw [pathFn_of_le fun x _ => Nat.zero_le x, h1 0 (Nat.zero_le _)]
    | succ s ih =>
      rw [pathFn_succ, ih]
      by_cases hs : s ∈ R
      · rw [if_pos hs]
        exact ((mem_filter.1 hs).2).symm
      · rw [if_neg hs, add_zero]
        rw [hRdef, mem_filter, mem_Ico] at hs
        rcases h3 s with h | h
        · exact h.symm
        · by_cases hlo : lev a ≤ s
          · by_cases hhi : s < lev b
            · exact absurd ⟨⟨hlo, hhi⟩, h⟩ hs
            · rw [h2 s (by omega), h2 (s + 1) (by omega)]
          · rw [h1 s (by omega), h1 (s + 1) (by unfold lev at *; omega)]
  have hfun : pathFn a R = f := funext key
  refine mem_image.2 ⟨R, mem_powersetCard.2 ⟨filter_subset _ _, ?_⟩, hfun⟩
  have h : pathFn a R (lev b) = a.1 + R.card :=
    pathFn_of_ge fun x hx => (mem_Ico.1 (mem_filter.1 hx).1).2
  rw [key, h2 _ le_rfl] at h
  omega

lemma mem_lpath_iff {a b : ℕ × ℕ} (hab : a.1 ≤ b.1) {f : ℕ → ℕ} :
    f ∈ lpath a b ↔ IsPath a b f :=
  ⟨isPath_of_mem hab, mem_of_isPath hab⟩

/-- Paths are monotone. -/
lemma IsPath.mono {a b : ℕ × ℕ} {f : ℕ → ℕ} (hf : IsPath a b f) : Monotone f := by
  apply monotone_nat_of_le_succ
  intro s
  rcases hf.2.2 s with h | h <;> omega

/-- Paths move by at most one per level. -/
lemma IsPath.le_add {a b : ℕ × ℕ} {f : ℕ → ℕ} (hf : IsPath a b f) (s t : ℕ) :
    f (s + t) ≤ f s + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases hf.2.2 (s + t) with h | h <;> rw [← add_assoc, h] <;> omega

/-- Splicing two paths that meet at level `s₀` gives a path. -/
lemma IsPath.splice {a b a' b' : ℕ × ℕ} {f g : ℕ → ℕ} (hf : IsPath a b f) (hg : IsPath a' b' g)
    {s₀ : ℕ} (h1 : lev a ≤ s₀) (h2 : s₀ ≤ lev b') (heq : f s₀ = g s₀) :
    IsPath a b' fun s => if s ≤ s₀ then f s else g s := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s => ?_⟩
  · dsimp only
    rw [if_pos (hs.trans h1)]
    exact hf.1 s hs
  · dsimp only
    split_ifs with h
    · rw [show s = s₀ by omega, heq]
      exact hg.2.1 _ (by omega)
    · exact hg.2.1 s hs
  · dsimp only
    by_cases h : s + 1 ≤ s₀
    · rw [if_pos h, if_pos (by omega)]
      exact hf.2.2 s
    · by_cases h' : s ≤ s₀
      · rw [if_neg h, if_pos h', show s = s₀ by omega, heq]
        exact hg.2.2 s₀
      · rw [if_neg h, if_neg h']
        exact hg.2.2 s

/-! ### Families of paths and the LGV involution -/

section LGV

variable {k : ℕ} (a b : Fin k → ℕ × ℕ)

/-- A family of paths: a permutation `σ` and paths `P r`, meant to go from `a r` to `b (σ r)`. -/
abbrev Fam (k : ℕ) := Σ _ : Equiv.Perm (Fin k), Fin k → ℕ → ℕ

/-- All families of paths `a r → b (σ r)`. -/
noncomputable def fams : Finset (Fam k) :=
  univ.sigma fun σ => Fintype.piFinset fun r => lpath (a r) (b (σ r))

/-- Level `s` lies on the path `r` of the family `x`. -/
def InR (x : Fam k) (r : Fin k) (s : ℕ) : Prop := lev (a r) ≤ s ∧ s ≤ lev (b (x.1 r))

/-- Paths `r` and `q` of `x` share their vertex at level `s`. -/
def MeetAt (x : Fam k) (r q : Fin k) (s : ℕ) : Prop :=
  InR a b x r s ∧ InR a b x q s ∧ x.2 r s = x.2 q s

/-- Two paths of the family share a vertex. -/
def Bad (x : Fam k) : Prop := ∃ r q, r ≠ q ∧ ∃ s, MeetAt a b x r q s

lemma MeetAt.symm {x : Fam k} {r q : Fin k} {s : ℕ} (h : MeetAt a b x r q s) :
    MeetAt a b x q r s := ⟨h.2.1, h.1, h.2.2.symm⟩

variable {a b}

open Classical in
/-- The smallest index of a path meeting another path. -/
noncomputable def r0 (x : Fam k) (h : Bad a b x) : Fin k :=
  (univ.filter fun r => ∃ q, r ≠ q ∧ ∃ s, MeetAt a b x r q s).min'
    (let ⟨r, q, hrq, s, hs⟩ := h; ⟨r, mem_filter.2 ⟨mem_univ _, q, hrq, s, hs⟩⟩)

lemma r0_spec (x : Fam k) (h : Bad a b x) : ∃ q, r0 x h ≠ q ∧ ∃ s, MeetAt a b x (r0 x h) q s := by
  classical
  have := min'_mem (univ.filter fun r => ∃ q, r ≠ q ∧ ∃ s, MeetAt a b x r q s)
    (let ⟨r, q, hrq, s, hs⟩ := h; ⟨r, mem_filter.2 ⟨mem_univ _, q, hrq, s, hs⟩⟩)
  exact (mem_filter.1 this).2

lemma r0_le (x : Fam k) (h : Bad a b x) {r q : Fin k} (hrq : r ≠ q) {s : ℕ}
    (hs : MeetAt a b x r q s) : r0 x h ≤ r := by
  classical
  exact min'_le _ _ (mem_filter.2 ⟨mem_univ _, q, hrq, s, hs⟩)

open Classical in
/-- The first level at which path `r0` meets another path. -/
noncomputable def s0 (x : Fam k) (h : Bad a b x) : ℕ :=
  ((Icc (lev (a (r0 x h))) (lev (b (x.1 (r0 x h))))).filter
    fun s => ∃ q, r0 x h ≠ q ∧ MeetAt a b x (r0 x h) q s).min'
    (let ⟨q, hq, s, hs⟩ := r0_spec x h; ⟨s, mem_filter.2 ⟨mem_Icc.2 hs.1, q, hq, hs⟩⟩)

lemma s0_spec (x : Fam k) (h : Bad a b x) : ∃ q, r0 x h ≠ q ∧ MeetAt a b x (r0 x h) q (s0 x h) := by
  classical
  have := min'_mem ((Icc (lev (a (r0 x h))) (lev (b (x.1 (r0 x h))))).filter
    fun s => ∃ q, r0 x h ≠ q ∧ MeetAt a b x (r0 x h) q s)
    (let ⟨q, hq, s, hs⟩ := r0_spec x h; ⟨s, mem_filter.2 ⟨mem_Icc.2 hs.1, q, hq, hs⟩⟩)
  exact (mem_filter.1 this).2

lemma s0_le (x : Fam k) (h : Bad a b x) {q : Fin k} (hq : r0 x h ≠ q) {s : ℕ}
    (hs : MeetAt a b x (r0 x h) q s) : s0 x h ≤ s := by
  classical
  exact min'_le _ _ (mem_filter.2 ⟨mem_Icc.2 hs.1, q, hq, hs⟩)

open Classical in
/-- The smallest index of a path that `r0` meets at level `s0`. -/
noncomputable def r1 (x : Fam k) (h : Bad a b x) : Fin k :=
  (univ.filter fun q => r0 x h ≠ q ∧ MeetAt a b x (r0 x h) q (s0 x h)).min'
    (let ⟨q, hq, hs⟩ := s0_spec x h; ⟨q, mem_filter.2 ⟨mem_univ _, hq, hs⟩⟩)

lemma r1_spec (x : Fam k) (h : Bad a b x) :
    r0 x h ≠ r1 x h ∧ MeetAt a b x (r0 x h) (r1 x h) (s0 x h) := by
  classical
  have := min'_mem (univ.filter fun q => r0 x h ≠ q ∧ MeetAt a b x (r0 x h) q (s0 x h))
    (let ⟨q, hq, hs⟩ := s0_spec x h; ⟨q, mem_filter.2 ⟨mem_univ _, hq, hs⟩⟩)
  exact (mem_filter.1 this).2

lemma r1_le (x : Fam k) (h : Bad a b x) {q : Fin k} (hq : r0 x h ≠ q)
    (hs : MeetAt a b x (r0 x h) q (s0 x h)) : r1 x h ≤ q := by
  classical
  exact min'_le _ _ (mem_filter.2 ⟨mem_univ _, hq, hs⟩)

/-- `f` up to level `s₀`, then `g`. -/
def splice (f g : ℕ → ℕ) (s₀ : ℕ) : ℕ → ℕ := fun s => if s ≤ s₀ then f s else g s

/-- Swap the tails of the paths `r0` and `r1` after the level `s0`. -/
noncomputable def swapFam (x : Fam k) (h : Bad a b x) : Fam k :=
  ⟨x.1 * Equiv.swap (r0 x h) (r1 x h), fun q =>
    if q = r0 x h then splice (x.2 (r0 x h)) (x.2 (r1 x h)) (s0 x h)
    else if q = r1 x h then splice (x.2 (r1 x h)) (x.2 (r0 x h)) (s0 x h)
    else x.2 q⟩

end LGV

section Swap

variable {k : ℕ} {a b : Fin k → ℕ × ℕ} (x : Fam k) (h : Bad a b x)

lemma r0_lt_r1 : r0 x h < r1 x h := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  exact lt_of_le_of_ne (r0_le x h (Ne.symm hne) hm.symm) hne

/-- The level data of `swapFam`: up to `s0` it is that of `x`, after `s0` the paths `r0` and `r1`
are exchanged. -/
lemma swapFam_data (q : Fin k) (s : ℕ) :
    (InR a b (swapFam x h) q s ↔
        InR a b x (if s ≤ s0 x h then q else Equiv.swap (r0 x h) (r1 x h) q) s) ∧
      (swapFam x h).2 q s =
        x.2 (if s ≤ s0 x h then q else Equiv.swap (r0 x h) (r1 x h) q) s := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hm
  set R0 := r0 x h
  set R1 := r1 x h
  set S0 := s0 x h
  have hy1 : ∀ q, (swapFam x h).1 q = x.1 (Equiv.swap R0 R1 q) := fun q => rfl
  have hy2 : ∀ q, (swapFam x h).2 q = if q = R0 then splice (x.2 R0) (x.2 R1) S0
      else if q = R1 then splice (x.2 R1) (x.2 R0) S0 else x.2 q := fun q => rfl
  unfold InR
  rw [hy1, hy2]
  by_cases hq0 : q = R0
  · subst hq0
    simp only [if_true, Equiv.swap_apply_left, splice]
    split_ifs with hs <;> constructor <;> (try rfl) <;> constructor <;> intro hh <;>
      refine ⟨by omega, by omega⟩
  · by_cases hq1 : q = R1
    · subst hq1
      simp only [hq0, if_false, if_true, Equiv.swap_apply_right, splice]
      split_ifs with hs <;> constructor <;> (try rfl) <;> constructor <;> intro hh <;>
        refine ⟨by omega, by omega⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hq0 hq1]
      simp [hq0, hq1]

lemma meetAt_swapFam (q q' : Fin k) (s : ℕ) :
    MeetAt a b (swapFam x h) q q' s ↔
      MeetAt a b x (if s ≤ s0 x h then q else Equiv.swap (r0 x h) (r1 x h) q)
        (if s ≤ s0 x h then q' else Equiv.swap (r0 x h) (r1 x h) q') s := by
  unfold MeetAt
  rw [(swapFam_data x h q s).1, (swapFam_data x h q' s).1, (swapFam_data x h q s).2,
    (swapFam_data x h q' s).2]

lemma meetAt_swapFam_of_le {q q' : Fin k} {s : ℕ} (hs : s ≤ s0 x h) :
    MeetAt a b (swapFam x h) q q' s ↔ MeetAt a b x q q' s := by
  rw [meetAt_swapFam, if_pos hs, if_pos hs]

lemma bad_swapFam : Bad a b (swapFam x h) := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  exact ⟨_, _, hne, _, (meetAt_swapFam_of_le x h le_rfl).2 hm⟩

lemma r0_swapFam : r0 (swapFam x h) (bad_swapFam x h) = r0 x h := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  apply le_antisymm
  · exact r0_le _ _ hne ((meetAt_swapFam_of_le x h le_rfl).2 hm)
  · obtain ⟨q, hq, s, hs⟩ := r0_spec (swapFam x h) (bad_swapFam x h)
    set r := r0 (swapFam x h) (bad_swapFam x h)
    rw [meetAt_swapFam] at hs
    split_ifs at hs with hs0
    · exact r0_le x h hq hs
    · have hne' : Equiv.swap (r0 x h) (r1 x h) r ≠ Equiv.swap (r0 x h) (r1 x h) q :=
        fun e => hq ((Equiv.swap _ _).injective e)
      have := r0_le x h hne' hs
      have hlt := r0_lt_r1 x h
      by_cases hr0 : r = r0 x h
      · exact hr0.ge
      · by_cases hr1 : r = r1 x h
        · rw [hr1]
          exact hlt.le
        · rwa [Equiv.swap_apply_of_ne_of_ne hr0 hr1] at this

lemma s0_swapFam : s0 (swapFam x h) (bad_swapFam x h) = s0 x h := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  have e := r0_swapFam x h
  apply le_antisymm
  · have := (meetAt_swapFam_of_le x h le_rfl).2 hm
    rw [← e] at this hne
    exact s0_le _ _ hne this
  · obtain ⟨q, hq, hs⟩ := s0_spec (swapFam x h) (bad_swapFam x h)
    rw [e] at hq hs
    by_contra hlt
    push Not at hlt
    have := (meetAt_swapFam_of_le x h hlt.le).1 hs
    exact absurd (s0_le x h hq this) (not_le.2 hlt)

lemma r1_swapFam : r1 (swapFam x h) (bad_swapFam x h) = r1 x h := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  have e0 := r0_swapFam x h
  have e1 := s0_swapFam x h
  apply le_antisymm
  · have := (meetAt_swapFam_of_le x h le_rfl).2 hm
    rw [← e0, ← e1] at this
    rw [← e0] at hne
    exact r1_le _ _ hne this
  · obtain ⟨hq, hs⟩ := r1_spec (swapFam x h) (bad_swapFam x h)
    rw [e0, e1] at hs
    rw [e0] at hq
    exact r1_le x h hq ((meetAt_swapFam_of_le x h le_rfl).1 hs)

lemma swapFam_snd (y : Fam k) (hy : Bad a b y) (q : Fin k) : (swapFam y hy).2 q =
    if q = r0 y hy then splice (y.2 (r0 y hy)) (y.2 (r1 y hy)) (s0 y hy)
    else if q = r1 y hy then splice (y.2 (r1 y hy)) (y.2 (r0 y hy)) (s0 y hy) else y.2 q := rfl

lemma swapFam_swapFam : swapFam (swapFam x h) (bad_swapFam x h) = x := by
  have e0 := r0_swapFam x h
  have e1 := r1_swapFam x h
  have es := s0_swapFam x h
  have hne := (r1_spec x h).1
  apply Sigma.ext
  · show x.1 * Equiv.swap _ _ * Equiv.swap (r0 (swapFam x h) (bad_swapFam _ h))
      (r1 (swapFam x h) (bad_swapFam _ h)) = x.1
    rw [e0, e1, mul_assoc, Equiv.swap_mul_self, mul_one]
  · apply heq_of_eq
    funext q s
    rw [swapFam_snd, e0, e1, es, swapFam_snd x h, swapFam_snd x h]
    by_cases hq0 : q = r0 x h
    · subst hq0
      simp only [if_true, Ne.symm hne, if_false, splice]
      split_ifs <;> rfl
    · by_cases hq1 : q = r1 x h
      · subst hq1
        simp only [hq0, if_false, if_true, splice]
        split_ifs <;> rfl
      · simp only [hq0, hq1, if_false, swapFam_snd]

lemma swapFam_mem (hab : ∀ r s, (a r).1 ≤ (b s).1) (hx : x ∈ fams a b) :
    swapFam x h ∈ fams a b := by
  obtain ⟨hne, hm⟩ := r1_spec x h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, heq⟩ := hm
  simp only [fams, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset] at hx ⊢
  intro q
  have hpath : ∀ r, IsPath (a r) (b (x.1 r)) (x.2 r) := fun r => isPath_of_mem (hab _ _) (hx r)
  rw [mem_lpath_iff (hab _ _)]
  show IsPath (a q) (b (x.1 (Equiv.swap (r0 x h) (r1 x h) q))) (if q = r0 x h then _ else _)
  by_cases hq0 : q = r0 x h
  · subst hq0
    rw [if_pos rfl, Equiv.swap_apply_left]
    exact (hpath _).splice (hpath _) h1 h4 heq
  · by_cases hq1 : q = r1 x h
    · subst hq1
      rw [if_neg hq0, if_pos rfl, Equiv.swap_apply_right]
      exact (hpath _).splice (hpath _) h3 h2 heq.symm
    · rw [if_neg hq0, if_neg hq1, Equiv.swap_apply_of_ne_of_ne hq0 hq1]
      exact hpath q

lemma sign_swapFam : Equiv.Perm.sign (swapFam x h).1 = - Equiv.Perm.sign x.1 := by
  show Equiv.Perm.sign (x.1 * Equiv.swap _ _) = _
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (r1_spec x h).1, mul_neg, mul_one]

end Swap

section Theorem

variable {k : ℕ} (a b : Fin k → ℕ × ℕ)

/-- The path matrix `(e(a_r, b_s))`, with rows indexed by sinks. -/
noncomputable def pathMatrix : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun s r => ((lpath (a r) (b s)).card : ℤ)

lemma det_pathMatrix_eq_sum : (pathMatrix a b).det =
    ∑ x ∈ fams a b, (Equiv.Perm.sign x.1 : ℤ) := by
  rw [Matrix.det_apply, fams, sum_sigma]
  apply sum_congr rfl
  intro σ _
  simp only [pathMatrix, Matrix.of_apply, sum_const, Fintype.card_piFinset, Units.smul_def,
    zsmul_eq_mul, nsmul_eq_mul, Nat.cast_prod]
  rw [mul_comm]
  simp

open Classical in
/-- **The Lindström–Gessel–Viennot lemma.** The determinant of the path matrix is the signed
number of families of pairwise vertex-disjoint paths. -/
theorem lgv (hab : ∀ r s, (a r).1 ≤ (b s).1) :
    (pathMatrix a b).det =
      ∑ x ∈ (fams a b).filter (fun x => ¬ Bad a b x), (Equiv.Perm.sign x.1 : ℤ) := by
  rw [det_pathMatrix_eq_sum, ← sum_filter_add_sum_filter_not (fams a b) (Bad a b)]
  rw [add_eq_right]
  refine sum_involution (fun x hx => swapFam x (mem_filter.1 hx).2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [sign_swapFam]
    push_cast
    ring
  · intro x hx _ heq
    have := congrArg (fun y : Fam k => Equiv.Perm.sign y.1) heq
    simp only [sign_swapFam] at this
    rcases Int.units_eq_one_or (Equiv.Perm.sign x.1) with h1 | h1 <;> rw [h1] at this <;>
      exact absurd this (by decide)
  · intro x hx
    exact mem_filter.2 ⟨swapFam_mem x _ hab (mem_filter.1 hx).1, bad_swapFam x _⟩
  · intro x hx
    exact swapFam_swapFam x _

end Theorem

end ZetaLis.LGV
