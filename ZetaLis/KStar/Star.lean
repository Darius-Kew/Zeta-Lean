import ZetaLis.KStar.Basic

/-!
# Angles and `k`-stars (towards (T1))
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n]

/-- An angle of `T` at `v` ([PS, §2]): `T`-neighbours `w`, `u` of `v` with `w` before `u`
counterclockwise from `v`, and no `T`-neighbour strictly between them. -/
def IsAngle (T : Finset (Seg n)) (v w u : Fin (2 * n)) : Prop :=
  InE T (v, w) ∧ InE T (v, u) ∧ lift v w < lift v u ∧
    ∀ t, lift v w < lift v t → lift v t < lift v u → ¬ InE T (v, t)

lemma IsAngle.eq_left {T : Finset (Seg n)} {v w w' u : Fin (2 * n)} (h : IsAngle T v w u)
    (h' : IsAngle T v w' u) : w = w' := by
  rcases lt_trichotomy (lift v w) (lift v w') with hl | hl | hl
  · exact absurd h'.1 (h.2.2.2 w' hl h'.2.2.1)
  · exact lift_injective v hl
  · exact absurd h.1 (h'.2.2.2 w hl h.2.2.1)

lemma IsAngle.eq_right {T : Finset (Seg n)} {v w u u' : Fin (2 * n)} (h : IsAngle T v w u)
    (h' : IsAngle T v w u') : u = u' := by
  rcases lt_trichotomy (lift v u) (lift v u') with hl | hl | hl
  · exact absurd h.2.1 (h'.2.2.2 u h.2.2.1 hl)
  · exact lift_injective v hl
  · exact absurd h'.2.1 (h.2.2.2 u' h'.2.2.1 hl)

variable (k : ℕ)

/-- `L` is periodic with period `2k + 1`. -/
def Per (L : ℕ → Fin (2 * n)) : Prop := ∀ i, L (i + (2 * k + 1)) = L i

/-- `L 0, …, L (2k)` are in counterclockwise order starting from `L 0`. -/
def CircOrd (L : ℕ → Fin (2 * n)) : Prop :=
  ∀ i j, i < j → j ≤ 2 * k → lift (L 0) (L i) < lift (L 0) (L j)

/-- A `k`-star of `T` ([PS, Definition 1.3]): `2k + 1` vertices `L 0, …, L (2k)` in
counterclockwise order, with all edges `[L i, L (i + k)]` in `T` (indices modulo `2k + 1`). -/
def IsStar (T : Finset (Seg n)) (L : ℕ → Fin (2 * n)) : Prop :=
  Per k L ∧ CircOrd k L ∧ ∀ i, InE T (L i, L (i + k))

variable {k}

lemma Per.mod {L : ℕ → Fin (2 * n)} (h : Per k L) (i : ℕ) : L i = L (i % (2 * k + 1)) := by
  conv_lhs => rw [← Nat.mod_add_div i (2 * k + 1)]
  generalize i / (2 * k + 1) = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

lemma Per.add {L : ℕ → Fin (2 * n)} (h : Per k L) (r : ℕ) : Per k (fun i => L (i + r)) := by
  intro i
  show L (i + (2 * k + 1) + r) = L (i + r)
  rw [show i + (2 * k + 1) + r = i + r + (2 * k + 1) by omega, h]

lemma CircOrd.lift_eq {L : ℕ → Fin (2 * n)} (hc : CircOrd k L) {r q : ℕ} (hr : r ≤ 2 * k)
    (hq : q ≤ 2 * k) :
    lift (L r) (L q) = if r ≤ q then lift (L 0) (L q) - lift (L 0) (L r)
      else 2 * n + lift (L 0) (L q) - lift (L 0) (L r) := by
  rw [lift_base (L 0) (L r) (L q)]
  have hmono : lift (L 0) (L r) ≤ lift (L 0) (L q) ↔ r ≤ q := by
    constructor
    · intro h
      by_contra h'
      have := hc q r (by omega) hr
      omega
    · intro h
      rcases Nat.lt_or_ge r q with h' | h'
      · exact (hc r q h' hq).le
      · rw [show q = r by omega]
  by_cases h : r ≤ q
  · rw [if_pos (hmono.2 h), if_pos h]
  · rw [if_neg (fun h' => h (hmono.1 h')), if_neg h]

lemma CircOrd.rotate {L : ℕ → Fin (2 * n)} (hp : Per k L) (hc : CircOrd k L) (r : ℕ) :
    CircOrd k (fun i => L (i + r)) := by
  intro i j hij hj
  simp only [Nat.zero_add]
  have hm : 0 < 2 * k + 1 := by omega
  rw [hp.mod (i + r), hp.mod (j + r), hp.mod r, ← Nat.add_mod_mod i r, ← Nat.add_mod_mod j r]
  have hr' := Nat.mod_lt r hm
  generalize r % (2 * k + 1) = r' at hr' ⊢
  have vi : (i + r') % (2 * k + 1) =
      if i + r' < 2 * k + 1 then i + r' else i + r' - (2 * k + 1) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have vj : (j + r') % (2 * k + 1) =
      if j + r' < 2 * k + 1 then j + r' else j + r' - (2 * k + 1) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hqi := Nat.mod_lt (i + r') hm
  have hqj := Nat.mod_lt (j + r') hm
  generalize (i + r') % (2 * k + 1) = qi at vi hqi ⊢
  generalize (j + r') % (2 * k + 1) = qj at vj hqj ⊢
  have A := hc.lift_eq (r := r') (q := qi) (by omega) (by omega)
  have B := hc.lift_eq (r := r') (q := qj) (by omega) (by omega)
  rw [A, B]
  have hP : ∀ a b, a < b → b ≤ 2 * k → lift (L 0) (L a) < lift (L 0) (L b) := hc
  have bi := lift_lt (L 0) (L qi)
  have bj := lift_lt (L 0) (L qj)
  have br := lift_lt (L 0) (L r')
  have hge : ∀ q, r' ≤ q → q ≤ 2 * k → lift (L 0) (L r') ≤ lift (L 0) (L q) := by
    intro q h1 h2
    rcases Nat.lt_or_ge r' q with h | h
    · exact (hP _ _ h h2).le
    · rw [show q = r' by omega]
  by_cases hi' : i + r' < 2 * k + 1 <;> by_cases hj' : j + r' < 2 * k + 1 <;>
    simp only [hi', hj', if_true, if_false] at vi vj
  · subst vi vj
    have h3 := hP (i + r') (j + r') (by omega) (by omega)
    have h4 := hge (i + r') (by omega) (by omega)
    split_ifs <;> omega
  · subst vi vj
    have h3 : lift (L 0) (L (j + r' - (2 * k + 1))) < lift (L 0) (L r') :=
      hP _ _ (by omega) (by omega)
    have h4 := hge (i + r') (by omega) (by omega)
    split_ifs <;> omega
  · omega
  · subst vi vj
    have h3 := hP (i + r' - (2 * k + 1)) (j + r' - (2 * k + 1)) (by omega) (by omega)
    split_ifs <;> omega

lemma IsStar.rotate {T : Finset (Seg n)} {L : ℕ → Fin (2 * n)} (h : IsStar k T L) (r : ℕ) :
    IsStar k T (fun i => L (i + r)) := by
  refine ⟨h.1.add r, h.2.1.rotate h.1 r, fun i => ?_⟩
  have := h.2.2 (i + r)
  rwa [show i + r + k = i + k + r by omega] at this

lemma CircOrd.lift_pos {L : ℕ → Fin (2 * n)} (hc : CircOrd k L) {i : ℕ} (hi : 0 < i)
    (hik : i ≤ 2 * k) : 0 < lift (L 0) (L i) := by
  have := hc 0 i hi hik
  simpa using this

/-- **Angles of a star are angles of `T`** ([PS, Lemma 3.1]): otherwise the edges
`[L j, L (j + k)]` for `1 ≤ j ≤ k` and `[L 0, t]` form a `(k+1)`-crossing. -/
lemma IsStar.isAngle_zero {T : Finset (Seg n)} (hT : NoCrossing k T) {L : ℕ → Fin (2 * n)}
    (h : IsStar k T L) : IsAngle T (L 0) (L k) (L (k + 1)) := by
  obtain ⟨hp, hc, he⟩ := h
  have h0 := he 0
  rw [Nat.zero_add] at h0
  have h1 : InE T (L 0, L (k + 1)) := by
    have := he (k + 1)
    rw [show k + 1 + k = 0 + (2 * k + 1) by omega, hp] at this
    exact inE_swap this
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- `k = 0`: no edge at all
    exfalso
    have := length_le_of_pairwise hT [(L 0, L k)] (by simpa using h0) (by simp)
    simp only [List.length_singleton] at this
    omega
  refine ⟨h0, h1, hc k (k + 1) (by omega) (by omega), fun t ht1 ht2 htT => ?_⟩
  set l : List (Fin (2 * n) × Fin (2 * n)) :=
    List.ofFn (fun j : Fin k => (L (j.val + 1), L (j.val + 1 + k))) ++ [(L 0, t)] with hl
  have hlen : l.length = k + 1 := by simp [hl]
  have hmem : ∀ e ∈ l, InE T e := by
    intro e he'
    rw [hl, List.mem_append, List.mem_ofFn, List.mem_singleton] at he'
    rcases he' with ⟨j, rfl⟩ | rfl
    · exact he _
    · exact htT
  have hpw : l.Pairwise XC := by
    rw [hl, List.pairwise_append, List.pairwise_ofFn]
    refine ⟨fun a b hab => ?_, by simp, fun e he' f hf => ?_⟩
    · have hab' : a.val < b.val := hab
      have := a.isLt
      have := b.isLt
      exact xc_of_lt (L 0) (hc _ _ (by omega) (by omega)) (hc _ _ (by omega) (by omega))
        (hc _ _ (by omega) (by omega))
    · rw [List.mem_ofFn] at he'
      rw [List.mem_singleton] at hf
      obtain ⟨j, rfl⟩ := he'
      subst hf
      have := j.isLt
      apply xc_of_interleave (L 0)
      simp only [lift_self]
      have a1 := hc (j.val + 1) (j.val + 1 + k) (by omega) (by omega)
      have a2 : lift (L 0) (L (j.val + 1)) ≤ lift (L 0) (L k) := by
        rcases Nat.lt_or_ge (j.val + 1) k with h | h
        · exact (hc _ _ h (by omega)).le
        · rw [show j.val + 1 = k by omega]
      have a3 : lift (L 0) (L (k + 1)) ≤ lift (L 0) (L (j.val + 1 + k)) := by
        rcases Nat.lt_or_ge (k + 1) (j.val + 1 + k) with h | h
        · exact (hc _ _ h (by omega)).le
        · rw [show j.val + 1 + k = k + 1 by omega]
      have a4 := hc.lift_pos (L := L) (i := j.val + 1) (by omega) (by omega)
      unfold Interleave Btw
      generalize lift (L 0) (L (j.val + 1)) = A at *
      generalize lift (L 0) (L (j.val + 1 + k)) = B at *
      generalize lift (L 0) (L k) = W at *
      generalize lift (L 0) (L (k + 1)) = U at *
      generalize lift (L 0) t = X at *
      omega
  have := length_le_of_pairwise hT l hmem hpw
  omega

/-- Angles of a star are angles of `T`, at every vertex. -/
lemma IsStar.isAngle {T : Finset (Seg n)} (hT : NoCrossing k T) {L : ℕ → Fin (2 * n)}
    (h : IsStar k T L) (i : ℕ) : IsAngle T (L i) (L (i + k)) (L (i + k + 1)) := by
  have := (h.rotate i).isAngle_zero hT
  simp only [Nat.zero_add] at this
  rwa [show k + i = i + k by omega, show k + 1 + i = i + k + 1 by omega] at this

/-- **A star is determined by a vertex and its neighbour `k` steps ahead** (proof of
[PS, Corollary 3.2]). -/
lemma IsStar.eq_of_eq {T : Finset (Seg n)} (hT : NoCrossing k T) {L L' : ℕ → Fin (2 * n)}
    (h : IsStar k T L) (h' : IsStar k T L') (h0 : L 0 = L' 0) (hk : L k = L' k) :
    ∀ i, L i = L' i := by
  have key : ∀ a, L a = L' a ∧ L (a + k) = L' (a + k) := by
    intro a
    induction a with
    | zero => simpa using ⟨h0, hk⟩
    | succ a ih =>
      have e1 : L (a + k + 1) = L' (a + k + 1) := by
        have A := h.isAngle hT a
        have A' := h'.isAngle hT a
        rw [← ih.1, ← ih.2] at A'
        exact A.eq_right A'
      have e2 : L (a + 1) = L' (a + 1) := by
        have A := h.isAngle hT (a + k + 1)
        have A' := h'.isAngle hT (a + k + 1)
        have p1 : a + k + 1 + k = a + (2 * k + 1) := by omega
        have p2 : a + k + 1 + k + 1 = a + 1 + (2 * k + 1) := by omega
        rw [p2, p1, h.1, h.1] at A
        rw [p2, p1, h'.1, h'.1, ← e1, ← ih.1] at A'
        exact A.eq_right A'
      refine ⟨e2, ?_⟩
      rw [show a + 1 + k = a + k + 1 by omega]
      exact e1
  exact fun i => (key i).1

end ZetaLis.KStar
