import ZetaLis.KStar.Angle

/-!
# Gaps of stars and common bisectors (towards (T1))
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

/-- Open arcs do not depend on the base point, as long as it lies outside. -/
lemma arc_base (z x y t : Fin (2 * n)) (h : lift z x < lift z y) :
    (lift z x < lift z t ∧ lift z t < lift z y) ↔ (0 < lift x t ∧ lift x t < lift x y) := by
  rw [lift_base z x t, lift_base z x y, if_pos h.le]
  have := lift_lt z y
  have := lift_lt z t
  by_cases h1 : lift z x ≤ lift z t
  · rw [if_pos h1]; omega
  · rw [if_neg h1]; omega

variable (k) in
/-- `t` lies in the gap of the star `L` opposite to `L i`, i.e. in its angle at `L i`. -/
def InGap (L : ℕ → Fin (2 * n)) (i : ℕ) (t : Fin (2 * n)) : Prop :=
  lift (L i) (L (i + k)) < lift (L i) t ∧ lift (L i) t < lift (L i) (L (i + k + 1))

section Gap

variable {L : ℕ → Fin (2 * n)} (hp : Per k L) (hc : CircOrd k L)
include hp hc

lemma inGap_iff_arc (hk : 1 ≤ k) {i : ℕ} (t : Fin (2 * n)) :
    InGap k L i t ↔
      0 < lift (L (i + k)) t ∧ lift (L (i + k)) t < lift (L (i + k)) (L (i + k + 1)) := by
  have h := (hc.rotate hp i) k (k + 1) (by omega) (by omega)
  simp only [Nat.zero_add] at h
  rw [show k + i = i + k by omega, show k + 1 + i = i + k + 1 by omega] at h
  exact arc_base (L i) (L (i + k)) (L (i + k + 1)) t h

lemma inGap_lo {i : ℕ} (hi : i + 1 ≤ k) (t : Fin (2 * n)) :
    InGap k L i t ↔ lift (L 0) (L (i + k)) < lift (L 0) t ∧
      lift (L 0) t < lift (L 0) (L (i + k + 1)) := by
  rw [inGap_iff_arc hp hc (by omega), arc_base (L 0) (L (i + k)) (L (i + k + 1)) t
    (hc _ _ (by omega) (by omega))]

lemma inGap_mid (hk : 1 ≤ k) (t : Fin (2 * n)) :
    InGap k L k t ↔ lift (L 0) (L (2 * k)) < lift (L 0) t := by
  rw [inGap_iff_arc hp hc hk, show k + k = 2 * k by omega,
    show 2 * k + 1 = 0 + (2 * k + 1) by omega, hp, lift_base (L 0) (L (2 * k)) t,
    lift_base (L 0) (L (2 * k)) (L 0), lift_self]
  have h0 := hc.lift_pos (L := L) (i := 2 * k) (by omega) le_rfl
  have := lift_lt (L 0) t
  have := lift_lt (L 0) (L (2 * k))
  split_ifs <;> omega

lemma inGap_hi {i : ℕ} (hi : k + 1 ≤ i) (hik : i ≤ 2 * k) (t : Fin (2 * n)) :
    InGap k L i t ↔ lift (L 0) (L (i - k - 1)) < lift (L 0) t ∧
      lift (L 0) t < lift (L 0) (L (i - k)) := by
  rw [inGap_iff_arc hp hc (by omega), show i + k = (i - k - 1) + (2 * k + 1) by omega, hp,
    show i - k - 1 + (2 * k + 1) + 1 = (i - k) + (2 * k + 1) by omega, hp,
    arc_base (L 0) (L (i - k - 1)) (L (i - k)) t (hc _ _ (by omega) (by omega))]

end Gap

/-- **Sorted chains cross pairwise**: chords `f 0, …, f (len-1)` whose lower ends and upper ends
both increase, with every lower end below every upper end (in lifts from `x`), form a crossing;
so in a `(k+1)`-crossing-free set there are at most `k` of them. -/
lemma length_le_of_chainFn (hT : NoCrossing k T) (x : Fin (2 * n)) (len : ℕ)
    (f : ℕ → Fin (2 * n) × Fin (2 * n)) (hmem : ∀ i, i < len → InE T (f i))
    (hstep : ∀ i, i + 1 < len →
      lift x (f i).1 < lift x (f (i + 1)).1 ∧ lift x (f i).2 < lift x (f (i + 1)).2)
    (hmid : ∀ i, i < len → ∀ j, j < len → lift x (f j).1 < lift x (f i).2) : len ≤ k := by
  have hmono : ∀ i j, i < j → j < len →
      lift x (f i).1 < lift x (f j).1 ∧ lift x (f i).2 < lift x (f j).2 := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_or_ge i j with h | h
      · have h1 := ih h (by omega)
        have h2 := hstep j hj
        omega
      · rw [show i = j by omega]
        exact hstep j hj
  set l := List.ofFn (fun i : Fin len => f i.val) with hl
  have := length_le_of_pairwise hT l (by
    intro e he
    rw [hl, List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    exact hmem i.val i.isLt) (by
    rw [hl, List.pairwise_ofFn]
    intro i j hij
    have hm := hmono i.val j.val hij j.isLt
    exact xc_of_lt x hm.1 (hmid i.val i.isLt j.val j.isLt) hm.2)
  simpa [hl] using this

/-- Positions, in lifts from `R 0`, of a star `S` whose angle at `S 0` contains `R 0`: the
vertices `S 1, …, S k` lie after `S 0`, the vertices `S (k+1), …, S (2k)` before it. -/
lemma star_pos_of_inGap (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)} (hpS : Per k S)
    (hcS : CircOrd k S) (hRS : R 0 ≠ S 0) (hg : InGap k S 0 (R 0)) :
    (∀ i j, i < j → j ≤ k → lift (R 0) (S i) < lift (R 0) (S j)) ∧
    (∀ i j, k + 1 ≤ i → i < j → j ≤ 2 * k → lift (R 0) (S i) < lift (R 0) (S j)) ∧
    (∀ i, k + 1 ≤ i → i ≤ 2 * k → 0 < lift (R 0) (S i) ∧ lift (R 0) (S i) < lift (R 0) (S 0)) ∧
    (∀ i, 1 ≤ i → i ≤ k → lift (R 0) (S 0) < lift (R 0) (S i)) := by
  rw [inGap_lo hpS hcS (by omega)] at hg
  simp only [Nat.zero_add] at hg
  have hsum := lift_add_lift_eq hRS
  have hconv : ∀ t, lift (R 0) t = if lift (S 0) (R 0) ≤ lift (S 0) t
      then lift (S 0) t - lift (S 0) (R 0) else 2 * n + lift (S 0) t - lift (S 0) (R 0) :=
    fun t => lift_base (S 0) (R 0) t
  have hlo : ∀ i, i ≤ k → lift (R 0) (S i) = 2 * n + lift (S 0) (S i) - lift (S 0) (R 0) := by
    intro i hi
    rw [hconv, if_neg]
    intro h
    have : lift (S 0) (S i) ≤ lift (S 0) (S k) := by
      rcases Nat.lt_or_ge i k with h' | h'
      · exact (hcS i k h' (by omega)).le
      · rw [show i = k by omega]
    omega
  have hhi : ∀ i, k + 1 ≤ i → i ≤ 2 * k →
      lift (R 0) (S i) = lift (S 0) (S i) - lift (S 0) (R 0) := by
    intro i hi hik
    rw [hconv, if_pos]
    have : lift (S 0) (S (k + 1)) ≤ lift (S 0) (S i) := by
      rcases Nat.lt_or_ge (k + 1) i with h' | h'
      · exact (hcS _ _ h' hik).le
      · rw [show i = k + 1 by omega]
    omega
  have hS0 : lift (R 0) (S 0) = 2 * n - lift (S 0) (R 0) := by omega
  refine ⟨fun i j hij hj => ?_, fun i j hi hij hj => ?_, fun i hi hik => ?_, fun i hi hik => ?_⟩
  · rw [hlo i (by omega), hlo j hj]
    have := hcS i j hij (by omega)
    have := lift_lt (S 0) (R 0)
    omega
  · rw [hhi i hi (by omega), hhi j (by omega) hj]
    have := hcS i j hij hj
    have := hcS k (k + 1) (by omega) (by omega)
    rcases Nat.lt_or_ge (k + 1) i with h | h
    · have := hcS (k + 1) i h (by omega)
      omega
    · have e : i = k + 1 := by omega
      subst e
      omega
  · rw [hhi i hi hik, hS0]
    have : lift (S 0) (S (k + 1)) ≤ lift (S 0) (S i) := by
      rcases Nat.lt_or_ge (k + 1) i with h' | h'
      · exact (hcS _ _ h' hik).le
      · rw [show i = k + 1 by omega]
    have := lift_lt (S 0) (S i)
    omega
  · rw [hlo i hik, hS0]
    have := hcS 0 i (by omega) (by omega)
    rw [lift_self] at this
    have := lift_lt (S 0) (R 0)
    omega

lemma IsStar.edge {L : ℕ → Fin (2 * n)} (h : IsStar k T L) (i : ℕ) : InE T (L i, L (i + k)) :=
  h.2.2 i

/-- The other star edge at `L (i+k)`, written from `L (i - 1)`. -/
lemma IsStar.edge' {L : ℕ → Fin (2 * n)} (h : IsStar k T L) {i : ℕ} (hi : 1 ≤ i) :
    InE T (L (i - 1), L (i + k)) := by
  have := h.2.2 (i + k)
  rw [show i + k + k = (i - 1) + (2 * k + 1) by omega, h.1] at this
  exact inE_swap this

/-- Gaps of `S` at `S b`, `1 ≤ b ≤ k`, in lifts from a point `z` in the gap at `S 0`. -/
lemma inGap_S_lo (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hpS : Per k S) (hcS : CircOrd k S)
    {z : Fin (2 * n)} {b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    (hord : lift z (S (b + k)) < lift z (S (b + k + 1))) (t : Fin (2 * n)) :
    InGap k S b t ↔ lift z (S (b + k)) < lift z t ∧ lift z t < lift z (S (b + k + 1)) := by
  rw [inGap_iff_arc hpS hcS hk, arc_base z _ _ t hord]

/-- Gaps of `S` at `S b`, `k + 1 ≤ b ≤ 2k`, in lifts from a point `z`. -/
lemma inGap_S_hi (hk : 1 ≤ k) {S : ℕ → Fin (2 * n)} (hpS : Per k S) (hcS : CircOrd k S)
    {z : Fin (2 * n)} {b : ℕ} (hb : k + 1 ≤ b) (hbk : b ≤ 2 * k)
    (hord : lift z (S (b - k - 1)) < lift z (S (b - k))) (t : Fin (2 * n)) :
    InGap k S b t ↔ lift z (S (b - k - 1)) < lift z t ∧ lift z t < lift z (S (b - k)) := by
  rw [inGap_iff_arc hpS hcS hk, show b + k = (b - k - 1) + (2 * k + 1) by omega, hpS,
    show b - k - 1 + (2 * k + 1) + 1 = (b - k) + (2 * k + 1) by omega, hpS,
    arc_base z _ _ t hord]

/-- Chains with a separating value. -/
lemma length_le_of_chainSep (hT : NoCrossing k T) (x : Fin (2 * n)) (len : ℕ)
    (f : ℕ → Fin (2 * n) × Fin (2 * n)) (hmem : ∀ i, i < len → InE T (f i))
    (hstep : ∀ i, i + 1 < len →
      lift x (f i).1 < lift x (f (i + 1)).1 ∧ lift x (f i).2 < lift x (f (i + 1)).2)
    (Q : ℕ) (hsep : (∀ i, i < len → lift x (f i).1 < Q ∧ Q ≤ lift x (f i).2) ∨
      (∀ i, i < len → lift x (f i).1 ≤ Q ∧ Q < lift x (f i).2)) : len ≤ k := by
  apply length_le_of_chainFn hT x len f hmem hstep
  intro i hi j hj
  rcases hsep with h | h
  · exact lt_of_lt_of_le (h j hj).1 (h i hi).2
  · exact lt_of_le_of_lt (h j hj).1 (h i hi).2

end ZetaLis.KStar
