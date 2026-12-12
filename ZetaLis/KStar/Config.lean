import ZetaLis.KStar.Star

/-!
# Every relevant angle lies in a star: configurations (towards (T1))
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ}

lemma CircOrd.of_rotate {L : ℕ → Fin (2 * n)} (hp : Per k L) (r : ℕ)
    (h : CircOrd k (fun i => L (i + r))) : CircOrd k L := by
  have hm : 0 < 2 * k + 1 := by omega
  have h2 := h.rotate (hp.add r) (2 * k + 1 - r % (2 * k + 1))
  have e : ∀ i, L (i + (2 * k + 1 - r % (2 * k + 1)) + r) = L i := by
    intro i
    have hr := Nat.mod_add_div r (2 * k + 1)
    have hlt := Nat.mod_lt r hm
    have : i + (2 * k + 1 - r % (2 * k + 1)) + r = i + (2 * k + 1) * (r / (2 * k + 1) + 1) := by
      rw [Nat.mul_succ]
      omega
    rw [this, hp.mod, Nat.add_mul_mod_self_left, ← hp.mod]
  intro i j hij hj
  have := h2 i j hij hj
  simp only [e] at this
  exact this

/-- Competitors of a configuration `L` (proof of [PS, Theorem 4.1]): chords `[b' i, a' i]`
(`1 ≤ i ≤ k - 1`) of `T`, sorted, with `b' i` between `L 0` and `L k` and `a' i` between `L (k+1)`
and `L 0`, in lifts from `L 0`. -/
def IsChainAt (T : Finset (Seg n)) (L : ℕ → Fin (2 * n)) (b' a' : ℕ → Fin (2 * n)) : Prop :=
  (∀ i j, 1 ≤ i → i < j → j + 1 ≤ k →
    lift (L 0) (b' i) < lift (L 0) (b' j) ∧ lift (L 0) (a' i) < lift (L 0) (a' j)) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ k → 0 < lift (L 0) (b' i) ∧ lift (L 0) (b' i) < lift (L 0) (L k) ∧
    lift (L 0) (L (k + 1)) < lift (L 0) (a' i)) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ k → InE T (b' i, a' i))

/-- The competitor `(b', a')` is farther from `L 0` than the chords of `L`. -/
def Farther (L : ℕ → Fin (2 * n)) (b' a' : ℕ → Fin (2 * n)) : Prop :=
  ∀ i, 1 ≤ i → i + 1 ≤ k → lift (L 0) (L i) ≤ lift (L 0) (b' i) ∧
    lift (L 0) (a' i) ≤ lift (L 0) (L (i + k + 1))

variable (k) in
/-- A valid configuration (proof of [PS, Theorem 4.1]): `L 0, …, L (2k)` in counterclockwise
order, `(L k, L (k+1))` an angle of `T` at `L 0`, chords `[L i, L (i + k + 1)]` in `T`, and no
farther competitor. -/
def Valid (T : Finset (Seg n)) (L : ℕ → Fin (2 * n)) : Prop :=
  Per k L ∧ CircOrd k L ∧ IsAngle T (L 0) (L k) (L (k + 1)) ∧
    (∀ i, 1 ≤ i → i + 1 ≤ k → InE T (L i, L (i + k + 1))) ∧
    ∀ b' a', IsChainAt (k := k) T L b' a' → Farther (k := k) L b' a' →
      ∀ i, 1 ≤ i → i + 1 ≤ k → b' i = L i ∧ a' i = L (i + k + 1)

/-- Lifts from `u = L (k+1)` of the configuration: the counterclockwise order from `u` is
`u, a_1, …, a_{k-1}, v, b_1, …, b_{k-1}, w`. -/
lemma uOrder {L : ℕ → Fin (2 * n)} (hp : Per k L) (hc : CircOrd k L) :
    ∀ i j, i < j → j ≤ 2 * k →
      lift (L (k + 1)) (L (i + (k + 1))) < lift (L (k + 1)) (L (j + (k + 1))) := by
  have := hc.rotate hp (k + 1)
  intro i j hij hj
  have h := this i j hij hj
  simpa using h

lemma Per.at_zero {L : ℕ → Fin (2 * n)} (hp : Per k L) : L (k + (k + 1)) = L 0 := by
  rw [show k + (k + 1) = 0 + (2 * k + 1) by omega, hp]

lemma Per.at_b {L : ℕ → Fin (2 * n)} (hp : Per k L) (i : ℕ) : L (k + i + (k + 1)) = L i := by
  rw [show k + i + (k + 1) = i + (2 * k + 1) by omega, hp]

lemma Per.at_w {L : ℕ → Fin (2 * n)} (hp : Per k L) : L (2 * k + (k + 1)) = L k := by
  rw [show 2 * k + (k + 1) = k + (2 * k + 1) by omega, hp]

section UFacts

variable {L : ℕ → Fin (2 * n)} (hp : Per k L) (hc : CircOrd k L)
include hp hc

lemma u_a_pos {i : ℕ} (hi : 1 ≤ i) (hik : i + 1 ≤ k) : 0 < lift (L (k + 1)) (L (i + k + 1)) := by
  have := uOrder hp hc 0 i (by omega) (by omega)
  rw [Nat.zero_add, lift_self] at this
  exact this

lemma u_a_mono {i j : ℕ} (hij : i < j) (hj : j + 1 ≤ k) :
    lift (L (k + 1)) (L (i + k + 1)) < lift (L (k + 1)) (L (j + k + 1)) :=
  uOrder hp hc i j hij (by omega)

lemma u_a_v {i : ℕ} (hik : i + 1 ≤ k) :
    lift (L (k + 1)) (L (i + k + 1)) < lift (L (k + 1)) (L 0) := by
  have := uOrder hp hc i k (by omega) (by omega)
  rwa [hp.at_zero] at this

lemma u_v_b {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    lift (L (k + 1)) (L 0) < lift (L (k + 1)) (L i) := by
  have := uOrder hp hc k (k + i) (by omega) (by omega)
  rwa [hp.at_zero, hp.at_b] at this

lemma u_b_mono {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    lift (L (k + 1)) (L i) < lift (L (k + 1)) (L j) := by
  have := uOrder hp hc (k + i) (k + j) (by omega) (by omega)
  rwa [hp.at_b, hp.at_b] at this

lemma u_v_pos (hk : 1 ≤ k) : 0 < lift (L (k + 1)) (L 0) := by
  have := uOrder hp hc 0 k (by omega) (by omega)
  rw [hp.at_zero, Nat.zero_add, lift_self] at this
  exact this

end UFacts

/-- Lifts from `v = L 0` in terms of lifts from `u = L (k+1)`, for points after `v`. -/
lemma lift_v_of_ge {L : ℕ → Fin (2 * n)} {t : Fin (2 * n)}
    (h : lift (L (k + 1)) (L 0) ≤ lift (L (k + 1)) t) :
    lift (L 0) t = lift (L (k + 1)) t - lift (L (k + 1)) (L 0) := by
  rw [lift_base (L (k + 1)) (L 0) t, if_pos h]

/-- Lifts from `v = L 0` in terms of lifts from `u = L (k+1)`, for points before `v`. -/
lemma lift_v_of_lt {L : ℕ → Fin (2 * n)} {t : Fin (2 * n)}
    (h : lift (L (k + 1)) t < lift (L (k + 1)) (L 0)) :
    lift (L 0) t = 2 * n + lift (L (k + 1)) t - lift (L (k + 1)) (L 0) := by
  rw [lift_base (L (k + 1)) (L 0) t, if_neg (by omega)]

end ZetaLis.KStar
