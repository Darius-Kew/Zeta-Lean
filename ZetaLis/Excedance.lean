import ZetaLis.Rotation

/-!
# `ζ` through weak excedances (Section 1.1 and Lemma 2.1 of the paper)

* `ZetaLis.windowSeq_eq_rot_iterate`: `W_t(w) = W_0(rot^t w)`.
* `ZetaLis.windowSeq_zero`: `W_0(u)` is the subword of the values of `u` at its weak excedances
  `u(i) ≥ i`.
* `ZetaLis.zeta_eq_sup_excedance`: `ζ(w)` is the largest `LIS` of the weak-excedance subword of a
  rotation of `w`.
-/

namespace ZetaLis

open Fin.NatCast

open Finset

variable {n : ℕ} [NeZero n]

/-- `W_t(w) = W_0(rot^t w)` (Lemma 2.1 of the paper). -/
theorem windowSeq_eq_rot_iterate (k : ℕ) (w : Equiv.Perm (Fin n)) :
    windowSeq (k : Fin n) w = windowSeq 0 (rot^[k] w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih (rot w), ← windowSeq_rot ((k + 1 : ℕ) : Fin n) w]
    congr 1
    push_cast
    exact add_sub_cancel_right _ _

/-- The weak-excedance subword: the values `u(i)` at the positions with `u(i) ≥ i`, in order. -/
def excedanceWord (u : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).filterMap fun i => if i.val ≤ (u i).val then some (u i).val else none

/-- `W_0(u)` is the weak-excedance subword of `u` (Lemma 2.1 of the paper). -/
theorem windowSeq_zero (u : Equiv.Perm (Fin n)) : windowSeq 0 u = excedanceWord u := by
  unfold windowSeq win excedanceWord
  simp only [sub_zero, zero_add]

/-- **The definition of `ζ` in Section 1.1 of the paper.** `ζ(w)` is the largest `LIS` of the
weak-excedance subword of a rotation of `w`. -/
theorem zeta_eq_sup_excedance (w : Equiv.Perm (Fin n)) :
    zeta w = univ.sup fun t : Fin n => lis (excedanceWord (rot^[t.val] w)) := by
  unfold zeta zetaAt
  congr 1
  funext t
  rw [← windowSeq_zero, ← windowSeq_eq_rot_iterate, Fin.cast_val_eq_self]

end ZetaLis
