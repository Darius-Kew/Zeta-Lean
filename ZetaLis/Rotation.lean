import ZetaLis.Statistic

/-!
# Rotation invariance (Section 4)

**Theorem 1.** `ζ(rot w) = ζ(w)`.

The proof follows Section 4: window coordinates at cut `t` for `w` equal window coordinates at
cut `t - 1` for `rot w`, so `W_{t-1}(rot w) = W_t(w)`.
-/

namespace ZetaLis

open Finset

variable {n : ℕ} [NeZero n]

/-- `W_{t-1}(rot w) = W_t(w)` (proof of Theorem 1). -/
lemma windowSeq_rot (t : Fin n) (w : Equiv.Perm (Fin n)) :
    windowSeq (t - 1) (rot w) = windowSeq t w := by
  unfold windowSeq
  congr 1
  funext p
  have h1 : t - 1 + p + 1 = t + p := by abel
  have h2 : win (t - 1) (w (t + p) - 1) = win t (w (t + p)) := by
    unfold win
    congr 1
    abel
  simp only [rot_apply, h1, h2]

/-- **Theorem 1 (rotation invariance).** -/
theorem zeta_rot (w : Equiv.Perm (Fin n)) : zeta (rot w) = zeta w := by
  unfold zeta zetaAt
  apply le_antisymm
  · apply Finset.sup_le
    intro t _
    have h := windowSeq_rot (t + 1) w
    rw [add_sub_cancel_right] at h
    rw [h]
    exact Finset.le_sup (f := fun t => lis (windowSeq t w)) (mem_univ (t + 1))
  · apply Finset.sup_le
    intro t _
    rw [← windowSeq_rot t w]
    exact Finset.le_sup (f := fun t => lis (windowSeq t (rot w))) (mem_univ (t - 1))

end ZetaLis
