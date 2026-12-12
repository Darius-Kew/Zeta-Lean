import ZetaLis.T2.Steps

/-!
# The pseudoline duality: injectivity of the initial positions
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

section Inj

variable (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n)
include hT hk hkn

/-- The direction `y` lies in the half-open angle `(L (i+k), L (i+k+1)]` of the star at `x`. -/
lemma sig_angle {x y : Fin (2 * n)} (h1 : k < lift x y) (h2 : lift x y + k ≤ 2 * n)
    {L : ℕ → Fin (2 * n)} (hL : IsStar k T L) (hX : sig k T x y = angSet k L) :
    ∃ i, L i = x ∧ L (i + k) = prevNb T x y ∧ lift x (L (i + k)) < lift x y ∧
      lift x y ≤ lift x (L (i + k + 1)) := by
  obtain ⟨-, hp⟩ := sig_mem hT hk hkn h1 h2
  rw [hX, mem_angSet hL.1] at hp
  obtain ⟨i, e0, e1⟩ := hp
  obtain ⟨-, -, p2, p3⟩ := prevNb_rel hT hk hkn h1 h2
  refine ⟨i, e0, e1, by rw [e1]; exact p2, ?_⟩
  have hA := hL.isAngle hT.1 i
  rw [e0, e1] at hA
  by_contra hc
  push_neg at hc
  have := p3 _ hA.2.1 hc
  have := hA.2.2.1
  omega

omit hT hk hkn in
lemma Per.eq_of_succ {L : ℕ → Fin (2 * n)} (hp : Per k L) (hc : CircOrd k L) {i j c : ℕ}
    (h : L (i + c) = L (j + c)) : L i = L j := by
  rw [hp.mod (i + c), hp.mod (j + c)] at h
  have := hc.inj (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)))
    (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) h
  exact hp.congr (Nat.ModEq.add_right_cancel' c this)

/-- **A star is seen in a given direction from only one of its vertices.** -/
lemma sig_inj {x x' y : Fin (2 * n)} (h1 : k < lift x y) (h2 : lift x y + k ≤ 2 * n)
    (h1' : k < lift x' y) (h2' : lift x' y + k ≤ 2 * n) (he : sig k T x y = sig k T x' y) :
    x = x' := by
  obtain ⟨hX, -⟩ := sig_mem hT hk hkn h1 h2
  obtain ⟨L, hL, hXL⟩ := (mem_Stars hT.1 hk).1 hX
  obtain ⟨i, e0, -, a1, a2⟩ := sig_angle hT hk hkn h1 h2 hL hXL
  obtain ⟨j, f0, -, b1, b2⟩ := sig_angle hT hk hkn h1' h2' hL (he ▸ hXL)
  rw [← e0, ← f0]
  rw [← e0] at a1 a2
  rw [← f0] at b1 b2
  rcases Nat.lt_or_ge (lift (L i) y) (lift (L i) (L (i + k + 1))) with ha | ha <;>
    rcases Nat.lt_or_ge (lift (L j) y) (lift (L j) (L (j + k + 1))) with hb | hb
  · exact inGap_unique hk hL.1 hL.2.1 (b := i) (b' := j) ⟨a1, ha⟩ ⟨b1, hb⟩
  · have hy : L (j + k + 1) = y :=
      lift_inj.1 (show lift (L j) (L (j + k + 1)) = lift (L j) y by omega)
    exact absurd hy (not_vertex_of_inGap hk hL.1 hL.2.1 (b := i) ⟨a1, ha⟩ _)
  · have hy : L (i + k + 1) = y :=
      lift_inj.1 (show lift (L i) (L (i + k + 1)) = lift (L i) y by omega)
    exact absurd hy (not_vertex_of_inGap hk hL.1 hL.2.1 (b := j) ⟨b1, hb⟩ _)
  · have hy : L (i + k + 1) = y :=
      lift_inj.1 (show lift (L i) (L (i + k + 1)) = lift (L i) y by omega)
    have hy' : L (j + k + 1) = y :=
      lift_inj.1 (show lift (L j) (L (j + k + 1)) = lift (L j) y by omega)
    exact hL.1.eq_of_succ hL.2.1 (c := k + 1) (by rw [← Nat.add_assoc, ← Nat.add_assoc, hy, hy'])

/-- **The initial stars of opposite signs differ.** No star is seen in direction `n` from a vertex
`a < N` and in direction `0` from a vertex `n + b`, `b < N`. -/
lemma sig_ne_cross {N a b : ℕ} (hN : N + k = n) (ha : a < N) (hb : b < N) :
    sig k T (vtx a) (vtx n) ≠ sig k T (vtx (b + n)) (vtx (n + n)) := by
  intro he
  have l1 : lift (vtx (n := n) a) (vtx n) = n - a := lift_vtx (by omega) (by omega)
  have l2 : lift (vtx (n := n) (b + n)) (vtx (n + n)) = n - b := by
    rw [lift_vtx (by omega) (by omega)]; omega
  have l3 : lift (vtx (n := n) a) (vtx (b + n)) = n + b - a := by
    rw [lift_vtx (by omega) (by omega)]; omega
  have l4 : lift (vtx (n := n) (b + n)) (vtx a) = n + a - b := by
    rw [← vtx_add_two_n a, lift_vtx (by omega) (by omega)]; omega
  obtain ⟨hX, -⟩ := sig_mem hT hk hkn (x := vtx a) (y := vtx n) (by omega) (by omega)
  obtain ⟨L, hL, hXL⟩ := (mem_Stars hT.1 hk).1 hX
  obtain ⟨i, e0, -, a1, -⟩ := sig_angle hT hk hkn (x := vtx a) (y := vtx n) (by omega)
    (by omega) hL hXL
  obtain ⟨j, f0, -, b1, -⟩ := sig_angle hT hk hkn (x := vtx (b + n)) (y := vtx (n + n))
    (by omega) (by omega) hL (he ▸ hXL)
  have hmod := mod_rot k i j 0
  simp only [Nat.add_zero] at hmod
  have hmlt := Nat.mod_lt (j + 2 * k * i) (show 0 < 2 * k + 1 by omega)
  generalize (j + 2 * k * i) % (2 * k + 1) = m at hmod hmlt
  have hLm : L (m + i) = L j := hL.1.congr hmod
  have hc1 := hL.2.1.rotate hL.1 i
  have hmk : k < m := by
    by_contra hcon
    push_neg at hcon
    have h' : lift (L (0 + i)) (L (m + i)) ≤ lift (L (0 + i)) (L (k + i)) := by
      rcases Nat.lt_or_ge m k with h | h
      · exact (hc1 m k h (by omega)).le
      · rw [show m = k by omega]
    rw [Nat.zero_add, hLm, f0, show k + i = i + k by omega, e0] at h'
    omega
  have hc2 := hL.2.1.rotate hL.1 (m + i)
  have h' : lift (L (0 + (m + i))) (L (2 * k + 1 - m + (m + i))) ≤
      lift (L (0 + (m + i))) (L (k + (m + i))) := by
    rcases Nat.lt_or_ge (2 * k + 1 - m) k with h | h
    · exact (hc2 _ k h (by omega)).le
    · rw [show 2 * k + 1 - m = k by omega]
  simp only [Nat.zero_add] at h'
  rw [show 2 * k + 1 - m + (m + i) = i + (2 * k + 1) by omega, hL.1, e0, hLm, f0,
    hL.1.congr (i := k + (m + i)) (j := j + k) (by
      have := Nat.ModEq.add_left k (show Nat.ModEq (2 * k + 1) (m + i) j from hmod)
      rw [Nat.add_comm j k]
      exact this)] at h'
  omega

end Inj

end ZetaLis.KStar
