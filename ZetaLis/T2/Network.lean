import ZetaLis.T2.SigInj

/-!
# The pseudoline duality: the network

The type-`B` word `(s_0 s_1 ⋯ s_{N-1})^n`, unfolded to signed positions `Fin (2N)` (position `+j`
is `N - 1 + j`, position `-j` is `N - j`).
-/

namespace ZetaLis.KStar

open Finset

/-- The letter `s_d` of `B_N`, acting on the `2N` signed positions: `s_0` exchanges `-1` and `+1`,
`s_d` exchanges `±d` and `±(d+1)`. -/
def tau (N d : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  if h : d = 0 ∧ 0 < N then Equiv.swap ⟨N - 1, by omega⟩ ⟨N, by omega⟩
  else if h' : 0 < d ∧ d < N then
    Equiv.swap ⟨N - 1 + d, by omega⟩ ⟨N + d, by omega⟩ *
      Equiv.swap ⟨N - d, by omega⟩ ⟨N - 1 - d, by omega⟩
  else 1

lemma swap_val {m : ℕ} (a b x : Fin m) : (Equiv.swap a b x).val =
    if x.val = a.val then b.val else if x.val = b.val then a.val else x.val := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : x = a
  · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (Fin.ext h))]
    by_cases h2 : x = b
    · rw [if_pos h2, if_pos (congrArg Fin.val h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (Fin.ext h))]

lemma tau_zero_val {N : ℕ} (hN : 0 < N) (p : Fin (2 * N)) :
    (tau N 0 p).val = if p.val = N - 1 then N else if p.val = N then N - 1 else p.val := by
  unfold tau
  rw [dif_pos ⟨rfl, hN⟩, swap_val]

lemma tau_val {N d : ℕ} (hd : 0 < d) (hdN : d < N) (p : Fin (2 * N)) :
    (tau N d p).val = if p.val = N - 1 + d then N + d else if p.val = N + d then N - 1 + d
      else if p.val = N - d then N - 1 - d else if p.val = N - 1 - d then N - d else p.val := by
  unfold tau
  rw [dif_neg (by omega), dif_pos ⟨hd, hdN⟩, Equiv.Perm.mul_apply, swap_val, swap_val]
  simp only
  split_ifs <;> omega

variable {n : ℕ} [NeZero n] {k : ℕ} {U : Finset (Seg n)}

variable (k U) in
/-- The star at position `p` before letter `(r, d)`. -/
noncomputable def state (N r d : ℕ) (p : Fin (2 * N)) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  if N ≤ p.val then starAt k U 0 r d (p.val + 1 - N) else starAt k U n r d (N - p.val)

variable (U) in
open Classical in
/-- The letter `(r, d)`: `s_d` if the segment `[r + d, n + r]` is not in `U`, else nothing. -/
noncomputable def letterU (N r d : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  if InE U (vtx (r + d), vtx (n + r)) then 1 else tau N d

section Network

variable (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n) {N : ℕ} (hN : N + k = n)
include hU hk hkn hN

/-- **One step of the network.** -/
theorem state_step {r d : ℕ} (hd : d < N) (p : Fin (2 * N)) :
    state k U N r (d + 1) p = state k U N r d (letterU U N r d p) := by
  unfold letterU
  by_cases hin : InE U (vtx (r + d), vtx (n + r))
  · rw [if_pos hin, Equiv.Perm.one_apply]
    unfold state
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · by_cases hp : N ≤ p.val
      · rw [if_pos hp, if_pos hp]
        by_cases hj : p.val + 1 - N = 1
        · rw [hj]; exact (step_zero_absent hU hk hkn hN hin).1
        · exact step_other (by omega) (by omega)
      · rw [if_neg hp, if_neg hp]
        by_cases hj : N - p.val = 1
        · rw [hj]; exact (step_zero_absent hU hk hkn hN hin).2
        · exact step_other (by omega) (by omega)
    · by_cases hp : N ≤ p.val
      · rw [if_pos hp, if_pos hp]
        by_cases hj : p.val + 1 - N = d
        · rw [hj]; exact (step_absent hU hk hkn hN (Or.inl rfl) hd0 hd hin).1
        by_cases hj' : p.val + 1 - N = d + 1
        · rw [hj']; exact (step_absent hU hk hkn hN (Or.inl rfl) hd0 hd hin).2
        exact step_other hj hj'
      · rw [if_neg hp, if_neg hp]
        by_cases hj : N - p.val = d
        · rw [hj]; exact (step_absent hU hk hkn hN (Or.inr rfl) hd0 hd hin).1
        by_cases hj' : N - p.val = d + 1
        · rw [hj']; exact (step_absent hU hk hkn hN (Or.inr rfl) hd0 hd hin).2
        exact step_other hj hj'
  · rw [if_neg hin]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · have hv := tau_zero_val (show 0 < N by omega) p
      unfold state
      by_cases h1 : p.val = N
      · rw [if_neg (show p.val ≠ N - 1 by omega), if_pos h1] at hv
        rw [if_pos (by omega), if_neg (by omega), hv, show p.val + 1 - N = 1 by omega,
          show N - (N - 1) = 1 by omega]
        exact (step_zero_present hU hk hkn hN hin).1
      by_cases h2 : p.val = N - 1
      · rw [if_pos h2] at hv
        rw [if_neg (by omega), if_pos (by omega), hv, show N - p.val = 1 by omega,
          show N + 1 - N = 1 by omega]
        exact (step_zero_present hU hk hkn hN hin).2
      rw [if_neg h2, if_neg h1] at hv
      have e : tau N 0 p = p := Fin.ext hv
      rw [e]
      by_cases hp : N ≤ p.val
      · rw [if_pos hp, if_pos hp]
        exact step_other (by omega) (by omega)
      · rw [if_neg hp, if_neg hp]
        exact step_other (by omega) (by omega)
    · have hv := tau_val hd0 hd p
      unfold state
      by_cases h1 : p.val = N - 1 + d
      · rw [if_pos h1] at hv
        rw [if_pos (by omega), if_pos (by omega), hv, show p.val + 1 - N = d by omega,
          show N + d + 1 - N = d + 1 by omega]
        exact (step_present hU hk hkn hN (Or.inl rfl) hd0 hd hin).1
      by_cases h2 : p.val = N + d
      · rw [if_neg h1, if_pos h2] at hv
        rw [if_pos (by omega), if_pos (by omega), hv, show p.val + 1 - N = d + 1 by omega,
          show N - 1 + d + 1 - N = d by omega]
        exact (step_present hU hk hkn hN (Or.inl rfl) hd0 hd hin).2
      by_cases h3 : p.val = N - d
      · rw [if_neg h1, if_neg h2, if_pos h3] at hv
        rw [if_neg (by omega), if_neg (by omega), hv, show N - p.val = d by omega,
          show N - (N - 1 - d) = d + 1 by omega]
        exact (step_present hU hk hkn hN (Or.inr rfl) hd0 hd hin).1
      by_cases h4 : p.val = N - 1 - d
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at hv
        rw [if_neg (by omega), if_neg (by omega), hv, show N - p.val = d + 1 by omega,
          show N - (N - d) = d by omega]
        exact (step_present hU hk hkn hN (Or.inr rfl) hd0 hd hin).2
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4] at hv
      have e : tau N d p = p := Fin.ext hv
      rw [e]
      by_cases hp : N ≤ p.val
      · rw [if_pos hp, if_pos hp]
        exact step_other (by omega) (by omega)
      · rw [if_neg hp, if_neg hp]
        exact step_other (by omega) (by omega)

/-- **The end of a copy.** -/
theorem state_copy (r : ℕ) (p : Fin (2 * N)) : state k U N (r + 1) 0 p = state k U N r N p := by
  have hp := p.isLt
  unfold state
  by_cases h : N ≤ p.val
  · rw [if_pos h, if_pos h]
    exact step_copy hU hk hkn hN (Or.inl rfl) (by omega) (by omega)
  · rw [if_neg h, if_neg h]
    exact step_copy hU hk hkn hN (Or.inr rfl) (by omega) (by omega)

omit hU hk hkn in
/-- **After the last letter**, every position holds the star of the opposite position. -/
theorem state_last (p : Fin (2 * N)) : state k U N n 0 p = state k U N 0 0 (Fin.revPerm p) := by
  have hp := p.isLt
  unfold state starAt
  rw [Fin.revPerm_apply, Fin.val_rev]
  by_cases h : N ≤ p.val
  · rw [if_pos h, if_neg (by omega), coordP_gt (by omega), coordP_gt (by omega)]
    simp only
    congr 2 <;> omega
  · rw [if_neg h, if_pos (by omega), coordP_gt (by omega), coordP_gt (by omega)]
    simp only
    rw [show n + (N - p.val) - 1 + n = (0 + (2 * N - (p.val + 1) + 1 - N) - 1 + 0) + 2 * n by omega,
      vtx_add_two_n, show n + n + n = n + 0 + 0 + 2 * n by omega, vtx_add_two_n]

omit hU hk hkn hN in
lemma state_zero_pos (p : Fin (2 * N)) (h : N ≤ p.val) :
    state k U N 0 0 p = sig k U (vtx (p.val - N)) (vtx n) := by
  unfold state starAt
  rw [if_pos h, coordP_gt (by omega)]
  simp only
  congr 2 <;> omega

omit hU hk hkn hN in
lemma state_zero_neg (p : Fin (2 * N)) (h : p.val < N) :
    state k U N 0 0 p = sig k U (vtx (N - 1 - p.val + n)) (vtx (n + n)) := by
  unfold state starAt
  rw [if_neg (by omega), coordP_gt (by omega)]
  simp only
  congr 2 <;> omega

/-- **The initial stars are distinct.** -/
theorem state_zero_injective : Function.Injective (state k U N 0 0) := by
  have hT := isKTri_of_cs hU hk hkn
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have lpos : ∀ a, a < N → lift (vtx (n := n) a) (vtx n) = n - a := fun a ha =>
    lift_vtx (by omega) (by omega)
  have lneg : ∀ a, a < N → lift (vtx (n := n) (a + n)) (vtx (n + n)) = n - a := fun a ha => by
    rw [lift_vtx (by omega) (by omega)]; omega
  apply Fin.ext
  by_cases h1 : N ≤ p.val <;> by_cases h2 : N ≤ q.val
  · rw [state_zero_pos p h1, state_zero_pos q h2] at hpq
    have := sig_inj hT hk hkn (by rw [lpos _ (by omega)]; omega) (by rw [lpos _ (by omega)]; omega)
      (by rw [lpos _ (by omega)]; omega) (by rw [lpos _ (by omega)]; omega) hpq
    rw [vtx_eq_iff, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · rw [state_zero_pos p h1, state_zero_neg q (by omega)] at hpq
    exact absurd hpq (sig_ne_cross hT hk hkn hN (by omega) (by omega))
  · rw [state_zero_neg p (by omega), state_zero_pos q h2] at hpq
    exact absurd hpq.symm (sig_ne_cross hT hk hkn hN (by omega) (by omega))
  · rw [state_zero_neg p (by omega), state_zero_neg q (by omega)] at hpq
    have := sig_inj hT hk hkn (by rw [lneg _ (by omega)]; omega) (by rw [lneg _ (by omega)]; omega)
      (by rw [lneg _ (by omega)]; omega) (by rw [lneg _ (by omega)]; omega) hpq
    rw [vtx_eq_iff, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

end Network

variable (U) in
/-- The product of the letters `(r, 0), …, (r, d - 1)` of copy `r`. -/
noncomputable def copyProdU (N r d : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  ((List.range d).map (letterU U N r)).prod

variable (U) in
/-- The product of the letters of the first `r` copies. -/
noncomputable def prefProdU (N r : ℕ) : Equiv.Perm (Fin (2 * N)) :=
  ((List.range r).map fun r' => copyProdU U N r' N).prod

section Evolution

variable (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n) {N : ℕ} (hN : N + k = n)
include hU hk hkn hN

lemma state_inner {r : ℕ} {A : Equiv.Perm (Fin (2 * N))}
    (h0 : state k U N r 0 = state k U N 0 0 ∘ ⇑A) :
    ∀ d, d ≤ N → state k U N r d = state k U N 0 0 ∘ ⇑(A * copyProdU U N r d) := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [h0]
    simp [copyProdU]
  | succ d ih =>
    intro hd
    funext p
    rw [state_step hU hk hkn hN (by omega), ih (by omega)]
    simp only [Function.comp_apply, copyProdU, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply]

lemma state_outer : ∀ r, state k U N r 0 = state k U N 0 0 ∘ ⇑(prefProdU U N r) := by
  intro r
  induction r with
  | zero => simp [prefProdU]
  | succ r ih =>
    funext p
    rw [state_copy hU hk hkn hN, state_inner hU hk hkn hN ih N le_rfl]
    simp only [Function.comp_apply, prefProdU, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

/-- **The duality theorem.** For a centrally symmetric `k`-triangulation `U` of the `2n`-gon, the
letters `(r, d)` of `(s_0 ⋯ s_{N-1})^n` with `[r + d, n + r] ∉ U` multiply to the longest element
`w_0` of `B_N`, which acts on the signed positions as the reversal. -/
theorem prefProdU_eq_rev : prefProdU U N n = Fin.revPerm := by
  have h1 := state_outer hU hk hkn hN n
  have hinj := state_zero_injective hU hk hkn hN
  ext p
  have h2 := congrFun h1 p
  rw [state_last hN, Function.comp_apply] at h2
  rw [hinj h2]

end Evolution

end ZetaLis.KStar
