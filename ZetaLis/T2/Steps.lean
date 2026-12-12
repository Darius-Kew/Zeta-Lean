import ZetaLis.T2.Sig

/-!
# The pseudoline duality: coordinates and local steps
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {U : Finset (Seg n)}

lemma rho_vtx (a : ℕ) : rho (vtx (n := n) a) = vtx (a + n) := by
  apply Fin.ext
  rw [rho_val, vtx_val, vtx_val, ← Nat.mod_add_mod a (2 * n) n]
  have h := Nat.mod_lt a (show 0 < 2 * n by have := NeZero.pos n; omega)
  generalize a % (2 * n) = c at h ⊢
  split_ifs with h'
  · rw [Nat.mod_eq_of_lt (show c + n < 2 * n by omega)]
  · rw [Nat.mod_eq_sub_mod (show 2 * n ≤ c + n by omega),
      Nat.mod_eq_of_lt (show c + n - 2 * n < 2 * n by omega)]
    omega

lemma vtx_add_n_add_n (a : ℕ) : vtx (n := n) (a + n + n) = vtx a := by
  rw [show a + n + n = a + 2 * n by omega, vtx_add_two_n]

lemma inE_shift (hρ : IsRhoInvariant U) (a b : ℕ) :
    InE U (vtx (a + n), vtx (b + n)) ↔ InE U (vtx a, vtx b) := by
  constructor
  · intro h
    have := h.rho hρ
    simp only [rho_vtx, vtx_add_n_add_n] at this
    exact this
  · intro h
    have := h.rho hρ
    simp only [rho_vtx] at this
    exact this

lemma lift_shift (a b : ℕ) :
    lift (vtx (n := n) (a + n)) (vtx (b + n)) = lift (vtx (n := n) a) (vtx b) := by
  rw [← rho_vtx, ← rho_vtx, lift_rho]

/-! ### Coordinates of the stars in the network -/

/-- The coordinates `(x, y)` of the star at position `+j` before letter `(r, d)`: the star is
`sig (vtx x) (vtx y)`. -/
def coordP (n r d j : ℕ) : ℕ × ℕ :=
  if d < j then (r + j - 1, n + r) else if j = d then (n + r, r + d) else (r + j, n + r + 1)

lemma coordP_gt {r d j : ℕ} (h : d < j) : coordP n r d j = (r + j - 1, n + r) := if_pos h

lemma coordP_eq {r d j : ℕ} (h : j = d) : coordP n r d j = (n + r, r + d) := by
  unfold coordP
  rw [if_neg (by omega), if_pos h]

lemma coordP_lt {r d j : ℕ} (h : j < d) : coordP n r d j = (r + j, n + r + 1) := by
  unfold coordP
  rw [if_neg (by omega), if_neg (by omega)]

variable (k U) in
/-- The star at position `±j` before letter `(r, d)`, with all vertices shifted by `s`
(`s = 0` for `+j`, `s = n` for `-j`). -/
noncomputable def starAt (s r d j : ℕ) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  sig k U (vtx ((coordP n r d j).1 + s)) (vtx ((coordP n r d j).2 + s))

section Steps

variable (hU : IsCSTriangulation k U) (hk : 1 ≤ k) (hkn : k < n)
include hU hk hkn

lemma isKTri_of_cs : IsKTri k U := ⟨hU.2.1, hU.2.2⟩

/-- `sig_succ_of_not` in coordinates, with a shift `s ∈ {0, n}`. -/
lemma sig_vtx_not {s a b c : ℕ} (hs : s = 0 ∨ s = n) (hab : ¬ InE U (vtx a, vtx b))
    (hc : lift (vtx (n := n) a) (vtx b) = c) (h1 : k < c) (h2 : c + 1 + k ≤ 2 * n) :
    sig k U (vtx (a + s)) (vtx (b + 1 + s)) = sig k U (vtx (a + s)) (vtx (b + s)) := by
  have hT := isKTri_of_cs hU hk hkn
  have hab' : ¬ InE U (vtx (a + s), vtx (b + s)) := by
    rcases hs with rfl | rfl
    · simpa using hab
    · rwa [inE_shift hU.1]
  have hc' : lift (vtx (n := n) (a + s)) (vtx (b + s)) = c := by
    rcases hs with rfl | rfl
    · simpa using hc
    · rwa [lift_shift]
  rw [show b + 1 + s = b + s + 1 by omega, ← vtx_add_one]
  exact sig_succ_of_not hT hk hkn hab' (by omega) (by omega)

/-- `sig_succ_of_mem` in coordinates, with a shift `s ∈ {0, n}`. -/
lemma sig_vtx_mem {s a b c : ℕ} (hs : s = 0 ∨ s = n) (hab : InE U (vtx a, vtx b))
    (hc : lift (vtx (n := n) a) (vtx b) = c) (h1 : k ≤ c) (h2 : c + 1 + k ≤ 2 * n) :
    sig k U (vtx (a + s)) (vtx (b + 1 + s)) = sig k U (vtx (b + s)) (vtx (a + s)) := by
  have hT := isKTri_of_cs hU hk hkn
  have hab' : InE U (vtx (a + s), vtx (b + s)) := by
    rcases hs with rfl | rfl
    · simpa using hab
    · rwa [inE_shift hU.1]
  have hc' : lift (vtx (n := n) (a + s)) (vtx (b + s)) = c := by
    rcases hs with rfl | rfl
    · simpa using hc
    · rwa [lift_shift]
  rw [show b + 1 + s = b + s + 1 by omega, ← vtx_add_one]
  exact sig_succ_of_mem hT hk hkn hab' (by omega) (by omega)

variable {N : ℕ} (hN : N + k = n)
include hN

lemma lift_xP {r d : ℕ} (hd : d < N) : lift (vtx (n := n) (r + d)) (vtx (n + r)) = n - d :=
  by rw [lift_vtx (by omega) (by omega)]; omega

lemma lift_Px {r d : ℕ} (hd : d < N) : lift (vtx (n := n) (n + r)) (vtx (r + d)) = n + d := by
  rw [← vtx_add_two_n (r + d), lift_vtx (by omega) (by omega)]
  omega

/-- The diameter letter `(r, 0)`, present: positions `+1` and `-1` are exchanged. -/
lemma step_zero_present {r : ℕ} (hp : ¬ InE U (vtx (r + 0), vtx (n + r))) :
    starAt k U 0 r 1 1 = starAt k U n r 0 1 ∧ starAt k U n r 1 1 = starAt k U 0 r 0 1 := by
  have hN0 : 0 < N := by omega
  unfold starAt
  rw [coordP_eq (show 1 = 1 by rfl), coordP_gt (show 0 < 1 by omega)]
  simp only [Nat.add_zero, Nat.add_sub_cancel]
  have hp' : ¬ InE U (vtx (n + r), vtx r) := fun h => hp (by simpa using inE_swap h)
  have hp'' : ¬ InE U (vtx r, vtx (n + r)) := by simpa using hp
  constructor
  · have := sig_vtx_not hU hk hkn (s := 0) (Or.inl rfl) hp' (lift_Px hU hk hkn hN (d := 0) hN0)
      (by omega) (by omega)
    simp only [Nat.add_zero] at this
    rw [this, show r + n = n + r by omega, show n + r + n = r + 2 * n by omega, vtx_add_two_n]
  · have := sig_vtx_not hU hk hkn (s := 0) (Or.inl rfl) hp''
      (by simpa using lift_xP hU hk hkn hN (r := r) (d := 0) hN0) (by omega) (by omega)
    simp only [Nat.add_zero] at this
    rw [show n + r + n = r + 2 * n by omega, vtx_add_two_n, show r + 1 + n = n + r + 1 by omega,
      this]

/-- The diameter letter `(r, 0)`, absent: nothing moves. -/
lemma step_zero_absent {r : ℕ} (hp : InE U (vtx (r + 0), vtx (n + r))) :
    starAt k U 0 r 1 1 = starAt k U 0 r 0 1 ∧ starAt k U n r 1 1 = starAt k U n r 0 1 := by
  have hN0 : 0 < N := by omega
  unfold starAt
  rw [coordP_eq (show 1 = 1 by rfl), coordP_gt (show 0 < 1 by omega)]
  simp only [Nat.add_zero, Nat.add_sub_cancel]
  have hp' : InE U (vtx (n + r), vtx r) := by simpa using inE_swap hp
  have hp'' : InE U (vtx r, vtx (n + r)) := by simpa using hp
  constructor
  · have := sig_vtx_mem hU hk hkn (s := 0) (Or.inl rfl) hp' (lift_Px hU hk hkn hN (d := 0) hN0)
      (by omega) (by omega)
    simp only [Nat.add_zero] at this
    exact this
  · have := sig_vtx_mem hU hk hkn (s := 0) (Or.inl rfl) hp''
      (by simpa using lift_xP hU hk hkn hN (r := r) (d := 0) hN0) (by omega) (by omega)
    simp only [Nat.add_zero] at this
    rw [show n + r + n = r + 2 * n by omega, vtx_add_two_n, show r + 1 + n = n + r + 1 by omega,
      this, show r + n = n + r by omega]

/-- A letter `(r, d)` with `1 ≤ d`, present: positions `±d` and `±(d+1)` are exchanged. -/
lemma step_present {s r d : ℕ} (hs : s = 0 ∨ s = n) (hd : 1 ≤ d) (hdN : d < N)
    (hp : ¬ InE U (vtx (r + d), vtx (n + r))) :
    starAt k U s r (d + 1) d = starAt k U s r d (d + 1) ∧
      starAt k U s r (d + 1) (d + 1) = starAt k U s r d d := by
  unfold starAt
  rw [coordP_lt (show d < d + 1 by omega), coordP_gt (show d < d + 1 by omega),
    coordP_eq (show d + 1 = d + 1 by rfl), coordP_eq (show d = d by rfl)]
  simp only
  rw [show r + (d + 1) - 1 = r + d by omega]
  have hp' : ¬ InE U (vtx (n + r), vtx (r + d)) := fun h => hp (inE_swap h)
  constructor
  · exact sig_vtx_not hU hk hkn hs hp (lift_xP hU hk hkn hN hdN) (by omega) (by omega)
  · rw [show r + (d + 1) = r + d + 1 by omega]
    exact sig_vtx_not hU hk hkn hs hp' (lift_Px hU hk hkn hN hdN) (by omega) (by omega)

/-- A letter `(r, d)` with `1 ≤ d`, absent: nothing moves. -/
lemma step_absent {s r d : ℕ} (hs : s = 0 ∨ s = n) (hd : 1 ≤ d) (hdN : d < N)
    (hp : InE U (vtx (r + d), vtx (n + r))) :
    starAt k U s r (d + 1) d = starAt k U s r d d ∧
      starAt k U s r (d + 1) (d + 1) = starAt k U s r d (d + 1) := by
  unfold starAt
  rw [coordP_lt (show d < d + 1 by omega), coordP_gt (show d < d + 1 by omega),
    coordP_eq (show d + 1 = d + 1 by rfl), coordP_eq (show d = d by rfl)]
  simp only
  rw [show r + (d + 1) - 1 = r + d by omega]
  have hp' : InE U (vtx (n + r), vtx (r + d)) := inE_swap hp
  constructor
  · exact sig_vtx_mem hU hk hkn hs hp (lift_xP hU hk hkn hN hdN) (by omega) (by omega)
  · rw [show r + (d + 1) = r + d + 1 by omega]
    exact sig_vtx_mem hU hk hkn hs hp' (lift_Px hU hk hkn hN hdN) (by omega) (by omega)

omit hU hk hkn hN in
/-- The other positions do not move. -/
lemma step_other {s r d j : ℕ} (h1 : j ≠ d) (h2 : j ≠ d + 1) :
    starAt k U s r (d + 1) j = starAt k U s r d j := by
  unfold starAt
  rcases Nat.lt_or_ge j d with h | h
  · rw [coordP_lt h, coordP_lt (show j < d + 1 by omega)]
  · rw [coordP_gt (show d + 1 < j by omega), coordP_gt (show d < j by omega)]

/-- The end of a copy: the stars before letter `(r + 1, 0)` are the stars after letter
`(r, N - 1)`. The last position changes through the short edge `[r + N, n + r]`. -/
lemma step_copy {s r j : ℕ} (hs : s = 0 ∨ s = n) (hj : 1 ≤ j) (hjN : j ≤ N) :
    starAt k U s (r + 1) 0 j = starAt k U s r N j := by
  have hT := isKTri_of_cs hU hk hkn
  unfold starAt
  rw [coordP_gt (show 0 < j by omega)]
  rcases Nat.lt_or_ge j N with h | h
  · rw [coordP_lt h]
    simp only
    rw [show r + 1 + j - 1 = r + j by omega, show n + (r + 1) = n + r + 1 by omega]
  · have e : j = N := by omega
    subst e
    rw [coordP_eq (show j = j by rfl)]
    simp only
    have hl : lift (vtx (n := n) (r + j)) (vtx (n + r)) = k := by
      rw [lift_vtx (by omega) (by omega)]; omega
    have hmem : InE U (vtx (r + j), vtx (n + r)) :=
      inE_of_short hT hkn (fun e => by rw [e, lift_self] at hl; omega) (by omega)
    rw [show r + 1 + j - 1 = r + j by omega, show n + (r + 1) = n + r + 1 by omega]
    exact sig_vtx_mem hU hk hkn hs hmem hl le_rfl (by omega)

end Steps

end ZetaLis.KStar
