import ZetaLis.KStar.Gap

/-!
# Uniqueness of common bisectors ([PS, Theorem 3.5])
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

/-- **Uniqueness of the common bisector** of two stars ([PS, Theorem 3.5]), normalised so that
`[R 0, S 0]` is a common bisector: any common bisector `[R a, S b]` is this one. The proof
works in lifts from `R 0`, where chords crossing `[R 0, S 0]` are points of a product order and
crossing means comparable; a second bisector produces a chain of `k + 1` star edges. -/
theorem bisector_unique (hT : NoCrossing k T) (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)}
    (hR : IsStar k T R) (hS : IsStar k T S) (h1 : InGap k R 0 (S 0)) (h2 : InGap k S 0 (R 0))
    {a b : ℕ} (ha : a ≤ 2 * k) (hb : b ≤ 2 * k) (h3 : InGap k R a (S b))
    (h4 : InGap k S b (R a)) : a = 0 ∧ b = 0 := by
  have hRS : R 0 ≠ S 0 := by
    intro e
    have := h1.1
    rw [← e, lift_self] at this
    omega
  have hRm : ∀ i j, i < j → j ≤ 2 * k → lift (R 0) (R i) < lift (R 0) (R j) := hR.2.1
  have hR0 : lift (R 0) (R 0) = 0 := lift_self _
  have h1' := (inGap_lo hR.1 hR.2.1 (i := 0) (by omega) (S 0)).1 h1
  simp only [Nat.zero_add] at h1'
  obtain ⟨Sm1, Sm2, Sx, Sy⟩ := star_pos_of_inGap hk hS.1 hS.2.1 hRS h2
  have hS2k1 : S (2 * k + 1) = S 0 := by
    have := hS.1 0
    rwa [Nat.zero_add] at this
  -- the order of consecutive vertices of `S` seen from `R 0`, away from `S 0`
  have hordA : ∀ b, 1 ≤ b → b ≤ k →
      lift (R 0) (S (b + k)) < lift (R 0) (S (b + k + 1)) := by
    intro b hb1 hbk
    rcases Nat.lt_or_ge b k with h | h
    · exact Sm2 _ _ (by omega) (by omega) (by omega)
    · rw [show b + k + 1 = 2 * k + 1 by omega, hS2k1]
      exact (Sx _ (by omega) (by omega)).2
  have hordB : ∀ b, k + 1 ≤ b → b ≤ 2 * k →
      lift (R 0) (S (b - k - 1)) < lift (R 0) (S (b - k)) :=
    fun b hb1 hbk => Sm1 _ _ (by omega) (by omega)
  -- the case `a = 0`
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · subst ha0
    refine ⟨rfl, ?_⟩
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · exact hb0
    exfalso
    rcases Nat.lt_or_ge k b with hbk | hbk
    · have := ((inGap_S_hi hk hS.1 hS.2.1 (by omega) hb (hordB b (by omega) hb) (R 0)).1 h4).1
      omega
    · have := ((inGap_S_lo hk hS.1 hS.2.1 hb0 hbk (hordA b hb0 hbk) (R 0)).1 h4).1
      omega
  exfalso
  have hRk : ∀ i, i ≤ k → lift (R 0) (R i) < lift (R 0) (S 0) := fun i hi => by
    rcases Nat.lt_or_ge i k with h | h
    · exact lt_trans (hRm i k h (by omega)) h1'.1
    · rw [show i = k by omega]; exact h1'.1
  have hRk1 : ∀ i, k + 1 ≤ i → i ≤ 2 * k → lift (R 0) (S 0) < lift (R 0) (R i) := fun i hi hik => by
    rcases Nat.lt_or_ge (k + 1) i with h | h
    · exact lt_trans h1'.2 (hRm _ _ h hik)
    · rw [show i = k + 1 by omega]; exact h1'.2
  rcases Nat.lt_or_ge k a with hak | hak
  · -- case B: `k < a`; write `a = α + k`, then also `b = β + k`
    obtain ⟨α, rfl⟩ : ∃ α, a = α + k := ⟨a - k, by omega⟩
    have h3' := (inGap_hi hR.1 hR.2.1 (i := α + k) (by omega) ha (S b)).1 h3
    rw [show α + k - k - 1 = α - 1 by omega, show α + k - k = α by omega] at h3'
    have hbB : k + 1 ≤ b := by
      have := hRk α (by omega)
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; omega
      rcases Nat.lt_or_ge k b with h' | h'
      · exact h'
      · have := Sy b h h'; omega
    obtain ⟨β, rfl⟩ : ∃ β, b = β + k := ⟨b - k, by omega⟩
    have h4' := (inGap_S_hi hk hS.1 hS.2.1 hbB hb (hordB _ hbB hb) (R (α + k))).1 h4
    rw [show β + k - k - 1 = β - 1 by omega, show β + k - k = β by omega] at h4'
    rcases Nat.lt_or_ge α β with hab | hab
    · -- a chain `C_1, …, C_{β-1}, A_α, …, A_k`
      let f : ℕ → Fin (2 * n) × Fin (2 * n) := fun i => if i + 1 < β then
        (S (i + 1 + k), S (i + 1)) else (R (i + 1 + α - β), R (i + 1 + α - β + k))
      have fC : ∀ i, i + 1 < β → f i = (S (i + 1 + k), S (i + 1)) := fun i h => if_pos h
      have fA : ∀ i, β ≤ i + 1 → f i = (R (i + 1 + α - β), R (i + 1 + α - β + k)) :=
        fun i h => if_neg (by omega)
      have := length_le_of_chainSep hT (R 0) (k + β - α) f
        (fun i hi => by
          rcases Nat.lt_or_ge (i + 1) β with h | h
          · rw [fC i h]; exact inE_swap (hS.edge (i + 1))
          · rw [fA i h]; exact hR.edge _)
        (fun i hi => by
          rcases Nat.lt_or_ge (i + 1 + 1) β with h | h
          · rw [fC i (by omega), fC (i + 1) h]
            exact ⟨Sm2 _ _ (by omega) (by omega) (by omega), Sm1 _ _ (by omega) (by omega)⟩
          rcases Nat.lt_or_ge (i + 1) β with h' | h'
          · rw [fC i h', fA (i + 1) h, show i + 1 + 1 + α - β = α by omega]
            exact ⟨lt_trans (Sm2 _ (β + k) (by omega) (by omega) (by omega)) h3'.2,
              by rw [show i + 1 = β - 1 by omega]; exact h4'.1⟩
          · rw [fA i h', fA (i + 1) h, show i + 1 + 1 + α - β = (i + 1 + α - β) + 1 by omega]
            exact ⟨hRm _ _ (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩)
        (lift (R 0) (S 0)) (Or.inl fun i hi => by
          rcases Nat.lt_or_ge (i + 1) β with h | h
          · rw [fC i h]
            exact ⟨(Sx _ (by omega) (by omega)).2, (Sy _ (by omega) (by omega)).le⟩
          · rw [fA i h]
            exact ⟨hRk _ (by omega), (hRk1 _ (by omega) (by omega)).le⟩)
      omega
    · -- a chain `B_0, …, B_{α-1}, C_β, …, C_k`
      let f : ℕ → Fin (2 * n) × Fin (2 * n) := fun i => if i < α then
        (R i, R (i + k + 1)) else (S (i - α + β + k), S (i - α + β))
      have fB : ∀ i, i < α → f i = (R i, R (i + k + 1)) := fun i h => if_pos h
      have fC : ∀ i, α ≤ i → f i = (S (i - α + β + k), S (i - α + β)) :=
        fun i h => if_neg (by omega)
      have := length_le_of_chainSep hT (R 0) (α + k + 1 - β) f
        (fun i hi => by
          rcases Nat.lt_or_ge i α with h | h
          · rw [fB i h]
            have := hR.edge' (i := i + 1) (by omega)
            rwa [Nat.add_sub_cancel, show i + 1 + k = i + k + 1 by omega] at this
          · rw [fC i h]; exact inE_swap (hS.edge _))
        (fun i hi => by
          rcases Nat.lt_or_ge (i + 1) α with h | h
          · rw [fB i (by omega), fB (i + 1) h]
            exact ⟨hRm _ _ (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩
          rcases Nat.lt_or_ge i α with h' | h'
          · rw [fB i h', fC (i + 1) h, show i + 1 - α + β + k = β + k by omega,
              show i + 1 - α + β = β by omega, show i + k + 1 = α + k by omega]
            exact ⟨by rw [show i = α - 1 by omega]; exact h3'.1, h4'.2⟩
          · rw [fC i h', fC (i + 1) h, show i + 1 - α + β = (i - α + β) + 1 by omega,
              show i - α + β + 1 + k = (i - α + β + k) + 1 by omega]
            exact ⟨Sm2 _ _ (by omega) (by omega) (by omega), Sm1 _ _ (by omega) (by omega)⟩)
        (lift (R 0) (S 0)) (Or.inl fun i hi => by
          rcases Nat.lt_or_ge i α with h | h
          · rw [fB i h]; exact ⟨hRk _ (by omega), (hRk1 _ (by omega) (by omega)).le⟩
          · rw [fC i h]
            exact ⟨(Sx _ (by omega) (by omega)).2, (Sy _ (by omega) (by omega)).le⟩)
      omega
  -- case A: `1 ≤ a ≤ k`
  have h3a : lift (R 0) (R (a + k)) < lift (R 0) (S b) ∧
      (a + 1 ≤ k → lift (R 0) (S b) < lift (R 0) (R (a + k + 1))) := by
    rcases Nat.lt_or_ge a k with h | h
    · have := (inGap_lo hR.1 hR.2.1 (i := a) (by omega) (S b)).1 h3
      exact ⟨this.1, fun _ => this.2⟩
    · have e : a = k := by omega
      subst e
      have := (inGap_mid hR.1 hR.2.1 hk (S b)).1 h3
      rw [show a + a = 2 * a by omega]
      exact ⟨this, fun h => by omega⟩
  have hbA : 1 ≤ b ∧ b ≤ k := by
    have := hRk1 (a + k) (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    rcases Nat.lt_or_ge k b with h' | h'
    · have := (Sx b (by omega) hb).2; omega
    · exact ⟨h, h'⟩
  have h4a := (inGap_S_lo hk hS.1 hS.2.1 hbA.1 hbA.2 (hordA b hbA.1 hbA.2) (R a)).1 h4
  rcases lt_trichotomy a b with hab | hab | hab
  · -- a chain `C_1, …, C_b, A_{a+1}, …, A_k`
    let f : ℕ → Fin (2 * n) × Fin (2 * n) := fun i => if i < b then (S (i + 1 + k), S (i + 1))
      else (R (i - b + a + 1), R (i - b + a + 1 + k))
    have fC : ∀ i, i < b → f i = (S (i + 1 + k), S (i + 1)) := fun i h => if_pos h
    have fA : ∀ i, b ≤ i → f i = (R (i - b + a + 1), R (i - b + a + 1 + k)) :=
      fun i h => if_neg (by omega)
    have := length_le_of_chainSep hT (R 0) (b + k - a) f
      (fun i hi => by
        rcases Nat.lt_or_ge i b with h | h
        · rw [fC i h]; exact inE_swap (hS.edge (i + 1))
        · rw [fA i h]; exact hR.edge _)
      (fun i hi => by
        rcases Nat.lt_or_ge (i + 1) b with h | h
        · rw [fC i (by omega), fC (i + 1) h]
          exact ⟨Sm2 _ _ (by omega) (by omega) (by omega), Sm1 _ _ (by omega) (by omega)⟩
        rcases Nat.lt_or_ge i b with h' | h'
        · have e : i + 1 = b := by omega
          rw [fC i h', fA (i + 1) h, show i + 1 - b + a + 1 = a + 1 by omega, e,
            show a + 1 + k = a + k + 1 by omega]
          exact ⟨lt_trans h4a.1 (hRm _ _ (by omega) (by omega)), h3a.2 (by omega)⟩
        · rw [fA i h', fA (i + 1) h, show i + 1 - b + a + 1 = (i - b + a + 1) + 1 by omega]
          exact ⟨hRm _ _ (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩)
      (lift (R 0) (S 0)) (Or.inl fun i hi => by
        rcases Nat.lt_or_ge i b with h | h
        · rw [fC i h]
          exact ⟨(Sx _ (by omega) (by omega)).2, (Sy _ (by omega) (by omega)).le⟩
        · rw [fA i h]
          exact ⟨hRk _ (by omega), (hRk1 _ (by omega) (by omega)).le⟩)
    omega
  · -- `a = b`: the chain `[R 0, R (k+1)], B_2, …, B_a, D_{a+1}, …, D_k, [S 0, S k]`
    subst hab
    let f : ℕ → Fin (2 * n) × Fin (2 * n) := fun i =>
      if i = 0 then (R 0, R (k + 1)) else if i < a then (R i, R (i + 1 + k))
        else if i < k then (S (i + 1 + k), S i) else (S 0, S k)
    have f0 : f 0 = (R 0, R (k + 1)) := if_pos rfl
    have fB : ∀ i, 1 ≤ i → i < a → f i = (R i, R (i + 1 + k)) := fun i h1 h2 => by
      simp only [f, if_neg (show i ≠ 0 by omega), if_pos h2]
    have fD : ∀ i, a ≤ i → i < k → f i = (S (i + 1 + k), S i) := fun i h1 h2 => by
      simp only [f, if_neg (show i ≠ 0 by omega), if_neg (show ¬ i < a by omega), if_pos h2]
    have fL : f k = (S 0, S k) := by
      simp only [f, if_neg (show k ≠ 0 by omega), if_neg (show ¬ k < a by omega),
        if_neg (lt_irrefl k)]
    have := length_le_of_chainSep hT (R 0) (k + 1) f
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; rw [f0]
          have := hR.edge' (i := 1) le_rfl
          rwa [Nat.sub_self, show 1 + k = k + 1 by omega] at this
        rcases Nat.lt_or_ge i a with h1 | h1
        · rw [fB i h0 h1]
          have := hR.edge' (i := i + 1) (by omega)
          rwa [Nat.add_sub_cancel] at this
        rcases Nat.lt_or_ge i k with h2 | h2
        · rw [fD i h1 h2]
          have := hS.edge' (i := i + 1) (by omega)
          rw [Nat.add_sub_cancel] at this
          exact inE_swap this
        · rw [show i = k by omega, fL]
          have := hS.edge 0
          rwa [Nat.zero_add] at this)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          rw [f0, Nat.zero_add]
          rcases Nat.lt_or_ge 1 a with h1 | h1
          · rw [fB 1 le_rfl h1]
            exact ⟨hRm 0 1 (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩
          have ea : a = 1 := by omega
          subst ea
          rcases Nat.lt_or_ge 1 k with h2 | h2
          · rw [fD 1 le_rfl h2]
            exact ⟨by rw [hR0]; exact (Sx (1 + 1 + k) (by omega) (by omega)).1,
              by rw [show k + 1 = 1 + k by omega]; exact h3a.1⟩
          · have ek : k = 1 := by omega
            subst ek
            rw [fL]
            exact ⟨by rw [hR0]; exact lt_of_le_of_lt (Nat.zero_le _) h1'.1, h3a.1⟩
        rcases Nat.lt_or_ge (i + 1) a with h1 | h1
        · rw [fB i h0 (by omega), fB (i + 1) (by omega) h1]
          exact ⟨hRm _ _ (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩
        rcases Nat.lt_or_ge i a with h2 | h2
        · have e : i + 1 = a := by omega
          rw [fB i h0 h2]
          rcases Nat.lt_or_ge a k with h3 | h3
          · rw [show i + 1 + k = a + k by omega, e, fD a le_rfl h3,
              show a + 1 + k = a + k + 1 by omega]
            exact ⟨lt_trans (hRm _ _ (by omega) (by omega)) h4a.2, h3a.1⟩
          · have e' : a = k := by omega
            rw [show i + 1 + k = k + k by omega, e, e', fL]
            subst e'
            exact ⟨hRk _ (by omega), h3a.1⟩
        rcases Nat.lt_or_ge (i + 1) k with h3 | h3
        · rw [fD i h2 (by omega), fD (i + 1) (by omega) h3]
          exact ⟨Sm2 _ _ (by omega) (by omega) (by omega), Sm1 _ _ (by omega) (by omega)⟩
        · have e : i + 1 = k := by omega
          rw [fD i h2 (by omega), show i + 1 + k = 2 * k by omega, e, fL]
          exact ⟨(Sx _ (by omega) (by omega)).2, Sm1 _ _ (by omega) le_rfl⟩)
      (lift (R 0) (S 0)) (Or.inr fun i hi => by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; rw [f0]; exact ⟨by rw [hR0]; omega, hRk1 _ (by omega) (by omega)⟩
        rcases Nat.lt_or_ge i a with h1 | h1
        · rw [fB i h0 h1]; exact ⟨(hRk _ (by omega)).le, hRk1 _ (by omega) (by omega)⟩
        rcases Nat.lt_or_ge i k with h2 | h2
        · rw [fD i h1 h2]
          exact ⟨(Sx _ (by omega) (by omega)).2.le, Sy _ (by omega) (by omega)⟩
        · rw [show i = k by omega, fL]; exact ⟨le_rfl, Sy _ (by omega) le_rfl⟩)
    omega
  · -- a chain `A_1, …, A_a, C_{b+1}, …, C_k`
    let f : ℕ → Fin (2 * n) × Fin (2 * n) := fun i => if i < a then (R (i + 1), R (i + 1 + k))
      else (S (i - a + b + 1 + k), S (i - a + b + 1))
    have fA : ∀ i, i < a → f i = (R (i + 1), R (i + 1 + k)) := fun i h => if_pos h
    have fC : ∀ i, a ≤ i → f i = (S (i - a + b + 1 + k), S (i - a + b + 1)) :=
      fun i h => if_neg (by omega)
    have := length_le_of_chainSep hT (R 0) (a + k - b) f
      (fun i hi => by
        rcases Nat.lt_or_ge i a with h | h
        · rw [fA i h]; exact hR.edge _
        · rw [fC i h]; exact inE_swap (hS.edge _))
      (fun i hi => by
        rcases Nat.lt_or_ge (i + 1) a with h | h
        · rw [fA i (by omega), fA (i + 1) h]
          exact ⟨hRm _ _ (by omega) (by omega), hRm _ _ (by omega) (by omega)⟩
        rcases Nat.lt_or_ge i a with h' | h'
        · have e : i + 1 = a := by omega
          rw [fA i h', fC (i + 1) h, show i + 1 - a + b + 1 = b + 1 by omega, e,
            show b + 1 + k = b + k + 1 by omega]
          exact ⟨h4a.2, lt_trans h3a.1 (Sm1 _ _ (by omega) (by omega))⟩
        · rw [fC i h', fC (i + 1) h, show i + 1 - a + b + 1 = (i - a + b + 1) + 1 by omega]
          exact ⟨Sm2 _ _ (by omega) (by omega) (by omega), Sm1 _ _ (by omega) (by omega)⟩)
      (lift (R 0) (S 0)) (Or.inl fun i hi => by
        rcases Nat.lt_or_ge i a with h | h
        · rw [fA i h]; exact ⟨hRk _ (by omega), (hRk1 _ (by omega) (by omega)).le⟩
        · rw [fC i h]
          exact ⟨(Sx _ (by omega) (by omega)).2, (Sy _ (by omega) (by omega)).le⟩)
    omega

lemma Per.congr {L : ℕ → Fin (2 * n)} (hp : Per k L) {i j : ℕ}
    (h : i % (2 * k + 1) = j % (2 * k + 1)) : L i = L j := by
  rw [hp.mod i, hp.mod j, h]

lemma InGap.of_eq {L L' : ℕ → Fin (2 * n)} {i j : ℕ} {t : Fin (2 * n)} (h0 : L i = L' j)
    (h1 : L (i + k) = L' (j + k)) (h2 : L (i + k + 1) = L' (j + k + 1)) (h : InGap k L i t) :
    InGap k L' j t := by
  unfold InGap at *
  rw [← h0, ← h1, ← h2]
  exact h

/-- Index arithmetic for rotations: `((x + 2k·a) mod (2k+1)) + c + a ≡ x + c`. -/
lemma mod_rot (k a x c : ℕ) :
    ((x + 2 * k * a) % (2 * k + 1) + c + a) % (2 * k + 1) = (x + c) % (2 * k + 1) := by
  rw [Nat.add_assoc, Nat.mod_add_mod, show x + 2 * k * a + (c + a) = (x + c) + a * (2 * k + 1) by
    ring, Nat.add_mul_mod_self_right]

/-- **Uniqueness of the common bisector** ([PS, Theorem 3.5]), general form: two common
bisectors `[R a, S b]` and `[R a', S b']` of the stars `R` and `S` are the same edge. -/
theorem bisector_unique' (hT : NoCrossing k T) (hk : 1 ≤ k) {R S : ℕ → Fin (2 * n)}
    (hR : IsStar k T R) (hS : IsStar k T S) {a b a' b' : ℕ} (h1 : InGap k R a (S b))
    (h2 : InGap k S b (R a)) (h3 : InGap k R a' (S b')) (h4 : InGap k S b' (R a')) :
    R a' = R a ∧ S b' = S b := by
  obtain ⟨α, hα, eR⟩ : ∃ α, α < 2 * k + 1 ∧ ∀ c, R (α + c + a) = R (a' + c) :=
    ⟨_, Nat.mod_lt _ (by omega), fun c => hR.1.congr (mod_rot k a a' c)⟩
  obtain ⟨β, hβ, eS⟩ : ∃ β, β < 2 * k + 1 ∧ ∀ c, S (β + c + b) = S (b' + c) :=
    ⟨_, Nat.mod_lt _ (by omega), fun c => hS.1.congr (mod_rot k b b' c)⟩
  have e0 := eR 0
  have e1 := eR k
  have e2 := eR (k + 1)
  have f0 := eS 0
  have f1 := eS k
  have f2 := eS (k + 1)
  rw [Nat.add_zero, Nat.add_zero] at e0 f0
  rw [show α + (k + 1) + a = α + k + 1 + a by omega, show a' + (k + 1) = a' + k + 1 by omega] at e2
  rw [show β + (k + 1) + b = β + k + 1 + b by omega, show b' + (k + 1) = b' + k + 1 by omega] at f2
  have g1 : InGap k (fun i => R (i + a)) 0 ((fun i => S (i + b)) 0) := by
    show lift (R (0 + a)) (R (0 + k + a)) < lift (R (0 + a)) (S (0 + b)) ∧
      lift (R (0 + a)) (S (0 + b)) < lift (R (0 + a)) (R (0 + k + 1 + a))
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, show k + a = a + k by omega,
      show k + 1 + a = a + k + 1 by omega]
    exact h1
  have g2 : InGap k (fun i => S (i + b)) 0 ((fun i => R (i + a)) 0) := by
    show lift (S (0 + b)) (S (0 + k + b)) < lift (S (0 + b)) (R (0 + a)) ∧
      lift (S (0 + b)) (R (0 + a)) < lift (S (0 + b)) (S (0 + k + 1 + b))
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_add, show k + b = b + k by omega,
      show k + 1 + b = b + k + 1 by omega]
    exact h2
  have g3 : InGap k (fun i => R (i + a)) α ((fun i => S (i + b)) β) := by
    show lift (R (α + a)) (R (α + k + a)) < lift (R (α + a)) (S (β + b)) ∧
      lift (R (α + a)) (S (β + b)) < lift (R (α + a)) (R (α + k + 1 + a))
    rw [e0, e1, e2, f0]
    exact h3
  have g4 : InGap k (fun i => S (i + b)) β ((fun i => R (i + a)) α) := by
    show lift (S (β + b)) (S (β + k + b)) < lift (S (β + b)) (R (α + a)) ∧
      lift (S (β + b)) (R (α + a)) < lift (S (β + b)) (S (β + k + 1 + b))
    rw [f0, f1, f2, e0]
    exact h4
  obtain ⟨rfl, rfl⟩ := bisector_unique hT hk (hR.rotate a) (hS.rotate b) g1 g2 (by omega)
    (by omega) g3 g4
  rw [Nat.zero_add] at e0 f0
  exact ⟨e0.symm, f0.symm⟩

end ZetaLis.KStar
