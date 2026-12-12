import ZetaLis.T2.TypeA
import ZetaLis.T2.Paths
import ZetaLis.KStar.Main

/-!
# The upper bound of (T2), from [HW, Proposition 18 and Lemma 19]

Let `N = n - k`. The chain of injections is

* cs `k`-triangulations → sets `G` of `N²` letters of `(s_0 ⋯ s_{N-1})^n` with product `w_0`
  (`ZetaLis.KStar.natCard_csTri_le`, step (A));
* such sets → reduced words `b` of `w_0 ∈ B_N` with copies `s`, the keys `s_i N + b_i` increasing
  (`card_G_le`, step (B));
* → reduced words `a` of `w_Gr ∈ S_{2N}` with the same copies (`card_subB_le`, step (C)), given a
  descent-preserving injection `R(w_0) → R(w_Gr)` (`ZetaLis.KStar.HWLittle`, the content of
  [HW, Proposition 18, Lemma 19]); it is proved in `ZetaLis.T2.Little` (`hwLittle`);
* → arrays in an `N × N × k` box (`ZetaLis.KStar.eq_of_tauArr`) → non-intersecting paths
  (`ZetaLis.KStar.card_le_of_isArr`), counted by `degreeFormula n k` (step (D)).

So `T2le n k` holds given `HWLittle (n - k)` (`ZetaLis.KStar.t2le`), and Theorems 3 and 2 follow
(`ZetaLis.theorem3_of_HW`, `ZetaLis.theorem2_of_HW`). With `hwLittle` they hold with no hypotheses
(`ZetaLis.minors_groebner_basis`, `ZetaLis.zeta_lis_equidistributed` in `ZetaLis.T2.Little`).
-/

namespace ZetaLis.KStar

open Finset

/-! ### Reduced words and the descent-preserving map -/

/-- The reduced words of the longest element `w_0` of `B_N`: words of length `N² = ℓ(w_0)` in the
letters `d < N` (the generator `s_d`, `ZetaLis.KStar.tau`, with `s_0` the sign change) whose
product is `w_0` (`Fin.revPerm` on the positions `-N, …, -1, 1, …, N`). -/
def RedB (N : ℕ) : Finset (Fin (N * N) → Fin N) :=
  univ.filter fun b => ((List.ofFn b).map fun d => tau N d.val).prod = Fin.revPerm

/-- The reduced words of the Grassmannian permutation `w_Gr = [N+1, …, 2N, 1, …, N] ∈ S_{2N}`:
words of length `N² = ℓ(w_Gr)` in the letters `p < 2N - 1` (the transposition `(p, p+1)`, i.e.
`s_{p+1}`) whose product is `w_Gr` (`ZetaLis.KStar.rotN`). -/
def RedA (N : ℕ) : Finset (Fin (N * N) → Fin (2 * N - 1)) :=
  univ.filter fun a => ((List.ofFn a).map fun p => tauA N p.val).prod = rotN N

/-- **[HW, Proposition 18 and Lemma 19]** (proved as `ZetaLis.KStar.hwLittle`). There is an
injection from the reduced words of `w_0 ∈ B_N` to the reduced words of `w_Gr ∈ S_{2N}` that keeps
the descent set `{i : b_i > b_{i+1}}`. [HW, Proposition 18] realises the inverse of the bijection
`LR : R(w_Gr) → R(w_0)` (equal Kraśkiewicz and mixed recording tableaux, [HW, §4.2]) as a product
of type-`B` Little bumps [BHRY, §3], and [HW, Lemma 19] says `Des(a) = Des(LR(a))`. Adjacent
letters of a reduced word differ, so the ascent set `{i : b_i < b_{i+1}}` is the complement of the
descent set; the statement below records it in this form. -/
def HWLittle (N : ℕ) : Prop :=
  ∃ f : (Fin (N * N) → Fin N) → (Fin (N * N) → Fin (2 * N - 1)),
    Set.MapsTo f (RedB N : Set (Fin (N * N) → Fin N)) (RedA N) ∧
      Set.InjOn f (RedB N : Set (Fin (N * N) → Fin N)) ∧
      ∀ b ∈ RedB N, ∀ i j : Fin (N * N), j.val = i.val + 1 → (b i < b j ↔ f b i < f b j)

open Classical in
/-- Subwords of `(s_0 ⋯ s_{N-1})^n` for `w_0`, as reduced words `b` with copies `s`: the letter
`b_i` is taken from copy `s_i`, so the keys `s_i N + b_i` increase. -/
noncomputable def SubB (n N : ℕ) : Finset ((Fin (N * N) → Fin N) × (Fin (N * N) → Fin n)) :=
  univ.filter fun p => p.1 ∈ RedB N ∧ StrictMono fun i => (p.2 i).val * N + (p.1 i).val

open Classical in
/-- Subwords of `(s_1 ⋯ s_{2N-1})^n` for `w_Gr`, as reduced words `a` with copies `s`. -/
noncomputable def SubA (n N : ℕ) :
    Finset ((Fin (N * N) → Fin (2 * N - 1)) × (Fin (N * N) → Fin n)) :=
  univ.filter fun p => p.1 ∈ RedA N ∧ StrictMono fun i => (p.2 i).val * (2 * N) + (p.1 i).val

lemma strictMono_iff_adj {m : ℕ} {f : Fin m → ℕ} :
    StrictMono f ↔ ∀ i j : Fin m, j.val = i.val + 1 → f i < f j := by
  constructor
  · intro hf i j hij
    exact hf (Fin.lt_def.2 (by omega))
  · intro h
    cases m with
    | zero => intro i; exact i.elim0
    | succ m =>
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      exact h _ _ (by simp)

/-- **Step (C)**, from `HWLittle`: the copies of a subword for `w_0` are valid copies for the
image word. -/
lemma card_subB_le {n N : ℕ} (hHW : HWLittle N) : (SubB n N).card ≤ (SubA n N).card := by
  classical
  obtain ⟨f, hmap, hinj, hasc⟩ := hHW
  refine card_le_card_of_injOn (fun p => (f p.1, p.2)) ?_ ?_
  · intro p hp
    rw [mem_coe, SubB, mem_filter] at hp
    obtain ⟨-, hb, hmono⟩ := hp
    rw [mem_coe, SubA, mem_filter]
    refine ⟨mem_univ _, hmap hb, ?_⟩
    rw [strictMono_iff_adj] at hmono ⊢
    intro i j hij
    have := hmono i j hij
    rw [lex_key (p.1 i).isLt (p.1 j).isLt] at this
    rw [lex_key (by have := (f p.1 i).isLt; omega) (by have := (f p.1 j).isLt; omega)]
    have e := hasc p.1 hb i j hij
    rw [Fin.lt_def] at e
    simp only
    rcases this with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, e.1 h2⟩
  · intro p hp q hq e
    simp only [Prod.mk.injEq] at e
    rw [mem_coe, SubB, mem_filter] at hp hq
    exact Prod.ext (hinj hp.2.1 hq.2.1 e.1) e.2

/-! ### Step (B): sets of letters as words with copies -/

lemma prod_map_ite {M : Type*} [Monoid M] (l : List ℕ) (S : Finset ℕ) (g : ℕ → M) :
    (l.map fun t => if t ∈ S then g t else 1).prod = ((l.filter (· ∈ S)).map g).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x ∈ S
    · simp [hx, ih]
    · simp [hx, ih]

variable {n : ℕ} [NeZero n]

lemma wprodG_eq {N : ℕ} (G : Finset (Fin (n * N))) (h : G.card = N * N) :
    wprodG G = (List.ofFn fun i => tau N ((G.orderEmbOfFin h i).val % N)).prod := by
  classical
  set S : Finset ℕ := G.map Fin.valEmbedding with hS
  have e1 : ∀ t, letterAt G t = if t ∈ S then tau N (t % N) else 1 := by
    intro t
    unfold letterAt
    by_cases ht : t < n * N
    · rw [dif_pos ht]
      have : (⟨t, ht⟩ : Fin (n * N)) ∈ G ↔ t ∈ S := by
        rw [hS, mem_map]
        constructor
        · intro hm
          exact ⟨_, hm, rfl⟩
        · rintro ⟨x, hx, e⟩
          have : x = ⟨t, ht⟩ := Fin.ext e
          rwa [← this]
      by_cases hm : (⟨t, ht⟩ : Fin (n * N)) ∈ G
      · rw [if_pos hm, if_pos (this.1 hm)]
      · rw [if_neg hm, if_neg (fun h' => hm (this.2 h'))]
    · rw [dif_neg ht, if_neg]
      intro hm
      obtain ⟨x, -, rfl⟩ := mem_map.1 hm
      exact ht x.isLt
  unfold wprodG
  rw [List.map_congr_left (fun t _ => e1 t), prod_map_ite]
  have e2 : (List.range (n * N)).filter (· ∈ S) =
      List.ofFn fun i => (G.orderEmbOfFin h i).val := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · exact List.pairwise_lt_range.filter _
    · rw [List.pairwise_ofFn]
      intro i j hij
      exact (G.orderEmbOfFin h).strictMono hij
    · intro x
      rw [List.mem_filter, List.mem_range, List.mem_ofFn, decide_eq_true_iff, hS, mem_map]
      constructor
      · rintro ⟨-, y, hy, rfl⟩
        have : y ∈ Set.range (G.orderEmbOfFin h) := by
          rw [range_orderEmbOfFin]
          exact hy
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(G.orderEmbOfFin h i).isLt, _, G.orderEmbOfFin_mem h i, rfl⟩
  rw [e2, List.map_ofFn]
  rfl

lemma pos_of_fin {N : ℕ} (i : Fin (N * N)) : 0 < N :=
  Nat.pos_of_ne_zero fun h => by
    subst h
    have := i.isLt
    simp at this

variable (n) in
open Classical in
/-- The word with copies of a set `G` of `N²` letters: letter `t = r N + d` is `s_d` from copy
`r`. -/
noncomputable def toWord {N : ℕ} (G : Finset (Fin (n * N))) :
    (Fin (N * N) → Fin N) × (Fin (N * N) → Fin n) :=
  if h : G.card = N * N then
    (fun i => ⟨(G.orderEmbOfFin h i).val % N, Nat.mod_lt _ (pos_of_fin i)⟩,
      fun i => ⟨(G.orderEmbOfFin h i).val / N,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (G.orderEmbOfFin h i).isLt (mul_comm n N))⟩)
  else (fun i => ⟨0, pos_of_fin i⟩, fun _ => ⟨0, Nat.pos_of_neZero n⟩)

lemma toWord_spec {N : ℕ} {G : Finset (Fin (n * N))} (h : G.card = N * N) (i : Fin (N * N)) :
    ((toWord n G).2 i).val * N + ((toWord n G).1 i).val = (G.orderEmbOfFin h i).val := by
  unfold toWord
  rw [dif_pos h]
  exact Nat.div_add_mod' _ _

/-- **Step (B).** -/
lemma card_G_le {N : ℕ} :
    ((univ : Finset (Finset (Fin (n * N)))).filter fun G =>
      G.card = N * N ∧ wprodG G = Fin.revPerm).card ≤ (SubB n N).card := by
  classical
  refine card_le_card_of_injOn (toWord n) ?_ ?_
  · intro G hG
    rw [mem_coe, mem_filter] at hG
    obtain ⟨-, hc, hw⟩ := hG
    rw [mem_coe, SubB, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [RedB, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← hw, wprodG_eq G hc, List.map_ofFn]
      unfold toWord
      rw [dif_pos hc]
      rfl
    · have : (fun i => ((toWord n G).2 i).val * N + ((toWord n G).1 i).val) =
          fun i => (G.orderEmbOfFin hc i).val := funext (toWord_spec hc)
      rw [this]
      exact fun i j hij => (G.orderEmbOfFin hc).strictMono hij
  · intro G hG G' hG' e
    rw [mem_coe, mem_filter] at hG hG'
    have he : ∀ i, G.orderEmbOfFin hG.2.1 i = G'.orderEmbOfFin hG'.2.1 i := by
      intro i
      apply Fin.ext
      rw [← toWord_spec hG.2.1, ← toWord_spec hG'.2.1, e]
    rw [← image_orderEmbOfFin_univ G hG.2.1, ← image_orderEmbOfFin_univ G' hG'.2.1]
    exact image_congr fun i _ => he i

/-! ### Step (D): words for `w_Gr` with copies as arrays -/

/-- A word on `Fin (N * N)`, extended by `0`. -/
def extW {m : ℕ} (N : ℕ) (f : Fin (N * N) → Fin m) (u : ℕ) : ℕ :=
  if h : u < N * N then (f ⟨u, h⟩).val else 0

lemma extW_of_lt {m N : ℕ} (f : Fin (N * N) → Fin m) {u : ℕ} (h : u < N * N) :
    extW N f u = (f ⟨u, h⟩).val := by
  unfold extW
  rw [dif_pos h]

lemma extW_val {m N : ℕ} (f : Fin (N * N) → Fin m) (i : Fin (N * N)) :
    extW N f i.val = (f i).val := by
  unfold extW
  rw [dif_pos i.isLt]

lemma map_range_eq_ofFn {M : Type*} {m : ℕ} (g : ℕ → M) (F : Fin m → M)
    (h : ∀ i : Fin m, g i = F i) : (List.range m).map g = List.ofFn F := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, by simpa using h1⟩

lemma subA_facts {n N : ℕ} {p : (Fin (N * N) → Fin (2 * N - 1)) × (Fin (N * N) → Fin n)}
    (hp : p ∈ SubA n N) :
    (∀ u, u < N * N → extW N p.1 u + 1 < 2 * N) ∧ piA N (extW N p.1) (N * N) = rotN N ∧
      (∀ t t', t < t' → t' < N * N → extW N p.2 t * (2 * N) + extW N p.1 t <
        extW N p.2 t' * (2 * N) + extW N p.1 t') ∧
      (∀ t, t < N * N → extW N p.2 t < n) := by
  rw [SubA, mem_filter, RedA, mem_filter] at hp
  obtain ⟨-, ⟨-, hprod⟩, hmono⟩ := hp
  refine ⟨fun u hu => ?_, ?_, fun t t' htt ht' => ?_, fun t ht => ?_⟩
  · rw [extW_of_lt _ hu]
    have := (p.1 ⟨u, hu⟩).isLt
    omega
  · rw [← hprod, List.map_ofFn]
    unfold piA
    congr 1
    exact map_range_eq_ofFn _ _ fun i => by simp [extW_val]
  · have := hmono (show (⟨t, by omega⟩ : Fin (N * N)) < ⟨t', ht'⟩ from Fin.lt_def.2 htt)
    rw [extW_of_lt _ (show t < N * N by omega), extW_of_lt _ (show t < N * N by omega),
      extW_of_lt _ ht', extW_of_lt _ ht']
    exact this
  · rw [extW_of_lt _ ht]
    exact (p.2 ⟨t, ht⟩).isLt

/-- **Step (D).** At most `degreeFormula n k` subwords for `w_Gr`. -/
lemma card_subA_le {n k N : ℕ} (hN : N + k = n) : ((SubA n N).card : ℚ) ≤ degreeFormula n k := by
  classical
  refine card_le_of_isArr hN (SubA n N) (fun p => tauArr N (extW N p.1) (extW N p.2)) ?_ ?_
  · intro p hp
    obtain ⟨ha, hprod, hs, hsn⟩ := subA_facts hp
    exact ⟨fun u v hu hv => tauArr_lt_left ha hprod hs hu hv,
      fun u v hu hv => tauArr_le_right ha hprod hs hu hv,
      fun u v hu hv => tauArr_lt ha hprod hsn hu hv⟩
  · intro p hp q hq h
    obtain ⟨ha, hprod, hs, -⟩ := subA_facts hp
    obtain ⟨ha', hprod', hs', -⟩ := subA_facts hq
    have e := fun i : Fin (N * N) => eq_of_tauArr ha hprod hs ha' hprod' hs' h i.isLt
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
    · rw [← extW_val, ← extW_val]
      exact (e i).1
    · rw [← extW_val, ← extW_val]
      exact (e i).2

/-! ### The upper bound of (T2) -/

/-- **The upper bound of (T2)** from `HWLittle` ([HW, Proposition 18, Lemma 19]). -/
theorem t2le {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hHW : HWLittle (n - k)) : T2le n k := by
  unfold T2le
  rw [tripleProd_eq_degreeFormula hkn.le]
  have h1 := natCard_csTri_le (n := n) hk hkn (N := n - k) (by omega)
  have h2 := card_G_le (n := n) (N := n - k)
  have h3 := card_subB_le (n := n) hHW
  have h4 := card_subA_le (n := n) (k := k) (N := n - k) (by omega)
  calc (Nat.card {U : Finset (Seg n) // IsCSTriangulation k U} : ℚ)
      ≤ ((SubA n (n - k)).card : ℚ) := by exact_mod_cast h1.trans (h2.trans h3)
    _ ≤ _ := h4

end ZetaLis.KStar

namespace ZetaLis

open Finset

variable {n : ℕ} [NeZero n] (K : Type*) [Field K]

/-- **Theorem 3** from `HWLittle` ([HW, Proposition 18, Lemma 19]). For `1 ≤ M ≤ n - 1` and every
`γ`-compatible order, `in(I_{M+1}) = J_M` and the `(M+1)`-minors form a Gröbner basis. -/
theorem theorem3_of_HW {M : ℕ} (hM : 1 ≤ M) (hMn : M < n)
    {m : MonomialOrder (Cell n)} (hm : IsGammaCompatible m) (hHW : KStar.HWLittle (n - M)) :
    initialIdeal m (minorIdeal K n (M + 1)) = ballotIdeal K n M ∧
      IsGroebnerBasis m (minors K n (M + 1)) (minorIdeal K n (M + 1)) :=
  theorem3_of_T2 K hM hMn hm (KStar.t2le hM hMn hHW)

/-- **Theorem 2** from `HWLittle` ([HW, Proposition 18, Lemma 19]). `ζ` and the length of the
longest increasing subsequence are equidistributed on `S_n`. -/
theorem theorem2_of_HW (hHW : ∀ N, KStar.HWLittle N) (v : ℕ) :
    (univ.filter fun w : Equiv.Perm (Fin n) => zeta w = v).card =
      (univ.filter fun w : Equiv.Perm (Fin n) => lisPerm w = v).card :=
  theorem2_of_T2 (fun M hM hMn => KStar.t2le hM hMn (hHW (n - M))) v

end ZetaLis
