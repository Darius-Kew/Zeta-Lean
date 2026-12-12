import ZetaLis.KStar.Main

/-!
# Stars as pseudolines (towards (T2))

For a `k`-triangulation `T` of the `2n`-gon, `sig k T x y` is the star of `T` containing the
angle of `T` at `x` whose half-open interval `(w, u]` (in lifts from `x`) contains `y`. The two
local rules `sig_succ_of_not` and `sig_succ_of_mem` drive the pseudoline duality of
`ZetaLis.T2.Network`: they describe how the star "seen from `x` in direction `y`" changes when `y`
moves by one vertex.
-/

namespace ZetaLis.KStar

open Finset

variable {n : ℕ} [NeZero n] {k : ℕ} {T : Finset (Seg n)}

/-! ### Vertices given by natural numbers -/

/-- The vertex `a mod 2n`. -/
def vtx (a : ℕ) : Fin (2 * n) := ⟨a % (2 * n), Nat.mod_lt _ (by have := NeZero.pos n; omega)⟩

lemma vtx_val (a : ℕ) : (vtx (n := n) a).val = a % (2 * n) := rfl

lemma vtx_add_two_n (a : ℕ) : vtx (n := n) (a + 2 * n) = vtx a := by
  apply Fin.ext
  simp only [vtx_val, Nat.add_mod_right]

lemma vtx_eq_iff {a b : ℕ} : vtx (n := n) a = vtx b ↔ a % (2 * n) = b % (2 * n) := by
  rw [Fin.ext_iff, vtx_val, vtx_val]

lemma lift_vtx {a b : ℕ} (h : a ≤ b) (h' : b < a + 2 * n) :
    lift (vtx (n := n) a) (vtx b) = b - a := by
  have hn : 0 < 2 * n := by have := NeZero.pos n; omega
  apply val_sub_of (by omega)
  rw [vtx_val, vtx_val]
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have ha := Nat.mod_add_div a (2 * n)
  have hlt := Nat.mod_lt a hn
  have e : (a + c) % (2 * n) = (a % (2 * n) + c) % (2 * n) := by
    conv_lhs => rw [← Nat.mod_add_div a (2 * n)]
    rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]
  rw [e]
  rcases Nat.lt_or_ge (a % (2 * n) + c) (2 * n) with h1 | h1
  · left
    rw [Nat.mod_eq_of_lt h1]
  · right
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    omega

lemma vtx_add_one (a : ℕ) : vtx (n := n) a + 1 = vtx (a + 1) := by
  have hn : 1 < 2 * n ∨ 2 * n = 1 := by have := NeZero.pos n; omega
  apply Fin.ext
  rw [Fin.val_add, vtx_val, vtx_val]
  rcases hn with hn | hn
  · rw [Fin.val_one', Nat.mod_eq_of_lt hn, Nat.mod_add_mod]
  · omega

/-! ### The previous neighbour and the star seen in a direction -/

open Classical in
/-- The last neighbour of `x` in `T` strictly before `y`, in lifts from `x` (`x` if there is
none). -/
noncomputable def prevNb (T : Finset (Seg n)) (x y : Fin (2 * n)) : Fin (2 * n) :=
  if h : (univ.filter fun w => InE T (x, w) ∧ lift x w < lift x y).Nonempty then
    Classical.choose ((univ.filter fun w => InE T (x, w) ∧ lift x w < lift x y).exists_max_image
      (lift x) h)
  else x

lemma prevNb_spec {x y w : Fin (2 * n)} (hw : InE T (x, w)) (hwy : lift x w < lift x y) :
    InE T (x, prevNb T x y) ∧ lift x (prevNb T x y) < lift x y ∧
      ∀ w', InE T (x, w') → lift x w' < lift x y → lift x w' ≤ lift x (prevNb T x y) := by
  classical
  have hne : (univ.filter fun w => InE T (x, w) ∧ lift x w < lift x y).Nonempty :=
    ⟨w, mem_filter.2 ⟨mem_univ _, hw, hwy⟩⟩
  have hs := Classical.choose_spec
    ((univ.filter fun w => InE T (x, w) ∧ lift x w < lift x y).exists_max_image (lift x) hne)
  have e : prevNb T x y = Classical.choose
      ((univ.filter fun w => InE T (x, w) ∧ lift x w < lift x y).exists_max_image (lift x)
        hne) := by
    unfold prevNb
    rw [dif_pos hne]
  rw [e]
  obtain ⟨h1, h2⟩ := hs
  rw [mem_filter] at h1
  exact ⟨h1.2.1, h1.2.2, fun w' h1' h2' => h2 w' (mem_filter.2 ⟨mem_univ _, h1', h2'⟩)⟩

lemma prevNb_eq {x y w : Fin (2 * n)} (hw : InE T (x, w)) (hwy : lift x w < lift x y)
    (hmax : ∀ w', InE T (x, w') → lift x w' < lift x y → lift x w' ≤ lift x w) :
    prevNb T x y = w := by
  obtain ⟨h1, h2, h3⟩ := prevNb_spec hw hwy
  have a1 := h3 w hw hwy
  have a2 := hmax _ h1 h2
  exact lift_inj.1 (show lift x (prevNb T x y) = lift x w by omega)

open Classical in
variable (k) in
/-- The star of `T` containing the angle of `T` at `x` that contains the direction `y`. -/
noncomputable def sig (T : Finset (Seg n)) (x y : Fin (2 * n)) :
    Finset (Fin (2 * n) × Fin (2 * n)) :=
  if h : ∃ X ∈ Stars k T, (x, prevNb T x y) ∈ X then Classical.choose h else ∅

section Sig

variable (hT : IsKTri k T) (hk : 1 ≤ k) (hkn : k < n)
include hT hk hkn

lemma prevNb_rel {x y : Fin (2 * n)} (h1 : k < lift x y) (h2 : lift x y + k ≤ 2 * n) :
    (x, prevNb T x y) ∈ RelAng k T ∧ InE T (x, prevNb T x y) ∧
      lift x (prevNb T x y) < lift x y ∧
      ∀ w', InE T (x, w') → lift x w' < lift x y → lift x w' ≤ lift x (prevNb T x y) := by
  obtain ⟨w0, hw, hl⟩ : ∃ w0, InE T (x, w0) ∧ lift x w0 = k :=
    ⟨_, (inE_add_k hT hk hkn x).1, lift_add_fin x ⟨k, by omega⟩⟩
  obtain ⟨p1, p2, p3⟩ := prevNb_spec (y := y) hw (by omega)
  have := p3 w0 hw (by omega)
  refine ⟨(mem_relAng_iff hT hk hkn).2 ⟨p1, by simp only; omega, by simp only; omega⟩, p1, p2, p3⟩

lemma exists_mem_stars {p : Fin (2 * n) × Fin (2 * n)} (hp : p ∈ RelAng k T) :
    ∃ X ∈ Stars k T, p ∈ X := by
  obtain ⟨u, hA, h1, h2⟩ := mem_RelAng.1 hp
  obtain ⟨L, hL, h0, hk', -⟩ := exists_star hT hk hkn hA h1 h2
  refine ⟨angSet k L, (mem_Stars hT.1 hk).2 ⟨L, hL, rfl⟩, ?_⟩
  rw [show p = (p.1, p.2) from rfl, mem_angSet hL.1]
  exact ⟨0, h0, by rw [Nat.zero_add]; exact hk'⟩

omit hkn in
lemma stars_eq {X Y : Finset (Fin (2 * n) × Fin (2 * n))} (hX : X ∈ Stars k T)
    (hY : Y ∈ Stars k T) {p : Fin (2 * n) × Fin (2 * n)} (h1 : p ∈ X) (h2 : p ∈ Y) : X = Y := by
  obtain ⟨L, hL, rfl⟩ := (mem_Stars hT.1 hk).1 hX
  obtain ⟨L', hL', rfl⟩ := (mem_Stars hT.1 hk).1 hY
  obtain ⟨i, e0, e1⟩ := (mem_angSet hL.1).1 (show (p.1, p.2) ∈ angSet k L from h1)
  obtain ⟨j, f0, f1⟩ := (mem_angSet hL'.1).1 (show (p.1, p.2) ∈ angSet k L' from h2)
  exact angSet_eq hT.1 hL hL' (e0.trans f0.symm) (e1.trans f1.symm)

lemma sig_mem {x y : Fin (2 * n)} (h1 : k < lift x y) (h2 : lift x y + k ≤ 2 * n) :
    sig k T x y ∈ Stars k T ∧ (x, prevNb T x y) ∈ sig k T x y := by
  have hex := exists_mem_stars hT hk hkn (prevNb_rel hT hk hkn h1 h2).1
  have e : sig k T x y = Classical.choose hex := by
    unfold sig
    rw [dif_pos hex]
  rw [e]
  exact Classical.choose_spec hex

lemma sig_eq {x y : Fin (2 * n)} (h1 : k < lift x y) (h2 : lift x y + k ≤ 2 * n)
    {X : Finset (Fin (2 * n) × Fin (2 * n))} (hX : X ∈ Stars k T) (hp : (x, prevNb T x y) ∈ X) :
    sig k T x y = X :=
  stars_eq hT hk (sig_mem hT hk hkn h1 h2).1 hX (sig_mem hT hk hkn h1 h2).2 hp

/-- **Moving the direction across a non-edge.** If `[x, y]` is not an edge, the star seen from `x`
does not change when the direction moves from `y` to `y + 1`. -/
lemma sig_succ_of_not {x y : Fin (2 * n)} (hxy : ¬ InE T (x, y)) (h1 : k < lift x y)
    (h2 : lift x y + 1 + k ≤ 2 * n) : sig k T x (y + 1) = sig k T x y := by
  have hy1 : lift x (y + 1) = lift x y + 1 := lift_add_one' x y (by omega)
  obtain ⟨-, p1, p2, p3⟩ := prevNb_rel hT hk hkn h1 (by omega)
  have e : prevNb T x (y + 1) = prevNb T x y := by
    refine prevNb_eq p1 (by omega) fun w' hw' hl => ?_
    rcases Nat.lt_or_ge (lift x w') (lift x y) with h | h
    · exact p3 w' hw' h
    · exfalso
      have : w' = y := lift_inj.1 (show lift x w' = lift x y by omega)
      exact hxy (this ▸ hw')
  unfold sig
  rw [e]

/-- **Moving the direction across an edge.** If `[x, y]` is an edge, the star seen from `x` in
the direction just after `y` is the star seen from `y` in the direction of `x`: both contain the
edge `[x, y]`, with `y` the first edge of the angle at `x` and `x` the second edge of the angle at
`y`. -/
lemma sig_succ_of_mem {x y : Fin (2 * n)} (hxy : InE T (x, y)) (h1 : k ≤ lift x y)
    (h2 : lift x y + 1 + k ≤ 2 * n) : sig k T x (y + 1) = sig k T y x := by
  have hy1 : lift x (y + 1) = lift x y + 1 := lift_add_one' x y (by omega)
  have hsum : lift x y + lift y x = 2 * n := lift_add_lift_eq hxy.1
  have e : prevNb T x (y + 1) = y :=
    prevNb_eq hxy (by omega) fun w' _ hl => by omega
  obtain ⟨hX, hpX⟩ := sig_mem hT hk hkn (x := x) (y := y + 1) (by omega) (by omega)
  rw [e] at hpX
  obtain ⟨L, hL, hXL⟩ := (mem_Stars hT.1 hk).1 hX
  rw [hXL] at hpX
  obtain ⟨i, e0, e1⟩ := (mem_angSet hL.1).1 hpX
  have hA := hL.isAngle hT.1 (i + k)
  rw [show i + k + k + 1 = i + (2 * k + 1) by omega, hL.1, e0, e1] at hA
  have e' : prevNb T y x = L (i + k + k) := prevNb_eq hA.1 hA.2.2.1 fun t ht hl => by
    by_contra hc
    exact hA.2.2.2 t (by omega) hl ht
  symm
  refine sig_eq hT hk hkn (x := y) (y := x) (by omega) (by omega) hX ?_
  rw [e', hXL, mem_angSet hL.1]
  exact ⟨i + k, e1, rfl⟩

end Sig

end ZetaLis.KStar
