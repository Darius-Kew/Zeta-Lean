import Mathlib

/-!
# Cells, displacements and window coordinates

Conventions of Section 2 of the write-up. Positions and values are labelled
`0, …, n-1` and read modulo `n`; we represent `ℤ/n` by `Fin n`, whose subtraction and addition
are modular.

* A *cell* is a pair `(i, v)` of a position and a value.
* The *displacement* of a cell is `d(i,v) = (v - i) mod n`.
* The *window coordinate* at cut `t` of a label `x` is `(x - t) mod n`.

The file also contains two small helper lemmas that express `Fin` addition and subtraction on
natural-number representatives, so that later proofs can finish with `omega`.
-/

namespace ZetaLis

/-- A cell `(i, v) ∈ ℤ/n × ℤ/n`: position `i` and value `v` (Section 2). -/
abbrev Cell (n : ℕ) := Fin n × Fin n

variable {n : ℕ}

/-- The displacement `d(i, v) = (v - i) mod n ∈ {0, …, n-1}` of a cell (Section 2). -/
def disp (c : Cell n) : ℕ := (c.2 - c.1).val

/-- The weight `γ(i, v) = d(i, v)²` of the variable `G_{iv}` (Section 3). -/
def gamma (c : Cell n) : ℕ := disp c ^ 2

/-- The window coordinate `(x - t) mod n` of the label `x` at the cut `t` (Section 2). -/
def win (t x : Fin n) : ℕ := (x - t).val

/-- `Fin` subtraction on representatives. -/
lemma val_sub_eq (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n + a.val - b.val := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ n - b.val + a.val),
      Nat.mod_eq_of_lt (by omega : n - b.val + a.val - n < n)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : n - b.val + a.val < n)]
    omega

/-- `Fin` addition on representatives. -/
lemma val_add_eq (a b : Fin n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a.val + b.val),
      Nat.mod_eq_of_lt (by omega : a.val + b.val - n < n)]

lemma win_lt (t x : Fin n) : win t x < n := (x - t).isLt

lemma disp_lt (c : Cell n) : disp c < n := (c.2 - c.1).isLt

/-- `win t` is injective: window coordinates at a fixed cut determine the label. -/
lemma win_injective (t : Fin n) : Function.Injective (win t) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have ht := t.isLt
  unfold win at h
  simp only [val_sub_eq] at h
  ext
  split_ifs at h <;> omega

lemma win_inj (t : Fin n) {x y : Fin n} : win t x = win t y ↔ x = y :=
  (win_injective t).eq_iff

/-- The displacement is unchanged by passing to window coordinates:
`d(i, v) = (q - p) mod n` where `p, q` are the window coordinates of `i, v`. -/
lemma disp_eq_win (t : Fin n) (c : Cell n) :
    disp c = if win t c.1 ≤ win t c.2 then win t c.2 - win t c.1
      else n + win t c.2 - win t c.1 := by
  have hi := c.1.isLt
  have hv := c.2.isLt
  have ht := t.isLt
  unfold disp win
  simp only [val_sub_eq]
  split_ifs <;> omega

end ZetaLis
