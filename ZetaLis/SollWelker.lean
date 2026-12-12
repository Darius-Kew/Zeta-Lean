import ZetaLis.Segments

/-!
# Comparison with Soll–Welker: `Ψ ∘ Φ = σ` (Lemma 8.1 of the paper)

Soll and Welker [SW, §3] label the vertices of the `2n`-gon `1, …, 2n` (our vertex `0` is their
vertex `2n`, `ZetaLis.swLabel`) and send the orbit of a segment `{a < b}` to the matrix entry

  `Ψ({a, b}) = ((a + 1) mod n, b mod n)` if `b - a ≤ n`, and `((b + 1) mod n, a mod n)` otherwise,

with residues in `{1, …, n}`. We record [SW] matrix indices as residues modulo `n`, that is as
elements of `Fin n` (`ZetaLis.swPsi`); the [SW] index `j ∈ {1, …, n}` is the residue of `j`.

**`ZetaLis.swPsi_phi`**: for every cell `(i, v)` and both segments of the orbit `Φ(i, v)`,
`Ψ` gives the entry `σ(i, v) = (v + 1, i)` (`ZetaLis.sigmaSW`). So `σ` transposes the matrix and
shifts the column labels, as stated in Lemma 8.1.
-/

namespace ZetaLis

open Fin.NatCast

section Defs

/-- The [SW] map `Ψ` on a segment `{a < b}` with [SW] vertex labels `a, b ∈ {1, …, 2n}`, with the
matrix indices read as residues modulo `n`. -/
def swPsi (n : ℕ) [NeZero n] (a b : ℕ) : Fin n × Fin n :=
  if b - a ≤ n then (((a + 1 : ℕ) : Fin n), ((b : ℕ) : Fin n))
  else (((b + 1 : ℕ) : Fin n), ((a : ℕ) : Fin n))

end Defs

variable {n : ℕ} [NeZero n]

/-- The [SW] label of our vertex `x`: vertices `1, …, 2n`, with our `0` read as `2n`. -/
def swLabel (x : Fin (2 * n)) : ℕ := if x.val = 0 then 2 * n else x.val

/-- `Ψ` of the segment with endpoints `x, y`. -/
def swPsiPair (x y : Fin (2 * n)) : Fin n × Fin n :=
  swPsi n (min (swLabel x) (swLabel y)) (max (swLabel x) (swLabel y))

/-- The relabelling `σ(i, v) = (v + 1, i)` of Lemma 8.1, as residues modulo `n`. -/
def sigmaSW (c : Cell n) : Fin n × Fin n := (((c.2.val + 1 : ℕ) : Fin n), ((c.1.val : ℕ) : Fin n))

lemma natCast_eq_of {x y : ℕ} (k : ℕ) (h : x = y + k * n) : (x : Fin n) = (y : Fin n) := by
  subst h
  apply Fin.ext
  rw [Fin.val_natCast, Fin.val_natCast, Nat.add_mul_mod_self_right]

lemma swPsiPair_comm (x y : Fin (2 * n)) : swPsiPair x y = swPsiPair y x := by
  unfold swPsiPair
  rw [min_comm, max_comm]

/-- The arithmetic behind Lemma 8.1, for the endpoints `A = v` and `B = n + i` or `i` of the
representative segment of `Φ(i, v)`, and for their half-turns. -/
lemma swPsi_phi_aux (i v : Fin n) (A B : Fin (2 * n)) (hA : A.val = v.val)
    (hB : B.val = if i.val ≤ v.val then n + i.val else i.val) :
    swPsiPair A B = sigmaSW (i, v) ∧ swPsiPair (rho A) (rho B) = sigmaSW (i, v) := by
  have hi := i.isLt
  have hv := v.isLt
  have hA2 := A.isLt
  have hB2 := B.isLt
  have hrA := rho_val A
  have hrB := rho_val B
  unfold swPsiPair swPsi swLabel sigmaSW
  simp only [min_def, max_def]
  refine ⟨?_, ?_⟩ <;> split_ifs at hB hrA hrB ⊢ <;> refine Prod.ext ?_ ?_ <;> (try dsimp only) <;>
    first
    | (exfalso; omega)
    | exact natCast_eq_of 0 (by omega)
    | exact natCast_eq_of 1 (by omega)
    | exact natCast_eq_of 2 (by omega)
    | exact (natCast_eq_of 1 (by omega)).symm
    | exact (natCast_eq_of 2 (by omega)).symm

/-- **Lemma 8.1** (`Ψ ∘ Φ = σ`). For every segment `{x, y}` of the orbit `Φ(c)`, the [SW] map `Ψ`
gives the matrix entry `σ(c)`. -/
theorem swPsi_phi (c : Cell n) {s : Seg n} (hs : s ∈ (phi c).1) {x y : Fin (2 * n)}
    (hxy : s.1 = s(x, y)) : swPsiPair x y = sigmaSW c := by
  obtain ⟨i, v⟩ := c
  have key := swPsi_phi_aux i v ⟨v.val, by have := v.isLt; omega⟩
    ⟨if i.val ≤ v.val then n + i.val else i.val, by have := i.isLt; split_ifs <;> omega⟩ rfl rfl
  simp only [phi, orbit, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · simp only [phiSeg] at hxy
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact key.1
    · rw [← h1, ← h2, swPsiPair_comm]
      exact key.1
  · simp only [rhoSeg, phiSeg, Sym2.map_mk] at hxy
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact key.2
    · rw [← h1, ← h2, swPsiPair_comm]
      exact key.2

end ZetaLis
