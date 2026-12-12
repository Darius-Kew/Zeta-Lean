import ZetaLis.Combinatorics.DiagPaths
import ZetaLis.Algebra.Determinantal

/-!
# The path determinant for the diagonal complex

* `ZetaLis.LGV.det_factorial_hankel`: `det [(A + s + r)!]_{s,r<M} = ∏_{s<M} (A+s)! · ∏_{i<M} i!`,
  by factoring `(A+s)!` out of row `s` and recognising a Vandermonde matrix of rising factorials.
* `ZetaLis.LGV.det_pathMatrix_src_snk`: the path matrix `[binom(2n-2-s-r, n-1-r)]` of the sources
  `(r, 0)` and sinks `(n-1, n-1-s)` has determinant `ZetaLis.degreeFormula n M`, the product formula
  of [BC, Theorem 6.5].
-/

namespace ZetaLis.LGV

open Finset Matrix Polynomial

/-- `∏_{i<k} i!`. -/
def sfr (k : ℕ) : ℕ := ∏ i ∈ range k, i.factorial

lemma sfr_pos (k : ℕ) : 0 < sfr k := prod_pos fun i _ => Nat.factorial_pos i

lemma det_vandermonde_fin (M : ℕ) :
    (vandermonde fun i : Fin M => (i : ℚ)).det = sfr M := by
  rcases M with _ | k
  · simp [sfr]
  · rw [det_vandermonde_id_eq_superFactorial]
    congr 1
    induction k with
    | zero => simp [sfr]
    | succ k ih =>
      rw [Nat.superFactorial_succ, ih]
      simp only [sfr, prod_range_succ]
      ring

/-- **Hankel determinant of factorials.**
`det [(A + s + r)!]_{s,r<M} = ∏_{s<M} (A+s)! · ∏_{i<M} i!`. -/
lemma det_factorial_hankel (A M : ℕ) :
    (Matrix.of fun s r : Fin M => (((A + s + r).factorial : ℕ) : ℚ)).det =
      (∏ s : Fin M, (((A + s).factorial : ℕ) : ℚ)) * sfr M := by
  have hfac : (Matrix.of fun s r : Fin M => (((A + s + r).factorial : ℕ) : ℚ)) =
      diagonal (fun s : Fin M => (((A + s).factorial : ℕ) : ℚ)) *
        Matrix.of fun s r : Fin M => (ascPochhammer ℚ r).eval (((A + s + 1 : ℕ) : ℚ)) := by
    ext s r
    rw [diagonal_mul, of_apply, of_apply, ← ascPochhammer_eval_cast,
      ascPochhammer_nat_eq_ascFactorial, ← Nat.cast_mul, Nat.factorial_mul_ascFactorial]
  rw [hfac, det_mul, det_diagonal]
  congr 1
  have h := det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun s : Fin M => (((A + s + 1 : ℕ) : ℚ))) (fun r => ascPochhammer ℚ r)
    (fun r => ascPochhammer_natDegree ℚ r) (fun r => monic_ascPochhammer ℚ r)
  rw [← h]
  have : (fun s : Fin M => (((A + s + 1 : ℕ) : ℚ))) =
      fun s : Fin M => ((s : ℕ) : ℚ) + (A + 1 : ℚ) := by
    funext s
    push_cast
    ring
  rw [this, det_vandermonde_add, det_vandermonde_fin]

lemma prod_factorial_add (a k : ℕ) :
    ∏ x ∈ range k, (((a + x).factorial : ℕ) : ℚ) = (sfr (a + k) : ℚ) / sfr a := by
  have h := prod_range_add (fun i => i.factorial) a k
  have ha : (sfr a : ℚ) ≠ 0 := by exact_mod_cast (sfr_pos a).ne'
  rw [eq_div_iff ha, mul_comm]
  unfold sfr
  rw [h]
  push_cast
  rfl

/-- The path matrix of the sources `(r, 0)` and sinks `(n - 1, n - 1 - s)` has entries
`binom(2n - 2 - s - r, n - 1 - r)`, and its determinant is the degree formula. -/
lemma det_pathMatrix_src_snk {n M : ℕ} (hMn : M ≤ n) :
    ((pathMatrix (src M) (snk n M)).det : ℚ) = degreeFormula n M := by
  have hentry : ∀ s r : Fin M, ((pathMatrix (src M) (snk n M) s r : ℤ) : ℚ) =
      (1 / ((n - 1 - s : ℕ).factorial : ℚ)) * (((2 * n - 2 - s - r : ℕ).factorial : ℕ) : ℚ) *
        (1 / ((n - 1 - r : ℕ).factorial : ℚ)) := by
    intro s r
    have hs := s.isLt
    have hr := r.isLt
    simp only [pathMatrix, of_apply]
    rw [card_lpath, lev_src, lev_snk hMn]
    simp only [src, snk]
    push_cast
    rw [show 2 * n - 2 - s.val - r.val = 2 * n - 2 - s - r from rfl,
      Nat.cast_choose ℚ (show n - 1 - r ≤ 2 * n - 2 - s - r by omega),
      show 2 * n - 2 - s - r - (n - 1 - r) = n - 1 - s by omega]
    field_simp
  have hmat : (pathMatrix (src M) (snk n M)).map (Int.castRingHom ℚ) =
      diagonal (fun s : Fin M => 1 / ((n - 1 - s : ℕ).factorial : ℚ)) *
        (Matrix.of fun s r : Fin M => (((2 * n - 2 - s - r : ℕ).factorial : ℕ) : ℚ)) *
        diagonal (fun r : Fin M => 1 / ((n - 1 - r : ℕ).factorial : ℚ)) := by
    ext s r
    rw [mul_diagonal, diagonal_mul, map_apply, of_apply, eq_intCast, hentry]
  have hrev :
      (Matrix.of fun s r : Fin M => (((2 * n - 2 - s - r : ℕ).factorial : ℕ) : ℚ)).det =
      (Matrix.of fun s r : Fin M => (((2 * n - 2 * M + s + r).factorial : ℕ) : ℚ)).det := by
    rw [← det_submatrix_equiv_self Fin.revPerm]
    congr 1
    ext s r
    simp only [submatrix_apply, of_apply, Fin.revPerm_apply, Fin.val_rev]
    have hs := s.isLt
    have hr := r.isLt
    congr 3
    omega
  rw [show ((pathMatrix (src M) (snk n M)).det : ℚ) =
      ((pathMatrix (src M) (snk n M)).map (Int.castRingHom ℚ)).det from
      RingHom.map_det (Int.castRingHom ℚ) _, hmat, det_mul, det_mul, det_diagonal, hrev,
    det_factorial_hankel]
  -- the product identity
  have hP1 : ∏ s : Fin M, (((2 * n - 2 * M + s).factorial : ℕ) : ℚ) =
      (sfr (2 * n - M) : ℚ) / sfr (2 * n - 2 * M) := by
    rw [Fin.prod_univ_eq_prod_range (fun s => (((2 * n - 2 * M + s).factorial : ℕ) : ℚ)) M,
      prod_factorial_add, show 2 * n - 2 * M + M = 2 * n - M by omega]
  have hP2 : ∏ s : Fin M, 1 / ((n - 1 - s : ℕ).factorial : ℚ) =
      (sfr (n - M) : ℚ) / sfr n := by
    rw [Fin.prod_univ_eq_prod_range (fun s => 1 / ((n - 1 - s : ℕ).factorial : ℚ)) M,
      prod_div_distrib, prod_const_one, ← prod_range_reflect]
    have : ∏ j ∈ range M, (((n - 1 - (M - 1 - j)).factorial : ℕ) : ℚ) =
        ∏ j ∈ range M, (((n - M + j).factorial : ℕ) : ℚ) := by
      apply prod_congr rfl
      intro j hj
      rw [mem_range] at hj
      congr 3
      omega
    rw [this, prod_factorial_add, show n - M + M = n by omega]
    have h1 : (sfr n : ℚ) ≠ 0 := by exact_mod_cast (sfr_pos _).ne'
    have h2 : (sfr (n - M) : ℚ) ≠ 0 := by exact_mod_cast (sfr_pos _).ne'
    field_simp
  rw [hP1, hP2]
  unfold degreeFormula
  have e : ∏ x ∈ range (n - M), ((x.factorial : ℕ) : ℚ) = sfr (n - M) := by
    unfold sfr
    push_cast
    rfl
  rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_factorial_add,
    prod_factorial_add, prod_factorial_add, e]
  rw [show n + (n - M) = 2 * n - M by omega, show M + (n - M) = n by omega,
    show n - M + (n - M) = 2 * n - 2 * M by omega]
  have h0 : ∀ k, (sfr k : ℚ) ≠ 0 := fun k => by exact_mod_cast (sfr_pos k).ne'
  field_simp [h0]

end ZetaLis.LGV
