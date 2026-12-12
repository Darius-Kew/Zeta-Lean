import ZetaLis.Algebra.Determinantal
import ZetaLis.D1.Columns

/-!
# The two-line array of a monomial (towards (D1))

The monomial `x^a` of `K[G]` is encoded by the two-line array `ZetaLis.D1.arr a`: each cell
`(i, j)` is listed `a (i, j)` times, rows ascending and, within a row, columns descending, so the
array is sorted for `ZetaLis.RSK.ArrLE` (`ZetaLis.D1.pairwise_arr`).

* `ZetaLis.D1.count_arr`, `ZetaLis.D1.arr_injective`: the array determines the monomial.
* `ZetaLis.D1.length_arr`: the array has `deg a` entries.
* `ZetaLis.D1.length_le_of_isDiagFace`: a strictly increasing subsequence of the column indices
  comes from a diagonal family of cells, so if the support of `a` contains no diagonal family of
  size `M + 1` it has length at most `M`.
-/

namespace ZetaLis.D1

open Finset RSK

variable {n : ℕ}

variable (n) in
/-- All cells, rows ascending and, within a row, columns descending. -/
def cellList : List (Cell n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).reverse.map fun j => (i, j)

/-- A cell as a pair of natural numbers. -/
def toPair (c : Cell n) : ℕ × ℕ := (c.1.val, c.2.val)

lemma toPair_injective : Function.Injective (toPair (n := n)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [toPair, Prod.mk.injEq] at h
  rw [Fin.ext h.1, Fin.ext h.2]

/-- The two-line array of the monomial `x^a`. -/
def arr (a : Cell n →₀ ℕ) : List (ℕ × ℕ) :=
  (cellList n).flatMap fun c => List.replicate (a c) (toPair c)

lemma mem_cellList (c : Cell n) : c ∈ cellList n := by
  simp [cellList]

lemma nodup_cellList : (cellList n).Nodup := by
  unfold cellList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_reverse.2 (List.nodup_finRange n)).map fun j j' h => by
      simpa using h
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ i' _ hii' => ?_
    rw [Function.onFun, List.disjoint_left]
    intro c hc hc'
    simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hc hc'
    obtain ⟨j, rfl⟩ := hc
    obtain ⟨j', hj'⟩ := hc'
    exact hii' (congrArg Prod.fst hj').symm

lemma pairwise_cellList :
    (cellList n).Pairwise fun c c' => ArrLE (toPair c) (toPair c') := by
  unfold cellList
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_reverse.2 (List.pairwise_lt_finRange n)).imp fun h => ?_
    exact Or.inr ⟨rfl, le_of_lt h⟩
  · refine (List.pairwise_lt_finRange n).imp fun {i i'} h => ?_
    intro c hc c' hc'
    simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and] at hc hc'
    obtain ⟨j, rfl⟩ := hc
    obtain ⟨j', rfl⟩ := hc'
    exact Or.inl h

/-- The array is sorted. -/
lemma pairwise_arr (a : Cell n →₀ ℕ) : (arr a).Pairwise ArrLE := by
  unfold arr
  rw [List.pairwise_flatMap]
  refine ⟨fun c _ => List.pairwise_replicate.2 (Or.inr (Or.inr ⟨rfl, le_rfl⟩)), ?_⟩
  refine pairwise_cellList.imp fun h => ?_
  intro x hx y hy
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact h

lemma mem_arr {a : Cell n →₀ ℕ} {p : ℕ × ℕ} : p ∈ arr a ↔ ∃ c, a c ≠ 0 ∧ p = toPair c := by
  simp only [arr, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨c, -, h1, rfl⟩
    exact ⟨c, h1, rfl⟩
  · rintro ⟨c, h1, rfl⟩
    exact ⟨c, mem_cellList c, h1, rfl⟩

lemma count_arr (a : Cell n →₀ ℕ) (c : Cell n) : (arr a).count (toPair c) = a c := by
  classical
  unfold arr
  rw [List.count_flatMap]
  have : ∀ c' : Cell n, (List.count (toPair c) ∘ fun c => List.replicate (a c) (toPair c)) c' =
      if c' = c then a c' else 0 := by
    intro c'
    simp only [Function.comp_apply, List.count_replicate]
    by_cases h : c' = c
    · simp [h]
    · have : ¬ (toPair c' == toPair c) = true := by
        simpa using fun h' => h (toPair_injective h')
      simp [this, h]
  rw [List.map_congr_left (fun c' _ => this c'), ← List.sum_toFinset _ nodup_cellList]
  have hu : (cellList n).toFinset = univ := by
    ext c'
    simp [mem_cellList]
  rw [hu, Finset.sum_ite_eq']
  simp

lemma arr_injective : Function.Injective (arr (n := n)) := by
  intro a a' h
  ext c
  rw [← count_arr a c, ← count_arr a' c, h]

lemma length_arr (a : Cell n →₀ ℕ) : (arr a).length = a.degree := by
  classical
  unfold arr
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ nodup_cellList]
  have hu : (cellList n).toFinset = univ := by
    ext c'
    simp [mem_cellList]
  rw [hu, Finsupp.degree_eq_sum]

lemma lt_of_mem_arr {a : Cell n →₀ ℕ} {p : ℕ × ℕ} (hp : p ∈ arr a) : p.1 < n ∧ p.2 < n := by
  obtain ⟨c, -, rfl⟩ := mem_arr.1 hp
  exact ⟨c.1.isLt, c.2.isLt⟩

/-- **Increasing subsequences are diagonal families.** -/
theorem length_le_of_isDiagFace {M : ℕ} {a : Cell n →₀ ℕ} (ha : IsDiagFace M a.support)
    (s : List ℕ) (hs : s.Sublist ((arr a).map Prod.snd)) (hinc : s.Pairwise (· < ·)) :
    s.length ≤ M := by
  classical
  obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.1 hs
  rw [List.length_map]
  have h1 : s'.Pairwise ArrLE := (pairwise_arr a).sublist hs'
  rw [List.pairwise_map] at hinc
  have h2 : s'.Pairwise fun p p' => p.1 < p'.1 ∧ p.2 < p'.2 :=
    (h1.and hinc).imp fun {p p'} h => by
      rcases h with ⟨h | ⟨h, h'⟩, h''⟩
      · exact ⟨h, h''⟩
      · omega
  have hnd : s'.Nodup := h2.imp fun {p p'} h hh => by subst hh; omega
  have hmem : ∀ p ∈ s', ∃ c, a c ≠ 0 ∧ p = toPair c := fun p hp => mem_arr.1 (hs'.subset hp)
  set B : Finset (Cell n) := univ.filter fun c => toPair c ∈ s'
  have hBimg : B.image toPair = s'.toFinset := by
    ext p
    simp only [B, mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact hc
    · intro hp
      obtain ⟨c, -, rfl⟩ := hmem p hp
      exact ⟨c, hp, rfl⟩
  have hcard : B.card = s'.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← hBimg,
      card_image_of_injective _ toPair_injective]
  have hBsub : B ⊆ a.support := by
    intro c hc
    simp only [B, mem_filter, mem_univ, true_and] at hc
    obtain ⟨c', hc', he⟩ := hmem _ hc
    rw [toPair_injective he]
    exact Finsupp.mem_support_iff.2 hc'
  have hBdiag : IsDiagonal B := by
    intro c hc c' hc'
    simp only [B, mem_filter, mem_univ, true_and] at hc hc'
    by_cases he : c = c'
    · subst he
      simp
    · have hne : toPair c ≠ toPair c' := fun h => he (toPair_injective h)
      have h3 : s'.Pairwise fun p p' =>
          (p.1 < p'.1 ∧ p.2 < p'.2) ∨ (p'.1 < p.1 ∧ p'.2 < p.2) := h2.imp Or.inl
      have h4 := @List.Pairwise.forall _ _ _ ⟨fun _ _ h => h.symm⟩ h3 _ hc _ hc' hne
      simp only [toPair] at h4
      rw [Fin.lt_def, Fin.lt_def]
      omega
  rw [← hcard]
  exact ha B hBsub hBdiag

end ZetaLis.D1
