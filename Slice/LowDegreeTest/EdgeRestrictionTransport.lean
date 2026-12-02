import Slice.LowDegreeTest.Basic

/-!
# The image of an edge restriction

The completion map of an edge `(i, j)` sends a Boolean bit and a point of the residual slice to
a slice point containing exactly one of `i` and `j`. This file shows that its image is exactly
the set of such slice points (`edgeCompletion_image_eq_mismatchSet`) and counts that set.
-/

namespace Slice.LowDegreeTest



noncomputable section

noncomputable instance edgeSliceFintype {n r : ℕ} (i j : Fin n) :
    Fintype (EdgeSlice n r i j) :=
  Fintype.ofInjective (fun y : EdgeSlice n r i j => y.1) Subtype.val_injective

noncomputable instance edgeCompletionDomainFintype {n r : ℕ} (i j : Fin n) :
    Fintype (Bool × EdgeSlice n r i j) := by
  classical
  refine ⟨(Finset.univ : Finset Bool).biUnion (fun b =>
    (Finset.univ : Finset (EdgeSlice n r i j)).image (fun y => (b, y))), ?_⟩
  intro p
  rcases p with ⟨b, y⟩
  simp

/-! ### The image of one edge restriction -/

/-- The points of the `(r+1)`-slice containing exactly one of the coordinates `i` and `j`. -/
def edgeCompletionMismatchSet {n r : ℕ} (i j : Fin n) :
    Finset (Slice n (r + 1)) :=
  (Finset.univ : Finset (Slice n (r + 1))).filter
    (fun S => i ∈ S.1 ↔ ¬ j ∈ S.1)

lemma edgeCompletion_mem_mismatch {n r : ℕ} (i j : Fin n) (hij : i ≠ j)
    (b : Bool) (y : EdgeSlice n r i j) :
    i ∈ (edgeCompletion i j hij b y).1 ↔
      ¬ j ∈ (edgeCompletion i j hij b y).1 := by
  rw [edgeCompletion_mem_left_iff, edgeCompletion_mem_right_iff]
  cases b <;> simp

lemma edgeCompletion_surjective_on_mismatch {n r : ℕ} (i j : Fin n)
    (hij : i ≠ j) (S : Slice n (r + 1))
    (hS : i ∈ S.1 ↔ ¬ j ∈ S.1) :
    ∃ b : Bool, ∃ y : EdgeSlice n r i j,
      edgeCompletion i j hij b y = S := by
  by_cases hi : i ∈ S.1
  · have hj : j ∉ S.1 := by
      simpa [hi] using hS
    let yval := (S.1.erase i).erase j
    have hy_sub : yval ⊆ edgeCarrier n i j := by
      intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hkj, hk⟩
      rcases Finset.mem_erase.mp hk with ⟨hki, hkS⟩
      exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki,
        Finset.mem_univ _⟩⟩
    have hcard_i : (S.1.erase i).card = r := by
      rw [Finset.card_erase_of_mem hi]
      simp [S.2]
    have hj_erase : j ∉ S.1.erase i := by
      simp [hj]
    have hcard : yval.card = r := by
      dsimp [yval]
      rw [Finset.erase_eq_of_notMem hj_erase]
      exact hcard_i
    let y : EdgeSlice n r i j := ⟨yval, hy_sub, hcard⟩
    refine ⟨true, y, ?_⟩
    apply Subtype.ext
    ext k
    by_cases hk_i : k = i
    · subst k
      simp [y, yval, edgeCompletion, edgeVertex, hi]
    · by_cases hk_j : k = j
      · subst k
        simp [y, yval, edgeCompletion, edgeVertex, hi, hj]
      · simp [y, yval, edgeCompletion, edgeVertex, hk_i, hk_j]
  · have hj : j ∈ S.1 := by
      by_contra hj
      exact hi ((hS.mpr hj))
    let yval := (S.1.erase i).erase j
    have hy_sub : yval ⊆ edgeCarrier n i j := by
      intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hkj, hk⟩
      rcases Finset.mem_erase.mp hk with ⟨hki, hkS⟩
      exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki,
        Finset.mem_univ _⟩⟩
    have hi_erase : i ∉ S.1.erase j := by
      simp [hi, hij]
    have hcard_j : (S.1.erase j).card = r := by
      rw [Finset.card_erase_of_mem hj]
      simp [S.2]
    have hcard : yval.card = r := by
      dsimp [yval]
      rw [Finset.erase_eq_of_notMem hi]
      exact hcard_j
    let y : EdgeSlice n r i j := ⟨yval, hy_sub, hcard⟩
    refine ⟨false, y, ?_⟩
    apply Subtype.ext
    ext k
    by_cases hk_i : k = i
    · subst k
      simp [y, yval, edgeCompletion, edgeVertex, hi, hj]
    · by_cases hk_j : k = j
      · subst k
        simp [y, yval, edgeCompletion, edgeVertex, hi, hj]
      · simp [y, yval, edgeCompletion, edgeVertex, hk_i, hk_j]

/-- The image of the completion map of the edge `(i, j)` is exactly the set of slice points
containing exactly one of `i` and `j`. -/
lemma edgeCompletion_image_eq_mismatchSet {n r : ℕ} (i j : Fin n)
    (hij : i ≠ j) :
      (Finset.univ : Finset (Bool × EdgeSlice n r i j)).image
        (fun p => edgeCompletion i j hij p.1 p.2) =
      edgeCompletionMismatchSet i j := by
  classical
  ext S
  constructor
  · intro hS
    rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      edgeCompletion_mem_mismatch i j hij p.1 p.2⟩
  · intro hS
    have hS' := (Finset.mem_filter.mp hS).2
    rcases edgeCompletion_surjective_on_mismatch i j hij S hS' with
      ⟨b, y, hy⟩
    apply Finset.mem_image.mpr
    exact ⟨(b, y), Finset.mem_univ _, hy⟩

/-- The slice points containing exactly one of `i` and `j` are as many as the points
`Bool × EdgeSlice n r i j` of the edge-restricted domain. -/
lemma edgeCompletion_mismatchSet_card {n r : ℕ} (i j : Fin n)
    (hij : i ≠ j) :
    (edgeCompletionMismatchSet (r := r) i j).card =
      Fintype.card (Bool × EdgeSlice n r i j) := by
  classical
  rw [← edgeCompletion_image_eq_mismatchSet (r := r) i j hij]
  rw [Finset.card_image_of_injective _ (edgeCompletion_injective i j hij)]
  simp

end

end Slice.LowDegreeTest
