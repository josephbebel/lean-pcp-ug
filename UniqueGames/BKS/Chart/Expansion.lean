import UniqueGames.BKS.Shortcode.ExpansionToSoundness
import UniqueGames.BKS.Chart.Homomorphism
import Grassmann.Graph.Expansion

/-!
# Transporting shortcode retention to Grassmann inside mass

This file formalizes Lemma 3.5 of Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode
graph and the 2-to-2 conjecture*: the preimage under the graph chart of a non-expanding set of
matrices is non-expanding in the Grassmann graph.  The graph chart sends nondegenerate binary
rank-one matrix steps injectively to Grassmann neighbours, and the Grassmann graph has twice the
degree of the loopless matrix graph.  The only discrepancy between the two samplers is that the
shortcode walk also samples the degenerate directions `a = 0` or `b = 0`, while the Grassmann
graph has no self-loops.  The main results are
`internalRetention_le_degenerateRate_add_two_grInsideMass` and its expansion form
`grExpansion_chartImage_le_of_internalRetention`.
-/

noncomputable section

namespace UniqueGames.BKS

open DKKMS
open scoped Matrix
open Boolean Grassmann

/-- Two matrices are adjacent in the loopless shortcode graph when their
difference is a nonzero rank-one matrix. -/
def MatrixAdjacent {ell m : ℕ} (M N : Mat ell m) : Prop :=
  ∃ a : Fin ell → F2, ∃ b : Fin m → F2,
    a ≠ 0 ∧ b ≠ 0 ∧ N = step M a b

instance {ell m : ℕ} : DecidableRel (MatrixAdjacent (ell := ell) (m := m)) :=
  Classical.decRel _

/-- The graph chart preserves and reflects loopless adjacency. -/
theorem graphVertex_adjacent_iff_matrixAdjacent {ell m : ℕ} (hell : 0 < ell)
    (M N : Mat ell m) :
    Grassmann.GrVertex.Adjacent (graphVertex M) (graphVertex N) ↔
      MatrixAdjacent M N := by
  unfold MatrixAdjacent
  constructor
  · intro h
    have hfin :
        Module.finrank F2 ↥(graphSubmodule M ⊓ graphSubmodule N) = ell - 1 := h
    have hadd :
        Module.finrank F2 ↥(graphSubmodule M ⊓ graphSubmodule N) + 1 = ell := by
      omega
    exact exists_rankOne_of_graphVertex_finrank_inf M N hadd
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact graphVertex_step_finrank_inf M a b ha hb

/-- The finite image of a matrix set in the standard Grassmann graph chart. -/
def chartImage {ell m : ℕ} (S : Finset (Mat ell m)) :
    Finset (GrVertex ell (ChartAmbient ell m)) :=
  S.image graphVertex

theorem card_chartImage {ell m : ℕ} (S : Finset (Mat ell m)) :
    (chartImage S).card = S.card := by
  exact Finset.card_image_of_injective S graphVertex_injective

/-- For a fixed matrix, charting preserves the number of neighbours that lie
in a finite set. -/
theorem card_chartImage_filter_adjacent {ell m : ℕ} (hell : 0 < ell)
    (S : Finset (Mat ell m)) (M : Mat ell m) :
    ((chartImage S).filter
      (Grassmann.GrVertex.Adjacent (graphVertex M))).card =
      (S.filter (MatrixAdjacent M)).card := by
  have heq :
      (chartImage S).filter
          (Grassmann.GrVertex.Adjacent (graphVertex M)) =
        (S.filter (MatrixAdjacent M)).image graphVertex := by
    ext L
    simp only [chartImage, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨N, hNS, rfl⟩, hadj⟩
      exact ⟨N, ⟨hNS,
        (graphVertex_adjacent_iff_matrixAdjacent hell M N).mp hadj⟩, rfl⟩
    · rintro ⟨N, ⟨hNS, hMN⟩, rfl⟩
      exact ⟨⟨N, hNS, rfl⟩,
        (graphVertex_adjacent_iff_matrixAdjacent hell M N).mpr hMN⟩
  rw [heq, Finset.card_image_of_injective _ graphVertex_injective]

/-- The ordered loopless edge count internal to a finite matrix set. -/
def matrixInsideCount {ell m : ℕ} (S : Finset (Mat ell m)) : ℕ :=
  ∑ M ∈ S, (S.filter (MatrixAdjacent M)).card

/-- The chart preserves the complete ordered inside-edge count. -/
theorem grInsideCount_chartImage {ell m : ℕ} (hell : 0 < ell)
    (S : Finset (Mat ell m)) :
    grInsideCount (chartImage S) = matrixInsideCount S := by
  classical
  unfold grInsideCount matrixInsideCount chartImage
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro M _
    exact card_chartImage_filter_adjacent hell S M
  · intro M _ N _ hEq
    exact graphVertex_injective hEq

/-- Direction pairs which produce the shortcode walk's degenerate self-loop. -/
def degenerateDirections (ell m : ℕ) : Finset (Direction ell m) :=
  Finset.univ.filter fun d => d.1 = 0 ∨ d.2 = 0

/-- A union bound for the two kinds of degenerate direction. -/
theorem card_degenerateDirections_le (ell m : ℕ) :
    (degenerateDirections ell m).card ≤ 2 ^ m + 2 ^ ell := by
  classical
  let left : Finset (Direction ell m) := Finset.univ.filter fun d => d.1 = 0
  let right : Finset (Direction ell m) := Finset.univ.filter fun d => d.2 = 0
  have hsubset : degenerateDirections ell m ⊆ left ∪ right := by
    intro d hd
    simp only [degenerateDirections, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd
    rcases hd with h | h
    · exact Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hleft : left.card = 2 ^ m := by
    have heq :
        left = Finset.product
          (Finset.univ.filter fun a : Fin ell → F2 => a = 0) Finset.univ := by
      ext d
      simp [left]
    have hzero :
        (Finset.univ.filter fun a : Fin ell → F2 => a = 0) = {0} := by
      ext a
      simp
    rw [heq, hzero]
    simp
  have hright : right.card = 2 ^ ell := by
    have heq :
        right = Finset.product Finset.univ
          (Finset.univ.filter fun b : Fin m → F2 => b = 0) := by
      ext d
      simp [right]
    have hzero :
        (Finset.univ.filter fun b : Fin m → F2 => b = 0) = {0} := by
      ext b
      simp
    rw [heq, hzero]
    simp
  calc
    (degenerateDirections ell m).card ≤ (left ∪ right).card :=
      Finset.card_le_card hsubset
    _ ≤ left.card + right.card := Finset.card_union_le left right
    _ = 2 ^ m + 2 ^ ell := by rw [hleft, hright]

/-- A nonzero binary vector has a coordinate equal to one. -/
theorem exists_apply_eq_one_of_ne_zero {n : ℕ} {v : Fin n → F2} (hv : v ≠ 0) :
    ∃ i, v i = 1 := by
  have hentry : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    exact h i
  rcases hentry with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases Grassmann.f2_eq_zero_or_one (v i) with hzero | hone
  · exact False.elim (hi hzero)
  · exact hone

/-- Over `F2`, a nonzero outer product has a unique ordered pair of nonzero
factors.  This is the point at which the binary-field hypothesis is used in
the sampler comparison. -/
theorem vecMulVec_eq_vecMulVec_iff {ell m : ℕ}
    {a a' : Fin ell → F2} {b b' : Fin m → F2}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    Matrix.vecMulVec a b = Matrix.vecMulVec a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro houter
    rcases exists_apply_eq_one_of_ne_zero hb with ⟨j, hbj⟩
    have hb'j : b' j = 1 := by
      rcases Grassmann.f2_eq_zero_or_one (b' j) with hzero | hone
      · apply False.elim
        apply ha
        funext i
        have hij := congrFun (congrFun houter i) j
        simpa [Matrix.vecMulVec_apply, hbj, hzero] using hij
      · exact hone
    have haa' : a = a' := by
      funext i
      have hij := congrFun (congrFun houter i) j
      simpa [Matrix.vecMulVec_apply, hbj, hb'j] using hij
    rcases exists_apply_eq_one_of_ne_zero ha with ⟨i, hai⟩
    have hbb' : b = b' := by
      funext j'
      have hij := congrFun (congrFun houter i) j'
      rw [haa'] at hai hij
      simpa [Matrix.vecMulVec_apply, hai] using hij
    exact ⟨haa', hbb'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For a fixed matrix, nondegenerate binary rank-one directions give distinct
shortcode neighbours. -/
theorem step_injective_on_nonzero {ell m : ℕ} (M : Mat ell m) :
    Set.InjOn (fun d : Direction ell m => step M d.1 d.2)
      {d | d.1 ≠ 0 ∧ d.2 ≠ 0} := by
  intro d hd d' hd' heq
  unfold step at heq
  have houter : Matrix.vecMulVec d.1 d.2 = Matrix.vecMulVec d'.1 d'.2 := by
    exact add_left_cancel heq
  have h := (vecMulVec_eq_vecMulVec_iff hd.1 hd'.1 hd.2 hd'.2).mp houter
  exact Prod.ext h.1 h.2

/-- Directions for which one step from `M` remains in `S`. -/
def successfulDirections {ell m : ℕ} (S : Finset (Mat ell m)) (M : Mat ell m) :
    Finset (Direction ell m) :=
  Finset.univ.filter fun d => step M d.1 d.2 ∈ S

/-- Successful directions which are nondegenerate (loopless) rank-one moves. -/
def nondegenerateSuccessfulDirections {ell m : ℕ}
    (S : Finset (Mat ell m)) (M : Mat ell m) : Finset (Direction ell m) :=
  Finset.univ.filter fun d =>
    d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ step M d.1 d.2 ∈ S

/-- The nondegenerate successful directions inject into the loopless neighbours of
`M` which lie in `S`. -/
theorem card_nondegenerateSuccessfulDirections_le {ell m : ℕ}
    (S : Finset (Mat ell m)) (M : Mat ell m) :
    (nondegenerateSuccessfulDirections S M).card ≤
      (S.filter (MatrixAdjacent M)).card := by
  let f : Direction ell m → Mat ell m := fun d => step M d.1 d.2
  have himage :
      (nondegenerateSuccessfulDirections S M).image f ⊆
        S.filter (MatrixAdjacent M) := by
    intro N hN
    rcases Finset.mem_image.1 hN with ⟨d, hd, rfl⟩
    simp only [nondegenerateSuccessfulDirections, Finset.mem_filter,
      Finset.mem_univ, true_and] at hd
    refine Finset.mem_filter.2 ⟨hd.2.2, ?_⟩
    exact ⟨d.1, d.2, hd.1, hd.2.1, rfl⟩
  have hinj : Set.InjOn f (nondegenerateSuccessfulDirections S M) := by
    intro d hd d' hd' heq
    apply step_injective_on_nonzero M
    · have hnon := (Finset.mem_filter.1 hd).2
      exact ⟨hnon.1, hnon.2.1⟩
    · have hnon := (Finset.mem_filter.1 hd').2
      exact ⟨hnon.1, hnon.2.1⟩
    · exact heq
  rw [← (Finset.card_image_iff.mpr hinj)]
  exact Finset.card_le_card himage

/-- Successful shortcode directions are either a degenerate self-loop or a
loopless neighbour in `S`. -/
theorem card_successfulDirections_le {ell m : ℕ}
    (S : Finset (Mat ell m)) (M : Mat ell m) :
    (successfulDirections S M).card ≤
      (degenerateDirections ell m).card +
        (S.filter (MatrixAdjacent M)).card := by
  have hsubset :
      successfulDirections S M ⊆
        degenerateDirections ell m ∪ nondegenerateSuccessfulDirections S M := by
    intro d hd
    simp only [successfulDirections, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd
    by_cases ha : d.1 = 0
    · exact Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ha⟩)
    · by_cases hb : d.2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hb⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha, hb, hd⟩)
  calc
    (successfulDirections S M).card ≤
        (degenerateDirections ell m ∪
          nondegenerateSuccessfulDirections S M).card :=
      Finset.card_le_card hsubset
    _ ≤ (degenerateDirections ell m).card +
        (nondegenerateSuccessfulDirections S M).card :=
      Finset.card_union_le _ _
    _ ≤ (degenerateDirections ell m).card +
        (S.filter (MatrixAdjacent M)).card :=
      Nat.add_le_add_left (card_nondegenerateSuccessfulDirections_le S M) _

/-- The local shortcode retention is the normalized number of successful
directions. -/
theorem localRetention_eq_card {ell m : ℕ}
    (S : Finset (Mat ell m)) (M : Mat ell m) :
    Probability.avg (fun d : Direction ell m =>
      if step M d.1 d.2 ∈ S then (1 : ℝ) else 0) =
      ((successfulDirections S M).card : ℝ) /
        Fintype.card (Direction ell m) := by
  classical
  unfold Probability.avg successfulDirections
  rw [Finset.sum_boole]

/-- Internal shortcode retention written as an average of successful-direction
counts. -/
theorem internalRetention_eq_count {ell m : ℕ}
    (S : Finset (Mat ell m)) :
    internalRetention S =
      (∑ M ∈ S, ((successfulDirections S M).card : ℝ) /
        Fintype.card (Direction ell m)) / S.card := by
  classical
  unfold internalRetention finsetAvg
  apply congrArg (fun x : ℝ => x / S.card)
  apply Finset.sum_congr rfl
  intro M _
  exact localRetention_eq_card S M

/-- Internal retention is a probability and hence is at most one. -/
theorem internalRetention_le_one {ell m : ℕ}
    (S : Finset (Mat ell m)) : internalRetention S ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [internalRetention_eq_count]
    have hdir : (0 : ℝ) < Fintype.card (Direction ell m) := by
      exact_mod_cast Fintype.card_pos
    have hcardS : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr hS
    apply (div_le_iff₀ hcardS).mpr
    have hsum :
        (∑ M ∈ S, ((successfulDirections S M).card : ℝ) /
            Fintype.card (Direction ell m)) ≤
          ∑ _M ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro M _
      apply div_le_one_of_le₀
      · exact_mod_cast Finset.card_le_univ (successfulDirections S M)
      · exact hdir.le
    simpa using hsum
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [internalRetention, finsetAvg]

/-- The counting bound behind BKS Lemma 3.5: for a nonempty set `S` of matrices, shortcode
retention is at most the degenerate-loop rate plus the normalized loopless internal matrix-edge
count. -/
theorem internalRetention_le_degenerate_add_inside {ell m : ℕ}
    (S : Finset (Mat ell m)) (hS : S.Nonempty) :
    internalRetention S ≤
      ((degenerateDirections ell m).card : ℝ) /
          Fintype.card (Direction ell m) +
        (matrixInsideCount S : ℝ) /
          ((Fintype.card (Direction ell m) : ℝ) * S.card) := by
  rw [internalRetention_eq_count]
  have hdir : (0 : ℝ) < Fintype.card (Direction ell m) := by
    exact_mod_cast Fintype.card_pos
  have hcardS : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.2 hS
  have hsum :
      (∑ M ∈ S, ((successfulDirections S M).card : ℝ) /
          Fintype.card (Direction ell m)) ≤
        ∑ M ∈ S, (((degenerateDirections ell m).card : ℝ) +
            ((S.filter (MatrixAdjacent M)).card : ℝ)) /
          Fintype.card (Direction ell m) := by
    apply Finset.sum_le_sum
    intro M _
    apply div_le_div_of_nonneg_right _ hdir.le
    exact_mod_cast card_successfulDirections_le S M
  calc
    (∑ M ∈ S, ((successfulDirections S M).card : ℝ) /
        Fintype.card (Direction ell m)) / S.card ≤
      (∑ M ∈ S, (((degenerateDirections ell m).card : ℝ) +
          ((S.filter (MatrixAdjacent M)).card : ℝ)) /
        Fintype.card (Direction ell m)) / S.card :=
      div_le_div_of_nonneg_right hsum hcardS.le
    _ = ((degenerateDirections ell m).card : ℝ) /
          Fintype.card (Direction ell m) +
        (matrixInsideCount S : ℝ) /
          ((Fintype.card (Direction ell m) : ℝ) * S.card) := by
      simp_rw [add_div]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_div]
      unfold matrixInsideCount
      push_cast
      field_simp [ne_of_gt hdir, ne_of_gt hcardS]

/-- The degree of the loopless binary rank-one matrix graph. -/
def matrixDegree (ell m : ℕ) : ℕ :=
  (2 ^ ell - 1) * (2 ^ m - 1)

theorem card_direction (ell m : ℕ) :
    Fintype.card (Direction ell m) = 2 ^ (ell + m) := by
  simp [Direction, pow_add]

/-- The Grassmann graph has twice the degree of the binary rank-one matrix
graph.  The factor two is the two affine complements of a fixed graph-chart
hyperplane. -/
theorem grDegree_eq_two_mul_matrixDegree (ell m : ℕ) :
    grDegree ell m = 2 * matrixDegree ell m := by
  have hfactor : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by
    have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ]
    omega
  rw [grDegree, matrixDegree, hfactor]
  ring

theorem matrixDegree_le_cardDirection (ell m : ℕ) :
    matrixDegree ell m ≤ Fintype.card (Direction ell m) := by
  rw [card_direction, matrixDegree, pow_add]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

/-- The normalized loopless matrix inside-edge count is bounded by twice the
inside mass of the graph-chart image. -/
theorem matrixInsideOverDirection_le_two_grInsideMass
    {ell m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (S : Finset (Mat ell m)) (hS : S.Nonempty) :
    (matrixInsideCount S : ℝ) /
        ((Fintype.card (Direction ell m) : ℝ) * S.card) ≤
      2 * grInsideMass m (chartImage S) := by
  rw [grInsideMass, grInsideCount_chartImage hell, card_chartImage,
    grDegree_eq_two_mul_matrixDegree]
  have hmat : 0 < matrixDegree ell m := by
    unfold matrixDegree
    apply Nat.mul_pos
    · exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    · exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hcardS : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.2 hS
  have hmatReal : (0 : ℝ) < matrixDegree ell m := by
    exact_mod_cast hmat
  have hden :
      (matrixDegree ell m : ℝ) * S.card ≤
        (Fintype.card (Direction ell m) : ℝ) * S.card := by
    gcongr
    exact_mod_cast matrixDegree_le_cardDirection ell m
  calc
    (matrixInsideCount S : ℝ) /
        ((Fintype.card (Direction ell m) : ℝ) * S.card) ≤
      (matrixInsideCount S : ℝ) / ((matrixDegree ell m : ℝ) * S.card) := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hden
    _ = 2 * ((matrixInsideCount S : ℝ) /
        (((2 * matrixDegree ell m : ℕ) : ℝ) * S.card)) := by
      push_cast
      field_simp [ne_of_gt hmatReal, ne_of_gt hcardS]

/-- The probability that the shortcode sampler chooses a degenerate direction. -/
def shortcodeDegenerateRate (ell m : ℕ) : ℝ :=
  ((degenerateDirections ell m).card : ℝ) /
    Fintype.card (Direction ell m)

/-- The degenerate sampler mass is at most `2⁻ell + 2⁻m`, written without
integer exponents. -/
theorem shortcodeDegenerateRate_le (ell m : ℕ) :
    shortcodeDegenerateRate ell m ≤
      1 / (2 : ℝ) ^ ell + 1 / (2 : ℝ) ^ m := by
  unfold shortcodeDegenerateRate
  rw [card_direction]
  have hcount : ((degenerateDirections ell m).card : ℝ) ≤
      ((2 ^ m + 2 ^ ell : ℕ) : ℝ) := by
    exact_mod_cast card_degenerateDirections_le ell m
  calc
    ((degenerateDirections ell m).card : ℝ) / (2 ^ (ell + m) : ℕ) ≤
        ((2 ^ m + 2 ^ ell : ℕ) : ℝ) / (2 ^ (ell + m) : ℕ) := by
      apply div_le_div_of_nonneg_right hcount
      positivity
    _ = 1 / (2 : ℝ) ^ ell + 1 / (2 : ℝ) ^ m := by
      push_cast
      rw [pow_add]
      field_simp

/-- **BKS Lemma 3.5.**  For `ell, m > 0` and a nonempty set `S` of matrices, the shortcode
retention of `S` is at most the degenerate-direction rate plus twice the Grassmann inside mass of
the graph-chart image of `S`. -/
theorem internalRetention_le_degenerateRate_add_two_grInsideMass
    {ell m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    (S : Finset (Mat ell m)) (hS : S.Nonempty) :
    internalRetention S ≤
      shortcodeDegenerateRate ell m + 2 * grInsideMass m (chartImage S) := by
  have hcount := internalRetention_le_degenerate_add_inside S hS
  have hinside := matrixInsideOverDirection_le_two_grInsideMass hell hm S hS
  unfold shortcodeDegenerateRate
  linarith

/-- If `S` has shortcode retention at least `η` and the degenerate-direction rate is at most
`η / 2`, then the graph-chart image of `S` has Grassmann expansion at most `1 - η / 4`. -/
theorem grExpansion_chartImage_le_of_internalRetention
    {ell m : ℕ} (hell : 0 < ell) (hm : 0 < m)
    {η : ℝ} (S : Finset (Mat ell m)) (hS : S.Nonempty)
    (hret : η ≤ internalRetention S)
    (hdeg : shortcodeDegenerateRate ell m ≤ η / 2) :
    grExpansion m (chartImage S) ≤ 1 - η / 4 := by
  have hpreserve :=
    internalRetention_le_degenerateRate_add_two_grInsideMass hell hm S hS
  unfold grExpansion
  linarith

end UniqueGames.BKS
