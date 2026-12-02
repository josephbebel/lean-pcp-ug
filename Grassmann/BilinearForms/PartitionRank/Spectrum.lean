import Grassmann.BilinearForms.Tensor.RankTwoSupport

/-!
# The `9/16` partition-rank spectral threshold

The eigenvalue of the binary rank-one tensor walk at a frequency `A` is
`rankOneTensorWalkBias A`, which equals the average over middle vectors `b` of `2^{-rank(A·b)}`
(`rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV`), where
`A·b = tensorContractV b A` is the middle-coordinate slice. This file proves that every
frequency not of partition rank at most one has eigenvalue at most `9/16`
(`rankOneTensorWalkBias_le_nine_sixteenths_of_not_partitionRankAtMostOne`), and that the bound
is attained by the `2 × 2 × 2` diagonal tensor.

The proof shows that a tensor all of whose slices have rank at most one factors across one of
the three coordinate cuts. Otherwise the slice space has dimension at least two, so zero
slices have density at most `1/4` while slices of rank at least two have density at least
`1/4`, which gives `1/2 + (1/2)·(1/4) - (1/4)·(1/4) = 9/16`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A binary three-tensor has partition rank at most one if it factors across
at least one of its three coordinate cuts. -/
def IsPartitionRankAtMostOne {p r q : ℕ} (A : TensorSpace p r q) : Prop :=
  (∃ x : Fin p → F2, ∃ S : MatrixSpace r q, A = tensorOfU x S) ∨
  (∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S) ∨
  (∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S)

/-- A common nonzero left factor for every middle-coordinate slice gives an
exact factorization across the first tensor coordinate. -/
theorem exists_tensorOfU_eq_of_forall_contractV_common_left
    {p r q : ℕ} (A : TensorSpace p r q) (u : NonzeroVector p)
    (hcommon : ∀ b : Fin r → F2, ∃ y : Fin q → F2,
      tensorContractV b A = outerProduct u.1 y) :
    ∃ S : MatrixSpace r q, A = tensorOfU u.1 S := by
  obtain ⟨i₀, hui₀⟩ := exists_apply_eq_one_of_ne_zero u.2
  let S : MatrixSpace r q := fun j k => A i₀ j k
  refine ⟨S, ?_⟩
  ext i j k
  obtain ⟨y, hy⟩ := hcommon (Pi.single j 1)
  have hi : A i j k = u.1 i * y k := by
    have hentry := congrFun (congrFun hy i) k
    simpa [tensorContractV, Pi.single_apply, outerProduct] using hentry
  have hi₀ : A i₀ j k = y k := by
    have hentry := congrFun (congrFun hy i₀) k
    simpa [tensorContractV, Pi.single_apply, outerProduct, hui₀] using hentry
  change A i j k = u.1 i * A i₀ j k
  rw [hi, hi₀]

/-- A common nonzero right factor for every middle-coordinate slice gives an
exact factorization across the third tensor coordinate. -/
theorem exists_tensorOfW_eq_of_forall_contractV_common_right
    {p r q : ℕ} (A : TensorSpace p r q) (v : NonzeroVector q)
    (hcommon : ∀ b : Fin r → F2, ∃ x : Fin p → F2,
      tensorContractV b A = outerProduct x v.1) :
    ∃ S : MatrixSpace p r, A = tensorOfW v.1 S := by
  obtain ⟨k₀, hvk₀⟩ := exists_apply_eq_one_of_ne_zero v.2
  let S : MatrixSpace p r := fun i j => A i j k₀
  refine ⟨S, ?_⟩
  ext i j k
  obtain ⟨x, hx⟩ := hcommon (Pi.single j 1)
  have hk : A i j k = x i * v.1 k := by
    have hentry := congrFun (congrFun hx i) k
    simpa [tensorContractV, Pi.single_apply, outerProduct] using hentry
  have hk₀ : A i j k₀ = x i := by
    have hentry := congrFun (congrFun hx i) k₀
    simpa [tensorContractV, Pi.single_apply, outerProduct, hvk₀] using hentry
  change A i j k = v.1 k * A i j k₀
  rw [hk, hk₀]
  ring

/-- If every middle-coordinate slice has rank at most one, then the tensor
factors across one of its three coordinate cuts. -/
theorem isPartitionRankAtMostOne_of_forall_contractV_rank_le_one
    {p r q : ℕ} (A : TensorSpace p r q)
    (hrank : ∀ b : Fin r → F2, (tensorContractV b A).rank ≤ 1) :
    IsPartitionRankAtMostOne A := by
  by_cases hA : A = 0
  · left
    refine ⟨0, 0, ?_⟩
    rw [hA]
    ext i j k
    simp [tensorOfU]
  · let S := LinearMap.range (tensorContractVLinearMap A)
    have hS : S ≠ ⊥ := by
      intro hbot
      apply hA
      ext i j k
      let b : Fin r → F2 := Pi.single j 1
      have hmem : tensorContractVLinearMap A b ∈ S := ⟨b, rfl⟩
      rw [hbot] at hmem
      have hentry := congrFun (congrFun hmem i) k
      simpa [b, tensorContractV, Pi.single_apply] using hentry
    have hrankS : ∀ M ∈ S, M.rank ≤ 1 := by
      rintro M ⟨b, rfl⟩
      exact hrank b
    rcases exists_common_factor_of_forall_rank_le_one S hS hrankS with
      ⟨u, hu⟩ | ⟨v, hv⟩
    · obtain ⟨T, hT⟩ :=
        exists_tensorOfU_eq_of_forall_contractV_common_left A u (fun b =>
          hu (tensorContractV b A) ⟨b, rfl⟩)
      exact Or.inl ⟨u.1, T, hT⟩
    · obtain ⟨T, hT⟩ :=
        exists_tensorOfW_eq_of_forall_contractV_common_right A v (fun b =>
          hv (tensorContractV b A) ⟨b, rfl⟩)
      exact Or.inr (Or.inr ⟨v.1, T, hT⟩)

/-- A tensor which does not have partition rank at most one has at least one
middle-coordinate slice of rank at least two. -/
theorem exists_contractV_rank_ge_two_of_not_partitionRankAtMostOne
    {p r q : ℕ} (A : TensorSpace p r q)
    (hnot : ¬IsPartitionRankAtMostOne A) :
    ∃ b : Fin r → F2, 2 ≤ (tensorContractV b A).rank := by
  by_contra h
  push Not at h
  apply hnot
  apply isPartitionRankAtMostOne_of_forall_contractV_rank_le_one A
  intro b
  exact Nat.le_of_lt_succ (h b)

/-- Excluding partition rank at most one forces the middle-slice space to have
dimension at least two. -/
theorem two_le_tensorContractV_range_finrank_of_not_partitionRankAtMostOne
    {p r q : ℕ} (A : TensorSpace p r q)
    (hnot : ¬IsPartitionRankAtMostOne A) :
    2 ≤ Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A)) := by
  have hA : A ≠ 0 := by
    intro hzero
    apply hnot
    left
    refine ⟨0, 0, ?_⟩
    rw [hzero]
    ext i j k
    simp [tensorOfU]
  by_contra hdim
  have hdimLe : Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A)) ≤ 1 := by
    omega
  have hdimNe : Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A)) ≠ 0 := by
    intro hzero
    have hrange : LinearMap.range (tensorContractVLinearMap A) = ⊥ :=
      Submodule.finrank_eq_zero.mp hzero
    apply hA
    ext i j k
    let b : Fin r → F2 := Pi.single j 1
    have hmem : tensorContractVLinearMap A b ∈
        LinearMap.range (tensorContractVLinearMap A) := ⟨b, rfl⟩
    rw [hrange] at hmem
    have hentry := congrFun (congrFun hmem i) k
    simpa [b, tensorContractV, Pi.single_apply] using hentry
  have hdimOne : Module.finrank F2
      (LinearMap.range (tensorContractVLinearMap A)) = 1 := by
    omega
  obtain ⟨v, M, hM, hAM⟩ :=
    exists_tensorOfV_eq_of_sliceFinrank_eq_one A hA hdimOne
  apply hnot
  exact Or.inr (Or.inl ⟨v.1, M, hAM⟩)

/-- Under the same exclusion, zero middle-coordinate slices have density at
most one quarter. -/
theorem avg_tensorContractV_zero_indicator_le_quarter_of_not_partitionRankAtMostOne
    {p r q : ℕ} (A : TensorSpace p r q)
    (hnot : ¬IsPartitionRankAtMostOne A) :
    Probability.avg (fun b : Fin r → F2 =>
      if tensorContractV b A = 0 then (1 : ℝ) else 0) ≤ 1 / 4 := by
  have hdim :=
    two_le_tensorContractV_range_finrank_of_not_partitionRankAtMostOne A hnot
  rw [avg_tensorContractV_zero_indicator]
  have hpow : (4 : ℝ) ≤
      (2 : ℝ) ^ Module.finrank F2
        (LinearMap.range (tensorContractVLinearMap A)) := by
    calc
      (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ Module.finrank F2
          (LinearMap.range (tensorContractVLinearMap A)) :=
        pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hdim
  calc
    ((2 : ℝ) ^ Module.finrank F2
        (LinearMap.range (tensorContractVLinearMap A)))⁻¹ ≤ (4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hpow
    _ = 1 / 4 := by norm_num

/-- Every binary tensor frequency that does not have partition rank at most one has rank-one
tensor-walk eigenvalue at most `9/16`. -/
theorem rankOneTensorWalkBias_le_nine_sixteenths_of_not_partitionRankAtMostOne
    {p r q : ℕ} (A : TensorSpace p r q)
    (hnot : ¬IsPartitionRankAtMostOne A) :
    rankOneTensorWalkBias A ≤ 9 / 16 := by
  have hzero :=
    avg_tensorContractV_zero_indicator_le_quarter_of_not_partitionRankAtMostOne
      A hnot
  have hrankTwo := quarter_le_avg_tensorContractV_rank_ge_two_indicator A
    (exists_contractV_rank_ge_two_of_not_partitionRankAtMostOne A hnot)
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  calc
    Probability.avg (fun b : Fin r → F2 =>
        ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹) ≤
      Probability.avg (fun b : Fin r → F2 =>
        1 / 2 + 1 / 2 *
          (if tensorContractV b A = 0 then (1 : ℝ) else 0) -
        1 / 4 *
          (if 2 ≤ (tensorContractV b A).rank then (1 : ℝ) else 0)) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hslice : tensorContractV b A = 0
      · simp [hslice]
        norm_num
      · have hrankNe : (tensorContractV b A).rank ≠ 0 := by
          intro hrankZero
          exact hslice (matrix_eq_zero_of_rank_eq_zero _ hrankZero)
        by_cases hrankHigh : 2 ≤ (tensorContractV b A).rank
        · rw [ite_eq_right hslice, ite_eq_left hrankHigh]
          have hpow : (4 : ℝ) ≤
              (2 : ℝ) ^ (tensorContractV b A).rank := by
            calc
              (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ (tensorContractV b A).rank :=
                pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hrankHigh
          have hinv : ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ ≤ 1 / 4 := by
            calc
              ((2 : ℝ) ^ (tensorContractV b A).rank)⁻¹ ≤ (4 : ℝ)⁻¹ :=
                inv_anti₀ (by norm_num) hpow
              _ = 1 / 4 := by norm_num
          norm_num
          exact hinv
        · have hrankOne : (tensorContractV b A).rank = 1 := by omega
          rw [ite_eq_right hslice, ite_eq_right hrankHigh, hrankOne]
          norm_num
    _ = 1 / 2 + 1 / 2 *
          Probability.avg (fun b : Fin r → F2 =>
            if tensorContractV b A = 0 then (1 : ℝ) else 0) -
        1 / 4 * Probability.avg (fun b : Fin r → F2 =>
          if 2 ≤ (tensorContractV b A).rank then (1 : ℝ) else 0) := by
      rw [Probability.avg_sub, Probability.avg_add, Probability.avg_const,
        Probability.avg_mul_left, Probability.avg_mul_left]
    _ ≤ 9 / 16 := by
      nlinarith

/-- The diagonal tensor in `F₂^{2×2×2}`, which attains the bound `9/16` of
`rankOneTensorWalkBias_le_nine_sixteenths_of_not_partitionRankAtMostOne`. -/
def binaryDiagonalTensorTwo : TensorSpace 2 2 2 :=
  fun i j k => if i = j ∧ j = k then 1 else 0

/-- The rank of a middle slice of the two-coordinate diagonal tensor is the
number of its nonzero diagonal entries. -/
theorem rank_tensorContractV_binaryDiagonalTensorTwo (b : Fin 2 → F2) :
    (tensorContractV b binaryDiagonalTensorTwo).rank =
      (if b 0 = 0 then 0 else 1) + (if b 1 = 0 then 0 else 1) := by
  have hmatrix : tensorContractV b binaryDiagonalTensorTwo = Matrix.diagonal b := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [tensorContractV, binaryDiagonalTensorTwo, Fin.sum_univ_two,
        Matrix.diagonal]
  rw [hmatrix, Matrix.rank_diagonal]
  let s := b 0
  let t := b 1
  have hb : b = ![s, t] := by
    funext j
    fin_cases j <;> rfl
  rw [hb]
  rcases f2_eq_zero_or_one s with hs | hs <;>
    rcases f2_eq_zero_or_one t with ht | ht <;>
      simp [hs, ht] <;> native_decide

/-- The one-coordinate inverse-rank weight has binary average `3/4`. -/
theorem avg_binaryRankWeight_eq_three_quarters :
    Probability.avg (fun s : F2 => if s = 0 then (1 : ℝ) else 1 / 2) = 3 / 4 := by
  let identity : F2 →ₗ[F2] F2 := LinearMap.id
  have hidentity : identity ≠ 0 := by
    intro hzero
    have hone := LinearMap.congr_fun hzero 1
    simp [identity] at hone
  have hsign : Probability.avg (fun s : F2 => Grassmann.f2Sign s) = 0 := by
    have h := Grassmann.avg_f2Sign_linearMap_eq_zero_of_ne_zero
      (φ := identity) hidentity
    simpa [identity] using h
  rw [show (fun s : F2 => if s = 0 then (1 : ℝ) else 1 / 2) =
      fun s => 3 / 4 + 1 / 4 * Grassmann.f2Sign s by
    funext s
    rcases f2_eq_zero_or_one s with rfl | rfl
    · norm_num [Grassmann.f2Sign_zero]
    · norm_num [Grassmann.f2Sign_one]]
  rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left, hsign]
  norm_num

/-- The two-coordinate diagonal tensor has exact tensor-walk bias `9/16`. -/
theorem rankOneTensorWalkBias_binaryDiagonalTensorTwo_eq_nine_sixteenths :
    rankOneTensorWalkBias binaryDiagonalTensorTwo = 9 / 16 := by
  let weight : F2 → ℝ := fun s => if s = 0 then 1 else 1 / 2
  have hweight : Probability.avg weight = 3 / 4 :=
    avg_binaryRankWeight_eq_three_quarters
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  rw [show (fun b : Fin 2 → F2 =>
      ((2 : ℝ) ^ (tensorContractV b binaryDiagonalTensorTwo).rank)⁻¹) =
      fun b => weight (b 0) * weight (b 1) by
    funext b
    rw [rank_tensorContractV_binaryDiagonalTensorTwo]
    rcases f2_eq_zero_or_one (b 0) with hs | hs <;>
      rcases f2_eq_zero_or_one (b 1) with ht | ht <;>
        norm_num [weight, hs, ht]]
  calc
    Probability.avg (fun b : Fin 2 → F2 => weight (b 0) * weight (b 1)) =
        Probability.avg (fun pair : F2 × F2 => weight pair.1 * weight pair.2) := by
      exact Probability.avg_equiv (finTwoArrowEquiv F2)
        (fun pair : F2 × F2 => weight pair.1 * weight pair.2)
    _ = Probability.avg (fun s : F2 =>
        Probability.avg (fun t : F2 => weight s * weight t)) :=
      Probability.avg_prod_eq_avg_avg (fun s t => weight s * weight t)
    _ = Probability.avg (fun s : F2 => weight s * Probability.avg weight) := by
      apply Probability.avg_eq_of_const
      intro s
      rw [Probability.avg_mul_left]
    _ = Probability.avg weight * Probability.avg weight := by
      rw [show (fun s : F2 => weight s * Probability.avg weight) =
          fun s => Probability.avg weight * weight s by
        funext s
        ring]
      rw [Probability.avg_mul_left]
    _ = 9 / 16 := by
      rw [hweight]
      norm_num

/-- The diagonal tensor `binaryDiagonalTensorTwo` does not have partition rank at most one. -/
theorem not_isPartitionRankAtMostOne_binaryDiagonalTensorTwo :
    ¬IsPartitionRankAtMostOne binaryDiagonalTensorTwo := by
  rintro (⟨x, S, hfactor⟩ | ⟨y, S, hfactor⟩ | ⟨z, S, hfactor⟩)
  · have h000 := congrFun (congrFun (congrFun hfactor 0) 0) 0
    have h111 := congrFun (congrFun (congrFun hfactor 1) 1) 1
    have h011 := congrFun (congrFun (congrFun hfactor 0) 1) 1
    have hx0 : x 0 = 1 := by
      rcases f2_eq_zero_or_one (x 0) with hx | hx
      · simp [binaryDiagonalTensorTwo, tensorOfU, hx] at h000
      · exact hx
    have hS11 : S 1 1 = 1 := by
      rcases f2_eq_zero_or_one (S 1 1) with hS | hS
      · simp [binaryDiagonalTensorTwo, tensorOfU, hS] at h111
      · exact hS
    simp [binaryDiagonalTensorTwo, tensorOfU, hx0, hS11] at h011
  · have h000 := congrFun (congrFun (congrFun hfactor 0) 0) 0
    have h111 := congrFun (congrFun (congrFun hfactor 1) 1) 1
    have h101 := congrFun (congrFun (congrFun hfactor 1) 0) 1
    have hy0 : y 0 = 1 := by
      rcases f2_eq_zero_or_one (y 0) with hy | hy
      · simp [binaryDiagonalTensorTwo, tensorOfV, hy] at h000
      · exact hy
    have hS11 : S 1 1 = 1 := by
      rcases f2_eq_zero_or_one (S 1 1) with hS | hS
      · simp [binaryDiagonalTensorTwo, tensorOfV, hS] at h111
      · exact hS
    simp [binaryDiagonalTensorTwo, tensorOfV, hy0, hS11] at h101
  · have h000 := congrFun (congrFun (congrFun hfactor 0) 0) 0
    have h111 := congrFun (congrFun (congrFun hfactor 1) 1) 1
    have h110 := congrFun (congrFun (congrFun hfactor 1) 1) 0
    have hz0 : z 0 = 1 := by
      rcases f2_eq_zero_or_one (z 0) with hz | hz
      · simp [binaryDiagonalTensorTwo, tensorOfW, hz] at h000
      · exact hz
    have hS11 : S 1 1 = 1 := by
      rcases f2_eq_zero_or_one (S 1 1) with hS | hS
      · simp [binaryDiagonalTensorTwo, tensorOfW, hS] at h111
      · exact hS
    simp [binaryDiagonalTensorTwo, tensorOfW, hz0, hS11] at h110

end
end Grassmann.BilinearForms
