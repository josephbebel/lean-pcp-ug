import Grassmann.BilinearForms.PartitionRank.PacketKernel
import Grassmann.BilinearForms.PartitionRank.Spectrum

/-!
# Partition-rank-two tensor bias

This file proves the rank-two case of "analytic rank is at most partition rank" over `F2`: a
tensor of partition rank at most two has rank-one tensor-walk bias at least `1/4`
(`rankOneTensorWalkBias_ge_quarter_of_partitionRankAtMostTwo`). Combined with the
affine-packet bound `commonKernelDensity_ge_of_denseBiasQuarter`, this gives
`commonKernelDensity_ge_of_densePartitionRankTwo`: if an `α`-fraction of an affine packet has
partition rank at most two, the span of the packet vanishes on an `α/4` fraction of pure
tensors.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The density of the kernel of a linear map between finite binary vector
spaces is the inverse power of two determined by the dimension of its image. -/
theorem avg_linearMap_kernel_indicator_eq_invPow
    {V W : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    [AddCommGroup W] [Module F2 W] [DecidableEq W] (L : V →ₗ[F2] W) :
    Probability.avg (fun x : V => if L x = 0 then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ Module.finrank F2 (LinearMap.range L))⁻¹ := by
  classical
  rw [Probability.avg_dite_indicator]
  rw [← Fintype.card_subtype (fun x : V => L x = 0)]
  let e : {x : V // L x = 0} ≃ LinearMap.ker L := {
    toFun x := ⟨x.1, LinearMap.mem_ker.mpr x.2⟩
    invFun x := ⟨x.1, LinearMap.mem_ker.mp x.2⟩
    left_inv x := by rfl
    right_inv x := by rfl }
  rw [Fintype.card_congr e]
  change (Fintype.card (LinearMap.ker L) : ℝ) / Fintype.card V =
    ((2 : ℝ) ^ Module.finrank F2 (LinearMap.range L))⁻¹
  have hkernel : Fintype.card (LinearMap.ker L) =
      2 ^ Module.finrank F2 (LinearMap.ker L) := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    norm_num
  have hdomain : Fintype.card V = 2 ^ Module.finrank F2 V := by
    rw [Module.card_eq_pow_finrank (K := F2)]
    norm_num
  have hdimension :
      Module.finrank F2 (LinearMap.range L) +
          Module.finrank F2 (LinearMap.ker L) = Module.finrank F2 V :=
    L.finrank_range_add_finrank_ker
  have hpow :
      (2 : ℝ) ^ Module.finrank F2 (LinearMap.range L) *
          (2 : ℝ) ^ Module.finrank F2 (LinearMap.ker L) =
        (2 : ℝ) ^ Module.finrank F2 V := by
    rw [← pow_add, hdimension]
  rw [hkernel, hdomain]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hpow]
  field_simp

/-- The dot product with one binary vector, as a linear functional of its
other argument. -/
def tensorFactorFunctional {r : ℕ} (y : Fin r → F2) :
    (Fin r → F2) →ₗ[F2] F2 where
  toFun b := dotProduct b y
  map_add' b d := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' s b := by
    simp [dotProduct, Finset.mul_sum, mul_assoc]

@[simp] theorem tensorFactorFunctional_apply {r : ℕ}
    (y b : Fin r → F2) :
    tensorFactorFunctional y b = dotProduct b y := by
  rfl

/-- A single binary linear constraint holds on at least half of its domain. -/
theorem half_le_avg_tensorFactorKernel_indicator {r : ℕ}
    (y : Fin r → F2) :
    1 / 2 ≤ Probability.avg (fun b : Fin r → F2 =>
      if dotProduct b y = 0 then (1 : ℝ) else 0) := by
  rw [show (fun b : Fin r → F2 =>
      if dotProduct b y = 0 then (1 : ℝ) else 0) =
    fun b => if tensorFactorFunctional y b = 0 then (1 : ℝ) else 0 by rfl]
  rw [avg_linearMap_kernel_indicator_eq_invPow]
  have hdim : Module.finrank F2
      (LinearMap.range (tensorFactorFunctional y)) ≤ 1 := by
    calc
      Module.finrank F2 (LinearMap.range (tensorFactorFunctional y)) ≤
          Module.finrank F2 F2 := (LinearMap.range _).finrank_le
      _ = 1 := by simp
  interval_cases Module.finrank F2
    (LinearMap.range (tensorFactorFunctional y)) <;> norm_num

/-- The pair of dot products with two binary vectors. -/
def tensorFactorPairFunctional {r : ℕ} (y z : Fin r → F2) :
    (Fin r → F2) →ₗ[F2] F2 × F2 :=
  LinearMap.prod (tensorFactorFunctional y) (tensorFactorFunctional z)

@[simp] theorem tensorFactorPairFunctional_apply {r : ℕ}
    (y z b : Fin r → F2) :
    tensorFactorPairFunctional y z b = (dotProduct b y, dotProduct b z) := by
  rfl

/-- Two binary linear constraints hold simultaneously on at least one quarter
of their common domain. -/
theorem quarter_le_avg_tensorFactorPairKernel_indicator {r : ℕ}
    (y z : Fin r → F2) :
    1 / 4 ≤ Probability.avg (fun b : Fin r → F2 =>
      if dotProduct b y = 0 ∧ dotProduct b z = 0 then (1 : ℝ) else 0) := by
  rw [show (fun b : Fin r → F2 =>
      if dotProduct b y = 0 ∧ dotProduct b z = 0 then (1 : ℝ) else 0) =
    fun b => if tensorFactorPairFunctional y z b = 0 then (1 : ℝ) else 0 by
      funext b
      simp]
  rw [avg_linearMap_kernel_indicator_eq_invPow]
  have hdim : Module.finrank F2
      (LinearMap.range (tensorFactorPairFunctional y z)) ≤ 2 := by
    calc
      Module.finrank F2 (LinearMap.range (tensorFactorPairFunctional y z)) ≤
          Module.finrank F2 (F2 × F2) := (LinearMap.range _).finrank_le
      _ = 2 := by simp [Module.finrank_prod]
  interval_cases Module.finrank F2
    (LinearMap.range (tensorFactorPairFunctional y z)) <;> norm_num

/-- Matrix rank is subadditive over the binary field. -/
theorem matrixRank_add_le {p q : ℕ} (A B : MatrixSpace p q) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin A,
    ← Matrix.finrank_range_mulVecLin B, Matrix.mulVecLin_add]
  have hrange :
      LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
        LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [LinearMap.add_apply]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (LinearMap.mem_range_self A.mulVecLin x))
      (Submodule.mem_sup_right (LinearMap.mem_range_self B.mulVecLin x))
  exact (Submodule.finrank_mono hrange).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- A middle-coordinate contraction of a tensor factoring across the first cut
is an outer product. -/
theorem tensorContractV_tensorOfU {p r q : ℕ}
    (b : Fin r → F2) (x : Fin p → F2) (S : MatrixSpace r q) :
    tensorContractV b (tensorOfU x S) =
      outerProduct x (rowReadout b S) := by
  ext i k
  simp only [tensorContractV, tensorOfU, outerProduct, rowReadout_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A middle-coordinate contraction of a tensor factoring across the third cut
is an outer product. -/
theorem tensorContractV_tensorOfW {p r q : ℕ}
    (b : Fin r → F2) (z : Fin q → F2) (S : MatrixSpace p r) :
    tensorContractV b (tensorOfW z S) =
      outerProduct (columnReadout S b) z := by
  ext i k
  simp only [tensorContractV, tensorOfW, outerProduct, columnReadout_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A partition-rank-one tensor either has every middle-coordinate slice
`tensorContractV b A` of rank at most one, or factors through the middle coordinate as
`tensorOfV y S`. -/
theorem partitionRankOne_contractV_rankOne_or_factorsV {p r q : ℕ}
    (A : TensorSpace p r q) (hA : IsPartitionRankAtMostOne A) :
    (∀ b : Fin r → F2, (tensorContractV b A).rank ≤ 1) ∨
      ∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S := by
  rcases hA with ⟨x, S, rfl⟩ | ⟨y, S, rfl⟩ | ⟨z, S, rfl⟩
  · left
    intro b
    rw [tensorContractV_tensorOfU]
    exact rank_outerProduct_le_one _ _
  · right
    exact ⟨y, S, rfl⟩
  · left
    intro b
    rw [tensorContractV_tensorOfW]
    exact rank_outerProduct_le_one _ _

/-- A tensor has partition rank at most two when it is a sum of two tensors
of partition rank at most one. -/
def IsPartitionRankAtMostTwo {p r q : ℕ} (A : TensorSpace p r q) : Prop :=
  ∃ A1 A2 : TensorSpace p r q,
    IsPartitionRankAtMostOne A1 ∧ IsPartitionRankAtMostOne A2 ∧ A = A1 + A2

/-- A matrix of rank at most one contributes inverse-rank weight at least
`1/2`. -/
theorem half_le_invPow_matrixRank_of_rank_le_one {p q : ℕ}
    (M : MatrixSpace p q) (hrank : M.rank ≤ 1) :
    1 / 2 ≤ ((2 : ℝ) ^ M.rank)⁻¹ := by
  interval_cases M.rank <;> norm_num

/-- A matrix of rank at most two contributes inverse-rank weight at least
`1/4`. -/
theorem quarter_le_invPow_matrixRank_of_rank_le_two {p q : ℕ}
    (M : MatrixSpace p q) (hrank : M.rank ≤ 2) :
    1 / 4 ≤ ((2 : ℝ) ^ M.rank)⁻¹ := by
  interval_cases M.rank <;> norm_num

/-- If every middle-coordinate slice has rank at most two, tensor-walk bias is
at least one quarter. -/
theorem rankOneTensorWalkBias_ge_quarter_of_contractV_rank_le_two
    {p r q : ℕ} (A : TensorSpace p r q)
    (hrank : ∀ b : Fin r → F2, (tensorContractV b A).rank ≤ 2) :
    1 / 4 ≤ rankOneTensorWalkBias A := by
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  rw [← Probability.avg_const (α := Fin r → F2) (1 / 4)]
  apply Probability.avg_le_avg
  intro b
  exact quarter_le_invPow_matrixRank_of_rank_le_two _ (hrank b)

/-- If one summand has rank-one middle slices and the other factors through
the middle coordinate, the latter vanishes on a half-density kernel and the
sum has bias at least one quarter. -/
theorem rankOneTensorWalkBias_transverse_add_tensorOfV_ge_quarter
    {p r q : ℕ} (A : TensorSpace p r q)
    (hrank : ∀ b : Fin r → F2, (tensorContractV b A).rank ≤ 1)
    (y : Fin r → F2) (S : MatrixSpace p q) :
    1 / 4 ≤ rankOneTensorWalkBias (A + tensorOfV y S) := by
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  calc
    (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) := by norm_num
    _ ≤ (1 / 2 : ℝ) * Probability.avg (fun b : Fin r → F2 =>
        if dotProduct b y = 0 then (1 : ℝ) else 0) := by
      exact mul_le_mul_of_nonneg_left
        (half_le_avg_tensorFactorKernel_indicator y) (by norm_num)
    _ = Probability.avg (fun b : Fin r → F2 =>
        (1 / 2 : ℝ) * (if dotProduct b y = 0 then (1 : ℝ) else 0)) := by
      rw [Probability.avg_mul_left]
    _ ≤ Probability.avg (fun b : Fin r → F2 =>
        ((2 : ℝ) ^
          (tensorContractV b (A + tensorOfV y S)).rank)⁻¹) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hb : dotProduct b y = 0
      · rw [ite_eq_left hb, mul_one]
        have hzero : tensorContractV b (tensorOfV y S) = 0 := by
          rw [tensorContractV_tensorOfV, hb]
          ext i k
          exact zero_mul _
        rw [tensorContractV_add, hzero, add_zero]
        exact half_le_invPow_matrixRank_of_rank_le_one _ (hrank b)
      · rw [ite_eq_right hb, mul_zero]
        positivity

/-- Two summands factoring through the middle coordinate vanish together on
the intersection of two linear kernels, of density at least one quarter. -/
theorem rankOneTensorWalkBias_tensorOfV_add_tensorOfV_ge_quarter
    {p r q : ℕ} (y z : Fin r → F2) (S R : MatrixSpace p q) :
    1 / 4 ≤ rankOneTensorWalkBias (tensorOfV y S + tensorOfV z R) := by
  rw [rankOneTensorWalkBias_eq_avg_inv_pow_rank_contractV]
  calc
    (1 / 4 : ℝ) ≤ Probability.avg (fun b : Fin r → F2 =>
        if dotProduct b y = 0 ∧ dotProduct b z = 0 then (1 : ℝ) else 0) :=
      quarter_le_avg_tensorFactorPairKernel_indicator y z
    _ ≤ Probability.avg (fun b : Fin r → F2 =>
        ((2 : ℝ) ^
          (tensorContractV b (tensorOfV y S + tensorOfV z R)).rank)⁻¹) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hb : dotProduct b y = 0 ∧ dotProduct b z = 0
      · rw [ite_eq_left hb]
        have hy : tensorContractV b (tensorOfV y S) = 0 := by
          rw [tensorContractV_tensorOfV, hb.1]
          ext i k
          exact zero_mul _
        have hz : tensorContractV b (tensorOfV z R) = 0 := by
          rw [tensorContractV_tensorOfV, hb.2]
          ext i k
          exact zero_mul _
        rw [tensorContractV_add, hy, hz, add_zero]
        norm_num
      · rw [ite_eq_right hb]
        positivity

/-- Partition rank at most two implies analytic rank at most two: its
rank-one tensor-walk bias is at least `1/4`. -/
theorem rankOneTensorWalkBias_ge_quarter_of_partitionRankAtMostTwo
    {p r q : ℕ} (A : TensorSpace p r q)
    (hA : IsPartitionRankAtMostTwo A) :
    1 / 4 ≤ rankOneTensorWalkBias A := by
  rcases hA with ⟨A1, A2, hA1, hA2, rfl⟩
  rcases partitionRankOne_contractV_rankOne_or_factorsV A1 hA1 with
    htrans1 | ⟨y, S, rfl⟩
  · rcases partitionRankOne_contractV_rankOne_or_factorsV A2 hA2 with
      htrans2 | ⟨z, R, rfl⟩
    · apply rankOneTensorWalkBias_ge_quarter_of_contractV_rank_le_two
      intro b
      rw [tensorContractV_add]
      exact (matrixRank_add_le _ _).trans
        (Nat.add_le_add (htrans1 b) (htrans2 b))
    · exact rankOneTensorWalkBias_transverse_add_tensorOfV_ge_quarter
        A1 htrans1 z R
  · rcases partitionRankOne_contractV_rankOne_or_factorsV A2 hA2 with
      htrans2 | ⟨z, R, rfl⟩
    · rw [add_comm]
      exact rankOneTensorWalkBias_transverse_add_tensorOfV_ge_quarter
        A2 htrans2 y S
    · exact rankOneTensorWalkBias_tensorOfV_add_tensorOfV_ge_quarter y z S R

/-- The real indicator of partition rank at most two. -/
noncomputable def tensorPartitionRankTwoIndicator {p r q : ℕ}
    (A : TensorSpace p r q) : ℝ := by
  classical
  exact if IsPartitionRankAtMostTwo A then 1 else 0

/-- If an `α`-fraction of the affine packet `A0 + H` has partition rank at most two, then all
frequencies in the linear span of `A0 + H` vanish simultaneously on at least an `α/4` fraction
of pure tensors. -/
theorem commonKernelDensity_ge_of_densePartitionRankTwo {p r q : ℕ}
    (H : Submodule F2 (TensorSpace p r q)) (A0 : TensorSpace p r q)
    (alpha : ℝ)
    (hdensity : alpha ≤ Probability.avg (fun B : H =>
      tensorPartitionRankTwoIndicator (A0 + B.1))) :
    alpha / 4 ≤
      Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 =>
            tensorPacketKernelIndicator (affinePacketSpan H A0)
              (pureTensor a b c)))) := by
  classical
  apply commonKernelDensity_ge_of_denseBiasQuarter H A0
    IsPartitionRankAtMostTwo alpha
  · simpa [tensorPartitionRankTwoIndicator] using hdensity
  · intro B hB
    exact rankOneTensorWalkBias_ge_quarter_of_partitionRankAtMostTwo _ hB

end
end Grassmann.BilinearForms
