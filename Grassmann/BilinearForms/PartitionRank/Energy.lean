import Grassmann.BilinearForms.PartitionRank.Spectrum
import Grassmann.BilinearForms.Tensor.RankOneWalkInverse

/-!
# Partition-rank-one Fourier energy

For a function on the tensor space `F₂^{p×r×q}`, the partition-rank-one Fourier energy is
the Fourier square mass on nonzero frequencies of partition rank at most one. This file
shows that this energy is covered by the rank-one energies of the three matrix flattenings
(`U | VW`, `V | UW`, `UV | W`), so one flattening carries a third of it, and that a set
whose conditional stability under the rank-one tensor walk is at least `9/16 + γ` has
partition-rank-one energy bounded below
(`tensorPartitionRankOneEnergy_ge_of_rankOneWalkStability`). For density below `γ`, some
flattening then has rank-one energy more than `γ` times the density, and some flattening has
conditional rank-one matrix-walk stability at least `γ/2`
(`exists_flatteningMatrixWalkStability_ge_gamma_div_two_of_tensorStability`).

Passing from this to a density increment on a bounded-complexity subspace would need a
low-soundness inverse theorem for the rank-one matrix walk, which is not formalized here; the
matrix stability theorem `Grassmann.BilinearForms.Paper.Stability.mainTheorem` is an endpoint
result and does not give it.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Flatten a tensor across the `U | VW` cut. -/
def tensorFlattenU (p r q : ℕ) : TensorSpace p r q ≃ MatrixSpace p (r * q) where
  toFun A i n := A i (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
  invFun M i j k := M i (finProdFinEquiv (j, k))
  left_inv A := by
    ext i j k
    simp
  right_inv M := by
    ext i n
    change M i (finProdFinEquiv (finProdFinEquiv.symm n)) = M i n
    rw [Equiv.apply_symm_apply]

/-- Flatten a tensor across the `V | UW` cut. -/
def tensorFlattenV (p r q : ℕ) : TensorSpace p r q ≃ MatrixSpace r (p * q) where
  toFun A j n := A (finProdFinEquiv.symm n).1 j (finProdFinEquiv.symm n).2
  invFun M i j k := M j (finProdFinEquiv (i, k))
  left_inv A := by
    ext i j k
    simp
  right_inv M := by
    ext j n
    change M j (finProdFinEquiv (finProdFinEquiv.symm n)) = M j n
    rw [Equiv.apply_symm_apply]

/-- The Frobenius pairing is unchanged by the `U | VW` flattening. -/
theorem frobeniusPairing_tensorFlattenU {p r q : ℕ}
    (A T : TensorSpace p r q) :
    frobeniusPairing (tensorFlattenU p r q A) (tensorFlattenU p r q T) =
      frobeniusPairing (tensorFlattenUV p r q A) (tensorFlattenUV p r q T) := by
  classical
  calc
    frobeniusPairing (tensorFlattenU p r q A) (tensorFlattenU p r q T) =
        ∑ i : Fin p, ∑ j : Fin r, ∑ k : Fin q, A i j k * T i j k := by
      unfold frobeniusPairing
      change (∑ i : Fin p, ∑ n : Fin (r * q),
        A i (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 *
          T i (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2) = _
      apply Finset.sum_congr rfl
      intro i _
      rw [(finProdFinEquiv.symm.sum_comp
        (fun jk : Fin r × Fin q => A i jk.1 jk.2 * T i jk.1 jk.2))]
      rw [Fintype.sum_prod_type]
    _ = frobeniusPairing (tensorFlattenUV p r q A) (tensorFlattenUV p r q T) := by
      unfold frobeniusPairing
      change _ = ∑ n : Fin (p * r), ∑ k : Fin q,
        A (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k *
          T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k
      rw [(finProdFinEquiv.symm.sum_comp
        (fun ij : Fin p × Fin r => ∑ k : Fin q, A ij.1 ij.2 k * T ij.1 ij.2 k))]
      rw [Fintype.sum_prod_type]

/-- The Frobenius pairing is unchanged by the `V | UW` flattening. -/
theorem frobeniusPairing_tensorFlattenV {p r q : ℕ}
    (A T : TensorSpace p r q) :
    frobeniusPairing (tensorFlattenV p r q A) (tensorFlattenV p r q T) =
      frobeniusPairing (tensorFlattenUV p r q A) (tensorFlattenUV p r q T) := by
  classical
  calc
    frobeniusPairing (tensorFlattenV p r q A) (tensorFlattenV p r q T) =
        ∑ j : Fin r, ∑ i : Fin p, ∑ k : Fin q, A i j k * T i j k := by
      unfold frobeniusPairing
      change (∑ j : Fin r, ∑ n : Fin (p * q),
        A (finProdFinEquiv.symm n).1 j (finProdFinEquiv.symm n).2 *
          T (finProdFinEquiv.symm n).1 j (finProdFinEquiv.symm n).2) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [(finProdFinEquiv.symm.sum_comp
        (fun ik : Fin p × Fin q => A ik.1 j ik.2 * T ik.1 j ik.2))]
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin p, ∑ j : Fin r, ∑ k : Fin q, A i j k * T i j k := by
      rw [Finset.sum_comm]
    _ = frobeniusPairing (tensorFlattenUV p r q A) (tensorFlattenUV p r q T) := by
      unfold frobeniusPairing
      change _ = ∑ n : Fin (p * r), ∑ k : Fin q,
        A (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k *
          T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k
      rw [(finProdFinEquiv.symm.sum_comp
        (fun ij : Fin p × Fin r => ∑ k : Fin q, A ij.1 ij.2 k * T ij.1 ij.2 k))]
      rw [Fintype.sum_prod_type]

/-- Tensor characters are ordinary matrix characters under the first cut. -/
theorem tensorCharacter_eq_matrixCharacter_tensorFlattenU {p r q : ℕ}
    (A T : TensorSpace p r q) :
    tensorCharacter A T =
      matrixCharacter (tensorFlattenU p r q A) (tensorFlattenU p r q T) := by
  unfold tensorCharacter matrixCharacter
  rw [frobeniusPairing_tensorFlattenU]

/-- Tensor characters are ordinary matrix characters under the second cut. -/
theorem tensorCharacter_eq_matrixCharacter_tensorFlattenV {p r q : ℕ}
    (A T : TensorSpace p r q) :
    tensorCharacter A T =
      matrixCharacter (tensorFlattenV p r q A) (tensorFlattenV p r q T) := by
  unfold tensorCharacter matrixCharacter
  rw [frobeniusPairing_tensorFlattenV]

/-- Tensor Fourier coefficients are their intrinsic character averages. -/
theorem tensorFourierCoeff_eq_avg_mul_character {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff f A = Probability.avg (fun T => f T * tensorCharacter A T) := by
  let e := tensorFlattenUV p r q
  have havg := Probability.avg_equiv e
    (fun M => f (e.symm M) * matrixCharacter (e A) M)
  unfold tensorFourierCoeff matrixFourierCoeff
  simpa [e, tensorCharacter] using havg.symm

/-- Fourier coefficients transport exactly through the `U | VW` cut. -/
theorem tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenU {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff f A =
      matrixFourierCoeff (fun M => f ((tensorFlattenU p r q).symm M))
        (tensorFlattenU p r q A) := by
  rw [tensorFourierCoeff_eq_avg_mul_character]
  unfold matrixFourierCoeff
  rw [show (fun T => f T * tensorCharacter A T) = fun T =>
      f T * matrixCharacter (tensorFlattenU p r q A) (tensorFlattenU p r q T) by
    funext T
    rw [tensorCharacter_eq_matrixCharacter_tensorFlattenU]]
  simpa using Probability.avg_equiv (tensorFlattenU p r q)
    (fun M => f ((tensorFlattenU p r q).symm M) *
      matrixCharacter (tensorFlattenU p r q A) M)

/-- Fourier coefficients transport exactly through the `V | UW` cut. -/
theorem tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenV {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff f A =
      matrixFourierCoeff (fun M => f ((tensorFlattenV p r q).symm M))
        (tensorFlattenV p r q A) := by
  rw [tensorFourierCoeff_eq_avg_mul_character]
  unfold matrixFourierCoeff
  rw [show (fun T => f T * tensorCharacter A T) = fun T =>
      f T * matrixCharacter (tensorFlattenV p r q A) (tensorFlattenV p r q T) by
    funext T
    rw [tensorCharacter_eq_matrixCharacter_tensorFlattenV]]
  simpa using Probability.avg_equiv (tensorFlattenV p r q)
    (fun M => f ((tensorFlattenV p r q).symm M) *
      matrixCharacter (tensorFlattenV p r q A) M)

/-- Fourier coefficients transport definitionally through the
`UV | W` flattening. -/
theorem tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenUV {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff f A =
      matrixFourierCoeff (fun M => f ((tensorFlattenUV p r q).symm M))
        (tensorFlattenUV p r q A) := by
  rfl

@[simp] theorem tensorFlattenU_tensorOfU {p r q : ℕ}
    (x : Fin p → F2) (S : MatrixSpace r q) :
    tensorFlattenU p r q (tensorOfU x S) =
      outerProduct x (matrixVectorEquiv r q S) := by
  ext i n
  rfl

@[simp] theorem tensorFlattenV_tensorOfV {p r q : ℕ}
    (y : Fin r → F2) (S : MatrixSpace p q) :
    tensorFlattenV p r q (tensorOfV y S) =
      outerProduct y (matrixVectorEquiv p q S) := by
  ext j n
  rfl

@[simp] theorem tensorFlattenUV_tensorOfW {p r q : ℕ}
    (z : Fin q → F2) (S : MatrixSpace p r) :
    tensorFlattenUV p r q (tensorOfW z S) =
      outerProduct (matrixVectorEquiv p r S) z := by
  ext n k
  simp [tensorFlattenUV, matrixVectorEquiv, outerProduct]
  change z k * S n.divNat n.modNat = S n.divNat n.modNat * z k
  ring

/-- A nonzero tensor factors across `U | VW` exactly when its `U` flattening
has matrix rank at most one. -/
theorem exists_tensorOfU_iff_rank_tensorFlattenU_le_one {p r q : ℕ}
    (A : TensorSpace p r q) (hA : A ≠ 0) :
    (∃ x : Fin p → F2, ∃ S : MatrixSpace r q, A = tensorOfU x S) ↔
      (tensorFlattenU p r q A).rank ≤ 1 := by
  constructor
  · rintro ⟨x, S, rfl⟩
    rw [tensorFlattenU_tensorOfU]
    exact rank_outerProduct_le_one x (matrixVectorEquiv r q S)
  · intro hrank
    have hflat : tensorFlattenU p r q A ≠ 0 := by
      intro hzero
      apply hA
      apply (tensorFlattenU p r q).injective
      rw [hzero]
      rfl
    obtain ⟨x, v, _, _, hfactor⟩ :=
      exists_outerProduct_eq_of_rank_le_one (tensorFlattenU p r q A) hflat hrank
    refine ⟨x, (matrixVectorEquiv r q).symm v, ?_⟩
    apply (tensorFlattenU p r q).injective
    rw [tensorFlattenU_tensorOfU]
    simp
    exact hfactor

/-- A nonzero tensor factors across `V | UW` exactly when its `V` flattening
has matrix rank at most one. -/
theorem exists_tensorOfV_iff_rank_tensorFlattenV_le_one {p r q : ℕ}
    (A : TensorSpace p r q) (hA : A ≠ 0) :
    (∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S) ↔
      (tensorFlattenV p r q A).rank ≤ 1 := by
  constructor
  · rintro ⟨y, S, rfl⟩
    rw [tensorFlattenV_tensorOfV]
    exact rank_outerProduct_le_one y (matrixVectorEquiv p q S)
  · intro hrank
    have hflat : tensorFlattenV p r q A ≠ 0 := by
      intro hzero
      apply hA
      apply (tensorFlattenV p r q).injective
      rw [hzero]
      rfl
    obtain ⟨y, v, _, _, hfactor⟩ :=
      exists_outerProduct_eq_of_rank_le_one (tensorFlattenV p r q A) hflat hrank
    refine ⟨y, (matrixVectorEquiv p q).symm v, ?_⟩
    apply (tensorFlattenV p r q).injective
    rw [tensorFlattenV_tensorOfV]
    simp
    exact hfactor

/-- A nonzero tensor factors across `W | UV` exactly when its `UV`
flattening has matrix rank at most one. -/
theorem exists_tensorOfW_iff_rank_tensorFlattenUV_le_one {p r q : ℕ}
    (A : TensorSpace p r q) (hA : A ≠ 0) :
    (∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S) ↔
      (tensorFlattenUV p r q A).rank ≤ 1 := by
  constructor
  · rintro ⟨z, S, rfl⟩
    rw [tensorFlattenUV_tensorOfW]
    exact rank_outerProduct_le_one (matrixVectorEquiv p r S) z
  · intro hrank
    have hflat : tensorFlattenUV p r q A ≠ 0 := by
      intro hzero
      apply hA
      apply (tensorFlattenUV p r q).injective
      simp [hzero]
    obtain ⟨v, z, _, _, hfactor⟩ :=
      exists_outerProduct_eq_of_rank_le_one (tensorFlattenUV p r q A) hflat hrank
    refine ⟨z, (matrixVectorEquiv p r).symm v, ?_⟩
    apply (tensorFlattenUV p r q).injective
    rw [tensorFlattenUV_tensorOfW]
    simp
    exact hfactor

/-- For a nonzero tensor, partition rank at most one is exactly rank at most
one in at least one of the three matrix flattenings. -/
theorem isPartitionRankAtMostOne_iff_flattening_rank_le_one {p r q : ℕ}
    (A : TensorSpace p r q) (hA : A ≠ 0) :
    IsPartitionRankAtMostOne A ↔
      (tensorFlattenU p r q A).rank ≤ 1 ∨
        (tensorFlattenV p r q A).rank ≤ 1 ∨
        (tensorFlattenUV p r q A).rank ≤ 1 := by
  unfold IsPartitionRankAtMostOne
  rw [exists_tensorOfU_iff_rank_tensorFlattenU_le_one A hA]
  rw [exists_tensorOfV_iff_rank_tensorFlattenV_le_one A hA]
  rw [exists_tensorOfW_iff_rank_tensorFlattenUV_le_one A hA]

/-- Fourier square mass on nonzero frequencies factoring across the first
tensor coordinate. -/
def tensorUFlatteningRankOneEnergy {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : TensorSpace p r q,
      if A ≠ 0 ∧ (∃ x : Fin p → F2, ∃ S : MatrixSpace r q, A = tensorOfU x S)
      then (tensorFourierCoeff f A) ^ 2 else 0

/-- Fourier square mass on nonzero frequencies factoring across the second
tensor coordinate. -/
def tensorVFlatteningRankOneEnergy {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : TensorSpace p r q,
      if A ≠ 0 ∧ (∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S)
      then (tensorFourierCoeff f A) ^ 2 else 0

/-- Fourier square mass on nonzero frequencies factoring across the third
tensor coordinate. -/
def tensorWFlatteningRankOneEnergy {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : TensorSpace p r q,
      if A ≠ 0 ∧ (∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S)
      then (tensorFourierCoeff f A) ^ 2 else 0

/-- Fourier square mass on all nonzero partition-rank-at-most-one
frequencies. -/
def tensorPartitionRankOneEnergy {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) : ℝ :=
  by
    classical
    exact ∑ A : TensorSpace p r q,
      if A ≠ 0 ∧ IsPartitionRankAtMostOne A
      then (tensorFourierCoeff f A) ^ 2 else 0

/-- The first-cut energy is exactly Fourier mass on nonzero matrix-rank-one
frequencies under the `U | VW` flattening. -/
theorem tensorUFlatteningRankOneEnergy_eq_sum_rank_le_one
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorUFlatteningRankOneEnergy f =
      ∑ A : TensorSpace p r q,
        if A ≠ 0 ∧ (tensorFlattenU p r q A).rank ≤ 1
        then (tensorFourierCoeff f A) ^ 2 else 0 := by
  classical
  unfold tensorUFlatteningRankOneEnergy
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A = 0
  · simp [hA]
  · have hfactor := exists_tensorOfU_iff_rank_tensorFlattenU_le_one A hA
    simp [hA, hfactor]

/-- The second-cut energy is exactly Fourier mass on nonzero matrix-rank-one
frequencies under the `V | UW` flattening. -/
theorem tensorVFlatteningRankOneEnergy_eq_sum_rank_le_one
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorVFlatteningRankOneEnergy f =
      ∑ A : TensorSpace p r q,
        if A ≠ 0 ∧ (tensorFlattenV p r q A).rank ≤ 1
        then (tensorFourierCoeff f A) ^ 2 else 0 := by
  classical
  unfold tensorVFlatteningRankOneEnergy
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A = 0
  · simp [hA]
  · have hfactor := exists_tensorOfV_iff_rank_tensorFlattenV_le_one A hA
    simp [hA, hfactor]

/-- The third-cut energy is exactly Fourier mass on nonzero matrix-rank-one
frequencies under the `UV | W` flattening. -/
theorem tensorWFlatteningRankOneEnergy_eq_sum_rank_le_one
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorWFlatteningRankOneEnergy f =
      ∑ A : TensorSpace p r q,
        if A ≠ 0 ∧ (tensorFlattenUV p r q A).rank ≤ 1
        then (tensorFourierCoeff f A) ^ 2 else 0 := by
  classical
  unfold tensorWFlatteningRankOneEnergy
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : A = 0
  · simp [hA]
  · have hfactor := exists_tensorOfW_iff_rank_tensorFlattenUV_le_one A hA
    simp [hA, hfactor]

/-- The full rank-one matrix walk quadratic form captures half of the
nonzero rank-at-most-one Fourier square mass. -/
theorem half_matrixRankOneEnergy_le_rankOneMatrixWalkMass {m n : ℕ}
    (g : MatrixSpace m n → ℝ) :
    1 / 2 * (∑ B : MatrixSpace m n,
      if B ≠ 0 ∧ B.rank ≤ 1 then (matrixFourierCoeff g B) ^ 2 else 0) ≤
      Probability.avg (fun M => g M * rankOneMatrixWalk g M) := by
  classical
  rw [avg_mul_rankOneMatrixWalk_eq_fourierSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro B _
  by_cases hB : B ≠ 0 ∧ B.rank ≤ 1
  · have hrankNe : B.rank ≠ 0 := by
      intro hrank
      exact hB.1 (matrix_eq_zero_of_rank_eq_zero B hrank)
    have hrank : B.rank = 1 := by omega
    simp [hB, hrank]
  · simp [hB]
    positivity

/-- The first cut energy is exactly ordinary matrix rank-one energy after
transport through `U | VW`. -/
theorem tensorUFlatteningRankOneEnergy_eq_matrixRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorUFlatteningRankOneEnergy f =
      ∑ B : MatrixSpace p (r * q),
        if B ≠ 0 ∧ B.rank ≤ 1 then
          (matrixFourierCoeff (fun M => f ((tensorFlattenU p r q).symm M)) B) ^ 2
        else 0 := by
  rw [tensorUFlatteningRankOneEnergy_eq_sum_rank_le_one]
  rw [← Equiv.sum_comp (tensorFlattenU p r q)]
  apply Finset.sum_congr rfl
  intro A _
  have hzero : tensorFlattenU p r q (0 : TensorSpace p r q) = 0 := rfl
  have hne : tensorFlattenU p r q A ≠ 0 ↔ A ≠ 0 := by
    constructor
    · intro h hA
      exact h (hA ▸ hzero)
    · intro hA h
      apply hA
      apply (tensorFlattenU p r q).injective
      rw [h, hzero]
  rw [← tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenU]
  simp [hne]

/-- The second cut energy is exactly ordinary matrix rank-one energy after
transport through `V | UW`. -/
theorem tensorVFlatteningRankOneEnergy_eq_matrixRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorVFlatteningRankOneEnergy f =
      ∑ B : MatrixSpace r (p * q),
        if B ≠ 0 ∧ B.rank ≤ 1 then
          (matrixFourierCoeff (fun M => f ((tensorFlattenV p r q).symm M)) B) ^ 2
        else 0 := by
  rw [tensorVFlatteningRankOneEnergy_eq_sum_rank_le_one]
  rw [← Equiv.sum_comp (tensorFlattenV p r q)]
  apply Finset.sum_congr rfl
  intro A _
  have hzero : tensorFlattenV p r q (0 : TensorSpace p r q) = 0 := rfl
  have hne : tensorFlattenV p r q A ≠ 0 ↔ A ≠ 0 := by
    constructor
    · intro h hA
      exact h (hA ▸ hzero)
    · intro hA h
      apply hA
      apply (tensorFlattenV p r q).injective
      rw [h, hzero]
  rw [← tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenV]
  simp [hne]

/-- The third cut energy is exactly ordinary matrix rank-one energy after
transport through `UV | W`. -/
theorem tensorWFlatteningRankOneEnergy_eq_matrixRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorWFlatteningRankOneEnergy f =
      ∑ B : MatrixSpace (p * r) q,
        if B ≠ 0 ∧ B.rank ≤ 1 then
          (matrixFourierCoeff (fun M => f ((tensorFlattenUV p r q).symm M)) B) ^ 2
        else 0 := by
  rw [tensorWFlatteningRankOneEnergy_eq_sum_rank_le_one]
  rw [← Equiv.sum_comp (tensorFlattenUV p r q)]
  apply Finset.sum_congr rfl
  intro A _
  have hzero : tensorFlattenUV p r q (0 : TensorSpace p r q) = 0 := rfl
  have hne : tensorFlattenUV p r q A ≠ 0 ↔ A ≠ 0 := by
    constructor
    · intro h hA
      exact h (hA ▸ hzero)
    · intro hA h
      apply hA
      apply (tensorFlattenUV p r q).injective
      rw [h, hzero]
  rw [← tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenUV]
  simp [hne]

/-- The first-cut matrix walk captures at least half of the first-cut
rank-one Fourier energy. -/
theorem half_tensorUFlatteningRankOneEnergy_le_matrixWalkMass
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    1 / 2 * tensorUFlatteningRankOneEnergy f ≤
      Probability.avg (fun M : MatrixSpace p (r * q) =>
        f ((tensorFlattenU p r q).symm M) *
          rankOneMatrixWalk (fun N => f ((tensorFlattenU p r q).symm N)) M) := by
  rw [tensorUFlatteningRankOneEnergy_eq_matrixRankOneEnergy]
  exact half_matrixRankOneEnergy_le_rankOneMatrixWalkMass
    (fun M => f ((tensorFlattenU p r q).symm M))

/-- The second-cut matrix walk captures at least half of the second-cut
rank-one Fourier energy. -/
theorem half_tensorVFlatteningRankOneEnergy_le_matrixWalkMass
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    1 / 2 * tensorVFlatteningRankOneEnergy f ≤
      Probability.avg (fun M : MatrixSpace r (p * q) =>
        f ((tensorFlattenV p r q).symm M) *
          rankOneMatrixWalk (fun N => f ((tensorFlattenV p r q).symm N)) M) := by
  rw [tensorVFlatteningRankOneEnergy_eq_matrixRankOneEnergy]
  exact half_matrixRankOneEnergy_le_rankOneMatrixWalkMass
    (fun M => f ((tensorFlattenV p r q).symm M))

/-- The third-cut matrix walk captures at least half of the third-cut
rank-one Fourier energy. -/
theorem half_tensorWFlatteningRankOneEnergy_le_matrixWalkMass
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    1 / 2 * tensorWFlatteningRankOneEnergy f ≤
      Probability.avg (fun M : MatrixSpace (p * r) q =>
        f ((tensorFlattenUV p r q).symm M) *
          rankOneMatrixWalk (fun N => f ((tensorFlattenUV p r q).symm N)) M) := by
  rw [tensorWFlatteningRankOneEnergy_eq_matrixRankOneEnergy]
  exact half_matrixRankOneEnergy_le_rankOneMatrixWalkMass
    (fun M => f ((tensorFlattenUV p r q).symm M))

/-- Partition-rank-one Fourier energy is covered by the three flattening
rank-one energies. -/
theorem tensorPartitionRankOneEnergy_le_sum_flatteningRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorPartitionRankOneEnergy f ≤
      tensorUFlatteningRankOneEnergy f +
        tensorVFlatteningRankOneEnergy f + tensorWFlatteningRankOneEnergy f := by
  classical
  unfold tensorPartitionRankOneEnergy tensorUFlatteningRankOneEnergy
    tensorVFlatteningRankOneEnergy tensorWFlatteningRankOneEnergy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro A _
  by_cases hA : A = 0
  · simp [hA]
  · by_cases hU : ∃ x : Fin p → F2, ∃ S : MatrixSpace r q, A = tensorOfU x S
    · by_cases hV : ∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S
      · by_cases hW : ∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
          positivity
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
          positivity
      · by_cases hW : ∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
          positivity
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
    · by_cases hV : ∃ y : Fin r → F2, ∃ S : MatrixSpace p q, A = tensorOfV y S
      · by_cases hW : ∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
          positivity
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
      · by_cases hW : ∃ z : Fin q → F2, ∃ S : MatrixSpace p r, A = tensorOfW z S
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]
        · simp [hA, hU, hV, hW, IsPartitionRankAtMostOne]

/-- One of the three flattenings captures at least one third of the partition-rank-one Fourier
energy. -/
theorem exists_flatteningRankOneEnergy_ge_one_third
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorPartitionRankOneEnergy f / 3 ≤ tensorUFlatteningRankOneEnergy f ∨
      tensorPartitionRankOneEnergy f / 3 ≤ tensorVFlatteningRankOneEnergy f ∨
      tensorPartitionRankOneEnergy f / 3 ≤ tensorWFlatteningRankOneEnergy f := by
  have hcover := tensorPartitionRankOneEnergy_le_sum_flatteningRankOneEnergy f
  by_contra h
  push Not at h
  rcases h with ⟨hU, hV, hW⟩
  nlinarith

/-- If the partition-rank-one energy is at least `κμ`, one of the three flattening rank-one
energies is at least `κμ/3`. -/
theorem exists_flatteningRankOneEnergy_ge_of_partitionRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) (kappa mu : ℝ)
    (henergy : kappa * mu ≤ tensorPartitionRankOneEnergy f) :
    kappa * mu / 3 ≤ tensorUFlatteningRankOneEnergy f ∨
      kappa * mu / 3 ≤ tensorVFlatteningRankOneEnergy f ∨
      kappa * mu / 3 ≤ tensorWFlatteningRankOneEnergy f := by
  rcases exists_flatteningRankOneEnergy_ge_one_third f with hU | hV | hW
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))

/-- If the partition-rank-one energy is at least `κμ`, then for one of the three flattenings
the rank-one matrix walk has quadratic mass at least `κμ/6`. -/
theorem exists_flatteningMatrixWalkMass_ge_of_partitionRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) (kappa mu : ℝ)
    (henergy : kappa * mu ≤ tensorPartitionRankOneEnergy f) :
    kappa * mu / 6 ≤
        Probability.avg (fun M : MatrixSpace p (r * q) =>
          f ((tensorFlattenU p r q).symm M) *
            rankOneMatrixWalk (fun N => f ((tensorFlattenU p r q).symm N)) M) ∨
      kappa * mu / 6 ≤
        Probability.avg (fun M : MatrixSpace r (p * q) =>
          f ((tensorFlattenV p r q).symm M) *
            rankOneMatrixWalk (fun N => f ((tensorFlattenV p r q).symm N)) M) ∨
      kappa * mu / 6 ≤
        Probability.avg (fun M : MatrixSpace (p * r) q =>
          f ((tensorFlattenUV p r q).symm M) *
            rankOneMatrixWalk (fun N => f ((tensorFlattenUV p r q).symm N)) M) := by
  rcases exists_flatteningRankOneEnergy_ge_of_partitionRankOneEnergy
      f kappa mu henergy with hU | hV | hW
  · have hwalk := half_tensorUFlatteningRankOneEnergy_le_matrixWalkMass f
    exact Or.inl (by nlinarith)
  · have hwalk := half_tensorVFlatteningRankOneEnergy_le_matrixWalkMass f
    exact Or.inr (Or.inl (by nlinarith))
  · have hwalk := half_tensorWFlatteningRankOneEnergy_le_matrixWalkMass f
    exact Or.inr (Or.inr (by nlinarith))

/-- Conditional quadratic stability for a real function under the rank-one
matrix walk.  For a nonempty set indicator, this is the usual conditional
retention probability. -/
def rankOneMatrixWalkConditionalStability {m n : ℕ}
    (g : MatrixSpace m n → ℝ) : ℝ :=
  Probability.avg (fun M => g M * rankOneMatrixWalk g M) / Probability.avg g

/-- Uniform means transport through the first tensor flattening. -/
theorem avg_comp_tensorFlattenU_symm {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) :
    Probability.avg (fun M : MatrixSpace p (r * q) => f ((tensorFlattenU p r q).symm M)) =
      Probability.avg f := by
  exact Probability.avg_equiv (tensorFlattenU p r q).symm f

/-- Uniform means transport through the second tensor flattening. -/
theorem avg_comp_tensorFlattenV_symm {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) :
    Probability.avg (fun M : MatrixSpace r (p * q) => f ((tensorFlattenV p r q).symm M)) =
      Probability.avg f := by
  exact Probability.avg_equiv (tensorFlattenV p r q).symm f

/-- Uniform means transport through the third tensor flattening. -/
theorem avg_comp_tensorFlattenUV_symm {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) :
    Probability.avg (fun M : MatrixSpace (p * r) q => f ((tensorFlattenUV p r q).symm M)) =
      Probability.avg f := by
  exact Probability.avg_equiv (tensorFlattenUV p r q).symm f

/-- If `f` has mean `μ > 0` and partition-rank-one energy at least `κμ`, then one of the
three flattenings of `f` has conditional rank-one matrix-walk stability at least `κ/6`. -/
theorem exists_flatteningMatrixWalkStability_ge_of_partitionRankOneEnergy
    {p r q : ℕ} (f : TensorSpace p r q → ℝ) (kappa mu : ℝ)
    (hmu : Probability.avg f = mu) (hmuPos : 0 < mu)
    (henergy : kappa * mu ≤ tensorPartitionRankOneEnergy f) :
    kappa / 6 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace p (r * q) => f ((tensorFlattenU p r q).symm M)) ∨
      kappa / 6 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace r (p * q) => f ((tensorFlattenV p r q).symm M)) ∨
      kappa / 6 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace (p * r) q => f ((tensorFlattenUV p r q).symm M)) := by
  rcases exists_flatteningMatrixWalkMass_ge_of_partitionRankOneEnergy
      f kappa mu henergy with hU | hV | hW
  · left
    unfold rankOneMatrixWalkConditionalStability
    rw [avg_comp_tensorFlattenU_symm, hmu]
    apply (le_div_iff₀ hmuPos).2
    nlinarith
  · right
    left
    unfold rankOneMatrixWalkConditionalStability
    rw [avg_comp_tensorFlattenV_symm, hmu]
    apply (le_div_iff₀ hmuPos).2
    nlinarith
  · right
    right
    unfold rankOneMatrixWalkConditionalStability
    rw [avg_comp_tensorFlattenUV_symm, hmu]
    apply (le_div_iff₀ hmuPos).2
    nlinarith

/-- The real indicator of a set in tensor space. -/
def tensorSetIndicator {p r q : ℕ} (S : TensorSpace p r q → Bool) :
    TensorSpace p r q → ℝ :=
  fun T => if S T then 1 else 0

/-- Uniform density of a set in tensor space. -/
def tensorSetDensity {p r q : ℕ} (S : TensorSpace p r q → Bool) : ℝ :=
  Probability.avg (tensorSetIndicator S)

/-- Spectral bound for the rank-one tensor walk: for a set `S` of density `μ`,
`⟨1_S, P 1_S⟩ ≤ (9/16) μ + (7/16) μ² + (3/16) E(S)`, where `E(S)` is the partition-rank-one
energy. Frequencies of partition rank at least two have walk bias at most `9/16`, nonzero
partition-rank-one frequencies at most `3/4`, and the zero frequency contributes `μ²`. -/
theorem tensorSet_rankOneWalkMass_le_nine_sixteenths
    {p r q : ℕ} (S : TensorSpace p r q → Bool) :
    Probability.avg (fun T => tensorSetIndicator S T *
        rankOneTensorWalk (tensorSetIndicator S) T) ≤
      9 / 16 * tensorSetDensity S + 7 / 16 * tensorSetDensity S ^ 2 +
        3 / 16 * tensorPartitionRankOneEnergy (tensorSetIndicator S) := by
  classical
  let f := tensorSetIndicator S
  have hparseval :
      ∑ A : TensorSpace p r q, (tensorFourierCoeff f A) ^ 2 =
        tensorSetDensity S := by
    rw [← tensorFourier_parseval]
    change Probability.avg (fun T => tensorSetIndicator S T ^ 2) = tensorSetDensity S
    rw [show (fun T => tensorSetIndicator S T ^ 2) = tensorSetIndicator S by
      funext T
      by_cases hT : S T <;> simp [tensorSetIndicator, hT]]
    rfl
  have hzero : tensorFourierCoeff f 0 = tensorSetDensity S := by
    rw [tensorFourierCoeff_zero]
    rfl
  have hterm : ∀ A : TensorSpace p r q,
      rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2 ≤
        9 / 16 * (tensorFourierCoeff f A) ^ 2 +
          7 / 16 * (if A = 0 then (tensorFourierCoeff f A) ^ 2 else 0) +
          3 / 16 *
            (if A ≠ 0 ∧ IsPartitionRankAtMostOne A
              then (tensorFourierCoeff f A) ^ 2 else 0) := by
    intro A
    by_cases hA : A = 0
    · subst A
      have hbias : rankOneTensorWalkBias (0 : TensorSpace p r q) = 1 := by
        unfold rankOneTensorWalkBias tensorCharacter
        have hflatten : tensorFlattenUV p r q (0 : TensorSpace p r q) = 0 := rfl
        rw [hflatten]
        simp only [matrixCharacter_zero]
        rw [Probability.avg_const, Probability.avg_const, Probability.avg_const]
      rw [hbias]
      simp
      ring_nf
      exact le_refl (tensorFourierCoeff f 0 ^ 2)
    · by_cases hpart : IsPartitionRankAtMostOne A
      · have hbias := rankOneTensorWalkBias_le_three_quarters_of_ne_zero A hA
        have hsquare : 0 ≤ (tensorFourierCoeff f A) ^ 2 := sq_nonneg _
        simp [hA, hpart]
        nlinarith [mul_le_mul_of_nonneg_right hbias hsquare]
      · have hbias :=
          rankOneTensorWalkBias_le_nine_sixteenths_of_not_partitionRankAtMostOne
            A hpart
        have hsquare : 0 ≤ (tensorFourierCoeff f A) ^ 2 := sq_nonneg _
        simp [hA, hpart]
        exact mul_le_mul_of_nonneg_right hbias hsquare
  change Probability.avg (fun T => f T * rankOneTensorWalk f T) ≤ _
  rw [avg_mul_rankOneTensorWalk_eq_fourierSum]
  calc
    (∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2) ≤
        ∑ A : TensorSpace p r q,
          (9 / 16 * (tensorFourierCoeff f A) ^ 2 +
            7 / 16 * (if A = 0 then (tensorFourierCoeff f A) ^ 2 else 0) +
            3 / 16 *
              (if A ≠ 0 ∧ IsPartitionRankAtMostOne A
                then (tensorFourierCoeff f A) ^ 2 else 0)) :=
      Finset.sum_le_sum fun A _ => hterm A
    _ = 9 / 16 * (∑ A : TensorSpace p r q,
          (tensorFourierCoeff f A) ^ 2) +
        7 / 16 * (tensorFourierCoeff f 0) ^ 2 +
        3 / 16 * tensorPartitionRankOneEnergy f := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp [tensorPartitionRankOneEnergy]
    _ = 9 / 16 * tensorSetDensity S + 7 / 16 * tensorSetDensity S ^ 2 +
        3 / 16 * tensorPartitionRankOneEnergy (tensorSetIndicator S) := by
      rw [hparseval, hzero]

/-- Conditional stability `⟨1_S, P 1_S⟩ / μ(S)` of a tensor set under the rank-one tensor
walk `P`: for nonempty `S`, the probability that one walk step from a uniform point of `S`
stays in `S`. -/
def tensorSetRankOneWalkStability {p r q : ℕ}
    (S : TensorSpace p r q → Bool) : ℝ :=
  Probability.avg (fun T => tensorSetIndicator S T *
    rankOneTensorWalk (tensorSetIndicator S) T) / tensorSetDensity S

/-- If a set of positive density `μ` has rank-one tensor-walk stability at least `9/16 + γ`,
its partition-rank-one energy is at least `(16/3) γ μ - (7/3) μ²`. -/
theorem tensorPartitionRankOneEnergy_ge_of_rankOneWalkStability
    {p r q : ℕ} (S : TensorSpace p r q → Bool) (gamma : ℝ)
    (hdensity : 0 < tensorSetDensity S)
    (hstability : 9 / 16 + gamma ≤ tensorSetRankOneWalkStability S) :
    16 / 3 * gamma * tensorSetDensity S -
        7 / 3 * tensorSetDensity S ^ 2 ≤
      tensorPartitionRankOneEnergy (tensorSetIndicator S) := by
  have hmass : (9 / 16 + gamma) * tensorSetDensity S ≤
      Probability.avg (fun T => tensorSetIndicator S T *
        rankOneTensorWalk (tensorSetIndicator S) T) := by
    apply (le_div_iff₀ hdensity).mp
    exact hstability
  have hupper := tensorSet_rankOneWalkMass_le_nine_sixteenths S
  nlinarith

/-- If `0 < μ < γ` and the rank-one tensor-walk stability is at least `9/16 + γ`, the
partition-rank-one Fourier energy is strictly more than `3γμ`. -/
theorem three_mul_gamma_density_lt_tensorPartitionRankOneEnergy
    {p r q : ℕ} (S : TensorSpace p r q → Bool) (gamma : ℝ)
    (hdensity : 0 < tensorSetDensity S)
    (hlow : tensorSetDensity S < gamma)
    (hstability : 9 / 16 + gamma ≤ tensorSetRankOneWalkStability S) :
    3 * gamma * tensorSetDensity S <
      tensorPartitionRankOneEnergy (tensorSetIndicator S) := by
  have henergy :=
    tensorPartitionRankOneEnergy_ge_of_rankOneWalkStability
      S gamma hdensity hstability
  nlinarith [mul_pos hdensity (sub_pos.mpr hlow)]

/-- If `0 < μ < γ` and the rank-one tensor-walk stability is at least `9/16 + γ`, one of the
three tensor flattenings carries more than `γμ` rank-one Fourier energy. -/
theorem exists_flatteningRankOneEnergy_gt_gamma_density_of_stability
    {p r q : ℕ} (S : TensorSpace p r q → Bool) (gamma : ℝ)
    (hdensity : 0 < tensorSetDensity S)
    (hlow : tensorSetDensity S < gamma)
    (hstability : 9 / 16 + gamma ≤ tensorSetRankOneWalkStability S) :
    gamma * tensorSetDensity S <
        tensorUFlatteningRankOneEnergy (tensorSetIndicator S) ∨
      gamma * tensorSetDensity S <
        tensorVFlatteningRankOneEnergy (tensorSetIndicator S) ∨
      gamma * tensorSetDensity S <
        tensorWFlatteningRankOneEnergy (tensorSetIndicator S) := by
  have hcollective :=
    three_mul_gamma_density_lt_tensorPartitionRankOneEnergy
      S gamma hdensity hlow hstability
  rcases exists_flatteningRankOneEnergy_ge_one_third (tensorSetIndicator S) with
    hU | hV | hW
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))

/-- If `0 < μ < γ` and the rank-one tensor-walk stability is at least `9/16 + γ`, one of the
three matrix flattenings of `S` has conditional rank-one matrix-walk stability at least
`γ/2`. This is the hypothesis a low-soundness density-increment theorem for the matrix walk
would start from. -/
theorem exists_flatteningMatrixWalkStability_ge_gamma_div_two_of_tensorStability
    {p r q : ℕ} (S : TensorSpace p r q → Bool) (gamma : ℝ)
    (hdensity : 0 < tensorSetDensity S)
    (hlow : tensorSetDensity S < gamma)
    (hstability : 9 / 16 + gamma ≤ tensorSetRankOneWalkStability S) :
    gamma / 2 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace p (r * q) =>
          tensorSetIndicator S ((tensorFlattenU p r q).symm M)) ∨
      gamma / 2 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace r (p * q) =>
          tensorSetIndicator S ((tensorFlattenV p r q).symm M)) ∨
      gamma / 2 ≤ rankOneMatrixWalkConditionalStability
        (fun M : MatrixSpace (p * r) q =>
          tensorSetIndicator S ((tensorFlattenUV p r q).symm M)) := by
  have hcollective :=
    three_mul_gamma_density_lt_tensorPartitionRankOneEnergy
      S gamma hdensity hlow hstability
  have hmean : Probability.avg (tensorSetIndicator S) = tensorSetDensity S := rfl
  have hmatrix :=
    exists_flatteningMatrixWalkStability_ge_of_partitionRankOneEnergy
      (tensorSetIndicator S) (3 * gamma) (tensorSetDensity S)
        hmean hdensity (le_of_lt hcollective)
  rcases hmatrix with hU | hV | hW
  · exact Or.inl (by nlinarith)
  · exact Or.inr (Or.inl (by nlinarith))
  · exact Or.inr (Or.inr (by nlinarith))

end
end Grassmann.BilinearForms
