import Invariance.Mossel.LongCode.PaddedProjection.MISTBridge
import Invariance.Mossel.Ensemble.GramSchmidt

/-!
# Complete orthonormal bases for padded projection blocks

The finite Majority-Is-Stablest (MIST) theorem is stated with explicit complete orthonormal bases
of the one-coordinate marginals. This file shows that the square-padded projection blocks, and the
blocks transported to the common padded endpoint types, have full-support marginals when
`0 ≤ ρ < 1`, and builds those bases by the finite Gram-Schmidt construction
(`FiniteBasis.completeFiniteOrthonormalEnsemble`). With these bases it states MIST for the
square-padded projection block
(`projectionBlockSquarePad_mist_uniformBound_uniformPrefix_finiteBasis`).
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

/-- Tensoring two atom lower bounds gives an atom lower bound for the pair tensor law. -/
theorem pairTensorMass_atomMassAtLeast_mul
    {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    {p : FiniteProbabilityMass (X₁ × Y₁)}
    {r : FiniteProbabilityMass (X₂ × Y₂)}
    {α β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hp : atomMassAtLeast p α)
    (hr : atomMassAtLeast r β) :
    atomMassAtLeast (pairTensorMass p r) (α * β) := by
  intro z
  rcases z with ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rw [pairTensorMass_weight]
  exact mul_le_mul (hp (x₁, y₁)) (hr (x₂, y₂))
    hβ_nonneg (p.nonneg (x₁, y₁))

/--
Every atom of the square-padded projection block law has mass at least
`projectionBlockSquarePadMistAtomLower q m D ρ`, for `0 ≤ ρ ≤ 1` and `m ≤ D`; this is a bound on all
atoms, not only on the nonzero ones.
-/
theorem projectionBlockSquarePadJointMass_atomMassAtLeast
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    atomMassAtLeast
      (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, hρ1⟩)
      (projectionBlockSquarePadMistAtomLower q m D ρ) := by
  unfold projectionBlockSquarePadJointMass projectionBlockSquarePadMistAtomLower
  have hβ_nonneg : 0 ≤ projectionBlockPaddingAtomLower q m D :=
    le_of_lt (projectionBlockPaddingAtomLower_pos q m D)
  have hbase :
      atomMassAtLeast
        (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
        (projectionBlockMistAtomLower q D ρ) := by
    intro xy
    exact
      (projectionBlockMistAtomLower_le_of_le
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD).trans
        ((min_le_left _ _).trans
          (projectionBlockJointMass_atomMassAtLeast
            (q := q) (m := m) hρ0 hρ1 xy))
  exact fun z =>
    (min_le_left _ _).trans
      (pairTensorMass_atomMassAtLeast_mul
        hβ_nonneg hbase
        (projectionBlockPaddingMass_atomMassAtLeast q m D) z)

/-- Every atom of the square-padded projection block is positive when `ρ < 1`. -/
theorem projectionBlockSquarePadJointMass_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (z : ProjectionPaddedBlockLeft q m D × ProjectionPaddedBlockRight q D) :
    0 < (projectionBlockSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩).weight z := by
  exact lt_of_lt_of_le
    (projectionBlockSquarePadMistAtomLower_pos
      (q := q) (m := m) (D := D) hρ1)
    (projectionBlockSquarePadJointMass_atomMassAtLeast
      (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD z)

/-- Left marginal full support for the square-padded projection block. -/
theorem projectionBlockSquarePadJointMass_leftMarginal_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (x : ProjectionPaddedBlockLeft q m D) :
    0 < (marginalLeft
      (projectionBlockSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩)).weight x := by
  exact marginalLeft_weight_pos_of_joint_atom_pos
    (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
    (fun x y =>
      projectionBlockSquarePadJointMass_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD (x, y))
    x

/-- Right marginal full support for the square-padded projection block. -/
theorem projectionBlockSquarePadJointMass_rightMarginal_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (y : ProjectionPaddedBlockRight q D) :
    0 < (marginalRight
      (projectionBlockSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩)).weight y := by
  exact marginalRight_weight_pos_of_joint_atom_pos
    (projectionBlockSquarePadJointMass q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
    (fun x y =>
      projectionBlockSquarePadJointMass_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD (x, y))
    y

/-- Every atom of the fixed common-endpoint padded block is positive when `ρ < 1`. -/
theorem projectionBlockCommonSquarePadJointMass_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (z : ProjectionCommonPaddedBlockLeft q D × ProjectionCommonPaddedBlockRight q D) :
    0 < (projectionBlockCommonSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD).weight z := by
  unfold projectionBlockCommonSquarePadJointMass reindexEquiv
  change 0 <
    (projectionBlockSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩).weight
      (((projectionPaddedBlockLeftCommonEquiv (q := q) hmD).symm z.1), z.2)
  exact projectionBlockSquarePadJointMass_weight_pos
    (q := q) (m := m) (D := D) hρ0 hρ1 hmD
    (((projectionPaddedBlockLeftCommonEquiv (q := q) hmD).symm z.1), z.2)

/-- Left marginal full support for the fixed common-endpoint padded block. -/
theorem projectionBlockCommonSquarePadJointMass_leftMarginal_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (x : ProjectionCommonPaddedBlockLeft q D) :
    0 < (marginalLeft
      (projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)).weight x := by
  exact marginalLeft_weight_pos_of_joint_atom_pos
    (projectionBlockCommonSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
    (fun x y =>
      projectionBlockCommonSquarePadJointMass_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD (x, y))
    x

/-- Right marginal full support for the fixed common-endpoint padded block. -/
theorem projectionBlockCommonSquarePadJointMass_rightMarginal_weight_pos
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D)
    (y : ProjectionCommonPaddedBlockRight q D) :
    0 < (marginalRight
      (projectionBlockCommonSquarePadJointMass
        q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)).weight y := by
  exact marginalRight_weight_pos_of_joint_atom_pos
    (projectionBlockCommonSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
    (fun x y =>
      projectionBlockCommonSquarePadJointMass_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD (x, y))
    y

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

/-- Transport a complete finite orthonormal ensemble across an equality of basis dimensions. -/
def castDim {Ω : Type*} [Fintype Ω] {p : FiniteProbabilityMass Ω}
    {m n : ℕ} (h : m = n)
    (E : CompleteFiniteOrthonormalEnsemble p m) :
    CompleteFiniteOrthonormalEnsemble p n := by
  cases h
  exact E

/--
Basis dimension `|left endpoint| - 1` for the square-padded projection block; the left and right
endpoints have the same cardinality.
-/
def projectionBlockSquarePadBasisDim (q m D : ℕ) [NeZero q] : ℕ :=
  Fintype.card (FiniteProbabilityMass.ProjectionPaddedBlockLeft q m D) - 1

/-- The fixed common padded endpoint types have equal cardinality. -/
theorem projectionBlockCommonSquarePad_completeBasisDim
    (q D : ℕ) [NeZero q] :
    Fintype.card (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) =
      Fintype.card (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) := by
  classical
  simp [FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft,
    FiniteProbabilityMass.ProjectionCommonPaddedBlockRight,
    FiniteProbabilityMass.ProjectionPaddedBlockRight, LongCodePoint,
    LongCodeValue, ZMod.card, mul_comm]

/-- Basis dimension `|left endpoint| - 1` for the common padded endpoint types. -/
def projectionBlockCommonSquarePadBasisDim (q D : ℕ) [NeZero q] : ℕ :=
  Fintype.card (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D) - 1

/--
Complete orthonormal bases (by Gram-Schmidt) of the left marginal of the square-padded projection
block, as a constant sequence indexed by the product coordinate.
-/
def projectionBlockSquarePadLeftBasisSeq
    (q m D : ℕ) [NeZero q] (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockSquarePadJointMass
              q m D ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        (projectionBlockSquarePadBasisDim q m D) := by
  classical
  intro i
  let p : FiniteProbabilityMass
      (FiniteProbabilityMass.ProjectionPaddedBlockLeft q m D ×
        FiniteProbabilityMass.ProjectionPaddedBlockRight q D) :=
    FiniteProbabilityMass.projectionBlockSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩
  have hpos :
      ∀ x : FiniteProbabilityMass.ProjectionPaddedBlockLeft q m D,
        0 < (FiniteProbabilityMass.marginalLeft p).weight x := by
    intro x
    simpa [p] using
      FiniteProbabilityMass.projectionBlockSquarePadJointMass_leftMarginal_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD x
  simpa [paperLeftMarginalSeq, projectionBlockSquarePadBasisDim, p] using
    FiniteBasis.completeFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalLeft p) hpos

/--
Complete orthonormal bases (by Gram-Schmidt) of the right marginal of the square-padded projection
block, as a constant sequence indexed by the product coordinate.
-/
def projectionBlockSquarePadRightBasisSeq
    (q m D : ℕ) [NeZero q] (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockSquarePadJointMass
              q m D ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        (projectionBlockSquarePadBasisDim q m D) := by
  classical
  intro i
  let p : FiniteProbabilityMass
      (FiniteProbabilityMass.ProjectionPaddedBlockLeft q m D ×
        FiniteProbabilityMass.ProjectionPaddedBlockRight q D) :=
    FiniteProbabilityMass.projectionBlockSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩
  have hpos :
      ∀ y : FiniteProbabilityMass.ProjectionPaddedBlockRight q D,
        0 < (FiniteProbabilityMass.marginalRight p).weight y := by
    intro y
    simpa [p] using
      FiniteProbabilityMass.projectionBlockSquarePadJointMass_rightMarginal_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD y
  let E :=
    FiniteBasis.completeFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalRight p) hpos
  have hdim :
      Fintype.card (FiniteProbabilityMass.ProjectionPaddedBlockRight q D) - 1 =
        projectionBlockSquarePadBasisDim q m D := by
    unfold projectionBlockSquarePadBasisDim
    rw [← FiniteProbabilityMass.projectionBlock_rectangularSquarePad_completeBasisDim
      q m D hmD]
  simpa [paperRightMarginalSeq, p] using
    castDim hdim E

/--
Mossel's Theorem 6.3 (MIST) for products of the square-padded projection block, with the
Gram-Schmidt bases: for `0 ≤ ρ < 1`, `m ≤ D` and `ε > 0` there is `0 < τ < 1/2` such that the
uniform two-function MIST conclusion holds with the block's atom lower bound and the correlation
bound `projectionBlockMistCorrelationBound q D ρ`.
-/
theorem projectionBlockSquarePad_mist_uniformBound_uniformPrefix_finiteBasis
    {q m D : ℕ} [NeZero q]
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion
        (fun _ : ℕ =>
          FiniteProbabilityMass.projectionBlockSquarePadJointMass
            q m D ρ ⟨hρ0, le_of_lt hρ1⟩)
        (projectionBlockSquarePadLeftBasisSeq q m D ρ hρ0 hρ1 hmD)
        (projectionBlockSquarePadRightBasisSeq q m D ρ hρ0 hρ1 hmD)
        (FiniteProbabilityMass.projectionBlockSquarePadMistAtomLower q m D ρ)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ)
        ε τ := by
  exact
    projectionBlockSquarePad_mist_uniformBound_uniformPrefix
      (q := q) (m := m) (D := D)
      (basisDim := projectionBlockSquarePadBasisDim q m D)
      hρ0 hρ1 hmD hε
      (projectionBlockSquarePadLeftBasisSeq q m D ρ hρ0 hρ1 hmD)
      (projectionBlockSquarePadRightBasisSeq q m D ρ hρ0 hρ1 hmD)

/--
Complete orthonormal basis (by Gram-Schmidt) of the left marginal of a projection block of size
`m ≤ D` transported to the common padded endpoint type.
-/
def projectionBlockCommonSquarePadLeftBasis
    (q m D : ℕ) [NeZero q] (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    CompleteFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalLeft
        (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
          q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD))
      (projectionBlockCommonSquarePadBasisDim q D) := by
  classical
  let p : FiniteProbabilityMass
      (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D ×
        FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) :=
    FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD
  have hpos :
      ∀ x : FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D,
        0 < (FiniteProbabilityMass.marginalLeft p).weight x := by
    intro x
    simpa [p] using
      FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass_leftMarginal_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD x
  simpa [projectionBlockCommonSquarePadBasisDim, p] using
    FiniteBasis.completeFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalLeft p) hpos

/--
Complete orthonormal basis (by Gram-Schmidt) of the right marginal of a projection block of size
`m ≤ D` transported to the common padded endpoint type.
-/
def projectionBlockCommonSquarePadRightBasis
    (q m D : ℕ) [NeZero q] (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    CompleteFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalRight
        (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
          q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD))
      (projectionBlockCommonSquarePadBasisDim q D) := by
  classical
  let p : FiniteProbabilityMass
      (FiniteProbabilityMass.ProjectionCommonPaddedBlockLeft q D ×
        FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) :=
    FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
      q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD
  have hpos :
      ∀ y : FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D,
        0 < (FiniteProbabilityMass.marginalRight p).weight y := by
    intro y
    simpa [p] using
      FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass_rightMarginal_weight_pos
        (q := q) (m := m) (D := D) hρ0 hρ1 hmD y
  let E :=
    FiniteBasis.completeFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.marginalRight p) hpos
  have hdim :
      Fintype.card (FiniteProbabilityMass.ProjectionCommonPaddedBlockRight q D) - 1 =
        projectionBlockCommonSquarePadBasisDim q D := by
    unfold projectionBlockCommonSquarePadBasisDim
    rw [← projectionBlockCommonSquarePad_completeBasisDim q D]
  simpa [paperRightMarginalSeq, p] using
    castDim hdim E

/--
Left bases for a sequence of common padded projection blocks of sizes `mSeq i ≤ D`: coordinate `i`
gets `projectionBlockCommonSquarePadLeftBasis` for size `mSeq i`.
-/
def projectionBlockCommonSquarePadLeftBasisSeq
    {q D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mSeq : ℕ → ℕ) (hmSeq : ∀ i : ℕ, mSeq i ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (fun i : ℕ =>
            FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
              q (mSeq i) D ρ ⟨hρ0, le_of_lt hρ1⟩ (hmSeq i)) i)
        (projectionBlockCommonSquarePadBasisDim q D) := by
  intro i
  change CompleteFiniteOrthonormalEnsemble
    (FiniteProbabilityMass.marginalLeft
      (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
        q (mSeq i) D ρ ⟨hρ0, le_of_lt hρ1⟩ (hmSeq i)))
    (projectionBlockCommonSquarePadBasisDim q D)
  exact
    projectionBlockCommonSquarePadLeftBasis
      q (mSeq i) D ρ hρ0 hρ1 (hmSeq i)

/--
Right bases for a sequence of common padded projection blocks of sizes `mSeq i ≤ D`: coordinate `i`
gets `projectionBlockCommonSquarePadRightBasis` for size `mSeq i`.
-/
def projectionBlockCommonSquarePadRightBasisSeq
    {q D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mSeq : ℕ → ℕ) (hmSeq : ∀ i : ℕ, mSeq i ≤ D) :
    ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (fun i : ℕ =>
            FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
              q (mSeq i) D ρ ⟨hρ0, le_of_lt hρ1⟩ (hmSeq i)) i)
        (projectionBlockCommonSquarePadBasisDim q D) := by
  intro i
  change CompleteFiniteOrthonormalEnsemble
    (FiniteProbabilityMass.marginalRight
      (FiniteProbabilityMass.projectionBlockCommonSquarePadJointMass
        q (mSeq i) D ρ ⟨hρ0, le_of_lt hρ1⟩ (hmSeq i)))
    (projectionBlockCommonSquarePadBasisDim q D)
  exact
    projectionBlockCommonSquarePadRightBasis
      q (mSeq i) D ρ hρ0 hρ1 (hmSeq i)

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
