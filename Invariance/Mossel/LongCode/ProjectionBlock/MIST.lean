import Invariance.Mossel.MIST.Final
import Invariance.Mossel.LongCode.ProjectionBlock.Source

/-!
# Majority is Stablest for one projection block

This file instantiates the finite block/SVD form of the Majority is Stablest theorem (MIST,
Theorem 6.3 of Mossel, *Gaussian bounds for noise correlation of functions*) on the
one-coordinate projection block source. A projection edge decomposes over right coordinates into
blocks of the form

* `Y : ZMod q`, uniformly sampled;
* `X : (Fin m → ZMod q)`, whose coordinates are independent `ρ`-noisy copies of `Y`.

The file proves the finite-atom and maximal-correlation hypotheses for that block source and
then applies the finite MIST theorem to it.
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

/--
Atom parameter used when applying the MIST theorem to a projection block: the minimum of the
block atom lower bound `projectionBlockAtomLower q m ρ` and `1 / 2`. Theorem 6.3 assumes
`α ≤ 1 / 2`; the block atom lower bound is positive, so the minimum is still a positive atom
lower bound and lies in that range.
-/
def projectionBlockMistAtomLower (q m : ℕ) (ρ : ℝ) : ℝ :=
  min (projectionBlockAtomLower q m ρ) (1 / 2)

/-- The block MIST atom parameter is positive for `ρ < 1`. -/
theorem projectionBlockMistAtomLower_pos
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    0 < projectionBlockMistAtomLower q m ρ := by
  unfold projectionBlockMistAtomLower
  exact lt_min
    (projectionBlockAtomLower_pos (q := q) (m := m) hρ1)
    (by norm_num)

/-- The block MIST atom parameter is at most `1 / 2`. -/
theorem projectionBlockMistAtomLower_le_half
    (q m : ℕ) (ρ : ℝ) :
    projectionBlockMistAtomLower q m ρ ≤ 1 / 2 := by
  unfold projectionBlockMistAtomLower
  exact min_le_right _ _

/--
The size-`D` MIST atom parameter is valid for every smaller projection block.
This is the atom uniformity needed for bounded-multiplicity projection fibers.
-/
theorem projectionBlockMistAtomLower_le_of_le
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    projectionBlockMistAtomLower q D ρ ≤ projectionBlockMistAtomLower q m ρ := by
  unfold projectionBlockMistAtomLower
  exact min_le_min
    (projectionBlockAtomLower_le_of_le
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD)
    le_rfl

/--
The projection block law has the nonzero-atom lower bound `projectionBlockMistAtomLower q m ρ`
required by the MIST theorem.
-/
theorem projectionBlockJointMass_nonzeroAtomMassAtLeast_mistAtomLower
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    nonzeroAtomMassAtLeast
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (projectionBlockMistAtomLower q m ρ) := by
  intro xy _hxy
  exact (min_le_left _ _).trans
    (projectionBlockJointMass_atomMassAtLeast
      (q := q) (m := m) hρ0 hρ1 xy)

/--
Uniform nonzero-atom lower bound for every projection block whose size is at
most `D`.
-/
theorem projectionBlockJointMass_uniform_nonzeroAtomMassAtLeast_mistAtomLower
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    nonzeroAtomMassAtLeast
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (projectionBlockMistAtomLower q D ρ) := by
  intro xy _hxy
  exact (projectionBlockMistAtomLower_le_of_le
    (q := q) (m := m) (D := D) hρ0 hρ1 hmD).trans
    (projectionBlockJointMass_nonzeroAtomMassAtLeast_mistAtomLower
      (q := q) (m := m) hρ0 hρ1 xy _hxy)

/--
The maximal-correlation parameter `1 - α² / 2` supplied by the projection block atom bound `α`
through the Cheeger-type bound on maximal correlation.
-/
def projectionBlockMistCorrelationBound (q m : ℕ) (ρ : ℝ) : ℝ :=
  1 - projectionBlockAtomLower q m ρ ^ (2 : ℕ) / 2

/-- The projection block MIST correlation parameter is nonnegative. -/
theorem projectionBlockMistCorrelationBound_nonneg
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ projectionBlockMistCorrelationBound q m ρ := by
  have hα0 : 0 ≤ projectionBlockAtomLower q m ρ :=
    le_of_lt (projectionBlockAtomLower_pos (q := q) (m := m) hρ1)
  have hα :
      nonzeroAtomMassAtLeast
        (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
        (projectionBlockAtomLower q m ρ) :=
    (projectionBlockJointMass_atomMassAtLeast
      (q := q) (m := m) hρ0 (le_of_lt hρ1)).nonzero
  simpa [projectionBlockMistCorrelationBound] using
    one_sub_atomSqDivTwo_nonneg_of_nonzeroAtomMassAtLeast
      hα0 hα

/-- The projection block MIST correlation parameter is strictly below one. -/
theorem projectionBlockMistCorrelationBound_lt_one
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    projectionBlockMistCorrelationBound q m ρ < 1 := by
  simpa [projectionBlockMistCorrelationBound] using
    projectionBlockJointMass_correlationBound_lt_one
      (q := q) (m := m) hρ1

/-- The projection block law has maximal correlation bounded by the MIST parameter. -/
theorem projectionBlockJointMass_mist_maxCorrelationAtMost
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
      (projectionBlockMistCorrelationBound q m ρ) := by
  simpa [projectionBlockMistCorrelationBound] using
    projectionBlockJointMass_maxCorrelationAtMost
      (q := q) (m := m) hρ0 hρ1

/--
Uniform maximal-correlation bound for every projection block whose size is at
most `D`, using the size-`D` MIST correlation parameter.
-/
theorem projectionBlockJointMass_uniform_mist_maxCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
      (projectionBlockMistCorrelationBound q D ρ) := by
  simpa [projectionBlockMistCorrelationBound] using
    projectionBlockJointMass_uniform_maxCorrelationAtMost
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD

/-- One-answer-fiber Borell benchmark for bounded projection blocks. -/
def projectionBlockMistFiberBenchmark (q D : ℕ) (ρ : ℝ) : ℝ :=
  stabThrMax₂ (projectionBlockMistCorrelationBound q D ρ) (1 / q) (1 / q)

/-- Partition-level Borell benchmark obtained by summing over `q` answer fibers. -/
def projectionBlockMistPartitionBenchmark (q D : ℕ) (ρ : ℝ) : ℝ :=
  (q : ℝ) * projectionBlockMistFiberBenchmark q D ρ

end FiniteProbabilityMass

namespace CompleteFiniteOrthonormalEnsemble

/--
Projection-block instance of the finite block/SVD form of the MIST theorem.

This is the statement used for each bounded projection fiber once the fiber is viewed as a
single correlated block. The orthonormal ensembles are explicit inputs, as in the finite MIST
theorem.
-/
theorem projectionBlock_mist_uniformPrefix
    {q blockDim basisDim : ℕ} [NeZero q]
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockJointMass
              q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockJointMass
              q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion
        (fun _ : ℕ =>
          FiniteProbabilityMass.projectionBlockJointMass
            q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩)
        EX EY
        (FiniteProbabilityMass.projectionBlockMistAtomLower q blockDim ρ)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q blockDim ρ)
        ε τ := by
  let PXY : ℕ →
      FiniteProbabilityMass (LongCodePoint q blockDim × LongCodeValue q) :=
    fun _ : ℕ =>
      FiniteProbabilityMass.projectionBlockJointMass
        q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩
  have hα0 :
      0 < FiniteProbabilityMass.projectionBlockMistAtomLower q blockDim ρ :=
    FiniteProbabilityMass.projectionBlockMistAtomLower_pos
      (q := q) (m := blockDim) hρ1
  have hαhalf :
      FiniteProbabilityMass.projectionBlockMistAtomLower q blockDim ρ ≤ 1 / 2 :=
    FiniteProbabilityMass.projectionBlockMistAtomLower_le_half q blockDim ρ
  have hρstar0 :
      0 ≤ FiniteProbabilityMass.projectionBlockMistCorrelationBound
        q blockDim ρ :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_nonneg
      (q := q) (m := blockDim) hρ0 hρ1
  have hρstar1 :
      FiniteProbabilityMass.projectionBlockMistCorrelationBound
        q blockDim ρ < 1 :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_lt_one
      (q := q) (m := blockDim) hρ1
  have hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast
        (PXY i)
        (FiniteProbabilityMass.projectionBlockMistAtomLower q blockDim ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlockJointMass_nonzeroAtomMassAtLeast_mistAtomLower
        (q := q) (m := blockDim) hρ0 (le_of_lt hρ1)
  have hmax : ∀ i : ℕ,
      FiniteProbabilityMass.maxCorrelationAtMost
        (PXY i)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q blockDim ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlockJointMass_mist_maxCorrelationAtMost
        (q := q) (m := blockDim) hρ0 hρ1
  simpa [PXY] using
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (PXY := PXY) EX EY hα0 hαhalf hρstar0 hρstar1 hε hatom hmax

/--
`D`-uniform projection-block instance of the finite block/SVD form of the MIST theorem.

This is the bounded-fiber Gaussian bound that the finite MIST theorem gives for a fixed
rectangular block law, once compatible complete one-coordinate bases are supplied as hypotheses.
Applying it to arbitrary projection fibers requires a rectangular or padded product basis, so
that no square basis dimension has to be imposed.
-/
theorem projectionBlock_mist_uniformBound_uniformPrefix
    {q blockDim D basisDim : ℕ} [NeZero q]
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : blockDim ≤ D) (hε : 0 < ε)
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockJointMass
              q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (fun _ : ℕ =>
            FiniteProbabilityMass.projectionBlockJointMass
              q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩) i)
        basisDim) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧
      MistPaperUniformTwoFunctionConclusion
        (fun _ : ℕ =>
          FiniteProbabilityMass.projectionBlockJointMass
            q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩)
        EX EY
        (FiniteProbabilityMass.projectionBlockMistAtomLower q D ρ)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ)
        ε τ := by
  let PXY : ℕ →
      FiniteProbabilityMass (LongCodePoint q blockDim × LongCodeValue q) :=
    fun _ : ℕ =>
      FiniteProbabilityMass.projectionBlockJointMass
        q blockDim ρ ⟨hρ0, le_of_lt hρ1⟩
  have hα0 :
      0 < FiniteProbabilityMass.projectionBlockMistAtomLower q D ρ :=
    FiniteProbabilityMass.projectionBlockMistAtomLower_pos
      (q := q) (m := D) hρ1
  have hαhalf :
      FiniteProbabilityMass.projectionBlockMistAtomLower q D ρ ≤ 1 / 2 :=
    FiniteProbabilityMass.projectionBlockMistAtomLower_le_half q D ρ
  have hρstar0 :
      0 ≤ FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_nonneg
      (q := q) (m := D) hρ0 hρ1
  have hρstar1 :
      FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ < 1 :=
    FiniteProbabilityMass.projectionBlockMistCorrelationBound_lt_one
      (q := q) (m := D) hρ1
  have hatom : ∀ i : ℕ,
      FiniteProbabilityMass.nonzeroAtomMassAtLeast
        (PXY i)
        (FiniteProbabilityMass.projectionBlockMistAtomLower q D ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlockJointMass_uniform_nonzeroAtomMassAtLeast_mistAtomLower
        (q := q) (m := blockDim) (D := D) hρ0 (le_of_lt hρ1) hmD
  have hmax : ∀ i : ℕ,
      FiniteProbabilityMass.maxCorrelationAtMost
        (PXY i)
        (FiniteProbabilityMass.projectionBlockMistCorrelationBound q D ρ) := by
    intro i
    exact
      FiniteProbabilityMass.projectionBlockJointMass_uniform_mist_maxCorrelationAtMost
        (q := q) (m := blockDim) (D := D) hρ0 hρ1 hmD
  simpa [PXY] using
    mossel_thm_MIST_paper_orderedHybrid_finiteAtom_nonneg_uniformPrefix
      (PXY := PXY) EX EY hα0 hαhalf hρstar0 hρstar1 hε hatom hmax

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
