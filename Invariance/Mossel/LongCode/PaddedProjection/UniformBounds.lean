import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap

/-!
# Uniform atom and correlation bounds for common-padded projection blocks

The blocks of the common-padded projection source correspond to fibers of different sizes `m ≤ D`.
This file gives atom and maximal-correlation bounds that hold for all of them at once: the atom
parameter `projectionBlockCommonSquarePadUniformAtomLower q D ρ` (the minimum over `m ≤ D` of the
square-padded atom parameters) and the correlation bound
`projectionBlockMistCorrelationBound q D ρ`.
-/

namespace Invariance.Mossel


open scoped BigOperators

noncomputable section

namespace FiniteProbabilityMass

/--
Uniform atom parameter for all common-padded projection blocks with fiber size at most `D`: the
minimum of the square-padded atom parameters `projectionBlockSquarePadMistAtomLower q m D ρ` over
`m ≤ D`.
-/
def projectionBlockCommonSquarePadUniformAtomLower
    (q D : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  (Finset.univ.image
      (fun m : Fin (D + 1) =>
        projectionBlockSquarePadMistAtomLower q m D ρ)).min'
    (by
      classical
      exact Finset.image_nonempty.mpr Finset.univ_nonempty)

theorem projectionBlockCommonSquarePadUniformAtomLower_mem_range
    (q D : ℕ) [NeZero q] (ρ : ℝ) :
    projectionBlockCommonSquarePadUniformAtomLower q D ρ ∈
      Finset.univ.image
        (fun m : Fin (D + 1) =>
          projectionBlockSquarePadMistAtomLower q m D ρ) := by
  classical
  unfold projectionBlockCommonSquarePadUniformAtomLower
  exact Finset.min'_mem _ _

/-- The uniform common-padded atom parameter is positive. -/
theorem projectionBlockCommonSquarePadUniformAtomLower_pos
    {q D : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    0 < projectionBlockCommonSquarePadUniformAtomLower q D ρ := by
  classical
  rcases Finset.mem_image.mp
      (projectionBlockCommonSquarePadUniformAtomLower_mem_range q D ρ) with
    ⟨m, _hm, hm_eq⟩
  rw [← hm_eq]
  exact projectionBlockSquarePadMistAtomLower_pos (q := q) (m := m) (D := D) hρ1

/-- The uniform common-padded atom parameter is at most `1/2`. -/
theorem projectionBlockCommonSquarePadUniformAtomLower_le_half
    (q D : ℕ) [NeZero q] (ρ : ℝ) :
    projectionBlockCommonSquarePadUniformAtomLower q D ρ ≤ 1 / 2 := by
  classical
  rcases Finset.mem_image.mp
      (projectionBlockCommonSquarePadUniformAtomLower_mem_range q D ρ) with
    ⟨m, _hm, hm_eq⟩
  rw [← hm_eq]
  exact projectionBlockSquarePadMistAtomLower_le_half q m D ρ

/-- The uniform atom parameter is at most the square-padded atom parameter for each `m ≤ D`. -/
theorem projectionBlockCommonSquarePadUniformAtomLower_le_squarePad
    {q m D : ℕ} [NeZero q] {ρ : ℝ} (hmD : m ≤ D) :
    projectionBlockCommonSquarePadUniformAtomLower q D ρ
      ≤ projectionBlockSquarePadMistAtomLower q m D ρ := by
  classical
  unfold projectionBlockCommonSquarePadUniformAtomLower
  exact Finset.min'_le _
    (projectionBlockSquarePadMistAtomLower q m D ρ)
    (by
      refine Finset.mem_image.mpr ?_
      exact ⟨⟨m, Nat.lt_succ_of_le hmD⟩, by simp, rfl⟩)

/--
Every coordinate of a common-padded projection-fiber source has the uniform
nonzero atom lower bound.
-/
theorem projectionFiberCommonPaddedPXY_uniformAtomLower
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (i : ℕ) :
    nonzeroAtomMassAtLeast
      (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
        q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult i)
      (projectionBlockCommonSquarePadUniformAtomLower q D ρ) := by
  classical
  let m := ProjectionPaddedProductOverlap.projectionFiberSizeSeq π i
  have hmD : m ≤ D :=
    ProjectionPaddedProductOverlap.projectionFiberSizeSeq_le π hmult i
  have hblock :
      nonzeroAtomMassAtLeast
        (projectionBlockCommonSquarePadJointMass
          q m D ρ ⟨hρ0, le_of_lt hρ1⟩ hmD)
        (projectionBlockSquarePadMistAtomLower q m D ρ) :=
    projectionBlock_commonSquarePad_atomLower
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD
  have hle :
      projectionBlockCommonSquarePadUniformAtomLower q D ρ
        ≤ projectionBlockSquarePadMistAtomLower q m D ρ :=
    projectionBlockCommonSquarePadUniformAtomLower_le_squarePad
      (q := q) (m := m) (D := D) hmD
  intro z hz
  exact hle.trans (by
    simpa [ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY, m]
      using hblock z hz)

/--
Every coordinate of a common-padded projection-fiber source has maximal
correlation at most the uniform size-`D` projection-block parameter.
-/
theorem projectionFiberCommonPaddedPXY_maxCorrelationAtMost
    {q RL N D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (π : Fin RL → Fin (N + 1))
    (hmult : ∀ j : Fin (N + 1), Fintype.card (ProjectionFiber π j) ≤ D)
    (i : ℕ) :
    maxCorrelationAtMost
      (ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY
        q RL N D ρ ⟨hρ0, le_of_lt hρ1⟩ π hmult i)
      (projectionBlockMistCorrelationBound q D ρ) := by
  classical
  let m := ProjectionPaddedProductOverlap.projectionFiberSizeSeq π i
  have hmD : m ≤ D :=
    ProjectionPaddedProductOverlap.projectionFiberSizeSeq_le π hmult i
  simpa [ProjectionPaddedProductOverlap.projectionFiberCommonPaddedPXY, m] using
    projectionBlock_commonSquarePad_maxCorrelationAtMost
      (q := q) (m := m) (D := D) hρ0 hρ1 hmD

end FiniteProbabilityMass

end

end Invariance.Mossel
