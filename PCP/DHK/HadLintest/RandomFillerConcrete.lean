import PCP.DHK.BLR.Plane.FinalLower
import PCP.DHK.HadLintest.RandomFillerFolded

/-!
# Plane-vs-point list bound on homogeneous words with the folded inverse theorem

The list-decoding bound for the plane-vs-point linearity test of Moshkovitz–Raz on homogeneous
words, with the folded inverse theorem supplied by `foldedLinTestInverseBLRContract`, which comes
from the projective two-dimensional BLR lower bound of `PCP.DHK.BLR.Plane.FinalLower`. The
homogeneous filler remains a hypothesis here.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]

/--
For a homogeneous word `f` and a homogeneous filler with agreement bound `1 / |F| + 1 / √|F|`, if
`0 < δ ≤ 1` and `1 / |F| ≤ δ⁸ / 16`, there is a list of at most `⌈2 / δ³⌉` linear maps such that
for every oracle `A` accepting outside the list has probability at most `2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_homogeneousRandomFiller_fieldPowerBudget
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hfill : HomogeneousWord Fill.filler)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hFill :
      Fill.agreementBound =
        1 / (Fintype.card F : ℝ) +
          1 / Real.sqrt (Fintype.card F : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  exact
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_homogeneousRandomFiller_fieldPowerBudget
      (Inv := foldedLinTestInverseBLRContract (F := F) m)
      (Fill := Fill) (f := f)
      hf hfill hδ_pos hδ_le_one hfield_power hFill
      (by
        dsimp [foldedLinTestInverseBLRContract,
          foldedLinTestInverseBLRContractOfLocalLower,
          foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds]
        rfl)

end HadLintest

end

end PCP.DHK
