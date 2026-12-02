import PCP.DHK.HadLintest.CoordinateFolded
import PCP.DHK.HadLintest.RandomFillerConcrete

/-!
# List bound for the plane-vs-point test on homogeneous words

The list-decoding bound of DHK Lemma 6.11 (Dinur–Harsha–Kindler, subspace-vs-point linearity
test) for homogeneous words, with both of its inputs constructed: the folded inverse theorem is
`foldedLinTestInverseBLRContract` (from the homogeneous plane BLR lower bound), and the filler is
the first-nonzero-coordinate projective random filler. The remaining hypotheses are on the field
size: `1 / |F| ≤ δ⁸ / 16` and a lower bound on the number of coordinate directions.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

/--
DHK Lemma 6.11 for a homogeneous word `f` on `F^m`, `m > 0`: if `0 < δ ≤ 1`,
`1 / |F| ≤ δ⁸ / 16` and `m |F| log |F|` is at most the number of coordinate directions, then
there is a list of at most `⌈2 / δ³⌉` linear maps such that, for every plane oracle `A`,
accepting while `f` disagrees with every listed map at the queried point has probability at most
`2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_foldedConcrete_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  classical
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, hcard_delta, hsqrt_delta⟩
  rcases exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hDir with
    ⟨Fill, hfill, hFill⟩
  refine
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
      (Inv := foldedLinTestInverseBLRContract (F := F) m)
      (Fill := Fill) (f := f)
      hf hfill hδ_pos ?_ ?_
  · rw [hFill]
    have hInv_loss :
        (foldedLinTestInverseBLRContract (F := F) m).loss ≤
          2 / (Fintype.card F : ℝ) := by
      dsimp [foldedLinTestInverseBLRContract,
        foldedLinTestInverseBLRContractOfLocalLower,
        foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds]
      rfl
    calc
      (foldedLinTestInverseBLRContract (F := F) m).loss +
          (1 / (Fintype.card (HadAmbient F m) : ℝ) +
            (1 / (Fintype.card F : ℝ) +
              1 / Real.sqrt (Fintype.card F : ℝ)))
          ≤
            2 / (Fintype.card F : ℝ) +
              (1 / (Fintype.card (HadAmbient F m) : ℝ) +
                (1 / (Fintype.card F : ℝ) +
                  1 / Real.sqrt (Fintype.card F : ℝ))) := by
              nlinarith
      _ ≤ 7 * δ ^ (3 : ℕ) :=
            foldedHomogeneousCoordinateRandomFiller_loss_le_seven_delta_cube
              (F := F) (m := m) hm hcard_delta hsqrt_delta
  · exact heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
      (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta

end HadLintest

end

end PCP.DHK
