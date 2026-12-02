import PCP.DHK.HadLintest.RandomFillerFolded
import PCP.DHK.Filler.CoordinateRandom

/-!
# Folded linearity-test list bound with coordinate homogeneous fillers

This file removes the homogeneous-filler hypothesis from the folded list bound of the Hadamard
linearity test (`HadLintest`) by constructing the filler from the first-nonzero-coordinate
section (`exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound`). Given
an inverse BLR bound `Inv : FoldedLinTestInverseBLRContract F m` with loss at most `2/|F|`, a
homogeneous word `f` has a list of at most `⌈2/δ³⌉` linear functions such that, for every
oracle, the test accepts while `f` is outside the list with probability at most `2δ`.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]
variable [Fintype Fˣ]

omit [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/-- In positive dimension, `|F| ≤ |F^m|`. -/
theorem card_field_le_card_hadAmbient_of_pos (hm : 0 < m) :
    Fintype.card F ≤ Fintype.card (HadAmbient F m) := by
  rw [card_hadAmbient]
  have hbase : 1 ≤ Fintype.card F := Fintype.card_pos
  have hm1 : 1 ≤ m := Nat.succ_le_iff.mpr hm
  calc
    Fintype.card F = Fintype.card F ^ (1 : ℕ) := by simp
    _ ≤ Fintype.card F ^ m := pow_le_pow_right' hbase hm1

omit [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/-- In positive dimension, the mass `1 / |F^m|` of the origin is at most `1 / |F|`. -/
theorem inv_card_hadAmbient_le_inv_card_field_of_pos (hm : 0 < m) :
    1 / (Fintype.card (HadAmbient F m) : ℝ) ≤
      1 / (Fintype.card F : ℝ) := by
  have hcard := card_field_le_card_hadAmbient_of_pos (F := F) (m := m) hm
  have hpos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hcard)

omit [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] [Fintype Fˣ] in
/--
If `1/|F| ≤ δ³` and `1/√|F| ≤ δ³`, then
`2/|F| + (1/|F^m| + (1/|F| + 1/√|F|)) ≤ 7δ³` in positive dimension.
-/
theorem foldedHomogeneousCoordinateRandomFiller_loss_le_seven_delta_cube
    {δ : ℝ} (hm : 0 < m)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ)) :
    2 / (Fintype.card F : ℝ) +
        (1 / (Fintype.card (HadAmbient F m) : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ))) ≤
      7 * δ ^ (3 : ℕ) := by
  have hambient_delta :
      1 / (Fintype.card (HadAmbient F m) : ℝ) ≤ δ ^ (3 : ℕ) :=
    (inv_card_hadAmbient_le_inv_card_field_of_pos (F := F) (m := m) hm).trans
      hcard_delta
  have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt (Fintype.card F : ℝ) := by
    positivity
  have hδcube_nonneg : 0 ≤ δ ^ (3 : ℕ) := hsqrt_nonneg.trans hsqrt_delta
  calc
    2 / (Fintype.card F : ℝ) +
        (1 / (Fintype.card (HadAmbient F m) : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)))
        = 3 * (1 / (Fintype.card F : ℝ)) +
            1 / (Fintype.card (HadAmbient F m) : ℝ) +
              1 / Real.sqrt (Fintype.card F : ℝ) := by
            ring
    _ ≤ 3 * δ ^ (3 : ℕ) + δ ^ (3 : ℕ) + δ ^ (3 : ℕ) := by
            nlinarith
    _ ≤ 7 * δ ^ (3 : ℕ) := by
            nlinarith

/--
Folded linearity-test list bound: for a homogeneous word `f`, `δ > 0`, `1/|F| ≤ δ⁶/4`,
`1/|F| ≤ δ³`, `1/√|F| ≤ δ³`, `m |F| log |F| ≤ |CoordinateDirection F m|` and inverse BLR loss at
most `2/|F|`, there is a list of at most `⌈2/δ³⌉` linear functions such that for every oracle
`A` the probability of accepting with `f` outside the list is at most `2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_coordinateHomogeneousRandomFiller
    (Inv : FoldedLinTestInverseBLRContract F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hDir :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hInv_loss : Inv.loss ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  classical
  rcases exists_homogeneousHadamardFillerData_of_coordinate_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hDir with
    ⟨Fill, hfill, hFill⟩
  refine
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
      (Inv := Inv) (Fill := Fill) (f := f)
      hf hfill hδ_pos ?_ ?_
  · rw [hFill]
    calc
      Inv.loss +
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

/--
The same list bound under the single field-size condition `1/|F| ≤ δ⁸/16` (with `0 < δ ≤ 1`).
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_coordinateHomogeneousRandomFiller_fieldPowerBudget
    (Inv : FoldedLinTestInverseBLRContract F m)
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
        (Fintype.card (CoordinateDirection F m) : ℝ))
    (hInv_loss : Inv.loss ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, hcard_delta, hsqrt_delta⟩
  exact
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_coordinateHomogeneousRandomFiller
      (Inv := Inv) (f := f) hf hm hδ_pos hfield_delta hcard_delta
      hsqrt_delta hDir hInv_loss

end HadLintest

end

end PCP.DHK
