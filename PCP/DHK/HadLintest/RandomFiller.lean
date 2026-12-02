import PCP.DHK.HadLintest.LineTestInverse
import PCP.DHK.PlotkinListBound
import PCP.DHK.Filler.HoeffdingMGF

/-!
# The plane-vs-point list bound with a random filler

The list-decoding bound for the plane-vs-point linearity test of Moshkovitz–Raz (MR), with the
filler word of the patching argument constructed by the random-function and Hoeffding argument of
`PCP.DHK.Filler.HoeffdingMGF` and the list size bounded by the Plotkin bound. The inverse theorem
is obtained from the BLR inequalities for all words, taken as the hypothesis
`BLRLinearityBounds`. That structure is uninhabited (its local lower bound fails for constant
nonzero words), so the results that assume it are vacuous; the homogeneous versions in
`PCP.DHK.HadLintest.RandomFillerFolded` assume the inequalities only for homogeneous words.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]

/--
Under `BLRLinearityBounds`, with `m > 0`, `m |F| log |F| ≤ |F^m|` and
`2 / |F| + 1 / |F| + 1 / √|F| ≤ 7 δ³`: for every oracle `A`, accepting while `f` disagrees with
every map of `heavyLinearCandidates f (δ³)` has probability at most `2δ`.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_BLRBounds_randomFiller
    (B : BLRLinearityBounds F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ))
    (hloss_fill :
      2 / (Fintype.card F : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)) ≤
        7 * δ ^ (3 : ℕ))
    (A : LinTestOracle F m) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) ≤
      2 * δ := by
  classical
  rcases exists_hadamardFillerData_of_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hN with
    ⟨Fill, hFill⟩
  let Inv := linTestInverseBLRContractOfBLRLinearityBounds
    (F := F) (m := m) B
  refine linTestOutside_heavyLinearCandidates_prob_le_two_delta
    (Inv := Inv) (Fill := Fill) f hδ_pos ?_ A
  rw [hFill]
  simp [Inv, linTestInverseBLRContractOfBLRLinearityBounds]
  simpa [one_div] using hloss_fill

/--
A `HadLintestCertificate` for the plane-vs-point test with the random filler and the Plotkin
heavy-list bound, under `BLRLinearityBounds`.

The quantitative hypotheses are `m |F| log |F| ≤ |F^m|` (for the random filler),
`2 / |F| + 1 / |F| + 1 / √|F| ≤ 7 δ³` (inverse-theorem loss plus filler agreement), and the
Plotkin condition `1 / |F| ≤ δ⁶ / 4`.
-/
def hadLintestCertificateOfBLRBounds_randomFiller_delta
    (B : BLRLinearityBounds F m)
    (f : HadAmbient F m → F) (A : LinTestOracle F m)
    {δ : ℝ}
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ))
    (hloss_fill :
      2 / (Fintype.card F : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)) ≤
        7 * δ ^ (3 : ℕ)) :
    HadLintestCertificate
      (K := F) (V := HadAmbient F m) (Rand := LinTestSample F m) := by
  classical
  let fillExists := exists_hadamardFillerData_of_inv_sqrt_field_card_bound
    (F := F) (m := m) hm hN
  let Fill := Classical.choose fillExists
  have hFill : Fill.agreementBound =
      1 / (Fintype.card F : ℝ) + 1 / Real.sqrt (Fintype.card F : ℝ) :=
    Classical.choose_spec fillExists
  let Inv := linTestInverseBLRContractOfBLRLinearityBounds
    (F := F) (m := m) B
  refine hadLintestCertificateOfLinearityInverse_delta
    (Inv := Inv) (Fill := Fill) f A hδ_pos ?_ ?_
  · rw [hFill]
    simp [Inv, linTestInverseBLRContractOfBLRLinearityBounds]
    simpa [one_div] using hloss_fill
  · exact heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
      (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta

/--
List form of `hadLintestCertificateOfBLRBounds_randomFiller_delta`: there is a list of at most
`⌈2 / δ³⌉` linear maps, depending only on `f`, such that for every oracle `A` accepting outside
the list has probability at most `2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller
    (B : BLRLinearityBounds F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ))
    (hloss_fill :
      2 / (Fintype.card F : ℝ) +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ)) ≤
        7 * δ ^ (3 : ℕ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  classical
  rcases exists_hadamardFillerData_of_inv_sqrt_field_card_bound
      (F := F) (m := m) hm hN with
    ⟨Fill, hFill⟩
  let Inv := linTestInverseBLRContractOfBLRLinearityBounds
    (F := F) (m := m) B
  refine exists_linearList_linTestOutside_prob_le_two_delta
    (Inv := Inv) (Fill := Fill) f hδ_pos ?_ ?_
  · rw [hFill]
    simp [Inv, linTestInverseBLRContractOfBLRLinearityBounds]
    simpa [one_div] using hloss_fill
  · exact heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
      (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta

set_option linter.unusedSectionVars false in
/--
If `1 / |F| ≤ δ³` and `1 / √|F| ≤ δ³`, then `2 / |F| + 1 / |F| + 1 / √|F| ≤ 7 δ³`.

For `δ = |F|^{-1/8}` both hypotheses are elementary comparisons; the conclusion is the loss
condition of the certificate theorems above.
-/
theorem randomFiller_loss_le_seven_delta_cube_of_inv_sqrt_le_delta_cube
    {δ : ℝ}
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ)) :
    2 / (Fintype.card F : ℝ) +
        (1 / (Fintype.card F : ℝ) +
          1 / Real.sqrt (Fintype.card F : ℝ)) ≤
      7 * δ ^ (3 : ℕ) := by
  have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt (Fintype.card F : ℝ) := by
    positivity
  have hδcube_nonneg : 0 ≤ δ ^ (3 : ℕ) := hsqrt_nonneg.trans hsqrt_delta
  calc
    2 / (Fintype.card F : ℝ) +
        (1 / (Fintype.card F : ℝ) +
          1 / Real.sqrt (Fintype.card F : ℝ))
        = 3 * (1 / (Fintype.card F : ℝ)) +
          1 / Real.sqrt (Fintype.card F : ℝ) := by
            ring
    _ ≤ 3 * δ ^ (3 : ℕ) + δ ^ (3 : ℕ) := by
          nlinarith
    _ ≤ 7 * δ ^ (3 : ℕ) := by
          nlinarith

/--
The list bound of
`exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller`, with the loss
condition replaced by the field-size comparisons `1 / |F| ≤ δ⁶ / 4`, `1 / |F| ≤ δ³` and
`1 / √|F| ≤ δ³`, which hold for `δ = |F|^{-1/8}` and `|F|` large.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller_fieldLosses
    (B : BLRLinearityBounds F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  exact exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller
    (F := F) (m := m) B f hm hδ_pos hfield_delta hN
    (randomFiller_loss_le_seven_delta_cube_of_inv_sqrt_le_delta_cube
      (F := F) hcard_delta hsqrt_delta)

end HadLintest

end

end PCP.DHK
