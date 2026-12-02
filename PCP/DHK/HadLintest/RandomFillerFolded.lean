import PCP.DHK.HadLintest.FoldedPatching
import PCP.DHK.HadLintest.FieldPowerBudget

/-!
# Plane-vs-point list bound on homogeneous words with an explicit filler

The list-decoding bound for the plane-vs-point linearity test of Moshkovitz–Raz on homogeneous
words, from the folded inverse theorem `FoldedLinTestInverseBLRContract` and a filler word given
as a hypothesis together with `HomogeneousWord Fill.filler`. The random-function filler of
`PCP.DHK.HadLintest.RandomFiller` is not homogeneous, so it cannot be used here;
`PCP.DHK.HadLintest.CoordinateFolded` supplies a homogeneous filler by the
first-nonzero-coordinate projective construction.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]

/--
For a homogeneous word `f` and a homogeneous filler with `Inv.loss + Fill.agreementBound ≤ 7 δ³`,
accepting while `f` disagrees with every map of `heavyLinearCandidates f (δ³)` has probability at
most `2δ`, for every oracle `A`. This is the homogeneous analogue of
`linTestOutside_heavyLinearCandidates_prob_le_two_delta`.
-/
theorem linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
    (Inv : FoldedLinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hfill : HomogeneousWord Fill.filler)
    (hδ_pos : 0 < δ)
    (hloss_fill : Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ))
    (A : LinTestOracle F m) :
    linTestOutsideListAcceptProb f A (heavyLinearCandidates f (δ ^ (3 : ℕ))) ≤
      2 * δ := by
  refine linTestOutside_heavyLinearCandidates_prob_le_of_folded_inverse_and_filler
    (Inv := Inv) (Fill := Fill) (f := f) (A := A)
    (ε := 2 * δ) (τ := δ ^ (3 : ℕ))
    hf hfill ?_ ?_ ?_
  · positivity
  · nlinarith [hloss_fill]
  · have hδcube_pos : 0 < δ ^ (3 : ℕ) := by positivity
    nlinarith [hloss_fill, hδcube_pos]

/--
List form of
`linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler`:
if moreover the heavy list at threshold `δ³` has at most `2 / δ³` elements, there is a list of at most `⌈2 / δ³⌉` linear maps, independent of the oracle, such that
for every oracle `A` accepting outside the list has probability at most `2δ`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
    (Inv : FoldedLinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hfill : HomogeneousWord Fill.filler)
    (hδ_pos : 0 < δ)
    (hloss_fill : Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ))
    (hcard :
      ((heavyLinearCandidates f (δ ^ (3 : ℕ))).card : ℝ) ≤
        2 / δ ^ (3 : ℕ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  classical
  let candidatesFinset : Finset (HadAmbient F m →ₗ[F] F) :=
    heavyLinearCandidates f (δ ^ (3 : ℕ))
  let candidates : List (HadAmbient F m →ₗ[F] F) := candidatesFinset.toList
  refine ⟨candidates, ?_, ?_⟩
  · have hlen_real :
        (candidates.length : ℝ) ≤ 2 / δ ^ (3 : ℕ) := by
      simpa [candidates, candidatesFinset] using hcard
    have hceil : 2 / δ ^ (3 : ℕ) ≤
        (Nat.ceil (2 / δ ^ (3 : ℕ)) : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast hlen_real.trans hceil
  · intro A
    rw [linTestOutsideListAcceptProbFromList_toList]
    exact
      linTestOutside_heavyLinearCandidates_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
        (Inv := Inv) (Fill := Fill) (f := f)
        hf hfill hδ_pos hloss_fill A

/--
The list bound for homogeneous words when the inverse loss is at most `2 / |F|` and the filler
agreement bound is `1 / |F| + 1 / √|F|`, under the field-size comparisons `1 / |F| ≤ δ⁶ / 4`
(the Plotkin condition for the list size), `1 / |F| ≤ δ³` and `1 / √|F| ≤ δ³`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_homogeneousRandomFiller
    (Inv : FoldedLinTestInverseBLRContract F m)
    (Fill : HadamardFillerData F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hf : HomogeneousWord f)
    (hfill : HomogeneousWord Fill.filler)
    (hδ_pos : 0 < δ)
    (hfield_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4)
    (hcard_delta : 1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hsqrt_delta : 1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ))
    (hFill :
      Fill.agreementBound =
        1 / (Fintype.card F : ℝ) +
          1 / Real.sqrt (Fintype.card F : ℝ))
    (hInv_loss : Inv.loss ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  have hloss_fill :
      Inv.loss + Fill.agreementBound ≤ 7 * δ ^ (3 : ℕ) := by
    rw [hFill]
    have hsqrt_nonneg : 0 ≤ 1 / Real.sqrt (Fintype.card F : ℝ) := by
      positivity
    have hδcube_nonneg : 0 ≤ δ ^ (3 : ℕ) := hsqrt_nonneg.trans hsqrt_delta
    calc
      Inv.loss +
          (1 / (Fintype.card F : ℝ) +
            1 / Real.sqrt (Fintype.card F : ℝ))
          ≤ 2 / (Fintype.card F : ℝ) +
              (1 / (Fintype.card F : ℝ) +
                1 / Real.sqrt (Fintype.card F : ℝ)) := by
            nlinarith
      _ ≤ 7 * δ ^ (3 : ℕ) :=
            randomFiller_loss_le_seven_delta_cube_of_inv_sqrt_le_delta_cube
              (F := F) hcard_delta hsqrt_delta
  exact
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_and_homogeneous_filler
      (Inv := Inv) (Fill := Fill) (f := f)
      hf hfill hδ_pos hloss_fill
      (heavyLinearCandidates_card_le_two_div_delta_cube_finiteField
        (K := F) (V := HadAmbient F m) f hδ_pos hfield_delta)

/--
The same list bound under the single condition `1 / |F| ≤ δ⁸ / 16` with `0 < δ ≤ 1`, which
implies the three field-size comparisons and holds for `δ` of order `|F|^{-1/8}` (for instance
`δ = 2 |F|^{-1/8}` when `|F| ≥ 256`).
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_homogeneousRandomFiller_fieldPowerBudget
    (Inv : FoldedLinTestInverseBLRContract F m)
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
          1 / Real.sqrt (Fintype.card F : ℝ))
    (hInv_loss : Inv.loss ≤ 2 / (Fintype.card F : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, hcard_delta, hsqrt_delta⟩
  exact
    exists_linearList_linTestOutside_prob_le_two_delta_of_folded_inverse_homogeneousRandomFiller
      (Inv := Inv) (Fill := Fill) (f := f)
      hf hfill hδ_pos hfield_delta hcard_delta hsqrt_delta hFill hInv_loss

end HadLintest

end

end PCP.DHK
