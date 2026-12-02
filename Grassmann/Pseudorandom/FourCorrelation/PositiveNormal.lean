import Grassmann.Pseudorandom.Basis26.Construction
import Grassmann.Pseudorandom.Eq30.TradedCorrelationBound

/-!
# Theorem 2.15 in the positive normal-form case

This file proves the four-correlation bound of Theorem 2.15 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), in the case `0 < idx` where
every rowspace of `A` lies in the span of the other three. The rows are put in the Section 5
normal form with basis (26) (`Basis26.exists_normalForm`), the equation-(30) bound is applied to
the normal-form correlation, and the result is transported back first to the correlation in
coordinates of the generated row span and then to the original level correlation.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Theorem 2.15 in coordinates of the generated row span, positive normal-form case: if
`0 < idx`, `2 * idx ≤ l`, `F` is a basis-invariant `0/1`-valued `(idx, eps)`-pseudorandom
function and each rowspace of `A` lies in the span of the other three, then
`|generatedSpanCorrelation F idx A| ≤ 2^(7 * idx^3) * E[(F^{=idx})^2] * eps / 2^(dim * l)`. -/
theorem FourCorrelation.generatedSpanCorrelation_bound
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) {eps : ℝ} (heps : 0 ≤ eps)
    (hpr : HPseudorandom F idx.1 eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hidxPos : 0 < idx.1) (hregime : 2 * idx.1 ≤ l)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    |MainTheorem.Boundary.generatedSpanCorrelation F idx A| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  classical
  obtain ⟨data, hb⟩ := Basis26.exists_normalForm A hidxPos hnormal
  have hidxlt : idx.1 < l := by omega
  -- The equation-(30) bound, with Term₁ bounded through the shared-role change of variables
  -- of `Grassmann.Pseudorandom.Lemma72.TradedTermOneIdentification`.
  have hnormalBound :=
    MainTheorem.Eq30.normalFormCorrelation_abs_le_finalBoundTraded
      data hnormal hb B hB F hBasis h01 heps hpr hidxlt
  apply MainTheorem.Boundary.generatedSpanCorrelation_bound_of_commonAmbient_bound
    hBasis idx A data.HN.normalForm.C data.HN.normalForm.rowSpace_eq
  simpa [MainTheorem.Eq30.normalFormCorrelation, FourWiseScalar.finalBound,
    MainTheorem.Boundary.fourierLevelSqMass] using hnormalBound

/-- Theorem 2.15 at an exact level, positive normal-form case: under the hypotheses of
`FourCorrelation.generatedSpanCorrelation_bound`, the four-correlation of the zoom-level table is
at most `2^(7 * idx^3) * E[(F^{=idx})^2] * eps / 2^(dim * l)`. -/
theorem FourCorrelation.positiveNormalLevelCorrelation_bound
    {l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin l) V → ℝ} (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1)
    (idx : Fin (l + 1)) {eps : ℝ} (heps : 0 ≤ eps)
    (hpr : HPseudorandom F idx.1 eps)
    (A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l))
    (hidxPos : 0 < idx.1) (hregime : 2 * idx.1 ≤ l)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    |Probability.avg (fun x : HVertex (Fin l) V =>
      ∏ s : Fin 4,
        theorem213ZoomLevelTable F idx
          (tupleLinearMapAction
            ((A s : FullRowRankMap (Fin idx.1) (Fin l)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin l → F2)) x))| ≤
      ((2 : ℝ) ^ (7 * idx.1 ^ 3) *
          Probability.avg (fun x : HVertex (Fin l) V => (fourierLevel B F idx.1 x) ^ 2) *
            eps) /
        (2 : ℝ) ^ (FullRowRankMap.fourRowSpaceDim A * l) := by
  change |MainTheorem.Boundary.levelCorrelation F idx A| ≤ _
  exact MainTheorem.Boundary.levelCorrelation_bound_of_generatedSpanCorrelation_bound
    F idx A
    (FourCorrelation.generatedSpanCorrelation_bound
      B hB hBasis h01 idx heps hpr A hidxPos hregime hnormal)

end Grassmann.Pseudorandom
