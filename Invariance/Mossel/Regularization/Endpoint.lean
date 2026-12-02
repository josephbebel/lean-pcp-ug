import Invariance.Mossel.MIST.Recursive.LowInfluence
import Invariance.Mossel.ARIT.IndependentLowInfluence
import Invariance.Mossel.Regularization.Envelope

/-!
# Bounds from regularized envelopes

The regularization process in the proof of Proposition 1.16 of Mossel, "Gaussian bounds for
noise correlation of functions", replaces a list of `[0,1]`-valued functions `F` by a lower
envelope `Lower ≤ F` and an upper envelope `F ≤ Upper` of low influence. This file proves the
last step of that proof (after Lemma 6.10): if a two-function bound holds below the influence
threshold, then `E[∏ F]` lies between the recursive Gaussian threshold profiles
`stabThrMinList` and `stabThrMaxList` of the envelope means, up to `ε`; under independence it
lies between the products of the envelope means, up to `ε`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber : Type*}

/--
The last step of the proof of Proposition 1.16. Let `ρs` be a nonempty list of correlations in
`(0,1)` and `Lower ≤ F ≤ Upper` pointwise lists of `[0,1]`-valued functions of length
`ρs.length + 1`, whose envelope functions have coordinate influence at most `τ`, with
`(length)² τ ≤ κ`. If the two-function bound `LowInfluenceTwoFunctionMISTBounds` holds with error
`ε / ρs.length` below influence `κ`, then
`stabThrMinList ρs (E Lower) - ε ≤ E[∏ F] ≤ stabThrMaxList ρs (E Upper) + ε`.

The hypothesis `H` is a strong universal claim: as the docstring of
`LowInfluenceTwoFunctionMISTBounds` notes, it fails for `f = g` the indicator of a base event of
probability `1/2` when `ρ < 1` and `ε` is small.
-/
theorem product_between_regularized_envelopes_of_lowInfluenceMIST
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (ρs : List ℝ)
    (Lower F Upper : List (Base × Fiber → ℝ))
    (hρs_pos : 0 < ρs.length)
    (hLowerLen : ρs.length + 1 = Lower.length)
    (hUpperLen : ρs.length + 1 = Upper.length)
    (hρ : ∀ ρ ∈ ρs, 0 < ρ ∧ ρ < 1)
    (hF : listFunctionsMemIcc F)
    (hLower : listFunctionsMemIcc Lower)
    (hUpper : listFunctionsMemIcc Upper)
    (hLowerF : listFunctionsPointwiseLe Lower F)
    (hFUpper : listFunctionsPointwiseLe F Upper)
    (hLowerInfl :
      ∀ f ∈ Lower, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hUpperInfl :
      ∀ f ∈ Upper, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hLowerκ : (Lower.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (hUpperκ : (Upper.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H :
      LowInfluenceTwoFunctionMISTBounds Pbase Pfiber ρs
        (ε / (ρs.length : ℝ)) κ) :
    stabThrMinList ρs (listMeans (productMass Pbase Pfiber) Lower) - ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤
      stabThrMaxList ρs (listMeans (productMass Pbase Pfiber) Upper) + ε := by
  have hLowerMist :=
    mistTwoSided_of_lowInfluenceTwoFunctionBounds_budget
      Pbase Pfiber hε hτ_nonneg ρs Lower hρs_pos hLowerLen hρ hLower
      hLowerInfl hLowerκ H
  have hUpperMist :=
    mistTwoSided_of_lowInfluenceTwoFunctionBounds_budget
      Pbase Pfiber hε hτ_nonneg ρs Upper hρs_pos hUpperLen hρ hUpper
      hUpperInfl hUpperκ H
  have hLowerProduct :
      (productMass Pbase Pfiber).avg (listPointwiseProduct Lower)
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) :=
    avg_listPointwiseProduct_mono_of_pointwiseLe
      (productMass Pbase Pfiber) hLower hLowerF
  have hUpperProduct :
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct Upper) :=
    avg_listPointwiseProduct_mono_of_pointwiseLe
      (productMass Pbase Pfiber) hF hFUpper
  constructor
  · exact hLowerMist.1.trans hLowerProduct
  · exact hUpperProduct.trans hUpperMist.2

/--
The last step of the proof of Proposition 1.16 under the zero-correlation hypothesis of
Theorem 1.14 (`ρ(Ω_i^{(j)}, Ω_i^{(j')}) = 0` for `j ≠ j'`). For lists `Lower ≤ F ≤ Upper` of
`[0,1]`-valued functions of length `k + 1` with `k > 0`, whose envelope functions have coordinate
influence at most `τ`, with `(length)² τ ≤ κ`: if the approximate independence bound
`LowInfluenceTwoFunctionIndependentProductBounds` holds with error `ε / k` below influence `κ`,
then `∏ E[Lower] - ε ≤ E[∏ F] ≤ ∏ E[Upper] + ε`.

The hypothesis `H` is a strong universal claim: as the docstring of
`LowInfluenceTwoFunctionIndependentProductBounds` notes, it forces `ε ≥ Var f` for every
`[0,1]`-valued `f` depending only on the base coordinate, so for small `ε` it holds only when
`Pbase` is close to a point mass.
-/
theorem product_between_regularized_envelopes_of_lowInfluenceIndependent
    [Fintype Base] [Fintype Fiber]
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass Fiber)
    {ε τ κ : ℝ} (hε : 0 ≤ ε) (hτ_nonneg : 0 ≤ τ)
    (k : ℕ) (hk : 0 < k)
    (Lower F Upper : List (Base × Fiber → ℝ))
    (hLowerLen : Lower.length = k + 1)
    (hUpperLen : Upper.length = k + 1)
    (hF : listFunctionsMemIcc F)
    (hLower : listFunctionsMemIcc Lower)
    (hUpper : listFunctionsMemIcc Upper)
    (hLowerF : listFunctionsPointwiseLe Lower F)
    (hFUpper : listFunctionsPointwiseLe F Upper)
    (hLowerInfl :
      ∀ f ∈ Lower, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hUpperInfl :
      ∀ f ∈ Upper, coordinateInfluence Pbase Pfiber f ≤ τ)
    (hLowerκ : (Lower.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (hUpperκ : (Upper.length : ℝ) ^ (2 : ℕ) * τ ≤ κ)
    (H :
      LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber
        (ε / (k : ℝ)) κ) :
    (listMeans (productMass Pbase Pfiber) Lower).prod - ε
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) ∧
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤ (listMeans (productMass Pbase Pfiber) Upper).prod + ε := by
  have hLowerSplits : 0 < Lower.length - 1 := by
    simpa [hLowerLen] using hk
  have hUpperSplits : 0 < Upper.length - 1 := by
    simpa [hUpperLen] using hk
  have HLower :
      LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber
        (ε / (((Lower.length - 1 : ℕ) : ℝ))) κ := by
    simpa [hLowerLen] using H
  have HUpper :
      LowInfluenceTwoFunctionIndependentProductBounds Pbase Pfiber
        (ε / (((Upper.length - 1 : ℕ) : ℝ))) κ := by
    simpa [hUpperLen] using H
  have hLowerInd :=
    listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds_budget
      Pbase Pfiber hε hτ_nonneg Lower hLowerSplits hLower
      hLowerInfl hLowerκ HLower
  have hUpperInd :=
    listPointwiseProduct_twoSided_of_lowInfluenceIndependentProductBounds_budget
      Pbase Pfiber hε hτ_nonneg Upper hUpperSplits hUpper
      hUpperInfl hUpperκ HUpper
  have hLowerProduct :
      (productMass Pbase Pfiber).avg (listPointwiseProduct Lower)
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct F) :=
    avg_listPointwiseProduct_mono_of_pointwiseLe
      (productMass Pbase Pfiber) hLower hLowerF
  have hUpperProduct :
      (productMass Pbase Pfiber).avg (listPointwiseProduct F)
        ≤ (productMass Pbase Pfiber).avg (listPointwiseProduct Upper) :=
    avg_listPointwiseProduct_mono_of_pointwiseLe
      (productMass Pbase Pfiber) hF hFUpper
  constructor
  · exact hLowerInd.1.trans hLowerProduct
  · exact hUpperProduct.trans hUpperInd.2

end FiniteProbabilityMass

end

end Invariance.Mossel
