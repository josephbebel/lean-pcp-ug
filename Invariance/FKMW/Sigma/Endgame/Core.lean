import Invariance.FKMW.Sigma.Expressions
import Invariance.FKMW.Sigma.Choice
import Invariance.FKMW.Sigma.SideConditions
import Invariance.FKMW.Helpers.SliceInfluenceNonneg
import Invariance.FKMW.Sigma.Setup

/-!
# Invariance bound at the paper's `σ`: logical core

Logical steps of `Invariance.FKMW.Sigma.Endgame.Basic`, which compares the Gaussian and slice
expectations of `ψ ∘ f` at the paper's cutoff width `σ = sigmaPaper p d τ n`. The bound there is
passed through as an abstract predicate `EnProp`; the last lemma derives the two side conditions
on `σ` (`σ < 1` and the cutoff-mass condition) from the parameter-regime assumptions.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

open CubeGaussian

/-- Restatement of an existential `∃ En, EnProp En`; used in
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_sideCond_core`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_core
    (EnProp : ℝ → Prop)
    (hSigma :
      ∃ En : ℝ, EnProp En) :
    ∃ En : ℝ, EnProp En := by
  exact hSigma

/-- Restatement of an existential `∃ En, EnProp En`; used as the logical step of
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_sideCond_core
    (EnProp : ℝ → Prop)
    (hSigma :
      ∃ En : ℝ, EnProp En) :
    ∃ En : ℝ, EnProp En := by
  exact abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_core
    (EnProp := EnProp) (hSigma := hSigma)

/-- If `∃ En, EnProp En` follows from the two side conditions `sigmaPaper p d τ n < 1` and
`64 · 130³ · K_p · σ⁻⁷ ≤ √n` (with `K_p = berryEsseenKernelConst p 0`), then it holds
unconditionally under the regime assumptions: `1 ≤ I`, `τ ≤ I^{-d}`, `I^d ≤ n`,
`2 ρ_p^{1/5} ≤ I^{1/60}` and `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`, where `τ` bounds every
slice influence of `f`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_core
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd_pos : 0 < d)
    (p : ℝ)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (I : ℝ) (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60))
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60))
    (EnProp : ℝ → Prop)
    (hSigma :
      Invariance.FKMW.sigmaPaper p d τslice n < 1 →
      (64 : ℝ) *
          ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
            ((Invariance.FKMW.sigmaPaper p d τslice n)⁻¹ ^ (7 : ℕ))
        ≤ Real.sqrt (n : ℝ) →
      ∃ En : ℝ, EnProp En) :
    ∃ En : ℝ, EnProp En := by
  let hs : SigmaPaperSideCond p d τslice n :=
    sigmaPaperSideCond_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big hnd
  exact hSigma hs.sigma_lt_one hs.mass_large_scaled

end

end

end

end Invariance.FKMW
