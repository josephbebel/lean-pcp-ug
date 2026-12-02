import Invariance.FKMW.Sigma.Endgame.Core
import Invariance.FKMW.Sigma.Setup

/-!
# Helper lemmas for the paper's `σ`

The side conditions of `sigmaPaper` from a uniform influence bound (`sigmaPaper_sideCond`), and
the splitting of the Gaussian-versus-slice bound into its first term, the `En / (σ/32)` term and
the centered-moment term (`sigmaPaper_split_raw_bound`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- If every slice influence of `f` is at most `τ`, `sigmaPaper p d τ n < 1` and the scaled
cutoff-mass condition holds, then `SigmaPaperSideCond p d τ n` holds. -/
lemma sigmaPaper_sideCond
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ)
    (τslice : ℝ)
    (hd_pos : 0 < d)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hσ_lt_one : sigmaPaper p d τslice n < 1)
    (hMass_large :
      (64 : ℝ) *
          ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
            ((sigmaPaper p d τslice n)⁻¹ ^ (7 : ℕ))
        ≤ Real.sqrt (n : ℝ)) :
    SigmaPaperSideCond p d τslice n :=
  sigmaPaperSideCond_of_uniform_le
    (n := n) (r := r) hrn hn_pos f d p τslice hd_pos h_low_influence hσ_lt_one hMass_large

/-- Splits the right-hand side `T₁ + (En + M · D) / (σ/32)` of a bound on
`|E_gauss ψ(f̃) - E_slice ψ(f)|` into `T₁ + En / (σ/32) + (M · D) / (σ/32)`. -/
lemma sigmaPaper_split_raw_bound
    {n r : ℕ}
    (p : ℝ)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (ψ : ℝ → ℝ)
    (σ C En A : ℝ)
    (hσ_pos : 0 < σ)
    (hbound :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        sigmaFirstTerm n p d σ C +
          (En + sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A) / (σ / 32)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      sigmaFirstTerm n p d σ C +
        En / (σ / 32) +
        (sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A) / (σ / 32) := by
  have hσ32_ne : (σ / 32 : ℝ) ≠ 0 := ne_of_gt (sigma_div_32_pos hσ_pos)
  have hsplit :
      sigmaFirstTerm n p d σ C +
          (En + sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A) / (σ / 32) =
        sigmaFirstTerm n p d σ C +
          En / (σ / 32) +
          (sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A) / (σ / 32) := by
    field_simp [hσ32_ne]
    ring
  convert hbound using 1
  symm
  exact hsplit

end

end

end

end Invariance.FKMW
