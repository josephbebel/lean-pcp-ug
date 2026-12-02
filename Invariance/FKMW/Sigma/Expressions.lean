import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.ParameterChoice.ChooseKDen
import Invariance.FKMW.Lipschitz.MollifierConstants
import Invariance.FKMW.Sigma.Variance
import Invariance.FKMW.Cutoff.StandardizedWeight

/-!
# Named terms of the invariance bound at the paper's `σ`

Definitions naming the terms of the bound on `|E_gauss ψ(f̃) - E_slice ψ(f)|` at cutoff width `σ`
(kernel constants, the first term, the denominator factor, the centered moment term, and the full
right-hand side `sigmaEndgameRhs`), and the structure `SigmaPaperData` bundling `p`, `d`, `τ`,
`n` with the derived quantities `σ = sigmaPaper p d τ n`, `σ/32` and the denominator factors.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- The constant `1/√(p(1-p)) + 3`, the `p`-dependent factor of `berryEsseenKernelConst`. -/
noncomputable def pLikeKernelConst (p : ℝ) : ℝ :=
  (1 / Real.sqrt (p * (1 - p))) + 3

/-- The kernel constant `A = berryEsseenKernelConst p 0 = (I₃/6)(1/√(p(1-p)) + 3)`, with `I₃`
the `L¹` norm of the third derivative of the mollifier kernel. -/
noncomputable def sigmaKernelA (p : ℝ) : ℝ :=
  berryEsseenKernelConst p 0

/-- The Gaussian second moment `E_gauss[(f̃ - E f)²]` of the centered harmonic extension `f̃` of
`f`, under `gaussianMeanP n p`. -/
noncomputable def gaussianCenteredSecondMoment
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) : ℝ :=
  gaussianMeanP n p (fun x =>
    (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))

/-- The first term `σ · √(p(1-p)n) · C · √((4/n) · (F d / (p(1-p))) · V)` of the bound, with
`F = plikeScalarFactor n p d` and `V = plikeVarianceFactor n p d`. -/
noncomputable def sigmaFirstTerm
    (n : ℕ) (p : ℝ) (d : ℕ) (σ C : ℝ) : ℝ :=
  σ * StandardizedWeight.s n p *
    (C * Real.sqrt
      ((4 / n) *
        ((plikeScalarFactor n p d * d / (p * (1 - p))) *
          plikeVarianceFactor n p d)))

/-- The quantity `(1/σ) · (1/x)` with `x = xDenOf n σ = (√n/σ)^{1/4}`. -/
noncomputable def sigmaDenomBase (n : ℕ) (σ : ℝ) : ℝ :=
  (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)

/-- The denominator factor `27 (A/√n) x³ + 2 (1/σ)(1/x)`, with `x = xDenOf n σ`. -/
noncomputable def sigmaDenomFactor (n : ℕ) (σ A : ℝ) : ℝ :=
  (27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
    2 * sigmaDenomBase n σ

/-- The centered moment term `C · √(E_gauss[(f̃ - E f)²])`. -/
noncomputable def sigmaCenteredMomentTerm
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) (C : ℝ) : ℝ :=
  C * Real.sqrt (gaussianCenteredSecondMoment n r p f)

/-- The full right-hand side `T₁ + En/(σ/32) + M · D/(σ/32)` of the Gaussian-versus-slice
bound, with `T₁ = sigmaFirstTerm`, `M = sigmaCenteredMomentTerm` and `D = sigmaDenomFactor`. -/
noncomputable def sigmaEndgameRhs
    (n r : ℕ) (p : ℝ) (d : ℕ) (σ C En A : ℝ) (f : Slice n r → ℝ) : ℝ :=
  sigmaFirstTerm n p d σ C +
    En / (σ / 32) +
    sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A / (σ / 32)

/-- The parameters `p`, `d`, `τ`, `n` of the paper's cutoff width `sigmaPaper p d τ n`. -/
structure SigmaPaperData where
  p : ℝ
  d : ℕ
  tau : ℝ
  n : ℕ

/-- The `SigmaPaperData` with the given fields. -/
noncomputable def sigmaPaperData (p : ℝ) (d : ℕ) (tau : ℝ) (n : ℕ) :
    SigmaPaperData where
  p := p
  d := d
  tau := tau
  n := n

namespace SigmaPaperData

/-- The cutoff width `σ = sigmaPaper p d τ n`. -/
noncomputable def sigma (data : SigmaPaperData) : ℝ :=
  Invariance.FKMW.sigmaPaper data.p data.d data.tau data.n

/-- The denominator `σ/32`. -/
noncomputable def denom32 (data : SigmaPaperData) : ℝ :=
  data.sigma / 32

/-- The kernel constant `sigmaKernelA p`. -/
noncomputable def kernelA (data : SigmaPaperData) : ℝ :=
  sigmaKernelA data.p

/-- The quantity `sigmaDenomBase n σ = (1/σ)(1/xDenOf n σ)`. -/
noncomputable def denomBase (data : SigmaPaperData) : ℝ :=
  sigmaDenomBase data.n data.sigma

/-- The factor `(27A + 2) · (1/σ)(1/x) / (σ/32)`. -/
noncomputable def denomRawFactor (data : SigmaPaperData) : ℝ :=
  (((27 : ℝ) * data.kernelA + 2) * data.denomBase) / data.denom32

/-- The scale `32 · d^{7/20} · n^{-23/240}`. -/
noncomputable def denomBoundScale (data : SigmaPaperData) : ℝ :=
  (32 : ℝ) *
    ((data.d : ℝ) ^ ((7 : ℝ) / 20) * (data.n : ℝ) ^ (-(23 : ℝ) / 240))

/-- The factor `(27A + 2) · 32 d^{7/20} n^{-23/240}`. -/
noncomputable def denomBoundFactor (data : SigmaPaperData) : ℝ :=
  ((27 : ℝ) * data.kernelA + 2) * data.denomBoundScale

/-- The centered moment term `C · √(E_gauss[(f̃ - E f)²])` for these parameters. -/
noncomputable def centeredMomentTerm
    (data : SigmaPaperData) (r : ℕ) (f : Slice data.n r → ℝ) (C : ℝ) : ℝ :=
  sigmaCenteredMomentTerm data.n r data.p f C

/-- The centered moment term times `denomRawFactor`. -/
noncomputable def rawCenteredDenomTerm
    (data : SigmaPaperData) (r : ℕ) (f : Slice data.n r → ℝ) (C : ℝ) : ℝ :=
  data.centeredMomentTerm r f C * data.denomRawFactor

/-- The centered moment term times `denomBoundFactor`. -/
noncomputable def boundedCenteredDenomTerm
    (data : SigmaPaperData) (r : ℕ) (f : Slice data.n r → ℝ) (C : ℝ) : ℝ :=
  data.centeredMomentTerm r f C * data.denomBoundFactor

/-- The term `2C · denomBoundFactor`. -/
noncomputable def boundedConstantDenomTerm (data : SigmaPaperData) (C : ℝ) : ℝ :=
  (C * (2 : ℝ)) * data.denomBoundFactor

end SigmaPaperData

@[simp] lemma pLikeKernelConst_def (p : ℝ) :
    pLikeKernelConst p = (1 / Real.sqrt (p * (1 - p))) + 3 := rfl

@[simp] lemma sigmaKernelA_def (p : ℝ) :
    sigmaKernelA p =
      berryEsseenKernelConst p 0 := rfl

lemma pLikeKernelConst_nonneg (p : ℝ) : 0 ≤ pLikeKernelConst p := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
  have hinv_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by
    simp [one_div]
  simpa [pLikeKernelConst] using add_nonneg hinv_nonneg (show (0 : ℝ) ≤ 3 by norm_num)

lemma sigmaKernelA_nonneg (p : ℝ) : 0 ≤ sigmaKernelA p := by
  have hdiv_nonneg : 0 ≤ (mollifierI3 0 / 6 : ℝ) := by
    exact div_nonneg (mollifierI3_nonneg 0) (by norm_num : (0 : ℝ) ≤ 6)
  simpa [sigmaKernelA, berryEsseenKernelConst] using mul_nonneg hdiv_nonneg (pLikeKernelConst_nonneg p)

@[simp] lemma gaussianCenteredSecondMoment_def
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) :
    gaussianCenteredSecondMoment n r p f =
      gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := rfl

@[simp] lemma sigmaFirstTerm_def
    (n : ℕ) (p : ℝ) (d : ℕ) (σ C : ℝ) :
    sigmaFirstTerm n p d σ C =
      σ * StandardizedWeight.s n p *
        (C * Real.sqrt
          ((4 / n) *
            ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              plikeVarianceFactor n p d))) := rfl

@[simp] lemma sigmaDenomBase_def (n : ℕ) (σ : ℝ) :
    sigmaDenomBase n σ = (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) := rfl

@[simp] lemma sigmaDenomFactor_def (n : ℕ) (σ A : ℝ) :
    sigmaDenomFactor n σ A =
      (27 : ℝ) * ((A / Real.sqrt (n : ℝ)) * (xDenOf n σ) ^ (3 : ℕ)) +
        2 * sigmaDenomBase n σ := rfl

@[simp] lemma sigmaCenteredMomentTerm_def
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) (C : ℝ) :
    sigmaCenteredMomentTerm n r p f C =
      C * Real.sqrt (gaussianCenteredSecondMoment n r p f) := rfl

@[simp] lemma sigmaEndgameRhs_def
    (n r : ℕ) (p : ℝ) (d : ℕ) (σ C En A : ℝ) (f : Slice n r → ℝ) :
    sigmaEndgameRhs n r p d σ C En A f =
      sigmaFirstTerm n p d σ C +
        En / (σ / 32) +
        sigmaCenteredMomentTerm n r p f C * sigmaDenomFactor n σ A / (σ / 32) := rfl

@[simp] lemma sigmaPaperData_sigma (p : ℝ) (d : ℕ) (tau : ℝ) (n : ℕ) :
    (sigmaPaperData p d tau n).sigma =
      Invariance.FKMW.sigmaPaper p d tau n := rfl

@[simp] lemma sigmaPaperData_denom32 (p : ℝ) (d : ℕ) (tau : ℝ) (n : ℕ) :
    (sigmaPaperData p d tau n).denom32 =
      Invariance.FKMW.sigmaPaper p d tau n / 32 := rfl

@[simp] lemma sigmaPaperData_kernelA (p : ℝ) (d : ℕ) (tau : ℝ) (n : ℕ) :
    (sigmaPaperData p d tau n).kernelA = sigmaKernelA p := rfl

@[simp] lemma sigmaPaperData_denomBase (p : ℝ) (d : ℕ) (tau : ℝ) (n : ℕ) :
    (sigmaPaperData p d tau n).denomBase =
      sigmaDenomBase n (Invariance.FKMW.sigmaPaper p d tau n) := rfl

end

end

end

end Invariance.FKMW
