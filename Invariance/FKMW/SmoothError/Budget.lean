import Invariance.FKMW.Regime.TauCube
import Invariance.FKMW.SmoothError.BudgetCore
import Invariance.FKMW.SmoothError.BudgetFacts
import Invariance.FKMW.SmoothError.Main.Expr

/-!
# Named terms of the smooth-error budget at paper parameters

Abbreviations, as functions of `SigmaPaperData` (the parameters `p, d, τ, n` together with the
paper's choice `σ = sigmaPaper p d τ n`), for the terms of the smooth-error bound in the cutoffPow4
regime, where the two mollification indices are `kFromSigma σ` and `kFromSigmaPow4 σ`. Named here:
the `EnSmooth` value, its main and tail parts, the four-term split of the main part, the `δ`-form of
the tail at `k = 120`, and the explicit bound `enSmoothMainSplitPaperBoundMain` of the split main
part in terms of `p` and `δ` alone.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian LipschitzSmoothApprox1D

/-- The `δ`-form of the cutoff tail term at `k = 120`: `2^{1/5} · δ / 8`. -/
noncomputable def enSmoothTailDeltaK120Term (delta : ℝ) : ℝ :=
  ((2 : ℝ) ^ ((1 : ℝ) / 5) * delta) / 8

namespace SigmaPaperData

/-- The cube influence budget `τcubeCCC2016 n p d τ` derived from the slice budget `τ`. -/
noncomputable def tauCube (data : SigmaPaperData) : ℝ :=
  τcubeCCC2016 data.n data.p data.d data.tau

/-- The smooth-error term `EnSmooth` at the paper's `σ`, with mollification indices
`kFromSigma σ` and `kFromSigmaPow4 σ` and cube influence budget `tauCube`. -/
noncomputable def enSmoothCutoffPow4 (data : SigmaPaperData) : ℝ :=
  enSmoothCutoffPow4At data.n data.p data.d data.tauCube data.sigma

/-- The main part `enSmoothMainTerm` of the smooth-error term at the paper's parameters. -/
noncomputable def enSmoothMain (data : SigmaPaperData) : ℝ :=
  enSmoothMainTerm data.n data.p data.tauCube data.sigma data.d

/-- The cutoff-tail part `enSmoothCutoffPow4TailBound σ` of the smooth-error term. -/
noncomputable def enSmoothTail (data : SigmaPaperData) : ℝ :=
  enSmoothCutoffPow4TailBound data.sigma

/-- The main part with the square root split over its four summands:
`√pref · (√T₁ + √T₂ + √T₃ + √T₄) / σ`, with `Tᵢ = enSmoothMainTi`. -/
noncomputable def enSmoothSplitMain (data : SigmaPaperData) : ℝ :=
  Real.sqrt (enSmoothMainPref data.p) *
    (Real.sqrt (enSmoothMainT1 data.p data.tauCube data.sigma data.d) / data.sigma +
      Real.sqrt (enSmoothMainT2 data.n data.p data.sigma data.d) / data.sigma +
      Real.sqrt (enSmoothMainT3 data.n data.p data.sigma data.d) / data.sigma +
      Real.sqrt (enSmoothMainT4 data.n data.sigma) / data.sigma)

/-- `enSmoothTailDeltaK120Term δ`, as a field-style function of the data (the data is unused). -/
noncomputable def enSmoothTailDeltaK120 (_data : SigmaPaperData) (delta : ℝ) : ℝ :=
  enSmoothTailDeltaK120Term delta

/-- The reduced bound on `En/(σ/32)`: `Cσ/2 + 32·EnSmooth/σ` if `b = 0`, and
`Cσ/2 + 192·C·√EnSmooth/σ` otherwise, where `b` is the second-moment budget value. -/
noncomputable def enReducedCutoffPow4 (data : SigmaPaperData) (C b : ℝ) : ℝ :=
  enReducedCutoffPow4At data.sigma C data.enSmoothCutoffPow4 b

/-- The smooth-error contribution `192·C·√EnSmooth/σ`, replaced by `0` when the budget value `b`
is `0`. -/
noncomputable def enSmoothCutoffPow4NoB0 (data : SigmaPaperData) (C b : ℝ) : ℝ :=
  enSmoothCutoffPow4NoB0At data.sigma C data.enSmoothCutoffPow4 b

/-- `192·C·(√main + √tail)/σ` (or `0` if `b = 0`): the smooth-error contribution after splitting
`EnSmooth` into its main and tail parts. -/
noncomputable def enSmoothMainTailNoB0 (data : SigmaPaperData) (C b : ℝ) : ℝ :=
  if b = 0 then 0 else
    192 * C * ((Real.sqrt data.enSmoothMain + Real.sqrt data.enSmoothTail) / data.sigma)

/-- `192·C·(√main/σ + 2^{1/5}δ/8)` (or `0` if `b = 0`): the main/tail contribution with the tail in
its `δ`-form at `k = 120`. -/
noncomputable def enSmoothMainTailDeltaNoB0
    (data : SigmaPaperData) (C b delta : ℝ) : ℝ :=
  if b = 0 then 0 else
    192 * C * (Real.sqrt data.enSmoothMain / data.sigma + data.enSmoothTailDeltaK120 delta)

/-- `192·C·(splitMain + 2^{1/5}δ/8)` (or `0` if `b = 0`): the contribution with the main part split
into four summands and the tail in its `δ`-form. -/
noncomputable def enSmoothSplitTailDeltaNoB0
    (data : SigmaPaperData) (C b delta : ℝ) : ℝ :=
  if b = 0 then 0 else
    192 * C * (data.enSmoothSplitMain + data.enSmoothTailDeltaK120 delta)

end SigmaPaperData

/-- The explicit bound, in terms of `p` and `δ` only, on the four-term split main part
`enSmoothSplitMain`: one summand per term `T₁, …, T₄`, each linear in `δ` and built from the
`L¹` norms of the first three derivatives of `mollifierKernel 0`. -/
noncomputable def enSmoothMainSplitPaperBoundMain (p delta : ℝ) : ℝ :=
  (Real.sqrt (enSmoothMainPref p) *
        Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          Real.sqrt (10 / (p * (1 - p))) *
            (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) +
              ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))) *
          delta)
    +
    (Real.sqrt (enSmoothMainPref p) *
          Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
        Real.sqrt (10 / (p * (1 - p))) *
      delta)
    +
    (Real.sqrt (enSmoothMainPref p) *
          Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
        Real.sqrt (10 / (p * (1 - p))) *
      delta)
    +
    (Real.sqrt (enSmoothMainPref p) *
        Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
      delta)

/-- `192·C·(enSmoothMainSplitPaperBoundMain p δ + 2^{1/5}δ/8)`. -/
noncomputable def enSmoothMainSplitPaperBoundTerm (p C delta : ℝ) : ℝ :=
  (192 : ℝ) * C *
    (enSmoothMainSplitPaperBoundMain p delta + enSmoothTailDeltaK120Term delta)

namespace SigmaPaperData

/-- `enSmoothMainSplitPaperBoundTerm p C δ`, replaced by `0` when the budget value `b` is `0`. -/
noncomputable def enSmoothSplitPaperBoundNoB0
    (data : SigmaPaperData) (C b delta : ℝ) : ℝ :=
  if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm data.p C delta

end SigmaPaperData

end

end

end

end Invariance.FKMW
