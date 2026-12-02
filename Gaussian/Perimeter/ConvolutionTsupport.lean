import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Convolution
import ForMathlib.Topology.MetricSpace.ThickeningAdd

/-!
# Topological support of a mollification by a bump kernel

Mollifying a function `f` on `ℝⁿ` with a normalized `ContDiffBump` kernel of outer radius `r`
enlarges the topological support by at most `r`: `tsupport (φ ⋆ f) ⊆ cthickening r (tsupport f)`.
This is used to turn disjoint compactly supported continuous bumps into disjoint `C¹_c` bumps
while keeping the pointwise bound `l2Norm ≤ 1`.
-/

namespace Gaussian

open scoped Pointwise
open scoped Convolution

noncomputable section

variable {n : ℕ}

/-- Local name for `ℝⁿ = Fin n → ℝ`. -/
abbrev E := Fin n → ℝ

variable [MeasurableSpace (E (n := n))] [BorelSpace (E (n := n))]

variable (μ : MeasureTheory.Measure (E (n := n)))
variable [MeasureTheory.IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- Convolving `f` with the normalized bump `φb.normed μ` enlarges the topological support by at
most the outer radius: `tsupport (φb.normed μ ⋆ f) ⊆ cthickening φb.rOut (tsupport f)`. The proof
combines `support_convolution_subset` with `ForMathlib.closedBall_add_subset_cthickening`. -/
theorem tsupport_convolution_bump_normed_subset_cthickening
    (φb : ContDiffBump (0 : E (n := n))) (f : E (n := n) → ℝ) :
    tsupport (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ⊆
      _root_.Metric.cthickening φb.rOut (tsupport f) := by
  classical
  -- Start from the `support` inclusion for convolution.
  have hsupp :
      Function.support (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ⊆
        Function.support (φb.normed μ) + Function.support f := by
    simpa using
      (MeasureTheory.support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
        (f := φb.normed μ) (g := f))
  -- Take closures to obtain a `tsupport` inclusion.
  have htsupp :
      tsupport (φb.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) ⊆
        closure (Function.support (φb.normed μ) + Function.support f) := by
    -- `tsupport = closure support`.
    simpa [tsupport] using closure_mono hsupp
  refine htsupp.trans ?_
  -- Replace `support (φb.normed μ)` by the open ball, and enlarge `support f` to `tsupport f`.
  have hkernel :
      Function.support (φb.normed μ) ⊆ _root_.Metric.closedBall (0 : E (n := n)) φb.rOut := by
    -- `support (normed) = ball`, whose closure is `closedBall`.
    have : Function.support (φb.normed μ) = _root_.Metric.ball (0 : E (n := n)) φb.rOut := by
      simpa using (φb.support_normed_eq (μ := μ))
    -- `ball ⊆ closedBall`.
    simpa [this] using (_root_.Metric.ball_subset_closedBall (x := (0 : E (n := n))) (ε := φb.rOut))
  have hfun :
      Function.support f ⊆ tsupport f :=
    (subset_closure : Function.support f ⊆ closure (Function.support f))
  have hadd :
      Function.support (φb.normed μ) + Function.support f ⊆
        _root_.Metric.closedBall (0 : E (n := n)) φb.rOut + tsupport f := by
    intro x hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hkernel hy, z, hfun hz, rfl⟩
  have hclosure :
      closure (Function.support (φb.normed μ) + Function.support f) ⊆
        closure (_root_.Metric.closedBall (0 : E (n := n)) φb.rOut + tsupport f) :=
    closure_mono hadd
  refine hclosure.trans ?_
  -- Use `closedBall + tsupport f ⊆ cthickening`.
  have hcth :
      _root_.Metric.closedBall (0 : E (n := n)) φb.rOut + tsupport f ⊆
        _root_.Metric.cthickening φb.rOut (tsupport f) :=
    ForMathlib.closedBall_add_subset_cthickening (E := E (n := n)) φb.rOut (tsupport f)
  -- Close up and use that `cthickening` is closed.
  have hclosed : IsClosed (_root_.Metric.cthickening φb.rOut (tsupport f)) :=
    _root_.Metric.isClosed_cthickening
  exact (closure_mono hcth).trans (hclosed.closure_subset)

end

end Gaussian
