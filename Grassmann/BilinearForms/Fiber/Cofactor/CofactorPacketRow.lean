import Probability.Average.IndicatorHolder
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorAffinePackets
import Grassmann.BilinearForms.Fiber.Cofactor.CofactorPacketBessel

/-! HR3.22a for the actual row-constrained rank-five cofactor packets. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical
open scoped BigOperators

/-- For one genuine cofactor and column direction, all first-factor packet
squares have a pointwise bound from the original complete column density. -/
theorem tensorCofactorPacket_row_sq_le {p q r : ℕ}
    (B : MatrixSpace q r) (hB : B.rank = 5) (b : NonzeroVector q)
    (S : TensorSpace p q r → Bool) (Delta : ℝ)
    (hcol : ∀ x, tensorSubmoduleProjection (tensorStrip 0 b.val) (Probability.boolIndicator S) x ≤ Delta)
    (x : TensorSpace p q r) :
    (∑ a : NonzeroVector p,
      tensorFrequencyCosetComponent
        (tensorCofactorColumnSpace b.val (Submodule.span F2 (Set.range B.row)))
        (softTensorProjection Finset.univ (Probability.boolIndicator S)) (tensorOfU a.val B) x ^ 2) ≤
      (4590 : ℝ)^6 * Delta := by
  let H := tensorCofactorColumnSpace (p := p) b.val (Submodule.span F2 (Set.range B.row))
  have hsep (a a' : NonzeroVector p) (haa : a ≠ a') :
      tensorOfU a.val B + tensorOfU a'.val B ∉ H :=
    tensorCofactorCenters_add_not_mem B hB a.val a'.val
      (fun he => haa (Subtype.ext he)) b.val _
  have hDelta (y : TensorSpace p q r) : tensorSubmoduleProjection H (Probability.boolIndicator S) y ≤ Delta := by
    rw [← tensorSubmoduleProjection_nested H (tensorStrip 0 b.val)
      (tensorCofactorColumnSpace_le_column b.val _) (Probability.boolIndicator S) y]
    exact tensorSubmoduleProjection_le_const H
      (tensorSubmoduleProjection (tensorStrip 0 b.val) (Probability.boolIndicator S)) Delta hcol y
  exact (tensorFrequencyCosetComponent_bessel H
    (softTensorProjection Finset.univ (Probability.boolIndicator S)) (fun a : NonzeroVector p => tensorOfU a.val B)
    hsep x).trans (softTensorProjection_conditional_sq_le H S Delta hDelta x)

end Grassmann.BilinearForms
