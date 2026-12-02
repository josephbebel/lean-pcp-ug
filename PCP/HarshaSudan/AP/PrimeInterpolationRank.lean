import PCP.HarshaSudan.Encoded.APPrimeGrid.Ruler
import Mathlib.LinearAlgebra.Lagrange

/-!
# The interpolation sum in rank order

`eval_gridExtend_coefficientRanks` writes the evaluation of the grid interpolation `gridExtend`
as the paper's full tensor-product Lagrange sum, with its `H^m` source points enumerated by their
base-`2^e` coefficient ranks.
-/

namespace PCP.HarshaSudan
section

open Polynomial
open scoped BigOperators

/-- The evaluation at `x ∈ F^m` of the grid interpolation `gridExtend ι f` is the full
tensor-product Lagrange sum `∑_j f(p_j) ∏_i L_{p_j i}(x_i)` over all `|H|^m = (2^e)^m` grid
points, with `p_j` the point of `H^m` whose base-`2^e` coefficient rank is `j`
(`coefficientPointEquiv`). -/
theorem eval_gridExtend_coefficientRanks {H F : Type*}
    [Field H] [Fintype H] [Field F] [DecidableEq F]
    {e m : ℕ} (ι : H →+* F) (fieldBits : (Fin e → Bool) ≃ H)
    (f : (Fin m → H) → F) (x : Fin m → F) :
    MvPolynomial.eval x (gridExtend ι f) =
      ∑ j : Fin ((2 ^ e) ^ m),
        f ((coefficientPointEquiv fieldBits).symm j) *
          ∏ i : Fin m,
            Polynomial.eval (x i)
              (Lagrange.basis (gridOf ι) id
                (ι ((coefficientPointEquiv fieldBits).symm j i))) := by
  let pointEquiv : (Fin m → H) ≃
      DHK.ReedMuller.LDE.GridPoint (gridOf ι) m :=
    Equiv.piCongrRight (fun _ => gridEquiv ι)
  let rankEquiv : Fin ((2 ^ e) ^ m) ≃
      DHK.ReedMuller.LDE.GridPoint (gridOf ι) m :=
    (coefficientPointEquiv fieldBits).symm.trans pointEquiv
  unfold gridExtend DHK.ReedMuller.LDE.gridInterpolation
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  apply (Fintype.sum_equiv rankEquiv
    (fun j : Fin ((2 ^ e) ^ m) =>
      f ((coefficientPointEquiv fieldBits).symm j) *
        ∏ i : Fin m,
          Polynomial.eval (x i)
            (Lagrange.basis (gridOf ι) id
              (ι ((coefficientPointEquiv fieldBits).symm j i))))
    (fun p : DHK.ReedMuller.LDE.GridPoint (gridOf ι) m =>
      f (fun i => (gridEquiv ι).symm (p i)) *
        MvPolynomial.eval x
          (DHK.ReedMuller.LDE.gridPointIndicator (gridOf ι) p))
    (by
      intro j
      rw [DHK.ReedMuller.LDE.eval_gridPointIndicator]
      simp only [rankEquiv, pointEquiv, Equiv.trans_apply,
        Equiv.piCongrRight_apply, Pi.map_apply,
        Equiv.symm_apply_apply, gridEquiv_apply])).symm

end
end PCP.HarshaSudan
