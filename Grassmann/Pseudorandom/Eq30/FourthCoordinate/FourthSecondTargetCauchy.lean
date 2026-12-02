import Grassmann.Pseudorandom.Eq30.FourthCoordinate.FourthSecondTargetConvolution

/-!
# Equation (30) fixed-shared fourth-second Cauchy--Schwarz

The M2 and M4 coefficients are paired at a fixed `(W,Z,P,Q)` frequency.  A
supported M1/M3 target translates only the residual and complementary
frequencies, so the translated M4 square sum is exactly the unshifted fiber
mass appearing in Term 2.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The paper's fixed-`(W,Z,P,Q)` Cauchy--Schwarz step for the actual M4/M2
target convolution. -/
theorem MainTheorem.Eq30.paperFourthSecondFixedShared_sq_le
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : data.source.simultaneousLiveIndex → V)
    (residualTarget : Eq29.PaperFrequency.TermTwoResidual V
      data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count)
    (hselected :
      (eq29ClearedK2TargetSplitEquiv data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count target).1 =
          let zeroShared : Eq29.ClearedFrequency.TermTwoShared V
              data.source.sharedA2.n1 data.source.sharedA2.n3
              data.source.sharedA2.n5 data.source.a7Rank :=
            { W := 0, Z := 0, P := 0, Q := 0 }
          let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
              data.source.sharedA2.n2 data.source.sharedA2.n4
              data.source.sharedA2.n6 data.source.delta1Count :=
            { Y := 0, B := 0, T := 0, N := 0 }
          Eq29.PaperFrequency.termTwoK2SourceOfRoles
            zeroShared zeroLeft residualTarget)
    (shared : Eq29.ClearedFrequency.TermTwoShared V
      data.source.sharedA2.n1 data.source.sharedA2.n3
      data.source.sharedA2.n5 data.source.a7Rank) :
    let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
        data.source.sharedA2.n2 data.source.sharedA2.n4
        data.source.sharedA2.n6 data.source.delta1Count :=
      { Y := 0, B := 0, T := 0, N := 0 }
    let secondFrequency := fun residual complement =>
      eq29ClearedK2TargetAssemble data.source.sharedA2.n1
        data.source.sharedA2.n2 data.source.sharedA2.n3
        data.source.sharedA2.n4 data.source.sharedA2.n5
        data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (Eq29.PaperFrequency.termTwoK2SourceOfRoles
          shared zeroLeft residual) complement
    let secondCoefficient := fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static)
    let fourthCoefficient := fourierCoeff B
      (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static)
    (∑ residual, ∑ complement,
        secondCoefficient (secondFrequency residual complement) *
          fourthCoefficient (secondFrequency residual complement + target)) ^ 2 ≤
      (∑ residual, ∑ complement,
          secondCoefficient (secondFrequency residual complement) ^ 2) *
        ∑ residual, ∑ complement,
          fourthCoefficient (secondFrequency residual complement) ^ 2 := by
  classical
  dsimp only
  let Residual := Eq29.PaperFrequency.TermTwoResidual V
    data.source.a7ComplementCount data.source.a7Rank data.source.delta1Count
  let Comp := eq29ClearedK2TargetComplement data.source.sharedA2.n1
    data.source.sharedA2.n2 data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
    data.source.a7ComplementCount data.source.delta1Count
  let zeroLeft : Eq29.ClearedFrequency.TermTwoLeft V
      data.source.sharedA2.n2 data.source.sharedA2.n4
      data.source.sharedA2.n6 data.source.delta1Count :=
    { Y := 0, B := 0, T := 0, N := 0 }
  let secondFrequency := fun (residual : Residual) (complement : Comp → V) =>
    eq29ClearedK2TargetAssemble data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.a7ComplementCount data.source.delta1Count
      (Eq29.PaperFrequency.termTwoK2SourceOfRoles shared zeroLeft residual)
      complement
  let secondCoefficient := fourierCoeff B
    (MainTheorem.Eq30.paperSplitRowFactor data F rows 1 static)
  let fourthCoefficient := fourierCoeff B
    (MainTheorem.Eq30.paperSplitRowFactor data F rows 3 static)
  have hfourth :
      (∑ residual : Residual, ∑ complement : Comp → V,
          fourthCoefficient (secondFrequency residual complement + target) ^ 2) =
        ∑ residual : Residual, ∑ complement : Comp → V,
          fourthCoefficient (secondFrequency residual complement) ^ 2 := by
    exact MainTheorem.Eq30.fixedSharedK2_translate_sum data
      (fun frequency => fourthCoefficient frequency ^ 2)
      target residualTarget hselected shared
  calc
    (∑ residual : Residual, ∑ complement : Comp → V,
        secondCoefficient (secondFrequency residual complement) *
          fourthCoefficient (secondFrequency residual complement + target)) ^ 2 ≤
        (∑ residual : Residual, ∑ complement : Comp → V,
          secondCoefficient (secondFrequency residual complement) ^ 2) *
        (∑ residual : Residual, ∑ complement : Comp → V,
          fourthCoefficient (secondFrequency residual complement + target) ^ 2) := by
      simpa only [Fintype.sum_prod_type] using
        (Finset.sum_mul_sq_le_sq_mul_sq
          (Finset.univ : Finset (Residual × (Comp → V)))
          (fun pair => secondCoefficient (secondFrequency pair.1 pair.2))
          (fun pair => fourthCoefficient
            (secondFrequency pair.1 pair.2 + target)))
    _ = _ := by rw [hfourth]

end Grassmann.Pseudorandom
