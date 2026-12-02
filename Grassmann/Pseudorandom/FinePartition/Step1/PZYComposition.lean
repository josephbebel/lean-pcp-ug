import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# Composing the three Step-1 shears with the `p` shear innermost

Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), consists of three substitutions of pivot variables, for `p`, `y`
and `z`.  The `p`-shear `FinePartition.Step1.step1AmbientShear` writes only into the pure-left
(`u`) block, which the `y`- and `z`-shears fix.  So applying it first adds exactly one
pure-left summand to the composite of the `y`- and `z`-shears.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Applying the `p`-, `y`- and `z`-shears of Step 1 in that order gives the composite of
the `y`- and `z`-shears plus the single pure-left vector
`pureLeftAxisMap (step1PCorrection (corePProj x))`. -/
theorem FinePartition.Step1.step1ZY_step1AmbientShear_eq_add_pureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (TY :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (TZ :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    FinePartition.Step1.step1ZAmbientShear A U TZ
        (FinePartition.Step1.step1YAmbientShear A U TY
          (FinePartition.Step1.step1AmbientShear A H x)) =
      FinePartition.Step1.step1ZAmbientShear A U TZ
          (FinePartition.Step1.step1YAmbientShear A U TY x) +
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (FinePartition.Step1.step1PCorrection A H
            (NormalForm.BlockCount.corePProj A U x)) := by
  rw [FinePartition.Step1.step1ZAmbientShear_step1YAmbientShear_step1AmbientShear_apply,
    FinePartition.Step1.step1ZAmbientShear_step1YAmbientShear_apply,
    FinePartition.Step1.step1AmbientNilpotent]
  simp only [LinearMap.comp_apply]
  abel

end Grassmann.Pseudorandom
