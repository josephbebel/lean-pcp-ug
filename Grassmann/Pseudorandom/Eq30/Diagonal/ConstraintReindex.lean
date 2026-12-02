import Grassmann.Pseudorandom.Eq30.SourceConstraint

/-!
# Reindexing the zero-sum constraint by the frequencies of equation (29)

Part of the derivation of equation (30) in Section 7 of Khot–Minzer–Safra (KMS), "Pseudorandom sets
in Grassmann graph have near-perfect expansion" (ECCC TR18-006). The *live* coordinates of basis
(26) are the variables of the parts `K₁, …, K₄` of the §7 split `(J_s, K_s)`; the *static*
coordinates are the others. A weighted sum over frequency tuples of the four rows
(`Eq29.FullFourthSource`: a frequency on each `K_s` together with a static frequency of `M₄`),
restricted to tuples whose combined live frequency in basis (26) is zero, equals the sum over a
static frequency of the fourth row and the eleven frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X`
of equation (29) (`Basis26.Source.physicalFourSourceConstraint_reindex`). The *physical* combined
live frequency `physicalFourSourceFrequency` is the one computed with the row maps of basis (26),
before the shear `Basis26.Source.a4YShear` that puts it in the form of equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

/-- The sum of `weight` over frequency tuples of the four rows whose combined live frequency
`physicalFourSourceFrequency` is zero. -/
noncomputable def Basis26.Source.physicalConstraintSum
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (weight :
      Eq29.FullFourthSource V
          (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
          source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
          source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
          source.a7Rank source.a7ComplementCount source.delta1Count → ℝ) : ℝ := by
  classical
  exact ∑ frequency, weight frequency *
    if source.physicalFourSourceFrequency A hnormal hUsup frequency = 0 then
      1
    else 0

/-- The sum of `weight` over a static frequency `static` of the fourth row and the eleven
frequency blocks `paper` of equation (29), evaluated at the frequency tuple obtained by the
residual translation `Eq29.fullFourthResidualTranslation`. -/
noncomputable def Basis26.Source.paperReindexedConstraintSum
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (weight :
      Eq29.FullFourthSource V
          (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
          source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
          source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
          source.a7Rank source.a7ComplementCount source.delta1Count → ℝ) : ℝ := by
  classical
  exact ∑ static :
      Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition → V,
    ∑ paper : Eq29.PaperFrequency.Product V
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count,
      weight
        (Eq29.fullFourthResidualTranslation source.sharedA2.n1
          source.sharedA2.n2 source.sharedA2.n3 source.sharedA2.n4
          source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
          source.a7ComplementCount source.delta1Count
          (source.fourthResidualAfterThirdShear A hnormal hUsup)
          (Eq29.PaperFrequency.kSourceFourOfProduct paper, static))

/-- For an orthogonal pairing `B`, `physicalConstraintSum` equals `paperReindexedConstraintSum`:
the frequency tuples with zero combined live frequency are exactly those given by a static
frequency of the fourth row and the eleven frequency blocks of equation (29). -/
theorem Basis26.Source.physicalFourSourceConstraint_reindex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight :
      Eq29.FullFourthSource V
          (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
          source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
          source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
          source.a7Rank source.a7ComplementCount source.delta1Count → ℝ) :
    source.physicalConstraintSum A hnormal hUsup weight =
      source.paperReindexedConstraintSum A hnormal hUsup weight := by
  classical
  unfold Basis26.Source.physicalConstraintSum
    Basis26.Source.paperReindexedConstraintSum
  rw [show
      (∑ frequency, weight frequency *
          if source.physicalFourSourceFrequency A hnormal hUsup frequency = 0 then
            1
          else 0) =
        ∑ frequency, weight frequency *
          Eq29.fullFourthConstraintIndicator source.sharedA2.n1
            source.sharedA2.n2 source.sharedA2.n3 source.sharedA2.n4
            source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
            source.a7ComplementCount source.delta1Count
            (source.fourthResidualAfterThirdShear A hnormal hUsup)
            frequency by
    apply Finset.sum_congr rfl
    intro frequency _
    apply congrArg (weight frequency * ·)
    unfold Eq29.fullFourthConstraintIndicator
    apply if_congr
    · rw [source.physicalFourSourceFrequency_eq_zero_iff_eq29
        A hnormal hUsup frequency]
      unfold Basis26.Source.eq29FourSourceFrequency
      constructor
      · intro hzero live
        exact congrFun hzero live
      · intro hzero
        funext live
        exact hzero live
    · rfl
    · rfl]
  exact Eq29.fullFourthConstraint_reindex B hB source.sharedA2.n1
    source.sharedA2.n2 source.sharedA2.n3 source.sharedA2.n4
    source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
    source.a7ComplementCount source.delta1Count
    (source.fourthResidualAfterThirdShear A hnormal hUsup) weight

end Grassmann.Pseudorandom
