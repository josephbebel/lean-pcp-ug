import Grassmann.Pseudorandom.Basis26.SecondRow.A7QSplit

/-!
# Image of the second-row `q` space

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*), §5.5 and Appendix A. This file identifies the image of the original form-(18) `q`
space inside the simultaneous basis-(26) coordinates: it is the space of vectors supported on
the `q` head after the A₇ change (Step 2 of §5.5, the graph shear along `z_{Ψ₇} → p_{Δ₀}` with
its simultaneous copy on `q_{Δ₀}`), that is, on the matched `q` coordinates of the Lemma A.3
blocks `Δ₀'`, `Δ₀''`, `Δ₁`, `Δ_{[2:m]}`, `Ω₁`, `Ω₂` (`a7QFullCoordinateMap_range`). The full
basis-(26) coordinate change acts on the `q` axis as `a7QFullCoordinateMap`
(`fullBasis26CoordinateEquiv_apply_qAxis`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The original `q` space, written in its Lemma A.3 coordinates after the A₇ change and included
in the full simultaneous coefficient coordinates. -/
noncomputable def FinePartition.SevenBlockData.a7QFullCoordinateMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreQ A →ₗ[F2]
      (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.a7QHeadTargetIndex H)).comp
    (S.a7QHeadCoordinateEquiv H).toLinearMap

/-- The image of the original `q` space is the space of vectors supported on the `q` head after
the A₇ change: the two `Δ₀` blocks in range/complement coordinates (`Δ₀'`, `Δ₀''`) and the four
non-`Δ₀` Lemma A.3 blocks. -/
theorem FinePartition.SevenBlockData.a7QFullCoordinateMap_range
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    LinearMap.range (S.a7QFullCoordinateMap H) =
      Finsupp.supported F2 F2 (Set.range (S.a7QHeadTargetIndex H)) := by
  rw [FinePartition.SevenBlockData.a7QFullCoordinateMap]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  rw [← Submodule.map_top, ← Finsupp.supported_univ,
    Finsupp.lmapDomain_supported]
  congr 2
  exact Set.image_univ

/-- The A₇ graph shear followed by the simultaneous refinement acts on the original `q` space
as `a7QFullCoordinateMap`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_qMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H (S.fullA2FineMatchedQMap H q)) =
      S.a7QFullCoordinateMap H q := by
  rw [S.fullA7SimultaneousCoordinateEquiv_qMap H q]
  rfl

/-- On the original `q` axis, the basis-(26) changes after Step 1 (A₁₁ shear, Lemma A.2,
Lemma A.3, A₇) act as `a7QFullCoordinateMap`.

This is the Step-1-free half of `fullBasis26CoordinateEquiv_apply_qAxis`.  It is used for the
`z` axis (`postStep1Basis26CoordinateEquiv_apply_zAxis`), because Step 1's `z` clause produces a
`q` term that only passes through the changes after Step 1. -/
theorem FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_qAxis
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullQAxisMap A U q)) =
      S.a7QFullCoordinateMap H q := by
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_qAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_qAxis,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_qMap]

/-- On the original `q` axis, the full A₁₁/Lemma A.2/Lemma A.3/A₇ basis-(26) coordinate change
acts as `a7QFullCoordinateMap`.

No Step-1 clause moves the `q` axis: the `y` and `z` clauses read the Lemma A.2 projection and
the `p` clause reads the core-`p` block, and the `q` axis meets neither. -/
theorem FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullQAxisMap A U q)) =
      S.a7QFullCoordinateMap H q := by
  have hstep :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (Basis26.fullQAxisMap A U q) =
        Basis26.fullQAxisMap A U q := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    ext j
    rcases j with a | tail
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨qIndex, hqIndex⟩
      simp [Basis26.FullQIndex] at hqIndex
    · rw [NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_tail]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨qIndex, hqIndex⟩
      simp [Basis26.FullQIndex] at hqIndex
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_qAxis H q,
    LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_qAxis S H q,
    S.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup H q]

end Grassmann.Pseudorandom
