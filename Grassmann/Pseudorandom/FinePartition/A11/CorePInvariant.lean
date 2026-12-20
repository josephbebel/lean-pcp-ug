import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear

/-!
# Core-`p` invariance of the A₁₁ shear

Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), acts on the family A₁₁ = {q_j + σ(v,u) : j ∈ Ω₂}. The A₁₁ shear
`fineA11AmbientShearStrong` changes the pure-left (`u`) and A₁₁ components, but every A₁₁
coefficient has zero core-`p` projection (the `p` coordinates of the matched `p,q` block).
Consequently that shear preserves the complete core-`p` readout needed by basis (26). The
Step-3 ambient map `fineA11AmbientShear` is the identity, so it preserves the readout trivially
(`fineA11AmbientShear_coreP`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The dimension-preserving A₁₁ ambient shear fixes the core-`p` readout of
every form-(18) coefficient vector. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShearStrong_coreP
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientShearStrong A H x) =
      NormalForm.BlockCount.corePProj A U x := by
  let r :=
    FinePartition.A11.AmbientShear.fineA11PureLeftRangeProj A H
      (FinePartition.FourthRowRank.pureLeftProj A U x)
  have haxis :
      NormalForm.BlockCount.corePProj A U
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U r) = 0 := by
    ext p
    simp [FinePartition.A11.AmbientShear.pureLeftAxisMap,
      NormalForm.BlockCount.corePProj,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection,
      FinePartition.FourthRowRank.pureLeftVariableIncl,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨u, h⟩
    simp [NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at h
  have hnoise :
      NormalForm.BlockCount.corePProj A U
          (FinePartition.A11.AmbientShear.fineA11AmbientNoise A H r) = 0 := by
    let C := FinePartition.A11.AmbientShear.FineA11PairSubmodule A H
    let imageBasis := FinePartition.A11.CoordinateBasis.imageBasis C
    let lift := FinePartition.A11.CoordinateBasis.imageLift C
    let sec := FinePartition.A11Shear.projectionSplitSection C imageBasis lift r
    have hzero := FinePartition.A11.Support.fineA11Submodule_coreP_eq_zero A H sec
    change NormalForm.BlockCount.corePProj A U
      ((sec : C) : FinePartition.FourthRowRank.PureLeftCoeff A ×
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)).2 =
        0 at hzero
    exact hzero
  change NormalForm.BlockCount.corePProj A U
      (x + FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong A H x) =
    NormalForm.BlockCount.corePProj A U x
  rw [map_add]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotentStrong,
    LinearMap.comp_apply, LinearMap.comp_apply]
  change NormalForm.BlockCount.corePProj A U x +
      NormalForm.BlockCount.corePProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong A H r) =
    NormalForm.BlockCount.corePProj A U x
  rw [FinePartition.A11.AmbientShear.fineA11AmbientCorrectionStrong,
    LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype, map_sub,
    haxis, hnoise]
  simp

/-- The Step-3 ambient map fixes the core-`p` readout of every
form-(18) coefficient vector.  It fixes the whole vector, so this is immediate;
it is stated separately for use in the basis-(26) fourth-row displays. -/
theorem FinePartition.A11.AmbientShear.fineA11AmbientShear_coreP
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    NormalForm.BlockCount.corePProj A U
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A H x) =
      NormalForm.BlockCount.corePProj A U x := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply]

end Grassmann.Pseudorandom
