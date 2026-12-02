import Grassmann.Pseudorandom.Basis26.SecondRowZ.Transport
import Grassmann.Pseudorandom.Basis26.SecondRow.QRange
import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# The second-row `z` axis in basis (26)

This file computes the equation-(26) coordinates of the whole original `z` axis (the standard
basis vectors of the form-(18) `z` coordinates, the variables only in `rowspan(M₂)`) for
TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*).

The `z` clause of TR18-006 §5.5 Step 1 absorbs the `(v, q, w)` variables into the pivot `z`
variables, so the basis-(26) coordinate map is `postStep1Basis26CoordinateEquiv ∘ Φ_Z ∘ Φ_Y`, and
the `z` axis is the only form-(18) axis that the `z` shear moves (see
`Grassmann.Pseudorandom.FinePartition.Step1Z.AxisReadouts`).  Its basis-(26) coordinates
therefore carry the extra `q` term `a7QFullCoordinateMap (σ z)`, which records the paper's
substitution `z_k ↦ z_k + σ_k(q)`; the coordinates of every other axis are unchanged.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- On the original `z` axis, the basis-(26) changes after Step 1 (the A₁₁ shear of Step 3, the
Lemma A.2 change, and the A₇ change of Step 2 with its simultaneous `q_{Δ₀}` refinement) act as
the five-block `z` coordinate map `a7ZFullCoordinateMap`.

This is the Step-1-free half of `fullBasis26CoordinateEquiv_apply_zAxis`. -/
theorem FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_zAxis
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
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullZAxisMap A U z)) =
      S.a7ZFullCoordinateMap A hnormal hUsup H z := by
  have hshear :
      FinePartition.A11.AmbientShear.fineA11AmbientShear A H
          (Basis26.fullZAxisMap A U z) =
        Basis26.fullZAxisMap A U z := by
    apply FinePartition.A11.AmbientShear.fineA11AmbientShear_apply_of_pureLeftProj_eq_zero
    ext u
    change
      (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
          (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨zIndex, hzIndex⟩
    simp [Basis26.FullZIndex,
      FinePartition.FourthRowRank.pureLeftVariableIncl,
      NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable] at hzIndex
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, hshear,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_zAxis,
    FinePartition.SevenBlockData.a2ZCoordinateMap, LinearMap.comp_apply,
    FinePartition.SevenBlockData.a7ZFullCoordinateMap, LinearMap.comp_apply,
    FinePartition.SevenBlockData.a7ZCoordinateEquiv]
  change S.a7ZActualTransport H ((S.zCoordinateBasis A hnormal hUsup).repr z) =
    S.a7ZSemanticTransport H ((S.zCoordinateBasis A hnormal hUsup).repr z)
  exact LinearMap.congr_fun (S.a7ZActualTransport_eq_semantic H)
    ((S.zCoordinateBasis A hnormal hUsup).repr z)

section Step1ZAxis

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- The Step-1 `z`-pivot shear on the `z` axis: it adds to `z` the `q`-axis vector of the
Step-1 `z`-tail correction `σ`, which is the paper's substitution `z_k ↦ z_k + σ_k(q)` on
coefficient vectors.  The `z` axis is the only form-(18) axis this shear moves. -/
theorem step1ZAmbientShear_apply_zAxis
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Basis26.fullZAxisMap A U z) =
      Basis26.fullZAxisMap A U z +
        Basis26.fullQAxisMap A U (step1ZTailCorrection S H z) := by
  have hcorrection :
      step1ZSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullZAxisMap A U z)) =
        step1ZTailCorrection S H z := by
    change step1ZTailCorrection S H
        (threeWayZ (R := F2)
          (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              (Basis26.fullZAxisMap A U z)))) = _
    rw [threeWayZ_a2Projection_fullZAxisMap z]
  change Basis26.fullZAxisMap A U z +
      coreQAxisMap A U
        (step1ZSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.fullZAxisMap A U z))) = _
  rw [hcorrection]
  rfl

end FinePartition.Step1

end Step1ZAxis

/-- The basis-(26) coordinates of the second-row `z` axis (TR18-006 §5.5, Step 1, `z` clause).

On the original `z` axis, the full basis-(26) coordinate change is the five-block `z` coordinate
map plus the `q` coordinate map applied to the Step-1 `z`-tail correction: the paper's
`z_k ↦ z_k + σ_k(q)` in basis-(26) coordinates.

The extra summand lies in the `q` head (the matched `q` coordinates after the A₇ change;
`a7QFullCoordinateMap_range`), so statements about coordinates outside the `q` head are
unaffected by it. -/
theorem FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis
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
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullZAxisMap A U z)) =
      S.a7ZFullCoordinateMap A hnormal hUsup H z +
        S.a7QFullCoordinateMap H (FinePartition.Step1.step1ZTailCorrection S H z) := by
  have hstep :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (Basis26.fullZAxisMap A U z) =
        Basis26.fullZAxisMap A U z := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_correction_eq_zero
    have hY :
        threeWayY (R := F2)
            (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
              (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
                (Basis26.fullZAxisMap A U z))) = 0 := by
      ext y
      change (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
          (Sum.inr (Sum.inr (Sum.inl y))) = 0
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨zIndex, hzIndex⟩
      simp [Basis26.FullZIndex] at hzIndex
    simp [FinePartition.Step1.step1YSupportedCorrection, hY]
  have hstepP :
      FinePartition.Step1.step1AmbientShear A H (Basis26.fullZAxisMap A U z) =
        Basis26.fullZAxisMap A U z := by
    apply FinePartition.Step1.step1AmbientShear_eq_self_of_corePProj_eq_zero
    ext s
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    change (Finsupp.mapDomain (Basis26.FullZIndex A U) z)
        (Sum.inr (Sum.inl
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A
            s))) = 0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨zIndex, hzIndex⟩
    simp [Basis26.FullZIndex] at hzIndex
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, hstepP,
    LinearEquiv.trans_apply, hstep, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_zAxis S H z, map_add, map_add,
    S.postStep1Basis26CoordinateEquiv_apply_zAxis A hnormal hUsup H z,
    S.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup H
      (FinePartition.Step1.step1ZTailCorrection S H z)]

end Grassmann.Pseudorandom
