import Grassmann.Pseudorandom.Basis26.FourthRowA7.Shear
import Grassmann.Pseudorandom.Basis26.SecondRowZ.Transport
import Grassmann.Pseudorandom.Basis26.SecondRow.QCoordinates
import Grassmann.Pseudorandom.Basis26.Routing.PureLeftChart

/-!
# Fourth-row A7 residual decomposition

This file follows the seventh Lemma A.2 block `A₇ = {z_k + σ(p, u) : k ∈ Ψ₇}` of the fourth row
(`M₄`) through the changes of coordinates of §5.5 of Khot–Minzer–Safra, "Pseudorandom sets in
Grassmann graph have near-perfect expansion" (ECCC TR18-006): the *A7 coordinate change* (Step 2,
which splits `A₇` along its graph map `z_{Ψ₇} → p_{Δ₀}` into `A₇a` and `A₇b`), the *A11 shear*
(Step 3, which splits `Span(A₁₁)`, `A₁₁ = {q_j : j ∈ Ω₂}`, and moves part of it into `A₁₂`), and
the three Step 1 pivot shears.

The fourth-row lift of the seventh Lemma A.2 block can carry a core `σ` term. After the
matched-core and A7 coordinate changes its coordinates split into a residual core contribution
and the graph coordinates of equation (26)
(`Basis26.FourthRow.a7Coordinates_eq_residual_add_graph`). This file extends the decomposition through the A11 shear and the three Step 1 shears: in
basis-(26) coordinates the lift is the residual `Basis26.FourthRow.fullA7ResidualMap` (core
`σ` term, A11 correction and Step 1 `p`- and `z`-corrections) plus the graph row
(`Basis26.FourthRow.fullBasisCoordinates_a7`). This is the triangular decomposition that
equation (29) clears at the level of Fourier sums.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- Splitting the sum of vectors supported on the two direct-sum axes
recovers the original pair. -/
theorem FinePartition.MatchedCoreCoordinates.sumEquiv_add_axes
    {α β : Type*} (left : α →₀ F2) (right : β →₀ F2) :
    Finsupp.sumFinsuppLEquivProdFinsupp F2
        (Finsupp.mapDomain Sum.inl left + Finsupp.mapDomain Sum.inr right) =
      (left, right) := by
  rw [map_add,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
    FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr]
  simp

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (S : FinePartition.SevenBlockData A hPairDis)
variable (H : Basis26.FinePartition A hPairDis)

/-- Under `postStep1Basis26CoordinateEquiv` (the A11 shear, then the A7 coordinate change), the
simultaneous coordinates of `x` are those of `x` without the A11 shear plus those of its A11
correction (the image of `x` under the nilpotent part of the shear). -/
theorem FinePartition.SevenBlockData.postStep1BasisCoordinates_eq_preA11_add_correction
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H x) =
      S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H x) +
        S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H x)) := by
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (x + FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H x)) = _
  rw [map_add, map_add]

/-- The full basis-(26) coordinates of `x`: apply the three Step 1 pivot shears to `x`, then
split the A11 shear into the identity part and its correction, as in
`postStep1BasisCoordinates_eq_preA11_add_correction`. -/
theorem FinePartition.SevenBlockData.fullBasisCoordinates_eq_preA11_add_correction
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H x) =
      S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H
            (FinePartition.Step1.step1ZAmbientShear A U
              (FinePartition.Step1.step1ZSupportedCorrection S H)
              (FinePartition.Step1.step1YAmbientShear A U
                (FinePartition.Step1.step1YSupportedCorrection S H)
                (FinePartition.Step1.step1AmbientShear A H x)))) +
        S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H
              (FinePartition.Step1.step1ZAmbientShear A U
                (FinePartition.Step1.step1ZSupportedCorrection S H)
                (FinePartition.Step1.step1YAmbientShear A U
                  (FinePartition.Step1.step1YSupportedCorrection S H)
                  (FinePartition.Step1.step1AmbientShear A H x))))) := by
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  exact S.postStep1BasisCoordinates_eq_preA11_add_correction A H hnormal hUsup _

/-- The component of the matched A7 coordinates of the seventh-block lift outside the A7
coefficient index: the core `σ` residual that equation (29) clears. -/
noncomputable def Basis26.FourthRow.a7ResidualMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2] (S.a7CoefficientRestIndex H →₀ F2) :=
  (LinearMap.fst F2 _ _).comp
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap.comp
      ((S.a7MatchedCoordinateEquiv H).toLinearMap.comp
        (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup)))

/-- After the matched-core and A7 coordinate changes, the coordinates of the seventh-block lift
of `z` are its `σ` residual `a7ResidualMap z` plus the graph coordinates `a7GraphSplitMap z` of
equation (26). -/
theorem Basis26.FourthRow.a7Coordinates_eq_residual_add_graph
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : S.z7Submodule) :
    S.a7MatchedCoordinateEquiv H
        (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup z) =
      Finsupp.mapDomain Sum.inl
          (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A S H z) := by
  apply (Finsupp.sumFinsuppLEquivProdFinsupp F2).injective
  calc
    Finsupp.sumFinsuppLEquivProdFinsupp F2
          (S.a7MatchedCoordinateEquiv H
            (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup z)) =
        (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z,
          Basis26.FourthRow.a7GraphSplitMap A S H z) := by
      apply Prod.ext
      · rfl
      · change
          Basis26.FourthRow.a7RightProjection A S H
              (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup z) =
            Basis26.FourthRow.a7GraphSplitMap A S H z
        exact LinearMap.congr_fun
          (Basis26.FourthRow.a7RightProjection_comp_inputMap
            A S H hnormal hUsup) z
    _ = Finsupp.sumFinsuppLEquivProdFinsupp F2
          (Finsupp.mapDomain Sum.inl
              (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A S H z)) := by
      exact (FinePartition.MatchedCoreCoordinates.sumEquiv_add_axes _ _).symm

/-- The decomposition `a7Coordinates_eq_residual_add_graph` in simultaneous coordinates: the
graph row is unchanged by the simultaneous refinement. -/
theorem Basis26.FourthRow.fullA7SimultaneousCoordinates_a7
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : S.z7Submodule) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup z)) =
      S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z)) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A S H z) := by
  calc
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
              (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A S H z)) := by
      exact congrArg (S.fullA7SimultaneousCoordinateEquiv H)
        (Basis26.FourthRow.a7Coordinates_eq_residual_add_graph
          A S H hnormal hUsup z)
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z)) +
        S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A S H z)) := by
      exact map_add _ _ _
    _ = _ := by
      exact congrArg₂ (fun x y => x + y) rfl
        (S.fullA7SimultaneousCoordinateEquiv_right H
          (Basis26.FourthRow.a7GraphSplitMap A S H z))

/-- The lift of the `j`-th A7 range vector has simultaneous coordinates equal to its `σ`
residual plus the paired live `Z0`/`P0` row of equation (26) (the `z_{Ψ₇a}` and `p_{Δ₀'}`
coordinates `j`). -/
theorem Basis26.FourthRow.fullA7SimultaneousCoordinates_a7Range
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : Fin (S.a7RangeRank H)) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup
            (S.a7RangeVector H j))) =
      S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
              (S.a7RangeVector H j))) +
        Finsupp.mapDomain Sum.inr
          ((Finsupp.single (Sum.inl (Sum.inl j)) 1 +
              Finsupp.single (Sum.inr (Sum.inl j)) 1) :
            S.a7CoefficientIndex H →₀ F2) := by
  calc
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
              (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
                (S.a7RangeVector H j)) +
            Finsupp.mapDomain Sum.inr
              (Basis26.FourthRow.a7GraphSplitMap A S H
                (S.a7RangeVector H j))) := by
      exact congrArg (S.fullA7SimultaneousCoordinateEquiv H)
        (Basis26.FourthRow.a7Coordinates_eq_residual_add_graph
          A S H hnormal hUsup (S.a7RangeVector H j))
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
              (S.a7RangeVector H j))) +
        S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inr
            (Basis26.FourthRow.a7GraphSplitMap A S H
              (S.a7RangeVector H j))) := by
      exact map_add _ _ _
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (Finsupp.mapDomain Sum.inl
            (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
              (S.a7RangeVector H j))) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A S H
            (S.a7RangeVector H j)) := by
      exact congrArg
        (fun x =>
          S.fullA7SimultaneousCoordinateEquiv H
              (Finsupp.mapDomain Sum.inl
                (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
                  (S.a7RangeVector H j))) + x)
        (S.fullA7SimultaneousCoordinateEquiv_right H
          (Basis26.FourthRow.a7GraphSplitMap A S H
            (S.a7RangeVector H j)))
    _ = _ := by
      exact congrArg
        (fun x =>
          S.fullA7SimultaneousCoordinateEquiv H
              (Finsupp.mapDomain Sum.inl
                (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup
                  (S.a7RangeVector H j))) +
            Finsupp.mapDomain Sum.inr x)
        (Basis26.FourthRow.a7GraphSplitMap_apply_range A S H j)

/-- The seventh-block lift as a map into the full form-(18) coefficient space. -/
noncomputable def Basis26.FourthRow.a7AmbientLift :
    S.z7Submodule →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A hPairDis).subtype.comp
    (Basis26.FourthRow.a7CoefficientLift A S H)

/-- The Step 1 `y`-pivot shear fixes the seventh-block lift: the Lemma A.2 projection of the lift
is `((0, 0), z₇)`, so its `y` part, and hence the correction, vanishes. -/
theorem Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
    (z : S.z7Submodule) :
    FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection S H)
        (Basis26.FourthRow.a7AmbientLift A S H z) =
      Basis26.FourthRow.a7AmbientLift A S H z := by
  apply FinePartition.Step1.step1YAmbientShear_eq_self_of_correction_eq_zero
  apply FinePartition.Step1.step1YSupportedCorrection_eq_zero_of_threeWayY_eq_zero
  let yProjection :
      S.z7Submodule →ₗ[F2] (NormalForm.BlockCount.YIndex A →₀ F2) :=
    (threeWayY (R := F2)).comp
      ((NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap.comp
        ((NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U).comp
          (Basis26.FourthRow.a7AmbientLift A S H)))
  change yProjection z = 0
  have hyProjection : yProjection = 0 := by
    apply S.z7CoordinateBasis.ext
    intro k
    change threeWayY (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Basis26.FourthRow.a7AmbientLift A S H
              (S.z7CoordinateBasis k)))) = 0
    have hlift :
        Basis26.FourthRow.a7AmbientLift A S H (S.z7CoordinateBasis k) =
          ((S.a2CoefficientLift H (Sum.inr (Sum.inr k)) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
              →₀ F2) := by
      change
        ((Basis26.FourthRow.a7CoefficientLift A S H
            (S.z7CoordinateBasis k) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
            hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
            →₀ F2) = _
      rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
    rw [hlift]
    rw [show
      NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H (Sum.inr (Sum.inr k)) :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
                →₀ F2)) =
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
          (S.a2CoefficientLift H (Sum.inr (Sum.inr k))) from rfl,
      S.a2Projection_apply_coefficientLift H (Sum.inr (Sum.inr k))]
    rfl
  exact LinearMap.congr_fun hyProjection z

/-- The A11 correction of the seventh-block lift (the image under the nilpotent part of the A11
shear), in simultaneous A7 coordinates. -/
noncomputable def Basis26.FourthRow.a7A11CorrectionMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2]
      (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (S.fullA7SimultaneousCoordinateEquiv H).toLinearMap.comp
    ((S.fullA7CoordinateEquiv A hnormal hUsup H).toLinearMap.comp
      ((FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H).comp
        (Basis26.FourthRow.a7AmbientLift A S H)))

/-- The pure-left vector that the `p` clause of TR18-006 §5.5 Step 1 adds to the `A₇` row.
`Φ_P` (`FinePartition.Step1.step1PCorrection`) reads the core-`p` part of the seventh-block lift,
the `σ(p)` tail of the paper's `A₇ = {z_k + σ(p, u)}`, and returns the absorbed `u`-content. -/
noncomputable def Basis26.FourthRow.a7Step1PCorrection :
    S.z7Submodule →ₗ[F2] FinePartition.FourthRowRank.PureLeftCoeff A :=
  (FinePartition.Step1.step1PCorrection A H).comp
    ((NormalForm.BlockCount.corePProj A U).comp
      (Basis26.FourthRow.a7AmbientLift A S H))

/-- The Step 1 `p`-pivot shear adds to the seventh-block lift the pure-left vector
`a7Step1PCorrection z`. -/
theorem Basis26.FourthRow.step1AmbientShear_a7AmbientLift
    (z : S.z7Submodule) :
    FinePartition.Step1.step1AmbientShear A H
        (Basis26.FourthRow.a7AmbientLift A S H z) =
      Basis26.FourthRow.a7AmbientLift A S H z +
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (Basis26.FourthRow.a7Step1PCorrection A S H z) :=
  rfl

/-- The basis-(26) coordinates of the Step 1 `p` correction of the `A₇` row: the pure-left vector
`a7Step1PCorrection z`, read through `postStep1Basis26CoordinateEquiv`. -/
noncomputable def Basis26.FourthRow.a7Step1PCorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2] (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (S.fullA7SimultaneousCoordinateEquiv H).toLinearMap.comp
    ((S.postStep1Basis26CoordinateEquiv A hnormal hUsup H).toLinearMap.comp
      ((FinePartition.A11.AmbientShear.pureLeftAxisMap A U).comp
        (Basis26.FourthRow.a7Step1PCorrection A S H)))

/-- The core-`q` vector that the `z` clause of TR18-006 §5.5 Step 1 adds to the `A₇` row. `Φ_Z`
(`FinePartition.Step1.step1ZSupportedCorrection`) reads the Lemma A.2 projection of the
seventh-block lift and returns a core-`q` vector. -/
noncomputable def Basis26.FourthRow.a7Step1ZCorrection :
    S.z7Submodule →ₗ[F2] NormalForm.BlockCount.CoreQ A :=
  (FinePartition.Step1.step1ZSupportedCorrection S H).comp
    ((NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U).comp
      (Basis26.FourthRow.a7AmbientLift A S H))

/-- The Step 1 `z`-pivot shear adds to the seventh-block lift the core-`q` vector
`a7Step1ZCorrection z`. -/
theorem Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift
    (z : S.z7Submodule) :
    FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection S H)
        (Basis26.FourthRow.a7AmbientLift A S H z) =
      Basis26.FourthRow.a7AmbientLift A S H z +
        FinePartition.Step1.coreQAxisMap A U
          (Basis26.FourthRow.a7Step1ZCorrection A S H z) :=
  rfl

/-- The basis-(26) coordinates of the Step 1 `z` correction of the `A₇` row: the core-`q` vector
`a7Step1ZCorrection z`, read through `postStep1Basis26CoordinateEquiv`. -/
noncomputable def Basis26.FourthRow.a7Step1ZCorrectionCoordinates
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2] (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (S.fullA7SimultaneousCoordinateEquiv H).toLinearMap.comp
    ((S.postStep1Basis26CoordinateEquiv A hnormal hUsup H).toLinearMap.comp
      ((FinePartition.Step1.coreQAxisMap A U).comp
        (Basis26.FourthRow.a7Step1ZCorrection A S H)))

/-- The residual of the seventh-block row in basis-(26) coordinates: its core `σ` residual
(`a7ResidualMap`, in simultaneous coordinates), plus its A11 correction, plus the Step 1 `z`-
and `p`-corrections. -/
noncomputable def Basis26.FourthRow.fullA7ResidualMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    S.z7Submodule →ₗ[F2]
      (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  ((S.fullA7SimultaneousCoordinateEquiv H).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2 Sum.inl).comp
          (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup)) +
      Basis26.FourthRow.a7A11CorrectionMap A S H hnormal hUsup) +
    (Basis26.FourthRow.a7Step1ZCorrectionCoordinates A S H hnormal hUsup +
      Basis26.FourthRow.a7Step1PCorrectionCoordinates A S H hnormal hUsup)

/-- Without the Step 1 shears (under `postStep1Basis26CoordinateEquiv`), the simultaneous
coordinates of the seventh-block lift are its core `σ` residual plus its A11 correction plus
the graph row `a7GraphSplitMap z`. -/
theorem Basis26.FourthRow.postStep1BasisCoordinates_a7
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : S.z7Submodule) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (Basis26.FourthRow.a7AmbientLift A S H z)) =
      (S.fullA7SimultaneousCoordinateEquiv H
            (Finsupp.mapDomain Sum.inl
              (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z)) +
          Basis26.FourthRow.a7A11CorrectionMap A S H hnormal hUsup z) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A S H z) := by
  calc
    _ = S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H
            (Basis26.FourthRow.a7AmbientLift A S H z)) +
        S.fullA7SimultaneousCoordinateEquiv H
          (S.fullA7CoordinateEquiv A hnormal hUsup H
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent A H
              (Basis26.FourthRow.a7AmbientLift A S H z))) :=
      S.postStep1BasisCoordinates_eq_preA11_add_correction A H hnormal hUsup
        (Basis26.FourthRow.a7AmbientLift A S H z)
    _ = _ := by
      change
        S.fullA7SimultaneousCoordinateEquiv H
            (S.a7MatchedCoordinateEquiv H
              (Basis26.FourthRow.a7FineMatchedInputMap A S H hnormal hUsup z)) +
          _ = _
      calc
        _ = (S.fullA7SimultaneousCoordinateEquiv H
                (Finsupp.mapDomain Sum.inl
                  (Basis26.FourthRow.a7ResidualMap A S H hnormal hUsup z)) +
              Finsupp.mapDomain Sum.inr
                (Basis26.FourthRow.a7GraphSplitMap A S H z)) + _ := by
          exact congrArg₂ (fun x y => x + y)
            (Basis26.FourthRow.fullA7SimultaneousCoordinates_a7
              A S H hnormal hUsup z) rfl
        _ = _ := by
          unfold Basis26.FourthRow.a7A11CorrectionMap
          simp only [LinearMap.comp_apply]
          ac_rfl

/-- The full basis-(26) coordinates of the seventh-block lift are its coordinates under
`postStep1Basis26CoordinateEquiv` plus those of the Step 1 `z`-correction and of the Step 1
`p`-correction (the `y`-pivot shear fixes the lift). This step is stated separately because its
definitional unfolding is expensive. -/
theorem Basis26.FourthRow.fullBasis26Coordinates_a7AmbientLift_eq_add
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : S.z7Submodule) :
    S.fullBasis26CoordinateEquiv A hnormal hUsup H
        (Basis26.FourthRow.a7AmbientLift A S H z) =
      (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
            (Basis26.FourthRow.a7AmbientLift A S H z) +
          S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
            (FinePartition.Step1.coreQAxisMap A U
              (Basis26.FourthRow.a7Step1ZCorrection A S H z))) +
        S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (Basis26.FourthRow.a7Step1PCorrection A S H z)) := by
  have hY :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (FinePartition.Step1.step1AmbientShear A H
            (Basis26.FourthRow.a7AmbientLift A S H z)) =
        Basis26.FourthRow.a7AmbientLift A S H z +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (Basis26.FourthRow.a7Step1PCorrection A S H z) :=
    (congrArg
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H))
        (Basis26.FourthRow.step1AmbientShear_a7AmbientLift A S H z)).trans
      ((map_add _ _ _).trans
        (congrArg₂ (fun a b => a + b)
          (Basis26.FourthRow.step1YAmbientShear_a7AmbientLift A S H z)
          (FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis A S H _)))
  have hZ :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection S H)
          (Basis26.FourthRow.a7AmbientLift A S H z +
            FinePartition.A11.AmbientShear.pureLeftAxisMap A U
              (Basis26.FourthRow.a7Step1PCorrection A S H z)) =
        (Basis26.FourthRow.a7AmbientLift A S H z +
            FinePartition.Step1.coreQAxisMap A U
              (Basis26.FourthRow.a7Step1ZCorrection A S H z)) +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (Basis26.FourthRow.a7Step1PCorrection A S H z) :=
    (map_add _ _ _).trans
      (congrArg₂ (fun a b => a + b)
        (Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift A S H z)
        (FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis S H _))
  have hshear :=
    (congrArg
      (FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection S H)) hY).trans hZ
  show S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (FinePartition.Step1.step1ZAmbientShear A U
        (FinePartition.Step1.step1ZSupportedCorrection S H)
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection S H)
          (FinePartition.Step1.step1AmbientShear A H
            (Basis26.FourthRow.a7AmbientLift A S H z)))) = _
  exact (congrArg (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H) hshear).trans
    ((map_add _ _ _).trans (congrArg₂ (fun a b => a + b) (map_add _ _ _) rfl))

/-- Equation (29) for the seventh block of the fourth row, in basis-(26) coordinates: the lift
of `z` is its residual `fullA7ResidualMap z` plus the graph row `a7GraphSplitMap z`.

The residual contains the Step 1 corrections. The `z` clause of TR18-006 §5.5 Step 1 absorbs
`(v, q, w)` into the pivot `z` variables; its contribution is one core-`q` vector, which lies in
the `Q` head block and removes the `q` content of the `A₇` row
(`Basis26.FourthRow.coreQProj_step1ZAmbientShear_a7AmbientLift`). -/
theorem Basis26.FourthRow.fullBasisCoordinates_a7
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (z : S.z7Submodule) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullBasis26CoordinateEquiv A hnormal hUsup H
          (Basis26.FourthRow.a7AmbientLift A S H z)) =
      Basis26.FourthRow.fullA7ResidualMap A S H hnormal hUsup z +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.a7GraphSplitMap A S H z) := by
  refine ((congrArg (S.fullA7SimultaneousCoordinateEquiv H)
      (Basis26.FourthRow.fullBasis26Coordinates_a7AmbientLift_eq_add
        A S H hnormal hUsup z)).trans
    ((map_add _ _ _).trans
      (congrArg₂ (fun a b => a + b) (map_add _ _ _) rfl))).trans ?_
  refine (congrArg₂ (fun a b => a + b)
    (congrArg₂ (fun a b => a + b)
      (Basis26.FourthRow.postStep1BasisCoordinates_a7 A S H hnormal hUsup z)
      rfl)
    rfl).trans ?_
  unfold Basis26.FourthRow.fullA7ResidualMap
    Basis26.FourthRow.a7Step1ZCorrectionCoordinates
    Basis26.FourthRow.a7Step1PCorrectionCoordinates
  simp only [LinearMap.add_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.lmapDomain_apply]
  abel

end

end Grassmann.Pseudorandom
