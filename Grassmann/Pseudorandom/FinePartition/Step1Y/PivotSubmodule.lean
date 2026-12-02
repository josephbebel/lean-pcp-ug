import Grassmann.Pseudorandom.FinePartition.Step1Y.PivotAbsorption

/-!
# TR18-006 §5.5 Step 1: the `y`-pivot shear on the fourth-row submodule

This file is part of Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), in which the `y`-pivots of the Lemma A.2 families
`A₁, A₂, A₅, A₆` absorb the `p` variables. The A.2 image of a submodule is its image under
the projection onto the `a` block and the `y,z` tail pairs, the coordinates on which Lemma A.2
operates.

The module `Grassmann.Pseudorandom.FinePartition.Step1Y.PivotShear` builds the ambient
automorphism `Φ = step1YAmbientShear A U T` of the form-(18) coefficient space, and
`Grassmann.Pseudorandom.FinePartition.Step1Y.PivotAbsorption` chooses the Step-1 `T`. Both
work with individual coefficient vectors.

This file describes what Step 1 does to the fourth-row coefficient submodule
`NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis`,
called `W₄` here. The fourth row is used at the level of this submodule, so the two facts
Step 1 provides are stated there:

* `a2Image_step1YFourthSubmodule`: the A.2 image of `Φ(W₄)` is the same submodule as the
  A.2 image of `W₄`, hence (`step1YFourthThreeWaySubmodule_eq`) the A.2 three-way
  submodule that `FinePartition.SevenBlockData.hspan` constrains is unchanged. So every
  field of a `FinePartition.SevenBlockData` for `W₄` is also a field of a
  `SevenBlockData` for `Φ(W₄)`, and the seven counts `n1, …, n7` are unchanged.
* `exists_pFree_mem_step1YFourthSubmodule`: inside `Φ(W₄)` every `y`-pivot
  column `A₁, A₂, A₅, A₆` has a lift with vanishing core-`p` readout, while
  `exists_corePProj_eq_mem_step1YFourthSubmodule_of_not_isYPivotColumn` keeps
  the `A₃`, `A₄`, `A₇` readouts intact.

## Implementation notes

`W₄` is the image of the fourth quotient row space under a fixed basis
`repr`. The shear `Φ x = x + corePAxisMap (T (a2Projection x))` adds a pure
core-`p` coefficient vector and need not preserve `W₄`. Thus composing
a chosen lift with `Φ` gives a lift in `Φ(W₄)`, not in `W₄`.
In particular, the `Classical.choose` representative in `W₄` before the shear
need not be `p`-free; Step 1 produces `p`-free lifts only in the sheared submodule.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

variable {i l : ℕ}

/-- **The Step-1 `y`-normalised fourth-row coefficient submodule**: the image of
the fourth-row coefficient submodule under the ambient `y`-pivot shear. -/
def step1YFourthSubmodule
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).map
    (step1YAmbientShear A U T).toLinearMap

/-- **Step 1 does not move the A.2 coefficient image of the fourth row.**

The `y`-pivot shear writes into the core block, which the A.2 projection
forgets, so the A.2 image of the sheared fourth-row submodule is the *same
submodule* `NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule`. -/
theorem a2Image_step1YFourthSubmodule
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    (step1YFourthSubmodule A U (hPairDis := hPairDis) T).map
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U) =
      NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis := by
  rw [step1YFourthSubmodule,
    NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule,
    ← Submodule.map_comp]
  refine congrArg (fun f => Submodule.map f _) ?_
  apply LinearMap.ext
  intro x
  exact a2Projection_step1YAmbientShear A U T x

/-- **The three-way A.2 submodule constrained by `SevenBlockData.hspan` is unchanged.**

`FinePartition.SevenBlockData A hPairDis` constrains its seven blocks only
through `NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule`, and that
submodule is computed from the A.2 coefficient image, which
`a2Image_step1YFourthSubmodule` shows Step 1 preserves. Hence the seven counts
`n1, …, n7`, `NormalForm.BlockCount.YIndex`, `NormalForm.BlockCount.ZIndex` and
the whole `SevenBlockData` record are the same after Step 1. -/
theorem step1YFourthThreeWaySubmodule_eq
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A) :
    ((step1YFourthSubmodule A U (hPairDis := hPairDis) T).map
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U)).map
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap =
      NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis := by
  rw [a2Image_step1YFourthSubmodule]
  rfl

/-! ### The `p`-free lifts that Step 1 supplies -/

variable {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The Step-1 image of the chosen A.2 lift of a column lies in the Step-1
`y`-normalised fourth-row submodule. -/
theorem step1YShearedLift_mem
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) :
    step1YAmbientShear A U (step1YCorrection S H)
        ((S.a2CoefficientLift H j :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
              hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) ∈
      step1YFourthSubmodule A U (hPairDis := hPairDis) (step1YCorrection S H) :=
  Submodule.mem_map_of_mem (S.a2CoefficientLift H j).2

/-- **TR18-006 §5.5 Step 1, at the submodule level.**

Inside the `y`-normalised fourth-row submodule every `y`-pivot column
(`A₁`, `A₂`, `A₅`, `A₆`) has a lift that has the prescribed A.2 projection
and is `p`-free. The module `Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidual`
uses this at its targets `P₀ = p_{Δ₀'}` and `P₀'' = p_{Δ₀''}`. -/
theorem exists_pFree_mem_step1YFourthSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : IsYPivotColumn j) :
    ∃ x ∈ step1YFourthSubmodule A U (hPairDis := hPairDis) (step1YCorrection S H),
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x =
          NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H j :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2) ∧
        NormalForm.BlockCount.corePProj A U x = 0 :=
  ⟨_, step1YShearedLift_mem S H j,
    a2Projection_step1YAmbientShear A U (step1YCorrection S H) _,
    corePProj_step1YAmbientShear_coefficientLift_eq_zero S H j hj⟩

/-- **Step 1 leaves the `A₃`, `A₄`, `A₇` core-`p` readouts alone**, at the
submodule level: the `A₈` `p_i` pivot and the `A₇a` `p_s` graph survive. -/
theorem exists_corePProj_eq_mem_step1YFourthSubmodule_of_not_isYPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : ¬ IsYPivotColumn j) :
    ∃ x ∈ step1YFourthSubmodule A U (hPairDis := hPairDis) (step1YCorrection S H),
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x =
          NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H j :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2) ∧
        NormalForm.BlockCount.corePProj A U x =
          NormalForm.BlockCount.corePProjOnFourth A hPairDis (S.a2CoefficientLift H j) :=
  ⟨_, step1YShearedLift_mem S H j,
    a2Projection_step1YAmbientShear A U (step1YCorrection S H) _,
    corePProj_step1YAmbientShear_coefficientLift_of_not_isYPivotColumn S H j hj⟩

end FinePartition.Step1

end Grassmann.Pseudorandom
