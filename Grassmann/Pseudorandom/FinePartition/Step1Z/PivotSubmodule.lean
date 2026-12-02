import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption

/-!
# TR18-006 §5.5 Step 1: the `z`-pivot shear on the fourth-row submodule

This file is part of Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), in which the `z`-pivots of the Lemma A.2 families
`A₁, A₃, A₅, A₇` absorb the `q` variables. The A.2 image of a submodule is its image under
the projection onto the `a` block and the `y,z` tail pairs, the coordinates on which Lemma A.2
operates.

The module `Grassmann.Pseudorandom.FinePartition.Step1Z.PivotShear` builds the ambient
automorphism `Φ = step1ZAmbientShear A U T` of the form-(18) coefficient space, and
`Grassmann.Pseudorandom.FinePartition.Step1Z.PivotAbsorption` chooses the Step-1 `T`. Both
work with individual coefficient vectors.

This file describes what the `z` clause does to the fourth-row coefficient
submodule `NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
A hPairDis`, called `W₄` here. The fourth row is used at the level of this submodule, so
the two facts Step 1 provides are stated there:

* `a2Image_step1ZFourthSubmodule`: the A.2 image of `Φ(W₄)` is the same submodule as the
  A.2 image of `W₄`, hence (`step1ZFourthThreeWaySubmodule_eq`) the A.2 three-way
  submodule that `FinePartition.SevenBlockData.hspan` constrains is unchanged. So every
  field of a `FinePartition.SevenBlockData` for `W₄` is also a field of a
  `SevenBlockData` for `Φ(W₄)`; the seven counts `n1, …, n7`,
  `NormalForm.BlockCount.YIndex`, `ZIndex` and `fourthA2Kernel` are unchanged,
  and `FinePartition.exists_sevenBlockData` and `Basis26.exists_source` apply as they
  are. (The same holds for the `y` clause,
  `FinePartition.Step1.a2Image_step1YFourthSubmodule`.)
* `exists_qFree_mem_step1ZFourthSubmodule`: inside `Φ(W₄)` every `z`-pivot
  column `A₁, A₃, A₅, A₇` has a lift with vanishing core-`q` readout, while
  its core-`p` readout is unchanged (`corePProj_step1ZAmbientShear`), so the
  `A₈` `p_{Δ₁}` normalisation and the `A₇a` `p_s` graph are kept.

## Implementation notes

The statements are about `Φ(W₄)`, not `W₄`, because `W₄` is not stable under `Φ`:
`Φ x = x + coreQAxisMap (T (a2Projection x))` adds a pure core-`q` coefficient vector,
which need not lie in `W₄`. Consequently composing the chosen lift with `Φ` gives a
`q`-free lift in `Φ(W₄)`, not in `W₄`. For a generic `A` the `A₇` row has no `q`-free
representative in `W₄` itself; producing one is what Step 1 does. The analogous
statements for the `y` clause are in `Grassmann.Pseudorandom.FinePartition.Step1Y.PivotSubmodule`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

variable {i l : ℕ}

/-- **The Step-1 `z`-normalised fourth-row coefficient submodule**: the image of
the fourth-row coefficient submodule under the ambient `z`-pivot shear. -/
def step1ZFourthSubmodule
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :=
  (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).map
    (step1ZAmbientShear A U T).toLinearMap

/-- **Step 1's `z` clause does not move the A.2 coefficient image of the fourth
row.**

The `z`-pivot shear writes into the core block, which the A.2 projection
forgets, so the A.2 image of the sheared fourth-row submodule is the *same
submodule* `NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule`. -/
theorem a2Image_step1ZFourthSubmodule
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    (step1ZFourthSubmodule A U (hPairDis := hPairDis) T).map
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U) =
      NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule A hPairDis := by
  rw [step1ZFourthSubmodule,
    NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule,
    ← Submodule.map_comp]
  refine congrArg (fun f => Submodule.map f _) ?_
  apply LinearMap.ext
  intro x
  exact a2Projection_step1ZAmbientShear A U T x

/-- **The three-way A.2 submodule constrained by `SevenBlockData.hspan` is unchanged.**

`FinePartition.SevenBlockData A hPairDis` constrains its seven blocks only
through `NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule`, and that
submodule is computed from the A.2 coefficient image, which
`a2Image_step1ZFourthSubmodule` shows the `z` clause preserves. Hence the seven
counts `n1, …, n7`, `NormalForm.BlockCount.YIndex`, `NormalForm.BlockCount.ZIndex`
and the whole `SevenBlockData` record are the same after Step 1's `z` clause. -/
theorem step1ZFourthThreeWaySubmodule_eq
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (T :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A) :
    ((step1ZFourthSubmodule A U (hPairDis := hPairDis) T).map
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U)).map
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap =
      NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis := by
  rw [a2Image_step1ZFourthSubmodule]
  rfl

/-! ### The `q`-free lifts that Step 1 supplies -/

variable {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The Step-1 image of the chosen A.2 lift of a column lies in the Step-1
`z`-normalised fourth-row submodule. -/
theorem step1ZShearedLift_mem
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        ((S.a2CoefficientLift H j :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
              hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) ∈
      step1ZFourthSubmodule A U (hPairDis := hPairDis) (step1ZSupportedCorrection S H) :=
  Submodule.mem_map_of_mem (S.a2CoefficientLift H j).2

/-- **TR18-006 §5.5 Step 1's `z` clause, at the submodule level.**

Inside the `z`-normalised fourth-row submodule every `z`-pivot column
(`A₁`, `A₃`, `A₅`, `A₇`) has a lift that has the prescribed A.2 projection,
is `q`-free, and keeps its original core-`p` readout. The `A₇` instance is
the paper's `A₇ = {z_k + σ(p, u)}`. -/
theorem exists_qFree_mem_step1ZFourthSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : ZPivotIndex S) :
    ∃ x ∈ step1ZFourthSubmodule A U (hPairDis := hPairDis) (step1ZSupportedCorrection S H),
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x =
          NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H (zPivotColumn S j) :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2) ∧
        NormalForm.BlockCount.coreQProj A U x = 0 ∧
          NormalForm.BlockCount.corePProj A U x =
            NormalForm.BlockCount.corePProjOnFourth A hPairDis
              (S.a2CoefficientLift H (zPivotColumn S j)) :=
  ⟨_, step1ZShearedLift_mem S H (zPivotColumn S j),
    a2Projection_step1ZAmbientShear A U (step1ZSupportedCorrection S H) _,
    coreQProj_step1ZAmbientShear_coefficientLift_eq_zero S H j,
    corePProj_step1ZAmbientShear A U (step1ZSupportedCorrection S H) _⟩

end FinePartition.Step1

end Grassmann.Pseudorandom
