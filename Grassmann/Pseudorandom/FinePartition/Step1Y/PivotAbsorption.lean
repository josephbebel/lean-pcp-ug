import Grassmann.Pseudorandom.FinePartition.Step1Y.PivotShear
import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis

/-!
# TR18-006 §5.5 Step 1: the `y`-pivot absorption on the seven A.2 blocks

This file is part of Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The seven A.2 blocks are the families
`A₁, …, A₇` of basis (19) produced by Lemma A.2 (Appendix A), and the A.2 projection keeps
the `a` block and the `y,z` tail pairs on which that lemma operates.

The module `Grassmann.Pseudorandom.FinePartition.Step1Y.PivotShear` builds the ambient
automorphism `y_j ↦ y_j + σ_j(p)` for an arbitrary absorption map `T` and proves two facts
about it:

* `a2Projection_step1YAmbientShear`: the A.2 projection is unchanged, so the
  seven-block family, `NormalForm.BlockCount.YIndex` and
  `FinePartition.SevenBlockData` do not change;
* `corePProj_step1YAmbientShear_eq_zero`: a vector becomes `p`-free as soon as
  `T` reproduces its core-`p` readout from its A.2 projection.

This file makes the Step-1 choice of `T` and applies both facts to it.

The choice follows the paper. `AppendixA2.sevenBlockFamily` is indexed by
`(((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇)`, and the blocks that carry a
`y`-pivot are exactly `ι₁ (A₁), ι₂ (A₂), ι₅ (A₅), ι₆ (A₆)`: in §5.5 Step 1,
`A₁, A₂, A₅, A₆` are the four blocks whose displayed row begins `… + y_j + …`.
`A₃` has a `z`-pivot (it absorbs `v,q,w`, not `p,u`), `A₄` has an `a`-pivot (which
absorbs nothing) and `A₇` has a `z`-pivot; those three keep their `σ(p,u)`, which is why
`A₃` and `A₄` are the two residual columns of `K₄` (the variables on which `λ₄` is
Fourier-expanded) in the proof of Lemma 7.2.

So `step1YValue` is the core-`p` readout of the chosen A.2 lift on `ι₁, ι₂, ι₅,
ι₆` and `0` on `ι₃, ι₄, ι₇`. Because the seven-block family is linearly
independent (`AppendixA2.sevenBlockFamily_linearIndependent_of_components`, the
same fact that makes it a basis of the A.2 image), such a `T` exists by
`exists_linearMap_apply_of_linearIndependent`. Setting `T` to zero on `ι₃, ι₄, ι₇`
keeps the `A₈` `p_i` pivot and the `A₇a` `p_s` graph intact through Step 1.

The file also builds `step1YTailCorrection`, a correction that reads only the `y`
coordinates, together with its transport `step1YSupportedCorrection` to the A.2
coefficient coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-! ### Prescribing a linear map on a linearly independent family -/

/-- Over a field a linear map may be prescribed **arbitrarily** on a linearly
independent family: extend the family to a basis of its span, define the map
there, and kill a complement. -/
theorem exists_linearMap_apply_of_linearIndependent
    {F M N ι : Type*} [Field F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N]
    (f : ι → M) (hf : LinearIndependent F f) (g : ι → N) :
    ∃ T : M →ₗ[F] N, ∀ j, T (f j) = g j := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range f))
  refine ⟨((linearIndependentSpanBasis f hf).constr F g).comp
      ((Submodule.span F (Set.range f)).projectionOnto C hC), ?_⟩
  intro j
  have hmem : f j ∈ Submodule.span F (Set.range f) := Submodule.subset_span ⟨j, rfl⟩
  have hproj :
      (Submodule.span F (Set.range f)).projectionOnto C hC (f j) = ⟨f j, hmem⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hC hmem
  have hbasis : linearIndependentSpanBasis f hf j = ⟨f j, hmem⟩ :=
    Subtype.ext (linearIndependentSpanBasis_coe_apply f hf j)
  simp only [LinearMap.comp_apply, hproj, ← hbasis]
  exact Module.Basis.constr_basis _ _ _ _

namespace FinePartition.Step1

/-! ### The Step-1 `y`-pivot columns -/

/-- The four Lemma A.2 blocks that carry a `y`-pivot, hence absorb `(v, p, u)`:
`A₁ = ι₁`, `A₂ = ι₂`, `A₅ = ι₅`, `A₆ = ι₆`.  `A₃ = ι₃` (a `z`-pivot), `A₄ = ι₄`
(an `a`-pivot) and `A₇ = ι₇` (a `z`-pivot) are the three blocks Step 1 leaves
alone. -/
def IsYPivotColumn {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ : Type*} :
    FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → Prop
  | Sum.inl (Sum.inl (Sum.inl _)) => True
  | Sum.inr (Sum.inl _) => True
  | _ => False

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The Step-1 absorption value carried by one A.2 column: the core-`p` content
of the chosen lift at a `y`-pivot column, and `0` at the `A₃`, `A₄`, `A₇`
columns. -/
def step1YValue
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    S.a2Index → NormalForm.BlockCount.CoreP A
  | Sum.inl (Sum.inl (Sum.inl j)) =>
      NormalForm.BlockCount.corePProjOnFourth A hPairDis
        (S.a2CoefficientLift H (Sum.inl (Sum.inl (Sum.inl j))))
  | Sum.inr (Sum.inl j) =>
      NormalForm.BlockCount.corePProjOnFourth A hPairDis
        (S.a2CoefficientLift H (Sum.inr (Sum.inl j)))
  | Sum.inl (Sum.inl (Sum.inr _)) => 0
  | Sum.inl (Sum.inr _) => 0
  | Sum.inr (Sum.inr _) => 0

/-- At a `y`-pivot column the Step-1 value is the full core-`p` readout of the
chosen lift. -/
theorem step1YValue_of_isYPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : IsYPivotColumn j) :
    step1YValue S H j =
      NormalForm.BlockCount.corePProjOnFourth A hPairDis (S.a2CoefficientLift H j) := by
  match j with
  | Sum.inl (Sum.inl (Sum.inl _)) => rfl
  | Sum.inr (Sum.inl _) => rfl
  | Sum.inl (Sum.inl (Sum.inr _)) => exact absurd hj (by simp [IsYPivotColumn])
  | Sum.inl (Sum.inr _) => exact absurd hj (by simp [IsYPivotColumn])
  | Sum.inr (Sum.inr _) => exact absurd hj (by simp [IsYPivotColumn])

/-- Away from the `y`-pivot columns the Step-1 value is zero — this is what
keeps the `A₈` `p_i` pivot and the `A₇a` `p_s` graph alive through Step 1. -/
theorem step1YValue_of_not_isYPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : ¬ IsYPivotColumn j) :
    step1YValue S H j = 0 := by
  match j with
  | Sum.inl (Sum.inl (Sum.inl _)) => exact absurd trivial hj
  | Sum.inr (Sum.inl _) => exact absurd trivial hj
  | Sum.inl (Sum.inl (Sum.inr _)) => rfl
  | Sum.inl (Sum.inr _) => rfl
  | Sum.inr (Sum.inr _) => rfl

/-! ### The Step-1 correction map -/

/-- The seven-block family read in the A.2 three-way space, i.e. the family of
A.2 columns of the fourth row. -/
abbrev a2Columns (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2Index → NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U :=
  AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4
    S.y5 S.z5 S.y6 S.z7

theorem a2Columns_linearIndependent (S : FinePartition.SevenBlockData A hPairDis) :
    LinearIndependent F2 (a2Columns (U := U) (hPairDis := hPairDis) S) :=
  AppendixA2.sevenBlockFamily_linearIndependent_of_components
    S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3 S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7
    S.hA S.hY S.hZ

/-! ### The correction supported on the `y` coordinates, used to re-coordinate form (18) -/

/-- The four `y`-pivot blocks, indexed in the same order as
`AppendixA2.yFamily`: `A₁`, `A₂`, `A₅`, `A₆`. -/
abbrev YPivotIndex (S : FinePartition.SevenBlockData A hPairDis) :=
  (((Fin S.n1 ⊕ Fin S.n2) ⊕ Fin S.n5) ⊕ Fin S.n6)

/-- Include a `y`-pivot index into the complete seven-block family. -/
def yPivotColumn (S : FinePartition.SevenBlockData A hPairDis) :
    YPivotIndex S → S.a2Index
  | Sum.inl (Sum.inl (Sum.inl j)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))
  | Sum.inl (Sum.inl (Sum.inr j)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))
  | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl (Sum.inl j))
  | Sum.inr j => Sum.inr (Sum.inl (Sum.inr j))

/-- The `y` component of a `y`-pivot A.2 column is its corresponding member of
the independent `yFamily`. -/
theorem threeWayY_a2Columns_yPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis) (j : YPivotIndex S) :
    threeWayY (R := F2)
        (a2Columns (U := U) (hPairDis := hPairDis) S (yPivotColumn S j)) =
      AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6 j := by
  rcases j with (((j | j) | j) | j) <;> rfl

/-- A linear map on the `y`-tail space can be chosen to reproduce the core-`p` readout of
every `y`-pivot lift. Unlike the correction `step1YCorrection` on the full A.2 space, such a
map does not read the `a` or `z` coordinates, so it induces a change of basis of the
form-(18) `y` family. -/
theorem exists_step1YTailCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    ∃ T : (NormalForm.BlockCount.YIndex A →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A,
      ∀ j : YPivotIndex S,
        T (AppendixA2.yFamily S.y1 S.y2 S.y5 S.y6 j) =
          NormalForm.BlockCount.corePProjOnFourth A hPairDis
            (S.a2CoefficientLift H (yPivotColumn S j)) :=
  exists_linearMap_apply_of_linearIndependent _ S.hY _

/-- The Step-1 correction on the `y`-tail space: a linear map, chosen by
`exists_step1YTailCorrection`, that sends each member of `AppendixA2.yFamily` to the
core-`p` readout of the corresponding `y`-pivot lift. -/
noncomputable def step1YTailCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (NormalForm.BlockCount.YIndex A →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  Classical.choose (exists_step1YTailCorrection S H)

/-- The `y`-tail correction transported to the retained A.2 coefficient
coordinates. It factors through `threeWayY`, so it does not depend on the `a` and `z`
coordinates. -/
noncomputable def step1YSupportedCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (step1YTailCorrection S H).comp
    ((threeWayY (R := F2)).comp
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap)

/-- The supported Step-1 correction vanishes whenever the `y` component of its
A.2 input vanishes. -/
theorem step1YSupportedCorrection_eq_zero_of_threeWayY_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2)
    (hx : threeWayY (R := F2)
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U x) = 0) :
    step1YSupportedCorrection S H x = 0 := by
  simp [step1YSupportedCorrection, LinearMap.comp_apply, hx]

/-- The Step-1 `y`-pivot shear fixes every complete coefficient vector
whose retained A.2 projection has zero `y` component. -/
theorem step1YAmbientShear_eq_self_of_threeWayY_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2)
    (hx : threeWayY (R := F2)
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = 0) :
    step1YAmbientShear A U (step1YSupportedCorrection S H) x = x := by
  apply step1YAmbientShear_eq_self_of_correction_eq_zero
  exact step1YSupportedCorrection_eq_zero_of_threeWayY_eq_zero S H _ hx

/-- On each of `A₁`, `A₂`, `A₅` and `A₆`, the supported correction applied
to the A.2 projection is exactly the lift's core-`p` readout. -/
theorem step1YSupportedCorrection_a2Projection_coefficientLift
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : YPivotIndex S) :
    step1YSupportedCorrection S H
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H (yPivotColumn S j) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.BlockCount.corePProjOnFourth A hPairDis
        (S.a2CoefficientLift H (yPivotColumn S j)) := by
  have hproj :
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
          (S.a2CoefficientLift H (yPivotColumn S j)) =
        a2Columns S (yPivotColumn S j) :=
    S.a2Projection_apply_coefficientLift H (yPivotColumn S j)
  change step1YTailCorrection S H
      (threeWayY (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U _))) = _
  rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H (yPivotColumn S j) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (S.a2CoefficientLift H (yPivotColumn S j)) from rfl,
    hproj, threeWayY_a2Columns_yPivotColumn S j]
  exact Classical.choose_spec (exists_step1YTailCorrection S H) j

/-- Existence of a Step-1 absorption map on the A.2 three-way space taking the
prescribed value on every A.2 column. -/
theorem exists_step1YThreeWayCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    ∃ T' :
        NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U →ₗ[F2]
          NormalForm.BlockCount.CoreP A,
      ∀ j, T' (a2Columns S j) = step1YValue S H j :=
  exists_linearMap_apply_of_linearIndependent _
    (a2Columns_linearIndependent (U := U) (hPairDis := hPairDis) S) _

/-- **The Step-1 `y`-pivot absorption map**, transported to the form-(18) A.2
coefficient space where `step1YAmbientShear` uses it. -/
def step1YCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (Classical.choose (exists_step1YThreeWayCorrection S H)).comp
    (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap

/-- The Step-1 correction applied to the A.2 projection of a chosen lift is the
prescribed Step-1 value of that column. -/
theorem step1YCorrection_a2Projection_coefficientLift
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : S.a2Index) :
    step1YCorrection S H
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H j :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      step1YValue S H j := by
  have hproj :
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
          (S.a2CoefficientLift H j) =
        a2Columns S j :=
    S.a2Projection_apply_coefficientLift H j
  change (Classical.choose (exists_step1YThreeWayCorrection S H))
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U _)) = _
  rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H j :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (S.a2CoefficientLift H j) from rfl, hproj]
  exact Classical.choose_spec (exists_step1YThreeWayCorrection S H) j

/-! ### The absorption -/

/-- **TR18-006 §5.5 Step 1, the `y`-pivot clause.**

After the ambient shear `y_j ↦ y_j + σ_j(p)` with the Step-1 correction, the
chosen A.2 lift of every `y`-pivot column (that is, of every `A₁`, `A₂`, `A₅`,
`A₆` row) is `p`-free: its whole core-`p` readout vanishes, hence so do its
`p_{Δ₀'}`, `p_{Δ₀''}` and `p_{Δ₁}` readouts.

The module `Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidual` uses this at its two
targets `P₀ = p_{Δ₀'}` and `P₀'' = p_{Δ₀''}`; by `a2Projection_step1YAmbientShear` the
seven A.2 blocks are unchanged. -/
theorem corePProj_step1YAmbientShear_coefficientLift_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : IsYPivotColumn j) :
    NormalForm.BlockCount.corePProj A U
        (step1YAmbientShear A U (step1YCorrection S H)
          ((S.a2CoefficientLift H j :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0 := by
  refine corePProj_step1YAmbientShear_eq_zero A U (step1YCorrection S H) _ ?_
  rw [step1YCorrection_a2Projection_coefficientLift S H j,
    step1YValue_of_isYPivotColumn S H j hj]
  rfl

/-- **Step 1 leaves the `A₃`, `A₄` and `A₇` rows alone.**  Their core-`p`
readout — in particular the `A₇a` `p_s` graph entry, and the `σ(p, u)` that
makes `A₃` and `A₄` the two residual `K₄` columns — survives the `y`-pivot shear
unchanged. -/
theorem corePProj_step1YAmbientShear_coefficientLift_of_not_isYPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : S.a2Index) (hj : ¬ IsYPivotColumn j) :
    NormalForm.BlockCount.corePProj A U
        (step1YAmbientShear A U (step1YCorrection S H)
          ((S.a2CoefficientLift H j :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.BlockCount.corePProj A U
        ((S.a2CoefficientLift H j :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
              hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) := by
  refine corePProj_step1YAmbientShear_of_correction_eq_zero A U
    (step1YCorrection S H) _ ?_
  rw [step1YCorrection_a2Projection_coefficientLift S H j,
    step1YValue_of_not_isYPivotColumn S H j hj]

end FinePartition.Step1

end Grassmann.Pseudorandom
