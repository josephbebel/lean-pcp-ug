import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotShear
import Grassmann.Pseudorandom.FinePartition.Step1Y.PivotAbsorption
import Grassmann.Pseudorandom.FinePartition.Step1.PPivotShear

/-!
# TR18-006 §5.5 Step 1: the `z`-pivot absorption on the seven A.2 blocks

This file is part of Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The seven A.2 blocks are the families
`A₁, …, A₇` of basis (19) produced by Lemma A.2 (Appendix A), and the A.2 projection keeps
the `a` block and the `y,z` tail pairs on which that lemma operates.

The module `Grassmann.Pseudorandom.FinePartition.Step1Z.PivotShear` builds the ambient
automorphism `z_k ↦ z_k + σ_k(q)` for an arbitrary absorption map `T` and proves two facts
about it:

* `a2Projection_step1ZAmbientShear`: the A.2 projection is unchanged, so the
  seven-block family, `NormalForm.BlockCount.YIndex`,
  `NormalForm.BlockCount.ZIndex` and `FinePartition.SevenBlockData` do not change;
* `coreQProj_step1ZAmbientShear_eq_zero`: a vector becomes `q`-free as soon as
  `T` reproduces its core-`q` readout from its A.2 projection.

This file makes the Step-1 choice of `T` and applies both facts to it.

The choice follows the paper. `AppendixA2.sevenBlockFamily` is indexed by
`(((ι₁ ⊕ ι₂) ⊕ ι₃) ⊕ ι₄) ⊕ ((ι₅ ⊕ ι₆) ⊕ ι₇)`, and the blocks that carry a
`z`-pivot are exactly `ι₁ (A₁), ι₃ (A₃), ι₅ (A₅), ι₇ (A₇)`: in §5.5 Step 1,
`A₁, A₃, A₅, A₇` are the four blocks whose displayed row contains `+ z_k`.
`A₂` and `A₆` have `y`-pivots (they absorb `v,p,u`, not `q,w`) and `A₄` has an
`a`-pivot (which absorbs nothing); those three keep their `σ(q, w)`, as the paper's
display after Step 1 shows.

Those four columns contribute the linearly independent family
`AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7` (`FinePartition.SevenBlockData.hZ`,
the same fact that makes the whole seven-block family a basis of the A.2
image), so `exists_linearMap_apply_of_linearIndependent` prescribes `T` on them
freely. The correction is built on the `z`-tail space and then
transported to the A.2 coefficient coordinates, so it does not depend on the
`a` or `y` coordinates: it induces a change of basis of the form-(18) `z`
family, not of the `a` or `y` variables.

The `A₇` case is the one equation (30) needs: by
`Basis26.FourthRow.a7CoefficientLift_apply_basis` the `A₇` lift is the chosen
A.2 lift of the `ι₇` column, so
`coreQProj_step1ZAmbientShear_coefficientLift_eq_zero` gives the paper's
`A₇ = {z_k + σ(p, u)}` with no `q` content, which is the hypothesis
TR18-006 §5.5 Step 2 starts from.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-! ### The Step-1 `z`-pivot columns -/

/-- The four Lemma A.2 blocks that carry a `z`-pivot, hence absorb `(v, q, w)`:
`A₁ = ι₁`, `A₃ = ι₃`, `A₅ = ι₅`, `A₇ = ι₇`.  `A₂ = ι₂` and `A₆ = ι₆` (`y`-pivots)
and `A₄ = ι₄` (an `a`-pivot) are the three blocks this clause leaves alone. -/
def IsZPivotColumn {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ : Type*} :
    FourCorrelation.Lemma52.SevenBlockIndex ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ ι₇ → Prop
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl _))) => True
  | Sum.inl (Sum.inl (Sum.inr _)) => True
  | Sum.inr (Sum.inl (Sum.inl _)) => True
  | Sum.inr (Sum.inr _) => True
  | _ => False

/-- The four `z`-pivot blocks, indexed in the same order as
`AppendixA2.zFamily`: `A₁`, `A₃`, `A₅`, `A₇`. -/
abbrev ZPivotIndex (S : FinePartition.SevenBlockData A hPairDis) :=
  (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7)

/-- Include a `z`-pivot index into the complete seven-block family. -/
def zPivotColumn (S : FinePartition.SevenBlockData A hPairDis) :
    ZPivotIndex S → S.a2Index
  | Sum.inl (Sum.inl (Sum.inl j)) =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))
  | Sum.inl (Sum.inl (Sum.inr j)) => Sum.inl (Sum.inl (Sum.inr j))
  | Sum.inl (Sum.inr j) => Sum.inr (Sum.inl (Sum.inl j))
  | Sum.inr j => Sum.inr (Sum.inr j)

/-- Every `z`-pivot column really is one. -/
theorem isZPivotColumn_zPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis) (j : ZPivotIndex S) :
    IsZPivotColumn (zPivotColumn S j) := by
  rcases j with (((j | j) | j) | j) <;> trivial

/-- The seventh block `A₇` is the last `z`-pivot column. -/
theorem zPivotColumn_a7 (S : FinePartition.SevenBlockData A hPairDis)
    (k : Fin S.n7) :
    zPivotColumn S (Sum.inr k) = Sum.inr (Sum.inr k) := rfl

/-- The `z` component of a `z`-pivot A.2 column is its corresponding member of
the independent `zFamily`. -/
theorem threeWayZ_a2Columns_zPivotColumn
    (S : FinePartition.SevenBlockData A hPairDis) (j : ZPivotIndex S) :
    threeWayZ (R := F2)
        (a2Columns (U := U) (hPairDis := hPairDis) S (zPivotColumn S j)) =
      AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7 j := by
  rcases j with (((j | j) | j) | j) <;> rfl

/-! ### The Step-1 correction map -/

/-- A linear map on the `z`-tail space can be chosen to reproduce
the core-`q` readout of every `z`-pivot lift. Because it is defined on the
`z`-tail space it does not read the `a` or `y` coordinates, so it induces a
change of basis of the form-(18) `z` family. -/
theorem exists_step1ZTailCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    ∃ T : (NormalForm.BlockCount.ZIndex A →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A,
      ∀ j : ZPivotIndex S,
        T (AppendixA2.zFamily S.z1 S.z3 S.z5 S.z7 j) =
          NormalForm.BlockCount.coreQProjOnFourth A hPairDis
            (S.a2CoefficientLift H (zPivotColumn S j)) :=
  exists_linearMap_apply_of_linearIndependent _ S.hZ _

/-- The Step-1 correction on the `z`-tail space: a linear map, chosen by
`exists_step1ZTailCorrection`, that sends each member of `AppendixA2.zFamily` to the
core-`q` readout of the corresponding `z`-pivot lift. -/
noncomputable def step1ZTailCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (NormalForm.BlockCount.ZIndex A →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreQ A :=
  Classical.choose (exists_step1ZTailCorrection S H)

/-- The `z`-tail correction transported to the retained A.2 coefficient
coordinates. It factors through `threeWayZ`, so it does not depend on the `a` and `y`
coordinates. -/
noncomputable def step1ZSupportedCorrection
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreQ A :=
  (step1ZTailCorrection S H).comp
    ((threeWayZ (R := F2)).comp
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).toLinearMap)

/-- The supported Step-1 correction vanishes whenever the `z` component of its
A.2 input vanishes. -/
theorem step1ZSupportedCorrection_eq_zero_of_threeWayZ_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2)
    (hx : threeWayZ (R := F2)
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U x) = 0) :
    step1ZSupportedCorrection S H x = 0 := by
  simp [step1ZSupportedCorrection, LinearMap.comp_apply, hx]

/-- The Step-1 `z`-pivot shear fixes every complete coefficient vector
whose retained A.2 projection has zero `z` component. -/
theorem step1ZAmbientShear_eq_self_of_threeWayZ_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2)
    (hx : threeWayZ (R := F2)
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = 0) :
    step1ZAmbientShear A U (step1ZSupportedCorrection S H) x = x := by
  apply step1ZAmbientShear_eq_self_of_correction_eq_zero
  exact step1ZSupportedCorrection_eq_zero_of_threeWayZ_eq_zero S H _ hx

/-- On each of `A₁`, `A₃`, `A₅` and `A₇`, the supported correction applied
to the A.2 projection is exactly the lift's core-`q` readout. -/
theorem step1ZSupportedCorrection_a2Projection_coefficientLift
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : ZPivotIndex S) :
    step1ZSupportedCorrection S H
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H (zPivotColumn S j) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.BlockCount.coreQProjOnFourth A hPairDis
        (S.a2CoefficientLift H (zPivotColumn S j)) := by
  have hproj :
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
          (S.a2CoefficientLift H (zPivotColumn S j)) =
        a2Columns S (zPivotColumn S j) :=
    S.a2Projection_apply_coefficientLift H (zPivotColumn S j)
  change step1ZTailCorrection S H
      (threeWayZ (R := F2)
        (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U _))) = _
  rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          ((S.a2CoefficientLift H (zPivotColumn S j) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) =
      NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (S.a2CoefficientLift H (zPivotColumn S j)) from rfl,
    hproj, threeWayZ_a2Columns_zPivotColumn S j]
  exact Classical.choose_spec (exists_step1ZTailCorrection S H) j

/-! ### The absorption -/

/-- **TR18-006 §5.5 Step 1, the `z`-pivot clause.**

After the ambient shear `z_k ↦ z_k + σ_k(q)` with the Step-1 correction, the
chosen A.2 lift of every `z`-pivot column (that is, of every `A₁`, `A₃`, `A₅`,
`A₇` row) is `q`-free: its whole core-`q` readout vanishes, hence so do its
`q_{Δ₀'}`, `q_{Δ₀''}` and `q_{Δ₁}` readouts.

For `A₇` this is the paper's line `A₇ = {z_k + σ(p, u)}` after Step 1,
the hypothesis TR18-006 §5.5 Step 2 starts from; the module
`Grassmann.Pseudorandom.Eq30.FourthSource.LiveImageVanishing` uses it at its
`Ψ₇b` `Q`-head target (the basis-(26) coordinate of a matched `q` pivot). -/
theorem coreQProj_step1ZAmbientShear_coefficientLift_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : ZPivotIndex S) :
    NormalForm.BlockCount.coreQProj A U
        (step1ZAmbientShear A U (step1ZSupportedCorrection S H)
          ((S.a2CoefficientLift H (zPivotColumn S j) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2)) = 0 := by
  refine coreQProj_step1ZAmbientShear_eq_zero A U (step1ZSupportedCorrection S H) _ ?_
  rw [step1ZSupportedCorrection_a2Projection_coefficientLift S H j]
  rfl

/-- **Step 1's `z` clause leaves the `A₂`, `A₄` and `A₆` rows alone.**  Their
core-`q` readout — the paper's retained `σ(q, w)` on the two `y`-pivot blocks —
survives the `z`-pivot shear unchanged. -/
theorem coreQProj_step1ZAmbientShear_of_threeWayZ_eq_zero
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2)
    (hx : threeWayZ (R := F2)
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U x)) = 0) :
    NormalForm.BlockCount.coreQProj A U
        (step1ZAmbientShear A U (step1ZSupportedCorrection S H) x) =
      NormalForm.BlockCount.coreQProj A U x := by
  refine coreQProj_step1ZAmbientShear_of_correction_eq_zero A U
    (step1ZSupportedCorrection S H) _ ?_
  exact step1ZSupportedCorrection_eq_zero_of_threeWayZ_eq_zero S H _ hx

/-- **The two Step-1 clauses compose additively.**

`Φ_Y` writes into the core `p` block and `Φ_Z` into the core `q` block, and
neither write is visible to the A.2 projection both of them read
(`a2Projection_corePAxisMap`, `a2Projection_coreQAxisMap`).  So each nilpotent
annihilates the other's image and the composite is `id + N_Y + N_Z`. -/
theorem step1ZAmbientShear_step1YAmbientShear_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A))
    (TY :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (TZ :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    step1ZAmbientShear A U TZ (step1YAmbientShear A U TY x) =
      x + step1YAmbientNilpotent A U TY x + step1ZAmbientNilpotent A U TZ x := by
  have hcross :
      step1ZAmbientNilpotent A U TZ (step1YAmbientNilpotent A U TY x) = 0 := by
    simp only [step1YAmbientNilpotent, step1ZAmbientNilpotent, LinearMap.comp_apply]
    rw [a2Projection_corePAxisMap]
    simp
  change (x + step1YAmbientNilpotent A U TY x) +
      step1ZAmbientNilpotent A U TZ (x + step1YAmbientNilpotent A U TY x) = _
  rw [map_add, hcross, add_zero]

/-- **The three Step-1 clauses compose additively, with `p` innermost.**

`Φ_P` reads the core-`p` block and writes into the pure-left (`u`) block;
`Φ_Y` and `Φ_Z` read the A.2 projection and write into the core `p` and `q`
blocks. The cross terms vanish: `a2Projection ∘ pureLeftAxisMap = 0`
kills `N_Y ∘ N_P` and `N_Z ∘ N_P` (hence also `N_Z ∘ N_Y ∘ N_P`), and
`a2Projection ∘ corePAxisMap = 0` kills `N_Z ∘ N_Y`
(`step1ZAmbientShear_step1YAmbientShear_apply`). So the composite used by the basis-(26)
chart is `id` plus the sum of the three nilpotent corrections. -/
theorem step1ZAmbientShear_step1YAmbientShear_step1AmbientShear_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (TY :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreP A)
    (TZ :
      (NormalForm.Assembly.GeneratedFactorFirstThreeA2VariableIndex A U →₀ F2) →ₗ[F2]
        NormalForm.BlockCount.CoreQ A)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) :
    step1ZAmbientShear A U TZ (step1YAmbientShear A U TY (step1AmbientShear A H x)) =
      x + step1AmbientNilpotent A H x + step1YAmbientNilpotent A U TY x +
        step1ZAmbientNilpotent A U TZ x := by
  have hP : step1AmbientShear A H x = x + step1AmbientNilpotent A H x := rfl
  have hYP :
      step1YAmbientNilpotent A U TY (step1AmbientNilpotent A H x) = 0 := by
    simp only [step1YAmbientNilpotent, step1AmbientNilpotent, LinearMap.comp_apply]
    rw [a2Projection_pureLeftAxisMap]
    simp
  have hZP :
      step1ZAmbientNilpotent A U TZ (step1AmbientNilpotent A H x) = 0 := by
    simp only [step1ZAmbientNilpotent, step1AmbientNilpotent, LinearMap.comp_apply]
    rw [a2Projection_pureLeftAxisMap]
    simp
  rw [hP, step1ZAmbientShear_step1YAmbientShear_apply, map_add, map_add,
    hYP, hZP, add_zero, add_zero]

end FinePartition.Step1

end Grassmann.Pseudorandom
