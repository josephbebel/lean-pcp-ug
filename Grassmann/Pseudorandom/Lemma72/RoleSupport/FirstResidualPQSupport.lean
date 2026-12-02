import Grassmann.Pseudorandom.Lemma72.RoleSupport.AffineRoleReindex
import Grassmann.Pseudorandom.Eq30.FourthSource.DeltaOneReadout
import Grassmann.Pseudorandom.Eq30.FourthRange.Head
import Grassmann.Pseudorandom.Eq30.FourthPsi.Readout
import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel

/-!
# `P`-side support of the K1 residual shift

Facts about the `P`-side readouts of the K1 residual shift in the proof of Lemma 7.2 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), and the reason the Term₁ roles must be traded rather than only reindexed.
`K₁` is the block of inputs of `λ₁` that is Fourier-expanded in §7, and the *`P`-side* readouts
are those at its `p` coordinates `P₀ = p_{Δ₀'}`, `P₀'' = p_{Δ₀''}`, `P₁ = p_{Δ₁}` (the `Q` side
is the matching `q` copy).  The *roles* are the frequency blocks of equation (29), grouped as
shared `(W, Y, D)`, private-left `(Q, N, P, T)` and residual `(Z, B, S, X)`.

* The A₁₁ correction (from the Step 3 re-split of the Lemma A.3 family
  `A₁₁ = {q_j + σ(v,u,w) : j ∈ Ω₂}`) has no `P`/`Q`-side support.  §5.5 Step 3 of TR18-006
  changes the
  pure-left basis and performs a row operation rather than an ambient shear, so its
  ambient correction is zero, and `Basis26.FourthRow.a11CorrectionCoordinates_eq_zero` shows
  that the entire correction coordinate vector vanishes.
* `Basis26.Source.a4YCorrection` is the zero map, so on a pure `K4` source the K1 residual
  shift is `fourthSigmaMap (Sum.elim fourth 0)` read at `eq29ClearedK1Target ·`
  (`MainTheorem.Eq30.firstResidualSourceShift_apply`).
* At `P₁` (`p_{Δ₁}`) this residual vanishes
  (`MainTheorem.Eq30.fourthSigmaMap_k4_deltaOneP_eq_zero`).
  `Basis26.Source.fourthSourceLiveMap_deltaOneP` computes the live `P₁` readout of an
  arbitrary fourth source as the matched `Δ₁` coordinate of `corePProjOnFourth`.  The pure-`K4`
  coefficient decomposes into (i) the six head `a2CoefficientLift`s, (ii) the `A₇` range lifts
  (the `Q₀` block) and (iii) the fine `Δ₁` kernel vectors (the `N₁` block).  Piece (i) has zero
  `Δ₁` `p`-readout by `FinePartition.A8.deltaOneProjection_absorb`, because
  `FinePartition.SevenBlockData.a2CoefficientLift` is defined as
  `A8.absorb (Classical.choose …)`, normalized by the paper's Step-2 A₈ row operation so that
  its `p_{Δ₁}` coordinate vanishes.  Piece (ii) inherits that normalisation
  (`Basis26.FourthRow.deltaOneProjection_a7CoefficientLift`).  Piece (iii) matches the clean
  `K4` row `p_{Δ₁}` by `Basis26.Source.fourthK4Source_deltaOne_eq_pDeltaOne`, so the σ
  residual cancels against the clean row.

The remaining targets of the column-support statement are handled in
`firstResidualK1SourceShift_column_eq_zero`.

## Why the roles are traded

In Term₁ role coordinates the fourth frequency is

```text
K4 = (W1, Y2, Z3, B4, Y5, T6, Q0, N1)
   = (shared.W, shared.Y, residual.Z, residual.B, left.P, left.T,
      residual.S + left.Q, residual.X + left.N)
```

(`Eq29.PaperFrequency.productEquivTermOneRoles`), and the K1 residual shift is the dual
action of `firstResidualSourceShift` on this whole frequency.  At the four `Y` targets
`Y₁,Y₂,Y₅,Y₆` the head contribution of the core sigma vanishes
(`Basis26.FourthRow.a2SigmaCoordinates_apply_clean`), so the only head contribution there is
`Basis26.FourthRow.a2SigmaYTail`, which is supported on the `A₄` block alone, the `K4` block
`B4 = residual.B`.

A reindexing of the roles cannot absorb the whole shift.  The summand at a role triple
`r = (shared, left, residual)` is `M1(K1 r) * M3(K3 r)`, with `K1 r` independent of
`residual` and `K3 r` independent of `left`.  A reindexing `ρ` absorbs the shift `s` iff

```text
(a)  K3 (ρ r) = K3 r                -- M3 is unchanged
(b)  K1 (ρ r) + s (ρ r) = K1 r      -- the M1 shift is absorbed
```

Compare the two source layouts:

```text
K1 = (Y₁, Y₂, Y₅, Y₆, P₀,     P₀'', P₁    ) = (W, Y, P, T, S+Q, D, X+N)
K3 = (A₁, A₂, A₃, A₄, PQ₀,    PQ₀'', PQ₁  ) = (W, Y, Z, B, S,   D, X  )
```

(`termOneK1SourceOfRoles_surjective`, `termOneK3SourceOfRoles_surjective`).
The `Y₁`, `Y₂`, `P₀''` slots of `K1` and the `A₁`, `A₂`, `PQ₀''` slots of `K3` are the same
three shared variables `W, Y, D`.  Hence (a) forces `ρ` to fix `W, Y, D`, and then (b) can only
absorb a shift whose `Y₁`, `Y₂`, `P₀''` components vanish: a reindexing absorbs exactly the
private-left part of the shift, on the four blocks `Y₅, Y₆, P₀, P₁`.

The remaining part of the shift is not of that shape.  By the results of
`Grassmann.Pseudorandom.Basis26.FourthRow.SigmaYTailSupport`, the eq.-(19)/(20) tail
`a2SigmaYTail` is a pure `y` vector supported on `Φ₁ ∪ Φ₅` (its `Y₂` and `Y₆` coordinates are
killed by the `SevenBlockData` field `sigma4_mem`, its `a`, `z`, `z₇` coordinates by
`a2DisplayedCoordinateEquiv_pureY_support`).  So the remaining `Y`-support of the shift is
`{Y₁, Y₅}`, and `Y₁` is the shared role `W`, i.e. the `A₁` block that `M3` reads.

Consequently no bijection of the roles translates the `K1` source while fixing the `K3`
source.  What a reindexing can do is trade the `Y₁` part of the M₁ shift for the same
translation of M₃'s shared `A₁` block:

```text
∑_r M1(K1 r + s(residual)) · M3(K3 r) = ∑_r M1(K1 r) · M3(K3 r + t(residual))
```

with `t` supported on `A₁`.  This identity is `MainTheorem.Eq30.termOneRoleShiftTrade`, with
`t` computed.  The role Cauchy–Schwarz factorises as `∑_shared (∑_left M1) · (∑_residual M3)`,
and a `residual`-dependent translation of the shared slot does not commute with that
factorisation, so the trade is applied before it, in
`MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass`.
`FourWiseCorrelation.Equation30.finalFirstThirdTradedRoleMass_le_pairBound` proves the pair
bound for the traded role mass with the same final bound: the M₃ step is a Bessel bound over an
injective family, and the traded family is the original one precomposed with a bijection.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open Grassmann.Pseudorandom.FinePartition.Step1 Boolean

universe v

/-- The A₁₁ correction coordinates of every fourth-row Lemma A.2 lift are identically zero; in
particular they have no `P`/`Q`-copy component.

§5.5 Step 3 of TR18-006 makes no ambient change outside the `u` family, so the ambient
correction `FinePartition.A11.AmbientShear.fineA11AmbientCorrection` is the zero map by
definition and `fineA11AmbientNilpotent` reduces by `rfl`. -/
theorem Basis26.FourthRow.a11CorrectionCoordinates_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (j : S.a2Index) :
    Basis26.FourthRow.a11CorrectionCoordinates A S H hnormal hUsup j = 0 := by
  unfold Basis26.FourthRow.a11CorrectionCoordinates
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_apply_eq_zero,
    map_zero, map_zero]

/-- The A₄-to-Y correction is the zero endomorphism.

§5.5 Step 1 of TR18-006 absorbs nothing into the `a` pivots, so the third row is already the
clean equation-(29) map and this triangular correction is trivial
(`Basis26.Source.a4YCorrection` is built from the zero family).  Consequently
`fourthResidualAfterThirdShear` is `fourthSigmaMap`, and every K1 support question below is a
question about `fourthSigmaMap` alone.  This is the global form of
`MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range`, which therefore holds without
its hypothesis `hnot`. -/
theorem Basis26.Source.a4YCorrection_eq_zero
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
    (source : Basis26.Source A hPairDis) :
    source.a4YCorrection A hnormal hUsup = 0 := by
  apply LinearMap.ext
  intro x
  funext target
  show source.a4YCorrection A hnormal hUsup x target = 0
  unfold Basis26.Source.a4YCorrection
  simp only [LinearMap.comp_apply]
  unfold frequencyCombination
  simp only [Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  rfl

/-- The complete fourth-row residual after the third-row shear is the fourth
sigma map: the A₄-to-Y correction contributes nothing. -/
theorem Basis26.Source.fourthResidualAfterThirdShear_eq_fourthSigmaMap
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
    (source : Basis26.Source A hPairDis) :
    source.fourthResidualAfterThirdShear A hnormal hUsup =
      source.fourthSigmaMap A hnormal hUsup := by
  unfold Basis26.Source.fourthResidualAfterThirdShear
  rw [source.a4YCorrection_eq_zero A hnormal hUsup]
  simp

/-- The fourth-row basis vector indexed by one of the six head blocks is the corresponding
normalized Lemma A.2 coefficient lift.  This is the head counterpart of
`liveStaticCoefficientBasis_apply_a7Range` / `liveStaticCoefficientBasis_apply_a7Kernel`. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_head
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (head : Basis26.FourthRow.HeadIndex S) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H (Sum.inl (Sum.inl head)) =
      S.a2CoefficientLift H (Basis26.FourthRow.headA2Index A S head) := by
  apply (Basis26.FourthRow.liveStaticCoefficientBasis S H).repr.injective
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis S H).repr_self]
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_repr_a2Lift]
  have hindex :
      Basis26.FourthRow.a2IndexEquivHead
          (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
          (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)
          (Basis26.FourthRow.headA2Index A S head) = Sum.inl head :=
    Equiv.apply_symm_apply
      (Basis26.FourthRow.a2IndexEquivHead
        (n1 := S.n1) (n2 := S.n2) (n3 := S.n3) (n4 := S.n4)
        (n5 := S.n5) (n6 := S.n6) (n7 := S.n7)) (Sum.inl head)
  have hsplit :
      Basis26.FourthRow.basisSplitEquiv S H (Sum.inl (Sum.inl head)) =
        Sum.inl (Sum.inl head) := rfl
  have hshear :
      Basis26.FourthRow.shearedCoordinateEquiv S H
          (Finsupp.single
            (Sum.inl (Basis26.FourthRow.headA2Index A S head)) (1 : F2)) =
        Finsupp.single (Sum.inl (Sum.inl head)) (1 : F2) := by
    ext k
    simp [Basis26.FourthRow.shearedCoordinateEquiv, hindex]
  rw [hshear, Finsupp.mapDomain_single, hsplit]

/-- The `Δ₁` projection `FinePartition.A8.deltaOneProjection` is, coordinatewise, the matched
`p_{Δ₁}` entry of the Lemma A.3 `pBasis` readout (true by definition,
`Finsupp.lcomapDomain`). -/
theorem FinePartition.A8.deltaOneProjection_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (c : NormalForm.BlockCount.CoreP A) (j : H.delta1) :
    FinePartition.A8.deltaOneProjection H c j =
      H.pBasis.repr c (FinePartition.delta1PIndex H j) := rfl

/-- The `A₇` lifts are `A8.absorb`-normalised: their matched `p_{Δ₁}` coordinate vanishes.

`Basis26.FourthRow.a7CoefficientLift` is by definition the `Basis.constr` of the
`a2CoefficientLift` family, and
`FinePartition.SevenBlockData.deltaOneProjection_apply_coefficientLift` kills the matched
`p_{Δ₁}` coordinate of every Lemma A.2 lift.  In the paper this is eq. (20)'s
`A₈ = {p_i + σ(q) + σ(v,w) | i ∈ Δ₁}` together with §5.5 Step 2's "by adding vectors from `A₈`
if necessary, we can assume the form does not depend on `p_{Δ₁}`". -/
theorem Basis26.FourthRow.deltaOneProjection_a7CoefficientLift
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.z7Submodule) :
    FinePartition.A8.deltaOneProjection H
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.a7CoefficientLift A S H x)) = 0 := by
  have hmap :
      ((FinePartition.A8.deltaOneProjection H).comp
            (NormalForm.BlockCount.corePProjOnFourth A hPairDis)).comp
          (Basis26.FourthRow.a7CoefficientLift A S H) = 0 := by
    apply S.z7CoordinateBasis.ext
    intro k
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [Basis26.FourthRow.a7CoefficientLift_apply_basis]
    exact S.deltaOneProjection_apply_coefficientLift H _
  have := LinearMap.congr_fun hmap x
  simpa using this

/-- The Y-pivot correction has no matched `p_{Δ₁}` component
on any of the seven Lemma A.2 columns.  The four Y-pivot columns reduce to their
`A8.absorb`-normalised core-P readouts; A₃ and A₇ have no Y projection; and
A₄ is handled at the aggregate level from
`sigma4 ∈ Span(y_{Φ₁}, y_{Φ₅})`. -/
theorem FinePartition.SevenBlockData.deltaOneProjection_step1YCorrection_a2Lift
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index) :
    FinePartition.A8.deltaOneProjection H
        (step1YSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H j :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2))) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  · have hcorrection := congrArg (FinePartition.A8.deltaOneProjection H)
      (step1YSupportedCorrection_a2Projection_coefficientLift S H
        (Sum.inl (Sum.inl (Sum.inl j))))
    rw [S.deltaOneProjection_apply_coefficientLift H] at hcorrection
    simpa [yPivotColumn] using hcorrection
  · have hcorrection := congrArg (FinePartition.A8.deltaOneProjection H)
      (step1YSupportedCorrection_a2Projection_coefficientLift S H
        (Sum.inl (Sum.inl (Sum.inr j))))
    rw [S.deltaOneProjection_apply_coefficientLift H] at hcorrection
    simpa [yPivotColumn] using hcorrection
  · have hcorrection :
        step1YSupportedCorrection S H
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              ((S.a2CoefficientLift H
                  (Sum.inl (Sum.inl (Sum.inr j))) :
                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                    hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                  F2)) = 0 := by
      apply step1YSupportedCorrection_eq_zero_of_threeWayY_eq_zero
      rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              ((S.a2CoefficientLift H
                  (Sum.inl (Sum.inl (Sum.inr j))) :
                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                    hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                  F2)) =
          a2Columns S (Sum.inl (Sum.inl (Sum.inr j))) from
        S.a2Projection_apply_coefficientLift H _]
      rfl
    rw [hcorrection, map_zero]
  · unfold step1YSupportedCorrection
    simp only [LinearMap.comp_apply]
    change FinePartition.A8.deltaOneProjection H
      (step1YTailCorrection S H
        (threeWayY (R := F2)
          (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              ((S.a2CoefficientLift H (Sum.inl (Sum.inr j)) :
                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                    hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                  F2))))) = 0
    have hprojection :=
      S.a2Projection_apply_coefficientLift H (Sum.inl (Sum.inr j))
    rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            ((S.a2CoefficientLift H (Sum.inl (Sum.inr j)) :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                  hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2)) =
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
          (S.a2CoefficientLift H (Sum.inl (Sum.inr j))) from rfl,
      hprojection]
    change FinePartition.A8.deltaOneProjection H
      (step1YTailCorrection S H (S.sigma4 j)) = 0
    have hspan := S.sigma4_mem j
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro y ⟨k, rfl⟩
      rcases k with k | k
      · have hvalue := Classical.choose_spec
          (exists_step1YTailCorrection S H)
          (Sum.inl (Sum.inl (Sum.inl k)))
        change step1YTailCorrection S H (S.y1 k) =
          NormalForm.BlockCount.corePProjOnFourth A hPairDis
            (S.a2CoefficientLift H
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl k))))) at hvalue
        change FinePartition.A8.deltaOneProjection H
          (step1YTailCorrection S H (S.y1 k)) = 0
        rw [hvalue]
        exact S.deltaOneProjection_apply_coefficientLift H _
      · have hvalue := Classical.choose_spec
          (exists_step1YTailCorrection S H) (Sum.inl (Sum.inr k))
        change step1YTailCorrection S H (S.y5 k) =
          NormalForm.BlockCount.corePProjOnFourth A hPairDis
            (S.a2CoefficientLift H (Sum.inr (Sum.inl (Sum.inl k)))) at hvalue
        change FinePartition.A8.deltaOneProjection H
          (step1YTailCorrection S H (S.y5 k)) = 0
        rw [hvalue]
        exact S.deltaOneProjection_apply_coefficientLift H _
    · simp
    · intro x y _ _ hx hy
      simp [map_add, hx, hy]
    · intro c x _ hx
      simp [map_smul, hx]
  · have hcorrection := congrArg (FinePartition.A8.deltaOneProjection H)
      (step1YSupportedCorrection_a2Projection_coefficientLift S H
        (Sum.inl (Sum.inr j)))
    rw [S.deltaOneProjection_apply_coefficientLift H] at hcorrection
    simpa [yPivotColumn] using hcorrection
  · have hcorrection := congrArg (FinePartition.A8.deltaOneProjection H)
      (step1YSupportedCorrection_a2Projection_coefficientLift S H (Sum.inr j))
    rw [S.deltaOneProjection_apply_coefficientLift H] at hcorrection
    simpa [yPivotColumn] using hcorrection
  · have hcorrection :
        step1YSupportedCorrection S H
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              ((S.a2CoefficientLift H (Sum.inr (Sum.inr j)) :
                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                    hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                  F2)) = 0 := by
      apply step1YSupportedCorrection_eq_zero_of_threeWayY_eq_zero
      rw [show NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              ((S.a2CoefficientLift H (Sum.inr (Sum.inr j)) :
                  NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A
                    hPairDis) :
                NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                  F2)) =
          a2Columns S (Sum.inr (Sum.inr j)) from
        S.a2Projection_apply_coefficientLift H _]
      rfl
    rw [hcorrection, map_zero]

/-- **The fine `Δ₁` basis vectors are the matched `p_{Δ₁}` pivots.**  This is
`Basis26.Source.fourthK4Source_deltaOne_eq_pDeltaOne`, with its `fourthA2Kernel` hypothesis
supplied by `liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel`: the clean `K4` row
`p_{Δ₁}` of equation (29), against which the σ residual cancels. -/
theorem Basis26.Source.deltaOneProjection_liveBasis_deltaOne
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (d : Fin (Nat.card source.finePartition.delta1))
    (j : source.finePartition.delta1) :
    FinePartition.A8.deltaOneProjection source.finePartition
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inl (Sum.inr (Sum.inr d))))) j =
      if Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j = d then
        1 else 0 := by
  classical
  set f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2 :=
    Pi.single (Sum.inl (Sum.inr (Sum.inr d))) 1 with hf
  have hsymm :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm f =
        Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inl (Sum.inr (Sum.inr d))) := by
    rw [hf]
    simp
  have hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm f ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
    rw [hsymm]
    exact Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
      A source.sharedA2 source.finePartition d
  have h := source.fourthK4Source_deltaOne_eq_pDeltaOne A f hkernel j
  dsimp only at h
  rw [hsymm] at h
  rw [FinePartition.A8.deltaOneProjection_apply, ← h, hf, Pi.single_apply]
  by_cases hd :
      Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j = d
  · rw [ite_eq_left hd, ite_eq_left (by rw [hd])]
  · rw [ite_eq_right hd, ite_eq_right (by simpa using hd)]

/-- The two `Δ₁` relabelings agree: `Basis26.Source.delta1Count` is by `abbrev` the same
`Nat.card` that the `FourthRow` relabeling uses, and both are `Fintype.equivFinOfCardEq` of
proofs of the same equation. -/
theorem Basis26.Source.deltaOneIndexEquiv_eq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    source.deltaOneIndexEquiv =
      Basis26.FourthRow.deltaOneIndexEquiv source.finePartition := rfl

/-- **The live `p_{Δ₁}` coordinate of a pure `K4` source.**  Evaluating a fourth source
supported on the `K4` block at the `P₁` pivot returns its `N₁` coordinate.

This is the `P₁` analogue of `Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ`.  Expanding the
coefficient over the `K4` basis blocks, the six head blocks and the `A₇`-range block contribute
nothing because every Lemma A.2 lift is `FinePartition.A8.absorb`-normalised
(`deltaOneProjection_apply_coefficientLift`, `deltaOneProjection_a7CoefficientLift`), while the
fine `Δ₁` block reproduces the matched pivot (`deltaOneProjection_liveBasis_deltaOne`).  The
static blocks drop out because the source is `Sum.elim fourth 0`. -/
theorem Basis26.Source.fourthSourceLiveMap_k4_deltaOneP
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
    (fourth : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → F2)
    (j : source.finePartition.delta1) :
    source.fourthSourceLiveMap A hnormal hUsup (Sum.elim fourth 0)
        (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) =
      fourth (Sum.inr (Sum.inr
        (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j))) := by
  classical
  have hlive :=
    source.fourthSourceLiveMap_deltaOneP A hnormal hUsup (Sum.elim fourth 0) j
  dsimp only at hlive
  rw [hlive, ← FinePartition.A8.deltaOneProjection_apply]
  have hcorePOnFourth
      (coefficient :
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis) :
      NormalForm.BlockCount.corePProj A U
          (coefficient :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2) =
        NormalForm.BlockCount.corePProjOnFourth A hPairDis coefficient := rfl
  have hstep1DeltaOne
      (d : Fin (Nat.card source.finePartition.delta1)) :
      step1YAmbientShear A U
          (step1YSupportedCorrection source.sharedA2 source.finePartition)
          ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition
            (Sum.inl (Sum.inr (Sum.inr d))) :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2) =
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition
          (Sum.inl (Sum.inr (Sum.inr d))) :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) := by
    apply step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    have hmap :=
      Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
        A source.sharedA2 source.finePartition d
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inl (Sum.inr (Sum.inr d)))) = 0 at hmap
    unfold NormalForm.Assembly.generatedFactorFourthA2ProjectionMap at hmap
    simp only [LinearMap.comp_apply] at hmap
    exact
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
        (by simpa using hmap)
  have hstep1A7 (z : source.sharedA2.z7Submodule) :
      step1YAmbientShear A U
          (step1YSupportedCorrection source.sharedA2 source.finePartition)
          ((Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition z :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
              F2) =
        ((Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition z :
            NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
              A hPairDis) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
            F2) := by
    change step1YAmbientShear A U
        (step1YSupportedCorrection source.sharedA2 source.finePartition)
        (Basis26.FourthRow.a7AmbientLift A source.sharedA2 source.finePartition z) =
      Basis26.FourthRow.a7AmbientLift A source.sharedA2 source.finePartition z
    exact Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
  have hexp :
      FinePartition.A8.deltaOneProjection source.finePartition
          (NormalForm.BlockCount.corePProj A U
            (step1YAmbientShear A U
              (step1YSupportedCorrection source.sharedA2 source.finePartition)
              ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
                source.finePartition).equivFun.symm (Sum.elim fourth 0)))) =
        ∑ k, (Sum.elim fourth 0 : Basis26.FourthRow.CoefficientSplitIndex
              source.sharedA2 source.finePartition → F2) k •
          FinePartition.A8.deltaOneProjection source.finePartition
            (NormalForm.BlockCount.corePProj A U
              (step1YAmbientShear A U
                (step1YSupportedCorrection source.sharedA2 source.finePartition)
                (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
                  source.finePartition k))) := by
    let readout :
        NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis →ₗ[F2]
          (source.finePartition.delta1 →₀ F2) :=
      (FinePartition.A8.deltaOneProjection source.finePartition).comp
        ((NormalForm.BlockCount.corePProj A U).comp
          ((step1YAmbientShear A U
            (step1YSupportedCorrection source.sharedA2 source.finePartition)).toLinearMap.comp
              (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis).subtype))
    change readout
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm (Sum.elim fourth 0)) =
      ∑ k, (Sum.elim fourth 0 : Basis26.FourthRow.CoefficientSplitIndex
            source.sharedA2 source.finePartition → F2) k •
        readout (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition k)
    rw [Module.Basis.equivFun_symm_apply]
    simp only [map_sum, map_smul]
  rw [hexp, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem
    (Sum.inl (Sum.inr (Sum.inr
      (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j))))
    (Finset.mem_univ _)]
  · rw [hstep1DeltaOne, hcorePOnFourth,
      source.deltaOneProjection_liveBasis_deltaOne A]
    simp
  · rintro ((head | (range | dd)) | static) _ hk
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_head A,
        corePProj_step1YAmbientShear, map_add,
        hcorePOnFourth,
        source.sharedA2.deltaOneProjection_apply_coefficientLift
          source.finePartition,
        source.sharedA2.deltaOneProjection_step1YCorrection_a2Lift
          source.finePartition]
      simp
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range,
        hstep1A7, hcorePOnFourth,
        Basis26.FourthRow.deltaOneProjection_a7CoefficientLift]
      simp
    · have hne :
          Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j ≠ dd := by
        intro hEq
        exact hk (by rw [hEq])
      rw [hstep1DeltaOne, hcorePOnFourth,
        source.deltaOneProjection_liveBasis_deltaOne A, ite_eq_right hne]
      simp
    · change (0 : F2) * _ = 0
      exact zero_mul _

/-- The `P₁` block: on a pure `K4` fourth source the fourth-row sigma residual vanishes at
the live `p_{Δ₁}` coordinate.

The residual is the live readout minus the clean readout.  The live readout is the `N₁`
coordinate of `fourth` (`Basis26.Source.fourthSourceLiveMap_k4_deltaOneP`); the clean readout
is the same coordinate, by `Basis26.Source.clearedFourthMap_eq_k4`,
`dualFrequencyAction_eq29ClearedK4Map` and `Basis26.Source.deltaOneIndexEquiv_eq` (the `K4` row
`p_{Δ₁}` is `eq29ClearedK4Rows … (Sum.inr (Sum.inr i))`).

This is stronger than what the paper uses: the paper keeps `X+N+σ(B,Z)` on the `p_{Δ₁}` slot and
absorbs it into the private `N`. -/
theorem MainTheorem.Eq30.fourthSigmaMap_k4_deltaOneP_eq_zero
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
    (fourth : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → F2)
    (j : source.finePartition.delta1) :
    source.fourthSigmaMap A hnormal hUsup (Sum.elim fourth 0)
        (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  change
    source.fourthSourceLiveMap A hnormal hUsup (Sum.elim fourth 0)
          (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) -
        source.fourthCleanSourceMap A (Sum.elim fourth 0)
          (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) = 0
  rw [source.fourthSourceLiveMap_k4_deltaOneP A hnormal hUsup fourth j]
  change
    fourth (Sum.inr (Sum.inr
        (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j))) -
      source.clearedFourthMap A fourth
        (Sum.inr (cleanKPQ_P1Index (source.deltaOneIndexEquiv j))) = 0
  rw [source.clearedFourthMap_eq_k4]
  rw [← dualFrequencyAction_eq_linearMap_apply]
  rw [dualFrequencyAction_eq29ClearedK4Map]
  rw [source.deltaOneIndexEquiv_eq]
  simp [eq29ClearedT4, cleanKVariableAssignmentEquiv,
    cleanKPQAssignmentEquiv, cleanKPQ_P1Index, eq29ClearedK4_N1]

end Grassmann.Pseudorandom
