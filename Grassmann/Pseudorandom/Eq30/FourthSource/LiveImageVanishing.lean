import Grassmann.Pseudorandom.Eq30.Second.ResidualZSupport
import Grassmann.Pseudorandom.FinePartition.Step1.PZYComposition
import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel
import Grassmann.Pseudorandom.FinePartition.Step1Z.QHeadVanishing
import Grassmann.Pseudorandom.Eq30.FourthPsi.Readout
import Grassmann.Pseudorandom.Eq30.FourthSource.PQRouting
import Grassmann.Pseudorandom.Eq30.FourthRange.Atoms
import Grassmann.Pseudorandom.Basis26.FourthRowQt.StaticReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.RestCoreSupport
import Grassmann.Pseudorandom.Eq30.FourthRange.A7Delta0Coordinates
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualPQSupport

/-!
# The fourth-row static source has no live image

Part of the proof of equations (29)–(30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Section 7 of the paper splits the fourth
input as `M₄x =: (J₄, K₄)` with

  `J₄ = {g, r(4), z_{Ψ7b}, A₉, A₁₀, A₁₁, A₁₂, A₁₃}`,

and equation (29) writes `λ̂₄(V₄)` with exactly the eight `K₄` blocks
`(W, Y, Z, B, P, T, Q, N)`.  In other words the paper never Fourier-expands
over `J₄`: the nominally static fourth-row generators are conditioned, not
summed.  Concretely `A₉ ⊆ Span(q_{Δ[2:m]}, p_{Δ[2:m]}, v, u)`,
`A₁₀ ⊆ Span(p_{Ω₁∪Ω₂}, q_{Ω₁}, v, w)`, `A₁₁ ⊆ Span(q_{Ω₂}, v)`,
`A₁₂ ⊆ Span(u_Γ, q_{Ω₂}, v, w)`, `A₁₃ ⊆ Span(v, w)` and `z_{Ψ7b}`, none of
which is a clean `K` variable.

This file proves the corresponding statement about the formalized fourth
coefficient split `K4Index ⊕ StaticIndex`: the `StaticIndex` half is killed
by `Basis26.Source.fourthCoefficientLiveMap`
(`Basis26.Source.fourthCoefficientLiveMap_staticBasis_eq_zero`).

The live index `CleanKVariableIndex` has two halves. The clean `K_{AYZ}` coordinates are the
`a`, `y`, `z` copies of the head blocks `A₁ … A₆` (the first six Lemma A.2 families,
`CleanKAYZIndex`); the clean `K_{PQ}` coordinates are `CleanKPQIndex`, namely `P0 = p_{Δ₀'}`,
`Q0 = q_{Δ₀'}`, `Z0 = z_{Ψ₇a}`, `P0'' = p_{Δ₀''}`, `Q0'' = q_{Δ₀''}`, `P1 = p_{Δ₁}` and
`Q1 = q_{Δ₁}` ("clean" meaning with the `σ(·)` terms removed). The `StaticIndex` half consists
of the `A₇`-kernel lifts (the rows `A₇b`, indexed by `Ψ₇b`, of the §5.5 Step 2 split of `A₇`)
and the *static rest*, the `A₉ … A₁₃` generators. A *pre-A11* coordinate is read before the
`A₁₁` shear of §5.5 Step 3; the Step-1 `p`, `y`, `z` clauses are the parts of §5.5 Step 1 that
absorb variables into the `p`, `y` and `z` pivots; the post-A2 kernel
`NormalForm.BlockCount.fourthA2Kernel` is spanned by the lifts of `A₈ … A₁₃`.

The clean `K_{AYZ}` half of the claim follows from the two support theorems
`fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero` and
`fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel`.  The clean `K_{PQ}`
half is proved below in `fourthCoefficientLiveMap_a7Kernel_cleanPQ_eq_zero` and
`fourthCoefficientLiveMap_staticRest_cleanPQ_eq_zero`.

## Use in equation (29)

The amplitude in `MainTheorem.Eq30.abs_signedBatchDiagonal_le_paperRoleAbsoluteSum` contains a
sum `∑_{fourthStatic}` over the fourth static frequency.  The decomposition
`fourthSigmaMap = fourthSourceLiveMap - fourthCleanSourceMap` together with
`fourthCleanSourceMap ∘ Sum.inr = 0` shows that on the `Static` summand the
residual is the live map; the vanishing proved here shows that the live map is
itself zero there.  Hence `Δ_s(k4, fs) = Δ_s(k4, 0)`: the fourth static frequency
does not translate the `K1`/`K2`/`K3` equation-(29) sources, and the static sum
factors past `c₁c₂c₃` as in the paper's equation (29).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- On a coefficient `x` fixed by the Step-1 `y` clause, the `p` clause does not change any
simultaneous `A₇` coordinate `t` outside the image of the pure-left `P`-copy atoms: the composite
`z ∘ y ∘ p` shear and the `z` shear alone give the same coordinate at `t`. -/
theorem Basis26.Source.fullA7Coordinates_step1ZYP_eq_of_step1Y_eq_self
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (hY :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) x = x)
    (t : source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.simultaneousIndex source.sharedA2 source.finePartition u ≠
        t) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              x))))) t =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition) x))) t := by
  rw [FinePartition.Step1.step1ZY_step1AmbientShear_eq_add_pureLeft, hY,
    map_add, map_add, Finsupp.add_apply,
    FinePartition.SevenBlockData.fullA7Coordinates_pureLeftAxis_apply_eq_zero
      A hnormal hUsup source.sharedA2 source.finePartition _ t ht,
    add_zero]

section StaticLive

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

/-! ### The two matched-head vanishing statements

`Basis26.Source.cleanKPQ_trichotomy` reduces every clean `K_{PQ}` readout to one
of three shapes:

* the `Z0` copy, read at the simultaneous `A₇` range coordinate;
* a live `P` copy, read at the *pre-A11* simultaneous `P` head target
  `a7SimultaneousPHeadTargetIndex … (privateLiveHeadIndex A slot)`;
* a live `Q` copy, read at the pre-A11 `Q` head target
  `a7QHeadTargetIndex … (privateLiveHeadIndex A slot)`.

The `Z0` cases of both clean-`K_{PQ}` theorems are discharged directly below.  The other cases
reduce to four *matched-head* coordinate vanishings: the fourth-row static
generators have no `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` and no `q_{Δ₀'}, q_{Δ₀''}, q_{Δ₁}`
component.

The vanishing of the `z_{Ψ7b}` lift's live `Q` head readout (`a7Kernel_qHeadTarget_eq_zero`) is
not a coordinate-transport fact but a property of the ambient basis:
the paper's §5.5 Step-1 `(v,q,w) → z` pivot absorption, which no correction
inside the fourth row's own coefficient space can supply.  It comes from the
formalization of that `z` clause, whose
`Basis26.FourthRow.a7AmbientLift_step1Z_qHeadTarget_eq_zero` gives the whole
`A₇` block zero `Q`-head coordinates.

The two `staticRest_*` statements below use fields of the `Basis26.Source` record
(`source.terminalQ` and the `TriangularPartition` fields); their docstrings say which. -/

-- `maxHeartbeats` is raised: at the default, `whnf`/`isDefEq` times out on the
-- two-way live-`P`-slot dispatch `rcases slot with d0 | j` below.
set_option maxHeartbeats 4000000 in
/-- **Matched head 1a.**  An `A₇`-kernel (`z_{Ψ7b}`) coefficient lift
has zero pre-A11 coordinate at every matched live `P` head target.

TR18-006 justification: `z_{Ψ7b}` is a `z` variable, disjoint from `z_{Ψ7a}`;
the `A₇` graph split writes the lift as `σ(core) + z₇` (see
`Basis26.FourthRow.a7FineMatchedInputMap_eq_sigma_add_z7`), and neither
summand has a `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` component.
The `P` head is restricted to the live slots because the `A₇` lift is not
generally zero at arbitrary `P` heads.  The `Δ₀` slots use the graph split
singleton, while the `Δ₁` slots use the vanishing `A₈` projection of the lift.
-/
theorem Basis26.Source.a7Kernel_pHeadTarget_eq_zero
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
        source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi)).1)
      (source.sharedA2.a7PHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 := by
  rcases slot with d0 | j
  · rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
      LinearEquiv.trans_apply]
    dsimp [Basis26.Source.privateLiveHeadIndex,
      FinePartition.SevenBlockData.a7PHeadTargetIndex]
    change
      (Basis26.FourthRow.a7RightProjection A source.sharedA2
        source.finePartition
        ((source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal hUsup
          source.finePartition)
          ((Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1)))
        (Sum.inr d0) = 0
    have hgraph :=
      LinearMap.congr_fun
        (Basis26.FourthRow.a7RightProjection_comp_inputMap
          A source.sharedA2 source.finePartition hnormal hUsup)
        (source.sharedA2.a7KernelVector source.finePartition psi)
    change
      (Basis26.FourthRow.a7RightProjection A source.sharedA2
        source.finePartition
        ((source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal hUsup
          source.finePartition)
          ((Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1))) =
        Basis26.FourthRow.a7GraphSplitMap A source.sharedA2 source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi) at hgraph
    rw [Basis26.FourthRow.a7GraphSplitMap_apply_kernel] at hgraph
    have hcoord := congrArg
      (fun y : source.sharedA2.a7CoefficientIndex source.finePartition →₀ F2 =>
        y (Sum.inr d0)) hgraph
    have hne :
        (Sum.inl (Sum.inr psi) :
          source.sharedA2.a7CoefficientIndex source.finePartition) ≠ Sum.inr d0 := by
      intro h
      cases h
    have hzero :
        (Finsupp.single (Sum.inl (Sum.inr psi)) 1 :
          source.sharedA2.a7CoefficientIndex source.finePartition →₀ F2)
            (Sum.inr d0) = 0 :=
      Finsupp.single_eq_of_ne hne.symm
    exact hcoord.trans hzero
  · rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
      LinearEquiv.trans_apply]
    dsimp [Basis26.Source.privateLiveHeadIndex,
      FinePartition.SevenBlockData.a7PHeadTargetIndex]
    rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
    let d : source.finePartition.delta1 := source.deltaOneIndexEquiv.symm j
    have hhead :
        (FinePartition.Wiring.fiveBlockHeadEquiv
          source.finePartition.delta0 source.finePartition.delta1
          source.finePartition.deltaTail source.finePartition.omega1
          source.finePartition.omega2).symm
            (Sum.inr (source.nonDeltaCountEquiv.symm
              (Sum.inl (Sum.inl (Sum.inl j))))) =
          Sum.inl (Sum.inl (Sum.inl (Sum.inr d))) := by
      rfl
    rw [hhead]
    let matched :
        FinePartition.MatchedCoreCoordinates.FineMatchedIndex
          source.finePartition :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inr d)))
    change
      (source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal hUsup
        source.finePartition
        ((Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)).1))
        (source.sharedA2.fullA2FineMatchedPIndex source.finePartition matched) = 0
    rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
    have hzero :=
      Basis26.FourthRow.deltaOneProjection_a7CoefficientLift
        A source.sharedA2 source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi)
    have hzero_d := congrArg
      (fun v : source.finePartition.delta1 →₀ F2 => v d) hzero
    rw [FinePartition.A8.deltaOneProjection_apply] at hzero_d
    simpa [matched, FinePartition.delta1PIndex] using hzero_d

-- `maxHeartbeats` is raised: at the default, `isDefEq` times out on the composed
-- `fullA7SimultaneousCoordinateEquiv`/`fullA7CoordinateEquiv`/`step1ZAmbientShear`
-- statement below.
set_option maxHeartbeats 1000000 in
/-- Simultaneous-refinement form of `a7Kernel_pHeadTarget_eq_zero`, obtained
from it by `fullA7SimultaneousCoordinateEquiv_pHeadTarget`: the `q`-side refinement (the Step 2
change of `p_{Δ₀}` repeated on `q_{Δ₀}`) is the identity on every matched `P` head slot. -/
theorem Basis26.Source.a7Kernel_simultaneousPHeadTarget_eq_zero
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1)))
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 := by
  have hshear :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1 =
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1 +
          Basis26.fullQAxisMap A U
            (Basis26.FourthRow.a7Step1ZCorrection A source.sharedA2
              source.finePartition
              (source.sharedA2.a7KernelVector source.finePartition psi)) :=
    Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition _
  rw [hshear, map_add, map_add, Finsupp.add_apply,
    source.sharedA2.qAxis_simultaneousPHeadTarget_eq_zero A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.a7Step1ZCorrection A source.sharedA2
        source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi))
      (source.privateLiveHeadIndex A slot),
    add_zero,
    source.sharedA2.fullA7SimultaneousCoordinateEquiv_pHeadTarget]
  exact source.a7Kernel_pHeadTarget_eq_zero A hnormal hUsup psi slot

/-- **Matched head 1b.**  The same lift has zero post-Step-1 coordinate at every
matched live `Q` head target.

This is TR18-006 §5.5 Step 1's `z` clause: `(v, q, w)` are absorbed into the
pivot `z` variables, so after the `z` re-coordination the paper's seventh line
reads `A₇ = {z_k + σ(p, u)}` and carries no `q` at all.  In the *pre*-Step-1
ambient the statement is false for a generic `A`; the `Φ_Z` in the argument is
exactly that absorption, and the whole `A₇` block — `Ψ7a` range and `Ψ7b`
kernel alike — is covered by
`Basis26.FourthRow.a7AmbientLift_step1Z_qHeadTarget_eq_zero`. -/
theorem Basis26.Source.a7Kernel_qHeadTarget_eq_zero
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1)))
      (source.sharedA2.a7QHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 :=
  Basis26.FourthRow.a7AmbientLift_step1Z_qHeadTarget_eq_zero A hnormal hUsup
    source.sharedA2 source.finePartition
    (source.sharedA2.a7KernelVector source.finePartition psi)
    (source.privateLiveHeadIndex A slot)

-- `maxHeartbeats` is raised: at the default, `isDefEq` times out on the
-- `Z0`/six-remaining-block case dispatch (`pq : CleanKPQIndex ...`) below.
set_option maxHeartbeats 1000000 in
/-- **Clean `K_{PQ}` vanishing, `A₇` kernel.**  An `A₇`-kernel (`z_{Ψ7b}`) coefficient lift has
zero readout at every clean `K_{PQ}` coordinate.

The `Z0` case follows from
`Basis26.Source.fourthCoefficientLiveMap_a7Kernel_apply_a7RangeZ`; the six
remaining blocks reduce to the two matched-head statements above. -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7Kernel_cleanPQ_eq_zero
    (psi : Fin (source.sharedA2.a7KernelRank source.finePartition))
    (pq : CleanKPQIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi))
        (Sum.inr pq) = 0 := by
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1 =
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)).1 := by
    change FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition)
        (Basis26.FourthRow.a7AmbientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)) =
      Basis26.FourthRow.a7AmbientLift A source.sharedA2
        source.finePartition
        (source.sharedA2.a7KernelVector source.finePartition psi)
    exact Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition _
  -- TR18-006 §5.5 Step 1's `p` clause moves the `A₇` lift by one pure-left
  -- vector; the `y`/`z` clauses fix that vector and no matched `P`/`Q` head
  -- target sees it.
  have hstep1P :
      FinePartition.Step1.step1AmbientShear A source.finePartition
          (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
            source.finePartition
            (source.sharedA2.a7KernelVector source.finePartition psi)).1 =
        (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi)).1 +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (FinePartition.Step1.step1PCorrection A source.finePartition
              (NormalForm.BlockCount.corePProj A U
                (Basis26.FourthRow.a7CoefficientLift A source.sharedA2
                  source.finePartition
                  (source.sharedA2.a7KernelVector source.finePartition
                    psi)).1)) :=
    FinePartition.Step1.step1AmbientShear_apply A source.finePartition _
  rcases source.cleanKPQ_trichotomy pq with
    ⟨range, hrange⟩ | ⟨slot, hslot⟩ | ⟨slot, hslot⟩
  · subst hrange
    exact source.fourthCoefficientLiveMap_a7Kernel_apply_a7RangeZ
      A hnormal hUsup psi range
  · subst hslot
    rw [source.fourthCoefficientLiveMap_privatePLive_preA11 A hnormal hUsup,
      source.fullA7Coordinates_step1ZYP_eq_of_step1Y_eq_self A hnormal hUsup _
        hstep1 _
        (by
          intro u
          rcases hhead : source.privateLiveHeadIndex A slot with d | nd <;>
            simp [Basis26.PureLeft.simultaneousIndex,
              FinePartition.SevenBlockData.a7SimultaneousPHeadTargetIndex
              ])]
    exact source.a7Kernel_simultaneousPHeadTarget_eq_zero A hnormal hUsup psi
      slot
  · subst hslot
    rw [source.fourthCoefficientLiveMap_privateQLive_preA11 A hnormal hUsup,
      source.fullA7Coordinates_step1ZYP_eq_of_step1Y_eq_self A hnormal hUsup _
        hstep1 _
        (by
          intro u
          rcases hhead : source.privateLiveHeadIndex A slot with d | nd <;>
            simp [Basis26.PureLeft.simultaneousIndex,
              FinePartition.SevenBlockData.a7QHeadTargetIndex,
              FinePartition.SevenBlockData.a7QNonDeltaRestIndex])]
    exact source.a7Kernel_qHeadTarget_eq_zero A hnormal hUsup psi slot

/-- **Matched head 2a.**  Every `A₉`--`A₁₃` static generator has zero pre-A11
coordinate at every *live* matched `P` head target.

The head is restricted to `source.LivePQSlot`, the `Δ₀'`, `Δ₀''` and `Δ₁`
slots: at a `deltaTail` or `Ω` head the `A₉` generator's own triangular
correction `σ(p_{Δ[s+1:m]})` is not zero in general.  The same restriction is
made in `a7Kernel_pHeadTarget_eq_zero` above.

The statement is about *these* generators and not about the post-A2 kernel
in general: the live `Δ₁` atom `A₈ = {p_i + σ(q) + σ(v,w) | i ∈ Δ₁}` also lies
in `NormalForm.BlockCount.fourthA2Kernel` and has a *nonzero* `P1` readout
(`Basis26.Source.fourthSourceLiveMap_deltaOneP`), so the `_of_kernel` shape
used for the `K_{AYZ}` half is unavailable here, and the hypothesis names the
static-rest generators themselves.

TR18-006 justification (§7, eq. (26) and the `J₄`/`K₄` table): `A₉ = B₂ ∪ … ∪
B_m` with `B_s = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u) | j ∈ Δ_s}`, `A₁₀ = {p_i +
σ(q_{Ω₁}) + σ(v,w) | i ∈ Ω₁ ∪ Ω₂}`, `A₁₁ ⊆ Span(q_{Ω₂}, v)`, `A₁₂ = {u_i +
σ(q_{Ω₂},v,w) | i ∈ Γ}`, `A₁₃ ⊆ Span(v,w)`.  Every `p` occurring is indexed by
`Δ_{[2:m]}` or `Ω₁ ∪ Ω₂` — never by `Δ₀'`, `Δ₀''` or `Δ₁`.

The `Δ₀` slots are discharged from the `A₇` codomain law
(`fullA7CoordinateEquiv_apply_fourthKernel_a7Codomain`, valid for the whole
post-A2 kernel), the `Δ₁` slot from the static-rest `p`-row support
(`Basis26.FourthRow.staticRest_corePRead_repr_eq_zero`), which is exactly the
`a9_fst_mem_tailOmega`/`a10_fst`/`a11_fst` content of the Appendix A.3
partition. -/
theorem Basis26.Source.staticRest_pHeadTarget_eq_zero
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition (Sum.inr (Sum.inr rest))).1)
      (source.sharedA2.a7PHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 := by
  have hkernel :
      Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest)) ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
      A source.sharedA2 source.finePartition rest
  rcases slot with d0 | j
  · exact source.sharedA2.fullA7CoordinateEquiv_apply_fourthKernel_a7Codomain
      A hnormal hUsup source.finePartition ⟨_, hkernel⟩ d0
  · rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
      LinearEquiv.trans_apply]
    dsimp [Basis26.Source.privateLiveHeadIndex,
      FinePartition.SevenBlockData.a7PHeadTargetIndex]
    rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
    let d : source.finePartition.delta1 := source.deltaOneIndexEquiv.symm j
    have hhead :
        (FinePartition.Wiring.fiveBlockHeadEquiv
          source.finePartition.delta0 source.finePartition.delta1
          source.finePartition.deltaTail source.finePartition.omega1
          source.finePartition.omega2).symm
            (Sum.inr (source.nonDeltaCountEquiv.symm
              (Sum.inl (Sum.inl (Sum.inl j))))) =
          Sum.inl (Sum.inl (Sum.inl (Sum.inr d))) := by
      rfl
    rw [hhead]
    let matched :
        FinePartition.MatchedCoreCoordinates.FineMatchedIndex
          source.finePartition :=
      Sum.inl (Sum.inl (Sum.inl (Sum.inr d)))
    change
      (source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal hUsup
        source.finePartition
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1)
        (source.sharedA2.fullA2FineMatchedPIndex source.finePartition matched) = 0
    rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
    exact Basis26.FourthRow.staticRest_corePRead_repr_eq_zero
      source.sharedA2 source.finePartition rest
      (FinePartition.delta1PIndex source.finePartition d)
      (FinePartition.delta1PIndex_notMem_range_tailOmegaPIndex
        source.finePartition d)

/-- Simultaneous-refinement form of `staticRest_pHeadTarget_eq_zero`. -/
theorem Basis26.Source.staticRest_simultaneousPHeadTarget_eq_zero
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1))
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 := by
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_pHeadTarget]
  exact source.staticRest_pHeadTarget_eq_zero A hnormal hUsup rest slot

/-- The pre-refinement step of matched head 2b: an `A₉`--`A₁₃` static generator
has zero *matched* `q` coordinate at every index outside the late triangular
index set `Δ_{[2:m]} ⊕ Ω₁ ⊕ Ω₂`.

The `A₁₀` case uses `source.terminalQ.2` (`FinePartition.a10QSupported`), a
field of `Basis26.Source` that is not part of a general `FinePartition.TriangularPartition`. -/
theorem Basis26.Source.staticRest_a7QRest_eq_zero
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedIndex source.finePartition)
    (hmatched :
      source.finePartition.partition.symm matched ∉
        Set.range (FinePartition.tailOmegaPIndex source.finePartition)) :
    (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition (Sum.inr (Sum.inr rest))).1)
      (Sum.inl (source.sharedA2.a7QRestIndex source.finePartition matched)) = 0 := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv, LinearEquiv.trans_apply,
    source.sharedA2.a7MatchedCoordinateEquiv_apply_rest]
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv A hnormal hUsup
      source.finePartition
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition (Sum.inr (Sum.inr rest))).1)
      (source.sharedA2.fullA2FineMatchedQIndex source.finePartition matched) = 0
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_qCoordinate]
  exact Basis26.FourthRow.staticRest_coreQRead_repr_eq_zero
    source.sharedA2 source.finePartition source.terminalQ.2 rest _ hmatched

/-- **Matched head 2b.**  The same generators have zero pre-A11 coordinate at every
matched live `Q` head target.

TR18-006 justification: every `q` occurring in `A₉`--`A₁₃` is indexed by
`Δ_{[2:m]}` (in `B_s`), `Ω₁` (in `A₁₀`) or `Ω₂` (in `A₁₁`, `A₁₂`), and never by
`Δ₀'`, `Δ₀''` or `Δ₁`.

Unlike the `P` side this is not a mirror image: the `Δ₀` slots land in the
`qDelta0Split` summand, which the simultaneous refinement *creates* rather than
carries over, so they are discharged through
`fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero` (the refinement reads that
summand from the matched `q_{Δ₀}` block alone) rather than through the fixed
non-`Δ₀` law used for `Δ₁`.

Through `staticRest_a7QRest_eq_zero`, the proof uses the `terminalQ` field of
`Basis26.Source`, which confines the `A₁₀` column's `q`-correction to `Ω₁`. -/
theorem Basis26.Source.staticRest_qHeadTarget_eq_zero
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (slot : source.LivePQSlot) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1))
      (source.sharedA2.a7QHeadTargetIndex source.finePartition
        (source.privateLiveHeadIndex A slot)) = 0 := by
  rcases slot with d0 | j
  · apply source.sharedA2.fullA7SimultaneousCoordinateEquiv_qDelta0_eq_zero
    intro d
    exact source.staticRest_a7QRest_eq_zero A hnormal hUsup rest
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl d))))
      (FinePartition.delta0Index_notMem_range_tailOmegaPIndex
        source.finePartition d)
  · let nonDelta :
        FinePartition.A7.CoefficientShear.FineNonDeltaIndex
          source.finePartition :=
      source.nonDeltaCountEquiv.symm (Sum.inl (Sum.inl (Sum.inl j)))
    change
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inr (Sum.inr rest))).1))
        (source.sharedA2.a7QHeadTargetIndex source.finePartition
          (Sum.inr nonDelta)) = 0
    rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaQ]
    let d : source.finePartition.delta1 := source.deltaOneIndexEquiv.symm j
    have hhead :
        (FinePartition.Wiring.fiveBlockHeadEquiv
          source.finePartition.delta0 source.finePartition.delta1
          source.finePartition.deltaTail source.finePartition.omega1
          source.finePartition.omega2).symm (Sum.inr nonDelta) =
          Sum.inl (Sum.inl (Sum.inl (Sum.inr d))) := by
      rfl
    rw [hhead]
    exact source.staticRest_a7QRest_eq_zero A hnormal hUsup rest
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr d))))
      (FinePartition.delta1PIndex_notMem_range_tailOmegaPIndex
        source.finePartition d)

-- `maxHeartbeats` is raised: at the default, `whnf` times out on the
-- `Z0`/six-remaining-block case dispatch (`rest`/`pq`) below, as in
-- `fourthCoefficientLiveMap_a7Kernel_cleanPQ_eq_zero` above.
set_option maxHeartbeats 1000000 in
/-- **Clean `K_{PQ}` vanishing, static rest.**  Every fourth-source basis vector after the
`A₇`-kernel block (the `Δ_{[2:m]}`, `Ω₁`, `Ω₂` and pure-left pullback generators, i.e.
the paper's `A₉`--`A₁₃`) has zero readout at every clean `K_{PQ}` coordinate.

The `Z0` case follows from the post-A2 kernel, because `Z0` reads
the `z_{Ψ7a}` copy rather than a `p` copy: it follows from
`fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel` together with
`liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel`.  The six remaining
blocks reduce to the two matched-head statements above. -/
theorem Basis26.Source.fourthCoefficientLiveMap_staticRest_cleanPQ_eq_zero
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (pq : CleanKPQIndex source.a7Rank source.a7ComplementCount
      source.delta1Count) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest)))
        (Sum.inr pq) = 0 := by
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inr (Sum.inr rest))).1 =
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    have hmap :=
      Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
        A source.sharedA2 source.finePartition rest
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))) = 0 at hmap
    unfold NormalForm.Assembly.generatedFactorFourthA2ProjectionMap at hmap
    simp only [LinearMap.comp_apply] at hmap
    exact
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
        (by simpa using hmap)
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inr (Sum.inr rest))).1 =
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      (U := U) A _
      (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
        A source.sharedA2 source.finePartition rest)
  -- The `p` clause moves a post-A2-kernel static generator by a pure-left
  -- vector; the `y`/`z` clauses fix it, and no matched head target sees it.
  have hstep1P :
      FinePartition.Step1.step1AmbientShear A source.finePartition
          (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition (Sum.inr (Sum.inr rest))).1 =
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1 +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (FinePartition.Step1.step1PCorrection A source.finePartition
              (NormalForm.BlockCount.corePProj A U
                (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
                  source.finePartition (Sum.inr (Sum.inr rest))).1)) :=
    FinePartition.Step1.step1AmbientShear_apply A source.finePartition _
  rcases source.cleanKPQ_trichotomy pq with
    ⟨range, hrange⟩ | ⟨slot, hslot⟩ | ⟨slot, hslot⟩
  · subst hrange
    exact source.fourthCoefficientLiveMap_a7RangeZ_eq_zero_of_kernel
      A hnormal hUsup _
      (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
        A source.sharedA2 source.finePartition rest) range
  · subst hslot
    rw [source.fourthCoefficientLiveMap_privatePLive_preA11 A hnormal hUsup,
      hstep1P, map_add, hstep1,
      FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis,
      map_add, hstep1Z,
      FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
      map_add, map_add, Finsupp.add_apply,
      FinePartition.SevenBlockData.fullA7Coordinates_pureLeftAxis_apply_eq_zero
        A hnormal hUsup source.sharedA2 source.finePartition _ _
        (by
          intro u
          rcases hhead : source.privateLiveHeadIndex A slot with d | nd <;>
            simp [Basis26.PureLeft.simultaneousIndex,
              FinePartition.SevenBlockData.a7SimultaneousPHeadTargetIndex
              ]),
      add_zero]
    exact source.staticRest_simultaneousPHeadTarget_eq_zero A hnormal hUsup
      rest slot
  · subst hslot
    rw [source.fourthCoefficientLiveMap_privateQLive_preA11 A hnormal hUsup,
      hstep1P, map_add, hstep1,
      FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis,
      map_add, hstep1Z,
      FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
      map_add, map_add, Finsupp.add_apply,
      FinePartition.SevenBlockData.fullA7Coordinates_pureLeftAxis_apply_eq_zero
        A hnormal hUsup source.sharedA2 source.finePartition _ _
        (by
          intro u
          rcases hhead : source.privateLiveHeadIndex A slot with d | nd <;>
            simp [Basis26.PureLeft.simultaneousIndex,
              FinePartition.SevenBlockData.a7QHeadTargetIndex,
              FinePartition.SevenBlockData.a7QNonDeltaRestIndex]),
      add_zero]
    exact source.staticRest_qHeadTarget_eq_zero A hnormal hUsup rest slot

/-- **The fourth-row static coefficient basis has no live image.**  Every
`StaticIndex` basis vector of the complete fourth coefficient basis is killed
by the live readout.  The clean `K_{AYZ}` half is proved here; the clean
`K_{PQ}` half is `fourthCoefficientLiveMap_a7Kernel_cleanPQ_eq_zero` and
`fourthCoefficientLiveMap_staticRest_cleanPQ_eq_zero`. -/
theorem Basis26.Source.fourthCoefficientLiveMap_staticBasis_eq_zero
    (j : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr j)) = 0 := by
  funext live
  rcases live with clean | pq
  · rcases j with psi | rest
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
      exact source.fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero
        A hnormal hUsup _ clean
    · exact source.fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel
        A hnormal hUsup _
        (Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
          A source.sharedA2 source.finePartition rest) clean
  · rcases j with psi | rest
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
      exact source.fourthCoefficientLiveMap_a7Kernel_cleanPQ_eq_zero
        A hnormal hUsup psi pq
    · exact source.fourthCoefficientLiveMap_staticRest_cleanPQ_eq_zero
        A hnormal hUsup rest pq

/-- **The fourth-row live map kills the static source.**  This is the
formal counterpart of the paper's `J₄`/`K₄` split: `λ₄` is a function of `K₄`
alone once `J₄` is conditioned. -/
theorem Basis26.Source.fourthSourceLiveMap_static_eq_zero
    (fs : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition → F2) :
    source.fourthSourceLiveMap A hnormal hUsup (Sum.elim 0 fs) = 0 := by
  classical
  set b := Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition with hb
  change source.fourthCoefficientLiveMap A hnormal hUsup
    (b.equivFun.symm (Sum.elim 0 fs)) = 0
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rcases j with k | s
  · rw [show (Sum.elim (0 : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition → F2) fs) (Sum.inl k) = 0 from rfl, zero_smul,
      map_zero]
  · rw [map_smul, hb,
      source.fourthCoefficientLiveMap_staticBasis_eq_zero A hnormal hUsup s,
      smul_zero]

/-- The complete fourth-row sigma correction `fourthSigmaMap` also kills the static source: the
clean K4 map ignores it and the live map `fourthSourceLiveMap` annihilates it. -/
theorem Basis26.Source.fourthSigmaMap_static_eq_zero
    (fs : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition → F2) :
    source.fourthSigmaMap A hnormal hUsup (Sum.elim 0 fs) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply,
    source.fourthSourceLiveMap_static_eq_zero A hnormal hUsup fs]
  have hclean : source.fourthCleanSourceMap A (Sum.elim 0 fs) = 0 := by
    unfold Basis26.Source.fourthCleanSourceMap
    rw [LinearMap.comp_apply]
    rw [show (LinearMap.funLeft F2 F2
        (fun k => (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
          source.sharedA2 source.finePartition)))
        (Sum.elim 0 fs) = 0 from rfl]
    exact map_zero _
  rw [hclean, sub_zero]

/-- **The equation-(29) fourth residual kills the static source.**  Hence the static fourth
frequency does not translate the `K1`, `K2`, `K3` equation-(29) sources, which lets the sum
over it factor out of the amplitude. -/
theorem Basis26.Source.fourthResidualAfterThirdShear_static_eq_zero
    (fs : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition → F2) :
    source.fourthResidualAfterThirdShear A hnormal hUsup
      (Sum.elim 0 fs) = 0 := by
  unfold Basis26.Source.fourthResidualAfterThirdShear
  rw [LinearMap.add_apply,
    source.fourthSigmaMap_static_eq_zero A hnormal hUsup fs,
    LinearMap.comp_apply,
    source.fourthSourceLiveMap_static_eq_zero A hnormal hUsup fs,
    map_zero, add_zero]

/-- Single-generator form: the residual vanishes on every static basis
frequency.  This is the form used with `dualFrequencyAction`. -/
theorem Basis26.Source.fourthResidualAfterThirdShear_single_static_eq_zero
    [DecidableEq (Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition)]
    (s : Basis26.FourthRow.StaticIndex source.sharedA2
      source.finePartition) :
    source.fourthResidualAfterThirdShear A hnormal hUsup
      (Pi.single (Sum.inr s) 1) = 0 := by
  classical
  have hsingle :
      (Pi.single (Sum.inr s) (1 : F2) :
        Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) =
        Sum.elim
          (0 : Basis26.FourthRow.K4Index source.sharedA2
            source.finePartition → F2)
          (Pi.single s (1 : F2)) := by
    funext coordinate
    rcases coordinate with k | t
    · simp [Pi.single]
    · by_cases h : t = s
      · subst h
        simp
      · simp [Pi.single, h]
  rw [hsingle]
  exact source.fourthResidualAfterThirdShear_static_eq_zero A hnormal hUsup _

end StaticLive

end Grassmann.Pseudorandom
