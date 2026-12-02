import Grassmann.Pseudorandom.Basis26.FourthRow.Space
import Grassmann.Pseudorandom.Basis26.Private.OmegaReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.TailReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel
import Grassmann.Pseudorandom.Eq30.FourthPsi.Functional
import Grassmann.Pseudorandom.Eq30.FourthPsi.Readout
import Grassmann.Pseudorandom.Eq30.FourthPsi.SourceReadout

/-!
# The row-4 `Qt` static readout at the coefficient level

This file is part of the construction of basis (26) (§§5.5 and 7, using the Lemmas of
Appendix A) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), for the static rows of `M₄` (Lean index `3`) used in Lemma 7.3.
`Qt` is the block of static coordinates private to `M₄` in `Term₂` of equation (30):
`r(4)∖r(2)` (of size `r24`), `Δtail = Δ_{[2:m]}`, `Ω₁`, `Ω₂`, `Γ` and `Ψ₇b`. A *readout* is the
linear map that reads off chosen coordinates of a vector, and a *physical* row-4 vector is an
actual vector of `rowspan(M₄)`, `σ(·)` terms included.

The selected basis-(26) coordinates of a physical row-4 vector (an element of
`Basis26.PhysicalRowSpace A 3`) factor through its coefficient vector
`Basis26.FourthRow.physicalToCoefficient`. This file computes those functionals on the static
half of the coefficient basis `Basis26.FourthRow.liveStaticCoefficientBasis`.
`Grassmann.Pseudorandom.Basis26.FourthRowQt.GammaBlock` and
`Grassmann.Pseudorandom.Basis26.FourthRowQt.ForwardSubstitution` use these calculations to
construct static vectors with prescribed readouts, which
`Grassmann.Pseudorandom.Basis26.FourthRowQt.Choice` supplies to the row-basis construction.

## Compatible source data

`data.fourthSelectedReadout` reads the basis of the canonical `Basis26.source A hPairDis`, so
the coefficient basis it is compared with is the one built from that source's `sharedA2` and
`finePartition`. The column lemmas below are stated for general
`S : FinePartition.SevenBlockData A hPairDis` and `H : Basis26.FinePartition A hPairDis`, and
are applied to this readout at those two values.
`RoutingData.countsMatch` refers to the same canonical source, so its numeric indices are
matched with the source's by a relabelling.

## Readout functionals

| Selected slot | Coefficient-level functional | Factorization |
|---|---|---|
| `Ψ₇b` | `Basis26.Source.a7PsiCoordinate` | `psiCoordinate_physicalToCoefficient` |
| `Δtail` | `qBasis.repr (coreQProjOnFourth ·) (deltaTailQIndex j)` | `qDeltaTail_physicalToCoefficient` |
| `Ω₁` | the `pBasis` coordinate at `tailOmegaPIndex (Sum.inr (Sum.inl o))` | `pOmega1_physicalToCoefficient` |
| `Ω₂` | the `pBasis` coordinate at `tailOmegaPIndex (Sum.inr (Sum.inr o))` | `pOmega2_physicalToCoefficient` |
| `Γ` | `Basis26.finalPureLeftAmbientReadout` | `finalPureLeftAmbientReadout_physicalToCoefficient` |

The `r24` slot is empty under `data.hn1`. The `A₈` block (indexed by `Δ₁`) belongs to the live
half of the coefficient basis. The static columns are `A7K` (the kernel part `A₇b` of `A₇` from
Step 2 of §5.5), `A₉`, `A₁₀`, `A₁₁`, `A₁₂`, and `A₁₃`. On them
the readout matrix has the form

```
             A7K   A₉    A₁₀   A₁₂   A₁₁   A₁₃
    Ψ₇b       1     0     0     0     0     0
    Δtail     *     1     0     0     0     0
    Ω         *     *     1     0     0     0
    Γ         *     *     *     *     *     0
```

Here `1` denotes an identity block and `*` an entry not required to vanish. `a7PsiCoordinate`
annihilates the non-`A7K` static columns because they lie in `fourthA2Kernel`. The `A₁₀`
`q`-correction is supported on `Ω₁`, disjoint from `Δtail`; `A₁₁` has zero `p`-coordinate and
`q`-coordinate supported on `Ω₂`. The `A₁₂` and `A₁₃` columns lie in `fourthAfterPQ`, the kernel
of the core `(p,q)` projection. The diagonal identities come from the A7 sheared coordinates and
the `a9QCoordinate_repr` and `a10PCoordinate_repr` formulas.

The below-diagonal entries need not vanish. In particular, the `A₉` `p`-correction can reach
`Ω₁` and `Ω₂`, so unsheared witnesses do not have the required Kronecker readouts.
`Grassmann.Pseudorandom.Basis26.FourthRowQt.ForwardSubstitution` clears these entries in the
order `Γ → Ω → Δtail → Ψ₇b`.

## The final `Γ` block

`Γ` is indexed by `InitialGammaIndex ⊕ AbsorbedGammaIndex`. `A₁₂` supplies only the initial
part (the original `Γ`); the absorbed part (the indices `Γ̄₀` that Step 3 of §5.5 moves from
`A₁₁` into `A₁₂`) requires cleared combinations of `A₁₁` lifts and `A₁₂` corrections; a
bare `A₁₁` column need not be a final `Γ` pivot, and is not an all-zero column. The final
diagonal block is therefore a surjective map from the joint `{A₁₁, A₁₂}` columns, rather than an
identity on `A₁₂`.

`Grassmann.Pseudorandom.Basis26.FourthRowQt.GammaBlock` works with
`gammaKernelWindow = span {A₁₁ lifts} ⊔ fourthAfterPQ`.
`exists_mem_gammaKernelWindow_pureLeft` attains both parts of the final pure-left basis, using
`clearedA11LiftMap` for the absorbed part, and the whole window is annihilated by the preceding
`Ψ₇b`, `Δtail`, and `Ω` readouts. The static-family construction uses only these block-level
facts, not membership of individual basis-(26) atoms in the row space.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

section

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

/-- The `Ψ₇b` factorization: the selected basis-(26) `Ψ₇b` coordinate of a physical row-4
vector is the `Ψ₇b` readout of its coefficient vector. This is
`Basis26.NormalForm.fourthSourcePsiReadout_apply` stated directly for an element of
`Basis26.PhysicalRowSpace A 3`, without `data.paperRows`. -/
theorem Basis26.Source.fourthSourcePsiReadout_physical
    (x : Basis26.PhysicalRowSpace A 3) (psi : Fin source.a7KernelCount) :
    source.fourthSourcePsiReadout A hnormal hUsup psi
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun
          (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) =
      (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (Sum.inr psi)) := by
  unfold Basis26.Source.fourthSourcePsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply]
  unfold Basis26.FourthRow.physicalToCoefficient
  rw [LinearMap.comp_apply]
  rw [(source.physicalPsiCoordinate_eq_quotientReadout A hnormal hUsup 3 x psi)]
  exact congrArg
    (fun q : Basis26.TripleQuotientRowSpace A 3 =>
      source.thirdQuotientPsiReadout A hnormal hUsup psi q.1)
    ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
      hPairDis hUsup).symm_apply_apply (Basis26.toTripleQuotient A 3 x))

/-- The private-`Δ` factorization: the selected basis-(26) private-`Δ` coordinate of a
physical row-4 vector is the private-`Δ` readout of its coefficient vector. This is
`Basis26.NormalForm.fourthSourcePrivateDeltaReadout_apply` stated directly for an element of
`Basis26.PhysicalRowSpace A 3`, without `data.paperRows`. -/
theorem Basis26.Source.fourthSourcePrivateDeltaReadout_physical
    (x : Basis26.PhysicalRowSpace A 3)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.fourthSourcePrivateDeltaReadout A hnormal hUsup slot
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun
          (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) =
      source.ambientPrivateDeltaReadout A hnormal hUsup slot
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1) := by
  unfold Basis26.Source.fourthSourcePrivateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply]
  unfold Basis26.FourthRow.physicalToCoefficient
  rw [LinearMap.comp_apply]
  rw [source.ambientPrivateDeltaReadout_ignoresKernelBlocks]
  rw [Basis26.physical_fullVariableCoordinates A hnormal hUsup 3 x]
  rw [← source.thirdQuotientPrivateDeltaReadout_eq_embedded A hnormal hUsup slot
    (Basis26.toTripleQuotient A 3 x)]
  exact congrArg
    (fun q : Basis26.TripleQuotientRowSpace A 3 =>
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup slot q.1)
    ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
      hPairDis hUsup).symm_apply_apply (Basis26.toTripleQuotient A 3 x))

/-! ### The factorizations in terms of `physicalToCoefficient`

`fourthSourcePsiReadout` and `fourthSourcePrivateDeltaReadout` are stated against
`liveStaticCoefficientBasis.equivFun`. The lemmas below state the corresponding facts directly
in terms of `Basis26.FourthRow.physicalToCoefficient`.
-/

/-- The coefficient of a physical row-4 vector represents its triple quotient in
the first-three basis. -/
theorem Basis26.FourthRow.firstThreeRepr_toTripleQuotient
    (x : Basis26.PhysicalRowSpace A 3) :
    (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr
        (Basis26.toTripleQuotient A 3 x).1 =
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x).1 := by
  ext j
  rw [← Basis26.physical_ambientCoordinate A hnormal hUsup 3 x j]
  exact Basis26.FourthRow.physical_coefficientCoordinate A hnormal hUsup x j

/-- `Ψ₇b` at the coefficient level: the selected basis-(26) `Ψ₇b` coordinate of a physical
row-4 vector is the `Ψ₇b` functional `Basis26.Source.a7PsiCoordinate` applied to its form-(18)
coefficient. -/
theorem Basis26.Source.psiCoordinate_physicalToCoefficient
    (x : Basis26.PhysicalRowSpace A 3) (psi : Fin source.a7KernelCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (Sum.inr psi)) =
      source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x).1 := by
  rw [source.physicalPsiCoordinate_eq_quotientReadout A hnormal hUsup 3 x psi]
  unfold Basis26.Source.thirdQuotientPsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [Basis26.FourthRow.firstThreeRepr_toTripleQuotient A hnormal hUsup x]

/-- The selected basis-(26) private-`Δ` coordinate of any ambient vector is the
`Basis26.Source.ambientPrivateDeltaReadout` of its ambient coordinates. -/
theorem Basis26.Source.repr_privateDeltaStaticIndex
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr y
        (Sum.inl (source.privateDeltaStaticIndex A slot)) =
      source.ambientPrivateDeltaReadout A hnormal hUsup slot
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr y) := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rfl

/-- `Δ_{[2:m]}` (the `Q` copy) at the coefficient level: the selected basis-(26) `q_{Δ_{[2:m]}}`
coordinate of a physical row-4 vector is the corresponding coordinate of the core `Q`
projection of its form-(18) coefficient. This is the row-4 `Δtail` row of the static readout
matrix. -/
theorem Basis26.Source.qDeltaTail_physicalToCoefficient
    (x : Basis26.PhysicalRowSpace A 3) (j : source.finePartition.deltaTail) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.qDeltaStaticIndex A (source.deltaTailIndexEquiv j))) =
      source.finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
                source.finePartition)
              (Basis26.FourthRow.physicalToCoefficient
                A hnormal hPairDis hUsup x).1)))
        (FinePartition.deltaTailQIndex source.finePartition j) := by
  have hq := source.fourthSourcePrivateDeltaReadout_qDeltaTail A hnormal hUsup
    ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) j
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply] at hq
  rw [← hq, source.fourthSourcePrivateDeltaReadout_physical A hnormal hUsup x
    (Sum.inr (source.deltaTailIndexEquiv j))]
  exact source.repr_privateDeltaStaticIndex A hnormal hUsup x.1
    (Sum.inr (source.deltaTailIndexEquiv j))

/-! ### The `Ω₁`/`Ω₂` factorizations

The `Ω₁` and `Ω₂` rows of the readout matrix, obtained from the slot-generic lemmas of
`Grassmann.Pseudorandom.Basis26.Private.OmegaReadout` in the same way as
`qDeltaTail_physicalToCoefficient` above. Row 4's selection is mixed (`Δ_{[2:m]} → Q`,
`Ω₁`/`Ω₂` → `P`; see `Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedIndices`), which is
why these read the core `P` projection while `qDeltaTail_physicalToCoefficient` reads the core
`Q` projection. -/

/-- The selected basis-(26) coordinate at any simultaneous static index is the
`Basis26.Source.ambientStaticReadout` of the ambient coordinates. Slot-generic form of
`Basis26.Source.repr_privateDeltaStaticIndex`. -/
theorem Basis26.Source.repr_staticIndex
    (y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
    (static : source.simultaneousStaticIndex A) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr y
        (Sum.inl static) =
      source.ambientStaticReadout A hnormal hUsup static
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr y) := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rfl

/-- The private static `P` factorization: the private static `P` readout of a physical row-4
vector's coefficient is the ambient readout of the vector. Slot-generic analogue of
`Basis26.Source.fourthSourcePrivateDeltaReadout_physical`. -/
theorem Basis26.Source.fourthSourceStaticPReadout_physical
    (x : Basis26.PhysicalRowSpace A 3)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.fourthSourceStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot)
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
            source.finePartition).equivFun
          (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) =
      source.ambientStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot)
        ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x.1) := by
  unfold Basis26.Source.fourthSourceStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply]
  unfold Basis26.FourthRow.physicalToCoefficient
  rw [LinearMap.comp_apply]
  rw [source.ambientPrivateStaticPReadout_ignoresKernelBlocks]
  rw [Basis26.physical_fullVariableCoordinates A hnormal hUsup 3 x]
  rw [← source.thirdQuotientStaticReadout_eq_embedded A hnormal hUsup
    (source.privatePStaticIndex A slot) (Basis26.toTripleQuotient A 3 x).1]
  exact congrArg
    (fun q : Basis26.TripleQuotientRowSpace A 3 =>
      source.thirdQuotientStaticReadout A hnormal hUsup
        (source.privatePStaticIndex A slot) q.1)
    ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
      hPairDis hUsup).symm_apply_apply (Basis26.toTripleQuotient A 3 x))

/-- `Ω₁` (the `P` copy) at the coefficient level: the selected basis-(26) `p_{Ω₁}` coordinate
of a physical row-4 vector is the corresponding coordinate of the core `P` projection of its
form-(18) coefficient. This is the row-4 `Ω₁` row of the static readout matrix, the `Ω`
analogue of `Basis26.Source.qDeltaTail_physicalToCoefficient`. -/
theorem Basis26.Source.pOmega1_physicalToCoefficient
    (x : Basis26.PhysicalRowSpace A 3) (o : source.finePartition.omega1) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.privatePStaticIndex A
          (Sum.inl (Sum.inr (source.omega1IndexEquiv o))))) =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (Basis26.FourthRow.physicalToCoefficient
              A hnormal hPairDis hUsup x).1))
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inl o))) := by
  have hp := source.fourthSourceStaticReadout_pOmega1 A hnormal hUsup
    ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) o
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply] at hp
  rw [← hp, source.fourthSourceStaticPReadout_physical A hnormal hUsup x
    (Sum.inl (Sum.inr (source.omega1IndexEquiv o)))]
  exact source.repr_staticIndex A hnormal hUsup x.1
    (source.privatePStaticIndex A
      (Sum.inl (Sum.inr (source.omega1IndexEquiv o))))

/-- `Ω₂` (the `P` copy) at the coefficient level: the selected basis-(26) `p_{Ω₂}` coordinate
of a physical row-4 vector is the corresponding coordinate of the core `P` projection of its
form-(18) coefficient. -/
theorem Basis26.Source.pOmega2_physicalToCoefficient
    (x : Basis26.PhysicalRowSpace A 3) (o : source.finePartition.omega2) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr x.1
        (Sum.inl (source.privatePStaticIndex A
          (Sum.inr (source.omega2IndexEquiv o)))) =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (Basis26.FourthRow.physicalToCoefficient
              A hnormal hPairDis hUsup x).1))
        (FinePartition.tailOmegaPIndex source.finePartition
          (Sum.inr (Sum.inr o))) := by
  have hp := source.fourthSourceStaticReadout_pOmega2 A hnormal hUsup
    ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun
      (Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x)) o
  rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition).equivFun.symm_apply_apply] at hp
  rw [← hp, source.fourthSourceStaticPReadout_physical A hnormal hUsup x
    (Sum.inr (source.omega2IndexEquiv o))]
  exact source.repr_staticIndex A hnormal hUsup x.1
    (source.privatePStaticIndex A (Sum.inr (source.omega2IndexEquiv o)))

/-! ### The `Γ` row: factorization through the coefficient

`Basis26.finalPureLeftAmbientReadout` is
`Basis26.physicalPureLeftReadout (NormalForm.ambientBasis …)`, i.e.
`linearEquivFunOnFinite ∘ finalPureLeftNumericCoordinateEquiv ∘ pureLeftProj ∘
Finsupp.lcomapDomain (inl.trans inl) ∘ ambientBasis.repr`. The last two factors are
`Basis26.FourthRow.physical_coefficientCoordinate`, the same identity the `Ψ₇b`, `Δtail` and
`Ω` rows use, so the `Γ` row factors through `Basis26.FourthRow.physicalToCoefficient`
uniformly in `x`. -/

/-- The `Γ` row factors through the coefficient: the final pure-left readout of a physical
row-4 vector is the pure-left projection of the Step-1 `p`-pivot shear of its form-(18)
coefficient.

This is the `Γ` analogue of `Basis26.Source.qDeltaTail_physicalToCoefficient`; unlike the other
rows it needs no core `(p,q)` projection, because `finalPureLeftAmbientReadout` is already an
ambient functional. The Step-1 shear appears because the readout is taken against
`NormalForm.step1PAmbientBasis`, whose form-(18) restriction is
`FinePartition.Step1.step1AmbientShear`
(`NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv`). -/
theorem Basis26.finalPureLeftAmbientReadout_physicalToCoefficient
    (H : Basis26.FinePartition A hPairDis)
    (x : Basis26.PhysicalRowSpace A 3) :
    Basis26.finalPureLeftAmbientReadout A hnormal hUsup H
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) =
      Finsupp.linearEquivFunOnFinite F2 F2 _
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
          A H
          (FinePartition.FourthRowRank.pureLeftProj A U
            (FinePartition.Step1.step1AmbientShear A H
              (Basis26.FourthRow.physicalToCoefficient
                A hnormal hPairDis hUsup x).1))) := by
  unfold Basis26.finalPureLeftAmbientReadout Basis26.physicalPureLeftReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  -- Only the innermost argument differs. This step is proved here rather than as a separate
  -- lemma because there the ring argument of `Finsupp.lcomapDomain` stays a metavariable.
  have hinner :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (⇑(Function.Embedding.inl.trans Function.Embedding.inl))
          (Function.Embedding.inl.trans
            Function.Embedding.inl).injective)
          ((NormalForm.step1PAmbientBasis A hnormal hUsup H).repr x.1) =
        FinePartition.Step1.step1AmbientShear A H
          ((Basis26.FourthRow.physicalToCoefficient A hnormal hPairDis hUsup x :
              NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis) :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
              A U →₀ F2) := by
    rw [NormalForm.step1PAmbientBasis_repr,
      NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv]
    congr 1
    ext j
    exact Basis26.FourthRow.physical_coefficientCoordinate A hnormal hUsup x j
  rw [hinner]

/-! ### The `Ψ₇b` row of the static readout matrix

`Basis26.Source.a7PsiCoordinate` annihilates the kernel `NormalForm.BlockCount.fourthA2Kernel`
left after Lemma A.2 (`Basis26.Source.a7PsiCoordinate_fourthA2Kernel`), and every static
coordinate after the A7-kernel block lies in that kernel
(`Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel`). So the `Ψ₇b`
readout of a static coefficient sees only its A7-kernel component: the matrix in the module
docstring is triangular with `Ψ₇b` first. -/

/-- Every static coordinate after the A7-kernel block has zero `Ψ₇b`
readout: the `A₉`–`A₁₃` entries of the `Ψ₇b` row all vanish. -/
theorem Basis26.Source.a7PsiCoordinate_liveStaticCoefficientBasis_staticRest
    (rest :
      (((source.finePartition.deltaTail ⊕
            (source.finePartition.omega1 ⊕ source.finePartition.omega2)) ⊕
          source.finePartition.omega2) ⊕
        FinePartition.PureLeftPullback.PureLeftPullbackIndex A
          (hPairDis := hPairDis)))
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inr rest))).1 = 0 :=
  source.a7PsiCoordinate_fourthA2Kernel A hnormal hUsup
    ⟨_,
      Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
        A source.sharedA2 source.finePartition rest⟩
    psi

-- `maxHeartbeats` is raised for the `isDefEq`/`whnf` elaboration of the singleton
-- computation, which is isolated with `let` below.
set_option maxHeartbeats 1600000 in
/-- The `(Ψ₇b, A7K)` diagonal block is the identity: on the A7-kernel static columns,
`a7PsiCoordinate psi` reads `1` at `psi' = psi` and `0` otherwise.

The sheared readout `Basis26.Source.a7PsiCoordinate_eq_shearedCoordinate` holds at an arbitrary
coefficient, and `Basis26.FourthRow.shearedA7Coordinates` is definitionally that composite
precomposed with `Basis26.FourthRow.a7CoefficientLift`, so the `A7K` column reduces to
`Basis26.FourthRow.shearedCoordinates_a7DomainBasis`. -/
theorem Basis26.Source.a7PsiCoordinate_liveStaticCoefficientBasis_a7Kernel
    (psi psi' : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inr (Sum.inl psi'))).1 =
      if psi = psi' then 1 else 0 := by
  classical
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel,
    source.a7PsiCoordinate_eq_shearedCoordinate A hnormal hUsup]
  change Basis26.FourthRow.shearedA7Coordinates A source.sharedA2
      source.finePartition
      (source.sharedA2.a7KernelVector source.finePartition psi')
      (Sum.inl (Sum.inr (Sum.inr psi))) = _
  -- The singleton computation is isolated here because the backward `rw` in the ambient goal
  -- times out in `isDefEq`.
  let side : source.sharedA2.a7DomainIndex source.finePartition :=
    @Sum.inr (Fin (source.sharedA2.a7RangeRank source.finePartition))
      (Fin source.a7KernelCount) psi'
  -- The type ascription keeps the singleton's index at `ShearedCoefficientIndex`; otherwise it
  -- elaborates at the unfolded sum type and `Finsupp.single_apply` does not typecheck against
  -- the goal.
  let target :
      Basis26.FourthRow.ShearedCoefficientIndex source.sharedA2
        source.finePartition :=
    Sum.inl (Sum.inr side)
  have hcoord :
      Basis26.FourthRow.shearedA7Coordinates A source.sharedA2
          source.finePartition
          (source.sharedA2.a7KernelVector source.finePartition psi') =
        Finsupp.single target 1 := by
    have h := Basis26.FourthRow.shearedCoordinates_a7DomainBasis
      A source.sharedA2 source.finePartition side
    rwa [source.sharedA2.a7DomainSplitBasis_apply_kernel source.finePartition
      psi'] at h
  rw [hcoord, Finsupp.single_apply]
  by_cases h : psi = psi'
  · subst h
    simp [target, side]
  · -- `simp` reduces the `Finsupp.single` guard to a `Sum` disequality but cannot close it:
    -- `ShearedCoefficientIndex` is a plain `def`, so `Sum.inr.injEq` does not fire through it.
    simp [target, side, h]
    exact fun hh => h (Sum.inr_injective (Sum.inr_injective hh)).symm

/-- The `Ψ₇b` row is triangular: a static coefficient with no A7-kernel component has zero
`Ψ₇b` readout. Combined with `Basis26.Source.psiCoordinate_physicalToCoefficient`, this says that
the `Ψ₇b` entry of `data.fourthSelectedReadout` on the static columns depends only on the
A7-kernel coordinates. -/
theorem Basis26.Source.a7PsiCoordinate_reprSymm_staticRest
    (c : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition →₀ F2)
    (hlive :
      ∀ j : Basis26.FourthRow.K4Index source.sharedA2 source.finePartition,
        c (Sum.inl j) = 0)
    (hpsi :
      ∀ p : Fin (source.sharedA2.a7KernelRank source.finePartition),
        c (Sum.inr (Sum.inl p)) = 0)
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).repr.symm c).1 = 0 := by
  classical
  set b := Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
    source.finePartition with hb
  set f :
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis) →ₗ[F2] F2 :=
    (source.a7PsiCoordinate A hnormal hUsup psi).comp
      (Submodule.subtype _) with hf
  change f (b.repr.symm c) = 0
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    map_finsuppSum]
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul]
  rcases s with j | (p | rest)
  · exact absurd (hlive j) (Finsupp.mem_support_iff.mp hs)
  · exact absurd (hpsi p) (Finsupp.mem_support_iff.mp hs)
  · rw [show f (b (Sum.inr (Sum.inr rest))) = 0 from
      source.a7PsiCoordinate_liveStaticCoefficientBasis_staticRest
        A hnormal hUsup rest psi, smul_zero]

end

/-! ### The `A₉`/`A₁₀`/`A₁₁` entries at the core `(p,q)` level

`FinePartition.A8.corePRead_correctionFamily` combines
`FinePartition.CorePQLift.corePQProjOnFineCorePQLift` with `FinePartition.a8PCoordinate_repr` to
give the `A₈` diagonal entry. The lemmas below do the same for `A₉`, `A₁₀` and `A₁₁`, giving
the entries of the table in the module docstring. Like the `A₈` lemma, they are stated at the
level of `FinePartition.A8.FourthPartition`. -/

namespace FinePartition.A8

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The core-`q` coordinates of a vector in the fourth-row kernel left after Lemma A.2: the
`q` counterpart of `FinePartition.A8.corePRead`. -/
def coreQRead :
    NormalForm.BlockCount.fourthA2Kernel A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreQ A :=
  (LinearMap.snd F2 (NormalForm.BlockCount.CoreP A)
      (NormalForm.BlockCount.CoreQ A)).comp
    (FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis)

/-! #### The `A₁₂`/`A₁₃` columns are killed by both core projections

`Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion` is by definition the coercion of
`FinePartition.PureLeftPullback.pureLeftPullbackBasis`, which lies in
`FinePartition.FourthRowRank.fourthAfterPQ`, and that submodule is by definition
`LinearMap.ker (corePQProjOnFourthA2Kernel A hPairDis)`. So the whole pure-left block
contributes `0` to every core `p` and `q` readout: the `A₁₂` and `A₁₃` entries of both the
`Δtail` row and the `Ω` row vanish. -/

/-- The pure-left (`A₁₂`/`A₁₃`) kernel vectors lie in the kernel of the core
`(p,q)` projection. -/
theorem corePQProjOnFourthA2Kernel_pureLeftResidualBasisInclusion
    (s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
      (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
        (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
          (hPairDis := hPairDis) s) = 0 :=
  LinearMap.mem_ker.mp
    (FinePartition.PureLeftPullback.pureLeftPullbackBasis A
      (hPairDis := hPairDis) s).2

/-- The `A₁₂`/`A₁₃` entries of the `Ω` row are `0`. -/
theorem corePRead_pureLeftResidualBasisInclusion
    (s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
      (hPairDis := hPairDis)) :
    corePRead A (hPairDis := hPairDis)
        (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
          (hPairDis := hPairDis) s) = 0 := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
        (hPairDis := hPairDis) s) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = 0
  rw [corePQProjOnFourthA2Kernel_pureLeftResidualBasisInclusion A s]
  rfl

/-- The `A₁₂`/`A₁₃` entries of the `Δtail` row are `0`. -/
theorem coreQRead_pureLeftResidualBasisInclusion
    (s : FinePartition.PureLeftPullback.PureLeftPullbackIndex A
      (hPairDis := hPairDis)) :
    coreQRead A (hPairDis := hPairDis)
        (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
          (hPairDis := hPairDis) s) = 0 := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (Basis26.FourthKernelBasis.pureLeftResidualBasisInclusion A
        (hPairDis := hPairDis) s) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).2 = 0
  rw [corePQProjOnFourthA2Kernel_pureLeftResidualBasisInclusion A s]
  rfl

variable (H : FourthPartition A hPairDis)

/-- The `A₉` lift has the `A₉` `q`-row of the triangular partition. -/
theorem coreQRead_a9Lift (j : H.deltaTail) :
    coreQRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H
          (Sum.inl (Sum.inl (Sum.inr j)))) =
      FinePartition.a9QCoordinate H j := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H
        (Sum.inl (Sum.inl (Sum.inr j)))) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).2 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

/-- The `(Δtail, A₉)` diagonal entry is `1`. -/
theorem qBasis_repr_coreQRead_a9Lift (j : H.deltaTail) :
    H.qBasis.repr
        (coreQRead A (hPairDis := hPairDis)
          (FinePartition.CorePQLift.fineCorePQLift A H
            (Sum.inl (Sum.inl (Sum.inr j))))) =
      Finsupp.single (FinePartition.deltaTailQIndex H j) 1 := by
  rw [coreQRead_a9Lift A H j]
  exact FinePartition.a9QCoordinate_repr H j

/-- The `A₁₀` lift has the `A₁₀` `p`-row of the triangular partition. -/
theorem corePRead_a10Lift (o : H.omega1 ⊕ H.omega2) :
    corePRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) =
      FinePartition.a10PCoordinate H o := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

/-- The `A₁₀` pivot index and the `Ω` part of the index of the `A₉` correction are the same
`p`-basis index.

Both sides are `H.partition.symm` of the same summand (see `FinePartition.tailOmegaPIndex` and
`FinePartition.a10PIndex`), so this is `rfl` in each case. It lets the `(Ω, A₁₀) = 1` diagonal
below be read off at the index produced by `Basis26.Source.pOmega1_physicalToCoefficient` and
`pOmega2_physicalToCoefficient`, with no reindexing. -/
theorem a10PIndex_eq_tailOmegaPIndex (o : H.omega1 ⊕ H.omega2) :
    FinePartition.a10PIndex H o =
      FinePartition.tailOmegaPIndex H (Sum.inr o) := by
  cases o <;> rfl

/-- The `(Ω, A₁₀)` diagonal entry is `1`. -/
theorem pBasis_repr_corePRead_a10Lift (o : H.omega1 ⊕ H.omega2) :
    H.pBasis.repr
        (corePRead A (hPairDis := hPairDis)
          (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o)))) =
      Finsupp.single (FinePartition.a10PIndex H o) 1 := by
  rw [corePRead_a10Lift A H o]
  exact FinePartition.a10PCoordinate_repr H o

/-- The `A₁₀` lift's `q`-row is the paper's `σ(q_{Ω₁})` shear. -/
theorem coreQRead_a10Lift (o : H.omega1 ⊕ H.omega2) :
    coreQRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) =
      FinePartition.a10QCorrection H o := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).2 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

/-- The `A₁₁` lift's `p`-row vanishes. -/
theorem corePRead_a11Lift (o : H.omega2) :
    corePRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) =
      FinePartition.a11PCoordinate H o := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).1 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

/-- The `(Ω, A₁₁)` entry is `0`. -/
theorem pBasis_repr_corePRead_a11Lift (o : H.omega2) :
    H.pBasis.repr
        (corePRead A (hPairDis := hPairDis)
          (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o))) = 0 := by
  rw [corePRead_a11Lift A H o]
  exact FinePartition.a11PCoordinate_repr H o

/-- The `A₁₁` lift's `q`-row is its own `Ω₂` singleton. -/
theorem coreQRead_a11Lift (o : H.omega2) :
    coreQRead A (hPairDis := hPairDis)
        (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) =
      FinePartition.a11QCoordinate H o := by
  change
    ((FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel A hPairDis
      (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)) :
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A)).2 = _
  rw [FinePartition.CorePQLift.corePQProjOnFineCorePQLift]
  rfl

/-! #### The `Δtail` row's zero entries at `A₁₀` and `A₁₁`

`A₁₀`'s `q`-correction lies on `Ω₁`, and `A₁₁`'s on `Ω₂`; neither meets `deltaTailQIndex`,
because the three index families are `H.partition.symm` of three distinct summands. -/

theorem deltaTailQIndex_ne_omega1QIndex (j : H.deltaTail) (o : H.omega1) :
    FinePartition.deltaTailQIndex H j ≠ FinePartition.omega1QIndex H o := by
  intro h
  have h' := H.partition.symm.injective h
  exact absurd h' (by simp)

theorem deltaTailQIndex_notMem_range_omega1QIndex (j : H.deltaTail) :
    FinePartition.deltaTailQIndex H j ∉
      Set.range (FinePartition.omega1QIndex H) := by
  rintro ⟨o, ho⟩
  exact deltaTailQIndex_ne_omega1QIndex A H j o ho.symm

theorem deltaTailQIndex_ne_a11QIndex (j : H.deltaTail) (o : H.omega2) :
    FinePartition.deltaTailQIndex H j ≠ FinePartition.a11QIndex H o := by
  intro h
  have h' := H.partition.symm.injective h
  exact absurd h' (by simp)

/-- The `(Δtail, A₁₀)` entry is `0`. -/
theorem qBasis_repr_coreQRead_a10Lift_deltaTail
    (hsupport : FinePartition.a10QSupported H)
    (o : H.omega1 ⊕ H.omega2) (j : H.deltaTail) :
    H.qBasis.repr
        (coreQRead A (hPairDis := hPairDis)
          (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inl (Sum.inr o))))
        (FinePartition.deltaTailQIndex H j) = 0 := by
  rw [coreQRead_a10Lift A H o]
  exact FinePartition.a10QCorrection_repr_eq_zero_of_not_omega1 H hsupport o _
    (deltaTailQIndex_notMem_range_omega1QIndex A H j)

/-- The `(Δtail, A₁₁)` entry is `0`. -/
theorem qBasis_repr_coreQRead_a11Lift_deltaTail
    (o : H.omega2) (j : H.deltaTail) :
    H.qBasis.repr
        (coreQRead A (hPairDis := hPairDis)
          (FinePartition.CorePQLift.fineCorePQLift A H (Sum.inr o)))
        (FinePartition.deltaTailQIndex H j) = 0 := by
  rw [coreQRead_a11Lift A H o, FinePartition.a11QCoordinate_repr H o]
  exact Finsupp.single_eq_of_ne
    (fun h => deltaTailQIndex_ne_a11QIndex A H j o h)

end FinePartition.A8

/-! ### From the static columns to the core `(p,q)` entries

The `A₉`/`A₁₀`/`A₁₁` static columns of `liveStaticCoefficientBasis` are the corresponding
`Basis26.FourthKernelBasis.fourthKernelBasis` vectors, viewed in the coefficient submodule.
Identifying them turns the `FinePartition.A8` entries above into entries of the row-4 readout
matrix. -/

section Columns

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (S : FinePartition.SevenBlockData A hPairDis)
  (H : Basis26.FinePartition A hPairDis)

/-- The `A₉` static column is the `A₉` fourth-kernel basis vector. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_a9
    (tail : H.deltaTail) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl tail))))) =
      (Basis26.FourthKernelBasis.fourthKernelBasis A H
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail)))) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.reindex_apply]
  change Basis26.FourthRow.shearedCoefficientBasis S H
      (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr tail))))) = _
  rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel,
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]

/-- The `A₁₀` static column is the `A₁₀` fourth-kernel basis vector. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_a10
    (omega : H.omega1 ⊕ H.omega2) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))))) =
      (Basis26.FourthKernelBasis.fourthKernelBasis A H
        (Sum.inl (Sum.inl (Sum.inr omega))) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.reindex_apply]
  change Basis26.FourthRow.shearedCoefficientBasis S H
      (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))) = _
  rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel,
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]

/-- The `A₁₁` static column is the `A₁₁` fourth-kernel basis vector. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11
    (terminal : H.omega2) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr terminal)))) =
      (Basis26.FourthKernelBasis.fourthKernelBasis A H
        (Sum.inl (Sum.inr terminal)) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.reindex_apply]
  change Basis26.FourthRow.shearedCoefficientBasis S H
      (Sum.inr (Sum.inl (Sum.inr terminal))) = _
  rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel,
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]

/-- The `A₁₂`/`A₁₃` static columns are the pure-left fourth-kernel basis
vectors.

One lemma for both columns: `FinePartition.PureLeftPullback.PureLeftPullbackIndex`
is exactly the `A₁₂ ⊕ A₁₃` splitting, and it sits as the last summand of the
static index on the left and of the fourth-kernel index on the right. -/
theorem Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft
    (pureLeft :
      FinePartition.PureLeftPullback.PureLeftPullbackIndex A
        (hPairDis := hPairDis)) :
    Basis26.FourthRow.liveStaticCoefficientBasis S H
        (Sum.inr (Sum.inr (Sum.inr pureLeft))) =
      (Basis26.FourthKernelBasis.fourthKernelBasis A H (Sum.inr pureLeft) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis, Module.Basis.reindex_apply]
  change Basis26.FourthRow.shearedCoefficientBasis S H
      (Sum.inr (Sum.inr pureLeft)) = _
  rw [Basis26.FourthRow.shearedCoefficientBasis_apply_kernel,
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis_apply_kernel]

/-- On the fourth kernel, `coreQProjOnFourth` is `FinePartition.A8.coreQRead`. -/
theorem NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.BlockCount.coreQProjOnFourth A hPairDis
        (x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis) =
      FinePartition.A8.coreQRead A (hPairDis := hPairDis) x :=
  rfl

/-- On the fourth kernel, `corePProjOnFourth` is `FinePartition.A8.corePRead`. -/
theorem NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel
    (x : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
    NormalForm.BlockCount.corePProjOnFourth A hPairDis
        (x : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
          A hPairDis) =
      FinePartition.A8.corePRead A (hPairDis := hPairDis) x :=
  rfl

/-- Matrix entry `(Δtail, A₉) = 1`, at the static column of `liveStaticCoefficientBasis`. -/
theorem Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a9
    (tail : H.deltaTail) :
    H.qBasis.repr
        (NormalForm.BlockCount.coreQProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl tail))))))) =
      Finsupp.single (FinePartition.deltaTailQIndex H tail) 1 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a9 S H tail,
    NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  exact FinePartition.A8.qBasis_repr_coreQRead_a9Lift A H tail

/-- Matrix entry `(Ω, A₁₀) = 1`, at the static column of `liveStaticCoefficientBasis`. -/
theorem Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a10
    (omega : H.omega1 ⊕ H.omega2) :
    H.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega))))))) =
      Finsupp.single (FinePartition.a10PIndex H omega) 1 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a10 S H omega,
    NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  exact FinePartition.A8.pBasis_repr_corePRead_a10Lift A H omega

/-- Matrix entry `(Ω, A₁₁) = 0`, at the static column of `liveStaticCoefficientBasis`. -/
theorem Basis26.FourthRow.pOmega_liveStaticCoefficientBasis_a11
    (terminal : H.omega2) :
    H.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inl (Sum.inr terminal)))))) = 0 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11 S H terminal,
    NormalForm.BlockCount.corePProjOnFourth_coe_fourthA2Kernel,
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  exact FinePartition.A8.pBasis_repr_corePRead_a11Lift A H terminal

/-- Matrix entry `(Δtail, A₁₀) = 0`, at the static column of `liveStaticCoefficientBasis`. -/
theorem Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a10
    (hsupport : FinePartition.a10QSupported H)
    (omega : H.omega1 ⊕ H.omega2) (j : H.deltaTail) :
    H.qBasis.repr
        (NormalForm.BlockCount.coreQProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr omega)))))))
        (FinePartition.deltaTailQIndex H j) = 0 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a10 S H omega,
    NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  exact FinePartition.A8.qBasis_repr_coreQRead_a10Lift_deltaTail A H hsupport
    omega j

/-- Matrix entry `(Δtail, A₁₁) = 0`, at the static column of `liveStaticCoefficientBasis`. -/
theorem Basis26.FourthRow.qDeltaTail_liveStaticCoefficientBasis_a11
    (terminal : H.omega2) (j : H.deltaTail) :
    H.qBasis.repr
        (NormalForm.BlockCount.coreQProjOnFourth A hPairDis
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inl (Sum.inr terminal))))))
        (FinePartition.deltaTailQIndex H j) = 0 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a11 S H terminal,
    NormalForm.BlockCount.coreQProjOnFourth_coe_fourthA2Kernel,
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_fine]
  exact FinePartition.A8.qBasis_repr_coreQRead_a11Lift_deltaTail A H terminal j

/-! ### The `Γ` row's entries

`pureLeftProjOnFourthAfterPQ` is the ambient pure-left projection composed with the three
subtype inclusions. This identifies the `A₁₂` and `A₁₃` projection formulas with the ambient
readout used by the `Γ` coordinates. -/

/-- The pure-left readout on `fourthAfterPQ` is the ambient
`FinePartition.FourthRowRank.pureLeftProj` applied to the underlying form-(18) coefficient. -/

theorem FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ_apply
    (y : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis) :
    FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis y =
      FinePartition.FourthRowRank.pureLeftProj A U
        ((y : NormalForm.BlockCount.fourthA2Kernel A hPairDis) :
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A hPairDis) :=
  rfl

/-- Matrix entry `(Γ, A₁₂) = 1` at the static column: the `A₁₂` static column reads out as its
canonical pure-left image basis vector. This is the diagonal entry of the `Γ` row. The proof
rewrites along `liveStaticCoefficientBasis_apply_pureLeft`, `fourthKernelBasis_apply_residual`,
`pureLeftPullbackBasis_apply_a12` and `pureLeftProjOnA12Lift`. -/
theorem Basis26.FourthRow.pureLeftProj_liveStaticCoefficientBasis_a12
    (j : FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (Basis26.FourthRow.liveStaticCoefficientBasis S H
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) =
      (FinePartition.PureLeftPullback.a12ImageBasis A j :
        FinePartition.FourthRowRank.PureLeftCoeff A) := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft S H
      (Sum.inl j),
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual A H (Sum.inl j)]
  change FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
      (FinePartition.PureLeftPullback.pureLeftPullbackBasis A (Sum.inl j)) = _
  rw [FinePartition.PureLeftPullback.pureLeftPullbackBasis_apply_a12 A j]
  exact FinePartition.PureLeftPullback.pureLeftProjOnA12Lift A j

/-- Matrix entry `(Γ, A₁₃) = 0` at the static column: the `A₁₃` column is the pure-left kernel
summand, so it is invisible to the `Γ` readout. -/
theorem Basis26.FourthRow.pureLeftProj_liveStaticCoefficientBasis_a13
    (j : FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis)) :
    FinePartition.FourthRowRank.pureLeftProj A U
        (Basis26.FourthRow.liveStaticCoefficientBasis S H
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))) = 0 := by
  rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_pureLeft S H
      (Sum.inr j),
    Basis26.FourthKernelBasis.fourthKernelBasis_apply_residual A H (Sum.inr j)]
  change FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis
      (FinePartition.PureLeftPullback.pureLeftPullbackBasis A (Sum.inr j)) = 0
  rw [FinePartition.PureLeftPullback.pureLeftPullbackBasis_apply_a13 A j]
  exact FinePartition.PureLeftPullback.pureLeftProjOnA13BasisInclusion A j

/-- The `Γ` diagonal in the final numeric coordinates: pushing the `A₁₂` static column's
pure-left readout through
`FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv`, the coordinate system
used by `Basis26.finalPureLeftAmbientReadout`, gives a Kronecker delta at the corresponding
initial-`Γ` pivot.

The index on the right is `Sum.inl (finalGammaEquivFin A H (Sum.inl j))`, whose inner `Sum.inl`
is the `InitialGammaIndex` summand of `FinePartition.A11.FinalPureLeftBasis.FinalGammaIndex`. As
`j` ranges over `A₁₂`, this covers only the initial half of the final `Γ` index type; see the
module docstring for the absorbed half. -/
theorem Basis26.FourthRow.finalNumeric_pureLeftProj_liveStaticCoefficientBasis_a12
    (j : FinePartition.PureLeftPullback.A12Index A (hPairDis := hPairDis)) :
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv A H
        (FinePartition.FourthRowRank.pureLeftProj A U
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))) =
      Finsupp.single
        (Sum.inl (FinePartition.A11.FinalPureLeftBasis.finalGammaEquivFin A H
          (Sum.inl j))) 1 := by
  rw [Basis26.FourthRow.pureLeftProj_liveStaticCoefficientBasis_a12 S H j,
    show (FinePartition.PureLeftPullback.a12ImageBasis A j :
        FinePartition.FourthRowRank.PureLeftCoeff A) =
      FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H
        (Sum.inl (Sum.inl j)) from
      (FinePartition.sumExtend_inl_eq
        (FinePartition.A11.FinalPureLeftBasis.finalGammaFamily_linearIndependent
          A H) (Sum.inl j)).symm]
  exact
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_gamma
      A H (Sum.inl j)

/-- The `Γ` row's `A₁₃` entry, in the final numeric coordinates, is `0`. -/
theorem Basis26.FourthRow.finalNumeric_pureLeftProj_liveStaticCoefficientBasis_a13
    (j : FinePartition.PureLeftPullback.A13Index A (hPairDis := hPairDis)) :
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv A H
        (FinePartition.FourthRowRank.pureLeftProj A U
          (Basis26.FourthRow.liveStaticCoefficientBasis S H
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))) = 0 := by
  rw [Basis26.FourthRow.pureLeftProj_liveStaticCoefficientBasis_a13 S H j,
    map_zero]

end Columns

/-! ### Index reconciliation

The row factorizations above are stated at `Basis26.Source`'s own index types (through
`source.deltaTailIndexEquiv`, `omega1IndexEquiv`, `omega2IndexEquiv`), whereas
`Basis26.RoutingData.fourthSelectedReadout` reaches the same basis-(26) coordinates through
`Fin.cast data.countsMatch.*_eq`.

`Basis26.RoutingData` has numeric count fields and no `source` field. Its `countsMatch` links
these fields to the canonical `Basis26.source A hPairDis`, so the reconciliation is the numeric
relabelling `Fin data.deltaTail → Fin source.deltaTailCount → source.finePartition.deltaTail`.

Each slot lemma below is `rfl`, and each composed row is obtained by instantiating the
corresponding factorization at `…IndexEquiv.symm (Fin.cast …)` and cancelling with
`Equiv.apply_symm_apply`. -/

section Reconciliation

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {hi : 0 < i}
  {hnormal :
    ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  {hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2}
  (data : Basis26.RoutingData A hi hnormal hPairDis hUsup)

/-- The `Δtail` slot of `fourthSelectedReadout` is the basis-(26) `q_{Δ_{[2:m]}}`
coordinate, at the `Fin.cast`-relabelled index. -/
theorem Basis26.RoutingData.fourthSelectedReadout_deltaTailSlot
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (q : Fin data.deltaTail) :
    data.fourthSelectedReadout x
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) =
      ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup).repr x
        (Sum.inl ((Basis26.source A hPairDis).qDeltaStaticIndex A
          (Fin.cast data.countsMatch.deltaTail_eq q))) :=
  rfl

/-- The `Ω₁` slot of `fourthSelectedReadout` is the basis-(26) `p_{Ω₁}`
coordinate.  Row 4's selection is mixed: `Δtail → Q`, `Ω₁`/`Ω₂` → `P`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_omega1Slot
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (q : Fin data.omega1) :
    data.fourthSelectedReadout x (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =
      ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup).repr x
        (Sum.inl ((Basis26.source A hPairDis).privatePStaticIndex A
          (Sum.inl (Sum.inr (Fin.cast data.countsMatch.omega1_eq q))))) :=
  rfl

/-- The `Ω₂` slot of `fourthSelectedReadout` is the basis-(26) `p_{Ω₂}`
coordinate. -/
theorem Basis26.RoutingData.fourthSelectedReadout_omega2Slot
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (q : Fin data.omega2) :
    data.fourthSelectedReadout x (Sum.inl (Sum.inl (Sum.inr q))) =
      ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup).repr x
        (Sum.inl ((Basis26.source A hPairDis).privatePStaticIndex A
          (Sum.inr (Fin.cast data.countsMatch.omega2_eq q)))) :=
  rfl

/-- The `Ψ₇b` slot of `fourthSelectedReadout` is the basis-(26) `Ψ₇b`
coordinate.  This slot needs no `Equiv`: `a7KernelCount` is already a `Fin`
count, so the `Fin.cast` alone reconciles it. -/
theorem Basis26.RoutingData.fourthSelectedReadout_psi7bSlot
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (q : Fin data.psi7b) :
    data.fourthSelectedReadout x (Sum.inl (Sum.inr q)) =
      ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
          A hnormal hUsup).repr x
        (Sum.inl (Sum.inr (Fin.cast data.countsMatch.psi7b_eq q))) :=
  rfl

/-- The `Γ` slot of `fourthSelectedReadout` is the final pure-left readout at the
`Fin.cast`-relabelled `Γ` coordinate. No `Equiv` is involved, because
`Basis26.finalPureLeftAmbientReadout` is already stated at the canonical `source.finePartition`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_gammaSlot
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (gamma : Fin data.gamma) :
    data.fourthSelectedReadout x (Sum.inr gamma) =
      Basis26.finalPureLeftAmbientReadout A hnormal hUsup
        (Basis26.source A hPairDis).finePartition x
        (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma)) :=
  rfl

/-! #### The rows in the `RoutingData` indexing

Each lemma below is the corresponding factorization above, reindexed so that its argument is a
slot of `data.FourthQtStaticIndex` rather than a `Basis26.Source` index. They are used in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.ForwardSubstitution`. -/

/-- The `Δtail` slot of `fourthSelectedReadout` at a physical row-4 vector `x` is the
`deltaTailQIndex` coordinate of the core `Q` projection of the Step-1 `y`/`z`-sheared coefficient
of `x`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_deltaTailSlot_coefficient
    (x : Basis26.PhysicalRowSpace A 3) (q : Fin data.deltaTail) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) =
      (Basis26.source A hPairDis).finePartition.qBasis.repr
        (NormalForm.BlockCount.coreQProj A U
          (FinePartition.Step1.step1ZAmbientShear A U
            (FinePartition.Step1.step1ZSupportedCorrection
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition)
            (FinePartition.Step1.step1YAmbientShear A U
              (FinePartition.Step1.step1YSupportedCorrection
                (Basis26.source A hPairDis).sharedA2
                (Basis26.source A hPairDis).finePartition)
              (Basis26.FourthRow.physicalToCoefficient
                A hnormal hPairDis hUsup x).1)))
        (FinePartition.deltaTailQIndex (Basis26.source A hPairDis).finePartition
          ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
            (Fin.cast data.countsMatch.deltaTail_eq q))) := by
  have h := (Basis26.source A hPairDis).qDeltaTail_physicalToCoefficient
    A hnormal hUsup x
    ((Basis26.source A hPairDis).deltaTailIndexEquiv.symm
      (Fin.cast data.countsMatch.deltaTail_eq q))
  rw [Equiv.apply_symm_apply] at h
  rw [data.fourthSelectedReadout_deltaTailSlot x.1 q, h]

/-- The `Ω₁` slot of `fourthSelectedReadout` at a physical row-4 vector `x` is the
`tailOmegaPIndex` coordinate of the core `P` projection of the Step-1 `y`-sheared coefficient of
`x`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_omega1Slot_coefficient
    (x : Basis26.PhysicalRowSpace A 3) (q : Fin data.omega1) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr q)))) =
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition)
            (Basis26.FourthRow.physicalToCoefficient
              A hnormal hPairDis hUsup x).1))
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inl
            ((Basis26.source A hPairDis).omega1IndexEquiv.symm
              (Fin.cast data.countsMatch.omega1_eq q))))) := by
  have h := (Basis26.source A hPairDis).pOmega1_physicalToCoefficient
    A hnormal hUsup x
    ((Basis26.source A hPairDis).omega1IndexEquiv.symm
      (Fin.cast data.countsMatch.omega1_eq q))
  rw [Equiv.apply_symm_apply] at h
  rw [data.fourthSelectedReadout_omega1Slot x.1 q, h]

/-- The `Ω₂` slot of `fourthSelectedReadout` at a physical row-4 vector `x` is the
`tailOmegaPIndex` coordinate of the core `P` projection of the Step-1 `y`-sheared coefficient of
`x`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_omega2Slot_coefficient
    (x : Basis26.PhysicalRowSpace A 3) (q : Fin data.omega2) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (Sum.inl (Sum.inr q))) =
      (Basis26.source A hPairDis).finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection
              (Basis26.source A hPairDis).sharedA2
              (Basis26.source A hPairDis).finePartition)
            (Basis26.FourthRow.physicalToCoefficient
              A hnormal hPairDis hUsup x).1))
        (FinePartition.tailOmegaPIndex (Basis26.source A hPairDis).finePartition
          (Sum.inr (Sum.inr
            ((Basis26.source A hPairDis).omega2IndexEquiv.symm
              (Fin.cast data.countsMatch.omega2_eq q))))) := by
  have h := (Basis26.source A hPairDis).pOmega2_physicalToCoefficient
    A hnormal hUsup x
    ((Basis26.source A hPairDis).omega2IndexEquiv.symm
      (Fin.cast data.countsMatch.omega2_eq q))
  rw [Equiv.apply_symm_apply] at h
  rw [data.fourthSelectedReadout_omega2Slot x.1 q, h]

/-- The `Ψ₇b` slot of `fourthSelectedReadout` at a physical row-4 vector `x` is
`a7PsiCoordinate` of the coefficient of `x`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_psi7bSlot_coefficient
    (x : Basis26.PhysicalRowSpace A 3) (q : Fin data.psi7b) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (Sum.inr q)) =
      (Basis26.source A hPairDis).a7PsiCoordinate A hnormal hUsup
        (Fin.cast data.countsMatch.psi7b_eq q)
        (Basis26.FourthRow.physicalToCoefficient
          A hnormal hPairDis hUsup x).1 := by
  rw [data.fourthSelectedReadout_psi7bSlot x.1 q]
  exact (Basis26.source A hPairDis).psiCoordinate_physicalToCoefficient
    A hnormal hUsup x (Fin.cast data.countsMatch.psi7b_eq q)

/-- The `Γ` slot of `fourthSelectedReadout` at a physical row-4 vector `x` is the final
numeric pure-left coordinate of the Step-1 sheared coefficient of `x`. -/
theorem Basis26.RoutingData.fourthSelectedReadout_gammaSlot_coefficient
    (x : Basis26.PhysicalRowSpace A 3) (gamma : Fin data.gamma) :
    data.fourthSelectedReadout
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (Sum.inr gamma) =
      Finsupp.linearEquivFunOnFinite F2 F2 _
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
          A (Basis26.source A hPairDis).finePartition
          (FinePartition.FourthRowRank.pureLeftProj A U
            (FinePartition.Step1.step1AmbientShear A
              (Basis26.source A hPairDis).finePartition
              (Basis26.FourthRow.physicalToCoefficient
                A hnormal hPairDis hUsup x).1)))
        (Sum.inl (Fin.cast data.countsMatch.gamma_eq gamma)) := by
  rw [data.fourthSelectedReadout_gammaSlot x.1 gamma,
    Basis26.finalPureLeftAmbientReadout_physicalToCoefficient
      A hnormal hUsup (Basis26.source A hPairDis).finePartition x]

end Reconciliation

end Grassmann.Pseudorandom
