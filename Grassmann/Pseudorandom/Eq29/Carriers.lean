import Grassmann.Pseudorandom.FinePartition.FourthRowRank
import Grassmann.Pseudorandom.FinePartition.Wiring
import Grassmann.Pseudorandom.Eq29.Routing.AYZLive
import Grassmann.Pseudorandom.Eq29.ResidualSplits

/-!
# Equation (29) index types and source predicates

The source and target index types of the ambient renaming behind equation (29) in §7 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006): the bijection from the form-(18) variable index (the §5.2 variable families `v`, `p`,
`q`, `u`, `w`, `y`, `z`, `a`, plus the `g` and `r` rows) to the index of basis (26) that sends each
variable family to its basis-(26) block. The file also gives the eq. (26) row predicates
`Eq29.sourceIsM1`, `Eq29.sourceIsM2`, `Eq29.sourceIsM3` on the source index
`Eq29.AmbientSourceIndex`, together with the live-slot predicate `Eq29.liveIsM3` and the index types
of the residual static/`P,Q` renaming. *Live* coordinates are the variables of the `K` blocks that
§7 Fourier-expands (`CleanKVariableIndex`, "clean" meaning with the `σ(·)` shifts removed); *static*
coordinates are the rest, held fixed.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- The source index type of the eq. (29) ambient renaming: the form-(18) full-variable
index, followed by the first-three-intersection and the fourwise-intersection blocks. -/
abbrev Eq29.AmbientSourceIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) : Type :=
  ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
      Fin (NormalForm.BlockCounts.firstThreeIntersectionCount A)) ⊕
    Fin (NormalForm.BlockCounts.fourwiseIntersectionCount A))

/-- The eq. (26) `M₁` (first-row) predicate on the source index `Eq29.AmbientSourceIndex` of
the eq. (29) ambient renaming.

* On the form-(18) variable block `Sum.inl (Sum.inl x)` it is the `M₁`
  classification `NormalForm.FirstThree.coreTailFullVariableIsFirstRow` (`True` exactly on
  `{v, p, u, y}`, `False` on `{a, q, w, z}`).  This is definitionally equal to
  `Basis26.isFirstRowVariable` (whose body is this same expression); it is restated here
  because that name lives in a module that imports this one.
* On the first-three intersection block `Sum.inl (Sum.inr _)` (the `r` rows,
  `M₁∩M₂∩M₃ ⊆ M₁`) and the fourwise intersection block `Sum.inr _` (`g ⊆ M₁`) it is
  `True`.

It has the same `Sum.elim` shape as `Basis26.NormalForm.M1Block`,
`Sum.elim (Sum.elim IsM1-form18 (fun _ => True)) (fun _ => True)`, so
`coord ∈ M1Block ↔ Eq29.sourceIsM1 A U coord` holds definitionally. -/
def Eq29.sourceIsM1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Eq29.AmbientSourceIndex A U → Prop :=
  Sum.elim
    (Sum.elim
      (NormalForm.FirstThree.coreTailFullVariableIsFirstRow
        (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
        (α := Module.Basis.ofVectorSpaceIndex F2 U))
      (fun _ => True))
    (fun _ => True)

/-- The eq. (26) `M₂` (second-row) predicate on the source index `Eq29.AmbientSourceIndex` of
the eq. (29) ambient renaming.

On the form-(18) variable block it is the second-row classification
`NormalForm.FirstThree.coreTailFullVariableIsSecondRow` (`True` exactly on
`{v, q, w, z}`, `False` on `{a, p, u, y}`).  On the two intersection blocks it is
`True`, since the `r` and `g` rows are contained in every `Mⱼ` block.  It is the predicate
`Basis26.NormalForm.M2Block` stated on the source index; it is restated here because the
`Basis26` modules import this one.
-/
def Eq29.sourceIsM2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Eq29.AmbientSourceIndex A U → Prop :=
  Sum.elim
    (Sum.elim
      (NormalForm.FirstThree.coreTailFullVariableIsSecondRow
        (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
        (α := Module.Basis.ofVectorSpaceIndex F2 U))
      (fun _ => True))
    (fun _ => True)

/-- The eq. (26) `M₃` (third-row) predicate on the source index `Eq29.AmbientSourceIndex` of
the eq. (29) ambient renaming.

On the form-(18) variable block it is the third-row classification
`NormalForm.FirstThree.coreTailFullVariableIsThirdRow` (`True` exactly on
`{a, p, u, q, w}`).  On the two intersection blocks it is `True`, since the `r`
and `g` rows are contained in every one of `M₁,M₂,M₃`.
-/
def Eq29.sourceIsM3
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    Eq29.AmbientSourceIndex A U → Prop :=
  Sum.elim
    (Sum.elim
      (NormalForm.FirstThree.coreTailFullVariableIsThirdRow
        (A := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (B := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (C := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
        (α := Module.Basis.ofVectorSpaceIndex F2 U))
      (fun _ => True))
    (fun _ => True)

/-- The live slots of the clean index `CleanKVariableIndex` that an `M₃` source can hit:
the live `a` copies `A1/A2/A3/A4` (`a_{Σ₁}, …, a_{Σ₄}`) and the `P,Q` copies
`P0/Q0/P0''/Q0''/P1/Q1` (`p, q` on `Δ₀'`, `Δ₀''`, `Δ₁`).

It is stated without `eq29ClearedK3TargetP`, which lives in a `Basis26` module importing this
one.  In `Basis26` the `A/P` half is read through `eq29ClearedK3TargetP` and the `Q` half
through the matched-copy identity `Basis26.NormalForm.reprCoeffMapFun_two_matchedPQCopies`. -/
def Eq29.liveIsM3
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (live : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      d0Right delta1) : Prop :=
  (∃ i : Fin sigma1, live = Sum.inl (cleanKAYZ_A1Index (sigma2 := sigma2)
    (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6) i)) ∨
  (∃ i : Fin sigma2, live = Sum.inl (cleanKAYZ_A2Index (sigma1 := sigma1)
    (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6) i)) ∨
  (∃ i : Fin sigma3, live = Sum.inl (cleanKAYZ_A3Index (sigma1 := sigma1)
    (sigma2 := sigma2) (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6) i)) ∨
  (∃ i : Fin sigma4, live = Sum.inl (cleanKAYZ_A4Index (sigma1 := sigma1)
    (sigma2 := sigma2) (sigma3 := sigma3) (phi5 := phi5) (phi6 := phi6) i)) ∨
  (∃ i : Fin psi7a, live = Sum.inr (cleanKPQ_P0Index (d0Right := d0Right)
    (delta1 := delta1) i)) ∨
  (∃ i : Fin psi7a, live = Sum.inr (cleanKPQ_Q0Index (d0Right := d0Right)
    (delta1 := delta1) i)) ∨
  (∃ i : Fin d0Right, live = Sum.inr (cleanKPQ_P0ppIndex (psi7a := psi7a)
    (delta1 := delta1) i)) ∨
  (∃ i : Fin d0Right, live = Sum.inr (cleanKPQ_Q0ppIndex (psi7a := psi7a)
    (delta1 := delta1) i)) ∨
  (∃ i : Fin delta1, live = Sum.inr (cleanKPQ_P1Index (psi7a := psi7a)
    (d0Right := d0Right) i)) ∨
  (∃ i : Fin delta1, live = Sum.inr (cleanKPQ_Q1Index (psi7a := psi7a)
    (d0Right := d0Right) i))

/-- The index type of the §5.2 variable blocks `v, p, u, q, w` (the `V`, mixed-left, pure-left,
mixed-right and pure-right blocks) used inside eq. (29). -/
def Eq29.VBlockIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  (Fin (Fintype.card (NormalForm.BlockBridge.VIndex
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) ⊕
    ((Fin (Fintype.card (NormalForm.BlockBridge.MixedLeftIndex
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) ⊕
        Fin (Fintype.card (NormalForm.BlockBridge.PureLeftIndex
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))) ⊕
      (Fin (Fintype.card (NormalForm.BlockBridge.MixedRightIndex
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) ⊕
        Fin (Fintype.card (NormalForm.BlockBridge.PureRightIndex
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))))))

/-- The source index type of the residual static/`P,Q` renaming, after the `A,Y,Z` copies
are removed from the eq. (29) ambient source index. -/
def Eq29.ResidualSourceIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (n7 : ℕ) : Type :=
  ((Eq29.VBlockIndex A ⊕ Fin n7) ⊕
    (Fin (NormalForm.BlockCounts.firstThreeIntersectionCount A) ⊕
      Fin (NormalForm.BlockCounts.fourwiseIntersectionCount A)))

/-- The target index type of the residual static/`P,Q` renaming, after the `A,Y,Z` copies
are removed from the eq. (29) ambient target index. -/
def Eq29.ResidualTargetIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (v deltaTail omega1 omega2 gamma gammaBar w psi7b psi7a d0Right delta1 : ℕ) :
    Type :=
  CleanKAmbientStaticIndex
      (NormalForm.BlockCounts.fourwiseIntersectionCount A)
      (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
      v deltaTail omega1 omega2 gamma gammaBar w psi7b ⊕
    CleanKPQCopiesIndex psi7a d0Right delta1

/-- The target index type of the eq. (29) ambient renaming at fixed block counts. -/
def Eq29.AmbientTargetIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) : Type :=
  CleanKAmbientSplitIndex
    (NormalForm.BlockCounts.fourwiseIntersectionCount A)
    (NormalForm.BlockCounts.firstThreeIntersectionCount A + 0 + 0 + 0)
    v deltaTail omega1 omega2 gamma gammaBar w psi7b
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1

/-- Under the count identities `v = cInf`, `gamma + gammaBar = cPureL`, `w = cPureR` and
`delta1 + deltaTail + omega1 + omega2 = d1`, the residual eq. (29) source and target index
types, written with explicit `Fin` blocks, are equivalent (the equivalence is a cardinality
count, not a specific block-by-block map). -/
theorem Eq29.residualAtomEquiv
    (g rRows cInf cPureL cPureR d1 : ℕ)
    (v deltaTail omega1 omega2 gamma gammaBar w psi7b psi7a d0Right delta1 : ℕ)
    (hv : v = cInf)
    (hgamma : gamma + gammaBar = cPureL)
    (hw : w = cPureR)
    (hdelta1 : delta1 + deltaTail + omega1 + omega2 = d1) :
    Nonempty
      ((((Fin cInf ⊕
            ((((Fin psi7a ⊕ Fin d0Right) ⊕ Fin d1) ⊕ Fin cPureL) ⊕
              (((Fin psi7a ⊕ Fin d0Right) ⊕ Fin d1) ⊕ Fin cPureR))) ⊕
          (Fin psi7a ⊕ Fin psi7b)) ⊕
        (Fin rRows ⊕ Fin g)) ≃
        (CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail omega1 omega2
            gamma gammaBar w psi7b ⊕
          CleanKPQCopiesIndex psi7a d0Right delta1)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [CleanKAmbientStaticIndex, CleanKPQCopiesIndex, TwiceIndex,
    Fintype.card_sum, Fintype.card_fin]
  omega


end

end Grassmann.Pseudorandom
