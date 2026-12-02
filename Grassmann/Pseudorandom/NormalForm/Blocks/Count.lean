import Grassmann.Pseudorandom.NormalForm.Blocks.Basic
import Grassmann.Pseudorandom.FourCorrelation.Lemma54
import Grassmann.Pseudorandom.NormalForm.Blocks.Bridge
import Grassmann.Pseudorandom.FinePartition.PQDecomposition
import Grassmann.Pseudorandom.NormalForm.QuotientTower
import Grassmann.Pseudorandom.Section7.AmbientDualFrequency
import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap
import Grassmann.Pseudorandom.FinePartition.A7.Shear
import Grassmann.Pseudorandom.FinePartition.Step3.SingleCopyPQNamedCarrier

/-!
# Named-block cardinalities

The block partitions behind the §5.5 normal form of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). Throughout, "A.2" and "A.3" are
Lemmas A.2 and A.3 of Appendix A: Lemma A.2 gives the seven-block basis `A₁, …, A₇` of the
`a × y × z` image of `rowspan(M₄)` (§5.3), Lemma A.3 the `Δ`/`Ω` partition of the matched
`p`/`q` index (§5.4). The file covers the Lemma A.2 `Σ`/`Φ`/`Ψ` partitions of the form-(18)
`a`-pivot, `y`-tail and `z`-tail indices (separately and matched to one seven-block normal
form), the relabeling of the form-(18) variables onto the named-block `Fin`-sums of eq. (26),
and the §5.5 Step 1–2 A₇ graph map, i.e. the linear map `f : z_{Ψ₇} → p_{Δ₀}` read off the
`p_{Δ₀}` components of the family `A₇ = {z_k + σ(p, u) : k ∈ Ψ₇}`: its construction from the
fourth rows before the A.2 projection, its restriction to the `Ψ₇` z-tail domain, the `P`-side
`Δ₀/Δ₁` basis change of the core `p`-index, and the resulting A₇ rank split.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-! ### §5.3 Σ-partition of the §5.5 form-(18) `a`-pivot index

`NormalForm.BlockBridge.exists_sigmaPartition` gives the Appendix A.2 `Σ`-classification of the
form-(18) `a`-pivots from a `Module.Basis ρ F2 (threeWayAImage W)` of the fourth row-space's
`a`-projection. `NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis` is such a
basis, indexed by the §5.2 form-(18) `a`-pivot index `Basis.ofVectorSpaceIndex F2 U`; it rests on
the §5.3 surjectivity
`NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayAImage_eq_top`.
Composing the two gives the §5.5 `a`-pivot `Σ`-partition. -/

/--
**§5.5 Σ-partition of the form-(18) `a`-pivot index.**

The form-(18) `a`-pivot index `Basis.ofVectorSpaceIndex F2 U` of the §5.5 normal
form admits the Appendix A.2 four-block `Σ`-partition
`α ≃ Σ₁ ⊕ Σ₂ ⊕ Σ₃ ⊕ Σ₄`.  This is `NormalForm.BlockBridge.exists_sigmaPartition`
applied to the `a`-projection basis
`NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis`, so the partition comes
from the §5.3 `a`-projection surjectivity rather than from a cardinality count.
-/
theorem NormalForm.BlockCount.positiveNormal_exists_sigmaPartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U)) := by
  classical
  have : Fintype (Module.Basis.ofVectorSpaceIndex F2 U) := Fintype.ofFinite _
  have :
      Module.Finite F2
        ↥(NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :=
    Module.Finite.of_finite
  exact NormalForm.BlockBridge.exists_sigmaPartition
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis A hnormal hPairDis hUsup)

/--
**§5.5 form-(18) full variable index → named-block `Fin`-sum relabeling.**

Given the Appendix A.2 `Σ`/`Φ`/`Ψ` partitions of the §5.5 form-(18)
`a`-pivot/`y`-tail/`z`-tail indices,
`NormalForm.BlockBridge.namedBlockEquiv` relabels the §5.5 form-(18) full variable
index onto the displayed named-block `Fin`-sum: the `a`-pivots become
`Σ₁⊕Σ₂⊕Σ₃⊕Σ₄`, the `v`-core/mixed/pure blocks stay `Fin`-indexed, and the
`y, z` tails become the `Φ`/`Ψ`-sums.

This is the relabeling used by the §5.5 eq. (26) ambient renaming; the `Σ`-partition input is
`NormalForm.BlockCount.positiveNormal_exists_sigmaPartition`. What the §5.5 renaming adds on
top of it is the A₇/A₁₁/`u_Γ̄` regrouping of the named-block `Fin`-sum into the nineteen-block
`CleanKAmbientSplitIndex` carrier.
-/
noncomputable def NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ≃
      ((((Fin σ.sigma1 ⊕ Fin σ.sigma2) ⊕ Fin σ.sigma3) ⊕ Fin σ.sigma4) ⊕
        ((Fin (Fintype.card (NormalForm.BlockBridge.VIndex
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
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))))) ⊕
          ((((Fin φ.phi1 ⊕ Fin φ.phi2) ⊕ Fin φ.phi5) ⊕ Fin φ.phi6) ⊕
            (((Fin ψ.psi1 ⊕ Fin ψ.psi3) ⊕ Fin ψ.psi5) ⊕ Fin ψ.psi7)))) := by
  classical
  exact NormalForm.BlockBridge.namedBlockEquiv
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)
    σ φ ψ

/--
Assemble the §5.5 ambient block carrier from the coordinate equivalence of the ambient basis
and a supplied eq. (26) block renaming of its index.

The coordinate change is `NormalForm.ambientCoordEquiv`, a `Module.Basis.indexEquiv` of the
ambient module.  The extra datum is the §5.5 combinatorial renaming `blockRenaming` of the
form-(18) quotient/intersection index into the eq. (26) block carrier
`CleanKAmbientSplitIndex`, together with the chosen block counts and the A₇
identity `psi7a = d0Left`.  Composing the two gives the carrier's
`ambientCoordEquiv` as a coordinate change through the basis rather than a bare
`Fintype.equivOfCardEq`, so constructing the carrier reduces to
producing `blockRenaming` with geometrically determined block counts.
-/
noncomputable def NormalForm.AmbientBlocks.ofGeometricRenaming
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (g v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b
      n0 n1 n2 n3 : ℕ)
    (hpsi : psi7a = d0Left)
    (blockRenaming :
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
        CleanKAmbientSplitIndex g (n0 + n1 + n2 + n3) v deltaTail omega1 omega2
          gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) :
    NormalForm.AmbientBlocks A where
  g := g
  v := v
  d0Left := d0Left
  d0Right := d0Right
  delta1 := delta1
  deltaTail := deltaTail
  omega1 := omega1
  omega2 := omega2
  gamma := gamma
  gammaBar := gammaBar
  w := w
  sigma1 := sigma1
  sigma2 := sigma2
  sigma3 := sigma3
  sigma4 := sigma4
  phi5 := phi5
  phi6 := phi6
  psi7a := psi7a
  psi7b := psi7b
  n0 := n0
  n1 := n1
  n2 := n2
  n3 := n3
  hpsi := hpsi
  ambientCoordEquiv :=
    (NormalForm.ambientCoordEquiv
      A hnormal hPairDis hUsup).trans blockRenaming

/--
Per-block relabeling for the §5.5 eq. (26) renaming: any chosen basis of a
finite-dimensional `F2`-module relabels its index type onto `Fin (finrank)`.

This is the "rename this variable block to a `Fin`-indexed block" step
that the paper §5.5 performs for every named block.  It is `Module.Basis.indexEquiv`
of the supplied block basis against the canonical `finBasis`, so the relabeling goes through
basis vectors rather than a bare cardinality transport.  The eq. (26) block renaming combines
one of these per named form-(18) source block with the A₇/A₁₁/`u_Γ̄` regrouping.
-/
noncomputable def NormalForm.BlockCount.blockBasis_finEquiv
    {ι E : Type*} [AddCommGroup E] [Module F2 E] [Module.Finite F2 E]
    (b : Module.Basis ι F2 E) :
    ι ≃ Fin (Module.finrank F2 E) :=
  b.indexEquiv (Module.finBasis F2 E)

/--
A chosen basis of a finite-dimensional `F2`-module has index cardinality equal to its
`finrank`; used in the block counts of the §5.5 block renaming.
-/
theorem NormalForm.BlockCount.card_blockBasisIndex_eq_finrank
    {ι E : Type*} [AddCommGroup E] [Module F2 E] [Module.Finite F2 E] [Fintype ι]
    (b : Module.Basis ι F2 E) :
    Fintype.card ι = Module.finrank F2 E := by
  classical
  rw [Fintype.card_eq.2 ⟨NormalForm.BlockCount.blockBasis_finEquiv b⟩, Fintype.card_fin]

/--
First §5.5 relabeling step: the whole form-(18) full-variable index of
the generated first-three pullback relabels onto `Fin (finrank …)` of its
spanning subspace.

This is `NormalForm.BlockCount.blockBasis_finEquiv` applied to the variable
basis `NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis`, i.e. the
relabeling of all form-(18) variables into a single `Fin`-indexed block through the basis
vectors.  The rest of §5.5 regroups this `Fin` block (A₇/A₁₁/`u_Γ̄`) into the named eq. (26)
blocks of `CleanKAmbientSplitIndex`.
-/
noncomputable def NormalForm.BlockCount.form18FullVariableIndex_finEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ≃
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)) := by
  classical
  letI := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A U
  haveI :
      Module.Finite F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :=
    Module.Finite.of_basis
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis)
  exact NormalForm.BlockCount.blockBasis_finEquiv
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis A hPairDis)

/--
Second §5.5 relabeling step: the entire left-hand index of the eq. (26)
block renaming relabels onto a three-block `Fin` sum, mapping the form-(18)
variable block, the first-three intersection block, and the four-wise
intersection block each onto a `Fin (finrank …)`.

This relabels every component of
`((FullVariableIndex ⊕ Fin firstThreeInt) ⊕ Fin fourwiseInt)` through
basis vectors (the form-(18) variable block via
`NormalForm.BlockCount.form18FullVariableIndex_finEquiv`; the two intersection blocks
are already `Fin`-indexed).  What remains for §5.5 is the
A₇/A₁₁/`u_Γ̄` regrouping of this three-block `Fin` sum into the named eq. (26)
blocks of `CleanKAmbientSplitIndex`.
-/
noncomputable def NormalForm.BlockCount.form18OriginalAmbientIndex_finBlockEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      ((Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
  (Equiv.sumCongr
    (Equiv.sumCongr
      (NormalForm.BlockCount.form18FullVariableIndex_finEquiv A hPairDis)
      (Equiv.refl _))
    (Equiv.refl _))

/-! ### §5.3 Φ/Ψ-partitions of the §5.5 `y`/`z`-tail indices

Besides the `Σ`-partition, the named-block relabeling
`NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv` takes a `Φ`-partition of the
`y`-tail index and a `Ψ`-partition of the `z`-tail index.
`NormalForm.BlockBridge.exists_phiPartition`/`_psiPartition` produce these from a
`Module.Basis` of the fourth row-space's `y`-projection or `z`-projection; for the
full `y`/`z`-tail index to be the basis index, the projection must be surjective
(`W.map threeWayY = ⊤`, `W.map threeWayZ = ⊤`), as the §5.3 `a`-case
needed `threeWayAImage W = ⊤`.

These surjectivities are
`NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayYImage_eq_top`
/ `..._threeWayZImage_eq_top`, and they give the projection bases
`NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis` /
`...ZProjectionBasis` used below. -/

/--
**§5.5 Φ-partition of the form-(18) `y`-tail index.**

The §5.3 `y`-projection partition `Y ≃ Φ₁⊕Φ₂⊕Φ₅⊕Φ₆`, the `Φ`-analogue of
`NormalForm.BlockCount.positiveNormal_exists_sigmaPartition`.  It uses the
`y`-projection surjectivity `W.map threeWayY = ⊤` of the concrete
fourth-row three-way submodule (`Y ⊆ A ⊕ Z ⊕ W`,
`NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayYImage_eq_top`)
and the corresponding `y`-projection basis
(`NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis`). -/
theorem NormalForm.BlockCount.positiveNormal_exists_phiPartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (NormalForm.BlockBridge.PhiPartition
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)) := by
  classical
  have : Fintype (Module.Basis.ofVectorSpaceIndex F2 U) := Fintype.ofFinite _
  have :
      Module.Finite F2
        ↥(NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :=
    Module.Finite.of_finite
  exact NormalForm.BlockBridge.exists_phiPartition
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis A hnormal hPairDis hUsup)

/--
**§5.5 Ψ-partition of the form-(18) `z`-tail index.**

The §5.3 `z`-projection partition `Z ≃ Ψ₁⊕Ψ₃⊕Ψ₅⊕Ψ₇`, the `Ψ`-analogue of
`NormalForm.BlockCount.positiveNormal_exists_sigmaPartition`.  It uses the `z`-projection
surjectivity `W.map threeWayZ = ⊤` (`Z ⊆ A ⊕ Y ⊕ W`,
`NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayZImage_eq_top`)
and the corresponding `z`-projection basis
(`NormalForm.Assembly.generatedFactorFourthA2ThreeWayZProjectionBasis`). -/
theorem NormalForm.BlockCount.positiveNormal_exists_psiPartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (NormalForm.BlockBridge.PsiPartition
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)) := by
  classical
  have : Fintype (Module.Basis.ofVectorSpaceIndex F2 U) := Fintype.ofFinite _
  have :
      Module.Finite F2
        ↥(NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :=
    Module.Finite.of_finite
  exact NormalForm.BlockBridge.exists_psiPartition
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayZProjectionBasis A hnormal hPairDis hUsup)

/--
**§5.5 matched Σ/Φ/Ψ partition of the form-(18) `a`/`y`/`z` indices (eq. (26)
tail matchings).**

The independent `Σ`/`Φ`/`Ψ` partitions
(`..._exists_sigmaPartition`/`_phiPartition`/`_psiPartition`) do not give the eq. (26)
tail size matchings (`Φ₁ = Σ₁ = Ψ₁`, `Φ₂ = Σ₂`, `Ψ₃ = Σ₃`, `Φ₅ = Ψ₅`),
since each chooses its own Appendix A.2 seven-block normal form.  This theorem
runs all three relabelings against a single seven-block normal form of the
concrete §5.5 fourth-row three-way submodule via
`NormalForm.BlockBridge.exists_matchedPartition`, so the block counts
`n₁..n₇` are common to the three relabelings and the eq. (26) tail matchings are
definitional in the resulting `NormalForm.BlockBridge.MatchedPartition`.

The three projection bases used are the `a`/`y`/`z` projection bases
(`..._ThreeWayAProjectionBasis`/`..._YProjectionBasis`/`..._ZProjectionBasis`), coming from
the §5.3 `a`/`y`/`z`-projection surjectivities.
-/
theorem NormalForm.BlockCount.positiveNormal_exists_matchedPartition
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Nonempty
      (NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A)) := by
  classical
  have : Fintype (Module.Basis.ofVectorSpaceIndex F2 U) := Fintype.ofFinite _
  have :
      Module.Finite F2
        ↥(NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :=
    Module.Finite.of_finite
  exact NormalForm.BlockBridge.exists_matchedPartition
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis A hnormal hPairDis hUsup)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayYProjectionBasis A hnormal hPairDis hUsup)
    (NormalForm.Assembly.generatedFactorFourthA2ThreeWayZProjectionBasis A hnormal hPairDis hUsup)

/--
**Single-copy form of the eq. (26) ambient carrier.**

The eq. (26) ambient carrier `CleanKAmbientSplitIndex` keeps the cleaned-`K`
live variables (the variables of the §7 blocks `K_s`, with the `σ(·)` shifts removed) in
their replicated `CleanKAYZIndex`/`CleanKPQIndex` form (each
`Σ`/`Φ` and `Δ` pivot already laid out in its eq. (29) `A,Y,Z`/`P,Q` copies).
This is the index-level equivalence that pulls those replications
back to the single-copy × multiplicity product carriers
`CleanKAYZReplicatedIndex`/`CleanKPQReplicatedIndex`, using the bijections
`cleanKAYZReplicationEquiv`/`cleanKPQReplicationEquiv`.

It is the target side of the §5.5 ambient regrouping: `_namedBlockEquiv` produces
single-copy named blocks, and this equivalence matches those single copies (paired with their
eq. (29) copy multiplicity) with the replicated carrier of the §7 normal form.  It is purely
the combinatorics of the eq. (29) replication.
-/
def NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 ≃
      (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b ⊕
        (CleanKAYZReplicatedIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 ⊕
          CleanKPQReplicatedIndex psi7a d0Right delta1)) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr
      (cleanKAYZReplicationEquiv sigma1 sigma2 sigma3 sigma4 phi5 phi6)
      (cleanKPQReplicationEquiv psi7a d0Right delta1))

/--
**Matched named-block target → `(v-block ⊕ Ψ₇) ⊕ matched A,Y,Z source`.**

`_namedBlockEquiv` relabels the form-(18) full variable index
onto the matched named-block sum `σ ⊕ (V ⊕ (φ ⊕ ψ))`, where (at the matched
seven-block counts `n₁..n₇`) the `σ`-blocks are the `a`-pivots
`((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₃) ⊕ Fin n₄`, the `φ`-blocks the `y`-tail
`((Fin n₁ ⊕ Fin n₂) ⊕ Fin n₅) ⊕ Fin n₆`, and the `ψ`-blocks the `z`-tail
`((Fin n₁ ⊕ Fin n₃) ⊕ Fin n₅) ⊕ Fin n₇`.

This `Fin`-sum permutation pulls the `Ψ₇` tail (`Fin n₇`) out of the `z`-tail
and regroups the remaining matched `a`/`y`/`z` blocks into the
matched A,Y,Z source carrier `cleanKAYZMatchedSourceIndex n₁..n₆`, leaving the `v`-block
`V` and the `Ψ₇` tail aside.  Composed with
`cleanKAYZMatchedSourceToCopiesEquiv`, this gives the eq. (26) `A,Y,Z`
displayed-copies assembly. -/
def NormalForm.BlockCount.matchedNamedBlock_extractAYZ
    (n1 n2 n3 n4 n5 n6 n7 : ℕ) (V : Type*) :
    ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
        (V ⊕
          ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
            (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))) ≃
      ((V ⊕ Fin n7) ⊕ cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6) where
  toFun x :=
    match x with
    | Sum.inl a => Sum.inr (Sum.inl (Sum.inl a))            -- a-blocks
    | Sum.inr (Sum.inl v) => Sum.inl (Sum.inl v)            -- v-block
    | Sum.inr (Sum.inr (Sum.inl y)) =>
        Sum.inr (Sum.inl (Sum.inr y))                       -- y-blocks
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) =>
        Sum.inr (Sum.inr z)                                 -- z-blocks minus Ψ₇
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr z7))) =>
        Sum.inl (Sum.inr z7)                                -- Ψ₇ tail
  invFun x :=
    match x with
    | Sum.inl (Sum.inl v) => Sum.inr (Sum.inl v)
    | Sum.inl (Sum.inr z7) => Sum.inr (Sum.inr (Sum.inr (Sum.inr z7)))
    | Sum.inr (Sum.inl (Sum.inl a)) => Sum.inl a
    | Sum.inr (Sum.inl (Sum.inr y)) => Sum.inr (Sum.inr (Sum.inl y))
    | Sum.inr (Sum.inr z) => Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))
  left_inv x := by
    rcases x with a | (v | (y | (z | z7))) <;> rfl
  right_inv x := by
    rcases x with (v | z7) | ((a | y) | z) <;> rfl

/--
Matched `A,Y,Z` source-to-displayed-copies assembly with two extra static
intersection blocks carried alongside.

This is the finite-sum bookkeeping used by the §5.5 ambient renaming: first
apply a named-block relabeling, then pull out the `Ψ₇` tail and assemble the
matched `A,Y,Z` copies.  Stating it generically keeps the later geometric theorem
from rebuilding this large equivalence inline.
-/
def NormalForm.BlockCount.matchedAYZCopies_withIntersections
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6) :
    ((X ⊕ F3) ⊕ F4) ≃
      (((V ⊕ Fin n7) ⊕ (F3 ⊕ F4)) ⊕
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6) :=
  ((Equiv.sumCongr (Equiv.sumCongr namedBlockEquiv (Equiv.refl _)) (Equiv.refl _)).trans
    ((Equiv.sumCongr
      (Equiv.sumCongr
        (NormalForm.BlockCount.matchedNamedBlock_extractAYZ n1 n2 n3 n4 n5 n6 n7 V)
        (Equiv.refl _))
      (Equiv.refl _)).trans
      (({
        toFun := fun x =>
          match x with
          | Sum.inl (Sum.inl (Sum.inl vn)) => Sum.inl (Sum.inl vn)
          | Sum.inl (Sum.inl (Sum.inr ms)) => Sum.inr ms
          | Sum.inl (Sum.inr f3) => Sum.inl (Sum.inr (Sum.inl f3))
          | Sum.inr f4 => Sum.inl (Sum.inr (Sum.inr f4))
        invFun := fun x =>
          match x with
          | Sum.inl (Sum.inl vn) => Sum.inl (Sum.inl (Sum.inl vn))
          | Sum.inl (Sum.inr (Sum.inl f3)) => Sum.inl (Sum.inr f3)
          | Sum.inl (Sum.inr (Sum.inr f4)) => Sum.inr f4
          | Sum.inr ms => Sum.inl (Sum.inl (Sum.inr ms))
        left_inv := by rintro (((_ | _) | _) | _) <;> rfl
        right_inv := by rintro ((_ | (_ | _)) | _) <;> rfl } :
        (((V ⊕ Fin n7) ⊕ cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6) ⊕ F3) ⊕ F4 ≃
          (((V ⊕ Fin n7) ⊕ (F3 ⊕ F4)) ⊕
            cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6)).trans
        (Equiv.sumCongr (Equiv.refl _) matchedCopies))))

/-! ## §5.5 Step 1–2: the A₇ graph map `f` from the original fourth rows before A.2

The §5.5 Step-2 graph map `f : Span(z_{Ψ₇}) → Span(p_{Δ₀})` records the
`σ(p_{Δ₀})` component of the `A₇` vector `z_k + σ(p,u)`.  The A.2 quotient discards that
`σ(p,u)` content (`AppendixA2.tailFamily` records `A₇` as the pure z-tail
`((0,0), z₇ i)`); it survives only in the fourth-row presentation in form-(18) coefficient
coordinates, before the A.2 projection forgets the core `v,p,u,q,w` variables.

This section builds `f` from that layer:

* **Pre-A.2 fourth-row space** `M4' := FourthForm18CoefficientSubmodule A hPairDis`
  — the fourth generated quotient rowspace expressed in form-(18) coefficients
  `α ⊕ ((v,p,u,q,w) ⊕ (y,z))`, still carrying the core `σ(p,u)` form.
* **A.2 projection** `A2Proj := FourthA2ProjectionMap A hPairDis` — drops the core
  `β = (v,p,u,q,w)` coordinates, landing in the three-way `a × y × z` space.  Its
  range is the A.2 fourth-row image.
* **Pre-A.2 lift (section)** `a7Lift : range(A2Proj) →ₗ M4'` with
  `A2Proj ∘ a7Lift = id` — a right inverse of the surjection onto the
  range (over the field `F2`, `LinearMap.exists_rightInverse_of_surjective`).
  For each retained A.2 fourth-row vector `w` (in
  particular each z-tail `z`), `a7Lift w` is a pre-A.2 fourth-row vector
  whose A.2 projection is exactly `w`; this lift property rules out a zero lift.
* **Discarded core component** `coreProj : M4' →ₗ (β →₀ F2)` — the `β = (v,p,u,q,w)`
  coordinate block that A.2 forgets; `coreProj (a7Lift w)` is the
  `σ(v,p,u,q,w)` form of the pre-A.2 representative.

The §5.5 Step-1/Step-2 row operations (Step 1: absorb `v,q,w` into `z`; Step 2:
strip `p_{Δ₁}` via `A₈`, change the matched `p_{Δ₀}` basis, project to `p_{Δ₀}`)
act on `coreProj (a7Lift w)` to isolate its `p_{Δ₀}` coordinate; `f w` is that
coordinate.  The final selection of the `p_{Δ₀}` sub-block of the A.3 fine-block partition of
the core `(v,p,u,q,w)` index is carried out in the later sections of this file. -/

/-- The core `β = (v,p,u,q,w)` coordinate projection of a form-(18) coefficient
vector: keep the middle `CoreVariableIndex` block of `α ⊕ (β ⊕ γ)`, the part the
A.2 projection forgets and where `σ(p,u)` lives.  This is the readout of the discarded
component in §5.5 Step 2. -/
noncomputable def NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2) :=
  let α := Module.Basis.ofVectorSpaceIndex F2 U
  let β := NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A
  let γ := NormalForm.Assembly.GeneratedFactorFirstThreeForm18TailPairIndex A
  let splitFull :
      (α ⊕ (β ⊕ γ) →₀ F2) →ₗ[F2] (α →₀ F2) × ((β ⊕ γ) →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap
  let splitTail :
      ((β ⊕ γ) →₀ F2) →ₗ[F2] (β →₀ F2) × (γ →₀ F2) :=
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).toLinearMap
  let core :
      (α ⊕ (β ⊕ γ) →₀ F2) →ₗ[F2] (β →₀ F2) :=
    ((LinearMap.fst F2 (β →₀ F2) (γ →₀ F2)).comp splitTail).comp
      ((LinearMap.snd F2 (α →₀ F2) ((β ⊕ γ) →₀ F2)).comp splitFull)
  core

-- `maxHeartbeats` is raised because unifying the `obtain` pattern for the eleven-component
-- existential of `positiveNormal_exists_originalPullbackData` with this theorem's large nested
-- existential statement times out at `isDefEq` under the default limit.
set_option maxHeartbeats 1000000 in
/--
**§5.5 Step 1–2: the pre-A.2 A₇ graph map from the original fourth rows.**

Builds, from the §5.1–5.2 positive-normal original pullback data, a graph
map `f : ↥(range A2Proj) →ₗ[F2] (β →₀ F2)` together with the pre-A.2 lift
`a7Lift` and the proof that the A.2 projection of `a7Lift` is the identity on the
A.2 fourth-row image.  Concretely:

* `M4'` is the pre-A.2 fourth-row coefficient submodule
  (`FourthForm18CoefficientSubmodule`), carrying the core `σ(p,u)` form;
* `A2Proj : ↥M4' →ₗ A2Space` is the A.2 projection (`FourthA2ProjectionMap`)
  dropping the core variables;
* `a7Lift : ↥(range A2Proj) →ₗ ↥M4'` is a section of `A2Proj`:
  `A2Proj (a7Lift w) = w` for every retained A.2 fourth-row vector `w`
  (`ha7Lift`), so each `a7Lift w` is a pre-A.2 fourth-row representative
  whose A.2 projection is exactly `w`;
* `f := coreProj ∘ M4'.subtype ∘ a7Lift` reads off the discarded core
  `β = (v,p,u,q,w)` coordinate of that pre-A.2 representative, i.e. the
  `σ(v,p,u,q,w)` form, where `σ(p_{Δ₀})` lives.

The theorem does not claim `finrank (range A2Proj) = finrank M4'`; the domain is the
A.2 fourth-row image (whose z-tail block has the retained `Ψ₇` dimension `n₇` via
`NormalForm.BlockBridge.exists_psi7ZTailSpace`).  Restricting `f`'s codomain from the full
core index `β` to the named `p_{Δ₀}` block of the A.3 fine-block partition is done later in
this file.
-/
theorem NormalForm.BlockCount.exists_A7GraphMap_fromOriginalFourthRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ (U : Submodule F2
          (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (hPairDis :
          Disjoint
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
        (a7Lift :
          ↥(LinearMap.range
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) →ₗ[F2]
            ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))
        (f :
          ↥(LinearMap.range
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) →ₗ[F2]
            (NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2)),
      -- `a7Lift` is a section of the A.2 projection:
      -- every retained A.2 fourth-row vector `w` has a pre-A.2 representative
      -- `a7Lift w` whose A.2 projection is exactly `w`.
      (∀ w : ↥(LinearMap.range
            (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)),
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis (a7Lift w) =
          (w : NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U)) ∧
      -- `f` is the discarded-core `σ(v,p,u,q,w)` coordinate of that representative.
      (∀ w, f w =
        NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
          ((a7Lift w :
            NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))) := by
  classical
  obtain ⟨U, _hUdis, _hUsup, hPairDis, _n₁, _n₂, _n₃, _n₄, _n₅, _n₆, _n₇,
    _coeffLift, _coeffKernel, _hEvalLI, _hEvalSpan⟩ :=
    NormalForm.Positive.positiveNormal_exists_originalPullbackData A hnormal
  refine ⟨U, hPairDis, ?_⟩
  -- The A.2 projection is surjective onto its range; choose a section.
  let A2Proj := NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
  have hA2Proj : A2Proj = NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis := rfl
  have hsurj : LinearMap.range A2Proj.rangeRestrict = ⊤ :=
    LinearMap.range_rangeRestrict A2Proj
  -- Over the field `F2` the range is a vector space, hence free and projective.
  have : Module.Projective F2 ↥(LinearMap.range A2Proj) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace F2 ↥(LinearMap.range A2Proj))
  obtain ⟨a7Lift, ha7⟩ := LinearMap.exists_rightInverse_of_surjective A2Proj.rangeRestrict hsurj
  -- `a7Lift : range A2Proj →ₗ M4'` with `A2Proj.rangeRestrict ∘ a7Lift = id`.
  refine ⟨a7Lift,
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U).comp
      (((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype).comp
        a7Lift),
    ?_, ?_⟩
  · -- The lift is a section of the A.2 projection.
    intro w
    have := LinearMap.congr_fun ha7 w
    -- `A2Proj.rangeRestrict (a7Lift w) = w`, i.e. `A2Proj (a7Lift w) = (w : ...)`.
    have hval := congrArg (Subtype.val) this
    simpa [LinearMap.rangeRestrict, hA2Proj] using hval
  · intro w
    simp only [LinearMap.comp_apply, Submodule.coe_subtype]

/-- **§5.5 Step 2 — the named core `p`-index.**

The discarded core index `β = (v,p,u,q,w)`
(`NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex`) is the sum
`Acore⊓Bcore ⊕ ((mixedL ⊕ pureLeftCoord) ⊕ (mixedR ⊕ pureRightCoord))`.  The
`p`-variable block — the matched `p` of paper §5.4, where the
§5.5 Step-2 `σ(p_{Δ₀})` form is supported — is the mixed block
`productFstRange (ThreeRowNormalForm.mixedComplement)` viewed on the left (first-row) product
axis: the `Sum.inr ∘ Sum.inl ∘ Sum.inl` summand (the `yMixed` coordinate).  This
abbrev names that `p`-index; restricting the A₇ graph map's codomain to it strips
the `v,u,q,w` directions, leaving the `p`-coordinate carrier (the A.3 fine-block
`Δ₀/Δ₁`-decomposable `p`-index). -/
abbrev NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  Module.Basis.ofVectorSpaceIndex F2
    (productFstRange
      (ThreeRowNormalForm.mixedComplement
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The inclusion of the named core `p`-index into the full core
`β = (v,p,u,q,w)` index (the `Sum.inr ∘ Sum.inl ∘ Sum.inl` summand embedding, the
left-axis view of the mixed block).  It is injective, so it induces a `Finsupp`
coordinate projection `(β →₀ F2) →ₗ (p →₀ F2)` via `Finsupp.lcomapDomain`. -/
def NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A :=
  fun s => Sum.inr (Sum.inl (Sum.inl s))

theorem NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Function.Injective
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A) := by
  intro a b hab
  simpa [NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl] using hab

-- `maxHeartbeats` is raised for the same reason as for `exists_A7GraphMap_fromOriginalFourthRows`:
-- destructuring that theorem's large nested existential with `obtain` times out at `isDefEq`.
set_option maxHeartbeats 1000000 in
/-- **§5.5 Step 2 — the `p`-codomain-restricted A₇ graph map.**

Restricts the pre-A.2 A₇ graph map to the named core `p` coordinates.  The resulting
linear map is the `σ(p)` component of the `coreProj (a7Lift w)` form, together with the
`a7Lift` section and its σ-tie.

The later construction uses the `Z₇`-domain map first and then the `Δ₀` projection; this
declaration is the corresponding codomain-first map. -/
theorem NormalForm.BlockCount.exists_A7GraphMap_pRestricted_fromOriginalFourthRows
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ (U : Submodule F2
          (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (hPairDis :
          Disjoint
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
              NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
        (a7Lift :
          ↥(LinearMap.range
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) →ₗ[F2]
            ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))
        (fP :
          ↥(LinearMap.range
              (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) →ₗ[F2]
            (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →₀ F2)),
      -- `a7Lift` is a section of the A.2 projection.
      (∀ w : ↥(LinearMap.range
            (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)),
        NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis (a7Lift w) =
          (w : NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U)) ∧
      -- `fP` is the `p`-restriction of the discarded-core σ-form (the σ-tie), so it is
      -- not the zero map in general.
      (∀ w, fP w =
        (Finsupp.lcomapDomain
            (M := F2)
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
          (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U)
          ((a7Lift w :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2))) := by
  classical
  obtain ⟨U, hPairDis, a7Lift, f, ha7Sec, hf⟩ :=
    NormalForm.BlockCount.exists_A7GraphMap_fromOriginalFourthRows A hnormal
  refine ⟨U, hPairDis, a7Lift,
    (Finsupp.lcomapDomain
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp f,
    ha7Sec, ?_⟩
  intro w
  simp only [LinearMap.comp_apply, hf w]

/-! ## §5.5 Step 2 — the `Ψ₇` z-tail domain `Z₇` inside `range(A2Proj)`

The §5.5 Step-2 A₇ graph-rank split needs the `Ψ₇` z-tail as the
domain of the graph map, with `finrank(domain) = n₇`.  The
`NormalForm.BlockCount.exists_A7GraphMap_*` theorems above build the graph map on the whole of
`range(A2Proj)` (choosing a section of the full range), so their domain is the full A.2
fourth-row image rather than the `Ψ₇` z-tail.

This section restricts the domain to the `Ψ₇` z-tail submodule
`Z₇ ⊆ range(A2Proj)`, taken from the Appendix A.2 seven-block family
of the same fourth-row A.2 image — the `z₇` (paper `A₇`) summand
`Sum.inr (Sum.inr i)` of `AppendixA2.sevenBlockFamily`, whose vectors are the
pure z-tail `((0,0), z₇ i)`.  Because `span(sevenBlockFamily) = range(A2Proj)`
(`hspan` composed with `…_fourthA2ProjectionMap_range_eq`), each such vector
lies in `range(A2Proj)`, so `Z₇` is a submodule of `range(A2Proj)` rather than a
separate space.  `finrank Z₇ = n₇` follows from the A.2
`Z`-family independence restricted to the `z₇` summand, the same extraction as in
`NormalForm.BlockBridge.exists_psi7ZTailSpace`.

The codomain stays the full core `p`-index
`NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex` (the paper `σ(p)`
carrier); the `p_{Δ₀}` sub-block selection and the A₈ `p_{Δ₁}`-strip come in the next
section. -/

/-- The `A₇` summand of the Appendix A.2 seven-block presentation of the
fourth-row A.2 image, viewed as a family valued in `range(A2Proj)`.

`a7RangeVec i` is the `z₇` (paper `A₇`) seven-block vector
`((0,0), z₇ i)` — the `Sum.inr (Sum.inr i)` summand of
`AppendixA2.sevenBlockFamily` — together with its membership in
`range(A2Proj)` (it lies in the span `= range(A2Proj)`).  This is the basis
family of the retained `Ψ₇` z-tail domain `Z₇`. -/
noncomputable def NormalForm.BlockCount.a7Z7RangeVec
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :
    Fin n₇ →
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
  fun k =>
    ⟨AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
        (Sum.inr (Sum.inr k)),
      by
        rw [NormalForm.Assembly.generatedFactor_fourthA2ProjectionMap_range_eq A hPairDis,
          ← hspan]
        exact Submodule.subset_span ⟨Sum.inr (Sum.inr k), rfl⟩⟩

/-- The underlying ambient vector of `NormalForm.BlockCount.a7Z7RangeVec` is the A₇
(`Sum.inr (Sum.inr ·)`) summand of the Appendix A.2 seven-block family. -/
@[simp]
theorem NormalForm.BlockCount.a7Z7RangeVec_coe
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (k : Fin n₇) :
    (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
        z₇ hspan k :
      NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U) =
      AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
        (Sum.inr (Sum.inr k)) :=
  rfl

/-- The retained `Ψ₇` z-tail domain `Z₇ ⊆ range(A2Proj)`: the span of the `A₇`
seven-block summand, a submodule of the A.2 fourth-row image. -/
noncomputable def NormalForm.BlockCount.a7Z7InRange
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) :
    Submodule F2
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
  Submodule.span F2
    (Set.range
      (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
        y₆ z₇ hspan))

/-- The `A₇` seven-block family `NormalForm.BlockCount.a7Z7RangeVec` is linearly
independent: it is the `z₇` summand of the linearly independent A.2 seven-block
family, transported into the subtype `range(A2Proj)`. -/
theorem NormalForm.BlockCount.a7Z7RangeVec_linearIndependent
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    LinearIndependent F2
      (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
        y₆ z₇ hspan) := by
  classical
  -- The full seven-block family is independent in the ambient three-way space.
  have hseven :
      LinearIndependent F2
        (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇) :=
    AppendixA2.sevenBlockFamily_linearIndependent_of_components
      a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hA hY hZ
  -- Restrict it to the A₇ summand `Sum.inr (Sum.inr ·)` (injective).
  have hsub :
      LinearIndependent F2
        (fun k : Fin n₇ =>
          AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇
            (Sum.inr (Sum.inr k))) :=
    hseven.comp (fun k => Sum.inr (Sum.inr k))
      (fun i j hij => Sum.inr.inj (Sum.inr.inj hij))
  -- The A₇ summand family is exactly `subtype ∘ a7RangeVec`.
  apply LinearIndependent.of_comp
    (LinearMap.range
      (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)).subtype
  convert hsub using 1
  funext k
  simp [Function.comp]

/-- **§5.5 Step 2 — `finrank Z₇ = n₇`.**  The retained `Ψ₇` z-tail domain inside
`range(A2Proj)` has dimension exactly the A₇ block size `n₇`. -/
theorem NormalForm.BlockCount.a7Z7InRange_finrank
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    Module.finrank F2
        (NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
          y₆ z₇ hspan) =
      n₇ := by
  have hli :=
    NormalForm.BlockCount.a7Z7RangeVec_linearIndependent A hPairDis a₁ y₁ z₁ a₂ y₂ a₃
      z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ
  change Module.finrank F2
    (Submodule.span F2 (Set.range
      (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
        y₆ z₇ hspan))) = n₇
  simpa only [Fintype.card_fin] using finrank_span_eq_card hli

-- `maxHeartbeats` and `synthInstance.maxHeartbeats` are raised because elaborating the
-- twelve-family (`a1..z7`, `hspan`, `hA`, `hY`, `hZ`) statement below times out at `whnf`
-- under the default limit, and the `Module.Basis`/`linearIndependentSpanBasis` instances in
-- the proof add instance-search cost. The basis `b` and its coordinate maps `coreSigma`, `g`
-- are already isolated as explicit `let`s.
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 800000 in
/-- **§5.5 Step 2 — the A₇ graph map on the `Ψ₇` z-tail domain `Z₇`.**

Builds, from the fixed `U`/`hPairDis` and the given Appendix A.2 seven-block data
(`a₁ … z₇`, `hspan`, `hA/hY/hZ`), the A₇ graph map

  `fZ : ↥Z₇ →ₗ[F2] (corePIndex →₀ F2)`

whose domain `Z₇ = NormalForm.BlockCount.a7Z7InRange ⊆ range(A2Proj)` is the retained
`Ψ₇` z-tail (`finrank Z₇ = n₇`) and whose codomain is the full core `p`-index
`NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex` (the paper `σ(p)`
carrier).

The map is built from the seven-block pullback `lift`
(`NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion`,
the lift on the A₇ summand, with `q ∘ lift = sevenBlockFamily`), not from an arbitrary
right inverse on all of `range(A2Proj)`.  `fZ` reads, off each A₇ basis vector
`a7RangeVec k = ((0,0), z₇ k)`, the `p`-restriction of the discarded core
`σ(v,p,u,q,w)` coordinate of its pre-A.2 representative `lift (A₇ k)`:

  `fZ (a7RangeVec k) = corePIndexProj (coreProj (lift (A₇ k)))`   (the σ-tie),
  `q (lift (A₇ k))  = a7RangeVec k`                                (the section tie).

The σ-tie identifies `fZ` with the `σ(p)` form of the fourth-row A₇ representatives.

This theorem handles the domain side; the `p_{Δ₀}` codomain restriction (the A₈
`p_{Δ₁}`-strip and the matched-`p_{Δ₀}` basis change) is the next section. -/
theorem NormalForm.BlockCount.exists_A7GraphMap_Z7Domain
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇)) :
    ∃ (lift :
        FourCorrelation.Lemma52.SevenBlockIndex
            (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
        (fZ :
          ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan) →ₗ[F2]
            (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →₀ F2)),
      -- (section tie) `q ∘ lift = sevenBlockFamily`: the lift on the A₇ summand
      -- projects to the A₇ z-tail vector `a7RangeVec k`.
      (∀ k : Fin n₇,
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis
            (lift (Sum.inr (Sum.inr k))) :
          NormalForm.Assembly.GeneratedFactorFirstThreeA2ThreeWaySpace A U) =
          (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan k : _)) ∧
      -- (σ-tie) `fZ` on the A₇ basis vector is the `p`-restriction
      -- of the discarded-core σ-form of the pre-A.2 representative.
      (∀ k : Fin n₇,
        fZ ⟨NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan k,
            Submodule.subset_span ⟨k, rfl⟩⟩ =
          (Finsupp.lcomapDomain
              (M := F2)
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
            (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U)
            ((lift (Sum.inr (Sum.inr k)) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2))) := by
  classical
  -- The seven-block pullback lift (`q ∘ lift = family`).
  obtain ⟨lift, _kernel, hlift, _hLI, _hspanW, _hfin⟩ :=
    NormalForm.Assembly.generatedFactor_fourthA2_exists_sevenBlockPullbackCompletion
      A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ
  have hli :=
    NormalForm.BlockCount.a7Z7RangeVec_linearIndependent A hPairDis a₁ y₁ z₁ a₂ y₂ a₃
      z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ
  let b := linearIndependentSpanBasis
      (NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
        y₆ z₇ hspan) hli
  -- The σ(p)-form of each A₇ representative, as the graph-map data `g`.
  let coreSigma :
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
        (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →₀ F2) :=
    (Finsupp.lcomapDomain
        (M := F2)
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
        (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U)
  let g :
      Fin n₇ → (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →₀ F2) :=
    fun k =>
      coreSigma
        ((lift (Sum.inr (Sum.inr k)) :
          NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2))
  refine ⟨lift, b.constr F2 g, ?_, ?_⟩
  · -- Section tie: `q (lift (A₇ k)) = a7RangeVec k` from `q ∘ lift = family`.
    intro k
    rw [NormalForm.BlockCount.a7Z7RangeVec_coe]
    exact congrFun hlift (Sum.inr (Sum.inr k))
  · -- σ-tie: evaluate `constr` on the A₇ basis vector.
    intro k
    have hbk :
        b k =
          (⟨NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan k,
            Submodule.subset_span ⟨k, rfl⟩⟩ :
            ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄
              y₅ z₅ y₆ z₇ hspan)) := by
      apply Subtype.ext
      simp only [b, linearIndependentSpanBasis, Module.Basis.mk_apply]
    exact (congrArg (⇑(b.constr F2 g)) hbk).symm.trans
      (Module.Basis.constr_basis b F2 g k)

/--
**Appendix A.3 `P`-side matched basis change (the `P`-half of §5.5 Step 2).**

For any `W ⊆ P × Q` with `P` finite-dimensional, the `P`-fresh `A₈` graph-lift
coordinates of `W` (the first projection of the A.3 graph-lift family,
`FinePartition.exists_graphPureQBasis`) are linearly independent, span
the first projection `W.map fst`, and complete to a basis `pBasis` of all of `P`
(via `Basis.sumExtend`).  The completion index `Δ₀` is the "free" `p`-index and
the `P`-fresh index `Δ₁` sits on the `Sum.inr` side of `pBasis`.

So the `Δ₁` coordinates are the `A₈` graph pivots of `W`.  The matched `q`-basis
(sharing the index `Δ₀ ⊕ Δ₁`, realising the displayed `p_i + σ(q)` form) is
handled at the call site. -/
theorem NormalForm.BlockCount.exists_pFreshBasisChange
    {K : Type u_1} {P : Type u_2} {Q : Type u_3}
    [DivisionRing K] [AddCommGroup P] [AddCommGroup Q] [Module K P] [Module K Q]
    [FiniteDimensional K P]
    (W : Submodule K (P × Q)) :
    ∃ (delta0 : Type u_2) (delta1 : Type u_2) (_ : Fintype delta0)
      (_ : Fintype delta1)
      (pBasis : Module.Basis (delta0 ⊕ delta1) K P)
      (pFresh : delta1 → P),
      (∀ s, pBasis (Sum.inr s) = pFresh s) ∧
      (∀ s, pFresh s ∈ W.map (LinearMap.fst K P Q)) ∧
      Submodule.span K (Set.range pFresh) = W.map (LinearMap.fst K P Q) := by
  classical
  obtain ⟨ιP, _κ, gv, _c, _hgvW, _hcPQ, hgvfst_li, hgvfst_span, _hc_span,
    _basisW, _hbasisW⟩ :=
    FinePartition.exists_graphPureQBasis W
  -- The `P`-fresh family: first coordinates of the graph lifts; independent,
  -- spanning `W.map fst`.
  let pFresh : ιP → P := fun i => (gv i).1
  have hpFresh : pFresh = fun i => (gv i).1 := rfl
  have hli : LinearIndependent K pFresh := hgvfst_li
  -- Extend it to a basis of `P`.
  let ext := Module.Basis.sumExtend hli
  have hext : ext = Module.Basis.sumExtend hli := rfl
  -- Reindex so the `P`-fresh index `ιP` sits on the `Sum.inr` side.
  let e : (ιP ⊕ ↥(Module.Basis.sumExtendIndex hli)) ≃
      (↥(Module.Basis.sumExtendIndex hli) ⊕ ιP) := Equiv.sumComm _ _
  let pBasis : Module.Basis (↥(Module.Basis.sumExtendIndex hli) ⊕ ιP) K P :=
    ext.reindex e
  have hpBasis : pBasis = ext.reindex e := rfl
  -- `P` is finite-dimensional, so the basis index `Δ₀ ⊕ Δ₁` is finite.
  have hft : Fintype (↥(Module.Basis.sumExtendIndex hli) ⊕ ιP) :=
    FiniteDimensional.fintypeBasisIndex pBasis
  have hft0 : Fintype (↥(Module.Basis.sumExtendIndex hli)) :=
    Fintype.ofInjective (Sum.inl (β := ιP)) Sum.inl_injective
  have hft1 : Fintype ιP :=
    Fintype.ofInjective (Sum.inr (α := ↥(Module.Basis.sumExtendIndex hli)))
      Sum.inr_injective
  refine ⟨↥(Module.Basis.sumExtendIndex hli), ιP, hft0, hft1, pBasis,
    pFresh, ?_, ?_, ?_⟩
  · -- `pBasis (Sum.inr i) = pFresh i`.
    intro s
    rw [hpBasis, Module.Basis.reindex_apply]
    show ext (e.symm (Sum.inr s)) = pFresh s
    have : e.symm (Sum.inr s) = (Sum.inl s : ιP ⊕ ↥(Module.Basis.sumExtendIndex hli)) := rfl
    rw [this, hext, FinePartition.sumExtend_inl_eq]
  · -- Each `pFresh i ∈ W.map fst`.
    intro s
    have : (gv s).1 ∈ Submodule.span K (Set.range (fun k => (gv k).1)) :=
      Submodule.subset_span ⟨s, rfl⟩
    rw [hgvfst_span] at this
    exact this
  · -- `span (range pFresh) = W.map fst`.
    rw [hpFresh]; exact hgvfst_span

/-! ## §5.5 Step 2 — the `P`-side `Δ₀/Δ₁` basis change of the core `p`-index and
the `Δ₀`-codomain restriction of the A₇ graph map

The domain theorem `NormalForm.BlockCount.exists_A7GraphMap_Z7Domain` (above) gives the
A₇ graph map

  `fZ : ↥Z₇ →ₗ[F2] (corePIndex →₀ F2)`

with codomain the full named core `p`-index
`NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A` (the σ(p) carrier).

This section performs the §5.4 Lemma 5.3 / §5.5 Step-2
matched basis change of the core `p` (and `q`) coordinates, then restricts
that codomain to the `Δ₀` part.  In §5.5 Step 2 the paper changes the matched basis
for `p_{Δ₀}` so that the surviving A₇ `σ(p)`-dependence is read off in the new
basis; the A₈ `p_{Δ₁}` strip then drops the `Δ₁` (`A₈`-pivot) coordinates.

The partition data is a `Module.Basis (Δ₀ ⊕ Δ₁) F2 (CoreP A)` — the changed matched
basis — whose `Δ₁` part is the `P`-fresh `A₈` coordinates of the
fourth-row `p/q`-block `NormalForm.BlockCount.corePQBlock` (the image of the
fourth-row coefficient submodule under the core `p,q` projection), not a bare type-level
reindexing `CorePIndex ≃ Δ₀ ⊕ Δ₁` of `Finsupp.single` coordinates. -/

/-- **§5.5 Step 2 — the core `p`-coordinate space.**  The `Finsupp` coordinate
space `CorePIndex →₀ F2` on the named core `p`-index, in which the `Δ₀/Δ₁`
matched basis change of §5.5 Step 2 takes place. -/
abbrev NormalForm.BlockCount.CoreP
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A →₀ F2

/-- **§5.5 Step 2 — the named core `q`-index.**  The `q`-mirror of `CorePIndex`:
the same mixed block `productFstRange (ThreeRowNormalForm.mixedComplement)` of the §5.2
interactive cores, viewed on the right (second-row) product axis (the
`Sum.inr ∘ Sum.inr ∘ Sum.inl` summand of `CoreVariableIndex`, the `zMixed`
coordinate).  It is definitionally the same index type as the core `p`-index, which is
the paper's matching `n = dim P = dim Q`. -/
abbrev NormalForm.BlockCount.CoreQIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  Module.Basis.ofVectorSpaceIndex F2
    (productFstRange
      (ThreeRowNormalForm.mixedComplement
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The inclusion of the named core `q`-index into the full core
`β = (v,p,u,q,w)` index (the `Sum.inr ∘ Sum.inr ∘ Sum.inl` summand embedding, the
right-axis view of the mixed block). -/
def NormalForm.BlockCount.coreQIndexIncl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCount.CoreQIndex A →
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A :=
  fun s => Sum.inr (Sum.inr (Sum.inl s))

theorem NormalForm.BlockCount.coreQIndexIncl_injective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Function.Injective (NormalForm.BlockCount.coreQIndexIncl A) := by
  intro a b hab
  simpa [NormalForm.BlockCount.coreQIndexIncl] using hab

/-- **§5.5 Step 2 — the core `q`-coordinate space.**  The `Finsupp` coordinate
space `CoreQIndex →₀ F2`. -/
abbrev NormalForm.BlockCount.CoreQ
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.BlockCount.CoreQIndex A →₀ F2

/-- **§5.5 Step 2 — the core `p`-coordinate readout** of a form-(18) coefficient
vector: keep the `CoreVariableIndex` block, then keep only the `p` (the mixed
block `productFstRange (ThreeRowNormalForm.mixedComplement)` viewed on the left axis)
coordinates. -/
def NormalForm.BlockCount.corePProj
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (Finsupp.lcomapDomain
      (M := F2)
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
      (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U)

/-- **§5.5 Step 2 — the core `q`-coordinate readout** of a form-(18) coefficient
vector: keep the `CoreVariableIndex` block, then keep only the `q` (the mixed
block `productFstRange (ThreeRowNormalForm.mixedComplement)` viewed on the right axis)
coordinates. -/
def NormalForm.BlockCount.coreQProj
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      NormalForm.BlockCount.CoreQ A :=
  (Finsupp.lcomapDomain
      (M := F2)
      (NormalForm.BlockCount.coreQIndexIncl A)
      (NormalForm.BlockCount.coreQIndexIncl_injective A)).comp
    (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U)

/-- The fourth-row coefficient vectors left after removing the seven A.2
`A₁,...,A₇` blocks.  This is the kernel-completion summand in the generated
fourth-row pullback basis. -/
def NormalForm.BlockCount.fourthA2Kernel
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2
      (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
  LinearMap.ker (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)

/-- The simultaneous core `p,q` readout on the fourth-row coefficient
submodule. -/
def NormalForm.BlockCount.corePQProjOnFourth
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A :=
  ((NormalForm.BlockCount.corePProj A U).prod (NormalForm.BlockCount.coreQProj A U)).comp
    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis).subtype

/--
**§5.5 Step 2 — the post-A.2 fourth-row `p/q` block.**

Paper §5.4 first removes the seven A.2 blocks `A₁,...,A₇`; only the remaining
kernel-completion rows are decomposed into the `A₈,...,A₁₁` mixed `p/q` pivots.
Accordingly this block is the core `(p,q)` image of
`NormalForm.BlockCount.fourthA2Kernel`, not the image of the entire fourth-row
coefficient submodule.  Using the entire submodule would count the core
corrections attached to `A₁,...,A₇` a second time and does not support the paper's
fourth-row rank bound. -/
def NormalForm.BlockCount.corePQBlock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Submodule F2 (NormalForm.BlockCount.CoreP A × NormalForm.BlockCount.CoreQ A) :=
  (NormalForm.BlockCount.fourthA2Kernel A hPairDis).map
    (NormalForm.BlockCount.corePQProjOnFourth A hPairDis)

/--
**A linear map factors through another whenever its kernel is contained in the other's
kernel.**  If `ker f ≤ ker g` then `g` is determined by `f` on `f`'s range, and (over a
field, so every submodule splits) that partial factoring map extends to all of `P`.  This is
general linear algebra; it is the "factor through" half of the `q`-is-a-copy-of-`p` pivot
map below, whose geometric content is the kernel-inclusion hypothesis. -/
theorem NormalForm.BlockCount.exists_linearMap_factor_of_ker_le
    {K : Type*} [Field K] {S P Q : Type*}
    [AddCommGroup S] [Module K S] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q]
    (f : S →ₗ[K] P) (g : S →ₗ[K] Q) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ σ : P →ₗ[K] Q, ∀ v : S, g v = σ (f v) := by
  classical
  set g' : (S ⧸ LinearMap.ker f) →ₗ[K] Q := Submodule.liftQ (LinearMap.ker f) g h with hg'def
  set e := f.quotKerEquivRange with hedef
  set σ0 : ↥f.range →ₗ[K] Q := g'.comp e.symm.toLinearMap with hσ0def
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend σ0
  refine ⟨σ, fun v => ?_⟩
  have hmem : f v ∈ f.range := LinearMap.mem_range_self f v
  have h1 : σ (f.range.subtype ⟨f v, hmem⟩) = σ0 ⟨f v, hmem⟩ := by
    rw [← LinearMap.comp_apply, hσ]
  have h2 : (f.range.subtype ⟨f v, hmem⟩ : P) = f v := rfl
  rw [h2] at h1
  have h3 : e (Submodule.Quotient.mk v) = (⟨f v, hmem⟩ : f.range) := by
    ext
    rw [hedef]
    simp [LinearMap.quotKerEquivRange_apply_mk]
  have h4 : e.symm (⟨f v, hmem⟩ : f.range) = Submodule.Quotient.mk v := by
    rw [← h3, e.symm_apply_apply]
  rw [h1, hσ0def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [h4, hg'def, Submodule.liftQ_apply]

/-- **§5.5 Step 2 — the core `p`-readout restricted to the fourth-row coefficient
submodule**, as a single named linear map `↥S →ₗ[F2] CoreP A`.  Naming this
composite (rather than writing the `.comp (Submodule.subtype _)` expression
at each use site) makes the kernel-inclusion lemma and the `σ`-existence theorem refer to the
same elaborated term, so applying one to the other is a syntactic match
instead of an expensive `isDefEq` unfolding of the nested submodule chain. -/
def NormalForm.BlockCount.corePProjOnFourth
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreP A :=
  (NormalForm.BlockCount.corePProj A U).comp
    (Submodule.subtype (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))

/-- **§5.5 Step 2 — the core `q`-readout restricted to the fourth-row coefficient
submodule**, the `q`-mirror of `NormalForm.BlockCount.corePProjOnFourth`. -/
def NormalForm.BlockCount.coreQProjOnFourth
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis →ₗ[F2]
      NormalForm.BlockCount.CoreQ A :=
  (NormalForm.BlockCount.coreQProj A U).comp
    (Submodule.subtype (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis))

@[simp] theorem NormalForm.BlockCount.corePProjOnFourth_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (v : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    NormalForm.BlockCount.corePProjOnFourth A hPairDis v =
      NormalForm.BlockCount.corePProj A U (v : _ →₀ F2) := rfl

@[simp] theorem NormalForm.BlockCount.coreQProjOnFourth_apply
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (v : NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :
    NormalForm.BlockCount.coreQProjOnFourth A hPairDis v =
      NormalForm.BlockCount.coreQProj A U (v : _ →₀ F2) := rfl


/--
**§5.5 Step 2 — the `P`-side `Δ₀/rest` basis change.**

Bundles the §5.5 Step-2 changed basis of the core `p`-coordinates (the `P`-side
only; the matched `q`-coordinate basis belongs to the eq. (29)
ambient coordinatization, where it comes from the same construction as `pBasis`).

* `pBasis : Module.Basis (Δ₀ ⊕ Δ₁) F2 (CoreP A)` is a basis of the
  coordinate space — the changed basis of §5.5 Step 2, not a type-level
  reindexing of the standard `Finsupp.single` coordinates.

The second summand is only the complement of `Δ₀`.  The general
Appendix A.3 partition constructor refines it into the
`Δ₁/Δtail/Ω₁/Ω₂` partition; this structure imposes no condition on it. -/
structure NormalForm.BlockCount.PDelta0BasisChange
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) where
  /-- The "free" `Δ₀` sub-index — the matched-basis `p` coordinates with no
  `A₈`/`Δ₁` fresh pivot, carrying the surviving `σ(p_{Δ₀})`. -/
  delta0 : Type
  /-- The complement of `Δ₀`; the general A.3 partition identifies its
  four fine blocks. -/
  delta1 : Type
  [fintype_delta0 : Fintype delta0]
  [fintype_delta1 : Fintype delta1]
  /-- The §5.5 *changed* matched basis of the core `p`-coordinate space.  The
  second summand is the complete non-`Δ₀` block; no P-bias or graph condition is
  imposed on it. -/
  pBasis : Module.Basis (delta0 ⊕ delta1) F2 (NormalForm.BlockCount.CoreP A)

attribute [instance] NormalForm.BlockCount.PDelta0BasisChange.fintype_delta0
attribute [instance] NormalForm.BlockCount.PDelta0BasisChange.fintype_delta1

/--
**§5.5 Step 2 — the `Δ₀` projection via the changed matched basis.**  Express a
core `p`-vector in the §5.5 changed matched basis `pBasis`, then keep only the
`Δ₀` coordinates (drop the complementary fine-partition coordinates).  This is
the paper's `p_{Δ₀}` projection in the changed basis, not a coordinate
`lcomapDomain` along an inclusion into the standard `CorePIndex`. -/
def NormalForm.BlockCount.pDelta0Proj
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis) :
    NormalForm.BlockCount.CoreP A →ₗ[F2] (D.delta0 →₀ F2) :=
  (Finsupp.lcomapDomain (fun s : D.delta0 => (Sum.inl s : D.delta0 ⊕ D.delta1))
      (fun _ _ h => Sum.inl.inj h)).comp D.pBasis.repr.toLinearMap

-- `maxHeartbeats` is raised because destructuring the large nested existential of
-- `exists_A7GraphMap_Z7Domain` with `obtain` times out at `whnf` under the default limit.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
**§5.5 Step 2 — the `Δ₀`-codomain A₇ graph map.**

Given the §5.5 changed matched basis `D` of the core `p`/`q`-index
(`NormalForm.BlockCount.PDelta0BasisChange`, attached to the fourth-row
block `NormalForm.BlockCount.corePQBlock`), restricts the A₇ graph map
`fZ : ↥Z₇ →ₗ (corePIndex →₀ F2)` of `NormalForm.BlockCount.exists_A7GraphMap_Z7Domain`
to the `Δ₀` part of the changed basis, producing

  `fZ' := D.pDelta0Proj.comp fZ : ↥Z₇ →ₗ[F2] (Δ₀ →₀ F2)`.

The σ-tie is preserved: `fZ'` on each A₇ basis vector is the `Δ₀`-projection (in
the changed matched basis) of the discarded-core `σ(p)` form of the
pre-A.2 representative.  Feeding `fZ'` to
`FinePartition.PQ.a7GraphRankSplit` gives the simultaneous A₇ rank split
(`Ψ₇ = Ψ₇a ⊕ Ψ₇b`, `Δ₀ = Δ₀' ⊕ Δ₀''`, `psi7a = d0Left = finrank(range fZ')`).

This theorem only projects `fZ`'s codomain onto `Δ₀` in the changed basis.  The
paper's A₈ strip also asserts that the discarded `Δ₁` component
is absorbed (re-absorption of `v,q,w` into `z_k` after adding `A₈`
rows, §5.5 Step 2); that row-operation statement is proved separately in
`FinePartition.A8Absorption`
(`FinePartition.A8.deltaOneProjection_absorb`,
`FinePartition.A8.a2Projection_absorb`). -/
theorem NormalForm.BlockCount.exists_A7GraphMap_pDelta0Codomain
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis) :
    ∃ (lift :
        FourCorrelation.Lemma52.SevenBlockIndex
            (Fin n₁) (Fin n₂) (Fin n₃) (Fin n₄) (Fin n₅) (Fin n₆) (Fin n₇) →
          NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis)
        (fZ' :
          ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan) →ₗ[F2] (D.delta0 →₀ F2)),
      -- (σ-tie) `fZ'` on the A₇ basis vector is the `Δ₀`-projection
      -- (in the changed matched basis) of the discarded-core σ(p)-form of
      -- the pre-A.2 representative.
      ∀ k : Fin n₇,
        fZ' ⟨NormalForm.BlockCount.a7Z7RangeVec A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
              z₅ y₆ z₇ hspan k,
            Submodule.subset_span ⟨k, rfl⟩⟩ =
          (NormalForm.BlockCount.pDelta0Proj D).comp
            ((Finsupp.lcomapDomain
                (M := F2)
                (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl A)
                (NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl_injective A)).comp
              (NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U))
            ((lift (Sum.inr (Sum.inr k)) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
                F2)) := by
  classical
  -- Take the A₇ graph map `fZ` from the domain theorem, then post-compose
  -- with the Δ₀ projection in the changed matched basis.  The σ-tie composes:
  -- `fZ'` reads the Δ₀-part of the σ(p) form.
  obtain ⟨lift, fZ, _hsec, hσ⟩ :=
    NormalForm.BlockCount.exists_A7GraphMap_Z7Domain A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄
      σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ
  refine ⟨lift, (NormalForm.BlockCount.pDelta0Proj D).comp fZ, ?_⟩
  intro k
  simp only [LinearMap.comp_apply, hσ k]

-- `maxHeartbeats` is raised because destructuring the large nested existential of
-- `exists_A7GraphMap_pDelta0Codomain` with `obtain` times out at `whnf` under the default limit.
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
**§5.5 Step 2 — the A₇ graph-rank simultaneous split of the `Δ₀`-codomain map.**

Feeds the `Δ₀`-codomain A₇ graph map `fZ'` of
`NormalForm.BlockCount.exists_A7GraphMap_pDelta0Codomain` to the rank-nullity tool
`FinePartition.PQ.a7GraphRankSplit`, producing the simultaneous A₇ split with
the one shared invariant `psi7a = d0Left = finrank(range fZ')`:

* the domain split `Ψ₇ = Ψ₇a ⊕ Ψ₇b` (`A7GraphRankSplit.domainSplit`), and
* the codomain split `Δ₀ = Δ₀' ⊕ Δ₀''` (`A7GraphRankSplit.codomainSplit`),

both built from `finrank (range fZ')`.  This realises the paper's §5.5
identity `|Δ₀'| = |Ψ₇a|`. -/
theorem NormalForm.BlockCount.exists_A7GraphMap_pDelta0RankSplit
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    {n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (a₁ : Fin n₁ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₁ : Fin n₁ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₂ : Fin n₂ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (y₂ : Fin n₂ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (a₃ : Fin n₃ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (z₃ : Fin n₃ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (a₄ : Fin n₄ → (Module.Basis.ofVectorSpaceIndex F2 U →₀ F2))
    (σ₄ : Fin n₄ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (y₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₅ : Fin n₅ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (y₆ : Fin n₆ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
    (z₇ : Fin n₇ → (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
    (hspan :
      Submodule.span F2
          (Set.range
            (AppendixA2.sevenBlockFamily a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅ y₆
              z₇)) =
        NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)
    (hA : LinearIndependent F2 (AppendixA2.aFamily a₁ a₂ a₃ a₄))
    (hY : LinearIndependent F2 (AppendixA2.yFamily y₁ y₂ y₅ y₆))
    (hZ : LinearIndependent F2 (AppendixA2.zFamily z₁ z₃ z₅ z₇))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis) :
    letI : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
      Submodule.addCommGroup _
    ∃ (fZ' :
        ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅
            z₅ y₆ z₇ hspan) →ₗ[F2] (D.delta0 →₀ F2)),
      Nonempty (FinePartition.PQ.A7GraphRankSplit (K := F2) fZ') := by
  classical
  let : AddCommGroup
      ↥(LinearMap.range
        (NormalForm.Assembly.generatedFactorFourthA2ProjectionMap A hPairDis)) :=
    Submodule.addCommGroup _
  obtain ⟨_lift, fZ', _hσ⟩ :=
    NormalForm.BlockCount.exists_A7GraphMap_pDelta0Codomain A hPairDis a₁ y₁ z₁ a₂ y₂ a₃
      z₃ a₄ σ₄ y₅ z₅ y₆ z₇ hspan hA hY hZ D
  -- `Z₇` is the span of a `Fin n₇`-indexed family, hence finite-dimensional;
  -- the codomain `Δ₀ →₀ F2` is finite-dimensional since `Δ₀` is a `Fintype`.
  have : FiniteDimensional F2
      ↥(NormalForm.BlockCount.a7Z7InRange A hPairDis a₁ y₁ z₁ a₂ y₂ a₃ z₃ a₄ σ₄ y₅ z₅
          y₆ z₇ hspan) :=
    FiniteDimensional.span_of_finite F2 (Set.finite_range _)
  exact ⟨fZ', ⟨FinePartition.PQ.a7GraphRankSplit (K := F2) fZ'⟩⟩

/--
**§5.5 Step 2 — existence of a `P`-side `Δ₀/rest` basis split.**

Produces a `NormalForm.BlockCount.PDelta0BasisChange` from the fourth-row block
`W = NormalForm.BlockCount.corePQBlock`.  The `P`-fresh `A₈` family `Δ₁` and the
basis `pBasis` of `CoreP A` are built from the A.3 graph-lift family of `W`
(`FinePartition.exists_graphPureQBasis`) extended to a basis via `Basis.sumExtend`
(`NormalForm.BlockCount.exists_pFreshBasisChange`): the `Δ₁ = P`-fresh coordinates are
linearly independent, span `W.map fst`, and complete to a basis of `CoreP A`.

This gives the `P`-side basis change needed to define the A₇ map
`fZ' : ↥Z₇ →ₗ (Δ₀ →₀ F2)` and its rank split.  It does not give the matched
`p/q` coordinate assignment for eq. (29): the matched `q`-coordinate basis (so that `W`
displays `p_i + σ(q)`, §5.5 Step 2) is part of the eq. (29) ambient coordinatization.

The paper-level construction uses the stronger general A.3 partition constructor
in `FinePartition.Wiring`; this split serves statements that need only a basis
decomposition. -/
theorem NormalForm.BlockCount.exists_pDelta0BasisChange
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U) :
    Nonempty (NormalForm.BlockCount.PDelta0BasisChange A hPairDis) := by
  classical
  -- The fourth-row block `W`: the core `(p,q)` image of the kernel of the A.2 projection.
  let W := NormalForm.BlockCount.corePQBlock A hPairDis
  -- The core `p`-coordinate space is finite-dimensional (`ι →₀ F2`, `ι` finite).
  have : FiniteDimensional F2 (NormalForm.BlockCount.CoreP A) :=
    Module.Finite.of_basis
      (Finsupp.basisSingleOne
        (R := F2) (ι := NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A))
  -- The §5.5 Step-2 `P`-side `Δ₀/Δ₁` basis change of `W`: `pBasis` whose `Δ₁` part is
  -- the `P`-fresh `A₈` coordinates of `W` (the matched `q`-basis belongs to the
  -- eq. (29) ambient coordinatization).
  obtain ⟨delta0, delta1, fd0, fd1, pBasis, _, _, _, _⟩ :=
    NormalForm.BlockCount.exists_pFreshBasisChange (K := F2) W
  exact ⟨{
    delta0 := delta0
    delta1 := delta1
    fintype_delta0 := fd0
    fintype_delta1 := fd1
    pBasis := pBasis }⟩

/-- The two-step §5.3 quotient ambient used throughout the §5.5 block count. -/
abbrev NormalForm.BlockCount.FirstThreeQuotientAmbient
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  ((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
      NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
    NormalForm.Assembly.generatedFactorFirstThreeIntersection A

/-- The §5.5 index of the form-(18) `a` variables: the basis index of the chosen complement `U`. -/
abbrev NormalForm.BlockCount.AIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)) : Type :=
  Module.Basis.ofVectorSpaceIndex F2 U

/-- The §5.5 `Y`-tail coordinate index. -/
abbrev NormalForm.BlockCount.YIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A

/-- The §5.5 `Z`-tail coordinate index. -/
abbrev NormalForm.BlockCount.ZIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : Type :=
  NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A

end

end Grassmann.Pseudorandom
