import Grassmann.Pseudorandom.Basis26.Indices
import Grassmann.Pseudorandom.Basis26.FourthRow.Choice
import Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedIndices
import Grassmann.Pseudorandom.Basis26.SelectedCorrection
import Grassmann.Pseudorandom.Basis26.Routing.Source
import Grassmann.Pseudorandom.Basis26.StaticLive
import Grassmann.Pseudorandom.Basis26.Slot.M23Predicate
import Grassmann.Pseudorandom.FinePartition.A11.AmbientShear
import Grassmann.Pseudorandom.NormalForm.Step1PAmbientBasis

/-!
# Basis-coordinate normal form

The record `Basis26.NormalForm` puts the four matrices `M₁, …, M₄` of Theorem 2.15 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006), into the coordinates of basis (26), the display of `M₁x, …, M₄x` at the start of §7
produced by the normal-form steps of §§5.1–5.5. It consists of a carried Section 5 positive
normal form (with the §5.5 block sizes `HN.carriers`), a basis of the four-rowspace ambient
indexed by the named variables `v, p, q, u, w, y, z, a` of form (18) (§5.2), the
block-respecting ambient renaming `blockSplitEquiv` of these names into the §7 split of the
coordinates into *static* ones (held fixed) and *live* ones (the `K_s` variables, on which the
factors `λ_s` are Fourier-expanded), its routing facts, and the eq. (26) row displays of `M₁`
and `M₄` used in Lemmas 7.2 and 7.3. The file also defines the physical pure-left vectors (the
vectors of the final `Γ`/`Γ̄` basis of the `u` coordinates after §5.5 Step 3, embedded in the
ambient space) and their readouts, and the carrier-level row-4 `Qt` readout that the fields
refer to; for `M₄`, `Qt` is the block of static coordinates `r(4)∖r(2)`, `Δ_[2:m]`, `Ω₁`, `Ω₂`,
`Γ`, `Ψ₇b` averaged in the bound on `Term₂` (the `t`-block of Lemma 3.20).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- A final Gamma/GammaBar basis vector, embedded in an arbitrary
form-(18) ambient basis.  This is the basis-parametric core of the physical
pure-left vectors installed in the first row. -/
noncomputable def Basis26.physicalPureLeftVector
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (basis :
      Module.Basis
        ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
        F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
    (H : Basis26.FinePartition A hPairDis)
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
  basis.repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis A H index)))

/-- Read the final Gamma/GammaBar coordinates of the physical pure-left part
relative to an arbitrary form-(18) ambient basis. -/
noncomputable def Basis26.physicalPureLeftReadout
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (basis :
      Module.Basis
        ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
        F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
    (H : Basis26.FinePartition A hPairDis) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      ((Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
          Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2 _).toLinearMap.comp
    ((FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
        A H).toLinearMap.comp
      ((FinePartition.FourthRowRank.pureLeftProj A U).comp
        ((Finsupp.lcomapDomain (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective).comp
            basis.repr.toLinearMap)))

/-! ### The Step-1 `p`-pivot normalised pure-left readout

Section 5.5 Step 1 of the paper substitutes `p_i ↦ p_i + σ_i(u)` in the ambient form-(18)
basis.  The **absolute** pure-left readout must be taken in that substituted
basis, otherwise it disagrees with the basis-(26) chart, which carries the
same substitution as its innermost factor
(`FinePartition.SevenBlockData.fullBasis26CoordinateEquiv`).  The two laws
below make the two readings consistent: the readout picks up exactly the Step-1
absorption term, while the installed physical pure-left rows do not move at
all. -/

/-- **The corrected absolute pure-left readout.**  Reading through the Step-1
`p`-pivot normalised ambient basis differs from the raw reading by the numeric
image of the Step-1 absorption of the core-`p` content. -/
theorem Basis26.physicalPureLeftReadout_step1PAmbientBasis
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
    (H : Basis26.FinePartition A hPairDis)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    Basis26.physicalPureLeftReadout
        (NormalForm.step1PAmbientBasis A hnormal hUsup H) H x =
      Basis26.physicalPureLeftReadout
          (NormalForm.ambientBasis A hnormal hPairDis hUsup) H x +
        (Finsupp.linearEquivFunOnFinite F2 F2 _)
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
            A H
            (FinePartition.Step1.step1PCorrection A H
              (NormalForm.BlockCount.corePProj A U
                ((Finsupp.lcomapDomain (R := F2) (M := F2)
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Function.Embedding.inl.trans Function.Embedding.inl).injective)
                  ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                    x))))) := by
  unfold Basis26.physicalPureLeftReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [NormalForm.step1PAmbientBasis_repr,
    NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv,
    FinePartition.Step1.pureLeftProj_step1AmbientShear, map_add, map_add]

/-- **The installed physical pure-left rows do not move.**  The Step-1
`p`-pivot shear fixes every pure-left axis vector, so the sheared and unsheared
ambient bases produce the same physical `Gamma`/`GammaBar` rows. -/
theorem Basis26.physicalPureLeftVector_step1PAmbientBasis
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
    (H : Basis26.FinePartition A hPairDis)
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    Basis26.physicalPureLeftVector
        (NormalForm.step1PAmbientBasis A hnormal hUsup H) H index =
      Basis26.physicalPureLeftVector
        (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index := by
  unfold Basis26.physicalPureLeftVector
  change ((NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.trans
      (NormalForm.step1FullAmbientCoefficientEquiv A H)).symm _ = _
  rw [LinearEquiv.symm_trans_apply]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  exact (NormalForm.step1FullAmbientCoefficientEquiv_pureLeftAxis A H _).symm

/-- The Step-1 normalised basis reads an installed physical pure-left row
exactly as the raw pullback basis does: the shear fixes the embedded pure-left
axis vectors. -/
theorem Basis26.step1PAmbientBasis_repr_physicalPureLeftVector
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
    (H : Basis26.FinePartition A hPairDis)
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount A H) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    (NormalForm.step1PAmbientBasis A hnormal hUsup H).repr
        (Basis26.physicalPureLeftVector
          (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index) =
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
        (Basis26.physicalPureLeftVector
          (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index) := by
  have hraw :
      (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
          (Basis26.physicalPureLeftVector
            (NormalForm.ambientBasis A hnormal hPairDis hUsup) H index) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
            (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
              A H index)) :=
    LinearEquiv.apply_symm_apply _ _
  rw [NormalForm.step1PAmbientBasis_repr, hraw,
    NormalForm.step1FullAmbientCoefficientEquiv_pureLeftAxis]

/-! ### Carrier-level restatement of the row-4 static `Qt` readout

`Basis26.RoutingData.fourthSelectedReadout`
(in `Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedFamily`) is the row-4 static readout `theta`
used by `exists_fullRowRankMap_liveProjection_eq_comp_withStatic`.  It is a projection of a
`Basis26.RoutingData` record, and `Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedFamily` sits
above this file in the import order, so it cannot be named in a field of
`Basis26.NormalForm`.

The two definitions below are the same readout written at arbitrary numeric
counts, together with the equations pinning those counts to the canonical
source `Basis26.source A hPairDis`.  Everything the routing record contributes
to `fourthSelectedReadout` is (a) its numeric block counts and (b) the
`Basis26.CountsMatch` proofs aligning them with the canonical source — and
`Basis26.CountsMatch` is `Prop`-valued, hence proof-irrelevant.  So the readout
is a function of the counts alone, and instantiating these definitions at
`data.n0, data.n1, …` reproduces `data.fourthSelectedReadout` on the nose
(`Basis26.RoutingData.fourthSelectedReadout_eq_carrier`, proved by `rfl` in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.CarrierReadout`).

That is what lets a `Basis26.NormalForm` field state the row-4 `Qt` display at
`HN.carriers` counts: `NormalForm.Blocks.rRows` is an `abbrev` for
`n0 + n1 + n2 + n3`, exactly the shape `Basis26.CountsMatch.rRows_eq` supplies,
so the reconciliation between the two count levels is definitional. -/

/-- **Carrier-level row-4 static `Qt` selected index.**

The basis-(26) atom selected by one atomic row-4 `Qt` role (`r24, Δ_[2:m], Ω₁,
Ω₂, Ψ₇b`), written at arbitrary counts pinned to the canonical source.

`Basis26.RoutingData.fourthGenuineSelectedIndex` is this function at the
routing record's own counts. -/
def Basis26.fourthQtCarrierSelectedIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    {n0 n1 n2 n3 deltaTail omega1 omega2 psi7b : ℕ}
    (hrRows : n0 + n1 + n2 + n3 =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hdeltaTail : deltaTail = (Basis26.source A hPairDis).deltaTailCount)
    (homega1 : omega1 = (Basis26.source A hPairDis).omega1Count)
    (homega2 : omega2 = (Basis26.source A hPairDis).omega2Count)
    (hpsi7b : psi7b = (Basis26.source A hPairDis).a7KernelCount)
    (q : FourthInputQtStaticIndex n1 deltaTail omega1 omega2 psi7b) :
    (Basis26.source A hPairDis).simultaneousSplitIndex A :=
  Sum.inl
    (Basis26.fourthSelectedPrivateStaticIndex (n0 := n0) (n2 := n2) (n3 := n3)
      hrRows hdeltaTail homega1 homega2 hpsi7b q)

/-- **Carrier-level row-4 static `Qt` readout `theta`.**

Literal basis-(26) coordinates on the five atomic `t`-block slots, and the
final pure-left `Γ` readout on `Γ` — the row-4 static readout used by
`exists_fullRowRankMap_liveProjection_eq_comp_withStatic`, written at arbitrary counts pinned to the
canonical source.

The `Γ` branch is phrased through `Basis26.physicalPureLeftReadout` at
`NormalForm.ambientBasis`, which is the definitional unfolding of
`Basis26.finalPureLeftAmbientReadout` used by the routing-level readout. -/
noncomputable def Basis26.fourthQtCarrierReadout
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
    {n0 n1 n2 n3 deltaTail omega1 omega2 psi7b gamma : ℕ}
    (hrRows : n0 + n1 + n2 + n3 =
      Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (hdeltaTail : deltaTail = (Basis26.source A hPairDis).deltaTailCount)
    (homega1 : omega1 = (Basis26.source A hPairDis).omega1Count)
    (homega2 : omega2 = (Basis26.source A hPairDis).omega2Count)
    (hpsi7b : psi7b = (Basis26.source A hPairDis).a7KernelCount)
    (hgamma : gamma =
      FinePartition.A11.FinalPureLeftBasis.finalGammaCount A
        (Basis26.source A hPairDis).finePartition) :
    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) →ₗ[F2]
      ((FourthInputQtStaticIndex n1 deltaTail omega1 omega2 psi7b ⊕
        Fin gamma) → F2) :=
  LinearMap.pi fun selected =>
    match selected with
    | Sum.inl q =>
        (Finsupp.lapply
            (Basis26.fourthQtCarrierSelectedIndex (n0 := n0) (n2 := n2) (n3 := n3)
              hrRows hdeltaTail homega1 homega2 hpsi7b q)).comp
          ((Basis26.source A hPairDis).basis26StaticLiveOriginalAmbientBasis
            A hnormal hUsup).repr.toLinearMap
    | Sum.inr g =>
        (LinearMap.proj (Sum.inl (Fin.cast hgamma g))).comp
          (Basis26.physicalPureLeftReadout
            (NormalForm.step1PAmbientBasis A hnormal hUsup
              (Basis26.source A hPairDis).finePartition)
            (Basis26.source A hPairDis).finePartition)

/-- **Carrier-level offset of a row-4 `Qt` static role inside the `t`-window**,
in the paper's window order `r24, Δ_[2:m], Ω₁, Ω₂, Γ, Ψ₇b`.

`Γ` is the outer `Sum.inr` summand of the six-slot carrier but sits fifth in the
window, so this function is where the two orders are reconciled.

This is the carrier-level twin of `termTwoFourthRowQtWindowOffset`
(in `Grassmann.Pseudorandom.Basis26.FourthRowQt.Choice`), which cannot be named here: that
module imports this one.  The two agree — see `Basis26.fourthQtCarrierWindowOffset_eq` in
`Grassmann.Pseudorandom.Basis26.FourthRowQt.CarrierReadout`, which is where the row-4 `Qt`
position law is transported. -/
def Basis26.fourthQtCarrierWindowOffset
    {r24 deltaTail omega1 omega2 gamma psi7b : ℕ} :
    FourthInputQtStaticIndex r24 deltaTail omega1 omega2 psi7b ⊕ Fin gamma → ℕ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) => j.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) => r24 + j.val
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) => r24 + deltaTail + j.val
  | Sum.inl (Sum.inl (Sum.inr j)) => r24 + deltaTail + omega1 + j.val
  | Sum.inl (Sum.inr j) =>
      r24 + deltaTail + omega1 + omega2 + gamma + j.val
  | Sum.inr j => r24 + deltaTail + omega1 + omega2 + j.val

/--
A carried Section 5 positive-normal form bundled with a
`Module.Basis` of the four-rowspace ambient indexed by the eq. (26) named variables.

Unlike `NormalForm.Carried` (which forgets the
pullback-data `U`/`hPairDis`/`hUsup` and so cannot reach
`NormalForm.ambientBasis`), this
record retains those hypotheses and the basis itself.  The `form18Basis` field
is a basis whose index `(FullVariableIndex A U ⊕ …) ⊕ …` is the eq. (26)
named-variable index, not a `Pi.basisFun`/`indexEquiv`/`equivOfCardEq` cardinality
surrogate; `Basis26.exists_normalForm` installs `migratedForm18Basis` (basis (26)
on these names).  Its `repr` is the change of basis through which the §7
dictionary reads `C_s`.
-/
structure Basis26.NormalForm {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) where
  /-- The carried positive-normal form (block carriers + assembled normal form). -/
  HN : NormalForm.Carried A
  /-- The complement `U` of the form-(18) core in the quotient row space of `M₃`, supplied by
  the pullback data; it spans the `a` variables of form (18). -/
  U : Submodule F2
    (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
  /-- Pair-disjointness of the first-two triple-quotient rowspaces with `U`. -/
  hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U
  /-- The form-(18) core spans, together with `U`, the third triple quotient. -/
  hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2
  /-- The §5.1 normality hypothesis, retained so basis-(26) statements can be
  *fields* of this record rather than `∀ hnormal, …` obligations.  It is a
  hypothesis of the construction theorem `Basis26.exists_normalForm`, so storing it
  adds no content; it only makes
  `Basis26.Source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup` (and
  every basis-(26) atom statement) expressible from `data` alone. -/
  hnormal :
    ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s
  /-- A basis of the four-rowspace ambient, indexed by the eq. (26) named-variable
  index (`Basis26.exists_normalForm` installs `migratedForm18Basis`). -/
  form18Basis :
    Module.Basis
      ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
      F2 (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
  /-- The block-respecting ambient renaming identifying the eq. (26)
  named-variable index of `form18Basis` with the Section 7 ambient coordinate
  carrier `HN.ambientIndex`.  It is
  `blockRenaming.trans cleanKAmbientSplitEquivAmbient` at the carrier's pinned
  counts, taken from `Basis26.routingData`.  Unlike
  `HN.carriers.ambientIndexEquiv` (which factors through the
  `Classical.choice` cardinality permutation `OriginalAmbientCoordEquiv`), this
  equivalence respects the eq. (26) named blocks, so `form18Basis.repr` coordinates
  land on their `Kⱼ` ambient slots. -/
  namedAmbientEquiv :
    (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      HN.ambientIndex)
  /-- The block-respecting factor `blockRenaming` of `namedAmbientEquiv`.  It records
  each coordinate's static/live class (which injection of the
  `CleanKAmbientStaticIndex ⊕ CleanKVariableIndex` `Sum` it sits in).
  `namedAmbientEquiv` factors through it via the cardinality surrogate
  `cleanKAmbientSplitEquivAmbient`, which does not respect the block structure, so the
  static/live case split of `ambientFrequency` needs this factor. -/
  blockSplitEquiv :
    (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) ≃
      CleanKAmbientSplitIndex HN.carriers.g HN.carriers.rRows HN.carriers.v
        HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
        HN.carriers.gamma HN.carriers.gammaBar HN.carriers.w HN.carriers.psi7b
        HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
        HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
        HN.carriers.d0Right HN.carriers.delta1)
  /-- `namedAmbientEquiv` factors through the block-respecting split carrier via
  the scalar cardinality surrogate. -/
  namedAmbientEquiv_eq :
    namedAmbientEquiv =
      blockSplitEquiv.trans
        (cleanKAmbientSplitEquivAmbient HN.carriers.g HN.carriers.rRows
          HN.carriers.v HN.carriers.d0Left HN.carriers.d0Right HN.carriers.delta1
          HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
          HN.carriers.gamma HN.carriers.gammaBar HN.carriers.w HN.carriers.sigma1
          HN.carriers.sigma2 HN.carriers.sigma3 HN.carriers.sigma4
          HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a HN.carriers.psi7b
          HN.carriers.hpsi)
  /-- The exact pure-left index split used by `blockSplitEquiv`, carried from
  `Basis26.RoutingData.pureLeftIndexEquiv`.  Retained together with
  `blockSplitEquiv_apply_pureLeft` so that later arguments can see that the carrier's
  `Γ ⊕ Γ̄` pair is a split of the single form-(18) `u` (pure-left) variable
  family. -/
  pureLeftIndexEquiv :
    NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A ≃
      Fin HN.carriers.gamma ⊕ Fin HN.carriers.gammaBar
  /-- **The pure-left routing of `blockSplitEquiv`** (carried from
  `Basis26.RoutingData.blockRenaming_apply_pureLeft`, ultimately
  `Eq29.FirstRowRouting.eq29AmbientRenaming_apply_pureLeft`): each raw pure-left
  `u` source lands on the `Γ` or `Γ̄` static slot selected by
  `pureLeftIndexEquiv`.  Since `u ∈ M₁` and `u ∈ M₃` but `u ∉ M₂`
  (`Grassmann.Pseudorandom.Basis26.PureLeftBlockClassification`), this is what shows that the whole
  `Γ ⊕ Γ̄` carrier pair sits wholly inside `M1Block` / `M3Block` — so the internal
  `Γ`/`Γ̄` rebalancing of `pureLeftIndexTransport` never crosses a block
  boundary. -/
  blockSplitEquiv_apply_pureLeft :
    ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      blockSplitEquiv
          (Sum.inl (Sum.inl
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
              A U pl))) =
        Sum.elim
          (fun gammaIndex =>
            Sum.inl (cleanKStaticGammaIndex HN.carriers.g HN.carriers.rRows
              HN.carriers.v HN.carriers.deltaTail HN.carriers.omega1
              HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
              HN.carriers.w HN.carriers.psi7b gammaIndex))
          (fun gammaBarIndex =>
            Sum.inl (cleanKStaticGammaBarIndex HN.carriers.g HN.carriers.rRows
              HN.carriers.v HN.carriers.deltaTail HN.carriers.omega1
              HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
              HN.carriers.w HN.carriers.psi7b gammaBarIndex))
          (pureLeftIndexEquiv pl)
  /-- Source injections for the `M₁` block-renaming routing bundle, carried through
  from the §5.5 routing data so the routing facts stay attached to
  `blockSplitEquiv`. -/
  sourceP0 : Fin HN.carriers.psi7a → Eq29.AmbientSourceIndex A U
  sourceP0pp : Fin HN.carriers.d0Right → Eq29.AmbientSourceIndex A U
  sourceP1 : Fin HN.carriers.delta1 → Eq29.AmbientSourceIndex A U
  sourceY1 : Fin HN.carriers.sigma1 → Eq29.AmbientSourceIndex A U
  sourceY2 : Fin HN.carriers.sigma2 → Eq29.AmbientSourceIndex A U
  sourceY5 : Fin HN.carriers.phi5 → Eq29.AmbientSourceIndex A U
  sourceY6 : Fin HN.carriers.phi6 → Eq29.AmbientSourceIndex A U
  /-- Each of the seven live `P`/`Y` sources is an `M₁` (first-row) form-(18)
  variable (`{v, p, u, y}`), carried from
  `Basis26.RoutingData.source*_isM1`.  This is the row-side source-is-`M₁`
  fact the §5.5 first-row projection reads (via `m1K1SourceCoord_mem_firstRowSpace`)
  to place each `K₁` source coordinate inside `M₁`'s rowspace. -/
  sourceP0_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0 i)
  sourceP0pp_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP0pp i)
  sourceP1_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceP1 i)
  sourceY1_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY1 i)
  sourceY2_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY2 i)
  sourceY5_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY5 i)
  sourceY6_isM1 : ∀ i, Eq29.sourceIsM1 A U (sourceY6 i)
  /-- The `M₁` block-renaming routing witness for `blockSplitEquiv` (carried from
  `Basis26.RoutingData.m1Routing`): each live `P`/`Y` source block routes
  to its designated live copy slot.  This is what the §5.5 live projection reads to
  learn which source variable each `blockSplitEquiv.symm (Sum.inr live)` coordinate
  is. -/
  m1Routing :
    FirstRowBlockRouting HN.carriers.g HN.carriers.rRows HN.carriers.v
      HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2 HN.carriers.gamma
      HN.carriers.gammaBar HN.carriers.w HN.carriers.psi7b HN.carriers.sigma1
      HN.carriers.sigma2 HN.carriers.sigma3 HN.carriers.sigma4 HN.carriers.phi5
      HN.carriers.phi6 HN.carriers.psi7a HN.carriers.d0Right HN.carriers.delta1
      blockSplitEquiv sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5
      sourceY6
  /-- The `M₁` live-coordinate support witness for `blockSplitEquiv` (carried from
  `Basis26.RoutingData.m1LiveSupport`): every live coordinate `Sum.inr live`
  whose `blockSplitEquiv`-preimage is an `M₁` source lands on one of the seven `K₁`
  target slots `eq29ClearedK1Target k`.  This is the row-side coordinate-support
  fact the §5.5 `M₁` live projection reads to conclude that `reprCoeffMapFun 0`'s live
  projection vanishes off the `K₁` image (converse of `m1Routing`). -/
  m1LiveSupport :
    ∀ (live :
        CleanKVariableIndex HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
          HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
          HN.carriers.d0Right HN.carriers.delta1),
      Eq29.sourceIsM1 A U (blockSplitEquiv.symm (Sum.inr live)) →
      ∃ k,
        eq29ClearedK1Target (sigma3 := HN.carriers.sigma3)
          (sigma4 := HN.carriers.sigma4) k = live
  /-- The `M₃` live-coordinate support witness for `blockSplitEquiv` (carried from
  `Basis26.RoutingData.m3LiveSupport`): every live coordinate
  `Sum.inr live` whose `blockSplitEquiv`-preimage is an `M₃` source lands in the
  residual-layer `M₃` live support (the live copies `a_{Σ₁}, …, a_{Σ₄}` and the `P/Q` copy
  slots). -/
  m3LiveSupport :
    ∀ (live :
        CleanKVariableIndex HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
          HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
          HN.carriers.d0Right HN.carriers.delta1),
      Eq29.sourceIsM3 A U (blockSplitEquiv.symm (Sum.inr live)) →
      Eq29.liveIsM3 HN.carriers.sigma1 HN.carriers.sigma2
        HN.carriers.sigma3 HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6
        HN.carriers.psi7a HN.carriers.d0Right HN.carriers.delta1 live
  /-- **`M₃` matched `P/Q` coefficient read-off for `blockSplitEquiv`.**
  The third-row coefficient map has equal form-(18) repr coordinates at
  the matched `P` and `Q` live copies in the three mixed K₃ blocks.  This is the
  rowspace-level content of the paper's `p+q` third-row display, carried from the
  construction together with the concrete block renaming. -/
  m3MatchedPQCopies :
    ∀ T : Fin i → F2,
      (∀ j : Fin HN.carriers.psi7a,
        form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P0Index
              (d0Right := HN.carriers.d0Right) (delta1 := HN.carriers.delta1) j)))) =
          form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q0Index
              (d0Right := HN.carriers.d0Right) (delta1 := HN.carriers.delta1) j))))) ∧
      (∀ j : Fin HN.carriers.d0Right,
        form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P0ppIndex
              (psi7a := HN.carriers.psi7a) (delta1 := HN.carriers.delta1) j)))) =
          form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q0ppIndex
              (psi7a := HN.carriers.psi7a) (delta1 := HN.carriers.delta1) j))))) ∧
      (∀ j : Fin HN.carriers.delta1,
        form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_P1Index
              (psi7a := HN.carriers.psi7a) (d0Right := HN.carriers.d0Right) j)))) =
          form18Basis.repr (HN.coeffMap 2 T)
            (blockSplitEquiv.symm (Sum.inr (Sum.inr (cleanKPQ_Q1Index
              (psi7a := HN.carriers.psi7a) (d0Right := HN.carriers.d0Right) j)))))
  /-- **`M₁` vanishes on the static Q copies used by equation (30).** -/
  m1StaticPrivateQCopiesZero :
    ∀ (T : Fin i → F2)
      (slot : CleanKStaticPrivatePQIndex HN.carriers.deltaTail
        HN.carriers.omega1 HN.carriers.omega2),
      form18Basis.repr (HN.coeffMap 0 T)
          (blockSplitEquiv.symm (Sum.inl
            (cleanKStaticPrivateQIndex HN.carriers.g HN.carriers.rRows
              HN.carriers.v HN.carriers.deltaTail HN.carriers.omega1
              HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
              HN.carriers.w HN.carriers.psi7b slot))) = 0
  /-- **`M₃` matched static `P/Q` coefficient read-off for equation (30).**
  The third-row coefficient map has equal form-(18) repr coordinates at
  the static `P/Q` copies of every `Δtail/Ω₁/Ω₂` private coordinate.  These are
  exactly the pairs on which `cleanKStaticPQShear` acts. -/
  m3MatchedStaticPQCopies :
    ∀ (T : Fin i → F2)
      (slot : CleanKStaticPrivatePQIndex HN.carriers.deltaTail
        HN.carriers.omega1 HN.carriers.omega2),
      form18Basis.repr (HN.coeffMap 2 T)
          (blockSplitEquiv.symm (Sum.inl
            (cleanKStaticPrivatePIndex HN.carriers.g HN.carriers.rRows
              HN.carriers.v HN.carriers.deltaTail HN.carriers.omega1
              HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
              HN.carriers.w HN.carriers.psi7b slot))) =
        form18Basis.repr (HN.coeffMap 2 T)
          (blockSplitEquiv.symm (Sum.inl
            (cleanKStaticPrivateQIndex HN.carriers.g HN.carriers.rRows
              HN.carriers.v HN.carriers.deltaTail HN.carriers.omega1
              HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
              HN.carriers.w HN.carriers.psi7b slot)))
  /-- The block-preserving `M₁` first-input row display at the carrier counts
  (carried from `Basis26.RoutingData.firstRowEquiv`).  The `r1`
  row-budget is `HN.carriers.rRows` (= `n0 + n1 + n2 + n3`).  This is the display
  the Term-1 Lemma 3.20 reduction reads to conclude `t + p + q ≤ i` via
  `termOneRankBlocks_le_firstInputRows`; it is the only row display covering `phi6`. -/
  firstRowEquiv :
    Fin i ≃
      FirstInputRowsIndex HN.carriers.g HN.carriers.rRows HN.carriers.v
        HN.carriers.d0Left HN.carriers.d0Right HN.carriers.delta1
        HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
        HN.carriers.gamma HN.carriers.gammaBar HN.carriers.sigma1
        HN.carriers.sigma2 HN.carriers.phi5 HN.carriers.phi6
  /-- **Every coordinate of the complete equation-(26) `M₁` first-row display
  pulls back through `blockSplitEquiv` to an `M₁` form-(18) source**
  (carried from `Basis26.RoutingData.firstRowSemanticTargetsAreM1`, which the
  §5.5 construction proves for the same concrete `blockRenaming`).

  `firstInputRowCleanKTarget` enumerates exactly the fifteen `M₁` clean-`K`
  slots — static `g, r, v, p_{Δtail}, p_{Ω₁}, p_{Ω₂}, u_Γ, u_Γ̄` and live
  `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` — so this is the
  positive block classification of `blockSplitEquiv` on the `M₁` block, used for the
  `M₁` index containment in `Grassmann.Pseudorandom.Basis26.Slot.M1Containment`.  `m1LiveSupport`
  and `m3LiveSupport` have the opposite sign, constraining slots off the block
  rather than slots on it.

  Stated at `d0Left := HN.carriers.psi7a`, i.e. with the `A₇` pivot identity
  `HN.carriers.hpsi` already applied, so no transport is needed to read it. -/
  firstRowSemanticTargetsAreM1 :
    ∀ row :
      FirstInputRowsIndex HN.carriers.g HN.carriers.rRows HN.carriers.v
        HN.carriers.psi7a HN.carriers.d0Right HN.carriers.delta1
        HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
        HN.carriers.gamma HN.carriers.gammaBar HN.carriers.sigma1
        HN.carriers.sigma2 HN.carriers.phi5 HN.carriers.phi6,
      Eq29.sourceIsM1 A U
        (blockSplitEquiv.symm
          (firstInputRowCleanKTarget HN.carriers.g HN.carriers.rRows
            HN.carriers.v HN.carriers.psi7a HN.carriers.d0Right
            HN.carriers.delta1 HN.carriers.deltaTail HN.carriers.omega1
            HN.carriers.omega2 HN.carriers.gamma HN.carriers.gammaBar
            HN.carriers.w HN.carriers.psi7b HN.carriers.sigma1
            HN.carriers.sigma2 HN.carriers.sigma3 HN.carriers.sigma4
            HN.carriers.phi5 HN.carriers.phi6 row))
  /-- **Every eq.-(26) `M₂` slot of the clean-`K` carrier pulls back through
  `blockSplitEquiv` to an `M₂` form-(18) source** (carried from
  `Basis26.RoutingData.m2SemanticSlotsAreM2`).

  The `M₂` sibling of `firstRowSemanticTargetsAreM1`, stated slot-wise rather
  than row-wise: the `M₁` row display is used only through `Set.range`, i.e. as an
  enumeration of the slot set, so for `M₂`/`M₃` the intrinsic predicate
  `cleanKSplitIsM2/M3` plays that role directly and no second/third-row display is
  needed.  It is the positive half of the `M₂` index containment. -/
  m2SemanticSlotsAreM2 :
    ∀ c ∈ cleanKSplitIsM2 HN.carriers.g HN.carriers.rRows HN.carriers.v
        HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
        HN.carriers.gamma HN.carriers.gammaBar HN.carriers.w HN.carriers.psi7b
        HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
        HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
        HN.carriers.d0Right HN.carriers.delta1,
      Eq29.sourceIsM2 A U (blockSplitEquiv.symm c)
  /-- **Every eq.-(26) `M₃` slot of the clean-`K` carrier pulls back through
  `blockSplitEquiv` to an `M₃` form-(18) source** (carried from
  `Basis26.RoutingData.m3SemanticSlotsAreM3`).

  Note the opposite sign to `m3LiveSupport`, which constrains slots off the
  block; this is the positive block classification the `M₃` index
  containment needs. -/
  m3SemanticSlotsAreM3 :
    ∀ c ∈ cleanKSplitIsM3 HN.carriers.g HN.carriers.rRows HN.carriers.v
        HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
        HN.carriers.gamma HN.carriers.gammaBar HN.carriers.w HN.carriers.psi7b
        HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
        HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
        HN.carriers.d0Right HN.carriers.delta1,
      Eq29.sourceIsM3 A U (blockSplitEquiv.symm c)
  /-- **The eq. (26) `M₁` first-input row display (single-row `K₁` read-off).**
  Each of the seven `K₁` form-(18) ambient variables of the `M₁` coefficient map
  `HN.coeffMap 0` — read in the basis `form18Basis.repr` at the
  live coordinate named by the `K₁` target `eq29ClearedK1Target k` — is a
  single ambient source row `ρ k : Fin i`, sitting at the designated Term-1
  rank-tail position `(i − R) + termOneFirstRowK1TailOffset k`.

  This is the row-side eq. (26) content, the counterpart of the combinatorial
  column field `m1Routing`.  The §5.5 construction produces `C₀` from an arbitrary
  linearly independent spanning row family (only its rowspace is pinned, not its
  entries), so this single-row display is not determined by the other fields; it is
  a property of the constructed `C₀`, established in `Basis26.exists_normalForm`. -/
  m1FirstRowK1SourceRowDisplay :
    ∃ ρ : Eq29.ClearedK1Index HN.carriers.sigma1 HN.carriers.sigma2
        HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a HN.carriers.d0Right
        HN.carriers.delta1 → Fin i,
      (∀ (T : Fin i → F2)
         (k : Eq29.ClearedK1Index HN.carriers.sigma1 HN.carriers.sigma2
           HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a HN.carriers.d0Right
           HN.carriers.delta1),
         form18Basis.repr (HN.coeffMap 0 T)
             (blockSplitEquiv.symm (Sum.inr
               (eq29ClearedK1Target (sigma3 := HN.carriers.sigma3)
                 (sigma4 := HN.carriers.sigma4) k))) = T (ρ k)) ∧
      (∀ k, HN.coeffMap 0 (Pi.single (ρ k) 1) =
        form18Basis (blockSplitEquiv.symm (Sum.inr
          (eq29ClearedK1Target (sigma3 := HN.carriers.sigma3)
            (sigma4 := HN.carriers.sigma4) k)))) ∧
      (∀ k, (ρ k : ℕ) =
        (i - (HN.carriers.sigma1 + HN.carriers.sigma2 + HN.carriers.d0Right +
            HN.carriers.psi7a + HN.carriers.delta1 + HN.carriers.phi5 +
            HN.carriers.phi6)) +
          termOneFirstRowK1TailOffset k)
  /-- Exact equality of the carried numeric blocks with the canonical Lemma A.2 / Lemma A.3
  source used by the basis-(26) construction.  It precedes the physical Qt
  display because the final GammaBar row is indexed through this equality. -/
  countsMatch :
    Basis26.CountsMatch (Basis26.source A hPairDis) HN.carriers.g
      HN.carriers.rRows HN.carriers.v HN.carriers.gamma HN.carriers.gammaBar
      HN.carriers.w HN.carriers.sigma1 HN.carriers.sigma2 HN.carriers.sigma3
      HN.carriers.sigma4 HN.carriers.phi5 HN.carriers.phi6 HN.carriers.psi7a
      HN.carriers.psi7b HN.carriers.d0Right HN.carriers.delta1
      HN.carriers.deltaTail HN.carriers.omega1 HN.carriers.omega2
  /-- **The physical equation-(26) private `Qt` source-row display.**  The five
  non-pure-left private batches are literal `form18Basis` vectors (basis-(26) atoms once
  `form18Basis = migratedForm18Basis`).  GammaBar is
  read in the final pure-left basis, not through a form-(18) coordinate.  All six
  batches occupy the same consecutive source rows immediately before the seven live
  K1 role blocks. -/
  m1FirstRowPhysicalQtSourceRowDisplay :
    ∃ ρ : FirstInputQtIndex HN.carriers.n2 HN.carriers.deltaTail
        HN.carriers.omega1 HN.carriers.omega2 HN.carriers.v
        HN.carriers.gammaBar → Fin i,
      (∀ (T : Fin i → F2)
         (q : FirstInputQtIndex HN.carriers.n2 HN.carriers.deltaTail
           HN.carriers.omega1 HN.carriers.omega2 HN.carriers.v
           HN.carriers.gammaBar),
        (match q with
        | Sum.inl qPrefix =>
            form18Basis.repr (HN.coeffMap 0 T)
              (m1QtSourceCoord blockSplitEquiv (Sum.inl qPrefix))
        | Sum.inr gammaBar =>
            -- Not read through `form18Basis`.  The final pure-left readout is
            -- the paper's own coordinate after Step 3 (`FinalPureLeftBasis`), which is
            -- absolute: it does not depend on which ambient basis the record
            -- stores.  Phrasing it at `NormalForm.step1PAmbientBasis` keeps this field
            -- independent of the choice of `form18Basis`.
            Basis26.physicalPureLeftReadout
                (NormalForm.step1PAmbientBasis A hnormal hUsup
                  (Basis26.source A hPairDis).finePartition)
                (Basis26.source A hPairDis).finePartition (HN.coeffMap 0 T)
              (Sum.inr (Fin.cast countsMatch.gammaBar_eq gammaBar))) =
          T (ρ q)) ∧
      (∀ q, HN.coeffMap 0 (Pi.single (ρ q) 1) =
        match q with
        | Sum.inl qPrefix =>
            form18Basis (m1QtSourceCoord blockSplitEquiv (Sum.inl qPrefix))
        | Sum.inr gammaBar =>
            -- The installed `GammaBar` row is the paper's final pure-left
            -- vector corrected against the selected atoms of the twelve
            -- non-`GammaBar` blocks.  The correction is forced: `GammaBar` is not itself a
            -- basis-(26) atom, so without it the Kronecker law demanded by
            -- `Basis26.RoutingData.exists_physicalFirstRow_display` fails.  It
            -- is invisible to the final pure-left readout
            -- (`map_selectedCorrection` plus
            -- the `finalPureLeftAmbientReadout_*` vanishing lemmas), which is why
            -- the readout half above needs no correction term.
            m1GammaBarInstalledRow form18Basis
              (n0 := HN.carriers.n0) (n1 := HN.carriers.n1)
              (n3 := HN.carriers.n3) (sigma3 := HN.carriers.sigma3)
              (sigma4 := HN.carriers.sigma4) blockSplitEquiv
              (Basis26.physicalPureLeftVector
                (NormalForm.ambientBasis A hnormal hPairDis hUsup)
                (Basis26.source A hPairDis).finePartition
                (Sum.inr (Fin.cast countsMatch.gammaBar_eq gammaBar)))) ∧
      ∀ q, (ρ q : ℕ) =
        (i - ((HN.carriers.n2 + HN.carriers.deltaTail + HN.carriers.omega1 +
          HN.carriers.omega2 + HN.carriers.v + HN.carriers.gammaBar) +
          (HN.carriers.sigma1 + HN.carriers.sigma2 + HN.carriers.d0Right +
            HN.carriers.psi7a + HN.carriers.delta1 + HN.carriers.phi5 +
            HN.carriers.phi6))) + firstInputQtOffset q
  /-- The rank bound `termTwoRankBlocksFit` for Lemma 7.3: the role blocks of `Term₂` (the `t`,
  `p` and `q` blocks of Lemma 3.20) have total size at most `i`. It is proved by the
  decomposition of `M₄` into its Lemma A.2, mixed and pure-left parts at the shared geometric
  counts. -/
  termTwoRankBlocks_le :
    FinePartition.FourthRowRank.termTwoRankBlocksFit HN.carriers
  /-- **The eq. (26) `M₄` fourth-row `K₄` source-row display.**  The row-4
  counterpart of `m1FirstRowK1SourceRowDisplay`.

  The fourth row's complete ambient live coefficient map (the
  `Basis26.FourthRow.ambientLiveMap`, sheared by the `A₇` split of Step 2, precomposed with the
  installed fourth matrix `HN.coeffMap 3`) is the paper's `K₄` map read off eight single
  ambient source rows `ρ k : Fin i`, each sitting at the designated Term-2
  rank-tail position `(i − R) + termTwoFourthRowK4TailOffset k`.

  As at row 1, the §5.1–§5.5 construction pins only the rowspace of
  the fourth matrix, so this single-row display is not determined by the other
  fields; it is a property of the constructed `C₃`, established in
  `Basis26.exists_normalForm` (from `Basis26.exists_fourthRowWithBasis26Law`
  via `NormalForm.Positive.withFourthRow`).

  This field is the content of
  `Basis26.NormalForm.fourthK4SourceMap_eq_sourceK4Map`, i.e. of the row-4 `K₄`
  chart in the paper's Lemma 7.3. -/
  fourthRowBasis26K4Display :
    ∃ ρ : Basis26.FourthRow.K4Index (Basis26.source A hPairDis).sharedA2
        (Basis26.source A hPairDis).finePartition → Fin i,
      (∀ k, (ρ k : ℕ) =
        (i - (((Basis26.source A hPairDis).sharedA2.n1 +
              (Basis26.source A hPairDis).sharedA2.n3 +
              (Basis26.source A hPairDis).sharedA2.n5 +
              (Basis26.source A hPairDis).a7Rank) +
            ((Basis26.source A hPairDis).sharedA2.n2 +
              (Basis26.source A hPairDis).sharedA2.n4 +
              (Basis26.source A hPairDis).sharedA2.n6 +
              (Basis26.source A hPairDis).delta1Count))) +
          termTwoFourthRowK4TailOffset k) ∧
      (Basis26.FourthRow.ambientLiveMap A hnormal hUsup
            (Basis26.source A hPairDis).sharedA2
            (Basis26.source A hPairDis).finePartition).comp
          (HN.coeffMap 3) =
        (Basis26.FourthRow.k4Map (Basis26.source A hPairDis).sharedA2
            (Basis26.source A hPairDis).finePartition).comp
          (LinearMap.funLeft F2 F2 ρ)
  /-- **The eq. (26) `M₄` fourth-row `Qt` static source-row display.**

  The static half of the row-4 chart, and the row-4 counterpart of
  `m1FirstRowPhysicalQtSourceRowDisplay`.  The paper's Lemma 7.3 needs six static
  rows of the same fourth matrix whose eight live rows `fourthRowBasis26K4Display`
  pins, so the two displays cannot be chosen independently: both come from
  one application of the two-family theorem `Basis26.exists_fourthRowWithBasis26LawAndQt`.

  The complete basis-(26) static readout of the installed fourth matrix — literal
  basis-(26) coordinates on the five atomic `t`-block slots `r24, Δ_[2:m], Ω₁, Ω₂,
  Ψ₇b`, and the final pure-left readout on `Γ` — is the plain read-off of six
  single ambient source rows `ρ q : Fin i`, which occupy the `t`-window sitting
  immediately before the eight `K₄` rows at the tail of `Fin i`.

  The readout is phrased through `Basis26.fourthQtCarrierReadout`, the
  carrier-level restatement of `Basis26.RoutingData.fourthSelectedReadout`: the
  routing-level readout cannot be named here because
  `Grassmann.Pseudorandom.Basis26.FourthRowQt.SelectedFamily` imports this file.
  `Grassmann.Pseudorandom.Basis26.FourthRowQt.CarrierReadout` proves the two agree, which is how the
  field is established from the routing-level choice.

  Like its `K₄` sibling this is a property of the constructed fourth matrix: the
  §5.1–§5.5 construction pins only its rowspace, so the display is not determined
  by the other fields; it is established in `Basis26.exists_normalForm`.

  The field is quantified over the six count-alignment equations rather than
  projecting them out of `countsMatch`.  That is not an extra assumption: they
  are exactly `countsMatch`'s own fields at these counts, and `Basis26.CountsMatch`
  is `Prop`-valued, so every use discharges them by `countsMatch.rRows_eq`
  and its siblings, and any two choices are definitionally equal.  Stating them as
  binders keeps the field's type independent of how the `countsMatch`
  value is phrased (in the construction it is a value at the raw routing counts,
  which is only defeq, not syntactically equal, to one at `HN.carriers`). -/
  fourthRowBasis26QtDisplay :
    ∀ (hrRows : HN.carriers.n0 + HN.carriers.n1 + HN.carriers.n2 +
          HN.carriers.n3 =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (hdeltaTail :
        HN.carriers.deltaTail = (Basis26.source A hPairDis).deltaTailCount)
      (homega1 : HN.carriers.omega1 = (Basis26.source A hPairDis).omega1Count)
      (homega2 : HN.carriers.omega2 = (Basis26.source A hPairDis).omega2Count)
      (hpsi7b : HN.carriers.psi7b = (Basis26.source A hPairDis).a7KernelCount)
      (hgamma : HN.carriers.gamma =
        FinePartition.A11.FinalPureLeftBasis.finalGammaCount A
          (Basis26.source A hPairDis).finePartition),
    ∃ ρ : FourthInputQtStaticIndex HN.carriers.n1 HN.carriers.deltaTail
        HN.carriers.omega1 HN.carriers.omega2 HN.carriers.psi7b ⊕
        Fin HN.carriers.gamma → Fin i,
      (∀ q, (ρ q : ℕ) =
        (i - ((HN.carriers.n1 + HN.carriers.deltaTail + HN.carriers.omega1 +
              HN.carriers.omega2 + HN.carriers.gamma + HN.carriers.psi7b) +
            (((Basis26.source A hPairDis).sharedA2.n1 +
                (Basis26.source A hPairDis).sharedA2.n3 +
                (Basis26.source A hPairDis).sharedA2.n5 +
                (Basis26.source A hPairDis).a7Rank) +
              ((Basis26.source A hPairDis).sharedA2.n2 +
                (Basis26.source A hPairDis).sharedA2.n4 +
                (Basis26.source A hPairDis).sharedA2.n6 +
                (Basis26.source A hPairDis).delta1Count)))) +
          Basis26.fourthQtCarrierWindowOffset q) ∧
      (Basis26.fourthQtCarrierReadout A hnormal hUsup
            (n0 := HN.carriers.n0) (n2 := HN.carriers.n2)
            (n3 := HN.carriers.n3) hrRows hdeltaTail homega1 homega2 hpsi7b
            hgamma).comp
          (HN.coeffMap 3) =
        LinearMap.funLeft F2 F2 ρ
  /-- **`|r(4)\r(2)| = 0`.**  Carried from `Basis26.RoutingData.hn1`.  See `hn2` below. -/
  hn1 : HN.carriers.n1 = 0
  /-- **`|r(1)\r(3)| = 0`.**  Carried from `Basis26.RoutingData.hn2`.

  Section 7 of the paper splits the three-way removed rows `r` into the four triple-blocks
  `r₁₂₃, r₁₂₄, r₁₃₄, r₂₃₄` and needs `|r(1)\r(3)| = |r₁₂₄|` as a separate summand
  of the Lemma-7.2 exponent `d₁`.  The removed-row carrier here is
  `finrank (generatedFactorFirstThreeIntersection A) = finrank ((Q₀ ⊓ Q₁) ⊓ Q₂)`,
  i.e. the `r₁₂₃` block alone; the paper's other three triple-blocks are not
  named as separate blocks in a three-matrix normal form and sit inside the
  form-(18) carriers `v`, `γ` and `w`.  Accordingly
  `Basis26.routingData` realizes the whole budget as `n0` and sets
  `n1 = n2 = n3 = 0`, and the third/second row displays
  (`Blocks.thirdRowEquiv`/`secondRowEquiv`, typed at `r3 = n0+n1+n3` and
  `r2 = n0+n2+n3`) therefore run at the full removed-row budget `rRows`.

  Consequence used by Lemma 7.2: `Blocks.r13 = n2 = 0`, so the exponent
  `FourWiseGeneral.termOneDim HN.carriers.r13 …` appearing in the Lemma-7.4
  exponent is `termOneDim 0 …` of the hoisted form of `Term₁` (the form in which the
  `r(1)∖r(3)` block is moved into the conditioning key), with no re-instantiation of
  `term_dims_add_rows_eq_two_ambient` and no change to
  `NormalForm.Positive.dimension_identity`. -/
  hn2 : HN.carriers.n2 = 0
  /-- **The `r_234` triple-block is empty as well.**
  Carried from `Basis26.RoutingData.hn3`.  With `hn1`/`hn2` it gives
  `Blocks.r3 = Blocks.r2 = Blocks.rRows`, i.e. the `M3` and `M2` row displays
  `Blocks.thirdRowEquiv`/`secondRowEquiv` run at the full removed-row budget. -/
  hn3 : HN.carriers.n3 = 0

/-- **The third-matrix removed-row budget is the whole removed-row carrier.**

`Blocks.r3 = n0 + n1 + n3 = n0 = rRows` by the fields `hn1`, `hn2`, `hn3`.  In
the paper's notation: `r(3) = r`, so `|r(1)\r(3)| = 0`. -/
theorem Basis26.NormalForm.r3_eq_rRows {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.HN.carriers.r3 = data.HN.carriers.rRows := by
  dsimp [NormalForm.Blocks.r3, NormalForm.Blocks.rRows]
  rw [data.hn1, data.hn2, data.hn3]

/-- **The second-matrix removed-row budget is the whole removed-row carrier.**
Lemma-7.3 sibling of `r3_eq_rRows`: `r(2) = r`, so `|r(4)\r(2)| = 0`. -/
theorem Basis26.NormalForm.r2_eq_rRows {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.HN.carriers.r2 = data.HN.carriers.rRows := by
  dsimp [NormalForm.Blocks.r2, NormalForm.Blocks.rRows]
  rw [data.hn1, data.hn2, data.hn3]

/-- **The paper count `|r(1)\r(3)|` vanishes for every `Basis26.NormalForm`.**

Restatement of `Basis26.NormalForm.hn2` through `NormalForm.Blocks.r13_eq_n2`.
This is what Lemma 7.2 uses: it turns the Lemma-7.4 exponent
`FourWiseGeneral.termOneDim HN.carriers.r13 …` into `termOneDim 0 …`, the exponent of the
hoisted form of `Term₁` (with the `r(1)∖r(3)` block moved into the conditioning key), without
touching `term_dims_add_rows_eq_two_ambient` or
`NormalForm.Positive.dimension_identity`. -/
theorem Basis26.NormalForm.r13_eq_zero {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.HN.carriers.r13 = 0 := by
  rw [NormalForm.Blocks.r13_eq_n2 data.HN.carriers, data.hn2]

/-- **The paper count `|r(4)\r(2)|` vanishes for every `Basis26.NormalForm`.**

Lemma-7.3 sibling of `Basis26.NormalForm.r13_eq_zero`. -/
theorem Basis26.NormalForm.r24_eq_zero {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.HN.carriers.r24 = 0 := by
  rw [NormalForm.Blocks.r24_eq_n1 data.HN.carriers, data.hn1]

/-- The canonical Lemma A.2 / Lemma A.3 source data used by both the routing and basis (26).
It is derived rather than stored, so a `NormalForm` cannot carry an unrelated
second source choice. -/
noncomputable abbrev Basis26.NormalForm.source
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) : Basis26.Source A data.hPairDis :=
  Basis26.source A data.hPairDis

/-- The canonical paper basis (26), derived from the normal form's concrete
Lemma A.2 / Lemma A.3 source and split into its static and clean-live blocks. -/
noncomputable def Basis26.NormalForm.basis26Basis
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Module.Basis (data.source.simultaneousSplitIndex A) F2
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  data.source.basis26StaticLiveOriginalAmbientBasis A hnormal data.hUsup

/-- The canonical paper basis (26) read off the record's own normality field.
Unlike `basis26Basis` it takes no extra argument, so basis-(26) statements can
be phrased purely in terms of `data`. -/
noncomputable abbrev Basis26.NormalForm.basis26
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    Module.Basis (data.source.simultaneousSplitIndex A) F2
      (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  data.source.basis26StaticLiveOriginalAmbientBasis A data.hnormal data.hUsup

/--
The eq. (26) named-variable index of `data.form18Basis` — the codomain index of
the change of basis `data.form18Basis.repr`.
-/
abbrev Basis26.NormalForm.form18BasisIndex {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) : Type :=
  (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A data.U ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/--
**The eq. (26) `K₁` source-coordinate routing map.**  Sends each of the
seven §7-cleared `K₁` source slots (`Y1,Y2,Y5,Y6,P0,P0'',P1`) to the corresponding
§5.5 ambient source injection carried by the construction.  Its codomain
`Eq29.AmbientSourceIndex A U` is defeq to the record's
`form18BasisIndex`, so it doubles as an eq. (26) `M₁`-row source index.
-/
def m1K1SourceCoord {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
    (sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
    (sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
    (sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U)
    (sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U)
    (sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U)
    (sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U) :
    Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 →
      Eq29.AmbientSourceIndex A U
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl i))) => sourceY1 i
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) => sourceY2 i
  | Sum.inl (Sum.inl (Sum.inr i)) => sourceY5 i
  | Sum.inl (Sum.inr i) => sourceY6 i
  | Sum.inr (Sum.inl (Sum.inl i)) => sourceP0 i
  | Sum.inr (Sum.inl (Sum.inr i)) => sourceP0pp i
  | Sum.inr (Sum.inr i) => sourceP1 i

/--
**`K₁` source routing.**  Under the `M₁` block renaming `e`, each `K₁` source
coordinate lands on the live copy slot named by its §7 `K₁` target.  Proven from
the seven `FirstRowBlockRouting` route fields.
-/
theorem m1K1SourceCoord_blockSplitEquiv {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
    (sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
    (sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
    (sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U)
    (sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U)
    (sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U)
    (sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U)
    (m1Routing :
      FirstRowBlockRouting g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 e
        sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5 sourceY6)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    e (m1K1SourceCoord sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5
        sourceY6 k) =
      Sum.inr (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4)
        k) := by
  rcases k with (((j | j) | j) | j) | ((j | j) | j)
  · exact m1Routing.routeY1 j
  · exact m1Routing.routeY2 j
  · exact m1Routing.routeY5 j
  · exact m1Routing.routeY6 j
  · exact m1Routing.routeP0 j
  · exact m1Routing.routeP0pp j
  · exact m1Routing.routeP1 j

/--
Inverse form of `m1K1SourceCoord_blockSplitEquiv`: the source preimage of a
routed K₁ live coordinate is the named source coordinate selected by
`m1K1SourceCoord`.
-/
theorem m1K1SourceCoord_blockSplitEquiv_symm {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
    (sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
    (sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
    (sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U)
    (sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U)
    (sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U)
    (sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U)
    (m1Routing :
      FirstRowBlockRouting g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 e
        sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5 sourceY6)
    (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1) :
    e.symm
        (Sum.inr (eq29ClearedK1Target (sigma3 := sigma3)
          (sigma4 := sigma4) k)) =
      m1K1SourceCoord sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5
        sourceY6 k := by
  apply e.injective
  rw [Equiv.apply_symm_apply,
    m1K1SourceCoord_blockSplitEquiv e sourceP0 sourceP0pp sourceP1 sourceY1
      sourceY2 sourceY5 sourceY6 m1Routing k]

/-- **`K₁` source injectivity.**  `m1K1SourceCoord` is injective: distinct `K₁` sources
route to distinct live slots (`eq29ClearedK1Target` injective) through the
bijection `e`. -/
theorem m1K1SourceCoord_injective {i l : ℕ}
    {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (e : Eq29.AmbientSourceIndex A U ≃
      CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
    (sourceP0 : Fin psi7a → Eq29.AmbientSourceIndex A U)
    (sourceP0pp : Fin d0Right → Eq29.AmbientSourceIndex A U)
    (sourceP1 : Fin delta1 → Eq29.AmbientSourceIndex A U)
    (sourceY1 : Fin sigma1 → Eq29.AmbientSourceIndex A U)
    (sourceY2 : Fin sigma2 → Eq29.AmbientSourceIndex A U)
    (sourceY5 : Fin phi5 → Eq29.AmbientSourceIndex A U)
    (sourceY6 : Fin phi6 → Eq29.AmbientSourceIndex A U)
    (m1Routing :
      FirstRowBlockRouting g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 e
        sourceP0 sourceP0pp sourceP1 sourceY1 sourceY2 sourceY5 sourceY6) :
    Function.Injective
      (m1K1SourceCoord sourceP0 sourceP0pp
        sourceP1 sourceY1 sourceY2 sourceY5 sourceY6) := by
  intro a b h
  have hrt :
      Sum.inr
          (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) a) =
        (Sum.inr
          (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) b) :
          CleanKAmbientSplitIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
            w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) := by
    rw [← m1K1SourceCoord_blockSplitEquiv e sourceP0 sourceP0pp sourceP1 sourceY1
        sourceY2 sourceY5 sourceY6 m1Routing a,
      ← m1K1SourceCoord_blockSplitEquiv e sourceP0 sourceP0pp sourceP1 sourceY1
        sourceY2 sourceY5 sourceY6 m1Routing b, h]
  exact eq29ClearedK1Target_injective sigma1 sigma2 sigma3 sigma4 phi5
    phi6 psi7a d0Right delta1 (Sum.inr_injective hrt)


end

end Grassmann.Pseudorandom
