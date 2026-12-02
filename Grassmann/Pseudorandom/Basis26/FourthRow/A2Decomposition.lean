import Grassmann.Pseudorandom.Basis26.FourthRow.CoefficientBasis
import Grassmann.Pseudorandom.FinePartition.FullA2.Decomposition
import Grassmann.Pseudorandom.FinePartition.Matched.CoreCoordinates

/-!
# Fourth-row Lemma A.2 decomposition

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §5.3 and display (26), the rows of `M₄` coming
from Lemma A.2 (the seven-block decomposition of `W ⊆ A ⊕ Y ⊕ Z`, whose blocks are the families
`A₁ … A₇` of basis (19)) have the clean pivots `a_i + y_j + z_k`, `a_i + y_j`, …, `z_k` displayed
in (26) (`Basis26.FourthRow.cleanA2Row`; "clean" means with the `σ(·)` terms dropped). A chosen
coefficient lift of such a row also has a form-(18) core component
(`Basis26.FourthRow.a2CoreSigma`, the `σ(v,p,u,q,w)` term), and the `A₄` rows carry a
`σ(y_{Φ₁,Φ₅})` tail (`Basis26.FourthRow.a2SigmaYTail`). This file proves that a lift is exactly
the sum of these three parts, both in the displayed Lemma A.2 coordinates and after the
Lemma A.3 change of basis of the matched `p`/`q` core, and describes the image of the
seven-block generators.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The seven clean displayed Lemma A.2 pivots of the fourth row in equation (26): the `A₁`
row goes to `a + y + z`, `A₂` to `a + y`, `A₃` to `a + z`, `A₄` to `a`, `A₅` to `y + z`, `A₆` to
`y` (in the clean `K_{AYZ}` coordinates) and `A₇` to its own coordinate in `Fin S.n7`.

The `σ(·)` forms that TR18-006 suppresses from the eq.-(19)/(20) notation are
kept separately: the `σ(v,p,u,q,w)` half is
`Basis26.FourthRow.a2CoreSigma`, and the `σ(y_{Φ₁,Φ₅})` half that the `A₄`
row alone carries is `Basis26.FourthRow.a2SigmaYTail`. -/
def Basis26.FourthRow.cleanA2Row
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2Index →
      ((CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) →₀ F2)
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl j))) =>
      Finsupp.single (Sum.inl (cleanKAYZ_A1Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Y1Index j)) 1 +
          Finsupp.single (Sum.inl (cleanKAYZ_Z1Index j)) 1
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
      Finsupp.single (Sum.inl (cleanKAYZ_A2Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Y2Index j)) 1
  | Sum.inl (Sum.inl (Sum.inr j)) =>
      Finsupp.single (Sum.inl (cleanKAYZ_A3Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Z3Index j)) 1
  | Sum.inl (Sum.inr j) =>
      Finsupp.single (Sum.inl (cleanKAYZ_A4Index j)) 1
  | Sum.inr (Sum.inl (Sum.inl j)) =>
      Finsupp.single (Sum.inl (cleanKAYZ_Y5Index j)) 1 +
        Finsupp.single (Sum.inl (cleanKAYZ_Z5Index j)) 1
  | Sum.inr (Sum.inl (Sum.inr j)) =>
      Finsupp.single (Sum.inl (cleanKAYZ_Y6Index j)) 1
  | Sum.inr (Sum.inr j) => Finsupp.single (Sum.inr j) 1

set_option linter.unusedVariables false in
/-- The `σ(y_{Φ₁,Φ₅})` tail of the eq.-(19)/(20) `A₄` row.

TR18-006 §5.5 Step 1 absorbs `(v,p,u)` into the `y` pivots, `(v,q,w)` into the
`z` pivots, `u` into the `p` pivots and `w` into the `q` pivots, and nothing
into the `a` pivots.  So in eq. (19), in Step 1's simplified forms and in
eq. (20) after Step 2 the fourth block always reads

```text
A₄ = { a_i + σ(v, p, u, q, w) + σ(y_{Φ₁, Φ₅}) | i ∈ Σ₄ }
```

and its `σ(y_{Φ₁,Φ₅})` tail is not absorbed into the pivot `a_i`.  This definition is
that tail, read in the displayed Lemma A.2 coordinates; it is zero on the other six
blocks. -/
def Basis26.FourthRow.a2SigmaYTail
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
    (S : FinePartition.SevenBlockData A hPairDis) :
    S.a2Index →
      ((CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) →₀ F2)
  | Sum.inl (Sum.inr j) =>
      S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, S.sigma4 j), 0)
  | _ => 0

/-- The displayed Lemma A.2 coordinate change sends every seven-block generator to
its clean row of equation (26) plus the `σ(y_{Φ₁,Φ₅})` tail that the `A₄` row
alone carries. -/
theorem Basis26.FourthRow.a2DisplayedCoordinateEquiv_sevenBlockFamily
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
    (S : FinePartition.SevenBlockData A hPairDis) (j : S.a2Index) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup
        (AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j) =
      Basis26.FourthRow.cleanA2Row S j +
        Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j) <;>
    simp [Basis26.FourthRow.cleanA2Row, Basis26.FourthRow.a2SigmaYTail]

/-- The form-(18) core component (the `σ(v,p,u,q,w)` term) of a chosen coefficient lift of a
fourth-row Lemma A.2 generator; it is suppressed in the clean display (26). -/
def Basis26.FourthRow.a2CoreSigma
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : S.a2Index) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18CoreVariableIndex A →₀ F2 :=
  NormalForm.BlockCount.generatedFactorFirstThreeForm18CoreProjection A U
    (S.a2CoefficientLift H j)

/-- Exact fourth-row Lemma A.2 decomposition: a selected lift is its core
sigma term plus the clean displayed pivot prescribed by equation (26) plus the
`σ(y_{Φ₁,Φ₅})` tail. -/
theorem Basis26.FourthRow.fullA2DisplayedCoordinateEquiv_a2CoefficientLift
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) (j : S.a2Index) :
    S.fullA2DisplayedCoordinateEquiv A hnormal hUsup
        (S.a2CoefficientLift H j) =
      Finsupp.mapDomain Sum.inl (Basis26.FourthRow.a2CoreSigma A S H j) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.cleanA2Row S j +
            Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j) := by
  have hA2 :
      NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (S.a2CoefficientLift H j)) =
        AppendixA2.sevenBlockFamily S.a1 S.y1 S.z1 S.a2 S.y2 S.a3 S.z3
          S.a4 S.sigma4 S.y5 S.z5 S.y6 S.z7 j := by
    exact S.a2Projection_apply_coefficientLift H j
  rw [FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv_apply,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    hA2, Basis26.FourthRow.a2DisplayedCoordinateEquiv_sevenBlockFamily]
  simp [Basis26.FourthRow.a2CoreSigma, Finsupp.sumElim_eq_add]

/-- After the Lemma A.3 change of basis of the matched `p`/`q` core, a selected
fourth-row Lemma A.2 lift still splits exactly into its transformed core sigma term
and its unchanged clean equation-(26) pivot plus `σ(y_{Φ₁,Φ₅})` tail. -/
theorem Basis26.FourthRow.fullA2FineMatchedCoordinateEquiv_a2CoefficientLift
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A)
        (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (j : S.a2Index) :
    S.fullA2FineMatchedCoordinateEquiv A hnormal hUsup H
        (S.a2CoefficientLift H j) =
      Finsupp.mapDomain Sum.inl
          (FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv A H
            (Basis26.FourthRow.a2CoreSigma A S H j)) +
        Finsupp.mapDomain Sum.inr
          (Basis26.FourthRow.cleanA2Row S j +
            Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j) := by
  rw [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.FourthRow.fullA2DisplayedCoordinateEquiv_a2CoefficientLift,
    map_add]
  congr 1
  · rw [LinearEquiv.trans_apply,
      FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inl,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
    simp [Finsupp.sumElim_eq_add]
  · rw [LinearEquiv.trans_apply,
      FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
    simp [Finsupp.sumElim_eq_add]

end Grassmann.Pseudorandom
