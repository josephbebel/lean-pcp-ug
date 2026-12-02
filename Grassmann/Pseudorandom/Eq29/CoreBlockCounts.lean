import Grassmann.Pseudorandom.FinePartition.Core.Routing

/-!
# Equation (29) core block counts

For equation (29) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006): the cardinalities of the §5.2
second- and third-row cores decompose into the named eq. (26) blocks that appear in eq. (29)
(`Eq29.coreBlockCountDecomposition`).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

-- The heartbeat limits are raised because elaboration hits
-- `(deterministic) timeout at whnf` at the scoped default on
-- `Eq29.coreBlockCountDecomposition`'s own statement.
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 1600000 in
/--
Core-to-named-block count decomposition (compare the variable count in Lemma 7.1).

The §5.2 third-row and second-row *core* index cardinalities (the Lemma 4.6
`p+q, u, w` core of `M₃` and the `v, q, w` core of `M₂`) decompose into the
named eq. (26) blocks of eq. (29) of the paper:

* `|ThirdCore| = (p+q)_{Δ₀'} + (p+q)_{Δ₀''} + (p+q)_{Δ₁} + (p+q)_{Δtail} +
  (p+q)_{Ω₁} + (p+q)_{Ω₂} + u_Γ + u_Γ̄ + w`  (the Lemma A.3 `Δ/Ω` split of the
  mixed `p+q` block, the `u → Γ/Γ̄` pure refinement, and the `w` block);
* `|SecondCore| = v + q_{Δ₀'} + q_{Δ₀''} + q_{Δ₁} + q_{Δtail} + q_{Ω₁} +
  q_{Ω₂} + w`  (the `v`-block, the same Lemma A.3 `Δ/Ω` split on the `q`-half, and `w`).

Here the six `Δ/Ω` counts are the fields of the routing `R : GeneralFineDeltaOmegaRouting`,
`gamma + gammaBar` is the pure-left count (hypothesis `hgamma`), `v` is the dimension of the
intersection of the two interactive cores, and `w` is the dimension of the pure-right
coordinate space.  The proof computes the cardinality of the mixed core index once through
`R.mixedIndexEquiv` and uses it in both cores.  The general fine-partition version is
`Eq29.coreBlockCountDecomposition_generalFine`.
-/
theorem Eq29.coreBlockCountDecomposition {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    {Z₇ : Type} [AddCommGroup Z₇] [Module F2 Z₇] [FiniteDimensional F2 Z₇]
    {fZ' : Z₇ →ₗ[F2] (H.delta0 →₀ F2)}
    (hsplit : FinePartition.PQ.A7GraphRankSplit (K := F2) fZ')
    (R : FinePartition.Wiring.GeneralFineDeltaOmegaRouting
      (A := A) (hPairDis := hPairDis) H hsplit)
    {gamma gammaBar : ℕ}
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A) :
    Nat.card
          (NormalForm.FirstThree.ThirdCoreForm18Index
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) =
        R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 +
          gamma + gammaBar +
          Module.finrank F2
              ↥(productPureRightCoord (quotientByInfThirdPairCoordinates
                (NormalForm.FirstThree.firstInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
                (NormalForm.FirstThree.secondInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) ∧
      Nat.card
          (NormalForm.FirstThree.SecondCoreForm18Index
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) =
          Module.finrank F2
              ↥(NormalForm.FirstThree.firstInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊓
                NormalForm.FirstThree.secondInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) +
          R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 +
          Module.finrank F2
              ↥(productPureRightCoord (quotientByInfThirdPairCoordinates
                (NormalForm.FirstThree.firstInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
                (NormalForm.FirstThree.secondInteractiveCore
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                  (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                  (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) := by
  classical
  set B0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 with hB0def
  set B1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 with hB1def
  set Bc := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A with hBcdef
  set Acore := NormalForm.FirstThree.firstInteractiveCore B0 B1 Bc with hAcoredef
  set Bcore := NormalForm.FirstThree.secondInteractiveCore B0 B1 Bc with hBcoredef
  -- The mixed `p+q` summand of both cores is `CorePIndex A`; `R.mixedIndexEquiv` splits it
  -- into the six fine Δ/Ω blocks.
  have hmixCard :
      Fintype.card (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) =
        R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 := by
    rw [Fintype.card_congr R.mixedIndexEquiv]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  -- The pure-left count splits as `gamma + gammaBar` (the `Γ/Γ̄` refinement).
  have hpureLeftCard :
      Fintype.card
          (Module.Basis.ofVectorSpaceIndex F2
            (productPureLeftCoord (quotientByInfThirdPairCoordinates Acore Bcore Bc))) =
        gamma + gammaBar := by
    rw [← Nat.card_eq_fintype_card]
    simpa [NormalForm.BlockCounts.pureLeftCount, hB0def, hB1def, hBcdef, hAcoredef,
      hBcoredef] using hgamma.symm
  constructor
  · -- `|ThirdCore| = (CorePIndex fine) + (pureLeft → Γ ⊕ Γ̄) + (pureRight → w)`.
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, hmixCard,
      hpureLeftCard, ← NormalForm.finrank_eq_basisIndex_card]
    ring
  · -- `|SecondCore| = (A ⊓ B = v) + (CorePIndex fine) + (pureRight → w)`.
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, hmixCard,
      ← NormalForm.finrank_eq_basisIndex_card, ← NormalForm.finrank_eq_basisIndex_card]
    ring


end

end Grassmann.Pseudorandom
