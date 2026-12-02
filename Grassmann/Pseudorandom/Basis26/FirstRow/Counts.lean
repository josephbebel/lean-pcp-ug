import Grassmann.Pseudorandom.Basis26.Routing.Data

/-!
# Cardinality of the first-row index

Cardinality identities for the first-row index of the normal form of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.2: the
first-core `(v, p, u)` index and the `Φ`-partitioned first-row form-(18) index decompose into the
named blocks of equation (26). Here form (18) is `rowspan(M₁) = Span(v, p, u, y)`; the `p` block
is split by the Lemma A.3 partition `Δ₀', Δ₀'', Δ₁, Δtail, Ω₁, Ω₂` of the matched `p`/`q` index
(§5.4, with `Δ₀ = Δ₀' ∪ Δ₀''` as in Step 2 of §5.5, and `Δtail = Δ₂ ∪ … ∪ Δ_m`), the `y` block by
the Lemma A.2 index sets `Φ₁, Φ₂, Φ₅, Φ₆` of the `y` pivots (§5.3), and the pure-left `u` block
into `u_Γ` (the `A₁₂` pivots) and `u_{Γ̄}` (the rest).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
§5.2: decomposition of the first-core `(v, p, u)` cardinality into the `M₁` named blocks.

The first-row core index (the core `v, p, u` of `M₁` in form (18), obtained by the argument of
Lemma 4.6) has cardinality

`|FirstCore| = v + p_{Δ₀'} + p_{Δ₀''} + p_{Δ₁} + p_{Δtail} + p_{Ω₁} + p_{Ω₂} + γ + γ̄`

where `v` is the dimension of the intersection of the two interactive cores, the six `p`
counts are the Lemma A.3 `Δ/Ω` split of the matched `p`/`q` block given by `R.mixedIndexEquiv`,
and `γ + γ̄` is any split of the pure-left count (`hgamma`). There is no pure-right `w` block,
since the first row contains `u`, not `w`. This is the first-row analogue of the core
decompositions in `Eq29.coreBlockCountDecomposition`. -/
theorem firstCoreBlockCount {i l : ℕ}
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
        (NormalForm.FirstThree.FirstCoreForm18Index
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
          gamma + gammaBar := by
  classical
  set B0 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 with hB0def
  set B1 := NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 with hB1def
  set Bc := NormalForm.Assembly.generatedFactorFirstThreeForm18Core A with hBcdef
  set Acore := NormalForm.FirstThree.firstInteractiveCore B0 B1 Bc with hAcoredef
  set Bcore := NormalForm.FirstThree.secondInteractiveCore B0 B1 Bc with hBcoredef
  -- The mixed summand of the first core is `CorePIndex A` (the same mixed
  -- complement as the third/second cores), resolved into the six fine Δ/Ω blocks.
  have hmixCard :
      Fintype.card (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) =
        R.d0Left + R.d0Right + R.delta1 + R.deltaTail + R.omega1 + R.omega2 := by
    rw [Fintype.card_congr R.mixedIndexEquiv]
    simp only [Fintype.card_sum, Fintype.card_fin]
    ring
  -- The pure-left count is `gamma + gammaBar`.
  have hpureLeftCard' :
      Fintype.card
          (Module.Basis.ofVectorSpaceIndex F2
            (productPureLeftCoord (quotientByInfThirdPairCoordinates Acore Bcore Bc))) =
        gamma + gammaBar := by
    rw [← Nat.card_eq_fintype_card]
    simpa [NormalForm.BlockCounts.pureLeftCount, hB0def, hB1def, hBcdef, hAcoredef,
      hBcoredef] using hgamma.symm
  -- `FirstCore = (A ⊓ B = v) ⊕ (CorePIndex ⊕ pureLeft)`; expand cards.
  simp only [NormalForm.finrank_eq_basisIndex_card]
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, hmixCard,
    hpureLeftCard']
  ring

/--
§5.2: the `Φ`-partition equivalence of the first-row index.

The first-row form-(18) index is by definition `FirstCoreForm18Index ⊕ FirstTailIndex`: the
first-core basis (the `v, p, u` part) followed by the `y`-tail. The Lemma A.2
`Φ`-partition `φ` of the `y`-tail splits it into its named `Φ`-blocks (the paper's `y = y_{Φ}`
in the first row `rowspan(M₁) = Span(v, p, u, y)`). This equivalence is the identity on the first
core and `φ.equiv` on the tail. It is the first-row analogue of `Eq29.secondRowPsiEquiv`. -/
noncomputable def firstRowPhiRoutingEquiv
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A ≃
      (NormalForm.FirstThree.FirstCoreForm18Index
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊕
        (((Fin φ.phi1 ⊕ Fin φ.phi2) ⊕ Fin φ.phi5) ⊕ Fin φ.phi6)) :=
  Equiv.sumCongr (Equiv.refl _) φ.equiv

/--
§5.2: the cardinality identity of the first-row index.

`v + (the six Δ/Ω p-blocks) + γ + γ̄ + (Φ₁ + Φ₂ + Φ₅ + Φ₆) = dim (tripleQuotient 0)`, for any
split `γ + γ̄` of the pure-left count. So the reduced row `M₁` has exactly the named eq. (26)
blocks, with the counts of the Lemma A.2/A.3 partitions. The proof combines
`firstRowPhiRoutingEquiv`, `firstCoreBlockCount` and
`NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowIndex_card_eq_finrank`. This is the
first-row analogue of `Eq29.card_secondRowPsi`. -/
theorem card_firstRowPhiRouted {i l : ℕ}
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
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    {gamma gammaBar : ℕ}
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A) :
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
            gamma + gammaBar +
            (φ.phi1 + φ.phi2 + φ.phi5 + φ.phi6) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) := by
  classical
  -- The `Φ`-partition equivalence computes the first-row index `Nat.card`.
  have hroute :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) =
        Nat.card
            (NormalForm.FirstThree.FirstCoreForm18Index
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) +
          (φ.phi1 + φ.phi2 + φ.phi5 + φ.phi6) := by
    rw [Nat.card_congr (firstRowPhiRoutingEquiv A φ)]
    simp only [Nat.card_sum, Nat.card_fin]
  -- The first-core `Nat.card` decomposition into the M₁ named blocks.
  have hcore1 :=
    firstCoreBlockCount (A := A) (hPairDis := hPairDis) H hsplit R
      hgamma
  -- `Nat.card (FirstRowIndex) = finrank(tripleQuotient 0)`.
  have hfinrank :
      Nat.card (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) =
        Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0) := by
    have : Fintype (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FirstRowIndex A) :=
      Fintype.ofFinite _
    have h :=
      NormalForm.Assembly.generatedFactor_firstThreeForm18FirstRowIndex_card_eq_finrank A
    rw [NormalForm.Assembly.generatedFactorFirstThreeForm18FirstRowCard] at h
    rw [Nat.card_eq_fintype_card]
    convert h using 2
  -- Combine: `finrank(tq 0) = Nat.card(FirstRow) = |FirstCore| + Φ = (v + Δ/Ω + Γ) + Φ`.
  rw [hroute, hcore1] at hfinrank
  omega

end

end Grassmann.Pseudorandom
