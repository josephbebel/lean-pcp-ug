import Grassmann.Pseudorandom.Basis26.ThirdRow.Readout
import Grassmann.Pseudorandom.Basis26.Routing.Construction
import Grassmann.Pseudorandom.Basis26.FirstRow.PhysicalDisplay
import Grassmann.Pseudorandom.Basis26.Migrated.MatchedPQ
import Grassmann.Pseudorandom.Basis26.FourthRowQt.CarrierReadout
import Grassmann.Pseudorandom.Eq29.FirstRow.Layout

/-!
# The carried basis-(26) normal form

Construction of `Basis26.NormalForm` (`Basis26.exists_normalForm`), the output of §§5.1–5.5 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006): matrices `M₁, …, M₄` in positive normal form (each row space lies in the span of
the other three, as after §5.1), carried together with their §5.5 block counts. The record is
built from one shared set of witnesses (the §5.5 routing data `Basis26.routingData`, which sends
each form-(18) variable family to its basis-(26) block), together with its form-(18) and
basis-(26) coordinate systems and the row displays of equation (26): the first row `M₁` read on
the §7 variables `K₁`, and the fourth row `M₄` read on `K₄` and on its private static block `Qt`
(`r(4)\r(2), Δtail, Ω₁, Ω₂, Γ, Ψ₇b`, the coordinates read only by `M₄` in `Term₂` of (30)).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/--
For every `n` there are a field `K` and a `K`-linear map whose range carries two bases indexed
by `Fin n` (the proof takes `K = ℚ` and the identity on `Fin n → ℚ`).
In `Basis26.exists_normalForm` this supplies the `A₇` image and pivot bases taken by
`NormalForm.Positive.positiveNormalFormOfOriginalPullbackData_removedRowsA7`; the conclusion is
`True` because all the content is in the witnesses.
-/
theorem Basis26.existsA7ImagePivotWitness (n : ℕ) :
    ∃ (K Z P : Type) (_ : Field K) (_ : AddCommGroup Z) (_ : AddCommGroup P)
      (_ : Module K Z) (_ : Module K P) (f : Z →ₗ[K] P)
      (_ _ : Module.Basis (Fin n) K (LinearMap.range f)),
      True := by
  classical
  refine ⟨ℚ, Fin n → ℚ, Fin n → ℚ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, LinearMap.id, ?_, ?_, trivial⟩
  · exact (linearMapRangeFinBasis
      (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))).reindex
      (finCongr (by rw [LinearMap.range_id]; simp))
  · exact (linearMapRangeFinBasis
      (LinearMap.id : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))).reindex
      (finCongr (by rw [LinearMap.range_id]; simp))

-- `maxHeartbeats` is raised for a `simp` call inside the `rfl` through the
-- `Nonempty`-eliminated chain described below, and for a `whnf` on the theorem's own statement.
set_option maxHeartbeats 300000 in
/--
TR18-006 Sections 5.1--5.5: the positive normal form construction, returning a carried
normal form together with its ambient coordinate systems.

The proof re-obtains the `originalPullbackData` of the positive normal form to
recover `U`/`hPairDis`/`hUsup`, and builds the record in two steps: a reference record whose
`form18Basis` is the Step-1 `p`-pivot normalised form-(18) ambient basis
`NormalForm.step1PAmbientBasis`, and the final record whose `form18Basis` is
`migratedForm18Basis`, i.e. basis (26) carried on the form-(18) names, with the basis-(26)
selected first-row family installed.

The construction also returns `data.form18Basis = data.migratedForm18Basis`.
This equation is proved by `rfl` while the record witnesses are transparent,
before the `Nonempty`/`Σ'` elimination; re-deriving it after extraction
requires unfolding the whole construction.
-/
theorem Basis26.exists_normalForm
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hi : 0 < i)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Nonempty
      (Σ' data : Basis26.NormalForm A,
        data.form18Basis = data.migratedForm18Basis) := by
  classical
  -- Shared-witness construction: obtain the block renaming that builds
  -- `HN.carriers`, and reuse it for `namedAmbientEquiv`.  Because `HN.carriers` is assembled
  -- here from the explicit `blockRenaming` (rather than obtained from an existential), the carrier
  -- counts are definitionally the witness counts `g, …, n0..n3`, so
  -- `blockRenaming.trans cleanKAmbientSplitEquivAmbient` lands in `HN.ambientIndex` with no count
  -- mismatch.
  obtain ⟨U, hUdis, hUsup, hPairDis, _n₁, _n₂, _n₃, _n₄, _n₅, _n₆, _n₇,
    coeffLift, coeffKernel, hEvalLI, hEvalSpan⟩ :=
    NormalForm.Positive.positiveNormal_exists_originalPullbackData A hnormal
  -- Destructure the named §5.5 routing data record directly (its `blockRenaming`
  -- is the specific routed equivalence, kept by name rather than re-chosen by
  -- `Classical.choice`).  The record's fields are flat, so the counts and the
  -- three equivalences bind to the local names used below.
  let routing := Basis26.routingData A hi hnormal hPairDis hUsup
  -- Retain this alias before destructuring `routing`; Lean then substitutes
  -- its fields together with the local names introduced below.
  let physicalRouting := routing
  obtain ⟨g, v, d0Left, d0Right, delta1, deltaTail, omega1, omega2, gamma,
      gammaBar, w, sigma1, sigma2, sigma3, sigma4, phi5, phi6, psi7a, psi7b,
      n0, n1, n2, n3, termTwoRank, hpsi, blockRenaming, plEquiv, hplRoute, thirdEquiv,
      secondEquiv, firstEquiv, hFirstSemantic, hM2Semantic, hM3Semantic,
      srcP0, srcP0pp, srcP1, srcY1, srcY2, srcY5, srcY6,
      hsrcP0M1, hsrcP0ppM1, hsrcP1M1, hsrcY1M1, hsrcY2M1, hsrcY5M1, hsrcY6M1,
      m1Rt, m1LiveSup, m3LiveSup, m3Routes, m3StaticRoutes,
      basisAlign, hn1zero, hn2zero, hn3zero⟩ :=
    routing
  subst d0Left
  -- The ambient block carrier and full block carrier, built from the shared
  -- renaming (transparent `let`s so their counts reduce to the witness counts).
  let Hamb := NormalForm.AmbientBlocks.ofGeometricRenaming A hnormal
    hPairDis hUsup g v psi7a d0Right delta1 deltaTail omega1 omega2 gamma
    gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b n0 n1 n2 n3
    rfl blockRenaming
  let H : NormalForm.Blocks A :=
    NormalForm.Blocks.ofCoordinates Hamb
      { thirdRowEquiv := thirdEquiv, secondRowEquiv := secondEquiv }
  obtain ⟨K, Z, P, instK, instZ, instP, instMZ, instMP, f, imageBasis,
    pivotBasis, -⟩ := Basis26.existsA7ImagePivotWitness H.psi7a
  let := instK; let := instZ; let := instP; let := instMZ; let := instMP
  have hR3 :
      (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2)
        (n3 := H.n3) 2).card = H.n0 + H.n1 + H.n3 := by
    rw [threeWiseRemovedPresent_card]; simp
  have hR2 :
      (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2)
        (n3 := H.n3) 1).card = H.n0 + H.n2 + H.n3 := by
    rw [threeWiseRemovedPresent_card]; simp
  let N := NormalForm.Positive.positiveNormalFormOfOriginalPullbackData_removedRowsA7
    (g := H.g) (v := H.v) (d0Left := H.d0Left) (d0Right := H.d0Right)
    (delta1 := H.delta1) (deltaTail := H.deltaTail) (omega1 := H.omega1)
    (omega2 := H.omega2) (gamma := H.gamma) (gammaBar := H.gammaBar) (w := H.w)
    (sigma1 := H.sigma1) (sigma2 := H.sigma2) (sigma3 := H.sigma3)
    (sigma4 := H.sigma4) (phi5 := H.phi5) (phi6 := H.phi6) (psi7a := H.psi7a)
    (psi7b := H.psi7b)
    A hUdis hUsup coeffLift coeffKernel hEvalLI hEvalSpan
    (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2) (n3 := H.n3) 0)
    (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2) (n3 := H.n3) 1)
    (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2) (n3 := H.n3) 2)
    (threeWiseRemovedPresent (n0 := H.n0) (n1 := H.n1) (n2 := H.n2) (n3 := H.n3) 3)
    threeWiseRemovedPresent_hexact
    f imageBasis (pivotBasis.reindex (finCongr H.hpsi))
    (by rw [card_threeWiseRemovedIndex]; exact H.ambientDim)
    (by rw [hR3]; exact H.thirdRowCount)
    (by rw [hR2]; exact H.secondRowCount)
  -- Build the eq. (26)-adapted first row `C₀` (in place of `C 0`) and its
  -- single-row `K₁` read-off, from the adapted-first-row builder.
  -- The Term-1 rank-tail bound `R ≤ i`, read off the first-input row display.
  have hcardFirst :
      i = g + (n0 + n1 + n2 + n3) + v + psi7a + d0Right + delta1 + deltaTail +
        omega1 + omega2 + gamma + gammaBar + sigma1 + sigma2 + phi5 + phi6 := by
    have h := Fintype.card_congr firstEquiv
    simpa [Fintype.card_fin, card_firstInputRowsIndex] using h
  have hRi :
      sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6 ≤ i := by
    rw [hcardFirst]; omega
  have hfr :
      Module.finrank F2 (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace = i := by
    rw [FullRowRankMap.finrank_rowSpace]; exact Fintype.card_fin i
  let Prescribed :=
    FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar ⊕
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1
  let qtTotal := n2 + deltaTail + omega1 + omega2 + v + gammaBar
  let roleTotal := sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6
  have hQtRoleFit : qtTotal + roleTotal ≤ i := by
    rw [hcardFirst]
    dsimp only [qtTotal, roleTotal]
    omega
  let qtSourceRow (q : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar) :
      Fin i :=
    ⟨(i - (qtTotal + roleTotal)) + firstInputQtOffset q,
      by
        have hq := firstInputQtOffset_lt q
        dsimp only [qtTotal, roleTotal] at hQtRoleFit ⊢
        omega⟩
  let prescribedSourceRow : Prescribed → Fin i :=
    Sum.elim qtSourceRow (termOneFirstRowK1SourceRow hRi)
  have hPrescribedSourceRowInjective : Function.Injective prescribedSourceRow := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · apply congrArg Sum.inl
      apply firstInputQtOffset_injective
      have hv := congrArg Fin.val h
      dsimp only [prescribedSourceRow, qtSourceRow, Sum.elim_inl] at hv
      omega
    · exfalso
      have hv := congrArg Fin.val h
      have ha := firstInputQtOffset_lt a
      dsimp only [prescribedSourceRow, Sum.elim_inl, Sum.elim_inr] at hv
      rw [termOneFirstRowK1SourceRow_val] at hv
      dsimp only [qtSourceRow, qtTotal, roleTotal] at hv hQtRoleFit
      omega
    · exfalso
      have hv := congrArg Fin.val h
      have hb := firstInputQtOffset_lt b
      dsimp only [prescribedSourceRow, Sum.elim_inl, Sum.elim_inr] at hv
      rw [termOneFirstRowK1SourceRow_val] at hv
      dsimp only [qtSourceRow, qtTotal, roleTotal] at hv hQtRoleFit
      omega
    · exact congrArg Sum.inr (termOneFirstRowK1SourceRow_injective hRi h)
  obtain ⟨C0, hC0, hdisp, hselected⟩ :=
    physicalRouting.exists_form18FirstRow_display prescribedSourceRow
      hPrescribedSourceRowInjective hfr
  have hPhysicalBlockRenaming : physicalRouting.blockRenaming = blockRenaming := by
    rfl
  have hK1Display :
      ∃ ρ : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → Fin i,
        (∀ (T : Fin i → F2)
           (k : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a
             d0Right delta1),
          (NormalForm.step1PAmbientBasis
              A hnormal hUsup
              (Basis26.source A hPairDis).finePartition).repr
              ((C0 : (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
              (blockRenaming.symm (Sum.inr (eq29ClearedK1Target
                (sigma3 := sigma3) (sigma4 := sigma4) k))) = T (ρ k)) ∧
        (∀ k, ((C0 : (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (ρ k) 1)) =
          (NormalForm.step1PAmbientBasis
            A hnormal hUsup
            (Basis26.source A hPairDis).finePartition)
            (blockRenaming.symm (Sum.inr (eq29ClearedK1Target
              (sigma3 := sigma3) (sigma4 := sigma4) k)))) ∧
        ∀ k, (ρ k : ℕ) =
          (i - (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6)) +
            termOneFirstRowK1TailOffset k := by
    refine ⟨termOneFirstRowK1SourceRow hRi, ?_, ?_,
      fun k => termOneFirstRowK1SourceRow_val hRi k⟩
    · intro T k
      have h := hdisp T (Sum.inr k)
      simpa [prescribedSourceRow,
        Basis26.RoutingData.firstSelectedReadoutForm18,
        Basis26.RoutingData.m1SelectedK1Source, Finsupp.lapply_apply] using h
    · intro k
      have h := hselected (Sum.inr k)
      simpa [prescribedSourceRow,
        Basis26.RoutingData.firstSelectedFamilyForm18,
        Basis26.RoutingData.m1SelectedK1Source] using h
  have hPhysicalQtDisplay :
      ∃ ρ : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar → Fin i,
        (∀ (T : Fin i → F2)
           (q : FirstInputQtIndex n2 deltaTail omega1 omega2 v gammaBar),
          (match q with
          | Sum.inl qPrefix =>
              (NormalForm.step1PAmbientBasis A hnormal hUsup
                  (Basis26.source A hPairDis).finePartition).repr
                ((C0 : (Fin i → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                (m1QtSourceCoord blockRenaming (Sum.inl qPrefix))
          | Sum.inr gammaBarIndex =>
              Basis26.physicalPureLeftReadout
                  (NormalForm.step1PAmbientBasis A hnormal hUsup
                    (Basis26.source A hPairDis).finePartition)
                  (Basis26.source A hPairDis).finePartition
                  ((C0 : (Fin i → F2) →ₗ[F2]
                    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                (Sum.inr
                  (Fin.cast basisAlign.gammaBar_eq gammaBarIndex))) = T (ρ q)) ∧
        (∀ q, ((C0 : (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (ρ q) 1)) =
          match q with
          | Sum.inl qPrefix =>
              (NormalForm.step1PAmbientBasis A hnormal hUsup
                (Basis26.source A hPairDis).finePartition)
                (m1QtSourceCoord blockRenaming (Sum.inl qPrefix))
          | Sum.inr gammaBarIndex =>
              m1GammaBarInstalledRow
                (NormalForm.step1PAmbientBasis A hnormal hUsup
                  (Basis26.source A hPairDis).finePartition)
                (n0 := n0) (n1 := n1) (n3 := n3)
                (sigma3 := sigma3) (sigma4 := sigma4) blockRenaming
                (Basis26.physicalPureLeftVector
                  (NormalForm.ambientBasis A hnormal hPairDis hUsup)
                  (Basis26.source A hPairDis).finePartition
                  (Sum.inr (Fin.cast basisAlign.gammaBar_eq gammaBarIndex)))) ∧
        ∀ q, (ρ q : ℕ) =
          (i - ((n2 + deltaTail + omega1 + omega2 + v + gammaBar) +
            (sigma1 + sigma2 + d0Right + psi7a + delta1 + phi5 + phi6))) +
              firstInputQtOffset q := by
    refine ⟨qtSourceRow, ?_, ?_, ?_⟩
    · intro T q
      rcases q with qPrefix | gammaBarIndex
      · have h := hdisp T (Sum.inl (Sum.inl qPrefix))
        simp only [prescribedSourceRow,
          Basis26.RoutingData.firstSelectedReadoutForm18,
          LinearMap.pi_apply, LinearMap.comp_apply, Sum.elim_inl] at h
        rw [Finsupp.lapply_apply] at h
        simp only [Basis26.RoutingData.m1QtPrefixSource] at h
        rw [hPhysicalBlockRenaming] at h
        exact h
      · have h := hdisp T (Sum.inl (Sum.inr gammaBarIndex))
        simpa [prescribedSourceRow,
          Basis26.RoutingData.firstSelectedReadoutForm18,
          Basis26.finalPureLeftAmbientReadout,
          Basis26.physicalPureLeftReadout] using h
    · intro q
      rcases q with qPrefix | gammaBarIndex
      · have h := hselected (Sum.inl (Sum.inl qPrefix))
        simpa [prescribedSourceRow,
          Basis26.RoutingData.firstSelectedFamilyForm18,
          Basis26.RoutingData.m1QtPrefixSource] using h
      · have h := hselected (Sum.inl (Sum.inr gammaBarIndex))
        -- With the form-(18) family the correction is vacuous: the raw final pure-left row has
        -- zero form-(18) coordinate at every selected non-`GammaBar` source
        -- (the off-diagonal part of the Kronecker law `firstSelectedReadoutForm18_family`).
        have hzero :
            ∀ s : M1NonGammaSelectedIndex n2 deltaTail omega1 omega2 v sigma1
              sigma2 phi5 phi6 psi7a d0Right delta1,
              (NormalForm.step1PAmbientBasis A hnormal hUsup
                  (Basis26.source A hPairDis).finePartition).repr
                  (Basis26.physicalPureLeftVector
                    (NormalForm.ambientBasis A hnormal hPairDis hUsup)
                    (Basis26.source A hPairDis).finePartition
                    (Sum.inr (Fin.cast basisAlign.gammaBar_eq gammaBarIndex)))
                  (m1NonGammaSourceCoord (n0 := n0) (n1 := n1) (n3 := n3)
                    (sigma3 := sigma3) (sigma4 := sigma4) blockRenaming s) =
                0 := by
          intro s
          -- The installed physical pure-left row is fixed by the `p` shear, so
          -- its sheared coordinates are its raw ones
          -- (`step1PAmbientBasis_repr_physicalPureLeftVector`).
          rw [Basis26.step1PAmbientBasis_repr_physicalPureLeftVector
            A hnormal hUsup (Basis26.source A hPairDis).finePartition]
          rcases s with qPrefix' | k'
          · exact Basis26.finalPureLeftAmbientVector_repr_eq_zero A hnormal
              hUsup (Basis26.source A hPairDis).finePartition _ _
              (physicalRouting.m1QtPrefixSource_ne_pureLeft qPrefix')
          · exact Basis26.finalPureLeftAmbientVector_repr_eq_zero A hnormal
              hUsup (Basis26.source A hPairDis).finePartition _ _
              (fun pl =>
                physicalRouting.blockRenaming_symm_live_ne_pureLeft _ pl)
        show ((C0 : (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
            (Pi.single (qtSourceRow (Sum.inr gammaBarIndex)) 1)) =
          m1GammaBarInstalledRow
            (NormalForm.step1PAmbientBasis A hnormal hUsup
              (Basis26.source A hPairDis).finePartition)
            (n0 := n0) (n1 := n1) (n3 := n3)
            (sigma3 := sigma3) (sigma4 := sigma4) blockRenaming
            (Basis26.physicalPureLeftVector
              (NormalForm.ambientBasis A hnormal hPairDis hUsup)
              (Basis26.source A hPairDis).finePartition
              (Sum.inr (Fin.cast basisAlign.gammaBar_eq gammaBarIndex)))
        rw [m1GammaBarInstalledRow, selectedCorrection_eq_self _ _ _ hzero]
        simpa [prescribedSourceRow,
          Basis26.RoutingData.firstSelectedFamilyForm18,
          Basis26.finalPureLeftAmbientVector,
          Basis26.physicalPureLeftVector] using h
    · intro q
      rfl
  -- The eq.-(26)-adapted fourth row, the row-4 counterpart of the first-row
  -- adaptation above: the range law for the fourth row's live coordinates
  -- (`Basis26.exists_fourthRowWithBasis26Law`) supplies a same-rowspace `C₄`
  -- whose complete ambient live coefficient map is the paper `K₄` map read off
  -- the eight named Term-2 semantic source rows.  Installing it via
  -- `NormalForm.Positive.withFourthRow` discharges the record field
  -- `fourthRowBasis26K4Display` below, the row-4 counterpart of
  -- `m1FirstRowK1SourceRowDisplay`.  Like the first-row change, it touches only
  -- the matrix entries of row 3, so every numeric/removed-row/A₇ datum and
  -- every row-0/row-2 field above is unchanged.
  have hfitSrc :
      ((Basis26.source A hPairDis).sharedA2.n1 +
            (Basis26.source A hPairDis).sharedA2.n3 +
            (Basis26.source A hPairDis).sharedA2.n5 +
            (Basis26.source A hPairDis).a7Rank) +
          ((Basis26.source A hPairDis).sharedA2.n2 +
            (Basis26.source A hPairDis).sharedA2.n4 +
            (Basis26.source A hPairDis).sharedA2.n6 +
            (Basis26.source A hPairDis).delta1Count) ≤ i := by
    have h := termTwoRank
    unfold FinePartition.FourthRowRank.termTwoRankBlockCount at h
    rw [← basisAlign.sigma1_eq, ← basisAlign.sigma2_eq, ← basisAlign.sigma3_eq,
      ← basisAlign.sigma4_eq, ← basisAlign.phi5_eq, ← basisAlign.phi6_eq,
      ← basisAlign.psi7a_eq, ← basisAlign.delta1_eq]
    omega
  -- The `Qt` fit: the same Lemma 7.5 rank bound `termTwoRank`, read whole
  -- rather than only on its `K₄` summand.  `termTwoRankBlockCount` is
  -- `(r24 + Δtail + Ω₁ + Ω₂ + Γ + Ψ7b) + ((σ1+σ3+φ5+ψ7a) + (σ2+σ4+φ6+δ1))`,
  -- which is the form of the hypothesis `hfitQt` of `Basis26.exists_fourthRowWithBasis26LawAndQt`.
  have hfitQt :
      (physicalRouting.n1 + physicalRouting.deltaTail + physicalRouting.omega1 +
            physicalRouting.omega2 + physicalRouting.gamma +
            physicalRouting.psi7b) +
          (((Basis26.source A hPairDis).sharedA2.n1 +
              (Basis26.source A hPairDis).sharedA2.n3 +
              (Basis26.source A hPairDis).sharedA2.n5 +
              (Basis26.source A hPairDis).a7Rank) +
            ((Basis26.source A hPairDis).sharedA2.n2 +
              (Basis26.source A hPairDis).sharedA2.n4 +
              (Basis26.source A hPairDis).sharedA2.n6 +
              (Basis26.source A hPairDis).delta1Count)) ≤ i := by
    have h := termTwoRank
    unfold FinePartition.FourthRowRank.termTwoRankBlockCount at h
    rw [← basisAlign.sigma1_eq, ← basisAlign.sigma2_eq, ← basisAlign.sigma3_eq,
      ← basisAlign.sigma4_eq, ← basisAlign.phi5_eq, ← basisAlign.phi6_eq,
      ← basisAlign.psi7a_eq, ← basisAlign.delta1_eq]
    omega
  -- One call gives both row-4 displays.  The `K₄` live rows and the `Qt` static
  -- rows prescribe rows of the same matrix, so they cannot be chosen
  -- independently; `Basis26.exists_fourthRowWithBasis26LawAndQt` chooses both families
  -- together and returns a single same-rowspace `C₄` satisfying
  -- both laws.  `hC4law` discharges `fourthRowBasis26K4Display` and
  -- `hC4qt` discharges `fourthRowBasis26QtDisplay`.
  obtain ⟨C4, hC4rs, hC4law, hC4qt⟩ :=
    Basis26.exists_fourthRowWithBasis26LawAndQt physicalRouting
      (Basis26.source A hPairDis).sharedA2
      (Basis26.source A hPairDis).finePartition rfl rfl hfitSrc hfitQt
  let N4f : NormalForm.Positive A :=
    (N.withFirstRow C0 hC0).withFourthRow C4 hC4rs
  let HNf : NormalForm.Carried A :=
    { carriers := H
      normalForm := N4f
      termOneDim_eq := rfl
      termTwoDim_eq := rfl }
  -- First record: the reference record, with the form-(18) ambient basis.  It exists so that
  -- `Basis26.NormalForm.migratedForm18Basis` can be named: that basis reads
  -- `hnormal`/`hUsup`/`blockSplitEquiv`/`countsMatch` but never `form18Basis`,
  -- so the two-step construction is well founded.  The second record
  -- reuses every field of this one except `HN` (which carries the
  -- basis-(26) first row) and the five fields that mention `form18Basis.repr`.
  let dataAmb : Basis26.NormalForm A := {
    HN := HNf
    U := U
    hPairDis := hPairDis
    hUsup := hUsup
    hnormal := hnormal
    -- The first record uses the Step-1 `p`-pivot normalised
    -- ambient basis.  The first-row construction installs and reads
    -- `NormalForm.step1PAmbientBasis` vectors (TR18-006 §5.5 Step 1 is an
    -- ambient substitution applied before the L/J/K split), so the first
    -- record must use the same basis.  Nothing later reads the
    -- first record's `form18Basis`: `migratedForm18Basis` reads
    -- `hnormal`/`hUsup`/`blockSplitEquiv`/`countsMatch` only.
    form18Basis :=
      NormalForm.step1PAmbientBasis
        A hnormal hUsup (Basis26.source A hPairDis).finePartition
    namedAmbientEquiv :=
      blockRenaming.trans
        (cleanKAmbientSplitEquivAmbient g (n0 + n1 + n2 + n3) v psi7a d0Right
          delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a psi7b rfl)
    blockSplitEquiv := blockRenaming
    namedAmbientEquiv_eq := rfl
    pureLeftIndexEquiv := plEquiv
    blockSplitEquiv_apply_pureLeft := by
      -- Same statement as the routing record's `blockRenaming_apply_pureLeft`;
      -- the counts differ only by the `HN.carriers.*` projections, which reduce
      -- to the witness counts.  The intermediate `hgoal` is stated at the
      -- witness counts so that `rw [hc]` builds a type-correct motive (rewriting
      -- inside the goal at the `HN.carriers.*` counts does not, since
      -- `blockRenaming`'s own type is spelled with the witness counts); the
      -- final `exact` is then a plain count defeq on a `Sum.elim` application.
      intro pl
      have h := hplRoute pl
      have hgoal :
          blockRenaming (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
                A U pl))) =
            Sum.elim
              (fun k =>
                Sum.inl (cleanKStaticGammaIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b k))
              (fun k =>
                Sum.inl (cleanKStaticGammaBarIndex g (n0 + n1 + n2 + n3) v
                  deltaTail omega1 omega2 gamma gammaBar w psi7b k))
              (plEquiv pl) := by
        cases hc : plEquiv pl with
        | inl k => rw [hc] at h; exact h
        | inr k => rw [hc] at h; exact h
      exact hgoal

    sourceP0 := srcP0
    sourceP0pp := srcP0pp
    sourceP1 := srcP1
    sourceY1 := srcY1
    sourceY2 := srcY2
    sourceY5 := srcY5
    sourceY6 := srcY6
    sourceP0_isM1 := hsrcP0M1
    sourceP0pp_isM1 := hsrcP0ppM1
    sourceP1_isM1 := hsrcP1M1
    sourceY1_isM1 := hsrcY1M1
    sourceY2_isM1 := hsrcY2M1
    sourceY5_isM1 := hsrcY5M1
    sourceY6_isM1 := hsrcY6M1
    m1Routing := m1Rt
    m1LiveSupport := m1LiveSup
    m3LiveSupport := m3LiveSup
    m3MatchedPQCopies := by
      intro T
      have hxrow :
          (((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T ∈
            (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
        rw [← (N4f).rowSpace_eq 2]
        exact LinearMap.mem_range_self
          (((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      have hRoutes :
          Basis26.RoutingData.matchedPQRoutes A U blockRenaming :=
        m3Routes
      have hraw :=
        Basis26.thirdRow_repr_matchedPQ_of_routes A hnormal hPairDis hUsup
          blockRenaming hRoutes
          ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
          hxrow
      -- The `p` clause writes only into the pure-left `u` block, and every
      -- matched live `P/Q` coordinate misses it, so the sheared and raw
      -- coordinates agree there.
      have hbridge :
          ∀ live : CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6
            psi7a d0Right delta1,
            (NormalForm.step1PAmbientBasis A hnormal hUsup
                (Basis26.source A hPairDis).finePartition).repr
                ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                (blockRenaming.symm (Sum.inr live)) =
              (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
                ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                (blockRenaming.symm (Sum.inr live)) :=
        fun live =>
          NormalForm.step1PAmbientBasis_repr_apply_of_ne_pureLeft A hnormal
            hUsup (Basis26.source A hPairDis).finePartition _ _
            (fun pl =>
              physicalRouting.blockRenaming_symm_live_ne_pureLeft live pl)
      exact ⟨fun j => (hbridge _).trans ((hraw.1 j).trans (hbridge _).symm),
        fun j => (hbridge _).trans ((hraw.2.1 j).trans (hbridge _).symm),
        fun j => (hbridge _).trans ((hraw.2.2 j).trans (hbridge _).symm)⟩
    m1StaticPrivateQCopiesZero := by
      intro T slot
      let x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
        (((N4f).C 0 :
            FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
          (Fin i → F2) →ₗ[F2]
            (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      change
        (NormalForm.step1PAmbientBasis A hnormal hUsup
            (Basis26.source A hPairDis).finePartition).repr x
            (blockRenaming.symm (Sum.inl
              (cleanKStaticPrivateQIndex g (n0 + n1 + n2 + n3) v deltaTail
                omega1 omega2 gamma gammaBar w psi7b slot))) = 0
      have hne :
          ∀ pl : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
            blockRenaming.symm (Sum.inl
                (cleanKStaticPrivateQIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b slot)) ≠
              Sum.inl (Sum.inl
                (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
                  A U pl)) := fun pl =>
        physicalRouting.blockRenaming_symm_static_ne_pureLeft _
          (by
            intro index
            rcases slot with (t | t) | t <;>
              simp [cleanKStaticPrivateQIndex, cleanKStaticGammaIndex,
                cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
                cleanKStaticOmega2QIndex])
          (by
            intro index
            rcases slot with (t | t) | t <;>
              simp [cleanKStaticPrivateQIndex, cleanKStaticGammaBarIndex,
                cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
                cleanKStaticOmega2QIndex])
          pl
      rw [NormalForm.step1PAmbientBasis_repr_apply_of_ne_pureLeft A hnormal
        hUsup (Basis26.source A hPairDis).finePartition x _ hne]
      have hxrow :
          x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
        rw [← (N4f).rowSpace_eq 0]
        exact LinearMap.mem_range_self
          (((N4f).C 0 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      rcases m3StaticRoutes slot with ⟨mi, _, hQ⟩
      exact
        (congrArg
          (fun coord =>
            (NormalForm.ambientBasis
              A hnormal hPairDis hUsup).repr x coord) hQ).trans
          (Basis26.firstRow_repr_mixedQ_eq_zero
            A hnormal hPairDis hUsup x hxrow mi)
    m3MatchedStaticPQCopies := by
      intro T slot
      have hxrow :
          (((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T ∈
            (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
        rw [← (N4f).rowSpace_eq 2]
        exact LinearMap.mem_range_self
          (((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      have hraw :=
        Basis26.thirdRow_repr_matchedStaticPQ_of_routes A hnormal
          hPairDis hUsup blockRenaming m3StaticRoutes
          ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
          hxrow slot
      have hbridgeP :
          (NormalForm.step1PAmbientBasis A hnormal hUsup
              (Basis26.source A hPairDis).finePartition).repr
              ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
              (blockRenaming.symm (Sum.inl
                (cleanKStaticPrivatePIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b slot))) =
            (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
              ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
              (blockRenaming.symm (Sum.inl
                (cleanKStaticPrivatePIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b slot))) :=
        NormalForm.step1PAmbientBasis_repr_apply_of_ne_pureLeft A hnormal hUsup
          (Basis26.source A hPairDis).finePartition _ _
          (fun pl =>
            physicalRouting.blockRenaming_symm_static_ne_pureLeft _
              (by
                intro index
                rcases slot with (t | t) | t <;>
                  simp [cleanKStaticPrivatePIndex, cleanKStaticGammaIndex,
                    cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
                    cleanKStaticOmega2PIndex])
              (by
                intro index
                rcases slot with (t | t) | t <;>
                  simp [cleanKStaticPrivatePIndex, cleanKStaticGammaBarIndex,
                    cleanKStaticDeltaTailPIndex, cleanKStaticOmega1PIndex,
                    cleanKStaticOmega2PIndex])
              pl)
      have hbridgeQ :
          (NormalForm.step1PAmbientBasis A hnormal hUsup
              (Basis26.source A hPairDis).finePartition).repr
              ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
              (blockRenaming.symm (Sum.inl
                (cleanKStaticPrivateQIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b slot))) =
            (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr
              ((((N4f).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
              (blockRenaming.symm (Sum.inl
                (cleanKStaticPrivateQIndex g (n0 + n1 + n2 + n3) v deltaTail
                  omega1 omega2 gamma gammaBar w psi7b slot))) :=
        NormalForm.step1PAmbientBasis_repr_apply_of_ne_pureLeft A hnormal hUsup
          (Basis26.source A hPairDis).finePartition _ _
          (fun pl =>
            physicalRouting.blockRenaming_symm_static_ne_pureLeft _
              (by
                intro index
                rcases slot with (t | t) | t <;>
                  simp [cleanKStaticPrivateQIndex, cleanKStaticGammaIndex,
                    cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
                    cleanKStaticOmega2QIndex])
              (by
                intro index
                rcases slot with (t | t) | t <;>
                  simp [cleanKStaticPrivateQIndex, cleanKStaticGammaBarIndex,
                    cleanKStaticDeltaTailQIndex, cleanKStaticOmega1QIndex,
                    cleanKStaticOmega2QIndex])
              pl)
      exact hbridgeP.trans (hraw.trans hbridgeQ.symm)
    firstRowEquiv := firstEquiv
    -- The positive `M₁` block classification of `blockSplitEquiv`:
    -- the routing record's own output for
    -- the same concrete `blockRenaming`; the record
    -- field is stated at `d0Left := psi7a` (the `hpsi` pivot identity has been
    -- `subst`ed above), so no transport is needed.
    firstRowSemanticTargetsAreM1 := hFirstSemantic
    -- The positive `M₂`/`M₃` block classifications of `blockSplitEquiv`:
    -- the routing record's own outputs
    -- for the same concrete `blockRenaming`; unlike the `M₁` field these are
    -- stated slot-wise, so no `hpsi` transport is needed.
    m2SemanticSlotsAreM2 := hM2Semantic
    m3SemanticSlotsAreM3 := hM3Semantic
    -- The eq. (26) `M₁` single-row `K₁` read-off.  With
    -- `normalForm := N4f`, `HN.coeffMap 0 = C₀`, and the display
    -- is the adapted-first-row builder's read-off `hdisp` transported along the
    -- `m1K1SourceCoord_blockSplitEquiv` coordinate identity.  The Term-1 rank-tail
    -- offset `ρ = termOneFirstRowK1SourceRow hRi` supplies both the display selector
    -- and its position law.  The physical selected-family construction above
    -- proves the required source-is-`M₁` fact for every installed row block.
    m1FirstRowK1SourceRowDisplay := hK1Display
    countsMatch := basisAlign
    -- Stated at the raw counts; `HNf.carriers.*` reduce to them through the
    -- transparent `let`s.  The `simpa` normal forms do not agree on the `Fintype` instance of the
    -- selected-index carrier, so the proof goes through definitional unfolding.
    m1FirstRowPhysicalQtSourceRowDisplay := by
      obtain ⟨rho, hread, hsel, hpos⟩ := hPhysicalQtDisplay
      refine ⟨rho, ?_, ?_, ?_⟩
      · simpa [HNf, N4f, H, Hamb, NormalForm.Blocks.ofCoordinates,
          NormalForm.AmbientBlocks.ofGeometricRenaming,
          NormalForm.Carried.coeffMap, NormalForm.Positive.withFirstRow,
          NormalForm.Positive.withFourthRow]
          using hread
      · simpa [HNf, N4f, H, Hamb, NormalForm.Blocks.ofCoordinates,
          NormalForm.AmbientBlocks.ofGeometricRenaming,
          NormalForm.Carried.coeffMap, NormalForm.Positive.withFirstRow,
          NormalForm.Positive.withFourthRow]
          using hsel
      · simpa [HNf, N4f, H, Hamb, NormalForm.Blocks.ofCoordinates,
          NormalForm.AmbientBlocks.ofGeometricRenaming,
          NormalForm.Carried.coeffMap, NormalForm.Positive.withFirstRow,
          NormalForm.Positive.withFourthRow]
          using hpos
    termTwoRankBlocks_le := by
      unfold FinePartition.FourthRowRank.termTwoRankBlocksFit
      rw [NormalForm.Blocks.r24_eq_n1]
      exact termTwoRank
    -- The eq. (26) `M₄` single-row `K₄` read-off.  With
    -- `normalForm := N4f`, `HN.coeffMap 3 = C₄` (definitionally, through
    -- `NormalForm.Positive.withFourthRow`), and the display is exactly the law
    -- `hC4law` returned by `Basis26.exists_fourthRowWithBasis26Law`.  The row
    -- selector is the Term-2 rank-tail placement
    -- `termTwoFourthRowK4SourceRow hfitSrc`, whose position law is `rfl`.
    fourthRowBasis26K4Display :=
      ⟨termTwoFourthRowK4SourceRow hfitSrc, fun _ => rfl, hC4law⟩
    -- The eq. (26) `M₄` `Qt` static read-off.
    -- Same `C₄`, same call: `hC4qt` is the second law returned by
    -- `Basis26.exists_fourthRowWithBasis26LawAndQt`.  Two identifications are needed:
    --   * the row selector is `termTwoFourthRowQtSourceRow hfitQt`, whose
    --     position law is `rfl` per slot once the two window-offset constants
    --     are identified (`Basis26.fourthQtCarrierWindowOffset_eq`);
    --   * `hC4qt` speaks of `physicalRouting.fourthSelectedReadout`, which
    --     cannot appear in a record field, so it is transported to the
    --     carrier-level readout by
    --     `Basis26.RoutingData.fourthSelectedReadout_eq_carrier`.  The two sets
    --     of counts agree definitionally (`HN.carriers.*` reduce to the routing
    --     record's through the transparent `let`s, and `NormalForm.Blocks.rRows`
    --     is an `abbrev` for `n0 + n1 + n2 + n3`), and `Basis26.CountsMatch` is
    --     `Prop`-valued so the alignment proofs are irrelevant.
    fourthRowBasis26QtDisplay := by
      intro _hrRows _hdeltaTail _homega1 _homega2 _hpsi7b _hgamma
      refine ⟨termTwoFourthRowQtSourceRow hfitQt, ?_, ?_⟩
      · intro q
        rw [Basis26.fourthQtCarrierWindowOffset_eq]
        rfl
      · have h := hC4qt
        rw [Basis26.RoutingData.fourthSelectedReadout_eq_carrier
          physicalRouting] at h
        exact h
    -- The vanishing of `n1`/`n2`/`n3`.  The carried
    -- block counts reduce to the routing witness counts through the transparent
    -- `let`s `HNf`/`H`/`Hamb`, where `n1`/`n2`/`n3` are the routing record's
    -- fields; `Basis26.routingData` builds those as the literal `0`, which its
    -- own `hn1`/`hn2`/`hn3` fields record (the numerals are otherwise opaque
    -- here, since `routingData` goes through `Nonempty.some`).
    hn1 := hn1zero
    hn2 := hn2zero
    hn3 := hn3zero }
  -- Second record: install the basis-(26)
  -- selected first-row family together with the transported ambient basis.  The
  -- two go together: with `form18Basis := migratedForm18Basis` the
  -- record's `K₁`/`Qt` read-offs are basis-(26) coordinates, which is exactly
  -- what the basis-(26) family's Kronecker law supplies (and what the form-(18)
  -- family does not).
  obtain ⟨C0g, hC0g, hdispG, hselectedG⟩ :=
    physicalRouting.exists_physicalFirstRow_display prescribedSourceRow
      hPrescribedSourceRowInjective hfr
  -- The same eq.-(26)-adapted fourth row `C₄` is reinstalled on top of the
  -- basis-(26) first row: the two changes touch disjoint rows, so `N4f` and `N4g`
  -- have the same `C 3`.
  let N4g : NormalForm.Positive A :=
    (N.withFirstRow C0g hC0g).withFourthRow C4 hC4rs
  let HNg : NormalForm.Carried A :=
    { carriers := H
      normalForm := N4g
      termOneDim_eq := rfl
      termTwoDim_eq := rfl }
  refine ⟨⟨{ dataAmb with
    HN := HNg
    form18Basis := dataAmb.migratedForm18Basis
    m3MatchedPQCopies := by
      intro T
      have hxrow :
          (((N4g).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T ∈
            (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
        rw [← (N4g).rowSpace_eq 2]
        exact LinearMap.mem_range_self
          (((N4g).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      exact dataAmb.migrated_repr_matchedPQ _ hxrow
    m1StaticPrivateQCopiesZero := by
      intro T slot
      let x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
        (((N4g).C 0 :
            FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
          (Fin i → F2) →ₗ[F2]
            (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      change
        dataAmb.migratedForm18Basis.repr x
            (blockRenaming.symm (Sum.inl
              (cleanKStaticPrivateQIndex g (n0 + n1 + n2 + n3) v deltaTail
                omega1 omega2 gamma gammaBar w psi7b slot))) = 0
      have hxrow :
          x ∈ (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
        rw [← (N4g).rowSpace_eq 0]
        exact LinearMap.mem_range_self
          (((N4g).C 0 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      rcases m3StaticRoutes slot with ⟨mi, _, hQ⟩
      exact
        (congrArg
          (fun coord => dataAmb.migratedForm18Basis.repr x coord) hQ).trans
          (dataAmb.migrated_repr_mixedQ_eq_zero x hxrow mi)
    m3MatchedStaticPQCopies := by
      intro T slot
      have hxrow :
          (((N4g).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T ∈
            (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace := by
        rw [← (N4g).rowSpace_eq 2]
        exact LinearMap.mem_range_self
          (((N4g).C 2 :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2]
              (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T
      exact dataAmb.migrated_repr_matchedStaticPQ _ hxrow slot
    m1FirstRowK1SourceRowDisplay := by
      refine ⟨termOneFirstRowK1SourceRow hRi, ?_, ?_,
        fun k => termOneFirstRowK1SourceRow_val hRi k⟩
      -- The display `hdispG`/`hselectedG` is the basis-(26) coordinate
      -- read-off, so after transporting the form-(18) name through
      -- `form18ToBasis26Index` the two sides agree definitionally.  The `have`s
      -- below only pin `prescribedSourceRow (Sum.inr k)` to its `Sum.elim`
      -- reduct, which `simp` does not do through the `let`.
      · intro T k
        have h :
            physicalRouting.firstSelectedReadout
                ((C0g : (Fin i → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                (Sum.inr k) =
              T (termOneFirstRowK1SourceRow hRi k) := hdispG T (Sum.inr k)
        rw [dataAmb.migratedForm18Basis_repr_apply,
          dataAmb.form18ToBasis26Index_symm_inr,
          dataAmb.liveIndexTransport_clearedK1Target]
        exact h
      · intro k
        have h :
            ((C0g : (Fin i → F2) →ₗ[F2]
                (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
              (Pi.single (termOneFirstRowK1SourceRow hRi k) 1)) =
              physicalRouting.firstSelectedFamily (Sum.inr k) :=
          hselectedG (Sum.inr k)
        rw [dataAmb.migratedForm18Basis_apply,
          dataAmb.form18ToBasis26Index_symm_inr,
          dataAmb.liveIndexTransport_clearedK1Target]
        exact h
    m1FirstRowPhysicalQtSourceRowDisplay := by
      refine ⟨qtSourceRow, ?_, ?_, fun q => rfl⟩
      · intro T q
        rcases q with qPrefix | gammaBarIndex
        · have h :
              physicalRouting.firstSelectedReadout
                  ((C0g : (Fin i → F2) →ₗ[F2]
                    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                  (Sum.inl (Sum.inl qPrefix)) =
                T (qtSourceRow (Sum.inl qPrefix)) :=
            hdispG T (Sum.inl (Sum.inl qPrefix))
          -- `m1QtSourceCoord dataAmb.blockSplitEquiv` is only type-correct at
          -- default transparency, so the rewrite has to happen in a separate
          -- `have` rather than in the goal.
          have hcoord :
              dataAmb.basis26.repr
                  ((C0g : (Fin i → F2) →ₗ[F2]
                    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                  (dataAmb.form18ToBasis26Index
                    (m1QtSourceCoord dataAmb.blockSplitEquiv
                      (Sum.inl qPrefix))) =
                T (qtSourceRow (Sum.inl qPrefix)) := by
            rw [dataAmb.form18ToBasis26Index_m1QtSourceCoord]
            exact h
          exact hcoord
        · have h :
              physicalRouting.firstSelectedReadout
                  ((C0g : (Fin i → F2) →ₗ[F2]
                    (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) T)
                  (Sum.inl (Sum.inr gammaBarIndex)) =
                T (qtSourceRow (Sum.inr gammaBarIndex)) :=
            hdispG T (Sum.inl (Sum.inr gammaBarIndex))
          exact h
      · intro q
        rcases q with qPrefix | gammaBarIndex
        · have h :
              ((C0g : (Fin i → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
                (Pi.single (qtSourceRow (Sum.inl qPrefix)) 1)) =
                physicalRouting.firstSelectedFamily (Sum.inl (Sum.inl qPrefix)) :=
            hselectedG (Sum.inl (Sum.inl qPrefix))
          have hcoord :
              ((C0g : (Fin i → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
                (Pi.single (qtSourceRow (Sum.inl qPrefix)) 1)) =
                dataAmb.migratedForm18Basis
                  (m1QtSourceCoord dataAmb.blockSplitEquiv
                    (Sum.inl qPrefix)) := by
            -- `Basis.reindex` is definitional on `repr` but not on the vectors
            -- themselves, so the vector half must go through the explicit
            -- `migratedForm18Basis_apply` (rewriting a closed term, hence no
            -- motive problem).
            rw [dataAmb.migratedForm18Basis_apply
              (m1QtSourceCoord dataAmb.blockSplitEquiv (Sum.inl qPrefix)),
              dataAmb.form18ToBasis26Index_m1QtSourceCoord]
            exact h
          exact hcoord
        · -- Re-introduce the `GammaBar` slot at the raw counts: `rcases` gives
          -- it at `HNg.carriers.gammaBar`, which is only defeq at default
          -- transparency and would make every rewrite target below ill-typed.
          obtain ⟨gammaBarIndex, rfl⟩ :
              ∃ gb : Fin gammaBar, gb = gammaBarIndex := ⟨gammaBarIndex, rfl⟩
          have h :
              ((C0g : (Fin i → F2) →ₗ[F2]
                  (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
                (Pi.single (qtSourceRow (Sum.inr gammaBarIndex)) 1)) =
                physicalRouting.firstSelectedFamily
                  (Sum.inl (Sum.inr gammaBarIndex)) :=
            hselectedG (Sum.inl (Sum.inr gammaBarIndex))
          -- Here the correction is not vacuous: `GammaBar` is not a basis-(26)
          -- atom.  Transport the basis-(26)-indexed correction onto
          -- the form-(18) names through `form18ToBasis26Index`.
          have hfamily :
              ∀ s : M1NonGammaSelectedIndex n2 deltaTail omega1 omega2 v sigma1
                sigma2 phi5 phi6 psi7a d0Right delta1,
                dataAmb.form18ToBasis26Index
                    (m1NonGammaSourceCoord (n0 := n0) (n1 := n1) (n3 := n3)
                      (sigma3 := sigma3) (sigma4 := sigma4) blockRenaming s) =
                  physicalRouting.genuineSelectedIndex s := by
            intro s
            rcases s with qPrefix' | k'
            · exact dataAmb.form18ToBasis26Index_m1QtSourceCoord qPrefix'
            · -- Elaborate the `K₁` target at the record's counts, so that the
              -- rewrite target is type-correct at `implicit` transparency.
              exact
                (dataAmb.form18ToBasis26Index_symm_inr
                  (eq29ClearedK1Target k')).trans
                  (congrArg Sum.inr
                    (dataAmb.liveIndexTransport_clearedK1Target k'))
          have hcorr :
              physicalRouting.firstSelectedFamily
                  (Sum.inl (Sum.inr gammaBarIndex)) =
                m1GammaBarInstalledRow dataAmb.migratedForm18Basis
                  (n0 := n0) (n1 := n1) (n3 := n3)
                  (sigma3 := sigma3) (sigma4 := sigma4) blockRenaming
                  (Basis26.physicalPureLeftVector
                    (NormalForm.ambientBasis A hnormal hPairDis hUsup)
                    (Basis26.source A hPairDis).finePartition
                    (Sum.inr
                      (Fin.cast basisAlign.gammaBar_eq gammaBarIndex))) := by
            rw [m1GammaBarInstalledRow, Basis26.NormalForm.migratedForm18Basis,
              selectedCorrection_reindex, Equiv.symm_symm,
              selectedCorrection_congr _ hfamily]
            simp only [Basis26.RoutingData.firstSelectedFamily,
              Basis26.RoutingData.genuineSelectedGammaBarRow,
              Basis26.finalPureLeftAmbientVector,
              Basis26.physicalPureLeftVector, Module.Basis.repr_symm_apply,
              Finsupp.linearCombination_embDomain, Function.Embedding.coe_trans]
          exact h.trans hcorr }, rfl⟩⟩

end

end Grassmann.Pseudorandom
