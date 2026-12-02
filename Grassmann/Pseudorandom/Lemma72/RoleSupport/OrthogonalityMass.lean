import Grassmann.Pseudorandom.Lemma72.Kernel.TransportedFixedFiberCharacters

/-!
# Lemma 7.2 role-support orthogonality mass

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs `M₁`
with `M₃`.  The eleven *roles* are the frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of
equation (29), grouped as shared `(W, Y, D)`, left `(Q, N, P, T)` and residual `(Z, B, S, X)`.
This file gives the eleven-role orthogonality product in transported anchor/difference
coordinates (each pair of live assignments replaced by an anchor and a difference), and the
eleven primal role equations `termOneRoleSupport` with their orthogonality mass and support
indicator: the shared readouts of the `M₁` and `M₃` assignments agree, and the left and residual
readouts vanish.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- After the anchor/difference change of variables, the eleven semantic role
supports are the signed sum of the transported complete raw characters of the
two difference assignments.  This retains the raw static characters needed
for the final common-prefix reindex. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_transportedDifferences
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstDifference thirdDifference :
      HVertex data.source.simultaneousLiveIndex V) :
    termOneRoleOrthogonalityProduct
        (tupleLinearMapAction (Basis26.FirstRow.k1Map data) firstDifference)
        (tupleLinearMapAction
          (Basis26.ThirdRow.k3Map data) thirdDifference) =
      ∑ shared : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1,
            hCharacter B
                (MainTheorem.Eq30.transportedFirstRoleFrequency
                  data hnormal shared left)
                ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
                  (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                    data hnormal firstDifference)) *
              hCharacter B
                (MainTheorem.Eq30.transportedThirdRoleFrequency
                  data hnormal shared residual)
                ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
                  (MainTheorem.Eq30.semanticLiveRawSplitAssignment
                    data hnormal thirdDifference)) := by
  let firstStatic : HVertex (data.source.simultaneousStaticIndex A) V := 0
  let thirdStatic : HVertex (data.source.simultaneousStaticIndex A) V := 0
  let firstEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal firstStatic
  let thirdEquiv := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal thirdStatic
  let firstAnchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal firstStatic := firstEquiv 0
  let thirdAnchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal thirdStatic := thirdEquiv 0
  let firstCompanion :=
    firstEquiv (firstEquiv.symm firstAnchor + firstDifference)
  let thirdCompanion :=
    thirdEquiv (thirdEquiv.symm thirdAnchor + thirdDifference)
  have hsum :=
    MainTheorem.Eq30.sum_fixedFiberRawRolePairCharacter_eq_orthogonality
      data hnormal B hB firstStatic thirdStatic
        firstAnchor firstCompanion thirdAnchor thirdCompanion
  dsimp only at hsum
  rw [MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion_liveSum
    data hnormal firstStatic firstAnchor firstDifference] at hsum
  rw [MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion_liveSum
    data hnormal thirdStatic thirdAnchor thirdDifference] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro shared _
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro residual _
  unfold MainTheorem.Eq30.fixedFiberRawRolePairCharacter
  rw [MainTheorem.Eq30.rawAnchor_add_companion_eq_rawDifference
    data hnormal firstStatic firstAnchor firstDifference]
  rw [MainTheorem.Eq30.rawAnchor_add_companion_eq_rawDifference
    data hnormal thirdStatic thirdAnchor thirdDifference]

/-- The fixed-static four-fiber kernel: the average over four split fibers (two over
`firstStatic`, two over `thirdStatic`) of the product of the four row-0/row-2 split row
factors (the factors of `M₁` and `M₃`) with the sum, over shared, left and residual roles, of
the raw role pair character `fixedFiberRawRolePairCharacter`. -/
noncomputable def MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  Probability.avg (fun first₁ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic =>
    Probability.avg (fun third₁ :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal thirdStatic =>
      Probability.avg (fun first₂ :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun third₂ :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          termOneD1CommonAmbientSplitRowFactor
                  data F 0 first₁.1.1 first₁.1.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 0 first₂.1.1 first₂.1.2 *
              (termOneD1CommonAmbientSplitRowFactor
                  data F 2 third₁.1.1 third₁.1.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 2 third₂.1.1 third₂.1.2) *
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
              ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6,
                ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.psi7a data.HN.carriers.delta1,
                  MainTheorem.Eq30.fixedFiberRawRolePairCharacter
                    data hnormal B firstStatic thirdStatic
                    first₁ first₂ third₁ third₂ shared left residual))))

/-- The fixed-static four-fiber kernel written in anchor/difference coordinates: each pair of
fibers is replaced by an anchor fiber and a live difference, the second fiber being the
anchor translated by `semanticLiveRawSplitAssignment` of the difference, and the role sum is
written with the transported role frequencies. It is a separate definition so that
`rawFixedStaticFourFiberRoleKernel_eq_anchorDifferences` elaborates quickly. -/
noncomputable def MainTheorem.Eq30.rawFixedStaticFourFiberAnchorDifferenceKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  Probability.avg (fun firstAnchor :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic =>
    Probability.avg (fun thirdAnchor :
        MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
          data hnormal thirdStatic =>
      Probability.avg (fun firstDifference :
          HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun thirdDifference :
            HVertex data.source.simultaneousLiveIndex V =>
          let firstTranslation :=
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal firstDifference
          let thirdTranslation :=
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal thirdDifference
          termOneD1CommonAmbientSplitRowFactor
                  data F 0 firstAnchor.1.1 firstAnchor.1.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 0
                    (firstAnchor.1 + firstTranslation).1
                    (firstAnchor.1 + firstTranslation).2 *
              (termOneD1CommonAmbientSplitRowFactor
                    data F 2 thirdAnchor.1.1 thirdAnchor.1.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 2
                    (thirdAnchor.1 + thirdTranslation).1
                    (thirdAnchor.1 + thirdTranslation).2) *
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.d0Right,
              ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                    data.HN.carriers.psi7a data.HN.carriers.delta1
                    data.HN.carriers.phi5 data.HN.carriers.phi6,
                ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                      data.HN.carriers.sigma3 data.HN.carriers.sigma4
                      data.HN.carriers.psi7a data.HN.carriers.delta1,
                  hCharacter B
                      (MainTheorem.Eq30.transportedFirstRoleFrequency
                        data hnormal shared left)
                      ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
                        firstTranslation) *
                    hCharacter B
                      (MainTheorem.Eq30.transportedThirdRoleFrequency
                        data hnormal shared residual)
                      ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
                        thirdTranslation)))))

/-- The fixed-static four-fiber kernel in the exact anchor/difference and
transported-character coordinates needed by the final Lemma 7.2 batch
reindex. -/
theorem MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel_eq_anchorDifferences
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V) :
    MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel
        data hnormal B F firstStatic thirdStatic =
      MainTheorem.Eq30.rawFixedStaticFourFiberAnchorDifferenceKernel
        data hnormal B F firstStatic thirdStatic := by
  unfold MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel
    MainTheorem.Eq30.rawFixedStaticFourFiberAnchorDifferenceKernel
  rw [MainTheorem.Eq30.avg_four_rawSplitFibers_eq_anchorDifferences
    data hnormal firstStatic thirdStatic]
  simp_rw [MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion
    data hnormal]
  simp_rw [MainTheorem.Eq30.sum_fixedFiberRawRolePairCharacter_eq_orthogonality
    data hnormal B hB]
  simp_rw [
    MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion_liveSum
      data hnormal]
  simp_rw [
    MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_transportedDifferences
      data hnormal B hB]

/-- The eleven primal equations imposed by the complete Term₁ role sum: the `Y1`, `Y2` and
`P0''` readouts of the M₁ assignment `first` agree with the `A1`, `A2` and `PQ0''` readouts
of the M₃ assignment `third`, and the `P0`, `P1`, `Y5`, `Y6` readouts of `first` and the
`A3`, `A4`, `PQ0`, `PQ1` readouts of `third` vanish. -/
def MainTheorem.Eq30.termOneRoleSupport
    {V : Type v} [Zero V] [Add V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) : Prop :=
  (fun i => first (eq29ClearedK1_Y1 i)) =
      (fun i => third (eq29ClearedK3_A1 i)) ∧
    (fun i => first (eq29ClearedK1_Y2 i)) =
      (fun i => third (eq29ClearedK3_A2 i)) ∧
    (fun i => first (eq29ClearedK1_P0pp i)) =
      (fun i => third (eq29ClearedK3_PQ0pp i)) ∧
    (fun i => first (eq29ClearedK1_P0 i)) = 0 ∧
    (fun i => first (eq29ClearedK1_P1 i)) = 0 ∧
    (fun i => first (eq29ClearedK1_Y5 i)) = 0 ∧
    (fun i => first (eq29ClearedK1_Y6 i)) = 0 ∧
    (fun i => third (eq29ClearedK3_A3 i)) = 0 ∧
    (fun i => third (eq29ClearedK3_A4 i)) = 0 ∧
    (fun i => third (eq29ClearedK3_PQ0 i)) = 0 ∧
    (fun i => third (eq29ClearedK3_PQ1 i)) = 0

/-- The mass of the complete eleven-role projector: `termOneRoleOrthogonalityProduct`
evaluated at the zero assignments. By `termOneRoleOrthogonalityProduct_eq_supportIndicator`
the product at any assignment is this mass times the support indicator. -/
noncomputable def MainTheorem.Eq30.termOneRoleOrthogonalityMass
    (V : Type v) [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) : ℝ :=
  termOneRoleOrthogonalityProduct
    (0 : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (0 : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V)

/-- The `0/1` indicator of the eleven primal Term₁ role equations `termOneRoleSupport`. -/
noncomputable def MainTheorem.Eq30.termOneRoleSupportIndicator
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) : ℝ := by
  classical
  exact if MainTheorem.Eq30.termOneRoleSupport first third then 1 else 0

/-- The complete role projector has nonzero normalization mass. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityMass_ne_zero
    (V : Type v) [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    MainTheorem.Eq30.termOneRoleOrthogonalityMass V sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 ≠ 0 := by
  classical
  unfold MainTheorem.Eq30.termOneRoleOrthogonalityMass
    termOneRoleOrthogonalityProduct
  repeat' apply mul_ne_zero
  all_goals simp
  all_goals rfl

/-- The eleven-role projector has the same normalization before and after
replacing the basis-(26) block counts of `data.source` by the matching counts of
`data.HN.carriers`. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityMass_source_eq_normalForm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (V : Type v) [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] :
    MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1 := by
  rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
    data.countsMatch.sigma3_eq, data.countsMatch.sigma4_eq,
    data.countsMatch.phi5_eq, data.countsMatch.phi6_eq,
    data.countsMatch.psi7a_eq, data.countsMatch.d0Right_eq,
    data.countsMatch.delta1_eq]

/-- Nonvanishing of the complete eleven-role support identifies the three
shared `(W,Y,D)` readouts on the M₁ and M₃ sides.  These are the primal shared
coordinates retained by the Lemma 7.2 supported reindex. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_sharedReadouts
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V)
    (hsupport : termOneRoleOrthogonalityProduct first third ≠ 0) :
    (fun i => first (eq29ClearedK1_Y1 i)) =
        (fun i => third (eq29ClearedK3_A1 i)) ∧
      (fun i => first (eq29ClearedK1_Y2 i)) =
        (fun i => third (eq29ClearedK3_A2 i)) ∧
      (fun i => first (eq29ClearedK1_P0pp i)) =
        (fun i => third (eq29ClearedK3_PQ0pp i)) := by
  have hWmass :
      characterZeroMass (fun i => first (eq29ClearedK1_Y1 i) +
        third (eq29ClearedK3_A1 i)) ≠ 0 := by
    intro hzero
    apply hsupport
    unfold termOneRoleOrthogonalityProduct
    rw [hzero]
    simp
  have hYmass :
      characterZeroMass (fun i => first (eq29ClearedK1_Y2 i) +
        third (eq29ClearedK3_A2 i)) ≠ 0 := by
    intro hzero
    apply hsupport
    unfold termOneRoleOrthogonalityProduct
    rw [hzero]
    simp
  have hDmass :
      characterZeroMass (fun i => first (eq29ClearedK1_P0pp i) +
        third (eq29ClearedK3_PQ0pp i)) ≠ 0 := by
    intro hzero
    apply hsupport
    unfold termOneRoleOrthogonalityProduct
    rw [hzero]
    simp
  have hWzero :
      (fun i => first (eq29ClearedK1_Y1 i) +
        third (eq29ClearedK3_A1 i)) = 0 := by
    by_contra hne
    apply hWmass
    simp [characterZeroMass, hne]
  have hYzero :
      (fun i => first (eq29ClearedK1_Y2 i) +
        third (eq29ClearedK3_A2 i)) = 0 := by
    by_contra hne
    apply hYmass
    simp [characterZeroMass, hne]
  have hDzero :
      (fun i => first (eq29ClearedK1_P0pp i) +
        third (eq29ClearedK3_PQ0pp i)) = 0 := by
    by_contra hne
    apply hDmass
    simp [characterZeroMass, hne]
  constructor
  · funext i
    have h := congrFun hWzero i
    change first (eq29ClearedK1_Y1 i) +
      third (eq29ClearedK3_A1 i) = 0 at h
    calc
      first (eq29ClearedK1_Y1 i) =
          first (eq29ClearedK1_Y1 i) + 0 := by rw [add_zero]
      _ = first (eq29ClearedK1_Y1 i) +
          (third (eq29ClearedK3_A1 i) +
            third (eq29ClearedK3_A1 i)) := by
        rw [add_self_eq_zero_of_f2]
      _ = (first (eq29ClearedK1_Y1 i) +
            third (eq29ClearedK3_A1 i)) +
          third (eq29ClearedK3_A1 i) := by abel
      _ = third (eq29ClearedK3_A1 i) := by rw [h, zero_add]
  constructor
  · funext i
    have h := congrFun hYzero i
    change first (eq29ClearedK1_Y2 i) +
      third (eq29ClearedK3_A2 i) = 0 at h
    calc
      first (eq29ClearedK1_Y2 i) =
          first (eq29ClearedK1_Y2 i) + 0 := by rw [add_zero]
      _ = first (eq29ClearedK1_Y2 i) +
          (third (eq29ClearedK3_A2 i) +
            third (eq29ClearedK3_A2 i)) := by
        rw [add_self_eq_zero_of_f2]
      _ = (first (eq29ClearedK1_Y2 i) +
            third (eq29ClearedK3_A2 i)) +
          third (eq29ClearedK3_A2 i) := by abel
      _ = third (eq29ClearedK3_A2 i) := by rw [h, zero_add]
  · funext i
    have h := congrFun hDzero i
    change first (eq29ClearedK1_P0pp i) +
      third (eq29ClearedK3_PQ0pp i) = 0 at h
    calc
      first (eq29ClearedK1_P0pp i) =
          first (eq29ClearedK1_P0pp i) + 0 := by rw [add_zero]
      _ = first (eq29ClearedK1_P0pp i) +
          (third (eq29ClearedK3_PQ0pp i) +
            third (eq29ClearedK3_PQ0pp i)) := by
        rw [add_self_eq_zero_of_f2]
      _ = (first (eq29ClearedK1_P0pp i) +
            third (eq29ClearedK3_PQ0pp i)) +
          third (eq29ClearedK3_PQ0pp i) := by abel
      _ = third (eq29ClearedK3_PQ0pp i) := by rw [h, zero_add]

/-- Nonvanishing of the complete eleven-role support kills precisely the four
M₁-private and four M₃-residual readouts.  Together with
`termOneRoleOrthogonalityProduct_nonzero_sharedReadouts`, this is the full
primal role-support projection used by the Lemma 7.2 batch reindex. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_nonzero_privateResidual
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V)
    (hsupport : termOneRoleOrthogonalityProduct first third ≠ 0) :
    (fun i => first (eq29ClearedK1_P0 i)) = 0 ∧
      (fun i => first (eq29ClearedK1_P1 i)) = 0 ∧
      (fun i => first (eq29ClearedK1_Y5 i)) = 0 ∧
      (fun i => first (eq29ClearedK1_Y6 i)) = 0 ∧
      (fun i => third (eq29ClearedK3_A3 i)) = 0 ∧
      (fun i => third (eq29ClearedK3_A4 i)) = 0 ∧
      (fun i => third (eq29ClearedK3_PQ0 i)) = 0 ∧
      (fun i => third (eq29ClearedK3_PQ1 i)) = 0 := by
  have zero_of_mass_ne_zero {I : Type}
      [Fintype I] [DecidableEq I] (x : I → V)
      (h : characterZeroMass x ≠ 0) : x = 0 := by
    by_contra hne
    apply h
    simp [characterZeroMass, hne]
  unfold termOneRoleOrthogonalityProduct at hsupport
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hPQ1⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hPQ0⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hA4⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hA3⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hY6⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hY5⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨hsupport, hP1⟩
  rcases ne_zero_and_ne_zero_of_mul hsupport with ⟨_, hP0⟩
  exact ⟨
    zero_of_mass_ne_zero _ hP0,
    zero_of_mass_ne_zero _ hP1,
    zero_of_mass_ne_zero _ hY5,
    zero_of_mass_ne_zero _ hY6,
    zero_of_mass_ne_zero _ hA3,
    zero_of_mass_ne_zero _ hA4,
    zero_of_mass_ne_zero _ hPQ0,
    zero_of_mass_ne_zero _ hPQ1⟩

/-- The complete signed role sum is its fixed Fourier mass times the
indicator of the eleven primal equations. This is the form used in the final
reindexing of the phase space in TR18-006 Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneRoleOrthogonalityProduct_eq_supportIndicator
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first : Eq29.ClearedK1Index
      sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third : Eq29.ClearedK3Index
      sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 → V) :
    termOneRoleOrthogonalityProduct first third =
      MainTheorem.Eq30.termOneRoleOrthogonalityMass V sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1 *
        MainTheorem.Eq30.termOneRoleSupportIndicator first third := by
  classical
  unfold MainTheorem.Eq30.termOneRoleSupportIndicator
  by_cases hsupport : MainTheorem.Eq30.termOneRoleSupport first third
  · rw [ite_eq_left hsupport, mul_one]
    rcases hsupport with
      ⟨hW, hY, hD, hP0, hP1, hY5, hY6, hA3, hA4, hPQ0, hPQ1⟩
    have hWzero :
        (fun i => first (eq29ClearedK1_Y1 i) +
          third (eq29ClearedK3_A1 i)) = 0 := by
      funext i
      rw [congrFun hW i]
      exact add_self_eq_zero_of_f2 _
    have hYzero :
        (fun i => first (eq29ClearedK1_Y2 i) +
          third (eq29ClearedK3_A2 i)) = 0 := by
      funext i
      rw [congrFun hY i]
      exact add_self_eq_zero_of_f2 _
    have hDzero :
        (fun i => first (eq29ClearedK1_P0pp i) +
          third (eq29ClearedK3_PQ0pp i)) = 0 := by
      funext i
      rw [congrFun hD i]
      exact add_self_eq_zero_of_f2 _
    unfold MainTheorem.Eq30.termOneRoleOrthogonalityMass
    unfold termOneRoleOrthogonalityProduct
    simp [hWzero, hYzero, hDzero, hP0, hP1, hY5, hY6, hA3, hA4,
      hPQ0, hPQ1]
    rfl
  · rw [ite_eq_right hsupport, mul_zero]
    by_contra hnonzero
    unfold termOneRoleOrthogonalityProduct at hnonzero
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hPQ1mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hPQ0mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hA4mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hA3mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hY6mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hY5mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hP1mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hP0mass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hnonzero, hDmass⟩
    rcases ne_zero_and_ne_zero_of_mul hnonzero with ⟨hWmass, hYmass⟩
    have hWzero :
        (fun i : Fin sigma1 => first (eq29ClearedK1_Y1 i) +
          third (eq29ClearedK3_A1 i)) = 0 := by
      by_contra hne
      apply hWmass
      simp [characterZeroMass, hne]
    have hYzero :
        (fun i : Fin sigma2 => first (eq29ClearedK1_Y2 i) +
          third (eq29ClearedK3_A2 i)) = 0 := by
      by_contra hne
      apply hYmass
      simp [characterZeroMass, hne]
    have hDzero :
        (fun i : Fin d0Right => first (eq29ClearedK1_P0pp i) +
          third (eq29ClearedK3_PQ0pp i)) = 0 := by
      by_contra hne
      apply hDmass
      simp [characterZeroMass, hne]
    have hP0 : (fun i : Fin psi7a => first (eq29ClearedK1_P0 i)) = 0 := by
      by_contra hne
      apply hP0mass
      simp [characterZeroMass, hne]
    have hP1 : (fun i : Fin delta1 => first (eq29ClearedK1_P1 i)) = 0 := by
      by_contra hne
      apply hP1mass
      simp [characterZeroMass, hne]
    have hY5 : (fun i : Fin phi5 => first (eq29ClearedK1_Y5 i)) = 0 := by
      by_contra hne
      apply hY5mass
      simp [characterZeroMass, hne]
    have hY6 : (fun i : Fin phi6 => first (eq29ClearedK1_Y6 i)) = 0 := by
      by_contra hne
      apply hY6mass
      simp [characterZeroMass, hne]
    have hA3 : (fun i : Fin sigma3 => third (eq29ClearedK3_A3 i)) = 0 := by
      by_contra hne
      apply hA3mass
      simp [characterZeroMass, hne]
    have hA4 : (fun i : Fin sigma4 => third (eq29ClearedK3_A4 i)) = 0 := by
      by_contra hne
      apply hA4mass
      simp [characterZeroMass, hne]
    have hPQ0 : (fun i : Fin psi7a => third (eq29ClearedK3_PQ0 i)) = 0 := by
      by_contra hne
      apply hPQ0mass
      simp [characterZeroMass, hne]
    have hPQ1 : (fun i : Fin delta1 => third (eq29ClearedK3_PQ1 i)) = 0 := by
      by_contra hne
      apply hPQ1mass
      simp [characterZeroMass, hne]
    have hW :
        (fun i => first (eq29ClearedK1_Y1 i)) =
          (fun i => third (eq29ClearedK3_A1 i)) := by
      funext i
      have h := congrFun hWzero i
      change first (eq29ClearedK1_Y1 i) +
        third (eq29ClearedK3_A1 i) = 0 at h
      calc
        first (eq29ClearedK1_Y1 i) =
            first (eq29ClearedK1_Y1 i) + 0 := by rw [add_zero]
        _ = first (eq29ClearedK1_Y1 i) +
            (third (eq29ClearedK3_A1 i) +
              third (eq29ClearedK3_A1 i)) := by
          rw [add_self_eq_zero_of_f2]
        _ = (first (eq29ClearedK1_Y1 i) +
              third (eq29ClearedK3_A1 i)) +
            third (eq29ClearedK3_A1 i) := by ac_rfl
        _ = third (eq29ClearedK3_A1 i) := by rw [h, zero_add]
    have hY :
        (fun i => first (eq29ClearedK1_Y2 i)) =
          (fun i => third (eq29ClearedK3_A2 i)) := by
      funext i
      have h := congrFun hYzero i
      change first (eq29ClearedK1_Y2 i) +
        third (eq29ClearedK3_A2 i) = 0 at h
      calc
        first (eq29ClearedK1_Y2 i) =
            first (eq29ClearedK1_Y2 i) + 0 := by rw [add_zero]
        _ = first (eq29ClearedK1_Y2 i) +
            (third (eq29ClearedK3_A2 i) +
              third (eq29ClearedK3_A2 i)) := by
          rw [add_self_eq_zero_of_f2]
        _ = (first (eq29ClearedK1_Y2 i) +
              third (eq29ClearedK3_A2 i)) +
            third (eq29ClearedK3_A2 i) := by ac_rfl
        _ = third (eq29ClearedK3_A2 i) := by rw [h, zero_add]
    have hD :
        (fun i => first (eq29ClearedK1_P0pp i)) =
          (fun i => third (eq29ClearedK3_PQ0pp i)) := by
      funext i
      have h := congrFun hDzero i
      change first (eq29ClearedK1_P0pp i) +
        third (eq29ClearedK3_PQ0pp i) = 0 at h
      calc
        first (eq29ClearedK1_P0pp i) =
            first (eq29ClearedK1_P0pp i) + 0 := by rw [add_zero]
        _ = first (eq29ClearedK1_P0pp i) +
            (third (eq29ClearedK3_PQ0pp i) +
              third (eq29ClearedK3_PQ0pp i)) := by
          rw [add_self_eq_zero_of_f2]
        _ = (first (eq29ClearedK1_P0pp i) +
              third (eq29ClearedK3_PQ0pp i)) +
            third (eq29ClearedK3_PQ0pp i) := by ac_rfl
        _ = third (eq29ClearedK3_PQ0pp i) := by rw [h, zero_add]
    apply hsupport
    exact ⟨hW, hY, hD, hP0, hP1, hY5, hY6, hA3, hA4, hPQ0, hPQ1⟩


end Grassmann.Pseudorandom
