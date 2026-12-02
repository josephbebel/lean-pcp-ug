import Grassmann.Pseudorandom.Lemma72.RoleSupport.K1SourceResidual

/-!
# Lemma 7.2: paper frequency roles versus normal-form roles

In the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the `Term₁` frequencies of equation (30) are split into
the eleven blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29). This file gives the
equivalence `MainTheorem.Eq30.termOnePaperRolesEquivNormalForm` between the paper's eleven blocks
and the role triples `(shared, left, residual)` (shared `(W, Y, D)`, left `(Q, N, P, T)`,
residual `(Z, B, S, X)`) indexed by the normal-form counts, and uses it to reindex the Term₁ role
sums and the role-character orthogonality sums.  `K₁` and `K₃` are the blocks of inputs of `λ₁`
and `λ₃` that are Fourier-expanded in §7.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The equivalence between the paper's eleven Term₁ frequency blocks
(`Eq29.PaperFrequency.Product`, including the `S+Q` and `X+N` shears) and the role triples
`(shared, left, residual)` indexed by the normal-form counts. This is the signed change of
variables applied before any character-orthogonality sum in Lemma 7.2. -/
@[irreducible] noncomputable def
    MainTheorem.Eq30.termOnePaperRolesEquivNormalForm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count ≃
      Eq29.ClearedFrequency.TermOneShared V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right ×
        (Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1) :=
  (Eq29.PaperFrequency.productEquivTermOneRoles V
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count).trans
      (Equiv.prodCongr
        (MainTheorem.Eq30.sharedCountEquiv data V)
        (Equiv.prodCongr
          (MainTheorem.Eq30.leftCountEquiv data V)
          (MainTheorem.Eq30.residualCountEquiv data V)))

theorem MainTheorem.Eq30.termOnePaperRolesEquivNormalForm_shared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.sharedCountEquiv data V).symm
        (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm data paper).1 =
      (Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count paper).1 := by
  rw [MainTheorem.Eq30.termOnePaperRolesEquivNormalForm]
  simp

theorem MainTheorem.Eq30.termOnePaperRolesEquivNormalForm_left
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.leftCountEquiv data V).symm
        (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm data paper).2.1 =
      (Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count paper).2.1 := by
  rw [MainTheorem.Eq30.termOnePaperRolesEquivNormalForm]
  simp

theorem MainTheorem.Eq30.termOnePaperRolesEquivNormalForm_residual
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    (MainTheorem.Eq30.residualCountEquiv data V).symm
        (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm data paper).2.2 =
      (Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count paper).2.2 := by
  rw [MainTheorem.Eq30.termOnePaperRolesEquivNormalForm]
  simp

/-- With the residual role set to zero, the K1 source of the reindexed paper roles is the first
component of `kSourceFourOfProduct`: the residual role does not enter K1, as in Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneK1SourceOfPaperRoles_zeroResidual
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (paper : Eq29.PaperFrequency.Product V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.PaperFrequency.termOneK1SourceOfRoles
        (Eq29.PaperFrequency.productEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          paper).1
        (Eq29.PaperFrequency.productEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          paper).2.1
        ({ Z := 0, B := 0, S := 0, X := 0 } :
          Eq29.PaperFrequency.TermOneResidual V
            sigma3 sigma4 psi7a delta1) =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 := by
  rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).1
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).2.1
    ({ Z := 0, B := 0, S := 0, X := 0 } :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).2.2]
  unfold Eq29.PaperFrequency.termOneK1SourceOfRoles
  rw [(Eq29.PaperFrequency.productEquivTermOneRoles V
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm_apply_apply]

/-- With the private-left role set to zero, the K3 source of the reindexed paper roles is the
third component of `kSourceFourOfProduct`: the left role does not enter K3, as in Lemma 7.2. -/
theorem MainTheorem.Eq30.termOneK3SourceOfPaperRoles_zeroLeft
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (paper : Eq29.PaperFrequency.Product V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
    Eq29.PaperFrequency.termOneK3SourceOfRoles
        (Eq29.PaperFrequency.productEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          paper).1
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
        (Eq29.PaperFrequency.productEquivTermOneRoles V
          sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
          paper).2.2 =
      (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 := by
  rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).1
    ({ Q := 0, N := 0, P := 0, T := 0 } :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).2.1
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 paper).2.2]
  unfold Eq29.PaperFrequency.termOneK3SourceOfRoles
  rw [(Eq29.PaperFrequency.productEquivTermOneRoles V
    sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1).symm_apply_apply]

/-- The triple sum of a weight over the shared, left and residual Term₁ roles equals its sum over
the paper's eleven-block frequencies `Eq29.PaperFrequency.Product`, transported by
`termOnePaperRolesEquivNormalForm`. The `S+Q` and `X+N` shears are thus applied before any role
character is summed by orthogonality. -/
theorem MainTheorem.Eq30.sum_termOneNormalRoles_eq_sum_paperRoles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (weight :
      Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right →
        Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6 →
          Eq29.PaperFrequency.TermOneResidual V
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.psi7a data.HN.carriers.delta1 → ℝ) :
    (∑ shared, ∑ left, ∑ residual, weight shared left residual) =
      ∑ paper : Eq29.PaperFrequency.Product V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count,
        weight
          (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm
            data paper).1
          (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm
            data paper).2.1
          (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm
            data paper).2.2 := by
  let roleWeight := fun roles :
      Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
        (Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6 ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1) =>
    weight roles.1 roles.2.1 roles.2.2
  calc
    _ = ∑ roles, roleWeight roles := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro shared _
      rw [Fintype.sum_prod_type]
    _ = _ :=
      (Equiv.sum_comp
        (MainTheorem.Eq30.termOnePaperRolesEquivNormalForm data (V := V))
        roleWeight).symm

/-- The role sum of `paperFixedRolesStaticCorrelation` in Lemma 7.2. Expanding both squares into
pairs of live assignments and summing the role characters and the K3-complement characters by
orthogonality, it equals the average over shared-prefix pairs and four live assignments of the
four split row factors, times `termOneD1RoleOrthogonalityProduct` of the two sums and the
zero-mass indicator of the K3-complement readout. -/
theorem MainTheorem.Eq30.sum_paperFixedRolesStaticCorrelation_eq_supportedPhase
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right,
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6,
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1,
          MainTheorem.Eq30.paperFixedRolesStaticCorrelation data hb B F shared left residual) =
      Probability.avg (fun pair : FullSharedPrefixPair
          (termOneD1StaticPrefixTailKernelEquiv (V := V) data hb) =>
        Probability.avg (fun firstLive : HVertex (termOneD1LiveIndex data) V =>
          Probability.avg (fun thirdLive : HVertex (termOneD1LiveIndex data) V =>
            Probability.avg (fun firstCompanion :
                HVertex (termOneD1LiveIndex data) V =>
              Probability.avg (fun thirdCompanion :
                  HVertex (termOneD1LiveIndex data) V =>
                termOneD1CommonAmbientSplitRowFactor
                        data F 0 pair.1.1 firstLive *
                      termOneD1CommonAmbientSplitRowFactor
                        data F 0 pair.1.1 firstCompanion *
                    (termOneD1CommonAmbientSplitRowFactor
                        data F 2 pair.1.2 thirdLive *
                      termOneD1CommonAmbientSplitRowFactor
                        data F 2 pair.1.2 thirdCompanion) *
                  (termOneD1RoleOrthogonalityProduct data
                      (firstLive + firstCompanion)
                      (thirdLive + thirdCompanion) *
                    characterZeroMass
                      (termOneD1K3ComplementReadout data
                        (thirdLive + thirdCompanion)))))))) := by
  classical
  unfold MainTheorem.Eq30.paperFixedRolesStaticCorrelation
  simp_rw [fixedStaticFirstCoefficient_eq_liveCoeff data hb B F]
  simp_rw [fourierCoeff_sq_eq_assignmentPairAverage B]
  simp_rw [← avg_avg_mul_separable]
  simp_rw [← Probability.avg_sum_comm]
  have regroup (a b c d x y : ℝ) :
      a * b * x * (c * d * y) = a * b * (c * d) * (x * y) := by
    ring
  simp_rw [regroup]
  simp_rw [← Finset.mul_sum]
  simp_rw [
    sum_termOneD1RoleComplementCharacters_eq_orthogonalityProduct
      data B hB]

/-- The eleven-role orthogonality sum indexed by the paper's frequency type
`Eq29.PaperFrequency.Product` instead of the triple `(shared, left, residual)`: the sum over paper
frequencies of the product of the K1 and K3 source characters is
`termOneRoleOrthogonalityProduct first third`.

This is the image of `sum_termOneRolePairCharacter_eq_orthogonalityProduct` under
`productEquivTermOneRoles`, in the indexing produced by
`sum_termOneNormalRoles_eq_sum_paperRoles`. -/
theorem MainTheorem.Eq30.sum_paperProductRolePairCharacter_eq_orthogonalityProduct
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    (∑ paper : Eq29.PaperFrequency.Product V sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1,
      hCharacter B (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 first *
        hCharacter B
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 third) =
      termOneRoleOrthogonalityProduct first third := by
  classical
  let e :=
    Eq29.PaperFrequency.productEquivTermOneRoles V sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1
  let roleWeight : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2
        d0Right ×
      (Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) →
      ℝ := fun roles =>
    hCharacter B
        (Eq29.PaperFrequency.termOneK1SourceOfRoles
          roles.1 roles.2.1 roles.2.2) first *
      hCharacter B
        (Eq29.PaperFrequency.termOneK3SourceOfRoles
          roles.1 roles.2.1 roles.2.2) third
  have hpointwise (paper : Eq29.PaperFrequency.Product V sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1) :
      hCharacter B (Eq29.PaperFrequency.kSourceFourOfProduct paper).1 first *
          hCharacter B
            (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.1 third =
        roleWeight (e paper) := by
    simp only [roleWeight, e, Eq29.PaperFrequency.termOneK1SourceOfRoles,
      Eq29.PaperFrequency.termOneK3SourceOfRoles, Prod.mk.eta,
      Equiv.symm_apply_apply]
  calc
    _ = ∑ paper, roleWeight (e paper) := by
      exact Finset.sum_congr rfl (fun paper _ => hpointwise paper)
    _ = ∑ roles, roleWeight roles := Equiv.sum_comp e roleWeight
    _ = ∑ shared, ∑ left, ∑ residual,
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              shared left residual) first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              shared left residual) third := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun shared _ => Fintype.sum_prod_type _)
    _ = termOneRoleOrthogonalityProduct first third :=
      sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB first third

/-- For fixed static coordinates `firstStatic` and `thirdStatic`, averaging a row weight `W` over
the two live differences, where each row's point is its anchor plus the raw split assignment of
the difference, equals averaging over two independent points of the fibers
`FixedSemanticStaticRawSplitFiber` over these statics.

On the right, each difference is recovered as the sum, under
`fixedSemanticStaticRawSplitEquiv.symm`, of the anchor and the second point. -/
theorem MainTheorem.Eq30.avg_avg_anchorDifference_eq_avg_avg_companion
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V}
    (firstAnchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal firstStatic)
    (thirdAnchor : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal thirdStatic)
    (W : HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V →
        HVertex (termOneD1StaticIndex data) V ×
          HVertex (termOneD1LiveIndex data) V →
        HVertex data.source.simultaneousLiveIndex V →
        HVertex data.source.simultaneousLiveIndex V → ℝ) :
    Probability.avg (fun firstDifference :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdDifference :
          HVertex data.source.simultaneousLiveIndex V =>
        W (firstAnchor.1 +
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal firstDifference)
          (thirdAnchor.1 +
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal thirdDifference)
          firstDifference thirdDifference)) =
      Probability.avg (fun firstCompanion :
          MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
            data hnormal firstStatic =>
        Probability.avg (fun thirdCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          W firstCompanion.1 thirdCompanion.1
            ((MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal firstStatic).symm firstAnchor +
              (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal firstStatic).symm firstCompanion)
            ((MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal thirdStatic).symm thirdAnchor +
              (MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
                data hnormal thirdStatic).symm thirdCompanion))) := by
  classical
  let e1 := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal firstStatic
  let e3 := MainTheorem.Eq30.fixedSemanticStaticRawSplitEquiv
    data hnormal thirdStatic
  let t1 : HVertex data.source.simultaneousLiveIndex V ≃
      HVertex data.source.simultaneousLiveIndex V := {
    toFun := fun d => e1.symm firstAnchor + d
    invFun := fun d => e1.symm firstAnchor + d
    left_inv := by
      intro d
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    right_inv := by
      intro d
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }
  let t3 : HVertex data.source.simultaneousLiveIndex V ≃
      HVertex data.source.simultaneousLiveIndex V := {
    toFun := fun d => e3.symm thirdAnchor + d
    invFun := fun d => e3.symm thirdAnchor + d
    left_inv := by
      intro d
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
    right_inv := by
      intro d
      dsimp only
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add] }
  let phi1 := t1.trans e1
  let phi3 := t3.trans e3
  have key1 (d : HVertex data.source.simultaneousLiveIndex V) :
      (phi1 d).1 =
        firstAnchor.1 +
          MainTheorem.Eq30.semanticLiveRawSplitAssignment data hnormal d :=
    MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion
      data hnormal firstStatic firstAnchor d
  have key3 (d : HVertex data.source.simultaneousLiveIndex V) :
      (phi3 d).1 =
        thirdAnchor.1 +
          MainTheorem.Eq30.semanticLiveRawSplitAssignment data hnormal d :=
    MainTheorem.Eq30.fixedSemanticStaticRawSplitFiber_anchorCompanion
      data hnormal thirdStatic thirdAnchor d
  have inv1 (d : HVertex data.source.simultaneousLiveIndex V) :
      e1.symm firstAnchor + e1.symm (phi1 d) = d := by
    show e1.symm firstAnchor + e1.symm (e1 (e1.symm firstAnchor + d)) = d
    rw [e1.symm_apply_apply, ← add_assoc, add_self_eq_zero_of_f2, zero_add]
  have inv3 (d : HVertex data.source.simultaneousLiveIndex V) :
      e3.symm thirdAnchor + e3.symm (phi3 d) = d := by
    show e3.symm thirdAnchor + e3.symm (e3 (e3.symm thirdAnchor + d)) = d
    rw [e3.symm_apply_apply, ← add_assoc, add_self_eq_zero_of_f2, zero_add]
  calc
    Probability.avg (fun firstDifference :
        HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun thirdDifference :
          HVertex data.source.simultaneousLiveIndex V =>
        W (firstAnchor.1 +
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal firstDifference)
          (thirdAnchor.1 +
            MainTheorem.Eq30.semanticLiveRawSplitAssignment
              data hnormal thirdDifference)
          firstDifference thirdDifference)) =
        Probability.avg (fun d1 : HVertex data.source.simultaneousLiveIndex V =>
          Probability.avg (fun d3 : HVertex data.source.simultaneousLiveIndex V =>
            W (phi1 d1).1 (phi3 d3).1
              (e1.symm firstAnchor + e1.symm (phi1 d1))
              (e3.symm thirdAnchor + e3.symm (phi3 d3)))) := by
      apply congrArg Probability.avg
      funext d1
      apply congrArg Probability.avg
      funext d3
      rw [key1 d1, key3 d3, inv1 d1, inv3 d3]
    _ = Probability.avg (fun d1 : HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun thirdCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          W (phi1 d1).1 thirdCompanion.1
            (e1.symm firstAnchor + e1.symm (phi1 d1))
            (e3.symm thirdAnchor + e3.symm thirdCompanion))) := by
      apply congrArg Probability.avg
      funext d1
      exact avg_comp_equiv phi3
        (fun thirdCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal thirdStatic =>
          W (phi1 d1).1 thirdCompanion.1
            (e1.symm firstAnchor + e1.symm (phi1 d1))
            (e3.symm thirdAnchor + e3.symm thirdCompanion))
    _ = _ :=
      avg_comp_equiv phi1
        (fun firstCompanion :
            MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
              data hnormal firstStatic =>
          Probability.avg (fun thirdCompanion :
              MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
                data hnormal thirdStatic =>
            W firstCompanion.1 thirdCompanion.1
              (e1.symm firstAnchor + e1.symm firstCompanion)
              (e3.symm thirdAnchor + e3.symm thirdCompanion)))


end Grassmann.Pseudorandom
