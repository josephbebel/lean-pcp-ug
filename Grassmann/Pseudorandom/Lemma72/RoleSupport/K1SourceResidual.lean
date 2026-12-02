import Grassmann.Pseudorandom.Lemma72.RoleSupport.SharedSources

/-!
# Lemma 7.2: regrouping the Term₁ roles through the K1 source

Steps in the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), which pairs `M₁`
with `M₃`.  The Term₁ *roles* are the frequency blocks of equation (29), grouped as shared
`(W,Y,D)`, left `(Q,N,P,T)` and residual `(Z,B,S,X)`; `K₁` and `K₃` are the blocks of inputs of `λ₁`
and `λ₃` that are Fourier-expanded in §7.  For each residual role, the seven M₁ roles are regrouped
into one K1 source frequency (`sum_termOneRoles_eq_sum_K1Source_residual`); the sum of characters
over K1 sources and residual roles is the eleven-role support projector of equation (29), also after
transport through the K1 and K3 coordinate maps; and the resulting four-live role kernel at fixed
static assignments, `semanticFixedStaticFourLiveRoleKernel`, is identified with its raw-fiber form.
The file ends with the expansions of the M₁ and M₃ fixed-static Fourier squares as signed two-copy
averages.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- For each residual role, the shared and private-left roles together are one unrestricted
K1 source frequency (`termOneK1RolesEquiv residual`), so the triple role sum is a sum over K1
sources and residual roles.  The residual role stays inside the sum; the shared role
`(W,Y,D)` is not fixed. -/
theorem MainTheorem.Eq30.sum_termOneRoles_eq_sum_K1Source_residual
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (weight :
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right →
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 →
          Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
            ℝ) :
    (∑ shared, ∑ left, ∑ residual, weight shared left residual) =
      ∑ source : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a
            d0Right delta1 → V,
        ∑ residual,
          weight
            ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).1
            ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).2
            residual := by
  calc
    _ = ∑ shared, ∑ residual, ∑ left,
        weight shared left residual := by
      apply Finset.sum_congr rfl
      intro shared _
      rw [Finset.sum_comm]
    _ = ∑ residual, ∑ shared, ∑ left,
        weight shared left residual := Finset.sum_comm
    _ = ∑ residual,
        ∑ source : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a
              d0Right delta1 → V,
          weight
            ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).1
            ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).2
            residual := by
      apply Finset.sum_congr rfl
      intro residual _
      calc
        _ = ∑ roles :
              Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
                Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6,
            weight roles.1 roles.2 residual := by
          rw [Fintype.sum_prod_type]
        _ = ∑ roles,
            weight
              ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                (MainTheorem.Eq30.termOneK1RolesEquiv residual roles)).1
              ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                (MainTheorem.Eq30.termOneK1RolesEquiv residual roles)).2
              residual := by simp
        _ = _ := Equiv.sum_comp
            (MainTheorem.Eq30.termOneK1RolesEquiv residual)
            (fun source =>
              weight
                ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).1
                ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm source).2
                residual)
    _ = _ := Finset.sum_comm

/-- The sum over K1 sources and M₃ residual roles of the product of the M₁ and M₃
characters is the eleven-role projector of equation (29).  The shared `(W,Y,D)` coordinates
enter both the M₁ readout and the selected K3 readout. -/
theorem MainTheorem.Eq30.sum_K1Source_residual_targetCharacters_eq_roleSupport
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (first : HVertex (termOneD1LiveIndex data) V)
    (third : TermOneD1K3SelectedAssignment data V) :
    (∑ source : Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V,
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count,
        hCharacter B
              (termOneD1RoleLiveShift data
                ((MainTheorem.Eq30.sharedCountEquiv data V)
                    ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                      source).1,
                  (MainTheorem.Eq30.leftCountEquiv data V)
                    ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                      source).2))
              first *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V)
                ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                  source).1)
              ({ Q := 0, N := 0, P := 0, T := 0 } :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6)
              ((MainTheorem.Eq30.residualCountEquiv data V) residual))
            third) =
      termOneRoleOrthogonalityProduct
        (termOneD1K1RoleReadout data first) third := by
  rw [← MainTheorem.Eq30.sum_termOneRoles_eq_sum_K1Source_residual
    (weight := fun shared left residual =>
      hCharacter B
            (termOneD1RoleLiveShift data
              ((MainTheorem.Eq30.sharedCountEquiv data V) shared,
                (MainTheorem.Eq30.leftCountEquiv data V) left))
            first *
        hCharacter B
          (Eq29.PaperFrequency.termOneK3SourceOfRoles
            ((MainTheorem.Eq30.sharedCountEquiv data V) shared)
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a data.HN.carriers.delta1
                data.HN.carriers.phi5 data.HN.carriers.phi6)
            ((MainTheorem.Eq30.residualCountEquiv data V) residual))
          third)]
  rw [← Equiv.sum_comp
    (MainTheorem.Eq30.sharedCountEquiv data V).symm]
  simp_rw [← Equiv.sum_comp
    (MainTheorem.Eq30.leftCountEquiv data V).symm]
  simp_rw [← Equiv.sum_comp
    (MainTheorem.Eq30.residualCountEquiv data V).symm]
  simp only [Equiv.apply_symm_apply]
  unfold termOneD1RoleLiveShift
  simp_rw [termOneLiveFreqOfRoles_eq_dualFrequencyAction_K1Map]
  simp_rw [← hCharacter_tupleLinearMapAction]
  conv_lhs =>
    arg 2
    ext shared
    arg 2
    ext left
    arg 2
    ext residual
    rw [termOneK1SourceOfRoles_eq_paperSource
      data shared left residual]
    rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      left residual]
  unfold termOneD1K1RoleReadout
  exact sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB
    (termOneD1K1RoleReadout data first) third

/-- The same eleven-role projector identity for the characters of the two semantic
differences, after transporting them through the K1 and K3 coordinate maps. -/
theorem MainTheorem.Eq30.sum_K1Source_residual_semanticCharacters_eq_roleSupport
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight : ℝ)
    (first third : HVertex data.source.simultaneousLiveIndex V) :
    (∑ source : Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V,
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count,
        weight *
          (hCharacter B
                (dualFrequencyAction (Basis26.FirstRow.k1Map data) source)
                first *
            hCharacter B
              (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  ((MainTheorem.Eq30.termOneK1RolesEquiv residual).symm
                    source).1
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.source.a7Rank data.source.delta1Count
                      data.source.sharedA2.n5 data.source.sharedA2.n6)
                  residual))
              third)) =
      weight *
        termOneRoleOrthogonalityProduct
          (tupleLinearMapAction (Basis26.FirstRow.k1Map data) first)
          (tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data) third) := by
  conv_lhs =>
    arg 2
    ext source
    rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]
  apply congrArg (weight * ·)
  simp_rw [← hCharacter_tupleLinearMapAction]
  conv_lhs =>
    arg 2
    ext source
    arg 2
    ext residual
    arg 1
    rw [← (MainTheorem.Eq30.termOneK1RolesEquiv residual).apply_symm_apply
      source]
  rw [← MainTheorem.Eq30.sum_termOneRoles_eq_sum_K1Source_residual
    (weight := fun shared left residual =>
      hCharacter B
            (MainTheorem.Eq30.termOneK1RolesEquiv residual (shared, left))
            (tupleLinearMapAction (Basis26.FirstRow.k1Map data) first) *
        hCharacter B
          (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.source.a7Rank data.source.delta1Count
                data.source.sharedA2.n5 data.source.sharedA2.n6)
            residual)
          (tupleLinearMapAction
            (Basis26.ThirdRow.k3Map data) third))]
  unfold MainTheorem.Eq30.termOneK1RolesEquiv
  conv_lhs =>
    arg 2
    ext shared
    arg 2
    ext left
    arg 2
    ext residual
    rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
      shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.source.a7Rank data.source.delta1Count
          data.source.sharedA2.n5 data.source.sharedA2.n6)
      left residual]
  exact sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB
    (tupleLinearMapAction (Basis26.FirstRow.k1Map data) first)
    (tupleLinearMapAction (Basis26.ThirdRow.k3Map data) third)

/-- At fixed static batches, Fubini and the semantic role projector move the sum over K1
sources and residual roles inside the two anchor averages and the two difference averages. -/
theorem MainTheorem.Eq30.sum_K1Source_residual_avg_four_semanticCharacters
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {FirstAnchor ThirdAnchor : Type*}
    [Fintype FirstAnchor] [Fintype ThirdAnchor]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (weight : FirstAnchor → ThirdAnchor →
      HVertex data.source.simultaneousLiveIndex V →
      HVertex data.source.simultaneousLiveIndex V → ℝ) :
    (∑ source : Eq29.ClearedK1Index
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count → V,
      ∑ residual : Eq29.PaperFrequency.TermOneResidual V
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.a7Rank data.source.delta1Count,
        Probability.avg (fun firstAnchor : FirstAnchor =>
          Probability.avg (fun thirdAnchor : ThirdAnchor =>
            Probability.avg (fun firstDifference =>
              Probability.avg (fun thirdDifference =>
                weight firstAnchor thirdAnchor
                      firstDifference thirdDifference *
                  (hCharacter B
                        (dualFrequencyAction
                          (Basis26.FirstRow.k1Map data) source)
                        firstDifference *
                    hCharacter B
                      (dualFrequencyAction
                        (Basis26.ThirdRow.k3Map data)
                        (Eq29.PaperFrequency.termOneK3SourceOfRoles
                          ((MainTheorem.Eq30.termOneK1RolesEquiv
                            residual).symm source).1
                          ({ Q := 0, N := 0, P := 0, T := 0 } :
                            Eq29.ClearedFrequency.TermOneLeft V
                              data.source.a7Rank data.source.delta1Count
                              data.source.sharedA2.n5
                              data.source.sharedA2.n6)
                          residual))
                      thirdDifference)))))) =
      Probability.avg (fun firstAnchor : FirstAnchor =>
        Probability.avg (fun thirdAnchor : ThirdAnchor =>
          Probability.avg (fun firstDifference =>
            Probability.avg (fun thirdDifference =>
              weight firstAnchor thirdAnchor firstDifference thirdDifference *
                termOneRoleOrthogonalityProduct
                  (tupleLinearMapAction
                    (Basis26.FirstRow.k1Map data) firstDifference)
                  (tupleLinearMapAction
                    (Basis26.ThirdRow.k3Map data)
                    thirdDifference))))) := by
  rw [sum_sum_avg_avg_avg_avg_eq_avg_avg_avg_avg_sum_sum]
  apply Probability.avg_eq_of_const
  intro firstAnchor
  apply Probability.avg_eq_of_const
  intro thirdAnchor
  apply Probability.avg_eq_of_const
  intro firstDifference
  apply Probability.avg_eq_of_const
  intro thirdDifference
  exact
    MainTheorem.Eq30.sum_K1Source_residual_semanticCharacters_eq_roleSupport
      data B hB
      (weight firstAnchor thirdAnchor firstDifference thirdDifference)
      firstDifference thirdDifference

/-- The four-live role kernel at two fixed semantic static assignments: the average over four
live assignments (two M₁ copies, two M₃ copies) of the product of the four row factors, times the
sum over shared roles of the shared characters and the private/residual orthogonality product,
with the eight private and residual roles already summed. -/
noncomputable def MainTheorem.Eq30.semanticFixedStaticFourLiveRoleKernel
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
  Probability.avg (fun first₁ : HVertex data.source.simultaneousLiveIndex V =>
    Probability.avg (fun third₁ : HVertex data.source.simultaneousLiveIndex V =>
      Probability.avg (fun first₂ : HVertex data.source.simultaneousLiveIndex V =>
        Probability.avg (fun third₂ : HVertex data.source.simultaneousLiveIndex V =>
          let firstRaw₁ :=
            MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal (firstStatic, first₁)
          let firstRaw₂ :=
            MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal (firstStatic, first₂)
          let thirdRaw₁ :=
            MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal (thirdStatic, third₁)
          let thirdRaw₂ :=
            MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal (thirdStatic, third₂)
          let first :=
            tupleLinearMapAction (Basis26.FirstRow.k1Map data)
              (first₁ + first₂)
          let third :=
            tupleLinearMapAction
              (Basis26.ThirdRow.k3Map data) (third₁ + third₂)
          termOneD1CommonAmbientSplitRowFactor
                  data F 0 firstRaw₁.1 firstRaw₁.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 0 firstRaw₂.1 firstRaw₂.2 *
              (termOneD1CommonAmbientSplitRowFactor
                  data F 2 thirdRaw₁.1 thirdRaw₁.2 *
                termOneD1CommonAmbientSplitRowFactor
                  data F 2 thirdRaw₂.1 thirdRaw₂.2) *
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
              hCharacter B
                    ((MainTheorem.Eq30.sharedCountEquiv
                      data V).symm shared).W
                    (fun i => first (eq29ClearedK1_Y1 i) +
                      third (eq29ClearedK3_A1 i)) *
                  hCharacter B
                    ((MainTheorem.Eq30.sharedCountEquiv
                      data V).symm shared).Y
                    (fun i => first (eq29ClearedK1_Y2 i) +
                      third (eq29ClearedK3_A2 i)) *
                hCharacter B
                  ((MainTheorem.Eq30.sharedCountEquiv
                    data V).symm shared).D
                  (fun i => first (eq29ClearedK1_P0pp i) +
                    third (eq29ClearedK3_PQ0pp i)) *
              termOnePrivateResidualOrthogonalityProduct first third))))

/-- The four-live role kernel at fixed semantic static assignments equals the raw-fiber
kernel `rawFixedStaticFourFiberRoleKernel`: the semantic-to-raw reindexing of the four live
averages keeps the raw static/live characters intact. -/
theorem MainTheorem.Eq30.semanticFixedStaticFourLiveRoleKernel_eq_raw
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
    MainTheorem.Eq30.semanticFixedStaticFourLiveRoleKernel
        data hnormal B F firstStatic thirdStatic =
      MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel
        data hnormal B F firstStatic thirdStatic := by
  unfold MainTheorem.Eq30.semanticFixedStaticFourLiveRoleKernel
    MainTheorem.Eq30.rawFixedStaticFourFiberRoleKernel
  rw [MainTheorem.Eq30.avg_four_fixedSemanticStatic_eq_rawSplitFibers
    data hnormal firstStatic thirdStatic]
  simp_rw [
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_fixedFiber_apply
      data hnormal]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 1
    ext first₁
    arg 1
    ext third₁
    arg 1
    ext first₂
    arg 1
    ext third₂
    arg 2
    ext shared
    change _ *
      MainTheorem.Eq30.fixedFiberSourceRoleFactor
        data hnormal B firstStatic thirdStatic
          first₁ first₂ third₁ third₂ shared
    rw [
      MainTheorem.Eq30.fixedFiberPrivateResidualCharacters_eq_rawPairCharacters
        data hnormal B hB]


/-- Inside four nested averages, the product of the M₁ factors and character with the M₃ factors
and character is regrouped as (all four factors) times (both characters); the order of the
averages is unchanged. -/
theorem avg_four_rowPairProduct_regroup
    {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (firstA : A → ℝ) (firstC : C → ℝ)
    (firstCharacter : A → C → ℝ)
    (thirdB : B → ℝ) (thirdD : D → ℝ)
    (thirdCharacter : B → D → ℝ) :
    Probability.avg (fun a : A =>
      Probability.avg (fun b : B =>
        Probability.avg (fun c : C =>
          Probability.avg (fun d : D =>
            firstA a * firstC c * firstCharacter a c *
              (thirdB b * thirdD d * thirdCharacter b d))))) =
      Probability.avg (fun a : A =>
        Probability.avg (fun b : B =>
          Probability.avg (fun c : C =>
            Probability.avg (fun d : D =>
              firstA a * firstC c * (thirdB b * thirdD d) *
                (firstCharacter a c * thirdCharacter b d))))) := by
  congr 4
  ac_rfl

/-- Distributing the residual-role sum: `∑ shared, ∑ left, first · ∑ residual, third` is the
triple sum of the products, with the shared and left sums kept outermost. -/
theorem sum_sum_mul_sum_eq_sum_sum_sum_mul
    {Shared Left Residual : Type*}
    [Fintype Shared] [Fintype Left] [Fintype Residual]
    (first : Shared → Left → ℝ) (third : Shared → Residual → ℝ) :
    (∑ shared, ∑ left, first shared left * ∑ residual, third shared residual) =
      ∑ shared, ∑ left, ∑ residual,
        first shared left * third shared residual := by
  simp_rw [Finset.mul_sum]

/-- The paper's M₁ fixed-static Fourier square is its signed two-copy live assignment average
(an average over two live assignments of the product of the two factor values and their
characters). -/
theorem MainTheorem.Eq30.termOneD1M1FixedStaticSquare_eq_assignmentPairWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (static : HVertex (termOneD1StaticIndex data) V) :
    termOneD1FixedStaticRolePrefixCoeff
          data B F static (shared, left) ^ 2 =
      Probability.avg (fun first₁ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 0 static first₁ *
              termOneD1CommonAmbientSplitRowFactor data F 0 static first₂ *
            hCharacter B
              (termOneD1RoleLiveShift data (shared, left))
              (first₁ + first₂))) := by
  calc
    _ = fourierCoeff B
          (fun live : HVertex (termOneD1LiveIndex data) V =>
            termOneD1CommonAmbientSplitRowFactor data F 0 static live)
          (termOneD1RoleLiveShift data (shared, left)) ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2)
        (fixedStaticFirstCoefficient_eq_liveCoeff
          data hb B F static shared left)
    _ = _ := fourierCoeff_sq_eq_assignmentPairAverage B
      (fun live : HVertex (termOneD1LiveIndex data) V =>
        termOneD1CommonAmbientSplitRowFactor data F 0 static live)
      (termOneD1RoleLiveShift data (shared, left))

/-- The squared row-three Fourier coefficient (zero private-left roles) is its signed two-copy
live assignment average at the assembled residual frequency. -/
theorem MainTheorem.Eq30.termOneD1M3CompanionSquare_eq_assignmentPairWeight
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V)
    (static : HVertex (termOneD1StaticIndex data) V) :
    fourierCoeff B
        (fun live : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 2 static live)
        (eq29ClearedK3TargetPAssemble
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4
          data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1
          (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
            ({ Q := 0, N := 0, P := 0, T := 0 } :
              Eq29.ClearedFrequency.TermOneLeft V
                data.HN.carriers.psi7a
                data.HN.carriers.delta1
                data.HN.carriers.phi5
                data.HN.carriers.phi6)
            residual)
          complement) ^ 2 =
      Probability.avg (fun third₁ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun third₂ : HVertex (termOneD1LiveIndex data) V =>
          termOneD1CommonAmbientSplitRowFactor data F 2 static third₁ *
              termOneD1CommonAmbientSplitRowFactor data F 2 static third₂ *
            hCharacter B
              (eq29ClearedK3TargetPAssemble
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.sigma3 data.HN.carriers.sigma4
                data.HN.carriers.phi5 data.HN.carriers.phi6
                data.HN.carriers.psi7a data.HN.carriers.d0Right
                data.HN.carriers.delta1
                (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
                  ({ Q := 0, N := 0, P := 0, T := 0 } :
                    Eq29.ClearedFrequency.TermOneLeft V
                      data.HN.carriers.psi7a
                      data.HN.carriers.delta1
                      data.HN.carriers.phi5
                      data.HN.carriers.phi6)
                  residual)
                complement)
              (third₁ + third₂))) := by
  exact fourierCoeff_sq_eq_assignmentPairAverage B
    (fun live : HVertex (termOneD1LiveIndex data) V =>
      termOneD1CommonAmbientSplitRowFactor data F 2 static live)
    (eq29ClearedK3TargetPAssemble
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
      (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a
            data.HN.carriers.delta1
            data.HN.carriers.phi5
            data.HN.carriers.phi6)
        residual)
      complement)


end Grassmann.Pseudorandom
