import Grassmann.Pseudorandom.Lemma72.Disintegration.AnchorCompanionAffinePair

/-!
# Pair characters in fixed semantic-static fibers (Lemma 7.2)

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). "Semantic" coordinates are those of basis (26), "raw"
ones those of form (18); on both sides the *live* coordinates are the §7 variables `K₁, …, K₄`
(Fourier-expanded) and the *static* ones are held fixed. For assignments with a fixed semantic
static part, the live-difference character equals the complete raw form-(18) character of the
summed raw assignments (`fixedFiberPairCharacter_eq_rawPairCharacter`). The file defines the
complete raw frequencies obtained by transporting the first (`M₁`, live variables `K₁`) and third
(`M₃`, live variables `K₃`) role frequencies, and shows that summing the transported eleven
equation-(29) roles over two fixed fibers gives the orthogonality support of Lemma 7.2
(`sum_fixedFiberRawRolePairCharacter_eq_orthogonality`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- A raw pair in the fixed-semantic-static fiber is recovered exactly from
its inverse live projection and the fixed semantic static assignment. -/
theorem MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_fixedFiber_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (raw : MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
      data hnormal static) :
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal
        (static,
          ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal).symm raw.1).2) =
      raw.1 := by
  let restored :=
    (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm raw.1
  calc
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal
        (static, restored.2) =
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
          data hnormal restored := by
      apply congrArg
      exact Prod.ext raw.property.symm rfl
    _ = raw.1 :=
      (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).apply_symm_apply raw.1

/-- The live-difference character of two assignments in one semantic-static
fiber equals the complete raw character (static and live components) on the sum of their raw
assignments. -/
theorem MainTheorem.Eq30.fixedFiberPairCharacter_eq_rawPairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (first second :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal static)
    (liveFrequency : HVertex data.source.simultaneousLiveIndex V) :
    let firstLive :=
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm first.1).2
    let secondLive :=
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm second.1).2
    hCharacter B liveFrequency (firstLive + secondLive) =
      hCharacter B
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            liveFrequency))
        ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm first.1 +
          (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm second.1) := by
  dsimp only
  let firstLive :=
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm first.1).2
  let secondLive :=
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal).symm second.1).2
  have hfirst :
      MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
          data hnormal (static, firstLive) =
        (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm first.1 := by
    apply (MainTheorem.Eq30.rawSplitAssignmentEquiv data).injective
    rw [(MainTheorem.Eq30.rawSplitAssignmentEquiv data).apply_symm_apply]
    exact MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_fixedFiber_apply
      data hnormal static first
  have hsecond :
      MainTheorem.Eq30.semanticToRawFullAssignmentEquiv
          data hnormal (static, secondLive) =
        (MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm second.1 := by
    apply (MainTheorem.Eq30.rawSplitAssignmentEquiv data).injective
    rw [(MainTheorem.Eq30.rawSplitAssignmentEquiv data).apply_symm_apply]
    exact MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_fixedFiber_apply
      data hnormal static second
  calc
    hCharacter B liveFrequency (firstLive + secondLive) =
        hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim
              (0 : HVertex (data.source.simultaneousStaticIndex A) V)
              liveFrequency))
          (MainTheorem.Eq30.semanticRawFullPairAssignment
            data hnormal firstLive secondLive) :=
      MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter
        data hnormal B liveFrequency firstLive secondLive
    _ = hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim
              (0 : HVertex (data.source.simultaneousStaticIndex A) V)
              liveFrequency))
          (MainTheorem.Eq30.semanticRawSplitPairReassembly
            data hnormal static firstLive secondLive) := by
      rw [MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
        data hnormal static]
    _ = _ := by
      unfold MainTheorem.Eq30.semanticRawSplitPairReassembly
      rw [hfirst, hsecond]

/-- The complete raw frequency obtained from the paper's M₁ role frequency
after the K₁ dual action and the basis-(26)-to-form-(18) transport. -/
noncomputable def MainTheorem.Eq30.transportedFirstRoleFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6) :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  MainTheorem.Eq30.semanticToRawFrequency data hnormal
    (Sum.elim
      (0 : HVertex (data.source.simultaneousStaticIndex A) V)
      (dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (Eq29.PaperFrequency.termOneK1SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
          ({ Z := 0, B := 0, S := 0, X := 0 } :
            Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count))))

/-- The complete raw frequency obtained from the paper's M₃ role frequency
after the K₃ dual action and the basis-(26)-to-form-(18) transport. -/
noncomputable def MainTheorem.Eq30.transportedThirdRoleFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) :
    HVertex (Fin (Fintype.card data.form18BasisIndex)) V :=
  MainTheorem.Eq30.semanticToRawFrequency data hnormal
    (Sum.elim
      (0 : HVertex (data.source.simultaneousStaticIndex A) V)
      (dualFrequencyAction (Basis26.ThirdRow.k3Map data)
        (Eq29.PaperFrequency.termOneK3SourceOfRoles
          ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
          ({ Q := 0, N := 0, P := 0, T := 0 } :
            Eq29.ClearedFrequency.TermOneLeft V
              data.source.a7Rank data.source.delta1Count
              data.source.sharedA2.n5 data.source.sharedA2.n6)
          ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))))

/-- A zero-static semantic frequency evaluated on the raw image of a
semantic live difference factors into its raw static and raw live
characters. This character split is used before the joint static
batch reindexing in Lemma 7.2. -/
theorem MainTheorem.Eq30.transportedSemanticLiveCharacter_eq_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency difference :
      HVertex data.source.simultaneousLiveIndex V) :
    hCharacter B
        (MainTheorem.Eq30.semanticToRawFrequency data hnormal
          (Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            liveFrequency))
        ((MainTheorem.Eq30.rawSplitAssignmentEquiv data).symm
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal difference)) =
      hCharacter B
          (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
            ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
              liveFrequency)).1
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal difference).1 *
        hCharacter B
          (MainTheorem.Eq30.splitSemanticToRawFrequency data hnormal
            ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
              liveFrequency)).2
          (MainTheorem.Eq30.semanticLiveRawSplitAssignment
            data hnormal difference).2 := by
  rw [MainTheorem.Eq30.semanticToRawFrequency_eq_rawSplit
    data hnormal
      ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
        liveFrequency)]
  rw [MainTheorem.Eq30.hCharacter_rawSplitFrequency]
  rw [Equiv.apply_symm_apply]

/-- The signed source role factor, at a fixed shared `(W,Y,D)` frequency, on two M₁ and two M₃ raw
assignments lying over their respective semantic static batches. -/
noncomputable def MainTheorem.Eq30.fixedFiberSourceRoleFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (first₁ first₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic)
    (third₁ third₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal thirdStatic)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right) : ℝ :=
  let firstLive :=
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm first₁.1).2 +
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm first₂.1).2
  let thirdLive :=
    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm third₁.1).2 +
      ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
        data hnormal).symm third₂.1).2
  let first :=
    tupleLinearMapAction (Basis26.FirstRow.k1Map data) firstLive
  let third :=
    tupleLinearMapAction
      (Basis26.ThirdRow.k3Map data) thirdLive
  hCharacter B
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).W
        (fun i => first (eq29ClearedK1_Y1 i) +
          third (eq29ClearedK3_A1 i)) *
    hCharacter B
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).Y
        (fun i => first (eq29ClearedK1_Y2 i) +
          third (eq29ClearedK3_A2 i)) *
    hCharacter B
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared).D
        (fun i => first (eq29ClearedK1_P0pp i) +
          third (eq29ClearedK3_PQ0pp i)) *
    termOnePrivateResidualOrthogonalityProduct first third

/-- The product of the transported M₁ and M₃ complete raw pair characters
at one fixed equation-(29) role triple. -/
noncomputable def MainTheorem.Eq30.fixedFiberRawRolePairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (first₁ first₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic)
    (third₁ third₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal thirdStatic)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1) : ℝ :=
  hCharacter B
      (MainTheorem.Eq30.transportedFirstRoleFrequency
        data hnormal shared left)
      ((MainTheorem.Eq30.rawSplitAssignmentEquiv
          data).symm first₁.1 +
        (MainTheorem.Eq30.rawSplitAssignmentEquiv
          data).symm first₂.1) *
    hCharacter B
      (MainTheorem.Eq30.transportedThirdRoleFrequency
        data hnormal shared residual)
      ((MainTheorem.Eq30.rawSplitAssignmentEquiv
          data).symm third₁.1 +
        (MainTheorem.Eq30.rawSplitAssignmentEquiv
          data).symm third₂.1)

/-- At fixed semantic static assignments, the paper's private/residual role
orthogonality is the signed sum of the two complete raw pair characters.
This is the fixed-fiber partial-Poisson step before the shared `(W,Y,D)`
frequency and static batches are reindexed. -/
theorem MainTheorem.Eq30.fixedFiberPrivateResidualCharacters_eq_rawPairCharacters
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (first₁ first₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic)
    (third₁ third₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal thirdStatic)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (weight : ℝ) :
    weight *
        MainTheorem.Eq30.fixedFiberSourceRoleFactor
          data hnormal B firstStatic thirdStatic
          first₁ first₂ third₁ third₂ shared =
      ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6,
        ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.HN.carriers.sigma3 data.HN.carriers.sigma4
              data.HN.carriers.psi7a data.HN.carriers.delta1,
          weight *
            MainTheorem.Eq30.fixedFiberRawRolePairCharacter
              data hnormal B firstStatic thirdStatic
              first₁ first₂ third₁ third₂ shared left residual := by
  unfold MainTheorem.Eq30.fixedFiberSourceRoleFactor
  rw [←
    MainTheorem.Eq30.sum_countedTermOnePrivateResidualPairCharacter_mul
      data B hB]
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro residual _
  rw [hCharacter_tupleLinearMapAction]
  rw [hCharacter_tupleLinearMapAction]
  rw [MainTheorem.Eq30.fixedFiberPairCharacter_eq_rawPairCharacter
    data hnormal B firstStatic first₁ first₂]
  rw [MainTheorem.Eq30.fixedFiberPairCharacter_eq_rawPairCharacter
    data hnormal B thirdStatic third₁ third₂]
  unfold MainTheorem.Eq30.fixedFiberRawRolePairCharacter
    MainTheorem.Eq30.transportedFirstRoleFrequency
    MainTheorem.Eq30.transportedThirdRoleFrequency
  rfl

/-- Summing all eleven transported paper roles on four assignments in two
fixed semantic-static fibers gives the complete orthogonality support of Lemma 7.2. -/
theorem MainTheorem.Eq30.sum_fixedFiberRawRolePairCharacter_eq_orthogonality
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (firstStatic thirdStatic :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (first₁ first₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal firstStatic)
    (third₁ third₂ :
      MainTheorem.Eq30.FixedSemanticStaticRawSplitFiber
        data hnormal thirdStatic) :
    let first :=
      tupleLinearMapAction (Basis26.FirstRow.k1Map data)
        (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal).symm first₁.1).2 +
          ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal).symm first₂.1).2)
    let third :=
      tupleLinearMapAction (Basis26.ThirdRow.k3Map data)
        (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal).symm third₁.1).2 +
          ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
              data hnormal).symm third₂.1).2)
    (∑ shared : Eq29.ClearedFrequency.TermOneShared V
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
            first₁ first₂ third₁ third₂ shared left residual) =
      termOneRoleOrthogonalityProduct first third := by
  dsimp only
  calc
    _ = ∑ shared, ∑ left, ∑ residual,
        hCharacter B
            (Eq29.PaperFrequency.termOneK1SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
              ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
            (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
              (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                    data hnormal).symm first₁.1).2 +
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                    data hnormal).symm first₂.1).2)) *
          hCharacter B
            (Eq29.PaperFrequency.termOneK3SourceOfRoles
              ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
              ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
              ((MainTheorem.Eq30.residualCountEquiv data V).symm residual))
            (tupleLinearMapAction
              (Basis26.ThirdRow.k3Map data)
              (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                    data hnormal).symm third₁.1).2 +
                ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                    data hnormal).symm third₂.1).2)) := by
      apply Finset.sum_congr rfl
      intro shared _
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro residual _
      unfold MainTheorem.Eq30.fixedFiberRawRolePairCharacter
        MainTheorem.Eq30.transportedFirstRoleFrequency
        MainTheorem.Eq30.transportedThirdRoleFrequency
      rw [← MainTheorem.Eq30.fixedFiberPairCharacter_eq_rawPairCharacter
        data hnormal B firstStatic first₁ first₂]
      rw [← MainTheorem.Eq30.fixedFiberPairCharacter_eq_rawPairCharacter
        data hnormal B thirdStatic third₁ third₂]
      rw [hCharacter_tupleLinearMapAction]
      rw [hCharacter_tupleLinearMapAction]
      rw [Eq29.PaperFrequency.termOneK1SourceOfRoles_residual_irrel
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
        ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
        ({ Z := 0, B := 0, S := 0, X := 0 } :
          Eq29.PaperFrequency.TermOneResidual V
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.a7Rank data.source.delta1Count)
        ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]
      rw [Eq29.PaperFrequency.termOneK3SourceOfRoles_left_irrel
        ((MainTheorem.Eq30.sharedCountEquiv data V).symm shared)
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6)
        ((MainTheorem.Eq30.leftCountEquiv data V).symm left)
        ((MainTheorem.Eq30.residualCountEquiv data V).symm residual)]
    _ = ∑ shared :
          Eq29.ClearedFrequency.TermOneShared V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.a7ComplementCount,
        ∑ left : Eq29.ClearedFrequency.TermOneLeft V
            data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6,
          ∑ residual : Eq29.PaperFrequency.TermOneResidual V
              data.source.sharedA2.n3 data.source.sharedA2.n4
              data.source.a7Rank data.source.delta1Count,
            hCharacter B
                (Eq29.PaperFrequency.termOneK1SourceOfRoles
                  shared left residual)
                (tupleLinearMapAction (Basis26.FirstRow.k1Map data)
                  (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm first₁.1).2 +
                    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm first₂.1).2)) *
              hCharacter B
                (Eq29.PaperFrequency.termOneK3SourceOfRoles
                  shared left residual)
                (tupleLinearMapAction
                  (Basis26.ThirdRow.k3Map data)
                  (((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm third₁.1).2 +
                    ((MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                        data hnormal).symm third₂.1).2)) := by
      rw [← Equiv.sum_comp
        (MainTheorem.Eq30.sharedCountEquiv data V).symm]
      simp_rw [← Equiv.sum_comp
        (MainTheorem.Eq30.leftCountEquiv data V).symm]
      simp_rw [← Equiv.sum_comp
        (MainTheorem.Eq30.residualCountEquiv data V).symm]
    _ = _ :=
      sum_termOneRolePairCharacter_eq_orthogonalityProduct B hB _ _


end Grassmann.Pseudorandom
