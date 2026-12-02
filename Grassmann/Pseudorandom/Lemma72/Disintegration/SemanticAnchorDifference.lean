import Grassmann.Pseudorandom.Lemma72.Kernel.StaticFourierAnchor

/-!
# Semantic anchor differences and the fixed-prefix P/Q shear

Steps of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₁` of equation (30), the pairing of
the factors for `M₁ = A 0` and `M₃ = A 2` ("row zero" and "row two" in Lean's 0-based
indexing). Frequencies are *semantic* (in basis-(26) coordinates) or *raw* (in form-(18)
coordinates). The file gives the semantic anchor/difference frequency-pair identities, the
translation between raw and semantic characters, and the static assignment and
coefficient-square products attached to the fixed-prefix P/Q batch shear: the involution
`termOneFixedPrefixPQBatchShearFun`, which adds the `p`-copy of the private `Ω` and `Δ_{[2:m]}`
static coordinates to the `q`-copy.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- After the fixed-live pair shear `(first, second) ↦ (anchor, difference)`, the complete raw
pair character is the character of the semantic static difference `difference`. -/
theorem MainTheorem.Eq30.rawFrequencyPairCharacter_eq_semanticDifference
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (live : data.source.simultaneousLiveIndex → V)
    (anchor : MainTheorem.Eq30.SemanticStaticFrequencyFiber
      data hnormal live)
    (difference staticAssignment :
      data.source.simultaneousStaticIndex A → V) :
    let pair :=
      (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
        data hnormal live).symm (anchor, difference)
    hCharacter B
        (MainTheorem.Eq30.rawSplitFrequency
              data pair.1.1.1 pair.1.1.2 +
          MainTheorem.Eq30.rawSplitFrequency
              data pair.2.1.1 pair.2.1.2)
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim staticAssignment 0)) =
      hCharacter B difference staticAssignment := by
  let pair :=
    (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal live).symm (anchor, difference)
  let firstFrequency :=
    MainTheorem.Eq30.rawSplitFrequency
      data pair.1.1.1 pair.1.1.2
  let secondFrequency :=
    MainTheorem.Eq30.rawSplitFrequency
      data pair.2.1.1 pair.2.1.2
  change hCharacter B
      (fun i => firstFrequency i + secondFrequency i)
      (tupleLinearMapAction
        (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
        (Sum.elim staticAssignment 0)) =
    hCharacter B difference staticAssignment
  rw [hCharacter_add]
  rw [← MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
    data hnormal B live]
  rw [← MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
    data hnormal B live]
  rw [← hCharacter_add]
  apply congrArg (fun frequency => hCharacter B frequency staticAssignment)
  have hpair :=
    (MainTheorem.Eq30.semanticFrequencyPairShearEquiv
      data hnormal live).apply_symm_apply (anchor, difference)
  have hsecond := congrArg Prod.snd hpair
  rw [MainTheorem.Eq30.semanticFrequencyPairShearEquiv_apply_second] at hsecond
  exact hsecond

/-- A semantic static difference is the raw form-(18) frequency obtained by
transporting that difference with zero semantic live part. -/
theorem MainTheorem.Eq30.semanticDifferenceCharacter_eq_rawZeroLiveFiber
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (difference staticAssignment :
      data.source.simultaneousStaticIndex A → V) :
    let raw :=
      MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
        data hnormal (0 : data.source.simultaneousLiveIndex → V) difference
    hCharacter B difference staticAssignment =
      hCharacter B
        (MainTheorem.Eq30.rawSplitFrequency data raw.1.1 raw.1.2)
        (tupleLinearMapAction
          (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
          (Sum.elim staticAssignment 0)) := by
  let raw :=
    MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal (0 : data.source.simultaneousLiveIndex → V) difference
  have h :=
    MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
      data hnormal B
        (0 : data.source.simultaneousLiveIndex → V) raw staticAssignment
  have hraw :
      ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
        data hnormal).symm raw).1 = difference := by
    rw [←
      MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv_symm_apply
        data hnormal]
    exact (MainTheorem.Eq30.semanticStaticFrequencyFiberEquiv
      data hnormal
        (0 : data.source.simultaneousLiveIndex → V)).symm_apply_apply difference
  rw [hraw] at h
  dsimp only
  exact h

/-- In characteristic two, the anchor character cancels from a sheared
frequency pair.  This is the signed cancellation used immediately after the
two fixed-live pair changes of variables in Lemma 7.2. -/
theorem MainTheorem.Eq30.staticBatchCharacter_mul_add_right
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) (B : Pairing V)
    (anchor difference : data.source.simultaneousStaticIndex A → V)
    (batches :
      CleanKStaticBatchAssignment V
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.deltaTailCount data.source.omega1Count
        data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A)
        data.source.a7KernelCount) :
    MainTheorem.Eq30.staticBatchCharacter data B anchor batches *
        MainTheorem.Eq30.staticBatchCharacter data B
          (anchor + difference) batches =
      MainTheorem.Eq30.staticBatchCharacter data B difference batches := by
  unfold MainTheorem.Eq30.staticBatchCharacter
  change hCharacter B anchor _ *
      hCharacter B (fun i => anchor i + difference i) _ =
    hCharacter B difference _
  rw [hCharacter_add]
  rw [← mul_assoc, ← pow_two, hCharacter_sq, one_mul]

/-- In the anchor/difference coordinates of Lemma 7.2, the complete pair
character loses its twice-occurring anchor in characteristic two. -/
theorem MainTheorem.Eq30.hCharacter_anchor_add_anchor_add
    {ι : Type*} {V : Type v} [Fintype ι]
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (anchor difference assignment : ι → V) :
    hCharacter B (fun i => anchor i + (anchor + difference) i) assignment =
      hCharacter B difference assignment := by
  change hCharacter B (fun i => anchor i + (anchor i + difference i))
      assignment = _
  rw [hCharacter_add]
  rw [hCharacter_add]
  rw [← mul_assoc, ← pow_two, hCharacter_sq, one_mul]

/-- The fixed-common-coordinate shear invariance in the paper's nested
private-batch order. -/
theorem MainTheorem.Eq30.avg_avg_avg_avg_comp_termOneFixedPrefixPQBatchShear
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (f : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V → ℝ) :
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            f (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V
              (((first, third), deltaP), deltaQ)))))) =
      Probability.avg (fun first :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              f (((first, third), deltaP), deltaQ))))) := by
  exact avg_avg_avg_avg_comp_equiv
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchShear data V) f

/-- The static assignment attached to one fixed form-(18) prefix and one
private P/Q batch. -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchStaticAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) :
    HVertex (termOneD1StaticIndex data) V := by
  let outerOf :
      MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V →
        MainTheorem.Eq30.FinalStaticOuter data V :=
    fun values =>
      (MainTheorem.Eq30.termOneStaticOuterEquiv data V).symm
        (((MainTheorem.Eq30.termOneCommonOuterEquivPrefix data V).symm pref,
            values.1.1.1),
          values.1.1.2)
  exact
    (Equiv.arrowCongr
      (Basis26.NormalForm.finalStaticIndexEquivForm18 data)
      (Equiv.refl V))
      (MainTheorem.Eq30.finalStaticAssignmentOfBatches data V (outerOf batch)
        gammaBarValues psiValues batch.1.2 batch.2)

/-- The intact `M₁`/`M₃` (row-zero/row-two) coefficient-square product after the
simultaneous P/Q shear. -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchShearedCoefficientSquareProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (firstFrequency thirdFrequency : HVertex (termOneD1LiveIndex data) V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) : ℝ :=
  let sheared :=
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShearFun data V batch
  fourierCoeff B
      (termOneD1CommonAmbientSplitRowFactor data F 0
        (MainTheorem.Eq30.termOneFixedPrefixPQBatchStaticAssignment
          data pref gammaBarValues psiValues sheared))
      firstFrequency ^ 2 *
    fourierCoeff B
      (termOneD1CommonAmbientSplitRowFactor data F 2
        (MainTheorem.Eq30.termOneFixedPrefixPQBatchStaticAssignment
          data pref gammaBarValues psiValues sheared))
      thirdFrequency ^ 2

/-- The same intact product with the `M₃` coefficient read on the private-`Q`-collapsed
assignment `cleanKStaticPrivateQCollapse` (the static assignment with its three `P` copies set
to zero). -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchDependencyCoefficientSquareProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (firstFrequency thirdFrequency : HVertex (termOneD1LiveIndex data) V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) : ℝ :=
  let before :=
    MainTheorem.Eq30.termOneFixedPrefixPQBatchStaticAssignment
      data pref gammaBarValues psiValues batch
  let collapsed :=
    cleanKStaticPrivateQCollapse data.HN.carriers.g
      data.HN.carriers.rRows data.HN.carriers.v
      data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma
      data.HN.carriers.gammaBar data.HN.carriers.w
      data.HN.carriers.psi7b V before
  fourierCoeff B
      (termOneD1CommonAmbientSplitRowFactor data F 0 before)
      firstFrequency ^ 2 *
    fourierCoeff B
      (termOneD1CommonAmbientSplitRowFactor data F 2 collapsed)
      thirdFrequency ^ 2

/-- The fixed-prefix P/Q shear transports the coefficient-square
products to the `M₁`/`M₃` dependency coordinates.  This is the
aggregate form-(18) coordinate-clearing step: all four private batches remain
averaged, while the common prefix, the two Fourier frequencies, and the
`u_{Γ̄}`/`z_{Ψ₇b}` assignments (`gammaBarValues`, `psiValues`) stay fixed. -/
theorem MainTheorem.Eq30.avg_termOneFixedPrefixPQBatchShear_coefficientSquares
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (firstFrequency thirdFrequency : HVertex (termOneD1LiveIndex data) V) :
    Probability.avg (fun first :
        MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third :
          MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.termOneFixedPrefixPQBatchShearedCoefficientSquareProduct
              data B F pref gammaBarValues psiValues firstFrequency thirdFrequency
              (((first, third), deltaP), deltaQ))))) =
      Probability.avg (fun first :
          MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third :
            MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              MainTheorem.Eq30.termOneFixedPrefixPQBatchDependencyCoefficientSquareProduct
                data B F pref gammaBarValues psiValues firstFrequency thirdFrequency
                (((first, third), deltaP), deltaQ))))) := by
  apply congrArg Probability.avg
  funext first
  apply congrArg Probability.avg
  funext third
  apply congrArg Probability.avg
  funext deltaP
  apply congrArg Probability.avg
  funext deltaQ
  simpa only [MainTheorem.Eq30.termOneFixedPrefixPQBatchShearedCoefficientSquareProduct,
    MainTheorem.Eq30.termOneFixedPrefixPQBatchDependencyCoefficientSquareProduct,
    MainTheorem.Eq30.termOneFixedPrefixPQBatchStaticAssignment] using
    MainTheorem.Eq30.termOneFixedPrefixPQBatchShear_coefficientSquares
      data B F pref gammaBarValues psiValues
      (((first, third), deltaP), deltaQ) firstFrequency thirdFrequency

/-- The complete raw `M₃` live frequency attached to one residual role and its
`K₃` complement (the live coordinates outside the image of the `M₃` variables
`K₃ = (a, (p+q)_{Δ₀∪Δ₁})`). The selected `K₃` coordinates carry the paper residual role; the
complement remains explicit until the `M₃` square is folded. -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V) :
    termOneD1LiveIndex data → V :=
  eq29ClearedK3TargetPAssemble
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1
    (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
            residual)
    complement

/-- The assembled role frequency has exactly the selected `K₃` coordinates and
the prescribed complementary coordinates.  These readout laws are the
coordinate facts used by the `M₃` complement/Parseval fold. -/
theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency_targetCoordinates
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V) :
    termOneD1K3TargetCoordinates data
        (MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
          data shared residual complement) =
      Eq29.PaperFrequency.termOneK3SourceOfRoles shared
        ({ Q := 0, N := 0, P := 0, T := 0 } :
          Eq29.ClearedFrequency.TermOneLeft V
            data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6)
        residual := by
  let e := eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 (V := V)
  have h := e.symm_apply_apply
    (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      residual, complement)
  exact congrArg Prod.fst h

theorem MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency_complementCoordinates
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V) :
    termOneD1K3ComplementReadout data
        (MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
          data shared residual complement) =
      complement := by
  let e := eq29ClearedK3TargetPFrequencySplitEquiv
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1 (V := V)
  have h := e.symm_apply_apply
    (Eq29.PaperFrequency.termOneK3SourceOfRoles shared
      ({ Q := 0, N := 0, P := 0, T := 0 } :
        Eq29.ClearedFrequency.TermOneLeft V
          data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6)
      residual, complement)
  exact congrArg Prod.snd h

/-- The form-(18) `M₁`/`M₃` coefficient-square product at a fixed prefix and fixed
shared, left, residual and complement roles:
`termOneFixedPrefixPQBatchShearedCoefficientSquareProduct` evaluated at the role live shift
and the role third frequency. It is the summand of the role sum in
`avg_sum_termOneFixedPrefixPQBatchShear_roleCoefficientSquares`; neither coefficient is
expanded into a static fiber here. -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleShearedCoefficientSquareProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) : ℝ :=
  MainTheorem.Eq30.termOneFixedPrefixPQBatchShearedCoefficientSquareProduct
    data B F pref gammaBarValues psiValues
    (termOneD1RoleLiveShift data (shared, left))
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
      data shared residual complement)
    batch

/-- The same role summand with the `M₃` coefficient read in the P/Q dependency
coordinates (`termOneFixedPrefixPQBatchDependencyCoefficientSquareProduct` at the role
frequencies). -/
noncomputable def MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleDependencyCoefficientSquareProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.psi7a data.HN.carriers.delta1)
    (complement : TermOneD1K3ComplementAssignment data V)
    (batch : MainTheorem.Eq30.TermOneFixedPrefixPQBatch data V) : ℝ :=
  MainTheorem.Eq30.termOneFixedPrefixPQBatchDependencyCoefficientSquareProduct
    data B F pref gammaBarValues psiValues
    (termOneD1RoleLiveShift data (shared, left))
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
      data shared residual complement)
    batch

/-- The sum over roles: summed over all eleven eq. (29) frequency roles and the
`K₃` complement, the complete private P/Q batch average of the coefficient-square product is
unchanged when it is transported to the `M₁`/`M₃` dependency coordinates. -/
theorem MainTheorem.Eq30.avg_sum_termOneFixedPrefixPQBatchShear_roleCoefficientSquares
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (pref : HVertex (Fin (termOneD1PrefixLength data)) V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    Probability.avg (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
      Probability.avg (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right,
              ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6,
                ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                    data.HN.carriers.sigma3 data.HN.carriers.sigma4
                    data.HN.carriers.psi7a data.HN.carriers.delta1,
                  ∑ complement :
                      TermOneD1K3ComplementAssignment data V,
                    MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleShearedCoefficientSquareProduct
                      data B F pref gammaBarValues psiValues shared left residual
                      complement (((first, third), deltaP), deltaQ))))) =
      Probability.avg (fun first : MainTheorem.Eq30.TermOneFirstPrivateIndex data → V =>
        Probability.avg (fun third : MainTheorem.Eq30.TermOneThirdPrivateIndex data → V =>
          Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
            Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
              ∑ shared : Eq29.ClearedFrequency.TermOneShared V
                  data.HN.carriers.sigma1 data.HN.carriers.sigma2
                  data.HN.carriers.d0Right,
                ∑ left : Eq29.ClearedFrequency.TermOneLeft V
                    data.HN.carriers.psi7a data.HN.carriers.delta1
                    data.HN.carriers.phi5 data.HN.carriers.phi6,
                  ∑ residual : Eq29.PaperFrequency.TermOneResidual V
                      data.HN.carriers.sigma3 data.HN.carriers.sigma4
                      data.HN.carriers.psi7a data.HN.carriers.delta1,
                    ∑ complement :
                        TermOneD1K3ComplementAssignment data V,
                      MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleDependencyCoefficientSquareProduct
                        data B F pref gammaBarValues psiValues shared left residual
                        complement (((first, third), deltaP), deltaQ))))) := by
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro shared _
  apply Finset.sum_congr rfl
  intro left _
  apply Finset.sum_congr rfl
  intro residual _
  apply Finset.sum_congr rfl
  intro complement _
  exact MainTheorem.Eq30.avg_termOneFixedPrefixPQBatchShear_coefficientSquares
    data B F pref gammaBarValues psiValues
    (termOneD1RoleLiveShift data (shared, left))
    (MainTheorem.Eq30.termOneFixedPrefixPQBatchRoleThirdFrequency
      data shared residual complement)


end Grassmann.Pseudorandom
