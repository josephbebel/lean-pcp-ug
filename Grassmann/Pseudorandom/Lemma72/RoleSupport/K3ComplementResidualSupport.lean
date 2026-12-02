import Grassmann.Pseudorandom.Lemma72.Disintegration.FirstThirdSharedCorrelation

/-!
# Lemma 7.2: the K3-complement diagonal and the private/residual support mass

Steps in the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30), at a fixed
shared frequency `(W,Y,D)` of equation (29).  `K₁` and `K₃` are the blocks of inputs of `λ₁` and
`λ₃` that are Fourier-expanded in §7; the *K3 complement* is the set of live coordinates of `M₃`
outside the selected `K₃` readout.  The steps are:

* the eight private/residual readout blocks are combined into one coordinate, and the
  orthogonality product of their characters is the zero-fiber mass of that coordinate
  (`termOnePrivateResidualOrthogonalityProduct_eq_characterZeroMass`);
* the K3-complement zero mass identifies the K3-complement parts of the two M₃ copies
  (`fixedSharedTargetWeightBeforeComplement_eq_after`);
* the raw split assignments of the semantic static and live coordinates, and the recombination
  of their characters (`semanticLiveRawSplit_pairCharacter`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

/-- The index type of the eight private/residual readout blocks that remain after the shared
`(W,Y,D)` frequency is fixed in Lemma 7.2: `(Ψ₇ₐ ⊕ Δ₁) ⊕ (Φ₅ ⊕ Φ₆)` on the K1 side and
`(σ₃ ⊕ σ₄) ⊕ (Ψ₇ₐ ⊕ Δ₁)` on the K3 side. -/
abbrev TermOnePrivateResidualSupportIndex
    (sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ) :=
  ((Fin psi7a ⊕ Fin delta1) ⊕ (Fin phi5 ⊕ Fin phi6)) ⊕
    ((Fin sigma3 ⊕ Fin sigma4) ⊕ (Fin psi7a ⊕ Fin delta1))

/-- The eight private/residual readouts as one assignment: the `P0, P1, Y5, Y6` blocks of the
K1 frequency `first` and the `A3, A4, PQ0, PQ1` blocks of the K3 frequency `third`. -/
noncomputable def termOnePrivateResidualSupportReadout
    {V : Type v}
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    HVertex
      (TermOnePrivateResidualSupportIndex
        sigma3 sigma4 phi5 phi6 psi7a delta1) V :=
  Sum.elim
    (Sum.elim
      (Sum.elim
        (fun i => first (eq29ClearedK1_P0 i))
        (fun i => first (eq29ClearedK1_P1 i)))
      (Sum.elim
        (fun i => first (eq29ClearedK1_Y5 i))
        (fun i => first (eq29ClearedK1_Y6 i))))
    (Sum.elim
      (Sum.elim
        (fun i => third (eq29ClearedK3_A3 i))
        (fun i => third (eq29ClearedK3_A4 i)))
      (Sum.elim
        (fun i => third (eq29ClearedK3_PQ0 i))
        (fun i => third (eq29ClearedK3_PQ1 i))))

/-- The zero-fiber mass `characterZeroMass` of the eight-block private/residual readout
`termOnePrivateResidualSupportReadout first third`. -/
noncomputable def termOnePrivateResidualSupportMass
    {V : Type v} [Fintype V] [DecidableEq V] [Zero V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) : ℝ := by
  exact characterZeroMass
    (termOnePrivateResidualSupportReadout first third)

/-- At a fixed shared frequency, the private/residual orthogonality product equals the
zero-fiber mass of the eight-block private/residual readout. -/
theorem termOnePrivateResidualOrthogonalityProduct_eq_characterZeroMass
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (first :
      Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 → V)
    (third :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V) :
    termOnePrivateResidualOrthogonalityProduct first third =
      termOnePrivateResidualSupportMass first third := by
  classical
  unfold termOnePrivateResidualOrthogonalityProduct
    termOnePrivateResidualSupportMass
    termOnePrivateResidualSupportReadout
  symm
  repeat'
    rw [characterZeroMass_sum]
  ring

/-- The live integrand at fixed shared frequency and static assignments, before the
K3-complement parts of the two M₃ copies are identified: the four row factors (two M₁ copies,
two M₃ copies) times the three shared characters and the private/residual support mass. -/
noncomputable def MainTheorem.Eq30.fixedSharedTargetLiveCore
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V)
    (first₁ first₂ third₁ third₂ :
      HVertex (termOneD1LiveIndex data) V) : ℝ :=
  (termOneD1CommonAmbientSplitRowFactor data F 0 firstStatic first₁ *
      termOneD1CommonAmbientSplitRowFactor data F 0 firstStatic first₂ *
    (termOneD1CommonAmbientSplitRowFactor data F 2 thirdStatic third₁ *
      termOneD1CommonAmbientSplitRowFactor data F 2 thirdStatic third₂)) *
    (hCharacter B shared.W
      (fun i =>
        termOneD1K1RoleReadout data (first₁ + first₂)
              (eq29ClearedK1_Y1 i) +
          termOneD1K3RoleReadout data (third₁ + third₂)
            (eq29ClearedK3_A1 i)) *
    hCharacter B shared.Y
      (fun i =>
        termOneD1K1RoleReadout data (first₁ + first₂)
              (eq29ClearedK1_Y2 i) +
          termOneD1K3RoleReadout data (third₁ + third₂)
            (eq29ClearedK3_A2 i)) *
    hCharacter B shared.D
      (fun i =>
        termOneD1K1RoleReadout data (first₁ + first₂)
              (eq29ClearedK1_P0pp i) +
          termOneD1K3RoleReadout data (third₁ + third₂)
            (eq29ClearedK3_PQ0pp i)) *
    termOnePrivateResidualSupportMass
      (termOneD1K1RoleReadout data (first₁ + first₂))
      (termOneD1K3RoleReadout data (third₁ + third₂)))

/-- Fubini on the K3 target side at fixed static assignments, first M₁ assignment and shared
`(W,Y,D)`: the complement zero mass identifies the complement coordinates of the two M₃ copies,
leaving two independent selected K3 assignments and one common complement assignment. -/
theorem MainTheorem.Eq30.avg_fixedSharedTargetLiveCore_mul_complementZeroMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V)
    (first₁ : HVertex (termOneD1LiveIndex data) V) :
    Probability.avg (fun third₁ : HVertex (termOneD1LiveIndex data) V =>
      Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun third₂ : HVertex (termOneD1LiveIndex data) V =>
          (termOneD1CommonAmbientSplitRowFactor data F 0 firstStatic first₁ *
                termOneD1CommonAmbientSplitRowFactor
                  data F 0 firstStatic first₂ *
              (termOneD1CommonAmbientSplitRowFactor
                  data F 2 thirdStatic third₁ *
                termOneD1CommonAmbientSplitRowFactor
                  data F 2 thirdStatic third₂)) *
              (hCharacter B shared.W
                (fun i =>
                  termOneD1K1RoleReadout data
                        (first₁ + first₂) (eq29ClearedK1_Y1 i) +
                    termOneD1K3RoleReadout data
                      (third₁ + third₂) (eq29ClearedK3_A1 i)) *
              hCharacter B shared.Y
                (fun i =>
                  termOneD1K1RoleReadout data
                        (first₁ + first₂) (eq29ClearedK1_Y2 i) +
                    termOneD1K3RoleReadout data
                      (third₁ + third₂) (eq29ClearedK3_A2 i)) *
              hCharacter B shared.D
                (fun i =>
                  termOneD1K1RoleReadout data
                        (first₁ + first₂) (eq29ClearedK1_P0pp i) +
                    termOneD1K3RoleReadout data
                      (third₁ + third₂) (eq29ClearedK3_PQ0pp i)) *
              termOnePrivateResidualSupportMass
                (termOneD1K1RoleReadout data (first₁ + first₂))
                (termOneD1K3RoleReadout data (third₁ + third₂)) *
            characterZeroMass
              (termOneD1K3ComplementReadout data (third₁ + third₂)))))) =
      Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun selected₁ :
            HVertex
              (Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
          Probability.avg (fun complement :
              HVertex
                (eq29ClearedK3TargetPComplement data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5
                  data.HN.carriers.phi6 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
            Probability.avg (fun selected₂ :
                HVertex
                  (Eq29.ClearedK3Index data.HN.carriers.sigma1
                    data.HN.carriers.sigma2 data.HN.carriers.sigma3
                    data.HN.carriers.sigma4 data.HN.carriers.psi7a
                    data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
              MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
                firstStatic thirdStatic first₁ first₂
                (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5
                  data.HN.carriers.phi6 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1
                  selected₁ complement)
                (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
                  data.HN.carriers.sigma2 data.HN.carriers.sigma3
                  data.HN.carriers.sigma4 data.HN.carriers.phi5
                  data.HN.carriers.phi6 data.HN.carriers.psi7a
                  data.HN.carriers.d0Right data.HN.carriers.delta1
                  selected₂ complement))))) := by
  calc
    _ = Probability.avg (fun third₁ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
          Probability.avg (fun third₂ : HVertex (termOneD1LiveIndex data) V =>
            MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
                firstStatic thirdStatic first₁ first₂ third₁ third₂ *
              characterZeroMass
                (termOneD1K3ComplementReadout data
                  (third₁ + third₂))))) := by
      apply Probability.avg_eq_of_const
      intro third₁
      apply Probability.avg_eq_of_const
      intro first₂
      apply Probability.avg_eq_of_const
      intro third₂
      unfold MainTheorem.Eq30.fixedSharedTargetLiveCore
      ring
    _ = _ :=
      avg_avg_mul_K3ComplementZeroMass
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1
        (fun third₁ first₂ third₂ =>
          MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
            firstStatic thirdStatic first₁ first₂ third₁ third₂)

/-- The live weight at fixed shared and static assignments, before the K3-complement
diagonal: the average over four live assignments of `fixedSharedTargetLiveCore` times the zero
mass of the K3-complement readout of `third₁ + third₂`. -/
noncomputable def MainTheorem.Eq30.fixedSharedTargetWeightBeforeComplement
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V) : ℝ :=
  Probability.avg (fun first₁ : HVertex (termOneD1LiveIndex data) V =>
    Probability.avg (fun third₁ : HVertex (termOneD1LiveIndex data) V =>
      Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
        Probability.avg (fun third₂ : HVertex (termOneD1LiveIndex data) V =>
          MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
              firstStatic thirdStatic first₁ first₂ third₁ third₂ *
            characterZeroMass
              (termOneD1K3ComplementReadout data (third₁ + third₂))))))

/-- The live weight at fixed shared and static assignments after the K3-complement diagonal:
the two M₃ copies are assembled from two independent selected K3 assignments and one common
complement assignment. -/
noncomputable def MainTheorem.Eq30.fixedSharedTargetWeightAfterComplement
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V) : ℝ :=
  Probability.avg (fun first₁ : HVertex (termOneD1LiveIndex data) V =>
    Probability.avg (fun first₂ : HVertex (termOneD1LiveIndex data) V =>
      Probability.avg (fun selected₁ : TermOneD1K3SelectedAssignment data V =>
        Probability.avg (fun complement : TermOneD1K3ComplementAssignment data V =>
          Probability.avg (fun selected₂ : TermOneD1K3SelectedAssignment data V =>
            MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
              firstStatic thirdStatic first₁ first₂
              (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.phi5
                data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1
                selected₁ complement)
              (eq29ClearedK3TargetPAssemble data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.phi5
                data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1
                selected₂ complement))))))

/-- The K3-complement diagonal in the proof of Lemma 7.2: at fixed shared frequency
and static assignments, `fixedSharedTargetWeightBeforeComplement` equals
`fixedSharedTargetWeightAfterComplement`. -/
theorem MainTheorem.Eq30.fixedSharedTargetWeightBeforeComplement_eq_after
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right)
    (firstStatic thirdStatic : HVertex (termOneD1StaticIndex data) V) :
    MainTheorem.Eq30.fixedSharedTargetWeightBeforeComplement
        data B F shared firstStatic thirdStatic =
      MainTheorem.Eq30.fixedSharedTargetWeightAfterComplement
        data B F shared firstStatic thirdStatic := by
  unfold MainTheorem.Eq30.fixedSharedTargetWeightBeforeComplement
    MainTheorem.Eq30.fixedSharedTargetWeightAfterComplement
  apply Probability.avg_eq_of_const
  intro first₁
  exact avg_avg_mul_K3ComplementZeroMass
    data.HN.carriers.sigma1 data.HN.carriers.sigma2
    data.HN.carriers.sigma3 data.HN.carriers.sigma4
    data.HN.carriers.phi5 data.HN.carriers.phi6
    data.HN.carriers.psi7a data.HN.carriers.d0Right
    data.HN.carriers.delta1
    (fun third₁ first₂ third₂ =>
      MainTheorem.Eq30.fixedSharedTargetLiveCore data B F shared
        firstStatic thirdStatic first₁ first₂ third₁ third₂)

/-- In characteristic two, the common translation of an assignment pair
cancels from its Fourier character. -/
theorem hCharacter_commonTranslation_pair
    {I : Type*} {V : Type v}
    [Fintype I] [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (frequency base first second : I → V) :
    hCharacter B frequency ((base + first) + (base + second)) =
      hCharacter B frequency (first + second) := by
  apply congrArg (hCharacter B frequency)
  funext coordinate
  change
    base coordinate + first coordinate +
        (base coordinate + second coordinate) =
      first coordinate + second coordinate
  rw [show
    base coordinate + first coordinate +
          (base coordinate + second coordinate) =
        (base coordinate + base coordinate) +
          (first coordinate + second coordinate) by
      ac_rfl]
  rw [ZModModule.add_self, zero_add]

/-- The raw split assignment `semanticRawSplitAssignmentEquiv (static, 0)` of a semantic static
assignment with zero live part. -/
noncomputable def MainTheorem.Eq30.semanticStaticRawSplitAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1LiveIndex data) V :=
  MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
    data hnormal (static, 0)

/-- The raw split assignment `semanticRawSplitAssignmentEquiv (0, live)` of a semantic live
assignment with zero static part. -/
noncomputable def MainTheorem.Eq30.semanticLiveRawSplitAssignment
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    HVertex (termOneD1StaticIndex data) V ×
      HVertex (termOneD1LiveIndex data) V :=
  MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
    data hnormal (0, live)

/-- For a frequency with zero static part, the raw split characters of the sum of two live
raw split assignments recombine to the semantic live character
`hCharacter B liveFrequency (firstLive + secondLive)`, so the equation-(29) role sum can be read
in the semantic live coordinates. -/
theorem MainTheorem.Eq30.semanticLiveRawSplit_pairCharacter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (liveFrequency firstLive secondLive :
      HVertex data.source.simultaneousLiveIndex V) :
    let rawFrequency :=
      MainTheorem.Eq30.splitSemanticToRawFrequency
        data hnormal
          ((0 : HVertex (data.source.simultaneousStaticIndex A) V),
            liveFrequency)
    let firstRaw :=
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal firstLive
    let secondRaw :=
      MainTheorem.Eq30.semanticLiveRawSplitAssignment
        data hnormal secondLive
    hCharacter B rawFrequency.1 (firstRaw.1 + secondRaw.1) *
        hCharacter B rawFrequency.2 (firstRaw.2 + secondRaw.2) =
      hCharacter B liveFrequency (firstLive + secondLive) := by
  dsimp only
  unfold MainTheorem.Eq30.semanticLiveRawSplitAssignment
  calc
    _ = hCharacter B
          (MainTheorem.Eq30.semanticToRawFrequency data hnormal
            (Sum.elim
              (0 : HVertex (data.source.simultaneousStaticIndex A) V)
              liveFrequency))
          (MainTheorem.Eq30.semanticRawSplitPairReassembly
            data hnormal 0 firstLive secondLive) := by
        rw [MainTheorem.Eq30.rawPairCharacter_eq_static_mul_live
          data hnormal B 0 liveFrequency firstLive secondLive]
    _ = hCharacter B liveFrequency (firstLive + secondLive) := by
        rw [←
          MainTheorem.Eq30.semanticRawFullPairAssignment_eq_rawPairSum
            data hnormal 0 firstLive secondLive]
        exact
          (MainTheorem.Eq30.semanticLivePairCharacter_eq_rawFullPairCharacter
            data hnormal B liveFrequency firstLive secondLive).symm

/-- The raw split translation of the zero semantic live assignment is zero. -/
theorem MainTheorem.Eq30.semanticLiveRawSplitAssignment_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    MainTheorem.Eq30.semanticLiveRawSplitAssignment
        (V := V) data hnormal 0 = 0 := by
  unfold MainTheorem.Eq30.semanticLiveRawSplitAssignment
  rw [MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply]
  rw [MainTheorem.Eq30.rawSplitAssignmentEquiv_apply]
  apply Prod.ext <;> funext coordinate
  · simp only
    unfold tupleLinearMapAction frequencyCombination
    rw [Fintype.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro coordinate' _
    cases coordinate' with
    | inl value =>
      rw [show
        Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            (0 : HVertex data.source.simultaneousLiveIndex V)
            (Sum.inl value) =
          (0 : V) by rfl, smul_zero]
    | inr value =>
      rw [show
        Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            (0 : HVertex data.source.simultaneousLiveIndex V)
            (Sum.inr value) =
          (0 : V) by rfl, smul_zero]
  · simp only
    unfold tupleLinearMapAction frequencyCombination
    rw [Fintype.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro coordinate' _
    cases coordinate' with
    | inl value =>
      rw [show
        Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            (0 : HVertex data.source.simultaneousLiveIndex V)
            (Sum.inl value) =
          (0 : V) by rfl, smul_zero]
    | inr value =>
      rw [show
        Sum.elim
            (0 : HVertex (data.source.simultaneousStaticIndex A) V)
            (0 : HVertex data.source.simultaneousLiveIndex V)
            (Sum.inr value) =
          (0 : V) by rfl, smul_zero]


end Grassmann.Pseudorandom
