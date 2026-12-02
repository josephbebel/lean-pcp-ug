import Grassmann.Pseudorandom.Eq30.StaticBatch.Basic
import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedRowPullback
import Grassmann.Pseudorandom.Lemma72.FirstSourceAction
import Grassmann.Pseudorandom.Lemma72.Disintegration.RawFrequencyFiber
import Grassmann.Pseudorandom.Lemma72.Disintegration.SharedPrefixPair

/-!
# Joint batch characters under the coordinate change in Lemma 7.2

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). A *batch* is a group of static coordinates averaged in
one Cauchy–Schwarz step of equation (30). After orthogonality in the `Γ̄` (`GammaBar`, the `u`
variables outside the `A₁₂` pivots) and private-`Δ` (the private copies of `Δ₂ ∪ … ∪ Δ_m`)
coordinates, four characters remain; `avg_jointBatchCharacters_eq_raw` shows that their joint
average is unchanged when all four frequencies and assignments are transported from basis (26)
("semantic") to form (18) ("raw") coordinates. The file also shows that the prefix and `Qt` rows
(`Qt` is the block of `M₁`-private batches, the `t`-block of Lemma 3.20) read off from the raw
static assignment are the initial rows of the paper-row assignment
(`rawPrefixTail_eq_paperPrefixTail`) and are uniformly distributed
(`avg_semanticSplit_prefixTailReadout`). Statements "assuming `hb`" take
`hb : data.form18Basis = data.migratedForm18Basis`, i.e. the form-(18) basis is basis (26)
indexed by the form-(18) variable names.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The raw form-(18) static coordinates obtained from one semantic static
batch assignment with zero semantic live values. -/
noncomputable def MainTheorem.Eq30.rawStaticAssignmentOfBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gamma : MainTheorem.Eq30.StaticGammaBar data V)
    (psi : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V) :
    HVertex (termOneD1StaticIndex data) V :=
  (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv data hnormal
    (MainTheorem.Eq30.staticAssignmentOfBatches
      data V outer gamma psi deltaP deltaQ, 0)).1

/-- The joint `M₁`/`M₃` five-batch character kernel is unchanged when all four
frequencies and assignments are transported to raw form-(18) coordinates. -/
theorem MainTheorem.Eq30.avg_jointBatchCharacters_eq_raw
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (firstLive thirdLive : data.source.simultaneousLiveIndex → V)
    (first₁ first₂ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber
        data hnormal firstLive)
    (third₁ third₂ :
      MainTheorem.Eq30.SemanticStaticFrequencyFiber
        data hnormal thirdLive) :
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      Probability.avg (fun firstGamma : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun firstDelta : MainTheorem.Eq30.StaticDelta data V =>
            hCharacter B
                ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                  data hnormal).symm first₁).1
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer firstGamma 0 firstDelta 0) *
              hCharacter B
                ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                  data hnormal).symm first₂).1
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer firstGamma 0 firstDelta 0))) *
        Probability.avg (fun thirdGamma : MainTheorem.Eq30.StaticGammaBar data V =>
          Probability.avg (fun thirdDelta : MainTheorem.Eq30.StaticDelta data V =>
            hCharacter B
                ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                  data hnormal).symm third₁).1
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer thirdGamma 0 0 thirdDelta) *
              hCharacter B
                ((MainTheorem.Eq30.semanticRawSplitFrequencyEquiv
                  data hnormal).symm third₂).1
                (MainTheorem.Eq30.staticAssignmentOfBatches
                  data V outer thirdGamma 0 0 thirdDelta)))) =
      Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
          Probability.avg (fun firstGamma : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun firstDelta : MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B
                  (MainTheorem.Eq30.rawSplitFrequency
                      data first₁.1.1 first₁.1.2 +
                    MainTheorem.Eq30.rawSplitFrequency
                      data first₂.1.1 first₂.1.2)
                  (tupleLinearMapAction
                    (data.form18ToBasis26CoordinateEquiv
                      hnormal).toLinearMap
                    (Sum.elim
                      (MainTheorem.Eq30.staticAssignmentOfBatches
                        data V outer firstGamma 0 firstDelta 0) 0)))) *
          Probability.avg (fun thirdGamma : MainTheorem.Eq30.StaticGammaBar data V =>
            Probability.avg (fun thirdDelta : MainTheorem.Eq30.StaticDelta data V =>
              hCharacter B
                  (MainTheorem.Eq30.rawSplitFrequency
                      data third₁.1.1 third₁.1.2 +
                    MainTheorem.Eq30.rawSplitFrequency
                      data third₂.1.1 third₂.1.2)
                  (tupleLinearMapAction
                    (data.form18ToBasis26CoordinateEquiv
                      hnormal).toLinearMap
                    (Sum.elim
                      (MainTheorem.Eq30.staticAssignmentOfBatches
                        data V outer thirdGamma 0 0 thirdDelta) 0))))) := by
  apply congrArg Probability.avg
  funext outer
  apply congrArg₂ (· * ·)
  · apply congrArg Probability.avg
    funext firstGamma
    apply congrArg Probability.avg
    funext firstDelta
    rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
      data hnormal B firstLive first₁]
    rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
      data hnormal B firstLive first₂]
    rw [← hCharacter_add]
    rfl
  · apply congrArg Probability.avg
    funext thirdGamma
    apply congrArg Probability.avg
    funext thirdDelta
    rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
      data hnormal B thirdLive third₁]
    rw [MainTheorem.Eq30.semanticStaticCharacter_eq_rawFiberCharacter
      data hnormal B thirdLive third₂]
    rw [← hCharacter_add]
    rfl

/-- Evaluating a paper row `C` on a semantic assignment with zero live part equals evaluating
`data.paperStaticMap C` (the restriction of `C` to the static coordinates) on the static
assignment. -/
theorem MainTheorem.Eq30.paperRowAction_zeroLive_eq_staticAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V) :
    tupleLinearMapAction C
        (fun coordinate => Sum.elim static 0 (data.paperSplit coordinate)) =
      tupleLinearMapAction (data.paperStaticMap C) static := by
  funext k
  change frequencyCombination
      (fun coordinate => Sum.elim static 0 (data.paperSplit coordinate))
        (((C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
            (Pi.single k 1)) =
    frequencyCombination static
      ((LinearMap.funLeft F2 F2
        (fun coordinate => data.paperSplit.symm (Sum.inl coordinate)))
          (((C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
            (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2))
              (Pi.single k 1)))
  rw [frequencyCombination_comp_equiv data.paperSplit]
  unfold frequencyCombination
  repeat rw [Fintype.linearCombination_apply]
  rw [Fintype.sum_sum_type]
  simp [LinearMap.funLeft_apply]

/-- Assuming `hb`, the prefix and the `M₁`-private static tail read off by
`termOneD1StaticSourceLayout` from the raw static part of a transported assignment are the
corresponding initial rows of the evaluation of the semantic assignment by paper row `0` (`M₁`).
The raw live component contributes only to the seven final `M₁` role rows, so it does not enter
this block. -/
theorem MainTheorem.Eq30.rawPrefixTail_eq_paperPrefixTail
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (live : HVertex data.source.simultaneousLiveIndex V) :
    Fin.append
        (termOneD1StaticSourceLayout data
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, live)).1).1.1
        (termOneD1StaticSourceLayout data
          (MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
            data hnormal (static, live)).1).1.2 =
      fun j =>
        tupleLinearMapAction
            (data.paperRows hnormal 0)
            (fun coordinate =>
              Sum.elim static live (data.paperSplit coordinate))
          (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
            (Fin.castAdd _ j)) := by
  classical
  let raw :=
    MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
      data hnormal (static, live)
  funext j
  change Fin (termOneD1PrefixStaticTailLength data) at j
  let k : Fin idx.1 :=
    Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
      (Fin.castAdd _ j)
  have hsource :
      termOneD1PrefixStaticTailSourceMap data (Pi.single j (1 : F2)) =
        Pi.single
          (Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data)
            (Fin.castAdd _ j)) (1 : F2) := by
    funext source
    let source' :=
      Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data).symm source
    have hsource' :
        source =
          Fin.cast (termOneD1PrefixStaticTail_add_liveRoleLength data) source' := by
      simp [source']
    rw [hsource']
    simp only [termOneD1PrefixStaticTailSourceMap, LinearMap.coe_mk,
      AddHom.coe_mk, finTupleCast_apply, Fin.cast_inj, Pi.single_apply]
    change Fin.append (Pi.single j (1 : F2)) 0 source' =
      if source' = Fin.castAdd _ j then 1 else 0
    refine Fin.addCases (m := termOneD1PrefixStaticTailLength data)
      (n := (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)) ?_ ?_ source'
    · intro source
      simp [Fin.append, Pi.single_apply]
    · intro source
      have hne : Fin.natAdd (termOneD1PrefixStaticTailLength data) source ≠
          Fin.castAdd _ j := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp [Fin.append, hne]
  have hlive :
      tupleLinearMapAction data.m1LiveCoeffMap raw.2 k = 0 := by
    unfold tupleLinearMapAction
    dsimp only [k]
    rw [← hsource]
    rw [termOneD1_m1LiveCoeffMap_prefixStaticTailSourceMap_eq_zero
      data hb]
    simp [frequencyCombination]
  have hsplit := frequencyCombination_reprCoeffMapFun_split
    data 0 data.m1LiveCoeffMap rfl raw.1 raw.2 (Pi.single k 1)
  have hraw :
      tupleLinearMapAction (termOneD1StaticCoeffMap data 0) raw.1 k =
        frequencyCombination
          (fun coordinate =>
            Sum.elim raw.1 raw.2 (data.blockSplitEquiv coordinate))
          (data.reprCoeffMapFun 0 (Pi.single k 1)) := by
    change _ =
      tupleLinearMapAction (termOneD1StaticCoeffMap data 0) raw.1 k +
        tupleLinearMapAction data.m1LiveCoeffMap raw.2 k at hsplit
    rw [hlive, add_zero] at hsplit
    exact hsplit.symm
  let rawFin : Fin (Fintype.card data.form18BasisIndex) → V :=
    tupleLinearMapAction
      (data.form18ToBasis26CoordinateEquiv hnormal).toLinearMap
      (Sum.elim static live)
  let paperAssignment : Fin data.paperDimension → V :=
    fun coordinate => Sum.elim static live (data.paperSplit coordinate)
  have hrawBasis :
      (fun coordinate =>
        Sum.elim raw.1 raw.2 (data.blockSplitEquiv coordinate)) =
        fun coordinate =>
          rawFin (termOneReprAmbientEquiv data coordinate) := by
    have hrawSplit :
        raw = MainTheorem.Eq30.rawSplitAssignmentEquiv data rawFin := by
      simpa [raw, rawFin] using
        MainTheorem.Eq30.semanticRawSplitAssignmentEquiv_apply
          data hnormal (static, live)
    funext coordinate
    rw [hrawSplit]
    simpa [termOneReprSplit] using
      MainTheorem.Eq30.rawSplitAssignment_reassemble data rawFin
        (termOneReprAmbientEquiv data coordinate)
  have hrawFin :
      rawFin =
        tupleLinearMapAction
          (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap
          paperAssignment := by
    have hreindex := tupleLinearMapAction_funCongrLeft_eq_arrowCongr
      data.paperSplit.symm (Sum.elim static live)
    change tupleLinearMapAction
        (LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm).toLinearMap
        (Sum.elim static live) = paperAssignment at hreindex
    have hreindex' :
        tupleLinearMapAction
            (LinearEquiv.funCongrLeft F2 F2
            data.paperSplit.symm).toLinearMap
            (Sum.elim static live) =
          paperAssignment := by
      funext coordinate
      rw [congrFun hreindex coordinate]
    unfold rawFin paperAssignment
    unfold Basis26.NormalForm.form18ToBasis26CoordinateEquiv
    change tupleLinearMapAction
        ((LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm).toLinearMap.comp
          (data.form18ToPaperCoordinateEquiv hnormal).toLinearMap)
        (Sum.elim static live) = _
    rw [← tupleLinearMapAction_comp]
    rw [hreindex']
  change Fin.append
      (termOneD1StaticSourceLayout data raw.1).1.1
      (termOneD1StaticSourceLayout data raw.1).1.2 j = _
  calc
    Fin.append
        (termOneD1StaticSourceLayout data raw.1).1.1
        (termOneD1StaticSourceLayout data raw.1).1.2 j =
        termOneD1LayoutFrequency data
          (termOneD1StaticSourceLayout data raw.1) k := by
      symm
      simpa [k] using termOneD1LayoutFrequency_prefixStaticTail data
        (termOneD1StaticSourceLayout data raw.1).1.1
        (termOneD1StaticSourceLayout data raw.1).1.2
        (termOneD1StaticSourceLayout data raw.1).2.1
        (termOneD1StaticSourceLayout data raw.1).2.2 j
    _ = tupleLinearMapAction
          (termOneD1StaticCoeffMap data 0) raw.1 k := by
      rw [termOneD1LayoutFrequency_staticSourceLayout]
    _ = frequencyCombination
          (fun coordinate =>
            Sum.elim raw.1 raw.2 (data.blockSplitEquiv coordinate))
          (data.reprCoeffMapFun 0 (Pi.single k 1)) := hraw
    _ = tupleLinearMapAction
          (data.paperRows hnormal 0) paperAssignment k := by
      rw [hrawBasis]
      change tupleLinearMapAction
          (data.reprCoeffFullRowRankMap 0)
          (fun coordinate =>
            rawFin (termOneReprAmbientEquiv data coordinate)) k = _
      have hrelabel :=
        FullRowRankMap.tupleLinearMapAction_codomainEquivAction
          (termOneReprAmbientEquiv data) (data.reprCoeffFullRowRankMap 0)
          (fun coordinate =>
            rawFin (termOneReprAmbientEquiv data coordinate))
      have harrow :
          (Equiv.arrowCongr (termOneReprAmbientEquiv data) (Equiv.refl V))
              (fun coordinate =>
                rawFin (termOneReprAmbientEquiv data coordinate)) =
            rawFin := by
        funext coordinate
        simp
      have hrelabelAt := congrFun hrelabel k
      rw [harrow] at hrelabelAt
      change tupleLinearMapAction (termOneCreprFin data 0) rawFin k =
        tupleLinearMapAction (data.reprCoeffFullRowRankMap 0)
          (fun coordinate =>
            rawFin (termOneReprAmbientEquiv data coordinate)) k at hrelabelAt
      rw [← hrelabelAt]
      rw [hrawFin]
      rw [← FullRowRankMap.tupleLinearMapAction_codomainLinEquivAction
        (data.form18ToPaperCoordinateEquiv hnormal)
        (termOneCreprFin data 0) paperAssignment]
      rw [← data.paperRows_eq_form18ToPaperAction hnormal 0]

/-- Under the basis-(26)/form-(18) assignment change (and assuming `hb`), the prefix and `Qt`
rows read off from the raw static assignment by `termOneD1StaticSourceLayout` are uniformly
distributed: averaging `weight pref Qt` over uniform semantic static and live assignments equals
its average over independent uniform `pref` and `Qt`. -/
theorem MainTheorem.Eq30.avg_semanticSplit_prefixTailReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (weight :
      HVertex (Fin (termOneD1PrefixLength data)) V →
        HVertex
          (Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar)) V → ℝ) :
    Probability.avg
        (fun semanticStatic :
            HVertex (data.source.simultaneousStaticIndex A) V =>
          Probability.avg
            (fun semanticLive :
                HVertex data.source.simultaneousLiveIndex V =>
              let raw :=
                MainTheorem.Eq30.semanticRawSplitAssignmentEquiv
                  data hnormal (semanticStatic, semanticLive)
              weight
                (termOneD1StaticSourceLayout data raw.1).1.1
                (termOneD1StaticSourceLayout data raw.1).1.2)) =
      Probability.avg
        (fun pref : HVertex (Fin (termOneD1PrefixLength data)) V =>
          Probability.avg
            (fun Qt :
                HVertex
                  (Fin (data.HN.carriers.r13 +
                    data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 +
                    data.HN.carriers.omega2 +
                    data.HN.carriers.v +
                    data.HN.carriers.gammaBar)) V =>
              weight pref Qt)) := by
  calc
    _ = Probability.avg
        (fun rawStatic : HVertex (termOneD1StaticIndex data) V =>
          Probability.avg
            (fun _rawLive : HVertex (termOneD1LiveIndex data) V =>
              weight
                (termOneD1StaticSourceLayout data rawStatic).1.1
                (termOneD1StaticSourceLayout data rawStatic).1.2)) := by
          exact MainTheorem.Eq30.avg_semanticSplit_eq_avg_rawSplit
            data hnormal
              (fun raw =>
                weight
                  (termOneD1StaticSourceLayout data raw.1).1.1
                  (termOneD1StaticSourceLayout data raw.1).1.2)
    _ = Probability.avg
        (fun rawStatic : HVertex (termOneD1StaticIndex data) V =>
          weight
            (termOneD1StaticSourceLayout data rawStatic).1.1
            (termOneD1StaticSourceLayout data rawStatic).1.2) := by
          apply congrArg Probability.avg
          funext rawStatic
          rw [Probability.avg_const]
    _ = _ :=
      avg_comp_termOneD1StaticSourceLayout_prefixTail
        data hb weight

end Grassmann.Pseudorandom
