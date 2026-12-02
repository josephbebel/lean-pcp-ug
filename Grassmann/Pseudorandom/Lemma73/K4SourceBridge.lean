import Grassmann.Pseudorandom.Basis26.FourthRowA7.Normalization
import Grassmann.Pseudorandom.Lemma72.Hoisted.FirstFactor
import Grassmann.Pseudorandom.Lemma73.PrivatePresentation

/-!
# Lemma 7.3 of Khot–Minzer–Safra: the `K₄` source map of the fourth row

Part of the formalization of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). This file identifies two descriptions of
how the fourth row reads its `K₄` coordinates; the identification is used by
`termTwoHoistedChartFiber` (module `Grassmann.Pseudorandom.Eq30.TermTwo`).

`MainTheorem.Eq30.finalPaperFourthBatchFourierCoeff` reads the fourth row through
`data.fourthK4SourceMap hnormal`, which is
`funLeft Sum.inl ∘ data.fourthCoefficientSourceMap hnormal`, a composite through
`Module.Basis.equivFun` of the sheared coefficient basis (module
`Grassmann.Pseudorandom.Eq30.FourthRow`). The index layout of Term 2 instead reads the eight
`K₄` roles off named source rows, through `Basis26.NormalForm.sourceK4Map`, which is
`LinearMap.funLeft F2 F2 (termTwoFourthRowK4SourceRow …)`.

## Main results

* `termTwoFourthRowK4TailEquiv`, `termTwoHoistedK4RoleCount`, `termTwoHoistedK4RoleEquiv`: the
  reindexing of the eight `K₄` blocks into the Term 2 role order;
* `fourthK4SourceMap_eq_sourceK4Map`: the two source maps agree, derived from the field
  `Basis26.NormalForm.fourthRowBasis26K4Display` (established in `Basis26.exists_normalForm`)
  and `Basis26.k4Map_injective`;
* `tupleLinearMapAction_fourthK4SourceMap_hoisted`: the fourth-row analogue of
  `MainTheorem.Eq30.tupleLinearMapAction_firstRowSourceMap_hoisted`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-! ## Reindexing the `K₄` roles -/

/-- The eight `K₄` slots are equivalent to the Term 2 role tail `[W Z P Q][Y B T N]`. The
Term 2 analogue of `termOneFirstRowK1TailEquiv`. -/
noncomputable def termTwoFourthRowK4TailEquiv
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ} :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 ≃
      Fin ((sigma1 + sigma3 + phi5 + psi7a) +
        (sigma2 + sigma4 + phi6 + delta1)) :=
  Equiv.ofBijective
    (fun k => ⟨termTwoFourthRowK4TailOffset k,
      termTwoFourthRowK4TailOffset_lt_total k⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun k k' h => termTwoFourthRowK4TailOffset_injective (by
        simpa using congrArg Fin.val h), ?_⟩
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)

@[simp] theorem termTwoFourthRowK4TailEquiv_val
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ}
    (k : Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1) :
    (termTwoFourthRowK4TailEquiv k : ℕ) = termTwoFourthRowK4TailOffset k :=
  rfl

/-- The eight `K₄` blocks at the source counts and the Term 2 role tail at the normal-form
block counts have the same total size. The first-row analogue is
`MainTheorem.Eq30.hoistedK1RoleCount`. -/
theorem MainTheorem.Eq30.termTwoHoistedK4RoleCount
    (data : Basis26.NormalForm A) :
    (data.source.sharedA2.n1 + data.source.sharedA2.n3 +
        data.source.sharedA2.n5 + data.source.a7Rank) +
      (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
        data.source.sharedA2.n6 + data.source.delta1Count) =
      (data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
          data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
          data.HN.carriers.phi6 + data.HN.carriers.delta1) := by
  rw [data.countsMatch.sigma1_eq, data.countsMatch.sigma2_eq,
    data.countsMatch.sigma3_eq, data.countsMatch.sigma4_eq,
    data.countsMatch.phi5_eq, data.countsMatch.phi6_eq,
    data.countsMatch.psi7a_eq, data.countsMatch.delta1_eq]

/-- The paper's eight `K₄` source slots in Term 2 role order, at the source counts used by
`Basis26.NormalForm.sourceK4Map`. The first-row analogue is
`MainTheorem.Eq30.hoistedK1RoleEquiv`. -/
noncomputable def MainTheorem.Eq30.termTwoHoistedK4RoleEquiv
    (data : Basis26.NormalForm A) :
    Eq29.ClearedK4Index data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.delta1Count ≃
      Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
          data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
          data.HN.carriers.phi6 + data.HN.carriers.delta1)) :=
  termTwoFourthRowK4TailEquiv.trans
    (finCongr (MainTheorem.Eq30.termTwoHoistedK4RoleCount data))

/-- The role position of a `K₄` slot is its tail offset. -/
theorem MainTheorem.Eq30.termTwoHoistedK4RoleEquiv_val
    (data : Basis26.NormalForm A)
    (k : Eq29.ClearedK4Index data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.delta1Count) :
    ((MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k : Fin _) : ℕ) =
      termTwoFourthRowK4TailOffset k :=
  rfl

/-- The eight `K₄` blocks of source rows start at the end of the Term 2 `Qt` window. The
first-row analogue is `MainTheorem.Eq30.hoistedK1SourceBase`. -/
theorem MainTheorem.Eq30.termTwoHoistedK4SourceBase
    (data : Basis26.NormalForm A) :
    idx.1 -
        ((data.source.sharedA2.n1 + data.source.sharedA2.n3 +
            data.source.sharedA2.n5 + data.source.a7Rank) +
          (data.source.sharedA2.n2 + data.source.sharedA2.n4 +
            data.source.sharedA2.n6 + data.source.delta1Count)) =
      (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
        (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) := by
  have hR := MainTheorem.Eq30.termTwoHoistedK4RoleCount data
  have hlayout := termTwoPrefixRankLayout_data data
  omega

/-! ## The source-map identification -/

-- `maxHeartbeats` is raised: at the default the elaboration times out at `whnf`, even with
-- the pointwise `funext k; rfl` used below in place of a map-level `rfl`.
set_option maxHeartbeats 1000000 in
/-- The ambient coordinate map of the fourth row, composed with the fourth row's coefficient
map, is the paper's `K₄` map applied to the `K₄` source coordinates.

`Basis26.FourthRow.ambientLiveMap`, restricted to the row space of the fourth row, is
`physicalLiveMap = coefficientLiveMap ∘ physicalToCoefficient`, and
`coefficientLiveMap = k4Map ∘ basisLeftCoordinateMap`. Since `fourthK4SourceMap` is
`funLeft Sum.inl ∘ equivFun ∘ physicalToCoefficient ∘ fourthSourceToPhysical` and
`basisLeftCoordinateMap b = funLeft Sum.inl ∘ b.equivFun`, the two sides agree.

This half of `fourthK4SourceMap_eq_sourceK4Map` holds for any fourth matrix; the half specific
to the construction is the field `Basis26.NormalForm.fourthRowBasis26K4Display`. -/
theorem Basis26.NormalForm.fourthAmbientLiveMap_comp_coeffMap_three
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (data.fourthAmbientLiveMap hnormal).comp (data.HN.coeffMap 3) =
      data.fourthK4Map.comp (data.fourthK4SourceMap hnormal) := by
  apply LinearMap.ext
  intro T
  have hdom :=
    Basis26.FourthRow.ambientLiveMap_domRestrict A hnormal data.hUsup
      data.source.sharedA2 data.source.finePartition
  -- The `K₄` coefficient readout of `T` is the left-coordinate projection of
  -- the transported vector. This equation is proved pointwise:
  -- checking it by `rfl` at the level of the maps forces `whnf` through the
  -- whole `liveStaticCoefficientBasis` and times out.
  have hleft :
      basisLeftCoordinateMap
          (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
            data.source.finePartition)
          (Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
            data.hUsup (data.fourthSourceToPhysical T)) =
        data.fourthK4SourceMap hnormal T := by
    funext k
    rfl
  calc (data.fourthAmbientLiveMap hnormal) (data.HN.coeffMap 3 T)
      = Basis26.FourthRow.physicalLiveMap A hnormal data.hUsup
          data.source.sharedA2 data.source.finePartition
          (data.fourthSourceToPhysical T) :=
        LinearMap.congr_fun hdom (data.fourthSourceToPhysical T)
    _ = data.fourthK4Map
          (basisLeftCoordinateMap
            (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
              data.source.finePartition)
            (Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
              data.hUsup (data.fourthSourceToPhysical T))) := by
        simp only [Basis26.FourthRow.physicalLiveMap,
          Basis26.FourthRow.coefficientLiveMap,
          Basis26.NormalForm.fourthK4Map, LinearMap.comp_apply]
    _ = data.fourthK4Map (data.fourthK4SourceMap hnormal T) := by rw [hleft]

-- `maxHeartbeats` is raised: at the default, the statement and `obtain` below time out at
-- `whnf`, from the cost of unfolding `fourthRowBasis26K4Display`.
set_option maxHeartbeats 1000000 in
/-- The `K₄` source map of the fourth row is the readout of the eight named Term 2 source
rows: each `K₄` column of `data.fourthCoefficientSourceMap hnormal` is a single ambient source
row, placed at `idx.1 − R + termTwoFourthRowK4TailOffset k`.

This is the fourth-row analogue of the row display of the first row in eq. (26), and as for the
first row it is a fact about the fourth row of this construction:

* the fourth-row display is the field `Basis26.NormalForm.fourthRowBasis26K4Display`, the
  counterpart of `m1FirstRowK1SourceRowDisplay` / `m1FirstRowPhysicalQtSourceRowDisplay`;
* it is established in `Basis26.exists_normalForm` from
  `Basis26.exists_fourthRowWithBasis26Law`, which gives a matrix `C₄` with the same row space
  and `ambientLiveMap ∘ C₄ = k4Map ∘ funLeft (termTwoFourthRowK4SourceRow _)`; that `C₄`
  becomes the fourth row of the normal form through `NormalForm.Positive.withFourthRow`;
* `Basis26.k4Map_injective` makes the `K₄` readout unique, which turns that identity into
  this equation of source maps. -/
theorem Basis26.NormalForm.fourthK4SourceMap_eq_sourceK4Map
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.fourthK4SourceMap hnormal = data.sourceK4Map := by
  classical
  obtain ⟨rho, hpos, hlaw⟩ := data.fourthRowBasis26K4Display
  have hsource : data.sourceK4Map = LinearMap.funLeft F2 F2 rho := by
    have hrho :
        rho = termTwoFourthRowK4SourceRow
          (Basis26.NormalForm.sourceK4Tail_le_dataRank data) := by
      funext k
      apply Fin.ext
      rw [hpos k]
      rfl
    rw [hrho]
    rfl
  have hkey := data.fourthAmbientLiveMap_comp_coeffMap_three hnormal
  apply LinearMap.ext
  intro T
  rw [hsource]
  exact Basis26.k4Map_injective
    data.source.sharedA2.n1 data.source.sharedA2.n2
    data.source.sharedA2.n3 data.source.sharedA2.n4
    data.source.sharedA2.n5 data.source.sharedA2.n6
    data.source.a7Rank data.source.a7ComplementCount
    data.source.delta1Count
    ((LinearMap.congr_fun hkey T).symm.trans (LinearMap.congr_fun hlaw T))

/-- The `K₄` source map of the fourth row is `funLeft` along the named Term 2 source rows.
Immediate from `fourthK4SourceMap_eq_sourceK4Map`. -/
theorem Basis26.NormalForm.fourthK4SourceMap_eq_funLeft
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.fourthK4SourceMap hnormal =
      LinearMap.funLeft F2 F2
        (termTwoFourthRowK4SourceRow
          (Basis26.NormalForm.sourceK4Tail_le_dataRank data)) :=
  data.fourthK4SourceMap_eq_sourceK4Map hnormal

/-! ## The source-map identification in the Term 2 index layout -/

/-- The `K₄` source-map identification in the index layout used by
`termTwoHoistedChartFiber`: acting by the fourth row's `K₄` source map places the eight role
values in the final `p + q` source rows and vanishes on the Term 2 prefix and on the Term 2
`Qt` window. The first-row analogue is
`MainTheorem.Eq30.tupleLinearMapAction_firstRowSourceMap_hoisted`. The proof uses
`fourthK4SourceMap_eq_sourceK4Map`. -/
theorem MainTheorem.Eq30.tupleLinearMapAction_fourthK4SourceMap_hoisted
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (roleValues :
      Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
          data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
        (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
          data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V) :
    (fun j : Fin ((idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) =>
        tupleLinearMapAction (data.fourthK4SourceMap hnormal)
          (fun k => roleValues
            (MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data k))
          (Fin.cast (termTwoPrefixRankLayout_data data) j)) =
      Fin.append
        (0 : Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
        (Fin.append
          (0 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)
          roleValues) := by
  classical
  have hbase := MainTheorem.Eq30.termTwoHoistedK4SourceBase data
  have hmap := data.fourthK4SourceMap_eq_funLeft hnormal
  have hinj : Function.Injective
      (termTwoFourthRowK4SourceRow
        (Basis26.NormalForm.sourceK4Tail_le_dataRank data)) := by
    intro a b hab
    apply termTwoFourthRowK4TailOffset_injective
    have hv := congrArg Fin.val hab
    dsimp only [termTwoFourthRowK4SourceRow] at hv
    omega
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro left
    rw [Fin.append_left, hmap]
    show tupleLinearMapAction _ _ _ = (0 : Fin _ → V) left
    rw [Pi.zero_apply]
    refine tupleLinearMapAction_funLeft_apply_not_selected _ _ _ ?_
    rintro ⟨k, hk⟩
    have hval : (termTwoFourthRowK4SourceRow
        (Basis26.NormalForm.sourceK4Tail_le_dataRank data) k : ℕ) =
        (left : ℕ) := by
      rw [hk]; rfl
    have hoff := termTwoFourthRowK4TailOffset_lt_total k
    dsimp only [termTwoFourthRowK4SourceRow] at hval
    have hleft := left.isLt
    omega
  · intro rest
    refine Fin.addCases ?_ ?_ rest
    · intro mid
      rw [Fin.append_right, Fin.append_left, hmap]
      show tupleLinearMapAction _ _ _ = (0 : Fin _ → V) mid
      rw [Pi.zero_apply]
      refine tupleLinearMapAction_funLeft_apply_not_selected _ _ _ ?_
      rintro ⟨k, hk⟩
      have hval : (termTwoFourthRowK4SourceRow
          (Basis26.NormalForm.sourceK4Tail_le_dataRank data) k : ℕ) =
          (idx.1 -
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                  data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                  data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
            (mid : ℕ) := by
        rw [hk]; rfl
      have hoff := termTwoFourthRowK4TailOffset_lt_total k
      dsimp only [termTwoFourthRowK4SourceRow] at hval
      have hmid := mid.isLt
      omega
    · intro role
      rw [Fin.append_right, Fin.append_right, hmap]
      have hoff : termTwoFourthRowK4TailOffset
          ((MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data).symm role) =
            (role : ℕ) := by
        have hv := MainTheorem.Eq30.termTwoHoistedK4RoleEquiv_val data
          ((MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data).symm role)
        rw [Equiv.apply_symm_apply] at hv
        exact hv.symm
      have hrow :
          Fin.cast (termTwoPrefixRankLayout_data data)
              (Fin.natAdd _ (Fin.natAdd _ role)) =
            termTwoFourthRowK4SourceRow
              (Basis26.NormalForm.sourceK4Tail_le_dataRank data)
              ((MainTheorem.Eq30.termTwoHoistedK4RoleEquiv data).symm role) := by
        apply Fin.ext
        dsimp only [termTwoFourthRowK4SourceRow]
        rw [hoff]
        show (idx.1 -
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                  data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                  data.HN.carriers.phi6 + data.HN.carriers.delta1)))) +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              (role : ℕ)) = _
        omega
      rw [hrow, tupleLinearMapAction_funLeft_apply_selected _ hinj,
        Equiv.apply_symm_apply]

end Grassmann.Pseudorandom
