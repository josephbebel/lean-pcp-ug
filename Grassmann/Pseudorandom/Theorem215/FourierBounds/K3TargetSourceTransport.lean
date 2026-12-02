import Grassmann.Pseudorandom.Theorem215.FourierBounds.ShiftedCompanionParseval

/-!
# The `K₃` coordinates inside the live coordinates of Section 7

Reindexing lemmas for the proof of Theorem 2.15 in Section 7 (Lemmas 7.2 and 7.3) of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006). In Section 7 the inputs of each `f_{=i}(M_s x)` are split as `(J_s, K_s)`. Here the
`K`-coordinates are called *live* (indexed by `CleanKVariableIndex`) and the `J`-coordinates
*static*. The seven inputs of `λ₃` (the blocks `a_{Σ₁}, …, a_{Σ₄}` and `(p+q)_{Δ₀'}`,
`(p+q)_{Δ₀''}`, `(p+q)_{Δ₁}`) are indexed by `Eq29.ClearedK3Index`, and `eq29ClearedK3TargetP`
sends each of them to a live coordinate (a `(p+q)` block to its `p` copy).

## Main results

* `avg_cleanKVariableIndex_split_K3TargetPRange` and
  `sum_cleanKVariableIndex_eq_sum_K3TargetP_complement`: averages and sums over the live
  coordinates split into the image of `eq29ClearedK3TargetP` and its complement.
* `MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_pullbackAvgSq`: the diagonal
  Fourier sum `∑_{T₂,T₄} f̂(T₂) f̂(T₄) [m3K3SourceMap T₂ = m3K3SourceMap T₄]` is the `L²` mass
  of the zoom-level table pulled back along `m3K3SourceMap`.
* `MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_m1_m3LiveCoeffMap` and its
  `(M₄, M₂)` analogue: the paired-frequency constraint `sourceFourFreqSplitPairEq`
  (`M_s(T₁+T₃) = M_t(T₂+T₄)` in the coordinates of basis (26)) is a condition on the static
  coordinates together with an equality of live coefficient maps.
* `MainTheorem.FourierBounds.sum_sourceFourFreq_eq_termOneRankLayoutPair`: the sum over
  frequency quadruples reindexed by the Term₁ rank layout of `T₁` and `T₃` (the Lemma 3.20
  layout of a frequency as a free prefix `pref`, the block `Qt` of coordinates private to the
  factor, and shared and left tails).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Fourier.NormalForm in
/-- The split average `eq29ClearedK3TargetPRangeSplitAvg`, taken over the range of
`eq29ClearedK3TargetP` and its complement, equals `eq29ClearedK3TargetPSplitAvg`, in which the
range is reindexed by the `K₃` source index `Eq29.ClearedK3Index`. -/
theorem eq29ClearedK3TargetPRangeSplitAvg_eq_splitAvg
    {V : Type v} [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ) :
    eq29ClearedK3TargetPRangeSplitAvg sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 F =
      eq29ClearedK3TargetPSplitAvg sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 F := by
  classical
  unfold eq29ClearedK3TargetPRangeSplitAvg
  unfold eq29ClearedK3TargetPSplitAvg
  unfold eq29ClearedK3TargetPRangeAssemble
  unfold eq29ClearedK3TargetPAssemble
  exact
    (avg_comp_equiv
      (Equiv.arrowCongr
        (eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1)
        (Equiv.refl V))
      (fun selected :
          HVertex
            (eq29ClearedK3TargetPRange sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1) V =>
        Probability.avg (fun complement :
            HVertex
              (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3
                sigma4 phi5 phi6 psi7a d0Right delta1) V =>
          F (eq29ClearedK3TargetPRangeAssemble sigma1 sigma2 sigma3
            sigma4 phi5 phi6 psi7a d0Right delta1 selected complement)))).symm

open Fourier.NormalForm in
/--
The uniform average of a function of the live coordinates equals its iterated average over the
seven `K₃` `P`-copy target coordinates (indexed by `Eq29.ClearedK3Index`) and over the
complementary live coordinates.
-/
theorem avg_cleanKVariableIndex_split_K3TargetPRange
    {V : Type v} [Fintype V] [Nonempty V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (F :
      HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V → ℝ) :
    Probability.avg F =
      eq29ClearedK3TargetPSplitAvg sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 F := by
  exact
    (avg_cleanKVariableIndex_eq_K3TargetPRangeSplitAvg sigma1 sigma2 sigma3
      sigma4 phi5 phi6 psi7a d0Right delta1 F).trans
      (eq29ClearedK3TargetPRangeSplitAvg_eq_splitAvg sigma1 sigma2
        sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 F)

open Fourier.NormalForm in
/-- The equivalence between pairs (a function on the `K₃` source index, a function on the
complement of the image of `eq29ClearedK3TargetP`) and functions on the live coordinates; it
sends a pair to `eq29ClearedK3TargetPAssemble selected complement`. -/
noncomputable def eq29ClearedK3TargetPFrequencySplitEquiv
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    ((Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1 → V) ×
      (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 → V)) ≃
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) :=
  (Equiv.prodCongr
      (Equiv.arrowCongr
        (eq29ClearedK3TargetPRangeEquiv sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) (Equiv.refl V))
      (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.arrowCongr
        (Equiv.sumCompl
          (eq29ClearedK3TargetPInRange sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1)) (Equiv.refl V)))

open Fourier.NormalForm in
@[simp] theorem eq29ClearedK3TargetPFrequencySplitEquiv_apply
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
        delta1 → V)
    (complement :
      eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 → V) :
    eq29ClearedK3TargetPFrequencySplitEquiv sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 (selected, complement) =
      eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 selected complement := by
  rfl

open Fourier.NormalForm in
/-- A sum over live frequencies equals the iterated sum over the `K₃` source part and the
complementary part, reassembled by `eq29ClearedK3TargetPAssemble`. -/
theorem sum_cleanKVariableIndex_eq_sum_K3TargetP_complement
    {V : Type v} [Fintype V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (G :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) → ℝ) :
    (∑ liveFreq, G liveFreq) =
      ∑ selected :
          Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 → V,
        ∑ complement :
            eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 → V,
          G (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1 selected complement) := by
  classical
  let : Fintype
      ((Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
          d0Right delta1 → V) ×
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 → V)) :=
    instFintypeProd _ _
  calc
    (∑ liveFreq, G liveFreq) =
        ∑ pair, G
          (eq29ClearedK3TargetPFrequencySplitEquiv sigma1 sigma2
            sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 pair) :=
      (Equiv.sum_comp
        (eq29ClearedK3TargetPFrequencySplitEquiv sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1) G).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

open Fourier.NormalForm in
/-- The reindexing of `sum_cleanKVariableIndex_eq_sum_K3TargetP_complement` for a function of a
frequency `L` and its translate `L + shift`; both are split into their `K₃` and complementary
parts. Used for the `M₃` autocorrelation in Lemma 7.2. -/
theorem sum_cleanKVariableIndex_shifted_eq_sum_K3TargetP_complement
    {V : Type v} [Fintype V] [Add V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (G :
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) →
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1 → V) → ℝ)
    (shift :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1 → V) :
    (∑ liveFreq, G liveFreq (fun live => liveFreq live + shift live)) =
      ∑ selected :
          Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a
            d0Right delta1 → V,
        ∑ complement :
            eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 → V,
          G
            (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1 selected complement)
            (eq29ClearedK3TargetPAssemble sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1
              (fun k =>
                selected k +
                  shift
                    (eq29ClearedK3TargetP
                      (sigma1 := sigma1) (sigma2 := sigma2)
                      (sigma3 := sigma3) (sigma4 := sigma4) (phi5 := phi5)
                      (phi6 := phi6) (psi7a := psi7a)
                      (d0Right := d0Right) (delta1 := delta1) k))
              (fun k => complement k + shift k.1)) := by
  rw [sum_cleanKVariableIndex_eq_sum_K3TargetP_complement]
  apply Finset.sum_congr rfl
  intro selected _
  apply Finset.sum_congr rfl
  intro complement _
  rw [eq29ClearedK3TargetPAssemble_add]

open Fourier.NormalForm in
/--
If a function of the live coordinates depends only on the `K₃` `P`-copy target coordinates,
through `G`, then its split average `eq29ClearedK3TargetPSplitAvg` equals the average of `G`
over the `K₃` source coordinates.
-/
theorem eq29ClearedK3TargetPSplitAvg_selectedOnly
    {V : Type v} [Fintype V] [Nonempty V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (G :
      HVertex
        (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
          delta1) V → ℝ) :
    eq29ClearedK3TargetPSplitAvg sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1
        (fun live =>
          G (fun k =>
            live
              (eq29ClearedK3TargetP
                (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
                (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
                (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
                k))) =
      Probability.avg G := by
  classical
  unfold eq29ClearedK3TargetPSplitAvg
  apply Probability.avg_eq_of_const
  intro selected
  trans Probability.avg (fun _ :
      HVertex
        (eq29ClearedK3TargetPComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V =>
      G selected)
  · apply Probability.avg_eq_of_const
    intro complement
    apply congrArg G
    funext k
    exact eq29ClearedK3TargetPAssemble_apply_target sigma1 sigma2
      sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 selected complement k
  · rw [Probability.avg_const]

open Boolean
/--
The diagonal Fourier sum of the zoom-level table along `m3K3SourceMap`,
`∑_{T₂,T₄} f̂(T₂) f̂(T₄) [m3K3SourceMap T₂ = m3K3SourceMap T₄]`, equals the average of the square
of the zoom-level table pulled back along `data.m3K3SourceMap`. Used for Term₁.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_pullbackAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap T2 =
              dualFrequencyAction data.m3K3SourceMap T4 then
            1 else 0)) =
      Probability.avg
        (fun x :
            HVertex
              (Eq29.ClearedK3Index data.HN.carriers.sigma1
                data.HN.carriers.sigma2 data.HN.carriers.sigma3
                data.HN.carriers.sigma4 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2) := by
  rw [MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_fiberSq data B F,
    MainTheorem.FourierBounds.m3K3SourceMap_fiberSq_eq_pullbackAvgSq data B hB F]

open Boolean
/--
The diagonal Fourier sum of `m3K3SourceMap_diagonalCoeffSum_eq_pullbackAvgSq`, written as a
split average `eq29ClearedK3TargetPSplitAvg` over the live coordinates whose integrand reads only
the `K₃` `P`-copy target coordinates. This is the form used in Lemma 7.2.
-/
theorem MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_K3TargetPSplitAvg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
          fourierCoeff B (theorem213ZoomLevelTable F idx) T4 *
          (if dualFrequencyAction data.m3K3SourceMap T2 =
              dualFrequencyAction data.m3K3SourceMap T4 then
            1 else 0)) =
      eq29ClearedK3TargetPSplitAvg data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1
        (fun live =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction data.m3K3SourceMap
              (fun k =>
                live
                  (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
                    (phi6 := data.HN.carriers.phi6) k)))) ^ 2) := by
  rw [MainTheorem.FourierBounds.m3K3SourceMap_diagonalCoeffSum_eq_pullbackAvgSq data B hB F]
  exact
    (eq29ClearedK3TargetPSplitAvg_selectedOnly data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1
      (fun x :
          HVertex
            (Eq29.ClearedK3Index data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.sigma3
              data.HN.carriers.sigma4 data.HN.carriers.psi7a
              data.HN.carriers.d0Right data.HN.carriers.delta1) V =>
        (theorem213ZoomLevelTable F idx
          (tupleLinearMapAction data.m3K3SourceMap x)) ^ 2)).symm

open Boolean
/--
If the live part of the paired-frequency constraint holds for `(M₁, M₃)`, then at each `K₁`
coordinate `k`, the `m1K1SourceMap` readout of `T₁ + T₃` equals the `M₃` live coefficient of
`T₂ + T₄` at the live coordinate `eq29ClearedK1Target k`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_m1K1SourceMap_eq_m3_K1Target
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V)
    (h : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 0 2 q)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1K1SourceMap (fun r => q.1.1 r + q.2.1 r) k =
      dualFrequencyAction data.m3LiveCoeffMap (fun r => q.1.2 r + q.2.2 r)
        (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) k) := by
  have hmap :=
    (MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_m1_m3LiveCoeffMap data q).mp h
  have htarget := congrFun hmap
    (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
      (sigma4 := data.HN.carriers.sigma4) k)
  rwa [data.dualFrequencyAction_m1LiveCoeffMap_K1Target] at htarget

open Boolean
/--
The live part of the paired-frequency constraint for `(M₄, M₂)` is equivalent to equality of
the `M₄` live coefficient map on `T₁ + T₃` and the `M₂` live coefficient map
(`secondForm18LiveCoordinates`) on `T₂ + T₄`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_fourthSecondRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive data 3 1 q ↔
      dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
        dualFrequencyAction data.secondForm18LiveCoordinates (fun k => q.1.2 k + q.2.2 k) := by
  constructor
  · intro h
    funext live
    calc
      dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) live =
        dualFrequencyAction
          (data.reprCoeffMapFun 3 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
          rw [data.dualFrequencyAction_m4LiveCoeffMap_apply]
      _ =
        dualFrequencyAction
          (data.reprCoeffMapFun 1 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inr live)) := h live
      _ = dualFrequencyAction data.secondForm18LiveCoordinates
          (fun k => q.1.2 k + q.2.2 k) live := by
          rw [data.dualFrequencyAction_secondForm18LiveCoordinates]
  · intro h live
    have hlive := congrFun h live
    calc
      dualFrequencyAction
          (data.reprCoeffMapFun 3 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.1 k + q.2.1 k) (data.blockSplitEquiv.symm (Sum.inr live)) =
        dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) live := by
          rw [data.dualFrequencyAction_m4LiveCoeffMap_apply]
      _ =
        dualFrequencyAction data.secondForm18LiveCoordinates
          (fun k => q.1.2 k + q.2.2 k) live := hlive
      _ =
        dualFrequencyAction
          (data.reprCoeffMapFun 1 :
            (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
          (fun k => q.1.2 k + q.2.2 k) (data.blockSplitEquiv.symm (Sum.inr live)) := by
          rw [data.dualFrequencyAction_secondForm18LiveCoordinates]

open Boolean
/--
The paired-frequency constraint for `(M₁, M₃)`, used in Lemma 7.2, is equivalent to its static
part together with equality of the `M₁` live coefficient map on `T₁ + T₃` and the `M₃` live
coefficient map on `T₂ + T₄`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_m1_m3LiveCoeffMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 0 2 q ↔
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q ∧
        dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) := by
  rw [MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_live,
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_m1_m3LiveCoeffMap]

open Boolean
/--
The paired-frequency constraint for `(M₄, M₂)`, used in Lemma 7.3, is equivalent to its static
part together with equality of the `M₄` live coefficient map on `T₁ + T₃` and the `M₂` live
coefficient map on `T₂ + T₄`.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_fourthSecondRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q ↔
      MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q ∧
        dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
          dualFrequencyAction data.secondForm18LiveCoordinates
            (fun k => q.1.2 k + q.2.2 k) := by
  rw [MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_live,
    MainTheorem.FourierBounds.sourceFourFreqSplitPairEqLive_iff_fourthSecondRows]

open Boolean
/--
The set of frequency quadruples `((T₁,T₂),(T₃,T₄))` satisfying the static part of the
`(M₁, M₃)` paired-frequency constraint and the equality of `M₁` and `M₃` live coefficient maps
on `T₁ + T₃` and `T₂ + T₄`; by `sourceFourFreqSplitPairEq_iff_static_m1_m3LiveCoeffMap` this is
the set where the full constraint holds.
-/
noncomputable def MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V) := by
  classical
  exact
    (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
      (fun q =>
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q ∧
          dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k))

open Boolean
/--
The indicator of `SourceFourFreqStaticM1M3LiveFilter` is the product of the indicator of the
static condition and the indicator of the live coefficient-map equality.
-/
theorem MainTheorem.FourierBounds.sourceFourFreqStaticM1M3LiveFilter_indicator_eq_static_mul_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    (if q ∈ MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter data then
      (1 : ℝ) else 0) =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q then
        (1 : ℝ) else 0) *
        (if dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
            dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k) then
          (1 : ℝ) else 0) := by
  classical
  by_cases hstatic : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2 q
  · by_cases hlive :
        dualFrequencyAction data.m1LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
          dualFrequencyAction data.m3LiveCoeffMap (fun k => q.1.2 k + q.2.2 k)
    · simp [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter, hstatic, hlive]
    · simp [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter, hstatic, hlive]
  · simp [MainTheorem.FourierBounds.SourceFourFreqStaticM1M3LiveFilter, hstatic]

open Fourier.NormalForm in
/--
A sum over frequency quadruples `((T₁,T₂),(T₃,T₄))` equals the sum in which `T₁` and `T₃` are
each written in the Term₁ rank layout `termOneRankLayoutFrequency data pref Qt shared left`
(the coordinates used in Lemma 7.2), while `T₂` and `T₄` are summed directly.
-/
theorem MainTheorem.FourierBounds.sum_sourceFourFreq_eq_termOneRankLayoutPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : MainTheorem.FourierBounds.SourceFourFreq idx.1 V → ℝ) :
    (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V, g q) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma2 data.HN.carriers.d0Right,
            ∑ left1 :
              Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.v + data.HN.carriers.gammaBar) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                        data.HN.carriers.d0Right) +
                      (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                        data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma2 data.HN.carriers.d0Right,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
                        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        g ((termOneRankLayoutFrequency data pref1 Qt1 shared1 left1, T2),
                          (termOneRankLayoutFrequency data pref2 Qt2 shared2 left2, T4)) := by
  classical
  have hpair :=
    sum_termOneRankLayoutFrequency_pair_eq_sum data
      (fun T1 T3 => ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
        g ((T1, T2), (T3, T4)))
  calc
    (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V, g q)
        = ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
            ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
              g ((T1, T2), (T3, T4)) := by
          simp only [MainTheorem.FourierBounds.SourceFourFreq, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro T1 _
          rw [Finset.sum_comm]
    _ = _ := hpair.symm


end Grassmann.Pseudorandom
