import Grassmann.Pseudorandom.Theorem215.TermTwo.D1CompanionRowFiber

/-!
# Supported row-fiber bounds for Term₁ D1 and the Term₂ source filter

Part of the proofs of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006), which bound the two terms of the
Cauchy–Schwarz bound (30): Term₁ pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`), Term₂ pairs `λ₄`
with `λ₂`. With 0-based Lean indices, "row 0" and "row 2" are the coefficient maps of `M₁` and
`M₃`, and the Term₂ pair `(3,1)` is `(M₄, M₂)`. *Static* coordinates are those held fixed in §7,
*live* ones the variables of the `K_s` expansions.

For the D1 case of Term₁ (Lemma 7.2; the `termOneD1…` declarations) the file rewrites the
guarded sum over rank layouts (`termOneRankLayoutFrequency`) and companion frequencies as a sum
over first/third pairs (`termOneD1FirstPairIndex`) and companion pairs
(`termOneD1CompanionPairIndex`), and bounds the guarded row-fiber product by the absolute first
fiber, and then by the `Q,D,N`-overlap mass of the first/third coefficients (the Lemma 7.2 role
blocks of equation (29) on `Ψ₇a`, `Δ₀''` and `Δ₁`), times the average of the squared zoom table.

For Term₂ (Lemma 7.3) it defines the source filter `TermTwoD1SourceFilter` (the static `(3,1)`
constraint and the live equation between the M₄ and M₂ readouts), splits its indicator into
static and live factors, and reindexes the sum over source-frequency quadruples by Term₂ rank
layouts of the first and third frequencies.

The `Q,D,N` bound assumes `hb : data.form18Basis = data.migratedForm18Basis`, i.e. that the
form-(18) coordinates are those of basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm

universe v

open Boolean
/--
The guarded Term₁ D1 sum, written over rank layouts `(pref, Qt, shared, left)` of `T₁` and `T₃`
and over companion frequencies `T₂, T₄`, with the conditions that the row-2 frequency of
`T₂ + T₄` equals the row-0 frequency of `T₁ + T₃` and that the latter lies in the range of the
row-2 map, equals the same sum over first/third pairs and companion pairs. The single-frequency
range of the row-2 map is identified with the range over companion pairs.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_rowZeroRangeSurface_eq_supportedFiberLHS
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ pref1 :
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
                      let T1 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref1 Qt1 shared1 left1
                      let T3 : Fin idx.1 → V :=
                        termOneRankLayoutFrequency data pref2 Qt2 shared2 left2
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        (fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T3) *
                          (fourierCoeff B (theorem213ZoomLevelTable F idx) T2 *
                            fourierCoeff B (theorem213ZoomLevelTable F idx) T4) *
                          (if dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 2)
                                (fun k => T2 k + T4 k) =
                              dualFrequencyAction
                                (MainTheorem.Boundary.commonAmbientCoeffMap
                                  (termOneCreprFin data) 0)
                                (fun k => T1 k + T3 k) then
                            (1 : ℝ) else 0) *
                          (if
                              dualFrequencyAction
                                  (MainTheorem.Boundary.commonAmbientCoeffMap
                                    (termOneCreprFin data) 0)
                                  (fun k => T1 k + T3 k) ∈
                                Set.range (fun T : Fin idx.1 → V =>
                                  dualFrequencyAction
                                    (MainTheorem.Boundary.commonAmbientCoeffMap
                                      (termOneCreprFin data) 2) T) then
                            (1 : ℝ) else 0)) =
      ∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
            (if termOneD1FirstPairRowFreq data x =
                termOneD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0) *
            (if termOneD1FirstPairRowFreq data x ∈
                Set.range (fun y : termOneD1CompanionPairIndex idx V =>
                  termOneD1CompanionPairRowFreq data y) then
              (1 : ℝ) else 0) := by
  classical
  simp only [termOneD1FirstPairIndex, termOneD1LayoutIndex,
    termOneD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro pref1 _
  apply Finset.sum_congr rfl
  intro Qt1 _
  apply Finset.sum_congr rfl
  intro shared1 _
  apply Finset.sum_congr rfl
  intro left1 _
  apply Finset.sum_congr rfl
  intro pref2 _
  apply Finset.sum_congr rfl
  intro Qt2 _
  apply Finset.sum_congr rfl
  intro shared2 _
  apply Finset.sum_congr rfl
  intro left2 _
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  let x : termOneD1FirstPairIndex data V :=
    (((pref1, Qt1), (shared1, left1)), ((pref2, Qt2), (shared2, left2)))
  have hsupport :
      dualFrequencyAction
            (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
            (fun k =>
              termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) ∈
          Set.range (fun T : Fin idx.1 → V =>
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T) ↔
        termOneD1FirstPairRowFreq data x ∈
          Set.range (fun y : termOneD1CompanionPairIndex idx V =>
            termOneD1CompanionPairRowFreq data y) := by
    change termOneD1FirstPairRowFreq data x ∈
          Set.range (fun T : Fin idx.1 → V =>
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) T) ↔
        termOneD1FirstPairRowFreq data x ∈
          Set.range (fun y : termOneD1CompanionPairIndex idx V =>
            termOneD1CompanionPairRowFreq data y)
    rw [termOneD1CompanionPairRowFreq_range_eq_rowTwoRange data]
  by_cases h :
      termOneD1FirstPairRowFreq data x =
        termOneD1CompanionPairRowFreq data (T2, T4)
  · rw [ite_eq_left h]
    have hsymm :
        dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k =>
                  termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                    termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := h.symm
    rw [ite_eq_left hsymm]
    by_cases hs : termOneD1FirstPairRowFreq data x ∈
        Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y)
    · rw [ite_eq_left hs, ite_eq_left (hsupport.mpr hs)]
      simp [termOneD1FirstPairCoeff, termOneD1CompanionPairCoeff,
        termOneD1LayoutFrequency, mul_assoc]
    · rw [ite_eq_right hs, ite_eq_right (fun hactive => hs (hsupport.mp hactive))]
      simp
  · rw [ite_eq_right h]
    have hne :
        ¬ dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
              (fun k => T2 k + T4 k) =
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
              (fun k =>
                termOneRankLayoutFrequency data pref1 Qt1 shared1 left1 k +
                  termOneRankLayoutFrequency data pref2 Qt2 shared2 left2 k) := by
      intro hrow
      exact h hrow.symm
    rw [ite_eq_right hne]
    by_cases hs : termOneD1FirstPairRowFreq data x ∈
        Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y)
    · rw [ite_eq_left hs, ite_eq_left (hsupport.mpr hs)]
      simp
    · rw [ite_eq_right hs, ite_eq_right (fun hactive => hs (hsupport.mp hactive))]
      simp

open Boolean
/--
The guarded Term₁ D1 row-fiber product is at most the sum over frequencies of the absolute value
of the guarded first/third fiber, times the average of the squared zoom table (triangle
inequality and the Parseval bound on the companion fiber).
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_supportedFiberProduct_le_absFirstFiber_mul_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        ((∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              (if termOneD1FirstPairRowFreq data x = freq then
                (1 : ℝ) else 0)) *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)) *
          ∑ y : termOneD1CompanionPairIndex idx V,
            termOneD1CompanionPairCoeff B F y *
              (if termOneD1CompanionPairRowFreq data y = freq then
                (1 : ℝ) else 0)) ≤
      (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        |(∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              (if termOneD1FirstPairRowFreq data x = freq then
                (1 : ℝ) else 0)) *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)|) *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  let left : (Fin (Fintype.card data.form18BasisIndex) → V) → ℝ := fun freq =>
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        (if termOneD1FirstPairRowFreq data x = freq then
          (1 : ℝ) else 0)) *
      (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y) then
        (1 : ℝ) else 0)
  let right : (Fin (Fintype.card data.form18BasisIndex) → V) → ℝ := fun freq =>
    ∑ y : termOneD1CompanionPairIndex idx V,
      termOneD1CompanionPairCoeff B F y *
        (if termOneD1CompanionPairRowFreq data y = freq then
          (1 : ℝ) else 0)
  have hright : ∀ freq, |right freq| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
    intro freq
    exact MainTheorem.FrequencyFilters.termOne_D1_companionFiber_abs_le_zoomAvgSq
      data B hB F freq
  exact sum_mul_le_sum_abs_mul_bound left right
    (Probability.avg (fun z : HVertex (Fin idx.1) V =>
      (theorem213ZoomLevelTable F idx z) ^ 2)) hright

open Boolean
/--
When `data.form18Basis = data.migratedForm18Basis`, the guarded Term₁ D1 row-fiber product is
at most `(∑_x |termOneD1FirstPairCoeff x| * termOneD1FirstPairQDNIndicator x)` times the
average of the squared zoom table. It combines
`MainTheorem.FrequencyFilters.termOne_D1_supportedFiberProduct_le_absFirstFiber_mul_zoomAvgSq`
with `MainTheorem.FrequencyFilters.termOne_D1_supportedFirstFiber_abs_le_QDNSum`, which uses that
every supported row-0 frequency forces equal `Q`, `D` and `N` blocks.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_supportedFiberProduct_le_QDNSum_mul_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        ((∑ x : termOneD1FirstPairIndex data V,
            termOneD1FirstPairCoeff data B F x *
              (if termOneD1FirstPairRowFreq data x = freq then
                (1 : ℝ) else 0)) *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)) *
          ∑ y : termOneD1CompanionPairIndex idx V,
            termOneD1CompanionPairCoeff B F y *
              (if termOneD1CompanionPairRowFreq data y = freq then
                (1 : ℝ) else 0)) ≤
      (∑ x : termOneD1FirstPairIndex data V,
        |termOneD1FirstPairCoeff data B F x| *
          termOneD1FirstPairQDNIndicator data x) *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  have hprod :=
    MainTheorem.FrequencyFilters.termOne_D1_supportedFiberProduct_le_absFirstFiber_mul_zoomAvgSq
      data B hB F
  have hfirst :=
    MainTheorem.FrequencyFilters.termOne_D1_supportedFirstFiber_abs_le_QDNSum
      data hb B F
  have hmass_nonneg :
      0 ≤ Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) :=
    Probability.avg_nonneg fun z => sq_nonneg (theorem213ZoomLevelTable F idx z)
  exact hprod.trans (mul_le_mul_of_nonneg_right hfirst hmass_nonneg)

open Boolean
/--
The Term₂ source filter: the source-frequency quadruples `((T₁, T₂), (T₃, T₄))` satisfying the
static `(3,1)` constraint and the live equation between the M₄ live readout of `T₁ + T₃` and the
M₂ live readout `secondForm18LiveCoordinates` of `T₂ + T₄`.
-/
noncomputable def MainTheorem.FourierBounds.TermTwoD1SourceFilter
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V) := by
  classical
  exact
    (Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
      (fun q =>
        MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q ∧
          dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
            dualFrequencyAction data.secondForm18LiveCoordinates
              (fun k => q.1.2 k + q.2.2 k))

open Boolean
/--
The quadruples satisfying the Term₂ source-pair equation `sourceFourFreqSplitPairEq data 3 1` are
exactly `TermTwoD1SourceFilter`; this is the Term₂ analogue of the Term₁ source filter rewrite.
-/
theorem MainTheorem.FrequencyFilters.sourceFourFreq_filter_splitPairEq_eq_termTwoD1Source
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    ((Finset.univ : Finset (MainTheorem.FourierBounds.SourceFourFreq idx.1 V)).filter
        (fun q => MainTheorem.FourierBounds.sourceFourFreqSplitPairEq data 3 1 q)) =
      MainTheorem.FourierBounds.TermTwoD1SourceFilter data := by
  classical
  ext q
  simp only [MainTheorem.FourierBounds.TermTwoD1SourceFilter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact MainTheorem.FourierBounds.sourceFourFreqSplitPairEq_iff_static_fourthSecondRows data q

open Boolean
/--
The indicator of `TermTwoD1SourceFilter` is the product of the static and live indicators; the
Term₂ analogue of
`MainTheorem.FourierBounds.sourceFourFreqStaticM1M3LiveFilter_indicator_eq_static_mul_live`.
-/
theorem MainTheorem.FrequencyFilters.termTwoD1SourceFilter_indicator_eq_static_mul_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V) :
    (if q ∈ MainTheorem.FourierBounds.TermTwoD1SourceFilter data then
      (1 : ℝ) else 0) =
      (if MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q then
        (1 : ℝ) else 0) *
        (if dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
            dualFrequencyAction data.secondForm18LiveCoordinates
              (fun k => q.1.2 k + q.2.2 k) then
          (1 : ℝ) else 0) := by
  classical
  by_cases hstatic : MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 3 1 q
  · by_cases hlive :
        dualFrequencyAction data.m4LiveCoeffMap (fun k => q.1.1 k + q.2.1 k) =
          dualFrequencyAction data.secondForm18LiveCoordinates
            (fun k => q.1.2 k + q.2.2 k)
    · simp [MainTheorem.FourierBounds.TermTwoD1SourceFilter, hstatic, hlive]
    · simp [MainTheorem.FourierBounds.TermTwoD1SourceFilter, hstatic, hlive]
  · simp [MainTheorem.FourierBounds.TermTwoD1SourceFilter, hstatic]

open Fourier.NormalForm in
/--
A sum over source-frequency quadruples, reindexed by Term₂ rank layouts of the first and third
frequencies; the second and fourth frequencies are summed directly. This is the Term₂ analogue of
`MainTheorem.FourierBounds.sum_sourceFourFreq_eq_termOneRankLayoutPair`.
-/
theorem MainTheorem.FrequencyFilters.sum_sourceFourFreq_eq_termTwoRankLayoutPair
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : MainTheorem.FourierBounds.SourceFourFreq idx.1 V → ℝ) :
    (∑ q : MainTheorem.FourierBounds.SourceFourFreq idx.1 V, g q) =
      ∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
        ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
          ∑ shared1 :
            Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
              data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
            ∑ left1 :
              Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
              ∑ pref2 :
                Fin (idx.1 -
                  ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                      data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                    ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                        data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                      (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                        data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
                ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                  ∑ shared2 :
                    Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                      data.HN.carriers.sigma3 data.HN.carriers.phi5
                      data.HN.carriers.psi7a,
                    ∑ left2 :
                      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                        data.HN.carriers.sigma4 data.HN.carriers.phi6
                        data.HN.carriers.delta1,
                      ∑ T2 : Fin idx.1 → V, ∑ T4 : Fin idx.1 → V,
                        g ((termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1, T2),
                          (termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2, T4)) := by
  classical
  have hpair :=
    sum_termTwoRankLayoutFrequency_pair_eq_sum data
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
