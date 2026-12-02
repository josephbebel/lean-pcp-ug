import Grassmann.Pseudorandom.Theorem215.TermOneD1.LayoutFrequency

/-!
# Row fibers of the D1 case of Term₁

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for the D1 case of Term₁. A Term₁ summand has a
first/third pair of frequencies `(T₁, T₃)` (`termOneD1FirstPairIndex`) and a *companion pair*
`(T₂, T₄)` (`termOneD1CompanionPairIndex`). Row `s` means the common-ambient coefficient map
`commonAmbientCoeffMap (termOneCreprFin data) s`; the first/third pair is read through row 0
(`termOneD1FirstPairRowFreq`) and the companion pair through row 2
(`termOneD1CompanionPairRowFreq`).

The file defines the coefficient products and the `Q,N` and `Q,D,N` overlap constraints, and
proves:

* the regrouping of the signed pair sum by the common row frequency, with and without the
  guard that this frequency lies in the range of the row-2 map;
* the Parseval bounds on the companion fiber by the average of the squared zoom table, and the
  resulting triangle bound on the guarded sum;
* the identification of the row-0 and row-2 fibers with Fourier coefficients of the squared zoom
  table pulled back along rows 0 and 2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean

universe v

/-- The product `f̂(T₂) f̂(T₄)` of zoom-table Fourier coefficients for a companion pair. -/
def termOneD1CompanionPairCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (y : termOneD1CompanionPairIndex idx V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) y.1 *
    fourierCoeff B (theorem213ZoomLevelTable F idx) y.2

open Boolean
/-- Row-0 common-ambient frequency of a Term₁ D1 first/third pair. -/
def termOneD1FirstPairRowFreq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (x : termOneD1FirstPairIndex data V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  dualFrequencyAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0)
    (fun k => termOneD1LayoutFrequency data x.1 k + termOneD1LayoutFrequency data x.2 k)

open Fourier.NormalForm in
/-- The `Q,N` overlap constraint on a Term₁ D1 first/third pair: the private-left blocks of the
two rank layouts have the same `Q` and `N` components. -/
def termOneD1FirstPairQN
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : Prop :=
  (∀ i, x.1.2.2.Q i = x.2.2.2.Q i) ∧
    (∀ i, x.1.2.2.N i = x.2.2.2.N i)

open Fourier.NormalForm in
/-- Real-valued indicator of the Term₁ D1 `Q,N` overlap constraint. -/
noncomputable def termOneD1FirstPairQNIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : ℝ := by
  classical
  exact if termOneD1FirstPairQN data x then (1 : ℝ) else 0

noncomputable instance termOneD1FirstPairQNDecidable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) :
    Decidable (termOneD1FirstPairQN data x) :=
  Classical.propDecidable _

open Fourier.NormalForm in
/-- The `Q,D,N` overlap constraint on a Term₁ D1 first/third pair: the two rank layouts have the
same `Q`, `D` and `N` blocks. It holds whenever the row-0 frequency lies in the row-2 range
(`termOneD1FirstPairRowFreq_support_imp_QDN`). -/
def termOneD1FirstPairQDN
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : Prop :=
  x.1.2.2.Q = x.2.2.2.Q ∧ x.1.2.1.D = x.2.2.1.D ∧ x.1.2.2.N = x.2.2.2.N

open Fourier.NormalForm in
/-- Real-valued indicator of the Term₁ D1 forced `Q,D,N` overlap constraint. -/
noncomputable def termOneD1FirstPairQDNIndicator
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) : ℝ := by
  classical
  exact if termOneD1FirstPairQDN data x then (1 : ℝ) else 0

open Boolean
/-- Row-2 common-ambient frequency of a Term₁ D1 companion pair. -/
def termOneD1CompanionPairRowFreq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (y : termOneD1CompanionPairIndex idx V) :
    Fin (Fintype.card data.form18BasisIndex) → V :=
  dualFrequencyAction
    (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2)
    (fun k => y.1 k + y.2 k)

open Boolean
/-- The static half of the `(0,2)` D1 source-pair constraint, in first/third and companion
pair variables. -/
def termOneD1FirstCompanionPairStatic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    Prop :=
  MainTheorem.FourierBounds.sourceFourFreqSplitPairEqStatic data 0 2
    (((termOneD1LayoutFrequency data x.1, y.1),
      (termOneD1LayoutFrequency data x.2, y.2)) :
      MainTheorem.FourierBounds.SourceFourFreq idx.1 V)

noncomputable instance termOneD1FirstCompanionPairStaticDecidable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (x : termOneD1FirstPairIndex data V) (y : termOneD1CompanionPairIndex idx V) :
    Decidable (termOneD1FirstCompanionPairStatic data x y) :=
  Classical.propDecidable _

open Boolean
/--
The signed row-fiber product for Term₁ D1: the sum over common-ambient frequencies `freq` of
the row-0 first/third fiber at `freq` times the row-2 companion fiber at `freq`.
-/
noncomputable def MainTheorem.FrequencyFilters.termOne_D1_rowFiberProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
    (∑ x : termOneD1FirstPairIndex data V,
      termOneD1FirstPairCoeff data B F x *
        (if termOneD1FirstPairRowFreq data x = freq then
          (1 : ℝ) else 0)) *
      ∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1CompanionPairCoeff B F y *
          (if termOneD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)

open Boolean
/--
The guarded signed pair sum of Term₁ D1, restricted to pairs whose row-0 and row-2 frequencies
agree and whose row-0 frequency lies in the range of the row-2 frequency map, equals the sum over
frequencies `freq` of the guarded first/third fiber times the companion fiber at `freq`.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_supportedRowFiberRegroup
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
            (if termOneD1FirstPairRowFreq data x =
                termOneD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0) *
            (if termOneD1FirstPairRowFreq data x ∈
                Set.range (fun y : termOneD1CompanionPairIndex idx V =>
                  termOneD1CompanionPairRowFreq data y) then
              (1 : ℝ) else 0)) =
      ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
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
                (1 : ℝ) else 0) := by
  classical
  exact
    sum_pair_coeff_if_freq_eq_support_eq_sum_fiber_mul
      (fun freq : Fin (Fintype.card data.form18BasisIndex) → V =>
        freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y))
      (termOneD1FirstPairCoeff data B F)
      (termOneD1CompanionPairCoeff B F)
      (termOneD1FirstPairRowFreq data)
      (termOneD1CompanionPairRowFreq data)

open Boolean
/--
The signed pair sum of Term₁ D1 over pairs with equal row-0 and row-2 frequencies equals the
row-fiber product: the sum over `freq` of the first/third fiber times the companion fiber at
`freq`. Both fibers are signed, so they are compared through Parseval rather than by an `L¹`
bound on the first fiber.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_rowFiberRegroup
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
            (if termOneD1FirstPairRowFreq data x =
                termOneD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0)) =
      ∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        (∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            (if termOneD1FirstPairRowFreq data x = freq then
              (1 : ℝ) else 0)) *
          ∑ y : termOneD1CompanionPairIndex idx V,
            termOneD1CompanionPairCoeff B F y *
              (if termOneD1CompanionPairRowFreq data y = freq then
                (1 : ℝ) else 0) := by
  classical
  exact
    sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
      (termOneD1FirstPairCoeff data B F)
      (termOneD1CompanionPairCoeff B F)
      (termOneD1FirstPairRowFreq data)
      (termOneD1CompanionPairRowFreq data)

open Boolean
/--
For every common-ambient frequency `freq`, the companion fiber (the sum of `f̂(T₂) f̂(T₄)` over
companion pairs with row-2 frequency `freq`) is at most the average of the squared zoom table.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_companionFiber_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1CompanionPairCoeff B F y *
          (if termOneD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)) ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  convert
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_le_zoomAvgSq
      data B hB F 2 freq using 1
  simp only [termOneD1CompanionPairIndex, termOneD1CompanionPairCoeff,
    termOneD1CompanionPairRowFreq, Fintype.sum_prod_type]
  rfl

open Boolean
/--
The absolute value of the companion fiber at any frequency `freq` is at most the average of the
squared zoom table.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_companionFiber_abs_le_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    |∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1CompanionPairCoeff B F y *
          (if termOneD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)| ≤
      Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  convert
    MainTheorem.Boundary.termOneCreprFin_sourcePair_freq_abs_le_zoomAvgSq
      data B hB F 2 freq using 1
  simp only [termOneD1CompanionPairIndex, termOneD1CompanionPairCoeff,
    termOneD1CompanionPairRowFreq, Fintype.sum_prod_type]
  rfl

open Boolean
/--
The guarded signed pair sum of Term₁ D1 is at most the sum over frequencies of the absolute
value of the guarded first/third fiber, times the average of the squared zoom table. The triangle
inequality is applied to each grouped fiber, and the companion fiber is bounded by
`MainTheorem.FrequencyFilters.termOne_D1_companionFiber_abs_le_zoomAvgSq`. This bound is weaker
than Lemma 7.2 needs, since the absolute value loses the signs from which
`termOneCorrectedFirstFactor` is recovered.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_supportedRowFiber_le_sum_abs_firstFiber_mul_zoomAvgSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ) :
    (∑ x : termOneD1FirstPairIndex data V,
        ∑ y : termOneD1CompanionPairIndex idx V,
          termOneD1FirstPairCoeff data B F x *
            termOneD1CompanionPairCoeff B F y *
            (if termOneD1FirstPairRowFreq data x =
                termOneD1CompanionPairRowFreq data y then
              (1 : ℝ) else 0) *
            (if termOneD1FirstPairRowFreq data x ∈
                Set.range (fun y : termOneD1CompanionPairIndex idx V =>
                  termOneD1CompanionPairRowFreq data y) then
              (1 : ℝ) else 0)) ≤
      (∑ freq : Fin (Fintype.card data.form18BasisIndex) → V,
        |∑ x : termOneD1FirstPairIndex data V,
          termOneD1FirstPairCoeff data B F x *
            (if termOneD1FirstPairRowFreq data x = freq then
              (1 : ℝ) else 0)| *
          (if freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
              termOneD1CompanionPairRowFreq data y) then
            (1 : ℝ) else 0)) *
        Probability.avg (fun z : HVertex (Fin idx.1) V =>
          (theorem213ZoomLevelTable F idx z) ^ 2) := by
  classical
  exact
    sum_pair_coeff_if_freq_eq_support_le_sum_abs_fiber_mul_bound
      (fun freq : Fin (Fintype.card data.form18BasisIndex) → V =>
        freq ∈ Set.range (fun y : termOneD1CompanionPairIndex idx V =>
          termOneD1CompanionPairRowFreq data y))
      (termOneD1FirstPairCoeff data B F)
      (termOneD1CompanionPairCoeff B F)
      (termOneD1FirstPairRowFreq data)
      (termOneD1CompanionPairRowFreq data)
      (Probability.avg (fun z : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx z) ^ 2))
      (fun freq =>
        MainTheorem.FrequencyFilters.termOne_D1_companionFiber_abs_le_zoomAvgSq
          data B hB F freq)

open Boolean
/--
The Term₁ D1 first/third fiber at `freq` is the Fourier coefficient at `freq` of the squared zoom
table pulled back along row 0. This is the row-0 analogue of
`MainTheorem.FrequencyFilters.termOne_D1_companionFiber_eq_rowTwoPullbackSqCoeff`.
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_firstFiber_eq_rowZeroPullbackSqCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (if termOneD1FirstPairRowFreq data x = freq then
            (1 : ℝ) else 0)) =
      fourierCoeff B
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0) x)) ^ 2)
        freq := by
  classical
  let rowMap :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 0
  let zoom : HVertex (Fin idx.1) V → ℝ := theorem213ZoomLevelTable F idx
  have hcoeff :=
    (fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB rowMap rowMap
      zoom zoom freq).symm
  rw [show (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx (tupleLinearMapAction rowMap x)) ^ 2) =
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          zoom (tupleLinearMapAction rowMap x) * zoom (tupleLinearMapAction rowMap x)) by
          funext x
          rw [pow_two]]
  rw [← hcoeff]
  let summand : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ := fun T1 T3 =>
    fourierCoeff B (theorem213ZoomLevelTable F idx) T1 *
      fourierCoeff B (theorem213ZoomLevelTable F idx) T3 *
        (if dualFrequencyAction rowMap (fun k => T1 k + T3 k) = freq then
          (1 : ℝ) else 0)
  have hreindex := sum_termOneRankLayoutFrequency_pair_eq_sum data summand
  calc
    (∑ x : termOneD1FirstPairIndex data V,
        termOneD1FirstPairCoeff data B F x *
          (if termOneD1FirstPairRowFreq data x = freq then
            (1 : ℝ) else 0))
        =
      ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V,
        summand T1 T3 := by
          rw [← hreindex]
          simp only [termOneD1FirstPairIndex, termOneD1LayoutIndex,
            termOneD1FirstPairCoeff, termOneD1LayoutFrequency,
            termOneD1FirstPairRowFreq, summand, rowMap,
            MainTheorem.Boundary.commonAmbientCoeffMap, Fintype.sum_prod_type]
          rfl
    _ =
      ∑ p : (Fin idx.1 → V) × (Fin idx.1 → V),
        transportedPairCoeff B zoom zoom p *
          (if transportedPairFrequency rowMap rowMap p = freq then
            (1 : ℝ) else 0) := by
          simp only [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro T1 _
          apply Finset.sum_congr rfl
          intro T3 _
          rw [show transportedPairFrequency rowMap rowMap (T1, T3) =
              (fun i => dualFrequencyAction rowMap T1 i +
                dualFrequencyAction rowMap T3 i) by
            rfl]
          simp [summand, transportedPairCoeff, zoom, dualFrequencyAction_add]

open Boolean
/--
The Term₁ D1 companion fiber at `freq` is the Fourier coefficient at `freq` of the squared zoom
table pulled back along row 2 (Parseval for the pulled-back table).
-/
theorem MainTheorem.FrequencyFilters.termOne_D1_companionFiber_eq_rowTwoPullbackSqCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (freq : Fin (Fintype.card data.form18BasisIndex) → V) :
    (∑ y : termOneD1CompanionPairIndex idx V,
        termOneD1CompanionPairCoeff B F y *
          (if termOneD1CompanionPairRowFreq data y = freq then
            (1 : ℝ) else 0)) =
      fourierCoeff B
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx
            (tupleLinearMapAction
              (MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2) x)) ^ 2)
        freq := by
  classical
  let rowMap :
      (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2) :=
    MainTheorem.Boundary.commonAmbientCoeffMap (termOneCreprFin data) 2
  let zoom : HVertex (Fin idx.1) V → ℝ := theorem213ZoomLevelTable F idx
  have hcoeff :=
    (fourierCoeff_mul_tupleLinearMapAction_eq_sum_pair_if B hB rowMap rowMap
      zoom zoom freq).symm
  rw [show (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          (theorem213ZoomLevelTable F idx (tupleLinearMapAction rowMap x)) ^ 2) =
        (fun x : HVertex (Fin (Fintype.card data.form18BasisIndex)) V =>
          zoom (tupleLinearMapAction rowMap x) * zoom (tupleLinearMapAction rowMap x)) by
          funext x
          rw [pow_two]]
  rw [← hcoeff]
  simp only [termOneD1CompanionPairIndex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro T2 _
  apply Finset.sum_congr rfl
  intro T4 _
  have hcoeffEq :
      termOneD1CompanionPairCoeff B F (T2, T4) =
        transportedPairCoeff B zoom zoom (T2, T4) := by
    simp [termOneD1CompanionPairCoeff, transportedPairCoeff, zoom]
  have hfreqEq :
      termOneD1CompanionPairRowFreq data (T2, T4) =
        transportedPairFrequency rowMap rowMap (T2, T4) := by
    dsimp [termOneD1CompanionPairRowFreq, transportedPairFrequency, rowMap,
      MainTheorem.Boundary.commonAmbientCoeffMap]
    rw [dualFrequencyAction_add]
    ext i
    rfl
  rw [hcoeffEq, hfreqEq]


end Grassmann.Pseudorandom
