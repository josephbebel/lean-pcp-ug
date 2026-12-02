import Grassmann.BilinearForms.Localization.RowSlice
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Fourier localization on affine row slices

Pulling a matrix character back along `X ↦ T₀ + U X` sends its frequency `A` to `Uᵀ A`.
Consequently the Fourier coefficient of an affine row restriction is the signed sum of the global
coefficients in one fiber of that frequency map (`matrixFourierCoeff_rowAffineRestriction`), and
after averaging over the basepoint `T₀` its square is the global Fourier mass of that fiber.

For injective two-row maps `U : F₂² → F₂^p`, the file computes the exact probability that a
frequency `A` of rank `r ≥ 2` keeps rank two under `Uᵀ`; the minimum over `r ≥ 2` is attained at
`r = 2` (`twoRowDetectionAlpha`).  This gives the local tail comparison
(`localTailComparison_injectiveTwoRowRestriction`): the average high-rank tail of the two-row
slices lies between `twoRowDetectionAlpha p` times the global high-rank tail and the global
high-rank tail.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- The global frequencies which restrict to the local frequency `B`. -/
def rowFrequencyFiber {p q d : ℕ} (U : MatrixSpace p d) (B : MatrixSpace d q) :
    Finset (MatrixSpace p q) :=
  Finset.univ.filter (fun A ↦ U.transpose * A = B)

/-- An injective linear map from the two-dimensional row space into `F₂^p`,
represented by its `p × 2` matrix. -/
def InjectiveTwoRowMap (p : ℕ) :=
  {U : MatrixSpace p 2 // Function.Injective (columnReadout U)}

noncomputable instance (p : ℕ) : Fintype (InjectiveTwoRowMap p) := by
  classical
  exact Subtype.fintype _

/-- Probability that an injective two-row restriction detects a global
frequency as a local rank-two frequency. -/
def twoRowDetectionProbability {p q : ℕ} (A : MatrixSpace p q) : ℝ := by
  classical
  exact Probability.avg (fun U : InjectiveTwoRowMap p ↦
    if 2 ≤ (U.1.transpose * A).rank then 1 else 0)

/-- Injective two-row maps on which `A` retains rank two. -/
def DetectedTwoRowMap {p q : ℕ} (A : MatrixSpace p q) :=
  {U : InjectiveTwoRowMap p // 2 ≤ (U.1.transpose * A).rank}

noncomputable instance {p q : ℕ} (A : MatrixSpace p q) : Fintype (DetectedTwoRowMap A) := by
  classical
  exact Subtype.fintype _

/-- Detection probability is the cardinality ratio of the detected maps and
all injective two-row maps. -/
theorem twoRowDetectionProbability_eq_card_ratio {p q : ℕ} (A : MatrixSpace p q) :
    twoRowDetectionProbability A =
      (Fintype.card (DetectedTwoRowMap A) : ℝ) /
        Fintype.card (InjectiveTwoRowMap p) := by
  classical
  unfold twoRowDetectionProbability Probability.avg
  rw [show (∑ U : InjectiveTwoRowMap p,
      if 2 ≤ (U.1.transpose * A).rank then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun U : InjectiveTwoRowMap p ↦
        2 ≤ (U.1.transpose * A).rank)).card : ℝ) by simp]
  unfold DetectedTwoRowMap
  rw [← Fintype.card_subtype]

/-- Over `F₂`, a two-column matrix is injective exactly when its columns are
nonzero and distinct. -/
theorem columnReadout_injective_iff_twoColumns {p : ℕ} (U : MatrixSpace p 2) :
    Function.Injective (columnReadout U) ↔
      U.col 0 ≠ 0 ∧ U.col 1 ≠ 0 ∧ U.col 0 ≠ U.col 1 := by
  change Function.Injective U.mulVec ↔ _
  rw [Matrix.mulVec_injective_iff, linearIndependent_fin2]
  constructor
  · rintro ⟨hcolOne, hspan⟩
    refine ⟨?_, hcolOne, ?_⟩
    · have hzero := hspan 0
      simpa using hzero.symm
    · have hone := hspan 1
      simpa [ne_eq, eq_comm] using hone
  · rintro ⟨hcolZero, hcolOne, hne⟩
    refine ⟨hcolOne, ?_⟩
    intro a
    rcases f2_eq_zero_or_one a with rfl | rfl
    · simpa [ne_eq, eq_comm] using hcolZero
    · simpa [ne_eq, eq_comm] using hne

/-- A two-row matrix has rank two exactly when its rows are linearly independent. -/
theorem two_le_rank_iff_linearIndependent_rows {q : ℕ} (B : MatrixSpace 2 q) :
    2 ≤ B.rank ↔ LinearIndependent F2 B.row := by
  constructor
  · intro hrank
    have hrankLe : B.rank ≤ 2 := B.rank_le_height
    have hrankEq : B.rank = 2 := by omega
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin 2) =
      Module.finrank F2 (Submodule.span F2 (Set.range B.row))
    rw [← B.rank_eq_finrank_span_row, hrankEq]
    simp
  · intro hli
    rw [hli.rank_matrix]
    simp

/-- A two-row matrix has rank two exactly when its two rows are nonzero and
distinct. -/
theorem two_le_rank_iff_twoRows {q : ℕ} (B : MatrixSpace 2 q) :
    2 ≤ B.rank ↔ B.row 0 ≠ 0 ∧ B.row 1 ≠ 0 ∧ B.row 0 ≠ B.row 1 := by
  rw [two_le_rank_iff_linearIndependent_rows, linearIndependent_fin2]
  constructor
  · rintro ⟨hrowOne, hspan⟩
    refine ⟨?_, hrowOne, ?_⟩
    · have hzero := hspan 0
      simpa using hzero.symm
    · have hone := hspan 1
      simpa [ne_eq, eq_comm] using hone
  · rintro ⟨hrowZero, hrowOne, hne⟩
    refine ⟨hrowOne, ?_⟩
    intro a
    rcases f2_eq_zero_or_one a with rfl | rfl
    · simpa [ne_eq, eq_comm] using hrowZero
    · simpa [ne_eq, eq_comm] using hne

/-- The rows of `Uᵀ A` are the row readouts of `A` along the columns of `U`. -/
theorem row_transpose_mul {p q d : ℕ} (U : MatrixSpace p d) (A : MatrixSpace p q)
    (j : Fin d) :
    (U.transpose * A).row j = rowReadout (U.col j) A := by
  ext k
  simp [Matrix.row, Matrix.col, Matrix.mul_apply, rowReadout_apply]

/-- Injective two-row maps are exactly ordered linearly independent pairs of
vectors in `F₂^p`. -/
def injectiveTwoRowMapEquivLinearIndependent (p : ℕ) :
    InjectiveTwoRowMap p ≃
      {s : Fin 2 → (Fin p → F2) // LinearIndependent F2 s} where
  toFun U := ⟨U.1.col, by
    apply Matrix.mulVec_injective_iff.mp
    exact U.2⟩
  invFun s := by
    let U : MatrixSpace p 2 := fun i j ↦ s.1 j i
    refine ⟨U, ?_⟩
    change Function.Injective U.mulVec
    apply Matrix.mulVec_injective_iff.mpr
    exact s.2
  left_inv U := by
    apply Subtype.ext
    ext i j
    rfl
  right_inv s := by
    apply Subtype.ext
    funext j i
    rfl

/-- The denominator of the detection probability: the number of injective maps
`F₂^2 → F₂^p` is `(2^p - 1)(2^p - 2)`. -/
theorem card_injectiveTwoRowMap (p : ℕ) (hp : 2 ≤ p) :
    Fintype.card (InjectiveTwoRowMap p) = (2 ^ p - 1) * (2 ^ p - 2) := by
  rw [← Nat.card_eq_fintype_card]
  rw [Nat.card_congr (injectiveTwoRowMapEquivLinearIndependent p)]
  rw [card_linearIndependent (by simpa using hp)]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  norm_num [Fin.prod_univ_two]

/-- Apply `A` pointwise to a pair of ambient row vectors, with codomain
restricted to the range of the row-readout map. -/
def twoRowRangeMap {p q : ℕ} (A : MatrixSpace p q) :
    (Fin 2 → (Fin p → F2)) →ₗ[F2]
      (Fin 2 → LinearMap.range A.vecMulLinear) where
  toFun s := fun j ↦ A.vecMulLinear.rangeRestrict (s j)
  map_add' s t := by
    apply funext
    intro j
    apply Subtype.ext
    simp
  map_smul' c s := by
    apply funext
    intro j
    apply Subtype.ext
    simp

/-- The pointwise range-restriction map is surjective. -/
theorem twoRowRangeMap_surjective {p q : ℕ} (A : MatrixSpace p q) :
    Function.Surjective (twoRowRangeMap A) := by
  intro t
  choose s hs using fun j ↦ (t j).2
  refine ⟨s, ?_⟩
  funext j
  apply Subtype.ext
  exact hs j

/-- Linear independence after applying `A` can be checked either in its range
or in the ambient codomain. -/
theorem linearIndependent_twoRowRangeMap_iff {p q : ℕ} (A : MatrixSpace p q)
    (s : Fin 2 → (Fin p → F2)) :
    LinearIndependent F2 (twoRowRangeMap A s) ↔
      LinearIndependent F2 (fun j ↦ rowReadout (s j) A) := by
  change LinearIndependent F2
      (fun j ↦ A.vecMulLinear.rangeRestrict (s j)) ↔
    LinearIndependent F2 (fun j ↦ A.vecMulLinear (s j))
  constructor
  · intro hli
    apply hli.map' (LinearMap.range A.vecMulLinear).subtype
    exact LinearMap.ker_eq_bot.mpr Subtype.coe_injective
  · intro hli
    exact LinearIndependent.of_comp (LinearMap.range A.vecMulLinear).subtype hli

/-- Ordered linearly independent pairs in the range of `A`. -/
def RangeIndependentPair {p q : ℕ} (A : MatrixSpace p q) :=
  {t : Fin 2 → LinearMap.range A.vecMulLinear // LinearIndependent F2 t}

noncomputable instance {p q : ℕ} (A : MatrixSpace p q) :
    Fintype (RangeIndependentPair A) := by
  classical
  exact Subtype.fintype _

/-- Indicator that an ordered pair in the range of `A` is linearly independent. -/
def rangeIndependentPairIndicator {p q : ℕ} (A : MatrixSpace p q)
    (t : Fin 2 → LinearMap.range A.vecMulLinear) : ℝ := by
  classical
  exact if LinearIndependent F2 t then 1 else 0

/-- A detected injective map is equivalently a pair of ambient vectors whose
images under the row-readout map of `A` are linearly independent. -/
def detectedTwoRowMapEquivPullbackLinearIndependent {p q : ℕ} (A : MatrixSpace p q) :
    DetectedTwoRowMap A ≃
      {s : Fin 2 → (Fin p → F2) //
        LinearIndependent F2 (twoRowRangeMap A s)} where
  toFun U := ⟨U.1.1.col, by
    have hrows := (two_le_rank_iff_linearIndependent_rows _).mp U.2
    apply (linearIndependent_twoRowRangeMap_iff A _).mpr
    rw [show (fun j ↦ rowReadout (U.1.1.col j) A) =
        (U.1.1.transpose * A).row by
      funext j
      exact (row_transpose_mul U.1.1 A j).symm]
    exact hrows⟩
  invFun s := by
    let U : MatrixSpace p 2 := fun i j ↦ s.1 j i
    have himage : LinearIndependent F2 (fun j ↦ rowReadout (U.col j) A) := by
      apply (linearIndependent_twoRowRangeMap_iff A _).mp
      rw [show U.col = s.1 by
        funext j i
        rfl]
      exact s.2
    have hcols : LinearIndependent F2 U.col := by
      apply LinearIndependent.of_comp A.vecMulLinear
      exact himage
    let Ui : InjectiveTwoRowMap p := ⟨U, Matrix.mulVec_injective_iff.mpr hcols⟩
    refine ⟨Ui, ?_⟩
    apply (two_le_rank_iff_linearIndependent_rows _).mpr
    rw [show (Ui.1.transpose * A).row = fun j ↦ rowReadout (U.col j) A by
      funext j
      exact row_transpose_mul U A j]
    exact himage
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    rfl
  right_inv s := by
    apply Subtype.ext
    funext j i
    rfl

/-- Uniform pairs in the ambient row space push forward to uniform pairs in
the range of `A`. -/
theorem avg_linearIndependent_twoRowRangeMap {p q : ℕ} (A : MatrixSpace p q) :
    Probability.avg (fun s : Fin 2 → (Fin p → F2) ↦
      rangeIndependentPairIndicator A (twoRowRangeMap A s)) =
    Probability.avg (rangeIndependentPairIndicator A) := by
  classical
  exact Grassmann.avg_comp_surjective_linearMap
    (twoRowRangeMap A) (twoRowRangeMap_surjective A)
    (rangeIndependentPairIndicator A)

/-- The detected-pair density in the ambient space equals the independent-pair
density inside the range of `A`. -/
theorem card_detectedTwoRowMap_div_card_pairSpace {p q : ℕ} (A : MatrixSpace p q) :
    (Fintype.card (DetectedTwoRowMap A) : ℝ) /
        Fintype.card (Fin 2 → (Fin p → F2)) =
      (Fintype.card (RangeIndependentPair A) : ℝ) /
        Fintype.card (Fin 2 → LinearMap.range A.vecMulLinear) := by
  classical
  have havg := avg_linearIndependent_twoRowRangeMap A
  unfold rangeIndependentPairIndicator at havg
  rw [Probability.avg_dite_indicator, Probability.avg_dite_indicator] at havg
  rw [← Fintype.card_subtype] at havg
  rw [← Fintype.card_subtype] at havg
  rw [Fintype.card_congr (detectedTwoRowMapEquivPullbackLinearIndependent A).symm] at havg
  unfold RangeIndependentPair
  exact havg

/-- The row-readout range of `A` has dimension `rank A`. -/
theorem finrank_range_vecMulLinear {p q : ℕ} (A : MatrixSpace p q) :
    Module.finrank F2 (LinearMap.range A.vecMulLinear) = A.rank := by
  rw [range_vecMulLinear]
  exact A.rank_eq_finrank_span_row.symm

/-- The row-readout range of a rank-`r` binary matrix has `2^r` elements. -/
theorem card_range_vecMulLinear {p q : ℕ} (A : MatrixSpace p q) :
    Fintype.card (LinearMap.range A.vecMulLinear) = 2 ^ A.rank := by
  rw [Module.card_eq_pow_finrank (K := F2)
    (V := LinearMap.range A.vecMulLinear)]
  rw [finrank_range_vecMulLinear]
  norm_num

/-- The ambient ordered-pair space over `F₂^p` has `2^(2p)` elements. -/
theorem card_twoRowPairSpace (p : ℕ) :
    Fintype.card (Fin 2 → (Fin p → F2)) = (2 ^ p) ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin]
  rw [Module.card_eq_pow_finrank (K := F2) (V := Fin p → F2)]
  simp

/-- The ordered-pair space in the row-readout range has `2^(2 rank A)` elements. -/
theorem card_twoRowRangePairSpace {p q : ℕ} (A : MatrixSpace p q) :
    Fintype.card (Fin 2 → LinearMap.range A.vecMulLinear) = (2 ^ A.rank) ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_fin, card_range_vecMulLinear]

/-- The number of independent ordered pairs in the rank-`r` row-readout range
is `(2^r - 1)(2^r - 2)`. -/
theorem card_rangeIndependentPair {p q : ℕ} (A : MatrixSpace p q)
    (hrank : 2 ≤ A.rank) :
    Fintype.card (RangeIndependentPair A) =
      (2 ^ A.rank - 1) * (2 ^ A.rank - 2) := by
  rw [← Nat.card_eq_fintype_card]
  unfold RangeIndependentPair
  rw [card_linearIndependent (by
    rw [finrank_range_vecMulLinear]
    exact hrank)]
  rw [finrank_range_vecMulLinear]
  norm_num [Fin.prod_univ_two]

/-- Exact probability that an injective two-row restriction detects a frequency `A` of rank
`r ≥ 2`: `(2^p - 2^(p-r)) (2^p - 2^(p-r+1)) / ((2^p - 1)(2^p - 2))`. -/
theorem twoRowDetectionProbability_exact {p q : ℕ} (A : MatrixSpace p q)
    (hp : 2 ≤ p) (hrank : 2 ≤ A.rank) :
    twoRowDetectionProbability A =
      (((2 : ℝ) ^ p - (2 : ℝ) ^ (p - A.rank)) *
        ((2 : ℝ) ^ p - (2 : ℝ) ^ (p - A.rank + 1))) /
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 2)) := by
  have hrankLe : A.rank ≤ p := A.rank_le_height
  have hpPow : 2 ≤ 2 ^ p := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hrankPow : 2 ≤ 2 ^ A.rank := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A.rank := Nat.pow_le_pow_right (by omega) (by omega)
  have hdensity := card_detectedTwoRowMap_div_card_pairSpace A
  rw [card_twoRowPairSpace, card_twoRowRangePairSpace,
    card_rangeIndependentPair A hrank] at hdensity
  have hdetected : (Fintype.card (DetectedTwoRowMap A) : ℝ) =
      ((2 : ℝ) ^ p) ^ 2 *
        (((2 : ℝ) ^ A.rank - 1) * ((2 : ℝ) ^ A.rank - 2)) /
          ((2 : ℝ) ^ A.rank) ^ 2 := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ 2 ^ A.rank), Nat.cast_sub hrankPow] at hdensity
    have hpReal : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hrankReal : (0 : ℝ) < (2 : ℝ) ^ A.rank := by positivity
    field_simp at hdensity ⊢
    nlinarith
  rw [twoRowDetectionProbability_eq_card_ratio, hdetected,
    card_injectiveTwoRowMap p hp]
  norm_num only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ p),
    Nat.cast_sub hpPow, Nat.cast_pow, Nat.cast_ofNat]
  have hpSplit : (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - A.rank) * (2 : ℝ) ^ A.rank := by
    rw [← pow_add, Nat.sub_add_cancel hrankLe]
  have hsucc : (2 : ℝ) ^ (p - A.rank + 1) =
      (2 : ℝ) ^ (p - A.rank) * 2 := by
    rw [pow_add]
    norm_num
  rw [hpSplit, hsucc]
  have hrankReal : (0 : ℝ) < (2 : ℝ) ^ A.rank := by positivity
  field_simp

/-- The rank-two detection probability, which is the minimum among ranks at
least two. -/
def twoRowDetectionAlpha (p : ℕ) : ℝ :=
  (((2 : ℝ) ^ p - (2 : ℝ) ^ (p - 2)) *
    ((2 : ℝ) ^ p - (2 : ℝ) ^ (p - 2 + 1))) /
    (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 2))

/-- The rank-two detection probability in closed form: `3 · 2^(2p-3) / ((2^p - 1)(2^p - 2))` for
`p ≥ 2`. -/
theorem twoRowDetectionAlpha_eq_paper (p : ℕ) (hp : 2 ≤ p) :
    twoRowDetectionAlpha p =
      (3 * (2 : ℝ) ^ (2 * p - 3)) /
        (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 2)) := by
  unfold twoRowDetectionAlpha
  have hpSplit : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * 4 := by
    calc
      (2 : ℝ) ^ p = 2 ^ (p - 2 + 2) := by rw [Nat.sub_add_cancel hp]
      _ = 2 ^ (p - 2) * 2 ^ 2 := by rw [pow_add]
      _ = 2 ^ (p - 2) * 4 := by norm_num
  have hsucc : (2 : ℝ) ^ (p - 2 + 1) = (2 : ℝ) ^ (p - 2) * 2 := by
    rw [pow_add]
    norm_num
  have hdouble : (2 : ℝ) ^ (2 * p - 3) =
      2 * ((2 : ℝ) ^ (p - 2)) ^ 2 := by
    rw [show 2 * p - 3 = (p - 2) + (p - 2) + 1 by omega]
    rw [pow_add, pow_add]
    ring
  rw [hpSplit, hsucc, hdouble]
  ring

/-- For `p ≥ 2`, every frequency of rank at least two is detected with probability at least
`twoRowDetectionAlpha p`. -/
theorem twoRowDetectionAlpha_le_probability {p q : ℕ} (A : MatrixSpace p q)
    (hp : 2 ≤ p) (hrank : 2 ≤ A.rank) :
    twoRowDetectionAlpha p ≤ twoRowDetectionProbability A := by
  rw [twoRowDetectionProbability_exact A hp hrank]
  unfold twoRowDetectionAlpha
  have hrankLe : A.rank ≤ p := A.rank_le_height
  have hexponent : p - A.rank ≤ p - 2 := Nat.sub_le_sub_left hrank p
  have hpow : (2 : ℝ) ^ (p - A.rank) ≤ (2 : ℝ) ^ (p - 2) := by
    exact pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hexponent
  have hpowSucc : (2 : ℝ) ^ (p - A.rank + 1) ≤
      (2 : ℝ) ^ (p - 2 + 1) := by
    exact pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
      (Nat.add_le_add_right hexponent 1)
  have hpSplit : (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - A.rank) * (2 : ℝ) ^ A.rank := by
    rw [← pow_add, Nat.sub_add_cancel hrankLe]
  have hpTwoSplit : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hp]
  have hfirstNonneg : 0 ≤ (2 : ℝ) ^ p - (2 : ℝ) ^ (p - 2) := by
    rw [hpTwoSplit]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) by positivity]
  have hsecondNonneg : 0 ≤ (2 : ℝ) ^ p - (2 : ℝ) ^ (p - 2 + 1) := by
    rw [show p - 2 + 1 = p - 1 by omega]
    have hpOne : 1 ≤ p := by omega
    rw [show (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 by
      calc
        (2 : ℝ) ^ p = 2 ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hpOne]
        _ = 2 ^ (p - 1) * 2 ^ 1 := by rw [pow_add]
        _ = 2 ^ (p - 1) * 2 := by norm_num]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (p - 1) by positivity]
  have hdenomNonneg : 0 ≤ ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p - 2) := by
    have hpPow : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
      calc
        (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega)
    exact mul_nonneg (by linarith) (by linarith)
  apply div_le_div_of_nonneg_right _ hdenomNonneg
  apply mul_le_mul
  · linarith
  · linarith
  · exact hsecondNonneg
  · linarith

/-- Detection probabilities are nonnegative. -/
theorem twoRowDetectionProbability_nonneg {p q : ℕ} (A : MatrixSpace p q) :
    0 ≤ twoRowDetectionProbability A := by
  rw [twoRowDetectionProbability_eq_card_ratio]
  positivity

/-- For `p ≥ 2`, injective two-row maps exist. -/
theorem nonempty_injectiveTwoRowMap (p : ℕ) (hp : 2 ≤ p) :
    Nonempty (InjectiveTwoRowMap p) := by
  apply Fintype.card_pos_iff.mp
  rw [card_injectiveTwoRowMap p hp]
  have hpow : 4 ≤ 2 ^ p := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  have hfirst : 0 < 2 ^ p - 1 := by omega
  have hsecond : 0 < 2 ^ p - 2 := by omega
  exact Nat.mul_pos hfirst hsecond

/-- Frequencies of rank below two are never detected as local rank-two
frequencies. -/
theorem twoRowDetectionProbability_eq_zero_of_rank_lt_two {p q : ℕ}
    (A : MatrixSpace p q) (hrank : A.rank < 2) :
    twoRowDetectionProbability A = 0 := by
  classical
  unfold twoRowDetectionProbability Probability.avg
  rw [show (∑ U : InjectiveTwoRowMap p,
      if 2 ≤ (U.1.transpose * A).rank then (1 : ℝ) else 0) = 0 by
    apply Finset.sum_eq_zero
    intro U _
    have hpull : (U.1.transpose * A).rank < 2 :=
      (Matrix.rank_mul_le_right U.1.transpose A).trans_lt hrank
    simp [Nat.not_le.mpr hpull]]
  simp

/-- Full-row-rank frequencies are detected by every injective two-row map. -/
theorem twoRowDetectionProbability_eq_one_of_rank_eq_height {p q : ℕ}
    (A : MatrixSpace p q) (hp : 2 ≤ p) (hrank : A.rank = p) :
    twoRowDetectionProbability A = 1 := by
  classical
  have hrows : LinearIndependent F2 A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin p) =
      Module.finrank F2 (Submodule.span F2 (Set.range A.row))
    rw [← A.rank_eq_finrank_span_row, hrank]
    simp
  have hAvec : Function.Injective A.vecMul :=
    Matrix.vecMul_injective_iff.mpr hrows
  have hcardPos : 0 < Fintype.card (InjectiveTwoRowMap p) := by
    rw [card_injectiveTwoRowMap p hp]
    have hpow : 4 ≤ 2 ^ p := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    have hfirst : 0 < 2 ^ p - 1 := by omega
    have hsecond : 0 < 2 ^ p - 2 := by omega
    exact Nat.mul_pos hfirst hsecond
  let : Nonempty (InjectiveTwoRowMap p) := Fintype.card_pos_iff.mp hcardPos
  unfold twoRowDetectionProbability
  rw [show (fun U : InjectiveTwoRowMap p ↦
      if 2 ≤ (U.1.transpose * A).rank then (1 : ℝ) else 0) = fun _ ↦ 1 by
    funext U
    have hcols : LinearIndependent F2 U.1.col :=
      Matrix.mulVec_injective_iff.mp U.2
    have himage : LinearIndependent F2 (fun j ↦ rowReadout (U.1.col j) A) := by
      apply hcols.map' A.vecMulLinear
      exact LinearMap.ker_eq_bot.mpr hAvec
    have hpull : 2 ≤ (U.1.transpose * A).rank := by
      apply (two_le_rank_iff_linearIndependent_rows _).mpr
      rw [show (U.1.transpose * A).row = fun j ↦ rowReadout (U.1.col j) A by
        funext j
        exact row_transpose_mul U.1 A j]
      exact himage
    simp [hpull]]
  exact Probability.avg_const 1

/-- Matrix multiplication and transpose are adjoint for the Frobenius pairing. -/
theorem frobeniusPairing_mul_left {p q d : ℕ} (A : MatrixSpace p q)
    (U : MatrixSpace p d) (X : MatrixSpace d q) :
    frobeniusPairing A (U * X) = frobeniusPairing (U.transpose * A) X := by
  simp only [frobeniusPairing, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i, ∑ j, ∑ k, A i j * (U i k * X k j)) =
        ∑ j, ∑ i, ∑ k, A i j * (U i k * X k j) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, A i j * (U i k * X k j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, A i j * (U i k * X k j) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, (U i k * A i j) * X k j := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Pullback of a matrix character along the linear row map `X ↦ U X`. -/
theorem matrixCharacter_mul_left {p q d : ℕ} (A : MatrixSpace p q)
    (U : MatrixSpace p d) (X : MatrixSpace d q) :
    matrixCharacter A (U * X) = matrixCharacter (U.transpose * A) X := by
  simp [matrixCharacter, frobeniusPairing_mul_left]

/-- Fourier expansion of an affine row restriction, with its local frequency exposed. -/
theorem rowAffineRestriction_fourierExpansion {p q d : ℕ}
    (g : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (U : MatrixSpace p d)
    (X : MatrixSpace d q) :
    rowAffineRestriction g T₀ U X =
      ∑ A : MatrixSpace p q,
        (matrixFourierCoeff g A * matrixCharacter A T₀) *
          matrixCharacter (U.transpose * A) X := by
  unfold rowAffineRestriction
  rw [matrixFourier_inversion g (T₀ + U * X)]
  apply Finset.sum_congr rfl
  intro A _
  rw [matrixCharacter_add_right, matrixCharacter_mul_left]
  ring

/-- A local coefficient is the signed sum of the global
coefficients in the fiber `Uᵀ A = B`. -/
theorem matrixFourierCoeff_rowAffineRestriction {p q d : ℕ}
    (g : MatrixSpace p q → ℝ) (T₀ : MatrixSpace p q) (U : MatrixSpace p d)
    (B : MatrixSpace d q) :
    matrixFourierCoeff (rowAffineRestriction g T₀ U) B =
      ∑ A ∈ rowFrequencyFiber U B,
        matrixFourierCoeff g A * matrixCharacter A T₀ := by
  rw [show rowAffineRestriction g T₀ U = fun X ↦
      ∑ A : MatrixSpace p q,
        (matrixFourierCoeff g A * matrixCharacter A T₀) *
          matrixCharacter (U.transpose * A) X by
    funext X
    exact rowAffineRestriction_fourierExpansion g T₀ U X]
  rw [matrixFourierCoeff_sum]
  simp only [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  unfold rowFrequencyFiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hA : U.transpose * A = B
  · rw [ite_eq_left hA, ite_eq_left hA]
    ring
  · rw [ite_eq_right hA, ite_eq_right hA]
    ring

/-- Fourier coefficients of a polynomial supported on a finite set of matrix
frequencies recover its coefficients on that set and vanish off it. -/
theorem matrixFourierCoeff_finset_characterSum {p q : ℕ}
    (s : Finset (MatrixSpace p q)) (c : MatrixSpace p q → ℝ) (D : MatrixSpace p q) :
    matrixFourierCoeff (fun T ↦ ∑ A ∈ s, c A * matrixCharacter A T) D =
      if D ∈ s then c D else 0 := by
  rw [show (fun T ↦ ∑ A ∈ s, c A * matrixCharacter A T) =
      fun T ↦ ∑ A : MatrixSpace p q,
        (if A ∈ s then c A else 0) * matrixCharacter A T by
    funext T
    simp]
  rw [matrixFourierCoeff_sum]
  simp only [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  simp

/-- After averaging the affine basepoint, the square of a
local coefficient is exactly the global Fourier mass in its frequency fiber. -/
theorem avg_sq_matrixFourierCoeff_rowAffineRestriction {p q d : ℕ}
    (g : MatrixSpace p q → ℝ) (U : MatrixSpace p d) (B : MatrixSpace d q) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      matrixFourierCoeff (rowAffineRestriction g T₀ U) B ^ 2) =
        ∑ A ∈ rowFrequencyFiber U B, (matrixFourierCoeff g A) ^ 2 := by
  simp_rw [matrixFourierCoeff_rowAffineRestriction]
  rw [matrixFourier_parseval]
  simp_rw [matrixFourierCoeff_finset_characterSum]
  unfold rowFrequencyFiber
  rw [Finset.sum_filter]
  simp

/-- Fixed-`U` form of the expected-tail identity: the expected local high-rank tail is
the global Fourier mass whose frequencies remain high-rank after applying
`Uᵀ`. -/
theorem avg_highRankTail_rowAffineRestriction {p q d : ℕ}
    (g : MatrixSpace p q → ℝ) (U : MatrixSpace p d) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      highRankTail (rowAffineRestriction g T₀ U)) =
        ∑ A : MatrixSpace p q with 2 ≤ (U.transpose * A).rank,
          (matrixFourierCoeff g A) ^ 2 := by
  rw [show (fun T₀ : MatrixSpace p q ↦
      highRankTail (rowAffineRestriction g T₀ U)) =
      fun T₀ ↦ ∑ B : MatrixSpace d q,
        if 2 ≤ B.rank then
          matrixFourierCoeff (rowAffineRestriction g T₀ U) B ^ 2
        else 0 by
    funext T₀
    unfold highRankTail
    rw [Finset.sum_filter]]
  rw [Probability.avg_sum_comm]
  rw [show (∑ B : MatrixSpace d q,
      Probability.avg (fun T₀ : MatrixSpace p q ↦
        if 2 ≤ B.rank then
          matrixFourierCoeff (rowAffineRestriction g T₀ U) B ^ 2
        else 0)) =
      ∑ B : MatrixSpace d q,
        if 2 ≤ B.rank then
          ∑ A ∈ rowFrequencyFiber U B, matrixFourierCoeff g A ^ 2
        else 0 by
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : 2 ≤ B.rank
    · simp only [hB, ite_eq_left]
      exact avg_sq_matrixFourierCoeff_rowAffineRestriction g U B
    · simp [hB, Probability.avg_const]]
  unfold rowFrequencyFiber
  simp_rw [Finset.sum_filter]
  rw [show (∑ B : MatrixSpace d q,
      if 2 ≤ B.rank then
        ∑ A : MatrixSpace p q,
          if U.transpose * A = B then matrixFourierCoeff g A ^ 2 else 0
      else 0) =
      ∑ B : MatrixSpace d q, ∑ A : MatrixSpace p q,
        if 2 ≤ B.rank then
          if U.transpose * A = B then matrixFourierCoeff g A ^ 2 else 0
        else 0 by
    apply Finset.sum_congr rfl
    intro B _
    by_cases hB : 2 ≤ B.rank <;> simp [hB]]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ ↦ ?_)
  calc
    (∑ B : MatrixSpace d q,
        if 2 ≤ B.rank then
          if U.transpose * A = B then matrixFourierCoeff g A ^ 2 else 0
        else 0) =
      ∑ B : MatrixSpace d q,
        if U.transpose * A = B then
          if 2 ≤ B.rank then matrixFourierCoeff g A ^ 2 else 0
        else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hB : 2 ≤ B.rank <;>
        by_cases hAB : U.transpose * A = B <;> simp [hB, hAB]
    _ = if 2 ≤ (U.transpose * A).rank then matrixFourierCoeff g A ^ 2 else 0 := by
      simp

/-- Upper half of the local tail comparison: affine row localization cannot create
rank-at-least-two Fourier mass on average. -/
theorem avg_highRankTail_rowAffineRestriction_le {p q d : ℕ}
    (g : MatrixSpace p q → ℝ) (U : MatrixSpace p d) :
    Probability.avg (fun T₀ : MatrixSpace p q ↦
      highRankTail (rowAffineRestriction g T₀ U)) ≤ highRankTail g := by
  rw [avg_highRankTail_rowAffineRestriction]
  unfold highRankTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact hA.trans (Matrix.rank_mul_le_right U.transpose A)
  · intro A _ _
    exact sq_nonneg (matrixFourierCoeff g A)

/-- Averaging over injective two-row maps weights every
global Fourier coefficient by its exact detection probability. -/
theorem avg_avg_highRankTail_injectiveTwoRowRestriction {p q : ℕ}
    (g : MatrixSpace p q → ℝ) :
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
      Probability.avg (fun T₀ : MatrixSpace p q ↦
        highRankTail (rowAffineRestriction g T₀ U.1))) =
      ∑ A : MatrixSpace p q,
        twoRowDetectionProbability A * (matrixFourierCoeff g A) ^ 2 := by
  classical
  simp_rw [avg_highRankTail_rowAffineRestriction]
  rw [show (fun U : InjectiveTwoRowMap p ↦
      ∑ A : MatrixSpace p q with 2 ≤ (U.1.transpose * A).rank,
        matrixFourierCoeff g A ^ 2) =
      fun U ↦ ∑ A : MatrixSpace p q,
        (if 2 ≤ (U.1.transpose * A).rank then 1 else 0) *
          matrixFourierCoeff g A ^ 2 by
    funext U
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hA : 2 ≤ (U.1.transpose * A).rank <;> simp [hA]]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [show (fun U : InjectiveTwoRowMap p ↦
      (if 2 ≤ (U.1.transpose * A).rank then 1 else 0) *
        matrixFourierCoeff g A ^ 2) =
      fun U ↦ matrixFourierCoeff g A ^ 2 *
        (if 2 ≤ (U.1.transpose * A).rank then 1 else 0) by
    funext U
    ring]
  rw [Probability.avg_mul_left]
  unfold twoRowDetectionProbability
  ring

/-- Lower half of the local tail comparison: the average local tail retains at least the
rank-two detection fraction of the global high-rank tail. -/
theorem twoRowDetectionAlpha_mul_highRankTail_le_avg {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (hp : 2 ≤ p) :
    twoRowDetectionAlpha p * highRankTail g ≤
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          highRankTail (rowAffineRestriction g T₀ U.1))) := by
  rw [avg_avg_highRankTail_injectiveTwoRowRestriction]
  unfold highRankTail
  calc
    twoRowDetectionAlpha p *
        (∑ A : MatrixSpace p q with 2 ≤ A.rank, matrixFourierCoeff g A ^ 2) =
      ∑ A : MatrixSpace p q with 2 ≤ A.rank,
        twoRowDetectionAlpha p * matrixFourierCoeff g A ^ 2 := by
          rw [Finset.mul_sum]
    _ ≤ ∑ A : MatrixSpace p q with 2 ≤ A.rank,
        twoRowDetectionProbability A * matrixFourierCoeff g A ^ 2 := by
      apply Finset.sum_le_sum
      intro A hA
      apply mul_le_mul_of_nonneg_right
      · exact twoRowDetectionAlpha_le_probability A hp (Finset.mem_filter.mp hA).2
      · exact sq_nonneg (matrixFourierCoeff g A)
    _ ≤ ∑ A : MatrixSpace p q,
        twoRowDetectionProbability A * matrixFourierCoeff g A ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro A _ _
      exact mul_nonneg (twoRowDetectionProbability_nonneg A)
        (sq_nonneg (matrixFourierCoeff g A))

/-- Upper half of the local tail comparison after averaging over injective two-row maps. -/
theorem avg_avg_highRankTail_injectiveTwoRowRestriction_le {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (hp : 2 ≤ p) :
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
      Probability.avg (fun T₀ : MatrixSpace p q ↦
        highRankTail (rowAffineRestriction g T₀ U.1))) ≤ highRankTail g := by
  let : Nonempty (InjectiveTwoRowMap p) := nonempty_injectiveTwoRowMap p hp
  calc
    Probability.avg (fun U : InjectiveTwoRowMap p ↦
        Probability.avg (fun T₀ : MatrixSpace p q ↦
          highRankTail (rowAffineRestriction g T₀ U.1))) ≤
      Probability.avg (fun _U : InjectiveTwoRowMap p ↦ highRankTail g) := by
        apply Probability.avg_le_avg
        intro U
        exact avg_highRankTail_rowAffineRestriction_le g U.1
    _ = highRankTail g := Probability.avg_const _

/-- Local tail comparison: for `p ≥ 2`, the average high-rank tail of the injective affine two-row
restrictions of `g` is at least `twoRowDetectionAlpha p` times the high-rank tail of `g`, and at
most the high-rank tail of `g`. -/
theorem localTailComparison_injectiveTwoRowRestriction {p q : ℕ}
    (g : MatrixSpace p q → ℝ) (hp : 2 ≤ p) :
    twoRowDetectionAlpha p * highRankTail g ≤
        Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦
            highRankTail (rowAffineRestriction g T₀ U.1))) ∧
      Probability.avg (fun U : InjectiveTwoRowMap p ↦
          Probability.avg (fun T₀ : MatrixSpace p q ↦
            highRankTail (rowAffineRestriction g T₀ U.1))) ≤ highRankTail g := by
  exact ⟨twoRowDetectionAlpha_mul_highRankTail_le_avg g hp,
    avg_avg_highRankTail_injectiveTwoRowRestriction_le g hp⟩

end
end Grassmann.BilinearForms
