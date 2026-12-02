import PCP.GoldreichSudan.BSVW.FamilyParameters
import PCP.GoldreichSudan.BSVW.LTCAdapter

/-!
# The code family of Lemma 5.1 of Ben-Sasson–Sudan–Vadhan–Wigderson

This file assembles, at each construction index `n`, the binary locally testable code of
Lemma 5.1 of Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW03), with the degree schedule
`bsvwDegree` of errata E48 of `PCP.BSVW03` in place of the paper's `d = m^m`. A
`BSVWConstruction` packages the small-biased canonical-line sampler over `GF(2^r)`; from it the
file builds the augmented block code and its two-query tester over the field, and their binary
versions through a fixed `ZMod 2`-basis. The canonical-line and projective-origin queries share
one index type, `BSVWAugmentedCarrier`. The main facts are the existence of the sampler for large
`n` (`eventually_nonempty_bsvwConstruction`), perfect completeness and rejection of far words
for the binary tester, and relative distance `1/2` for the binary code.
-/

namespace PCP.GoldreichSudan
section

open scoped BigOperators
open PCP.MRLowDegree PCP.BGHSV04
open DHK.HadLintest

noncomputable section

/-- The fixed numerator in the BSVW sampler bias. -/
def bsvwBiasNumerator : ℝ := 1 / (2 : ℝ) ^ 100

/-- The sampler bias at construction index `n`, ambient dimension `n+1`. -/
def bsvwBias (C n : ℕ) : ℝ :=
  bsvwBiasNumerator /
    ((((n + 1) * bsvwFieldExponent C (n + 1) : ℕ) : ℝ))

/--
The sampler data at construction index `n` (ambient dimension `n + 1`): a finite nonempty seed
set `Y` and directions `direction y ∈ GF(2^r)^(n+1)`, each with a nonzero `pivot` coordinate,
forming a `bsvwBias C n`-biased family; at most `bsvwSeedBound C (n+1)` and at most `|F|^(n+1)`
seeds; and the field-size condition `2^100 · (n+1) · log₂|F| ≤ |F|`.
-/
structure BSVWConstruction (C n : ℕ) where
  Y : Type
  instFintypeY : Fintype Y
  instNonemptyY : Nonempty Y
  direction : Y → Fin (n + 1) →
    GaloisField 2 (bsvwFieldExponent C (n + 1))
  pivot : Y → Fin (n + 1)
  pivot_ne_zero : ∀ y : Y, direction y (pivot y) ≠ 0
  smallBias : PCP.BGHSV04.finiteFieldSmallBias direction (bsvwBias C n)
  seed_card_le : Fintype.card Y ≤ bsvwSeedBound C (n + 1)
  card_le :
    (Fintype.card Y : ℝ) ≤
      (Fintype.card (GaloisField 2 (bsvwFieldExponent C (n + 1))) : ℝ) ^ (n + 1)
  fieldLarge :
    (2 : ℝ) ^ 100 *
        (((n + 1 : ℕ) : ℝ) * PCP.BSVW03.fieldBitSize
          (GaloisField 2 (bsvwFieldExponent C (n + 1)))) ≤
      (Fintype.card (GaloisField 2 (bsvwFieldExponent C (n + 1))) : ℝ)

set_option maxRecDepth 2048 in
/-- For `C ≥ 6`, a `BSVWConstruction C n` exists for all sufficiently large `n`. -/
theorem eventually_nonempty_bsvwConstruction (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ n : ℕ in Filter.atTop, Nonempty (BSVWConstruction C n) := by
  have halpha : 0 < bsvwBiasNumerator := by
    unfold bsvwBiasNumerator
    positivity
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (eventually_bsvw_tester_hFbig C hC)
  have hfieldShift : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ 100 *
          (((n + 1 : ℕ) : ℝ) * PCP.BSVW03.fieldBitSize
            (GaloisField 2 (bsvwFieldExponent C (n + 1)))) ≤
        (Fintype.card (GaloisField 2 (bsvwFieldExponent C (n + 1))) : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨A, ?_⟩
    intro n hn
    exact hA (n + 1) (hn.trans (Nat.le_succ n))
  filter_upwards [eventually_exists_bsvwCanonicalSampler C hC bsvwBiasNumerator halpha,
    hfieldShift] with n hsampler hfield
  dsimp only at hsampler
  obtain ⟨Y, instY, nonemptyY, direction, pivot, _hnonzero, hpivot, hbias, hY, hcard⟩ :=
    hsampler
  letI : Fintype Y := instY
  refine ⟨{
    Y := Y
    instFintypeY := instY
    instNonemptyY := nonemptyY
    direction := direction
    pivot := pivot
    pivot_ne_zero := hpivot
    smallBias := ?_
    seed_card_le := ?_
    card_le := hcard
    fieldLarge := hfield
  }⟩
  simpa [bsvwBias, bsvwBiasNumerator] using hbias
  apply bsvw_sampler_card_le_seedBound
  · exact Nat.mul_pos (by omega)
      (Nat.pos_of_ne_zero (bsvw_fieldExponent_ne_zero hC (by omega)))
  · simpa [bsvwBiasNumerator] using hY

namespace BSVWConstruction

attribute [instance] instFintypeY instNonemptyY

/-- The extension field selected at one construction index. -/
abbrev ExtField {C n : ℕ} (_D : BSVWConstruction C n) :=
  GaloisField 2 (bsvwFieldExponent C (n + 1))

/-- The augmented block code `bsvwAugmentedBlockCode` of degree `bsvwDegree (n + 1)` over the
extension field. -/
def fieldCode {C n : ℕ} (D : BSVWConstruction C n) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact bsvwAugmentedBlockCode (d := bsvwDegree (n + 1)) D.direction D.pivot

/-- The augmented two-query tester `bsvwAugmentedTester` over the extension field. -/
def fieldTester {C n : ℕ} (D : BSVWConstruction C n) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact bsvwAugmentedTester (bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero

/-- The canonical binary basis of the selected extension field. -/
def basis {C n : ℕ} (hC : 6 ≤ C) (D : BSVWConstruction C n) :
    Module.Basis (Fin (bsvwFieldExponent C (n + 1))) (ZMod 2) D.ExtField :=
  gfBasis _ (bsvw_fieldExponent_ne_zero hC (by omega))

/-- The binary code obtained from `fieldCode` by writing each field symbol in the basis
`D.basis hC`. -/
def binaryCode {C n : ℕ} (hC : 6 ≤ C) (D : BSVWConstruction C n) :=
  binaryBlockCode (D.basis hC) (fieldCode D)

/-- The binary tester obtained from `fieldTester` through the basis `D.basis hC`. -/
def binaryTester {C n : ℕ} (hC : 6 ≤ C) (D : BSVWConstruction C n) :=
  binaryLinearCodewordTester (D.basis hC) (fieldTester D)

/-- A block-linear encoder as the linear map required by `LTCFamily`. -/
def linearMapOfBlockCode {F : Type*} [_root_.Field F] {ell K N : ℕ}
    (C₀ : BlockCode F ell K N) (hlinear : BlockCode.IsBlockLinearCode C₀) :
    (Fin K → F) →ₗ[F] (Fin N → Sym F ell) where
  toFun := C₀.encode
  map_add' x y := by
    simpa using hlinear 1 1 x y
  map_smul' a x := by
    have h := hlinear a 0 x 0
    simpa using h

/-- The encoder of `binaryCode` as a `ZMod 2`-linear map. -/
def encode {C n : ℕ} (hC : 6 ≤ C) (D : BSVWConstruction C n) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  exact linearMapOfBlockCode (binaryCode hC D)
    (binaryBlockCode_isBlockLinearCode (D.basis hC) (fieldCode D)
      (bsvwAugmentedBlockCode_isBlockLinearCode D.direction D.pivot))

/-- The extension field has size at least `6 (n+1) d` with `d = bsvwDegree (n + 1)`. -/
theorem six_dimension_degree_le_card {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    6 * (n + 1) * bsvwDegree (n + 1) ≤ Fintype.card D.ExtField := by
  rw [Fintype.card_eq_nat_card]
  exact (bsvw_galoisField_card_window hC (by omega)).1

/-- The selected degree is strictly below the field size. -/
theorem degree_lt_card {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    bsvwDegree (n + 1) < Fintype.card D.ExtField := by
  have h := D.six_dimension_degree_le_card hC
  have hd : 0 < bsvwDegree (n + 1) := pow_pos (by omega) _
  exact (by
    calc
      bsvwDegree (n + 1) = 1 * bsvwDegree (n + 1) := by simp
      _ < (6 * (n + 1)) * bsvwDegree (n + 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hd
      _ = 6 * (n + 1) * bsvwDegree (n + 1) := by ring
      _ ≤ Fintype.card D.ExtField := h)

/-- The field-size bound `5d ≤ |F|` needed by the tester, from `six_dimension_degree_le_card`. -/
theorem five_degree_le_card {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    5 * bsvwDegree (n + 1) ≤ Fintype.card D.ExtField := by
  exact (by
    have h := D.six_dimension_degree_le_card hC
    calc
      5 * bsvwDegree (n + 1) ≤
          (6 * (n + 1)) * bsvwDegree (n + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 6 * (n + 1) * bsvwDegree (n + 1) := by ring
      _ ≤ Fintype.card D.ExtField := h)

/-- The sampler bias meets the tester's bias condition
`bsvwBias C n ≤ 1/(2^100 · (n+1) · log₂|F|)`. -/
theorem bias_le_testerThreshold {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    bsvwBias C n ≤
      1 / ((2 : ℝ) ^ 100 *
        (((n + 1 : ℕ) : ℝ) * PCP.BSVW03.fieldBitSize D.ExtField)) := by
  have hr : bsvwFieldExponent C (n + 1) ≠ 0 :=
    bsvw_fieldExponent_ne_zero hC (by omega)
  rw [← PCP.BGHSV04.fieldBitSize_eq_bsvw,
    PCP.BGHSV04.fieldBitSize_eq_finrank,
    GaloisField.finrank 2 hr]
  unfold bsvwBias bsvwBiasNumerator
  push_cast
  have ha : (0 : ℝ) < n + 1 := by positivity
  have hr' : (0 : ℝ) < bsvwFieldExponent C (n + 1) := by
    exact_mod_cast Nat.pos_of_ne_zero hr
  field_simp
  norm_num

/-- The binary encoder `D.encode hC` is injective. -/
theorem encode_injective {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) : Function.Injective (D.encode hC) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  change Function.Injective (binaryCode hC D).encode
  apply binaryBlockCode_encode_injective
  exact bsvwAugmentedBlockCode_encode_injective D.direction D.pivot
    D.pivot_ne_zero (D.degree_lt_card hC)

/-- The binary tester accepts every codeword of `binaryCode` with probability `1`. -/
theorem binaryTester_perfectCompleteness {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    (D.binaryTester hC).PerfectCompleteness (D.binaryCode hC).codewords := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  apply binaryLinearCodewordTester_perfectCompleteness
  change (bsvwAugmentedTester (bsvwDegree (n + 1)) D.direction D.pivot
      D.pivot_ne_zero).PerfectCompleteness
    (bsvwAugmentedBlockCode (d := bsvwDegree (n + 1))
      D.direction D.pivot).codewords
  rw [bsvwAugmentedBlockCode_codewords_eq]
  exact bsvwAugmentedTester_perfectCompleteness
    (bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero

/-- The binary tester rejects every word `w` with probability at least `2^-45` times the
relative distance from `w` to `binaryCode`. -/
theorem binaryTester_rejectsFar {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n) :
    (D.binaryTester hC).RejectsFar (D.binaryCode hC).codewords (1 / 2 ^ 45) 0 := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  apply binaryLinearCodewordTester_rejectsFar
  change (bsvwAugmentedTester (bsvwDegree (n + 1)) D.direction D.pivot
      D.pivot_ne_zero).RejectsFar
    (bsvwAugmentedBlockCode (d := bsvwDegree (n + 1))
      D.direction D.pivot).codewords (1 / 2 ^ 45) 0
  rw [bsvwAugmentedBlockCode_codewords_eq]
  exact bsvwAugmentedTester_rejectsFar
    (lambda := bsvwBias C n) (bsvwDegree (n + 1)) D.direction D.pivot
      D.pivot_ne_zero (D.five_degree_le_card hC)
      (by simpa [Nat.mul_assoc] using D.six_dimension_degree_le_card hC) D.fieldLarge
      (by unfold bsvwBias bsvwBiasNumerator; positivity)
      D.smallBias (D.bias_le_testerThreshold hC) D.card_le

/-- Encodings of distinct binary messages are at relative distance at least `1/2`. -/
theorem binaryCode_relativeDistance_ge {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n)
    (x y : Fin (bsvwMessageBits C (n + 1)) → ZMod 2) (hxy : x ≠ y) :
    (1 / 2 : ℝ) ≤ PCP.RobustLTC.relativeDistance
      ((D.binaryCode hC).encode x) ((D.binaryCode hC).encode y) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  let b := D.basis hC
  let p := basisDecodeVector b x
  let q := basisDecodeVector b y
  have hpq : p ≠ q := by
    exact fun hpq => hxy ((basisDecodeVector_injective b) hpq)
  let P := msgPoly (bsvwDegree (n + 1))
    (fun e => p (Fintype.equivFin (ExpLE (n + 1) (bsvwDegree (n + 1))) e))
  let Q := msgPoly (bsvwDegree (n + 1))
    (fun e => q (Fintype.equivFin (ExpLE (n + 1) (bsvwDegree (n + 1))) e))
  have hP : P.totalDegree ≤ bsvwDegree (n + 1) := msgPoly_totalDegree_le _
  have hQ : Q.totalDegree ≤ bsvwDegree (n + 1) := msgPoly_totalDegree_le _
  have hPQ : P ≠ Q := by
    intro hPQ
    apply hpq
    apply (bsvwAugmentedBlockCode_encode_injective D.direction D.pivot
      D.pivot_ne_zero (D.degree_lt_card hC))
    change bsvwAugmentedFSWordFin (bsvwDegree (n + 1)) D.direction D.pivot P =
      bsvwAugmentedFSWordFin (bsvwDegree (n + 1)) D.direction D.pivot Q
    rw [hPQ]
  have hfield := bsvwAugmentedFSWordFin_distance_ge
    (d := bsvwDegree (n + 1)) D.direction D.pivot D.pivot_ne_zero
      P Q hPQ hP hQ
  have hdecodeX :
      basisDecodeBlockWord b ((D.binaryCode hC).encode x) =
        (D.fieldCode).encode p := by
    funext i
    simp [binaryCode, binaryBlockCode, basisDecodeBlockWord, b, p]
  have hdecodeY :
      basisDecodeBlockWord b ((D.binaryCode hC).encode y) =
        (D.fieldCode).encode q := by
    funext i
    simp [binaryCode, binaryBlockCode, basisDecodeBlockWord, b, q]
  have htransport := relativeDistance_basisDecodeBlockWord b
    ((D.binaryCode hC).encode x) ((D.binaryCode hC).encode y)
  rw [hdecodeX, hdecodeY] at htransport
  change 1 - (bsvwDegree (n + 1) : ℝ) / Fintype.card D.ExtField ≤
    PCP.RobustLTC.relativeDistance ((D.fieldCode).encode p) ((D.fieldCode).encode q)
    at hfield
  rw [htransport] at hfield
  have hcardPos : (0 : ℝ) < Fintype.card D.ExtField := by positivity
  have hsix : (6 : ℝ) * bsvwDegree (n + 1) ≤
      Fintype.card D.ExtField := by
    exact_mod_cast (by
      calc
        6 * bsvwDegree (n + 1) ≤
            (6 * (n + 1)) * bsvwDegree (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 6 * (n + 1) * bsvwDegree (n + 1) := by ring
        _ ≤ Fintype.card D.ExtField := D.six_dimension_degree_le_card hC)
  have hratio : (bsvwDegree (n + 1) : ℝ) / Fintype.card D.ExtField ≤ 1 / 6 := by
    apply (div_le_iff₀ hcardPos).2
    nlinarith
  exact le_trans (by nlinarith : (1 / 2 : ℝ) ≤
    1 - (bsvwDegree (n + 1) : ℝ) / Fintype.card D.ExtField) hfield

/-- Encodings of distinct binary messages are at Hamming distance at least half the block
length. -/
theorem binaryCode_distance_ge {C n : ℕ} (hC : 6 ≤ C)
    (D : BSVWConstruction C n)
    (x y : Fin (bsvwMessageBits C (n + 1)) → ZMod 2) (hxy : x ≠ y) :
    (1 / 2 : ℝ) *
        (Nat.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot) : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        ((D.encode hC) x) ((D.encode hC) y) : ℝ) := by
  letI : Fintype D.ExtField := Fintype.ofFinite D.ExtField
  letI : DecidableEq D.ExtField := Classical.decEq D.ExtField
  letI : Nonempty (canonicalLineCarrier (F := D.ExtField) D.pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty D.Y)
    exact ⟨⟨y, ⟨0, by simp⟩⟩⟩
  letI : Nonempty (CoordinateDirection D.ExtField (n + 1)) :=
    coordinateDirection_nonempty_of_pos (Nat.zero_lt_succ n)
  have hrel := D.binaryCode_relativeDistance_ge hC x y hxy
  unfold PCP.RobustLTC.relativeDistance at hrel
  simp only [Fintype.card_fin] at hrel
  rw [← Fintype.card_eq_nat_card]
  have hcardPos :
      (0 : ℝ) < Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot) := by
    positivity
  change (1 / 2 : ℝ) *
      (Fintype.card (BSVWAugmentedCarrier D.ExtField D.Y n D.pivot) : ℝ) ≤
    (PCP.RobustLTC.hammingDistance
      ((D.binaryCode hC).encode x) ((D.binaryCode hC).encode y) : ℝ)
  exact (le_div_iff₀ hcardPos).mp hrel

end BSVWConstruction

end
end
end PCP.GoldreichSudan
