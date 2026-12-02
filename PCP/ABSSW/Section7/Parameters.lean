import Mathlib.Algebra.Order.Floor.Div
import PCP.ABSSW.Section7.FiniteField
import PCP.ABSSW.Endgame.ParameterSelection

/-!
# Concrete dyadic parameters for corrected Section 7

The integer-ceiling form of the parameter choices of Section 7 of ABSSW (ECCC TR26-134): grid
size `h = 2^w` with `w ≈ log₂ log₂ n`, dimension `m = ⌈log₂ n / w⌉`, the field `GF(2^t)` with
`t = 6 s` for a logarithmic scale `s`, and the radix `m1 = ⌊D^(1/6)⌋ + 1`. The file proves the
field-size and resource inequalities these choices satisfy for large `n`.
-/

namespace PCP.ABSSW
section

noncomputable section

/-- A dyadic upper approximation to `log₂ n`. -/
def section7Height (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- A positive dyadic approximation to `log₂(section7Height n)`. -/
def section7Width (n : ℕ) : ℕ := Nat.log 2 (section7Height n) + 1

/-- The Section-7 grid cardinality. -/
def section7GridCard (n : ℕ) : ℕ := 2 ^ section7Width n

/-- The integer-ceiling variant of the paper's `log n / log log n`
dimension. -/
def section7Dimension (n : ℕ) : ℕ := section7Height n ⌈/⌉ section7Width n

/-- The logarithmic field-scale factor in the paper's exponent choice. -/
def section7FieldScale (K n : ℕ) : ℕ :=
  Nat.log 2 (K * section7GridCard n * section7Dimension n) + 1

/-- For `c = 6 = 2^3 - 2`, this is the paper's exponent
`t = 2*c'*s` with `c' = 3`. -/
def section7FieldExponent (K n : ℕ) : ℕ := 2 * 3 * section7FieldScale K n

theorem section7Height_pos (n : ℕ) : 0 < section7Height n := by
  unfold section7Height
  omega

theorem section7Width_pos (n : ℕ) : 0 < section7Width n := by
  unfold section7Width
  omega

/-- The selected dimension is positive, so the field exponent depends on the grid scale. -/
theorem section7Dimension_pos (n : ℕ) : 0 < section7Dimension n := by
  have hceil : section7Height n ≤ section7Width n * section7Dimension n := by
    unfold section7Dimension
    exact (ceilDiv_le_iff_le_mul (b := section7Height n)
      (a := section7Width n) (c := section7Height n ⌈/⌉ section7Width n)
      (section7Width_pos n)).mp le_rfl
  by_contra hzero
  have hdim : section7Dimension n = 0 := Nat.eq_zero_of_not_pos hzero
  rw [hdim] at hceil
  exact (not_le_of_gt (section7Height_pos n)) (by simpa using hceil)

/-- The grid cardinality is below the field cardinality selected from any
positive scale factor. -/
theorem section7GridCard_le_twoPow_fieldExponent (K n : ℕ) (hK : 1 ≤ K) :
    section7GridCard n ≤ 2 ^ section7FieldExponent K n := by
  let X := K * section7GridCard n * section7Dimension n
  have hgridDim : section7GridCard n ≤ section7GridCard n * section7Dimension n := by
    nth_rw 1 [← Nat.mul_one (section7GridCard n)]
    gcongr
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (section7Dimension_pos n))
  have hX : section7GridCard n ≤ X := by
    calc
      section7GridCard n ≤ K * section7GridCard n := by
        simpa only [Nat.mul_comm] using
          (Nat.le_mul_of_pos_right (section7GridCard n) hK)
      _ ≤ K * section7GridCard n * section7Dimension n :=
        Nat.le_mul_of_pos_right _ (section7Dimension_pos n)
      _ = X := rfl
  have hscale : X < 2 ^ section7FieldScale K n := by
    unfold section7FieldScale
    exact Nat.lt_pow_succ_log_self (by omega) X
  have hsmall : section7GridCard n ≤ 2 ^ section7FieldScale K n :=
    hX.trans (Nat.le_of_lt hscale)
  have hexp : section7FieldScale K n ≤ 2 * 3 * section7FieldScale K n := by omega
  calc
    section7GridCard n ≤ 2 ^ section7FieldScale K n := hsmall
    _ ≤ 2 ^ (2 * 3 * section7FieldScale K n) := Nat.pow_le_pow_right (by omega) hexp
    _ = 2 ^ section7FieldExponent K n := by rfl

/-- The sixth power of the scale base lies below the selected field size. -/
theorem section7FieldBase_pow_six_le_twoPow_fieldExponent (K n : ℕ) :
    (K * section7GridCard n * section7Dimension n) ^ 6 ≤
      2 ^ section7FieldExponent K n := by
  let X := K * section7GridCard n * section7Dimension n
  have hscale : X < 2 ^ section7FieldScale K n := by
    unfold section7FieldScale
    exact Nat.lt_pow_succ_log_self (by omega) X
  have hpow := Nat.pow_le_pow_left (Nat.le_of_lt hscale) 6
  calc
    X ^ 6 ≤ (2 ^ section7FieldScale K n) ^ 6 := hpow
    _ = 2 ^ (section7FieldScale K n * 6) := by rw [pow_mul]
    _ = 2 ^ section7FieldExponent K n := by
      congr 1
      unfold section7FieldExponent
      ring

/-- The Section-7 corrected grid-margin numerator at `c = 6`, `c₂ = 5`,
and `d = 5hm` is dominated by the sixth power of the concrete scale base. -/
theorem section7_correctedGridMargin_numerator_le_base_pow_six
    (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    48 * 6 * 5 * h * m +
        4 * (12 * 6 + 1) * 5 * h * m * h + 2 ≤
      (100000 * h * m) ^ 6 := by
  let z := h * m
  have hz : 1 ≤ z := by
    dsimp [z]
    exact Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
  have hfirst : h * m ≤ z ^ 2 := by
    change z ≤ z ^ 2
    calc
      z = z * 1 := (Nat.mul_one z).symm
      _ ≤ z * z := Nat.mul_le_mul_left z hz
      _ = z ^ 2 := by ring
  have hhlez : h ≤ z := by
    dsimp [z]
    exact Nat.le_mul_of_pos_right h (by omega)
  have hsecond : h * m * h ≤ z ^ 2 := by
    calc
      h * m * h = h * z := by dsimp [z]; ring
      _ ≤ z * z := by gcongr
      _ = z ^ 2 := by ring
  have hsmall :
      48 * 6 * 5 * h * m +
          4 * (12 * 6 + 1) * 5 * h * m * h + 2 ≤ 2902 * z ^ 2 := by
    calc
      48 * 6 * 5 * h * m + 4 * (12 * 6 + 1) * 5 * h * m * h + 2 =
          1440 * (h * m) + 1460 * (h * m * h) + 2 := by ring
      _ ≤ 1440 * z ^ 2 + 1460 * z ^ 2 + 2 := by gcongr
      _ ≤ 2902 * z ^ 2 := by
        have htwo : 2 ≤ 2 * z ^ 2 := by omega
        omega
  have hzpow : z ^ 2 ≤ z ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlarge : 2902 * z ^ 2 ≤ (100000 * h * m) ^ 6 := by
    calc
      2902 * z ^ 2 ≤ 2902 * z ^ 6 := Nat.mul_le_mul_left _ hzpow
      _ ≤ 100000 ^ 6 * z ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (100000 * h * m) ^ 6 := by
        dsimp [z]
        ring
  exact hsmall.trans hlarge

/-- The concrete `q = 2^t` choice supplies the field-versus-grid inequality
needed in the last, deterministic step of the corrected Section-7 soundness argument. -/
theorem section7_correctedFieldGridBound (n : ℕ) :
    48 * 6 * 5 * section7GridCard n * section7Dimension n +
        4 * (12 * 6 + 1) * 5 * section7GridCard n * section7Dimension n *
          section7GridCard n + 2 ≤
      2 ^ section7FieldExponent 100000 n := by
  have hgrid : 1 ≤ section7GridCard n := by
    unfold section7GridCard
    exact Nat.one_le_two_pow
  have hdim : 1 ≤ section7Dimension n :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (section7Dimension_pos n))
  calc
    48 * 6 * 5 * section7GridCard n * section7Dimension n +
        4 * (12 * 6 + 1) * 5 * section7GridCard n * section7Dimension n *
          section7GridCard n + 2 ≤
        (100000 * section7GridCard n * section7Dimension n) ^ 6 :=
      section7_correctedGridMargin_numerator_le_base_pow_six
        (section7GridCard n) (section7Dimension n) hgrid hdim
    _ ≤ 2 ^ section7FieldExponent 100000 n :=
      section7FieldBase_pow_six_le_twoPow_fieldExponent 100000 n

/-- The same concrete field choice also meets the independent low-degree
test field-size condition; this is not inferred from the grid-margin bound. -/
theorem section7_lowDegreeTestBound_numerator_le_base_pow_six
    (h m : ℕ) (hh : 1 ≤ h) (hm : 1 ≤ m) :
    100000 * (4 * 6 * (5 * h * m) + 1) ^ 3 ≤ (100000 * h * m) ^ 6 := by
  let z := h * m
  have hz : 1 ≤ z := by
    dsimp [z]
    exact Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
  have hlinear : 4 * 6 * (5 * h * m) + 1 ≤ 121 * z := by
    calc
      4 * 6 * (5 * h * m) + 1 = 120 * z + 1 := by dsimp [z]; ring
      _ ≤ 120 * z + z := by omega
      _ = 121 * z := by ring
  have hcube : (4 * 6 * (5 * h * m) + 1) ^ 3 ≤ (121 * z) ^ 3 :=
    Nat.pow_le_pow_left hlinear 3
  have hzpow : z ^ 3 ≤ z ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    100000 * (4 * 6 * (5 * h * m) + 1) ^ 3 ≤ 100000 * (121 * z) ^ 3 :=
      Nat.mul_le_mul_left _ hcube
    _ = 100000 * 121 ^ 3 * z ^ 3 := by ring
    _ ≤ 100000 ^ 6 * z ^ 6 := by gcongr <;> norm_num
    _ = (100000 * h * m) ^ 6 := by
      dsimp [z]
      ring

/-- The selected `q` satisfies Algorithm 8's separate low-degree-test field
bound at the concrete degree `d = 5hm`. -/
theorem section7_lowDegreeTestFieldBound (n : ℕ) :
    100000 * (4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1) ^ 3 ≤
      2 ^ section7FieldExponent 100000 n := by
  have hgrid : 1 ≤ section7GridCard n := by
    unfold section7GridCard
    exact Nat.one_le_two_pow
  have hdim : 1 ≤ section7Dimension n :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (section7Dimension_pos n))
  calc
    100000 * (4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1) ^ 3 ≤
        (100000 * section7GridCard n * section7Dimension n) ^ 6 :=
      section7_lowDegreeTestBound_numerator_le_base_pow_six
        (section7GridCard n) (section7Dimension n) hgrid hdim
    _ ≤ 2 ^ section7FieldExponent 100000 n :=
      section7FieldBase_pow_six_le_twoPow_fieldExponent 100000 n

/-- The concrete low-degree-test bound also supplies the smaller field-room
conditions used by corrected NewLDT. -/
theorem section7_fieldRoomBounds (n : ℕ) :
    7 < 2 ^ section7FieldExponent 100000 n ∧
      100000 * 7 ^ 3 ≤ 2 ^ section7FieldExponent 100000 n := by
  have hgrid : 1 ≤ section7GridCard n := by
    unfold section7GridCard
    exact Nat.one_le_two_pow
  have hdim : 1 ≤ section7Dimension n :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (section7Dimension_pos n))
  have hbase : 7 ≤ 4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1 := by
    have hprod : 1 ≤ section7GridCard n * section7Dimension n := by
      exact Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
    calc
      7 ≤ 120 * (section7GridCard n * section7Dimension n) + 1 := by omega
      _ = 4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1 := by ring
  have hpow : 7 ^ 3 ≤
      (4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1) ^ 3 :=
    Nat.pow_le_pow_left hbase 3
  have hsmall : 100000 * 7 ^ 3 ≤
      100000 * (4 * 6 * (5 * section7GridCard n * section7Dimension n) + 1) ^ 3 :=
    Nat.mul_le_mul_left _ hpow
  have hlarge := section7_lowDegreeTestFieldBound n
  constructor
  · have : 7 < 100000 * 7 ^ 3 := by norm_num
    exact lt_of_lt_of_le this (hsmall.trans hlarge)
  · exact hsmall.trans hlarge

/-- Cardinality of the concrete field selected for the corrected verifier. -/
theorem section7_concreteField_card (n : ℕ) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    Fintype.card (GaloisField 2 (section7FieldExponent 100000 n)) =
      2 ^ section7FieldExponent 100000 n := by
  letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  have ht : section7FieldExponent 100000 n ≠ 0 := by
    change 2 * 3 * section7FieldScale 100000 n ≠ 0
    have hs : 0 < section7FieldScale 100000 n := by
      unfold section7FieldScale
      omega
    omega
  calc
    Fintype.card (GaloisField 2 (section7FieldExponent 100000 n)) =
        Nat.card (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.card_eq_nat_card
    _ = 2 ^ section7FieldExponent 100000 n :=
      galoisField_two_natCard _ ht

/-- The concrete field and grid choice gives `gamma > 0` such that every rate in `[0, gamma]`
satisfies the finite margins `algorithm8CorrectedFiniteExactMargins` of corrected Algorithm 8. -/
theorem exists_pos_section7ConcreteExactMargins
    (n : ℕ) (H : Finset (GaloisField 2 (section7FieldExponent 100000 n)))
    (hH : H.card = section7GridCard n) :
    letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
      Fintype.ofFinite _
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ G : ℝ, 0 ≤ G → G ≤ gamma →
      algorithm8CorrectedFiniteExactMargins
        (F := GaloisField 2 (section7FieldExponent 100000 n)) 6
        (5 * section7GridCard n * section7Dimension n)
        (2 * section7GridCard n * section7Dimension n) H G := by
  letI : Fintype (GaloisField 2 (section7FieldExponent 100000 n)) :=
    Fintype.ofFinite _
  have ht : section7FieldExponent 100000 n ≠ 0 := by
    change 2 * 3 * section7FieldScale 100000 n ≠ 0
    have hs : 0 < section7FieldScale 100000 n := by
      unfold section7FieldScale
      omega
    omega
  have hcard : Fintype.card (GaloisField 2 (section7FieldExponent 100000 n)) =
      2 ^ section7FieldExponent 100000 n := by
    calc
      Fintype.card (GaloisField 2 (section7FieldExponent 100000 n)) =
          Nat.card (GaloisField 2 (section7FieldExponent 100000 n)) :=
        Fintype.card_eq_nat_card
      _ = 2 ^ section7FieldExponent 100000 n :=
        galoisField_two_natCard _ ht
  apply exists_pos_algorithm8CorrectedFiniteExactMargins_of_section7DegreeScale
    6 (5 * section7GridCard n * section7Dimension n)
      (2 * section7GridCard n * section7Dimension n) (section7Dimension n) 5 H
  · rw [hH]
  · gcongr
    omega
  · rw [hcard, hH]
    exact section7_correctedFieldGridBound n

/-- Existence of the least integer strictly above the sixth root of `D`. -/
theorem exists_section7M1 (D : ℕ) : ∃ r : ℕ, D < r ^ 6 := by
  refine ⟨D + 1, ?_⟩
  calc
    D < D + 1 := Nat.lt_succ_self D
    _ = (D + 1) ^ 1 := by simp
    _ ≤ (D + 1) ^ 6 :=
      Nat.pow_le_pow_right (Nat.succ_pos D) (by omega)

/-- The paper's `floor(D^(1/6))+1`, characterized as the least natural
number whose sixth power is strictly larger than `D`. -/
noncomputable def section7M1 (D : ℕ) : ℕ := Nat.find (exists_section7M1 D)

theorem section7_lt_m1_pow (D : ℕ) : D < (section7M1 D) ^ 6 :=
  Nat.find_spec (exists_section7M1 D)

theorem section7_m1_pos (D : ℕ) : 0 < section7M1 D := by
  by_contra hzero
  have hzero' : section7M1 D = 0 := Nat.eq_zero_of_not_pos hzero
  have hlt := section7_lt_m1_pow D
  rw [hzero'] at hlt
  simp at hlt

/-- Minimality gives the lower sixth-root inequality used by NewLDT. -/
theorem section7_m1_pred_pow_le (D : ℕ) : (section7M1 D - 1) ^ 6 ≤ D := by
  by_contra h
  have hlt : D < (section7M1 D - 1) ^ 6 := Nat.lt_of_not_ge h
  have hless : section7M1 D - 1 < section7M1 D :=
    Nat.sub_one_lt (Nat.ne_of_gt (section7_m1_pos D))
  exact (Nat.find_min (exists_section7M1 D) hless) hlt

/-- Once the common degree budget is at least `5^6`, the selected radix also
meets Algorithm 8's fixed `c = 6` lower bound. -/
theorem section7_six_le_m1_of_fivePow_le (D : ℕ) (hD : 5 ^ 6 ≤ D) :
    6 ≤ section7M1 D := by
  by_contra h
  have hm : section7M1 D ≤ 5 := by omega
  have hpow : (section7M1 D) ^ 6 ≤ 5 ^ 6 :=
    Nat.pow_le_pow_left hm 6
  exact (not_le_of_gt (section7_lt_m1_pow D)) (hpow.trans hD)

/-- The dyadic Section-7 degree budget enters the fixed-radix regime on an
explicit (deliberately coarse) asymptotic input range. -/
theorem section7_radixLowerBound_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    5 ^ 6 ≤ 5 * section7GridCard n * section7Dimension n := by
  have hlog : 2047 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) hn
  have hheight : 2 ^ 11 ≤ section7Height n := by
    unfold section7Height
    norm_num
    omega
  have hwidthLog : 11 ≤ Nat.log 2 (section7Height n) :=
    Nat.le_log_of_pow_le (by omega) hheight
  have hwidth : 12 ≤ section7Width n := by
    unfold section7Width
    omega
  have hgrid : 2 ^ 12 ≤ section7GridCard n := by
    unfold section7GridCard
    exact Nat.pow_le_pow_right (by omega) hwidth
  have hdim : 1 ≤ section7Dimension n :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (section7Dimension_pos n))
  calc
    5 ^ 6 ≤ 5 * 2 ^ 12 * 1 := by norm_num
    _ ≤ 5 * section7GridCard n * section7Dimension n := by gcongr

/-- On the explicit large-input range, the dyadic grid exponent is already
large enough for the sharper sixth-root estimate used by the resource bound. -/
theorem section7_twelve_le_width_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) : 12 ≤ section7Width n := by
  have hlog : 2047 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) hn
  have hheight : 2 ^ 11 ≤ section7Height n := by
    unfold section7Height
    norm_num
    omega
  have hwidthLog : 11 ≤ Nat.log 2 (section7Height n) :=
    Nat.le_log_of_pow_le (by omega) hheight
  unfold section7Width
  omega

/-- Above the concrete Section-7 cutoff, the cubic fixed-degree query count
is absorbed by the dyadic width scale. -/
theorem section7_two_mul_cube_le_twoPow (ell : ℕ) (hell : 12 ≤ ell) :
    2 * ell ^ 3 ≤ 2 ^ ell := by
  induction ell, hell using Nat.le_induction with
  | base => norm_num
  | succ ell hell ih =>
      have hstep : (ell + 1) ^ 3 ≤ 2 * ell ^ 3 := by
        norm_num [pow_succ]
        nlinarith
      calc
        2 * (ell + 1) ^ 3 ≤ 2 * (2 * ell ^ 3) :=
          Nat.mul_le_mul_left _ hstep
        _ = 2 * (2 * ell ^ 3) := rfl
        _ ≤ 2 * (2 ^ ell) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (ell + 1) := by ring

/-- The fixed-degree Hadamard-query exponent in the proof tables is
linear in `log₂ n` for the concrete Section-7 field exponent. -/
theorem section7_queryExponent_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7FieldExponent 100000 n + 3 ≤ 22 * section7Width n ∧
      (section7FieldExponent 100000 n + 3) ^ 3 ≤ 16384 * section7Height n := by
  let L := section7Height n
  let ell := section7Width n
  let h := section7GridCard n
  let m := section7Dimension n
  have hell : 12 ≤ ell := by
    dsimp [ell]
    exact section7_twelve_le_width_of_inputLarge n hn
  have hm : m ≤ h := by
    have hdim : section7Dimension n ≤ section7Height n := by
      unfold section7Dimension
      apply (ceilDiv_le_iff_le_mul (b := section7Height n)
        (a := section7Width n) (c := section7Height n)
        (section7Width_pos n)).mpr
      exact Nat.le_mul_of_pos_left _ (section7Width_pos n)
    have hheight : section7Height n ≤ section7GridCard n := by
      unfold section7GridCard section7Width
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (section7Height n))
    simpa only [m, h] using hdim.trans hheight
  have hX : 100000 * h * m ≤ 2 ^ (2 * ell + 17) := by
    calc
      100000 * h * m ≤ 100000 * h * h := Nat.mul_le_mul_left (100000 * h) hm
      _ = 100000 * (h * h) := by ring
      _ ≤ 2 ^ 17 * (h * h) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ 17 * h * h := by ring
      _ = 2 ^ (2 * ell + 17) := by
        change 2 ^ 17 * 2 ^ ell * 2 ^ ell = 2 ^ (2 * ell + 17)
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
  have hlog : Nat.log 2 (100000 * h * m) ≤ 2 * ell + 17 := by
    have hpowpos : 0 < 2 ^ (2 * ell + 17) := pow_pos (by omega) _
    have hlt : 100000 * h * m < 2 ^ (2 * ell + 17 + 1) := by
      calc
        100000 * h * m ≤ 2 ^ (2 * ell + 17) := hX
        _ < 2 ^ (2 * ell + 17) + 2 ^ (2 * ell + 17) := Nat.lt_add_of_pos_right hpowpos
        _ = 2 ^ (2 * ell + 17 + 1) := by rw [pow_succ]; ring
    have := Nat.log_lt_of_lt_pow' (by omega : 2 * ell + 17 + 1 ≠ 0) hlt
    omega
  have ht : section7FieldExponent 100000 n + 3 ≤ 22 * ell := by
    unfold section7FieldExponent section7FieldScale
    change 2 * 3 * (Nat.log 2 (100000 * h * m) + 1) + 3 ≤ 22 * ell
    omega
  have hcube : (section7FieldExponent 100000 n + 3) ^ 3 ≤ 10648 * ell ^ 3 := by
    calc
      (section7FieldExponent 100000 n + 3) ^ 3 ≤ (22 * ell) ^ 3 :=
        Nat.pow_le_pow_left ht 3
      _ = 10648 * ell ^ 3 := by ring
  have hellcube : 2 * ell ^ 3 ≤ 2 ^ ell := section7_two_mul_cube_le_twoPow ell hell
  have hpow : 10648 * ell ^ 3 ≤ 2 ^ (ell + 13) := by
    calc
      10648 * ell ^ 3 = 5324 * (2 * ell ^ 3) := by ring
      _ ≤ 5324 * 2 ^ ell := Nat.mul_le_mul_left _ hellcube
      _ ≤ 8192 * 2 ^ ell := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (ell + 13) := by
        calc
          8192 * 2 ^ ell = 2 ^ 13 * 2 ^ ell := by norm_num
          _ = 2 ^ (ell + 13) := by
            rw [← Nat.pow_add]
            congr 1
            omega
  have hpowlog : 2 ^ (ell - 1) ≤ L := by
    have hellpred : ell - 1 = Nat.log 2 L := by
      dsimp [ell, L, section7Width]
    rw [hellpred]
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (section7Height_pos n))
  constructor
  · simpa only [ell] using ht
  · calc
      (section7FieldExponent 100000 n + 3) ^ 3 ≤ 10648 * ell ^ 3 := hcube
      _ ≤ 2 ^ (ell + 13) := hpow
      _ = 16384 * 2 ^ (ell - 1) := by
        rw [show ell + 13 = (ell - 1) + 14 by omega, pow_add]
        norm_num
        ring
      _ ≤ 16384 * L := Nat.mul_le_mul_left _ hpowlog
      _ = 16384 * section7Height n := by rfl

/-- The concrete field exponent itself is linear in the input height. This
is the one-factor bound used when counting random tapes. -/
theorem section7_fieldExponent_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7FieldExponent 100000 n ≤ 22 * section7Height n := by
  have ht := (section7_queryExponent_le_height_of_inputLarge n hn).1
  have hwidth : section7Width n ≤ section7Height n := by
    unfold section7Width
    exact Nat.succ_le_iff.mpr
      (Nat.log_lt_self 2 (Nat.ne_of_gt (section7Height_pos n)))
  omega

/-- The chosen ceiling dimension is no larger than the dyadic grid base. -/
theorem section7_dimension_le_gridCard (n : ℕ) :
    section7Dimension n ≤ section7GridCard n := by
  have hdim : section7Dimension n ≤ section7Height n := by
    unfold section7Dimension
    apply (ceilDiv_le_iff_le_mul (b := section7Height n)
      (a := section7Width n) (c := section7Height n)
      (section7Width_pos n)).mpr
    exact Nat.le_mul_of_pos_left _ (section7Width_pos n)
  have hheight : section7Height n ≤ section7GridCard n := by
    unfold section7GridCard section7Width
    exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) (section7Height n))
  exact hdim.trans hheight

/-- The ceiling choice retains the paper's product bound
`ell*m = O(L)` before any field or radix substitution. -/
theorem section7_width_mul_dimension_le_height_add_width (n : ℕ) :
    section7Width n * section7Dimension n ≤ section7Height n + section7Width n := by
  unfold section7Dimension
  calc
    section7Width n * (section7Height n ⌈/⌉ section7Width n) =
        ((section7Height n + section7Width n - 1) / section7Width n) *
          section7Width n := by
      rw [Nat.ceilDiv_eq_add_pred_div]
      ring
    _ ≤ section7Height n + section7Width n - 1 := Nat.div_mul_le_self _ _
    _ ≤ section7Height n + section7Width n := Nat.sub_le _ _

/-- The paper's field exponent multiplied by the ceiling dimension is linear
in the input logarithm. -/
theorem section7_fieldExponent_mul_dimension_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7FieldExponent 100000 n * section7Dimension n ≤ 44 * section7Height n := by
  let L := section7Height n
  let ell := section7Width n
  let m := section7Dimension n
  have ht : section7FieldExponent 100000 n ≤ 22 * ell := by
    have h := (section7_queryExponent_le_height_of_inputLarge n hn).1
    dsimp [ell]
    omega
  have hell : ell ≤ L := by
    dsimp [ell, L, section7Width]
    exact Nat.succ_le_iff.mpr (Nat.log_lt_self 2 (Nat.ne_of_gt (section7Height_pos n)))
  have hm : ell * m ≤ L + ell := by
    simpa only [ell, m, L] using section7_width_mul_dimension_le_height_add_width n
  calc
    section7FieldExponent 100000 n * m ≤ (22 * ell) * m :=
      Nat.mul_le_mul_right m ht
    _ = 22 * (ell * m) := by ring
    _ ≤ 22 * (L + ell) := Nat.mul_le_mul_left _ hm
    _ ≤ 44 * L := by omega
    _ = 44 * section7Height n := by rfl

/-- Elementary dyadic domination used for the square-root-grid radix bound. -/
theorem section7_succ_le_twoPow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      calc
        k + 2 ≤ 2 * (k + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (k + 1) := by ring

/-- The field exponent times the sixth-root radix is also linear in
the input logarithm. -/
theorem section7_fieldExponent_mul_m1_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n)
    (hm1 : section7M1 (5 * section7GridCard n * section7Dimension n) ≤
      2 ^ (section7Width n / 2 + 2)) :
    section7FieldExponent 100000 n *
        section7M1 (5 * section7GridCard n * section7Dimension n) ≤
      352 * section7Height n := by
  let L := section7Height n
  let ell := section7Width n
  let h := section7GridCard n
  let k := ell / 2
  have ht : section7FieldExponent 100000 n ≤ 22 * ell := by
    have hbound := (section7_queryExponent_le_height_of_inputLarge n hn).1
    dsimp [ell]
    omega
  have hm1' : section7M1 (5 * section7GridCard n * section7Dimension n) ≤
      2 ^ (k + 2) := by
    simpa only [k, ell] using hm1
  have hmod : ell % 2 < 2 := Nat.mod_lt _ (by omega)
  have hdiv : ell % 2 + 2 * k = ell := by
    dsimp [k]
    exact Nat.mod_add_div _ _
  have hell : ell ≤ 2 ^ (k + 1) := by
    calc
      ell ≤ 2 * k + 1 := by omega
      _ ≤ 2 * (k + 1) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ (section7_succ_le_twoPow k)
      _ = 2 ^ (k + 1) := by ring
  have hproduct : ell * 2 ^ (k + 2) ≤ 8 * h := by
    calc
      ell * 2 ^ (k + 2) ≤ 2 ^ (k + 1) * 2 ^ (k + 2) :=
        Nat.mul_le_mul_right _ hell
      _ = 2 ^ (2 * k + 3) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (ell + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 8 * h := by
        change 2 ^ (ell + 3) = 8 * 2 ^ ell
        rw [show ell + 3 = 3 + ell by omega, pow_add]
        norm_num
  have hheight : h ≤ 2 * L := by
    change 2 ^ (Nat.log 2 (section7Height n) + 1) ≤ 2 * section7Height n
    rw [pow_succ]
    calc
      2 ^ Nat.log 2 (section7Height n) * 2 =
          2 * 2 ^ Nat.log 2 (section7Height n) := by ring
      _ ≤ 2 * section7Height n := Nat.mul_le_mul_left _
        (Nat.pow_log_le_self 2 (Nat.ne_of_gt (section7Height_pos n)))
  calc
    section7FieldExponent 100000 n *
        section7M1 (5 * section7GridCard n * section7Dimension n) ≤
        (22 * ell) * 2 ^ (k + 2) := Nat.mul_le_mul ht hm1'
    _ = 22 * (ell * 2 ^ (k + 2)) := by ring
    _ ≤ 22 * (8 * h) := Nat.mul_le_mul_left _ hproduct
    _ ≤ 352 * L := by omega
    _ = 352 * section7Height n := by rfl

/-- The selected radix is at most a square-root-scale dyadic grid quantity.
This is the Section-7 root estimate that keeps the stored line tables
polynomially bounded. -/
theorem section7_m1_le_sqrtGrid_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7M1 (5 * section7GridCard n * section7Dimension n) ≤
      2 ^ (section7Width n / 2 + 2) := by
  let h := section7GridCard n
  let m := section7Dimension n
  let r := 2 ^ (section7Width n / 2 + 2)
  have hwidth := section7_twelve_le_width_of_inputLarge n hn
  have hgrid : 2 ^ 12 ≤ h := by
    dsimp [h, section7GridCard]
    exact Nat.pow_le_pow_right (by omega : 0 < 2) hwidth
  have hfive : 5 < h := lt_of_lt_of_le (by norm_num) hgrid
  have hpos : 0 < h := lt_of_lt_of_le (by norm_num) hgrid
  have hdim : m ≤ h := by
    dsimp [m, h]
    exact section7_dimension_le_gridCard n
  have hcube : 5 * h * m < h ^ 3 := by
    calc
      5 * h * m ≤ 5 * h * h := Nat.mul_le_mul_left (5 * h) hdim
      _ < h * h * h := by
        calc
          5 * h * h = 5 * (h * h) := by ring
          _ < h * (h * h) :=
            (Nat.mul_lt_mul_right (Nat.mul_pos hpos hpos)).mpr hfive
          _ = h * h * h := by ring
      _ = h ^ 3 := by ring
  have hdiv : section7Width n % 2 + 2 * (section7Width n / 2) =
      section7Width n := Nat.mod_add_div _ _
  have hmod : section7Width n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hexponent : 3 * section7Width n ≤
      (section7Width n / 2 + 2) * 6 := by omega
  have hrpow : h ^ 3 ≤ r ^ 6 := by
    calc
      h ^ 3 = 2 ^ (section7Width n * 3) := by
        dsimp [h, section7GridCard]
        rw [pow_mul]
      _ ≤ 2 ^ ((section7Width n / 2 + 2) * 6) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      _ = r ^ 6 := by
        dsimp [r]
        rw [pow_mul]
  have hDr : 5 * h * m < r ^ 6 := hcube.trans_le hrpow
  simpa only [section7M1, h, m, r] using
    (Nat.find_min' (exists_section7M1 (5 * h * m)) hDr)

/-- The selected radix supplies the concrete `t*m1` resource bound without
assuming a root estimate as a hypothesis. -/
theorem section7_fieldExponent_mul_selectedM1_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7FieldExponent 100000 n *
        section7M1 (5 * section7GridCard n * section7Dimension n) ≤
      352 * section7Height n :=
  section7_fieldExponent_mul_m1_le_height_of_inputLarge n hn
    (section7_m1_le_sqrtGrid_of_inputLarge n hn)

/-- The complete field-table exponent in the eight stored corrected tables is
linear in the input logarithm. -/
theorem section7_fieldTableExponent_le_height_of_inputLarge (n : ℕ)
    (hn : 2 ^ 2047 ≤ n) :
    section7FieldExponent 100000 n *
        (8 * section7Dimension n +
          6 * section7M1 (5 * section7GridCard n * section7Dimension n)) ≤
      2464 * section7Height n := by
  have hm := section7_fieldExponent_mul_dimension_le_height_of_inputLarge n hn
  have hm1 := section7_fieldExponent_mul_selectedM1_le_height_of_inputLarge n hn
  calc
    section7FieldExponent 100000 n *
        (8 * section7Dimension n +
          6 * section7M1 (5 * section7GridCard n * section7Dimension n)) =
        8 * (section7FieldExponent 100000 n * section7Dimension n) +
          6 * (section7FieldExponent 100000 n *
            section7M1 (5 * section7GridCard n * section7Dimension n)) := by ring
    _ ≤ 8 * (44 * section7Height n) + 6 * (352 * section7Height n) := by gcongr
    _ = 2464 * section7Height n := by ring

/-- For the fixed corrected choice `c = 6`, the field `GF(2^t)` with the paper's exponent
contains a grid `H` of size `section7GridCard n`, a `ZMod 2`-basis, a primitive seventh root of
unity `zeta` and a nontrivial cube root of unity `omega`. -/
theorem exists_section7ConcreteFieldMaterial (K n : ℕ) (hK : 1 ≤ K) :
    ∃ (H : Finset (GaloisField 2 (section7FieldExponent K n)))
      (basis : Module.Basis (Fin (section7FieldExponent K n)) (ZMod 2)
        (GaloisField 2 (section7FieldExponent K n)))
      (zeta omega : GaloisField 2 (section7FieldExponent K n)),
      H.card = section7GridCard n ∧ IsPrimitiveRoot zeta 7 ∧
        omega ^ 3 = 1 ∧ omega ≠ 1 := by
  apply exists_section7FiniteFieldMaterial_of_reportExponent 6
    (section7GridCard n) 3 (section7FieldScale K n)
  · change 2 * 3 * section7FieldScale K n ≠ 0
    have hs : 0 < section7FieldScale K n := by
      unfold section7FieldScale
      omega
    omega
  · exact section7GridCard_le_twoPow_fieldExponent K n hK
  · left
    norm_num

/-- The dyadic height is below the grid base raised to its selected
dimension, so the grid accommodates every `n`-vertex input graph. -/
theorem section7_inputCard_le_gridCard_pow_dimension (n : ℕ) :
    n ≤ (section7GridCard n) ^ section7Dimension n := by
  have hlog : n < 2 ^ section7Height n := by
    unfold section7Height
    exact Nat.lt_pow_succ_log_self (by omega) n
  have hceil : section7Height n ≤ section7Width n * section7Dimension n := by
    unfold section7Dimension
    exact (ceilDiv_le_iff_le_mul (b := section7Height n)
      (a := section7Width n) (c := section7Height n ⌈/⌉ section7Width n)
      (section7Width_pos n)).mp le_rfl
  have hpow : 2 ^ section7Height n ≤ 2 ^
      (section7Width n * section7Dimension n) :=
    Nat.pow_le_pow_right (by omega) hceil
  calc
    n ≤ 2 ^ section7Height n := Nat.le_of_lt hlog
    _ ≤ 2 ^ (section7Width n * section7Dimension n) := hpow
    _ = (section7GridCard n) ^ section7Dimension n := by
      rw [section7GridCard, pow_mul]

end

end
end PCP.ABSSW
