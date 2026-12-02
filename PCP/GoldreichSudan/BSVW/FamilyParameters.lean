import PCP.GoldreichSudan.BSVW.AugmentedTester
import PCP.GoldreichSudan.Codes.BinaryCode
import PCP.BGHSV04.Claim85.SamplerNumerics
import PCP.BSVW03.LocallyTestableCodes

/-!
# Parameters for Lemma 5.1 of Ben-Sasson–Sudan–Vadhan–Wigderson

Counting and field-size estimates for the locally testable codes of Lemma 5.1 of Ben-Sasson,
Sudan, Vadhan and Wigderson (BSVW03), *Randomness-efficient Low Degree Tests and Short PCPs via
Epsilon-Biased Sets*.

The paper picks degree `d = m^m` and uses the estimate `binom(m+d, m) ≥ d^m`, which is false: the
coefficient count loses a factor of order `m!`. This file uses the degree
`bsvwDegree a = a^(2a)` instead (`PCP/BSVW03/ERRATA.md` E48), whose extra exponent absorbs the
factorial. It proves:

* the exact number of normalized projective directions in `F^a`
  (`coordinateDirection_card_eq_pow_sub_div`) and the bound `≤ 2|F|^(a-1)`;
* the choice of the field `GF(2^r)` with `r = ⌈log₂ (C·a·d)⌉`, whose size lies in
  `[C·a·d, 2·C·a·d)` (`bsvw_twoPower_field_window`, `bsvw_galoisField_card_window`);
* the binary message length `bsvwMessageBits C a`, its growth, and `a ≤ √(log₂ k)`
  (`bsvw_index_le_sqrtLog_message`);
* the block-length and alphabet bounds of Lemma 5.1 for the augmented code
  (`bsvw_augmentedCarrier_blockLength_le`, `bsvw_alphabetBits_le`);
* the existence of the small-bias line sampler of Alon–Goldreich–Håstad–Peralta (AGHP) at these
  parameters (`eventually_exists_bsvwCanonicalSampler`).

These are the counting inputs to `PCP.GoldreichSudan.bsvw_lemma5_1_bridge`.
-/

namespace PCP.GoldreichSudan
section

open DHK.HadLintest

noncomputable section

/-! ## Number of normalized directions -/

/-- `|D| · (|F| - 1) + 1 = |F|^a`, where `D` is the set of normalized nonzero directions in `F^a`:
the zero vector is one point, and each normalized direction has `|F| - 1` nonzero multiples. -/
theorem coordinateDirection_card_mul_sub_add_one
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : ℕ) :
    Fintype.card (CoordinateDirection F a) * (Fintype.card F - 1) + 1 =
      Fintype.card F ^ a := by
  have h := (Fintype.card_congr
    (coordinateSectionEquiv (F := F) (m := a))).symm
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod] at h
  rw [Fintype.card_units F] at h
  exact h

/-- The number of normalized directions in `F^a` is `(|F|^a - 1) / (|F| - 1)`. -/
theorem coordinateDirection_card_eq_pow_sub_div
    {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : ℕ) :
    Fintype.card (CoordinateDirection F a) =
      (Fintype.card F ^ a - 1) / (Fintype.card F - 1) := by
  let q := Fintype.card F
  let D := Fintype.card (CoordinateDirection F a)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqsub : 0 < q - 1 := by omega
  have hexact : D * (q - 1) + 1 = q ^ a := by
    simpa [q, D] using coordinateDirection_card_mul_sub_add_one (F := F) a
  have hprod : D * (q - 1) = q ^ a - 1 := by omega
  calc
    D = (q - 1) * D / (q - 1) :=
      (Nat.mul_div_cancel_left D hqsub).symm
    _ = D * (q - 1) / (q - 1) := by rw [Nat.mul_comm]
    _ = (q ^ a - 1) / (q - 1) := by rw [hprod]

/-- For `a ≥ 1`, there are at most `2 |F|^(a-1)` normalized directions in `F^a`. -/
theorem coordinateDirection_card_le_two_mul_pow_pred
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a : ℕ} (ha : 1 ≤ a) :
    Fintype.card (CoordinateDirection F a) ≤
      2 * Fintype.card F ^ (a - 1) := by
  let q := Fintype.card F
  let D := Fintype.card (CoordinateDirection F a)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqsub : 0 < q - 1 := by omega
  have hexact : D * (q - 1) + 1 = q ^ a := by
    simpa [q, D] using coordinateDirection_card_mul_sub_add_one (F := F) a
  have hleft : D * (q - 1) ≤ q ^ a := by omega
  have hfactor : q ≤ 2 * (q - 1) := by omega
  have hpow : q ^ a = q ^ (a - 1) * q := by
    calc
      q ^ a = q ^ ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha]
      _ = q ^ (a - 1) * q := pow_succ _ _
  have hright : q ^ a ≤ (2 * q ^ (a - 1)) * (q - 1) := by
    rw [hpow]
    calc
      q ^ (a - 1) * q ≤ q ^ (a - 1) * (2 * (q - 1)) :=
        Nat.mul_le_mul_left _ hfactor
      _ = (2 * q ^ (a - 1)) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right (hleft.trans hright) hqsub

/-- The coordinate set of the augmented code (pseudorandom lines indexed by `Y`, plus the lines
through the origin) has at most `(|Y| + 2) |F|^n` elements. -/
theorem bsvwAugmentedCarrier_card_le
    {F Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {n : ℕ} (pivot : Y → Fin (n + 1)) :
    Fintype.card (BSVWAugmentedCarrier F Y n pivot) ≤
      (Fintype.card Y + 2) * Fintype.card F ^ n := by
  rw [Fintype.card_sum,
    PCP.BGHSV04.card_canonicalLineCarrier (F := F) (Nat.zero_lt_succ n) pivot]
  have horigin := coordinateDirection_card_le_two_mul_pow_pred
    (F := F) (a := n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  simp only [Nat.succ_sub_one] at horigin ⊢
  calc
    Fintype.card Y * Fintype.card F ^ n +
          Fintype.card (CoordinateDirection F (n + 1)) ≤
        Fintype.card Y * Fintype.card F ^ n +
          2 * Fintype.card F ^ n := Nat.add_le_add_left horigin _
    _ = (Fintype.card Y + 2) * Fintype.card F ^ n := by ring

/-! ## The characteristic-two field -/

/-- The total degree `a^(2a)` used for ambient dimension `a` (the corrected schedule of
`PCP/BSVW03/ERRATA.md` E48; the paper uses `a^a`). -/
def bsvwDegree (a : ℕ) : ℕ := a ^ (2 * a)

/-- The target field size `C · a · a^(2a)`; the field is the smallest power of two above it. -/
def bsvwFieldTarget (C a : ℕ) : ℕ := C * a * bsvwDegree a

/-- The extension degree `r = ⌈log₂ (bsvwFieldTarget C a)⌉` of the field `GF(2^r)`. -/
def bsvwFieldExponent (C a : ℕ) : ℕ := Nat.clog 2 (bsvwFieldTarget C a)

theorem bsvwFieldTarget_two_le {C a : ℕ} (hC : 6 ≤ C) (ha : 1 ≤ a) :
    2 ≤ bsvwFieldTarget C a := by
  have hd : 1 ≤ bsvwDegree a := Nat.one_le_pow _ _ (by omega)
  dsimp [bsvwFieldTarget]
  calc
    2 ≤ C := by omega
    _ = C * 1 := by simp
    _ ≤ C * a := Nat.mul_le_mul_left C ha
    _ = (C * a) * 1 := by simp
    _ ≤ (C * a) * bsvwDegree a := Nat.mul_le_mul_left (C * a) hd

/-- `2^r` lies in `[target, 2 · target)`, where `r = bsvwFieldExponent C a`. -/
theorem bsvw_twoPower_field_window {C a : ℕ} (hC : 6 ≤ C) (ha : 1 ≤ a) :
    bsvwFieldTarget C a ≤ 2 ^ bsvwFieldExponent C a ∧
      2 ^ bsvwFieldExponent C a < 2 * bsvwFieldTarget C a := by
  simpa [bsvwFieldExponent] using
    two_pow_clog_window (bsvwFieldTarget C a) (bsvwFieldTarget_two_le hC ha)

theorem bsvw_fieldExponent_ne_zero {C a : ℕ} (hC : 6 ≤ C) (ha : 1 ≤ a) :
    bsvwFieldExponent C a ≠ 0 := by
  have htarget : 1 < bsvwFieldTarget C a := bsvwFieldTarget_two_le hC ha
  exact Nat.ne_of_gt (Nat.clog_pos (by norm_num) htarget)

/-- For `C ≥ 6` and `a ≥ 1`, the field `GF(2^r)`, `r = bsvwFieldExponent C a`, has size in
`[6 a d, 2 C a d)` with `d = bsvwDegree a`. -/
theorem bsvw_galoisField_card_window {C a : ℕ} (hC : 6 ≤ C) (ha : 1 ≤ a) :
    6 * a * bsvwDegree a ≤
        Nat.card (GaloisField 2 (bsvwFieldExponent C a)) ∧
      Nat.card (GaloisField 2 (bsvwFieldExponent C a)) <
        2 * C * a * bsvwDegree a := by
  have hr := bsvw_fieldExponent_ne_zero hC ha
  have hcard :
      Nat.card (GaloisField 2 (bsvwFieldExponent C a)) =
        2 ^ bsvwFieldExponent C a :=
    card_galoisField_two (bsvwFieldExponent C a) hr
  have hwindow := bsvw_twoPower_field_window hC ha
  rw [hcard]
  constructor
  · calc
      6 * a * bsvwDegree a ≤ C * a * bsvwDegree a := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (a * bsvwDegree a) hC
      _ = bsvwFieldTarget C a := by simp [bsvwFieldTarget, Nat.mul_assoc]
      _ ≤ 2 ^ bsvwFieldExponent C a := hwindow.1
  · calc
      2 ^ bsvwFieldExponent C a < 2 * bsvwFieldTarget C a := hwindow.2
      _ = 2 * C * a * bsvwDegree a := by simp [bsvwFieldTarget, Nat.mul_assoc]

/-- The case `C = 6` of `bsvw_galoisField_card_window`: `6 a d ≤ |F| < 12 a d`. -/
theorem bsvw_galoisField_card_window_six {a : ℕ} (ha : 1 ≤ a) :
    6 * a * bsvwDegree a ≤
        Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) ∧
      Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) <
        12 * a * bsvwDegree a := by
  simpa using bsvw_galoisField_card_window (C := 6) (a := a) (by norm_num) ha

/-! ## Message lengths -/

/-- The message length in bits: the number of monomials of degree at most `bsvwDegree a` in `a`
variables, times the extension degree `r` (one field coefficient is `r` bits). -/
def bsvwMessageBits (C a : ℕ) : ℕ :=
  Fintype.card (ExpLE a (bsvwDegree a)) * bsvwFieldExponent C a

/-- For `a ≥ 2`, `2^a ≤ C · a · a^(2a)`. -/
theorem two_pow_le_bsvwFieldTarget {C a : ℕ} (hC : 6 ≤ C) (ha : 2 ≤ a) :
    2 ^ a ≤ bsvwFieldTarget C a := by
  have hpowBase : 2 ^ a ≤ a ^ a := Nat.pow_le_pow_left ha a
  have hpowExponent : a ^ a ≤ a ^ (2 * a) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hdegree : 2 ^ a ≤ bsvwDegree a :=
    hpowBase.trans (by simpa [bsvwDegree] using hpowExponent)
  have hCa : 1 ≤ C * a := by
    have hpos : 0 < C * a := Nat.mul_pos (by omega) (by omega)
    omega
  calc
    2 ^ a ≤ bsvwDegree a := hdegree
    _ = 1 * bsvwDegree a := by simp
    _ ≤ (C * a) * bsvwDegree a := Nat.mul_le_mul_right _ hCa
    _ = bsvwFieldTarget C a := by simp [bsvwFieldTarget]

/-- For `a ≥ 2`, the extension degree `bsvwFieldExponent C a` is at least `a`. -/
theorem bsvwFieldExponent_ge {C a : ℕ} (hC : 6 ≤ C) (ha : 2 ≤ a) :
    a ≤ bsvwFieldExponent C a := by
  have hmono := Nat.clog_mono_right 2 (two_pow_le_bsvwFieldTarget hC ha)
  simpa [bsvwFieldExponent] using hmono

theorem expLE_card_pos (a d : ℕ) : 0 < Fintype.card (ExpLE a d) := by
  rw [card_expLE]
  exact Nat.choose_pos (by omega)

/-- For `a ≥ 2`, the message length `bsvwMessageBits C a` is at least `a`. -/
theorem bsvwMessageBits_ge {C a : ℕ} (hC : 6 ≤ C) (ha : 2 ≤ a) :
    a ≤ bsvwMessageBits C a := by
  have hr := bsvwFieldExponent_ge hC ha
  have hcoeff : 1 ≤ Fintype.card (ExpLE a (bsvwDegree a)) :=
    expLE_card_pos a (bsvwDegree a)
  calc
    a ≤ bsvwFieldExponent C a := hr
    _ = 1 * bsvwFieldExponent C a := by simp
    _ ≤ Fintype.card (ExpLE a (bsvwDegree a)) * bsvwFieldExponent C a :=
      Nat.mul_le_mul_right _ hcoeff
    _ = bsvwMessageBits C a := rfl

/-- The message length `bsvwMessageBits C a` tends to infinity with `a`. -/
theorem tendsto_bsvwMessageBits (C : ℕ) (hC : 6 ≤ C) :
    Filter.Tendsto (bsvwMessageBits C) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [Filter.eventually_ge_atTop (max 2 B)] with a ha
  exact (le_max_right 2 B).trans (ha.trans
    (bsvwMessageBits_ge hC ((le_max_left 2 B).trans ha)))

/-- The set of message lengths `bsvwMessageBits C a` is infinite. -/
theorem bsvwMessageBits_range_infinite (C : ℕ) (hC : 6 ≤ C) :
    (Set.range (bsvwMessageBits C)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  exact Filter.not_bddAbove_of_tendsto_atTop (tendsto_bsvwMessageBits C hC)

/-! ## Lower bound on the number of coefficients -/

/-- `d^a ≤ a^a · binom(a+d, a)`. This replaces the printed estimate `binom(a+d, a) ≥ d^a`, which
is false: the coefficient count loses a factor `a^a` (`PCP/BSVW03/ERRATA.md` E48). -/
theorem degree_pow_le_dimension_pow_mul_expLE_card (a d : ℕ) :
    d ^ a ≤ a ^ a * Fintype.card (ExpLE a d) := by
  have hdesc : (d + 1) ^ a ≤ Nat.factorial a * (a + d).choose a := by
    have h := Nat.pow_sub_le_descFactorial (a + d) a
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    have hsub : a + d + 1 - a = d + 1 := by omega
    rwa [hsub] at h
  have hd : d ^ a ≤ (d + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have hfactorial : Nat.factorial a * (a + d).choose a ≤
      a ^ a * (a + d).choose a :=
    Nat.mul_le_mul_right _ (Nat.factorial_le_pow a)
  have hcard : Fintype.card (ExpLE a d) = (a + d).choose a := by
    rw [card_expLE]
    simpa using (Nat.choose_symm (n := a + d) (k := a) (by omega))
  rw [hcard]
  exact hd.trans (hdesc.trans hfactorial)

/-- The case `d = bsvwDegree a` of `degree_pow_le_dimension_pow_mul_expLE_card`. -/
theorem bsvwDegree_pow_le_dimension_pow_mul_expLE_card (a : ℕ) :
    bsvwDegree a ^ a ≤
      a ^ a * Fintype.card (ExpLE a (bsvwDegree a)) :=
  degree_pow_le_dimension_pow_mul_expLE_card a (bsvwDegree a)

/-! ## Cancellation, and the size of the small-bias seed -/

/-- For `a ≥ 1`, the number of monomials of degree at most `a^(2a)` in `a` variables is at least
`a^((2a-1)a)`: the degree absorbs the factorial loss. -/
theorem bsvw_expLE_grid_lower {a : ℕ} (ha : 1 ≤ a) :
    a ^ ((2 * a - 1) * a) ≤ Fintype.card (ExpLE a (bsvwDegree a)) := by
  have hbase := bsvwDegree_pow_le_dimension_pow_mul_expLE_card a
  have hexp : a + (2 * a - 1) * a = 2 * a * a := by
    calc
      a + (2 * a - 1) * a = (2 * a - 1 + 1) * a := by ring
      _ = 2 * a * a := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * a)]
  have hleft :
      a ^ a * a ^ ((2 * a - 1) * a) = bsvwDegree a ^ a := by
    rw [← pow_add, hexp, bsvwDegree, pow_mul]
  have hmul :
      a ^ a * a ^ ((2 * a - 1) * a) ≤
        a ^ a * Fintype.card (ExpLE a (bsvwDegree a)) := by
    rw [hleft]
    exact hbase
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) _)

/-- If `q ≤ 2 C a d` with `d = bsvwDegree a` and `a ≥ 2`, then
`q^(a-1) ≤ binom(a+d, a) · (2C)^(a-1)`: after cancelling against the coefficient count, the field
size contributes only a factor `(2C)^(a-1)`. -/
theorem bsvw_field_pow_pred_le_coeff_mul_const_pow
    {C a q : ℕ} (ha : 2 ≤ a)
    (hq : q ≤ 2 * C * a * bsvwDegree a) :
    q ^ (a - 1) ≤
      Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ (a - 1) := by
  have haone : 1 ≤ a := by omega
  have hexp :
      (a - 1) + (2 * a) * (a - 1) + 1 = (2 * a - 1) * a := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one haone))
    simp only [Nat.succ_sub_one]
    have hsub : 2 * (b + 1) - 1 = 2 * b + 1 := by omega
    rw [hsub]
    ring_nf
    simp only [Nat.succ_eq_add_one]
    ac_rfl
  have hexpLe :
      (a - 1) + (2 * a) * (a - 1) ≤ (2 * a - 1) * a := by omega
  have hcore :
      a ^ (a - 1) * bsvwDegree a ^ (a - 1) ≤
        Fintype.card (ExpLE a (bsvwDegree a)) := by
    calc
      a ^ (a - 1) * bsvwDegree a ^ (a - 1) =
          a ^ ((a - 1) + (2 * a) * (a - 1)) := by
        rw [bsvwDegree, ← pow_mul, ← pow_add]
      _ ≤ a ^ ((2 * a - 1) * a) :=
        pow_le_pow_right₀ haone hexpLe
      _ ≤ Fintype.card (ExpLE a (bsvwDegree a)) :=
        bsvw_expLE_grid_lower haone
  calc
    q ^ (a - 1) ≤ (2 * C * a * bsvwDegree a) ^ (a - 1) :=
      Nat.pow_le_pow_left hq _
    _ = (2 * C) ^ (a - 1) *
        (a ^ (a - 1) * bsvwDegree a ^ (a - 1)) := by
      simp only [mul_pow]
      ring
    _ ≤ (2 * C) ^ (a - 1) * Fintype.card (ExpLE a (bsvwDegree a)) :=
      Nat.mul_le_mul_left _ hcore
    _ = Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ (a - 1) := by
      ring

/-- For every `alpha > 0`, eventually in `a`, the AGHP seed-count bound
`4 (N²/alpha + 1)² < 2^N` holds with `N = a · bsvwFieldExponent C a`. -/
theorem eventually_bsvw_aghpSeedFits
    (C : ℕ) (hC : 6 ≤ C) (alpha : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ a : ℕ in Filter.atTop,
      4 * (((((a * bsvwFieldExponent C a : ℕ) : ℝ) ^ 2 / alpha) + 1) ^ 2) <
        (2 : ℝ) ^ (a * bsvwFieldExponent C a) := by
  obtain ⟨N₀, hN₀⟩ := PCP.BGHSV04.exists_threshold_aghpSeedFits alpha halpha
  filter_upwards [Filter.eventually_ge_atTop (max 2 N₀)] with a ha
  have ha2 : 2 ≤ a := (le_max_left 2 N₀).trans ha
  have hN₀a : N₀ ≤ a := (le_max_right 2 N₀).trans ha
  have hr : a ≤ bsvwFieldExponent C a := bsvwFieldExponent_ge hC ha2
  have hrone : 1 ≤ bsvwFieldExponent C a := by omega
  apply hN₀
  calc
    N₀ ≤ a := hN₀a
    _ = a * 1 := by simp
    _ ≤ a * bsvwFieldExponent C a := Nat.mul_le_mul_left a hrone

/-! ## The field-size hypothesis of the tester -/

/-- If `2 ≤ a` and `C ≤ a`, the extension degree is at most `4 a²`. -/
theorem bsvwFieldExponent_le_four_mul_sq
    {C a : ℕ} (ha : 2 ≤ a) (hCa : C ≤ a) :
    bsvwFieldExponent C a ≤ 4 * a ^ 2 := by
  apply Nat.clog_le_of_le_pow
  have hnatpow (n : ℕ) : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
  have haPow : a ≤ 2 ^ a := hnatpow a
  have hCPow : C ≤ 2 ^ a := hCa.trans haPow
  have hdegree : a ^ (2 * a) ≤ (2 ^ a) ^ (2 * a) :=
    Nat.pow_le_pow_left haPow _
  have hexp : (a + a) + a * (2 * a) ≤ 4 * a ^ 2 := by
    nlinarith
  calc
    bsvwFieldTarget C a = C * a * a ^ (2 * a) := rfl
    _ ≤ (2 ^ a) * (2 ^ a) * (2 ^ a) ^ (2 * a) :=
      Nat.mul_le_mul (Nat.mul_le_mul hCPow haPow) hdegree
    _ = 2 ^ ((a + a) + a * (2 * a)) := by
      rw [← pow_add, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (4 * a ^ 2) := Nat.pow_le_pow_right (by omega) hexp

/-- Eventually in `a`, `2^100 · a · r ≤ |GF(2^r)|` with `r = bsvwFieldExponent C a`: the
large-field hypothesis of the augmented tester. -/
theorem eventually_bsvw_testerFieldLarge (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ a : ℕ in Filter.atTop,
      2 ^ 100 * a * bsvwFieldExponent C a ≤
        Nat.card (GaloisField 2 (bsvwFieldExponent C a)) := by
  filter_upwards [Filter.eventually_ge_atTop (max (2 ^ 102) C)] with a ha
  have haBig : 2 ^ 102 ≤ a := (le_max_left (2 ^ 102) C).trans ha
  have hCa : C ≤ a := (le_max_right (2 ^ 102) C).trans ha
  have ha2 : 2 ≤ a := by omega
  have haone : 1 ≤ a := by omega
  have hr := bsvwFieldExponent_le_four_mul_sq ha2 hCa
  have hconst : 2 ^ 100 * 4 ≤ a ^ 2 := by
    calc
      2 ^ 100 * 4 = 2 ^ 102 := by norm_num
      _ ≤ a := haBig
      _ ≤ a ^ 2 := by nlinarith
  have hfour : a ^ 4 ≤ bsvwDegree a := by
    simpa [bsvwDegree] using
      (pow_le_pow_right₀ haone (by omega : 4 ≤ 2 * a))
  have hcore : (2 ^ 100 * 4) * a ^ 2 ≤ bsvwDegree a := by
    calc
      (2 ^ 100 * 4) * a ^ 2 ≤ a ^ 2 * a ^ 2 :=
        Nat.mul_le_mul_right _ hconst
      _ = a ^ 4 := by ring
      _ ≤ bsvwDegree a := hfour
  calc
    2 ^ 100 * a * bsvwFieldExponent C a ≤
        2 ^ 100 * a * (4 * a ^ 2) := Nat.mul_le_mul_left _ hr
    _ = a * ((2 ^ 100 * 4) * a ^ 2) := by ring
    _ ≤ a * bsvwDegree a := Nat.mul_le_mul_left a hcore
    _ ≤ 6 * a * bsvwDegree a := by
      have hd : 0 < bsvwDegree a := pow_pos (by omega) _
      nlinarith
    _ ≤ Nat.card (GaloisField 2 (bsvwFieldExponent C a)) :=
      (bsvw_galoisField_card_window hC haone).1

/-- `eventually_bsvw_testerFieldLarge` stated with `PCP.BSVW03.fieldBitSize` over the reals. -/
theorem eventually_bsvw_tester_hFbig (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ a : ℕ in Filter.atTop,
      (2 : ℝ) ^ 100 *
          ((a : ℝ) * PCP.BSVW03.fieldBitSize
            (GaloisField 2 (bsvwFieldExponent C a))) ≤
        (Fintype.card (GaloisField 2 (bsvwFieldExponent C a)) : ℝ) := by
  filter_upwards [eventually_bsvw_testerFieldLarge C hC,
    Filter.eventually_ge_atTop 1] with a hlarge ha
  have hr : bsvwFieldExponent C a ≠ 0 :=
    bsvw_fieldExponent_ne_zero hC ha
  rw [← PCP.BGHSV04.fieldBitSize_eq_bsvw,
    PCP.BGHSV04.fieldBitSize_eq_finrank,
    GaloisField.finrank 2 hr]
  rw [Fintype.card_eq_nat_card]
  have hlarge' :
      2 ^ 100 * (a * bsvwFieldExponent C a) ≤
        Nat.card (GaloisField 2 (bsvwFieldExponent C a)) := by
    simpa [Nat.mul_assoc] using hlarge
  exact_mod_cast hlarge'

/-! ## Message scale -/

/-- For `a ≥ 2`, `a ≤ √(log₂ k)` with `k = bsvwMessageBits C a`, the relation between dimension and
message length used in Lemma 5.1. -/
theorem bsvw_index_le_sqrtLog_message
    {C a : ℕ} (hC : 6 ≤ C) (ha : 2 ≤ a) :
    (a : ℝ) ≤ PCP.BSVW03.sqrtLog (bsvwMessageBits C a) := by
  have haone : 1 ≤ a := by omega
  have hrone : 1 ≤ bsvwFieldExponent C a := by
    exact Nat.one_le_iff_ne_zero.mpr (bsvw_fieldExponent_ne_zero hC haone)
  have hexp : a ^ 2 ≤ (2 * a - 1) * a := by
    have hfactor : a ≤ 2 * a - 1 := by omega
    simpa [pow_two] using Nat.mul_le_mul_right a hfactor
  have hpow : 2 ^ (a ^ 2) ≤ bsvwMessageBits C a := by
    calc
      2 ^ (a ^ 2) ≤ a ^ (a ^ 2) := Nat.pow_le_pow_left ha _
      _ ≤ a ^ ((2 * a - 1) * a) := pow_le_pow_right₀ haone hexp
      _ ≤ Fintype.card (ExpLE a (bsvwDegree a)) := bsvw_expLE_grid_lower haone
      _ = Fintype.card (ExpLE a (bsvwDegree a)) * 1 := by simp
      _ ≤ Fintype.card (ExpLE a (bsvwDegree a)) * bsvwFieldExponent C a :=
        Nat.mul_le_mul_left _ hrone
      _ = bsvwMessageBits C a := rfl
  have hk2 : 2 ≤ bsvwMessageBits C a := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ bsvwMessageBits C a := hpow
  have hcast :
      ((2 ^ (a ^ 2) : ℕ) : ℝ) ≤ (bsvwMessageBits C a : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log
    (by positivity : (0 : ℝ) < (2 ^ (a ^ 2) : ℕ)) hcast
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale :
      (a : ℝ) ^ 2 ≤ PCP.logInputSize (bsvwMessageBits C a) := by
    unfold PCP.logInputSize
    rw [show (bsvwMessageBits C a).max 2 = bsvwMessageBits C a from
      Nat.max_eq_left hk2]
    push_cast at hlog
    apply (le_div_iff₀ hlog2).2
    simpa [pow_two] using hlog
  have hsqrt := Real.sqrt_le_sqrt hscale
  simpa [PCP.BSVW03.sqrtLog,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ a)] using hsqrt

/-! ## Block length and alphabet size -/

/-- An integer upper bound `4 (2^100 N² + 1)²`, `N = a · bsvwFieldExponent C a`, on the size of the
AGHP seed set at bias `2^-100 / N`. -/
def bsvwSeedBound (C a : ℕ) : ℕ :=
  4 * (2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1) ^ 2

/-- If `2^100 ≤ a` and `C ≤ a`, then `bsvwSeedBound C a + 2 ≤ a^27`. -/
theorem bsvwSeedBound_add_two_le_pow
    {C a : ℕ} (haBig : 2 ^ 100 ≤ a) (hCa : C ≤ a) :
    bsvwSeedBound C a + 2 ≤ a ^ 27 := by
  have ha2 : 2 ≤ a := by omega
  have haone : 1 ≤ a := by omega
  have hr := bsvwFieldExponent_le_four_mul_sq ha2 hCa
  have hfour : 4 ≤ a ^ 2 := by nlinarith
  have hN : a * bsvwFieldExponent C a ≤ a ^ 5 := by
    calc
      a * bsvwFieldExponent C a ≤ a * (4 * a ^ 2) :=
        Nat.mul_le_mul_left a hr
      _ = 4 * a ^ 3 := by ring
      _ ≤ a ^ 2 * a ^ 3 := Nat.mul_le_mul_right _ hfour
      _ = a ^ 5 := by ring
  have hNsq : (a * bsvwFieldExponent C a) ^ 2 ≤ a ^ 10 := by
    calc
      (a * bsvwFieldExponent C a) ^ 2 ≤ (a ^ 5) ^ 2 :=
        Nat.pow_le_pow_left hN _
      _ = a ^ 10 := by ring
  have honepow : 1 ≤ a ^ 11 := Nat.one_le_pow _ _ haone
  have hinner :
      2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1 ≤ a ^ 12 := by
    calc
      2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1 ≤
          a * a ^ 10 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul haBig hNsq) 1
      _ = a ^ 11 + 1 := by ring
      _ ≤ a ^ 11 + a ^ 11 := Nat.add_le_add_left honepow _
      _ = 2 * a ^ 11 := by ring
      _ ≤ a * a ^ 11 := Nat.mul_le_mul_right _ ha2
      _ = a ^ 12 := by ring
  have hinnerSq :
      (2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1) ^ 2 ≤ a ^ 24 := by
    calc
      (2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1) ^ 2 ≤
          (a ^ 12) ^ 2 := Nat.pow_le_pow_left hinner _
      _ = a ^ 24 := by ring
  have hseed : bsvwSeedBound C a ≤ a ^ 26 := by
    calc
      bsvwSeedBound C a =
          4 * (2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1) ^ 2 := rfl
      _ ≤ 4 * a ^ 24 := Nat.mul_le_mul_left 4 hinnerSq
      _ ≤ a ^ 2 * a ^ 24 := Nat.mul_le_mul_right _ hfour
      _ = a ^ 26 := by ring
  have htwo : 2 ≤ a ^ 26 := by
    calc
      2 ≤ a := ha2
      _ = a ^ 1 := by simp
      _ ≤ a ^ 26 := pow_le_pow_right₀ haone (by omega)
  calc
    bsvwSeedBound C a + 2 ≤ a ^ 26 + a ^ 26 := Nat.add_le_add hseed htwo
    _ = 2 * a ^ 26 := by ring
    _ ≤ a * a ^ 26 := Nat.mul_le_mul_right _ ha2
    _ = a ^ 27 := by ring

/-- Eventually in `a`, the seed and field overhead `(bsvwSeedBound C a + 2) (2C)^(a-1)` is at most
`2^((27 + 2C) a)`. -/
theorem eventually_bsvw_overhead_le_two_pow_linear (C : ℕ) :
    ∀ᶠ a : ℕ in Filter.atTop,
      (bsvwSeedBound C a + 2) * (2 * C) ^ (a - 1) ≤
        2 ^ ((27 + 2 * C) * a) := by
  filter_upwards [Filter.eventually_ge_atTop (max (2 ^ 100) C)] with a ha
  have haBig : 2 ^ 100 ≤ a := (le_max_left (2 ^ 100) C).trans ha
  have hCa : C ≤ a := (le_max_right (2 ^ 100) C).trans ha
  have hseed := bsvwSeedBound_add_two_le_pow haBig hCa
  have hnatpow (m : ℕ) : m ≤ 2 ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        have hone : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
  have hseedExp : bsvwSeedBound C a + 2 ≤ 2 ^ (27 * a) := by
    calc
      bsvwSeedBound C a + 2 ≤ a ^ 27 := hseed
      _ ≤ (2 ^ a) ^ 27 := Nat.pow_le_pow_left (hnatpow a) _
      _ = 2 ^ (27 * a) := by rw [← pow_mul]; congr 1; omega
  have hconst : 2 * C ≤ 2 ^ (2 * C) := hnatpow (2 * C)
  have hconstExp : (2 * C) ^ (a - 1) ≤ 2 ^ ((2 * C) * a) := by
    calc
      (2 * C) ^ (a - 1) ≤ (2 ^ (2 * C)) ^ (a - 1) :=
        Nat.pow_le_pow_left hconst _
      _ = 2 ^ ((2 * C) * (a - 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((2 * C) * a) :=
        Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ (Nat.sub_le a 1))
  calc
    (bsvwSeedBound C a + 2) * (2 * C) ^ (a - 1) ≤
        2 ^ (27 * a) * 2 ^ ((2 * C) * a) :=
      Nat.mul_le_mul hseedExp hconstExp
    _ = 2 ^ ((27 + 2 * C) * a) := by rw [← pow_add]; congr 1; ring

set_option maxRecDepth 2048 in
/-- A seed set `Y` whose size is below the real AGHP bound at bias `2^-100 / N`,
`N = a · bsvwFieldExponent C a`, has at most `bsvwSeedBound C a` elements. -/
theorem bsvw_sampler_card_le_seedBound
    {C a : ℕ} {Y : Type} [Fintype Y]
    (hN : 0 < a * bsvwFieldExponent C a)
    (hY :
      ((Fintype.card Y : ℕ) : ℝ) <
        4 * ((((a * bsvwFieldExponent C a : ℕ) : ℝ) /
          ((1 / (2 : ℝ) ^ 100) /
            ((a * bsvwFieldExponent C a : ℕ) : ℝ)) + 1) ^ 2)) :
    Fintype.card Y ≤ bsvwSeedBound C a := by
  have hNpos :
      (0 : ℝ) < ((a * bsvwFieldExponent C a : ℕ) : ℝ) := by
    exact_mod_cast hN
  have hformula (x p : ℝ) (hx : x ≠ 0) (hp : p ≠ 0) :
      x / ((1 / p) / x) = p * x ^ 2 := by
    field_simp
  rw [hformula _ _ hNpos.ne' (pow_ne_zero _ (by norm_num))] at hY
  have hcast (p k : ℕ) :
      ((4 * (p * k ^ 2 + 1) ^ 2 : ℕ) : ℝ) =
        4 * ((p : ℝ) * (k : ℝ) ^ 2 + 1) ^ 2 := by
    push_cast
    rfl
  have hcastPow : ((2 ^ 100 : ℕ) : ℝ) = (2 : ℝ) ^ 100 :=
    Nat.cast_pow 2 100
  have hcastSeed := hcast (2 ^ 100) (a * bsvwFieldExponent C a)
  rw [hcastPow] at hcastSeed
  have hY' : (Fintype.card Y : ℝ) < (bsvwSeedBound C a : ℝ) :=
    hY.trans_eq hcastSeed.symm
  exact (Nat.cast_lt.mp hY').le

/-- For `n ≥ 1` and a seed set with `|Y| ≤ bsvwSeedBound C (n+1)`, the augmented code over
`GF(2^r)` in dimension `n + 1` has at most `k · (bsvwSeedBound C (n+1) + 2) (2C)^n` coordinates,
where `k = bsvwMessageBits C (n+1)`. -/
theorem bsvw_augmentedCarrier_card_le_message_mul_overhead
    {C n : ℕ} (hC : 6 ≤ C) (hn : 1 ≤ n)
    {Y : Type} [Fintype Y]
    (pivot : Y → Fin (n + 1))
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1)) :
    Nat.card
        (BSVWAugmentedCarrier
          (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot) ≤
      bsvwMessageBits C (n + 1) *
        ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) := by
  let a := n + 1
  let r := bsvwFieldExponent C a
  let F := GaloisField 2 r
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have ha2 : 2 ≤ a := by simp [a, hn]
  have haone : 1 ≤ a := by omega
  have hr : r ≠ 0 := bsvw_fieldExponent_ne_zero hC haone
  have hrone : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
  have hq : Fintype.card F ≤ 2 * C * a * bsvwDegree a := by
    rw [Fintype.card_eq_nat_card]
    exact Nat.le_of_lt (bsvw_galoisField_card_window hC haone).2
  have hfield :
      Fintype.card F ^ n ≤
        Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ n := by
    have h := bsvw_field_pow_pred_le_coeff_mul_const_pow ha2 hq
    simpa [a] using h
  have hcoeff :
      Fintype.card (ExpLE a (bsvwDegree a)) ≤
        Fintype.card (ExpLE a (bsvwDegree a)) * r := by
    calc
      Fintype.card (ExpLE a (bsvwDegree a)) =
          Fintype.card (ExpLE a (bsvwDegree a)) * 1 := by simp
      _ ≤ Fintype.card (ExpLE a (bsvwDegree a)) * r :=
        Nat.mul_le_mul_left _ hrone
  have hcarrier := bsvwAugmentedCarrier_card_le (F := F) pivot
  change Nat.card (BSVWAugmentedCarrier F Y n pivot) ≤
    bsvwMessageBits C a *
      ((bsvwSeedBound C a + 2) * (2 * C) ^ n)
  rw [Nat.card_eq_fintype_card]
  calc
    Fintype.card (BSVWAugmentedCarrier F Y n pivot) ≤
        (Fintype.card Y + 2) * Fintype.card F ^ n := hcarrier
    _ ≤ (bsvwSeedBound C a + 2) *
        (Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ n) :=
      Nat.mul_le_mul (Nat.add_le_add_right (by simpa [a] using hY) 2) hfield
    _ = Fintype.card (ExpLE a (bsvwDegree a)) *
        ((bsvwSeedBound C a + 2) * (2 * C) ^ n) := by ring
    _ ≤ (Fintype.card (ExpLE a (bsvwDegree a)) * r) *
        ((bsvwSeedBound C a + 2) * (2 * C) ^ n) :=
      Nat.mul_le_mul_right _ hcoeff
    _ = bsvwMessageBits C a *
        ((bsvwSeedBound C a + 2) * (2 * C) ^ n) := rfl

/-- The block-length bound of Lemma 5.1: under the overhead bound `hoverhead`, the augmented code
has at most `k · 2^((27 + 2C) √(log₂ k))` coordinates, `k = bsvwMessageBits C (n+1)`. -/
theorem bsvw_augmentedCarrier_blockLength_le
    {C n : ℕ} (hC : 6 ≤ C) (hn : 1 ≤ n)
    {Y : Type} [Fintype Y]
    (pivot : Y → Fin (n + 1))
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1))
    (hoverhead :
      (bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n ≤
        2 ^ ((27 + 2 * C) * (n + 1))) :
    (Nat.card
        (BSVWAugmentedCarrier
          (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot) : ℝ) ≤
      (bsvwMessageBits C (n + 1) : ℝ) *
        Real.rpow 2
          (((27 + 2 * C : ℕ) : ℝ) *
            PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1))) := by
  have hfinite := bsvw_augmentedCarrier_card_le_message_mul_overhead
    hC hn pivot hY
  have hfiniteR :
      (Nat.card
          (BSVWAugmentedCarrier
            (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot) : ℝ) ≤
        (bsvwMessageBits C (n + 1) : ℝ) *
          ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n : ℕ) := by
    exact_mod_cast hfinite
  have hoverheadR :
      (((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n : ℕ) : ℝ) ≤
        ((2 ^ ((27 + 2 * C) * (n + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hoverhead
  have hindex := bsvw_index_le_sqrtLog_message hC (by omega : 2 ≤ n + 1)
  have hexponent :
      (((27 + 2 * C) * (n + 1) : ℕ) : ℝ) ≤
        ((27 + 2 * C : ℕ) : ℝ) *
          PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1)) := by
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    norm_num at hindex ⊢
    exact hindex
  have hpowR :
      ((2 ^ ((27 + 2 * C) * (n + 1)) : ℕ) : ℝ) ≤
        Real.rpow 2
          (((27 + 2 * C : ℕ) : ℝ) *
            PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1))) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
  calc
    (Nat.card
        (BSVWAugmentedCarrier
          (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot) : ℝ) ≤
        (bsvwMessageBits C (n + 1) : ℝ) *
          ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n : ℕ) := hfiniteR
    _ ≤ (bsvwMessageBits C (n + 1) : ℝ) *
        ((2 ^ ((27 + 2 * C) * (n + 1)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hoverheadR (by positivity)
    _ ≤ (bsvwMessageBits C (n + 1) : ℝ) *
        Real.rpow 2
          (((27 + 2 * C : ℕ) : ℝ) *
            PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1))) :=
      mul_le_mul_of_nonneg_left hpowR (by positivity)

/-- If `3 ≤ a` and `C ≤ a`, the symbol width `(bsvwDegree a + 1) · bsvwFieldExponent C a` in bits
is at most `a^(4a)`. -/
theorem bsvw_alphabetBits_le_pow
    {C a : ℕ} (ha : 3 ≤ a) (hCa : C ≤ a) :
    (bsvwDegree a + 1) * bsvwFieldExponent C a ≤ a ^ (4 * a) := by
  have ha2 : 2 ≤ a := by omega
  have haone : 1 ≤ a := by omega
  have hr := bsvwFieldExponent_le_four_mul_sq ha2 hCa
  have hdpos : 1 ≤ bsvwDegree a := Nat.one_le_pow _ _ haone
  have hdadd : bsvwDegree a + 1 ≤ 2 * bsvwDegree a := by omega
  have height : 8 ≤ a ^ 3 := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ a ^ 3 := Nat.pow_le_pow_left ha2 _
  have hpre :
      (bsvwDegree a + 1) * bsvwFieldExponent C a ≤ a ^ (2 * a + 5) := by
    calc
      (bsvwDegree a + 1) * bsvwFieldExponent C a ≤
          (2 * bsvwDegree a) * (4 * a ^ 2) := Nat.mul_le_mul hdadd hr
      _ = 8 * a ^ 2 * bsvwDegree a := by ring
      _ ≤ a ^ 3 * a ^ 2 * bsvwDegree a :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ height)
      _ = a ^ (2 * a + 5) := by
        rw [bsvwDegree, ← pow_add, ← pow_add]
        congr 1
        omega
  exact hpre.trans (pow_le_pow_right₀ haone (by omega))

/-- The alphabet bound of Lemma 5.1: if `3 ≤ a` and `C ≤ a`, the symbol width in bits is at most
`2^((4 / ln 2) s ln(s + 2))` with `s = √(log₂ k)`, `k = bsvwMessageBits C a`. -/
theorem bsvw_alphabetBits_le
    {C a : ℕ} (hC : 6 ≤ C) (ha : 3 ≤ a) (hCa : C ≤ a) :
    (((bsvwDegree a + 1) * bsvwFieldExponent C a : ℕ) : ℝ) ≤
      Real.rpow 2
        ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C a) *
          Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C a) + 2)) := by
  let s := PCP.BSVW03.sqrtLog (bsvwMessageBits C a)
  have hnat := bsvw_alphabetBits_le_pow ha hCa
  have hindex : (a : ℝ) ≤ s := by
    simpa [s] using bsvw_index_le_sqrtLog_message hC (by omega : 2 ≤ a)
  have hsnonneg : 0 ≤ s := PCP.BSVW03.sqrtLog_nonneg _
  have harg : (a : ℝ) ≤ s + 2 := hindex.trans (by linarith)
  have hloga : Real.log (a : ℝ) ≤ Real.log (s + 2) :=
    Real.log_le_log (by positivity) harg
  have hlognonneg : 0 ≤ Real.log (a : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have hproduct :
      (a : ℝ) * Real.log (a : ℝ) ≤ s * Real.log (s + 2) :=
    mul_le_mul hindex hloga hlognonneg hsnonneg
  have hcoeff : 0 ≤ 4 / Real.log 2 := by positivity
  have hexponent :
      (4 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ) ≤
        (4 / Real.log 2) * s * Real.log (s + 2) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hproduct hcoeff
  have hpowequal :
      ((a ^ (4 * a) : ℕ) : ℝ) =
        (2 : ℝ) ^
          ((4 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < a)]
    conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hlog2 : Real.log 2 ≠ 0 :=
      ne_of_gt (Real.log_pos (by norm_num))
    field_simp
    push_cast
    ring
  have hrpow := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) hexponent
  calc
    (((bsvwDegree a + 1) * bsvwFieldExponent C a : ℕ) : ℝ) ≤
        ((a ^ (4 * a) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^
        ((4 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ)) := hpowequal
    _ ≤ Real.rpow 2 ((4 / Real.log 2) * s * Real.log (s + 2)) := hrpow
    _ = Real.rpow 2
        ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C a) *
          Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C a) + 2)) := by rfl

/-- Eventually in `a`, the alphabet bound of `bsvw_alphabetBits_le` holds. -/
theorem eventually_bsvw_alphabetBits (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ a : ℕ in Filter.atTop,
      (((bsvwDegree a + 1) * bsvwFieldExponent C a : ℕ) : ℝ) ≤
        Real.rpow 2
          ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C a) *
            Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C a) + 2)) := by
  filter_upwards [Filter.eventually_ge_atTop (max 3 C)] with a ha
  exact bsvw_alphabetBits_le hC
    ((le_max_left 3 C).trans ha) ((le_max_right 3 C).trans ha)

/-! ## Choice of the line sampler -/

/--
For every `alpha > 0`, eventually in `n`, with `a = n + 1` and `F = GF(2^r)`,
`r = bsvwFieldExponent C a`, there is a nonempty seed set `Y` with nonzero directions
`direction : Y → F^a` and pivots where they are nonzero, forming an `alpha / (a r)`-biased family,
of size below the AGHP bound and at most `|F|^a`.
-/
theorem eventually_exists_bsvwCanonicalSampler
    (C : ℕ) (hC : 6 ≤ C) (alpha : ℝ) (halpha : 0 < alpha) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let a := n + 1
      let r := bsvwFieldExponent C a
      let F := GaloisField 2 r
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
          (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)),
        (∀ y : Y, direction y ≠ 0) ∧
        (∀ y : Y, direction y (pivot y) ≠ 0) ∧
        PCP.BGHSV04.finiteFieldSmallBias (F := F) direction
          (alpha / (((a * r : ℕ) : ℝ))) ∧
        ((Fintype.card Y : ℕ) : ℝ) <
          4 * (((((a * r : ℕ) : ℝ) /
            (alpha / (((a * r : ℕ) : ℝ)))) + 1) ^ 2) ∧
        ((Fintype.card Y : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) ^ a := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (eventually_bsvw_aghpSeedFits C hC alpha halpha)
  rw [Filter.eventually_atTop]
  refine ⟨max A 1, ?_⟩
  intro n hn
  let a := n + 1
  have hA_a : A ≤ a := (le_max_left A 1).trans (hn.trans (Nat.le_succ n))
  have hfits := hA a hA_a
  let r := bsvwFieldExponent C a
  let F := GaloisField 2 r
  have ha2 : 2 ≤ a := by
    dsimp [a]
    omega
  have hr : r ≠ 0 := bsvw_fieldExponent_ne_zero hC (by omega)
  letI : Fintype F := Fintype.ofFinite F
  letI : DecidableEq F := Classical.decEq F
  have hfinrank : Module.finrank (ZMod 2) F = r := by
    exact GaloisField.finrank 2 hr
  have hN : 0 < (n + 1) * Module.finrank (ZMod 2) F := by
    rw [hfinrank]
    exact Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hr)
  have hfits' :
      4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) ^ 2 /
        alpha) + 1) ^ 2 <
        (2 : ℝ) ^ ((n + 1) * Module.finrank (ZMod 2) F) := by
    simpa [a, hfinrank, r] using hfits
  obtain ⟨Y, instY, nonemptyY, direction, pivot, hnonzero, hpivot, hbias, hY⟩ :=
    PCP.BGHSV04.exists_generalDimension_canonicalLineSampler_of_aghpSeedFits
      (F := F) (n := n) halpha hN hfits'
  refine ⟨Y, instY, nonemptyY, direction, pivot, hnonzero, hpivot, ?_, ?_, ?_⟩
  · simpa [a, hfinrank, r] using hbias
  · simpa [a, hfinrank, r] using hY
  · have hcardF : Fintype.card F = 2 ^ r := by
      rw [Fintype.card_eq_nat_card, card_galoisField_two r hr]
    have hpow : (Fintype.card F : ℝ) ^ a =
        (2 : ℝ) ^ (a * r) := by
      rw [hcardF]
      push_cast
      rw [← pow_mul]
      ring_nf
    have hNpos : (0 : ℝ) < (((a * r : ℕ) : ℝ)) := by
      positivity
    have hdiv :
        (((a * r : ℕ) : ℝ) / (alpha / (((a * r : ℕ) : ℝ)))) =
          (((a * r : ℕ) : ℝ)) ^ 2 / alpha := by
      field_simp
    have hYfit : ((Fintype.card Y : ℕ) : ℝ) < (2 : ℝ) ^ (a * r) := by
      have hY' : ((Fintype.card Y : ℕ) : ℝ) <
          4 * (((((a * r : ℕ) : ℝ) /
            (alpha / (((a * r : ℕ) : ℝ)))) + 1) ^ 2) := by
        simpa [a, hfinrank, r] using hY
      exact hY'.trans (by
        rw [hdiv]
        simpa [a, hfinrank, r] using hfits')
    rw [hpow]
    exact hYfit.le

end
end
end PCP.GoldreichSudan
