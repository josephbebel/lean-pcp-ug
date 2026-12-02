import PCP.GoldreichSudan.BSVW.FamilyParameters
import PCP.BGHSV04.Claim85.SamplerNumerics
import PCP.BSVW03.LocallyTestableCodes

/-!
# BSVW block-length and alphabet bounds

The carrier count retains the sampler cardinality and the field bit length.
Under the stated sampler and field bounds, the block-length estimate follows
by cancelling the main field power against the coefficient count. The
alphabet estimate bounds the symbol width `(d + 1) * r`.
-/

namespace PCP.GoldreichSudan.BSVWBlockLength

open scoped Topology

noncomputable section

/-! ## AGHP seed overhead -/

/-- Integral majorant of the AGHP carrier at the tester bias `2^-100/(a*r)`. -/
def bsvwSeedBound (C a : ℕ) : ℕ :=
  4 * (2 ^ 100 * (a * bsvwFieldExponent C a) ^ 2 + 1) ^ 2

/-- The AGHP seed bound is polynomial in the construction index once the extension-degree
bound is substituted. -/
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

/-- After coefficient cancellation, the complete sampler-and-field overhead is eventually only
exponential in the construction index. -/
theorem eventually_bsvw_overhead_le_two_pow_linear (C : ℕ) :
    ∀ᶠ a : ℕ in Filter.atTop,
      (bsvwSeedBound C a + 2) * (2 * C) ^ (a - 1) ≤
        2 ^ ((27 + 2 * C) * a) := by
  filter_upwards [Filter.eventually_ge_atTop (max (2 ^ 100) C)] with a ha
  have haBig : 2 ^ 100 ≤ a := (le_max_left (2 ^ 100) C).trans ha
  have hCa : C ≤ a := (le_max_right (2 ^ 100) C).trans ha
  have hseed := bsvwSeedBound_add_two_le_pow haBig hCa
  have hnatpow (n : ℕ) : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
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

/-! ## Corrected finite block count -/

/-- Exact corrected coefficient/carrier route for the augmented BSVW block.  The field power is
cancelled against `card (ExpLE a d)` before the sampler overhead is estimated, and the message
factor remains in production order `card (ExpLE a d) * r`. -/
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

/-- Paper-form block endpoint once the eventual overhead estimate is available. -/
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

/-- Eventual block-length inequality for any varying sampler family satisfying the genuine AGHP
seed-cardinality estimate.  This is the asymptotic endpoint consumed by the BSVW family
construction. -/
theorem eventually_bsvw_augmentedCarrier_blockLength
    (C : ℕ) (hC : 6 ≤ C)
    (Y : ℕ → Type) (instY : ∀ n, Fintype (Y n))
    (pivot : ∀ n, Y n → Fin (n + 1))
    (hY : ∀ᶠ n : ℕ in Filter.atTop,
      Nat.card (Y n) ≤ bsvwSeedBound C (n + 1)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.card
          (BSVWAugmentedCarrier
            (GaloisField 2 (bsvwFieldExponent C (n + 1)))
            (Y n) n (pivot n)) : ℝ) ≤
        (bsvwMessageBits C (n + 1) : ℝ) *
          Real.rpow 2
            (((27 + 2 * C : ℕ) : ℝ) *
              PCP.BSVW03.sqrtLog (bsvwMessageBits C (n + 1))) := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp
    (eventually_bsvw_overhead_le_two_pow_linear C)
  filter_upwards [hY, Filter.eventually_ge_atTop (max 1 A)] with n hYn hn
  letI : Fintype (Y n) := instY n
  have hnone : 1 ≤ n := (le_max_left 1 A).trans hn
  have hAn : A ≤ n + 1 :=
    (le_max_right 1 A).trans (hn.trans (Nat.le_succ n))
  have hoverhead :
      (bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n ≤
        2 ^ ((27 + 2 * C) * (n + 1)) := by
    simpa using hA (n + 1) hAn
  have hYn' : Fintype.card (Y n) ≤ bsvwSeedBound C (n + 1) := by
    simpa [Nat.card_eq_fintype_card] using hYn
  exact bsvw_augmentedCarrier_blockLength_le hC hnone (pivot n) hYn' hoverhead

/-! ## Alphabet endpoint -/

/-- The concrete symbol width `(d+1)*r` is bounded by `a^(4a)` on the corrected schedule. -/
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

/-- Paper-form alphabet endpoint with the valid polylog exponent `c = 1`. -/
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

/-- Eventual alphabet inequality in exactly the BSVW03 Lemma 5.1 scale, with `c = 1`. -/
theorem eventually_bsvw_alphabetBits (C : ℕ) (hC : 6 ≤ C) :
    ∀ᶠ a : ℕ in Filter.atTop,
      (((bsvwDegree a + 1) * bsvwFieldExponent C a : ℕ) : ℝ) ≤
        Real.rpow 2
          ((4 / Real.log 2) * PCP.BSVW03.sqrtLog (bsvwMessageBits C a) *
            Real.log (PCP.BSVW03.sqrtLog (bsvwMessageBits C a) + 2)) := by
  filter_upwards [Filter.eventually_ge_atTop (max 3 C)] with a ha
  exact bsvw_alphabetBits_le hC
    ((le_max_left 3 C).trans ha) ((le_max_right 3 C).trans ha)

end

end PCP.GoldreichSudan.BSVWBlockLength
