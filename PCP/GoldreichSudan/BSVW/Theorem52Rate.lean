import PCP.GoldreichSudan.BSVW.LTCFamily
import PCP.GoldreichSudan.Theorem57.StageTwoRate
import PCP.GoldreichSudan.InnerVerifier.BalancedProp53
import PCP.GoldreichSudan.BSVW.Theorem52

/-!
# Block-length rate of the binary BSVW Theorem 5.2 family

This file proves the block-length bound `k · 2^(O(√(log k) · log log k))` of Theorem 5.2 of
Ben-Sasson, Sudan, Vadhan and Wigderson (BSVW) for the family `bsvwBinaryLTCFamily`. The
calculation keeps the field factor and the two sampler factors of the outer randomness apart.
The outer randomness has cardinality

```text
|Bool × (((F^(n+1)) × Y) × Y)| = 2 |F|^(n+1) |Y|^2.
```

The first step is this finite-product count. The second substitutes the selected field size and
the seed bound for the small-bias sampler of Alon, Goldreich, Håstad and Peralta (AGHP). Only
then is the Proposition 5.3 balanced block length

```text
k * (Nout * V.n) + |RandOut| * V.N
```

inserted, together with the polynomial resource bounds of the inner verifier. The file uses
only counting; no sampler probability or codeword argument appears.
-/

namespace PCP.GoldreichSudan
section

open PCP.BSVW03

noncomputable section

/-! ## Outer randomness cardinalities -/

/-- The augmented outer randomness has exactly `2 |F|^(n+1) |Y|^2` elements. -/
theorem bsvwAugmentedRand_card_exact
    {F Y : Type} [Fintype F] [Fintype Y] (n : ℕ) :
    Fintype.card (BSVWAugmentedRand F Y n) =
      2 * Fintype.card F ^ (n + 1) * Fintype.card Y ^ 2 := by
  simp [BSVWAugmentedRand, CanonicalLineLineRand]
  ring

/-- The `|F|^(n+1)` randomness factor has the same coefficient cancellation as the augmented
code carrier.  After cancelling `|F|^n`, only one field factor and the two sampler factors
remain outside the exact binary message length. -/
theorem bsvwAugmentedRand_card_le_message_mul_residual
    {C n : ℕ} (hC : 6 ≤ C) (hn : 1 ≤ n)
    {Y : Type} [Fintype Y]
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1)) :
    Fintype.card (BSVWAugmentedRand
        (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n) ≤
      bsvwMessageBits C (n + 1) *
        (2 * (2 * C) ^ n *
          Nat.card (GaloisField 2 (bsvwFieldExponent C (n + 1))) *
          bsvwSeedBound C (n + 1) ^ 2) := by
  let a := n + 1
  let r := bsvwFieldExponent C a
  let F := GaloisField 2 r
  letI : Fintype F := Fintype.ofFinite F
  have ha2 : 2 ≤ a := by omega
  have haone : 1 ≤ a := by omega
  have hrone : 1 ≤ r :=
    Nat.one_le_iff_ne_zero.mpr (bsvw_fieldExponent_ne_zero hC haone)
  have hfield : Fintype.card F ≤ 2 * C * a * bsvwDegree a := by
    rw [Fintype.card_eq_nat_card]
    exact Nat.le_of_lt (bsvw_galoisField_card_window hC haone).2
  have hpred : Fintype.card F ^ n ≤
      Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ n := by
    simpa [a] using bsvw_field_pow_pred_le_coeff_mul_const_pow ha2 hfield
  have hcoeff :
      Fintype.card (ExpLE a (bsvwDegree a)) ≤ bsvwMessageBits C a := by
    change Fintype.card (ExpLE a (bsvwDegree a)) ≤
      Fintype.card (ExpLE a (bsvwDegree a)) * r
    simpa using Nat.mul_le_mul_left
      (Fintype.card (ExpLE a (bsvwDegree a))) hrone
  have hqpow :
      Fintype.card F ^ (n + 1) ≤
        bsvwMessageBits C a * ((2 * C) ^ n * Fintype.card F) := by
    rw [pow_succ]
    calc
      Fintype.card F ^ n * Fintype.card F ≤
          (Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ n) *
            Fintype.card F := Nat.mul_le_mul_right _ hpred
      _ ≤ bsvwMessageBits C a * ((2 * C) ^ n * Fintype.card F) := by
        calc
          (Fintype.card (ExpLE a (bsvwDegree a)) * (2 * C) ^ n) *
              Fintype.card F =
              Fintype.card (ExpLE a (bsvwDegree a)) *
                ((2 * C) ^ n * Fintype.card F) := by ring
          _ ≤ bsvwMessageBits C a * ((2 * C) ^ n * Fintype.card F) :=
            Nat.mul_le_mul_right _ hcoeff
  rw [bsvwAugmentedRand_card_exact]
  have hYsq : Fintype.card Y ^ 2 ≤ bsvwSeedBound C a ^ 2 :=
    Nat.pow_le_pow_left hY 2
  calc
    2 * Fintype.card F ^ (n + 1) * Fintype.card Y ^ 2 ≤
        2 * (bsvwMessageBits C a *
          ((2 * C) ^ n * Fintype.card F)) * bsvwSeedBound C a ^ 2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hqpow) hYsq
    _ = bsvwMessageBits C a *
        (2 * (2 * C) ^ n * Nat.card F * bsvwSeedBound C a ^ 2) := by
      rw [Nat.card_eq_fintype_card]
      ring
    _ = bsvwMessageBits C (n + 1) *
        (2 * (2 * C) ^ n *
          Nat.card (GaloisField 2 (bsvwFieldExponent C (n + 1))) *
          bsvwSeedBound C (n + 1) ^ 2) := by rfl

/-- For the fixed `C=6` construction, the one field-cardinality factor left after coefficient
cancellation is at most `a^(5a)`. -/
theorem bsvw_galoisField_card_le_index_pow {a : ℕ} (ha : 2 ≤ a) :
    Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) ≤ a ^ (5 * a) := by
  have haone : 1 ≤ a := by omega
  have hq : Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) ≤
      12 * a * bsvwDegree a :=
    Nat.le_of_lt (bsvw_galoisField_card_window (by norm_num) haone).2
  have h12 : 12 ≤ a ^ 4 := by nlinarith [Nat.pow_le_pow_left ha 4]
  calc
    Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) ≤
        12 * a * bsvwDegree a := hq
    _ ≤ a ^ 4 * a * a ^ (2 * a) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul h12 le_rfl) le_rfl
    _ = a ^ (2 * a + 5) := by
      rw [show a ^ 4 * a = a ^ 5 by ring, ← pow_add]
      congr 1
      omega
    _ ≤ a ^ (5 * a) :=
      Nat.pow_le_pow_right haone (by omega)

/-- The residual field factor is at most `2^(O(√(log k) · log log k))`, the scale of
Theorem 5.2. -/
theorem bsvw_galoisField_card_le_tailRate {a k : ℕ} (ha : 2 ≤ a)
    (hindex : (a : ℝ) ≤ PCP.BSVW03.sqrtLog k) :
    (Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) : ℝ) ≤
      (2 : ℝ) ^ ((5 / Real.log 2) * PCP.BSVW03.sqrtLog k *
        Real.log (PCP.BSVW03.sqrtLog k + 2)) := by
  let s := PCP.BSVW03.sqrtLog k
  have hnat := bsvw_galoisField_card_le_index_pow ha
  have hsnonneg : 0 ≤ s := PCP.BSVW03.sqrtLog_nonneg _
  have harg : (a : ℝ) ≤ s + 2 := hindex.trans (by linarith)
  have hloga : Real.log (a : ℝ) ≤ Real.log (s + 2) :=
    Real.log_le_log (by positivity) harg
  have hlognonneg : 0 ≤ Real.log (a : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have hproduct :
      (a : ℝ) * Real.log (a : ℝ) ≤ s * Real.log (s + 2) :=
    mul_le_mul hindex hloga hlognonneg hsnonneg
  have hcoeff : 0 ≤ 5 / Real.log 2 := by positivity
  have hexponent :
      (5 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ) ≤
        (5 / Real.log 2) * s * Real.log (s + 2) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hproduct hcoeff
  have hpowequal :
      ((a ^ (5 * a) : ℕ) : ℝ) =
        (2 : ℝ) ^ ((5 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < a)]
    conv_rhs => rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hlog2 : Real.log 2 ≠ 0 :=
      ne_of_gt (Real.log_pos (by norm_num))
    field_simp
    push_cast
    ring
  calc
    (Nat.card (GaloisField 2 (bsvwFieldExponent 6 a)) : ℝ) ≤
        ((a ^ (5 * a) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((5 / Real.log 2) * (a : ℝ) * Real.log (a : ℝ)) :=
      hpowequal
    _ ≤ (2 : ℝ) ^ ((5 / Real.log 2) * s * Real.log (s + 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent
    _ = (2 : ℝ) ^ ((5 / Real.log 2) * PCP.BSVW03.sqrtLog k *
        Real.log (PCP.BSVW03.sqrtLog k + 2)) := by rfl

set_option maxHeartbeats 2000000 in
/-- After coefficient cancellation, the augmented outer randomness of the selected construction
is on the subpolynomial scale of Theorem 5.2. Both sampler coordinates are kept with
multiplicity. -/
theorem bsvwSelected_augmentedRand_card_le_tailRate
    (h6 : 6 ≤ (6 : ℕ)) {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 h6)) :
    (Fintype.card (BSVWAugmentedRand
      (bsvwSelectedConstruction 6 h6 k).ExtField
      (bsvwSelectedConstruction 6 h6 k).Y
      (bsvwSelectedIndex 6 h6 k)) : ℝ) ≤
    (k : ℝ) * (2 : ℝ) ^
      ((79 + 5 / Real.log 2) * PCP.BSVW03.sqrtLog k *
        Real.log (PCP.BSVW03.sqrtLog k + 2)) := by
  let n := bsvwSelectedIndex 6 h6 k
  let a := n + 1
  let D := bsvwSelectedConstruction 6 h6 k
  let q := Nat.card (GaloisField 2 (bsvwFieldExponent 6 a))
  let seed := bsvwSeedBound 6 a
  let s := PCP.BSVW03.sqrtLog k
  let L := Real.log (s + 2)
  have hthreshold : bsvwConstructionThreshold 6 h6 ≤ n := by
    exact Nat.le_add_right _ _
  have hn : 1 ≤ n :=
    (bsvwConstructionThreshold_one_le 6 h6).trans hthreshold
  have ha : 2 ≤ a := by omega
  have heq := bsvwTailIndex_spec h6 hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 a = k at heq
  have hindex : (a : ℝ) ≤ s := by
    simpa [s, heq] using bsvw_index_le_sqrtLog_message h6 ha
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hs2 : (2 : ℝ) ≤ s := haR.trans hindex
  have hLone : 1 ≤ L := by
    have hfour : (4 : ℝ) ≤ s + 2 := by linarith
    have hlogfour : (1 : ℝ) ≤ Real.log 4 := by
      have htwo := Real.log_two_gt_d9
      have he : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [he]
      norm_num at htwo ⊢
      linarith
    exact hlogfour.trans (Real.log_le_log (by norm_num) hfour)
  have hH := bsvwConstructionThreshold_overhead h6 hthreshold
  have hfactorNat :
      2 * 12 ^ n * q * seed ^ 2 ≤ q * 2 ^ (79 * a) := by
    let H := (seed + 2) * 12 ^ n
    have hpowOne : 1 ≤ 12 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have hseedH : seed ≤ H := by
      calc
        seed ≤ seed + 2 := by omega
        _ = (seed + 2) * 1 := by simp
        _ ≤ (seed + 2) * 12 ^ n := Nat.mul_le_mul_left _ hpowOne
    have hseedPowH : 12 ^ n * seed ≤ H := by
      calc
        12 ^ n * seed ≤ 12 ^ n * (seed + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = H := by dsimp [H]; ring
    have hH' : H ≤ 2 ^ (39 * a) := by
      simpa [H, seed, a] using hH
    have hcore : 2 * (12 ^ n * seed) * seed ≤ 2 ^ (79 * a) := by
      calc
        2 * (12 ^ n * seed) * seed ≤ 2 * H * H :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hseedPowH) hseedH
        _ ≤ 2 * 2 ^ (39 * a) * 2 ^ (39 * a) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hH') hH'
        _ = 2 ^ (78 * a + 1) := by
          conv_rhs =>
            rw [show 78 * a + 1 = 1 + 39 * a + 39 * a by ring]
            rw [pow_add, pow_add]
          norm_num
        _ ≤ 2 ^ (79 * a) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
    change 2 * 12 ^ n * q * seed ^ 2 ≤ q * 2 ^ (79 * a)
    calc
      2 * 12 ^ n * q * seed ^ 2 =
          q * (2 * (12 ^ n * seed) * seed) := by ring
      _ ≤ q * 2 ^ (79 * a) := Nat.mul_le_mul_left q hcore
  have hfactor :
      ((2 * 12 ^ n * q * seed ^ 2 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L) := by
    have hq := bsvw_galoisField_card_le_tailRate ha hindex
    have hpow79 :
        ((2 ^ (79 * a) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (79 * s * L) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      calc
        79 * (a : ℝ) ≤ 79 * s :=
          mul_le_mul_of_nonneg_left hindex (by norm_num)
        _ = (79 * s) * 1 := by ring
        _ ≤ (79 * s) * L :=
          mul_le_mul_of_nonneg_left hLone
            (mul_nonneg (by norm_num) (by linarith))
    have hcast :
        ((2 * 12 ^ n * q * seed ^ 2 : ℕ) : ℝ) ≤
          (q : ℝ) * ((2 ^ (79 * a) : ℕ) : ℝ) := by
      have hfactorNatR :
          ((2 * 12 ^ n * q * seed ^ 2 : ℕ) : ℝ) ≤
            ((q * 2 ^ (79 * a) : ℕ) : ℝ) :=
        (@Nat.cast_le ℝ _ _ _ _ _).2 hfactorNat
      simpa only [Nat.cast_mul] using hfactorNatR
    calc
      ((2 * 12 ^ n * q * seed ^ 2 : ℕ) : ℝ) ≤
          (q : ℝ) * ((2 ^ (79 * a) : ℕ) : ℝ) := hcast
      _ ≤ (2 : ℝ) ^ ((5 / Real.log 2) * s * L) *
          (2 : ℝ) ^ (79 * s * L) :=
        mul_le_mul hq hpow79 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((5 / Real.log 2) * s * L) + (79 * s * L)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L) := by
        congr 1
        ring
  have hcancel :=
    bsvwAugmentedRand_card_le_message_mul_residual h6 hn D.seed_card_le
  have hcancelR :
      (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n) : ℝ) ≤
        (bsvwMessageBits 6 a : ℝ) *
          (2 * 12 ^ n * q * seed ^ 2 : ℕ) := by
    have hcancelCast :
        (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n) : ℝ) ≤
          ((bsvwMessageBits 6 a *
            (2 * 12 ^ n * q * seed ^ 2) : ℕ) : ℝ) :=
      (@Nat.cast_le ℝ _ _ _ _ _).2 hcancel
    simpa only [Nat.cast_mul] using hcancelCast
  change (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n) : ℝ) ≤
    (k : ℝ) * (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L)
  have heqR : (bsvwMessageBits 6 a : ℝ) = (k : ℝ) := by
    exact_mod_cast heq
  have hscaled :
      (bsvwMessageBits 6 a : ℝ) *
          (2 * 12 ^ n * q * seed ^ 2 : ℕ) ≤
        (bsvwMessageBits 6 a : ℝ) *
          (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L) :=
    mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)
  calc
    (Fintype.card (BSVWAugmentedRand D.ExtField D.Y n) : ℝ) ≤
        (bsvwMessageBits 6 a : ℝ) *
          (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L) :=
      hcancelR.trans hscaled
    _ = (k : ℝ) * (2 : ℝ) ^ ((79 + 5 / Real.log 2) * s * L) := by
      rw [heqR]

/-- Upper bound on the augmented outer randomness for the selected field `GF(2^r)` and a
sampler of size at most `bsvwSeedBound C (n + 1)`. -/
theorem bsvwAugmentedRand_card_le
    {C n : ℕ} (hC : 6 ≤ C)
    {Y : Type} [Fintype Y]
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1)) :
    Fintype.card (BSVWAugmentedRand
        (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n) ≤
      2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
        bsvwSeedBound C (n + 1) ^ 2 := by
  let a := n + 1
  let r := bsvwFieldExponent C a
  let F := GaloisField 2 r
  letI : Fintype F := Fintype.ofFinite F
  have ha : 1 ≤ a := by simp [a]
  have hfield : Fintype.card F ≤ 2 * C * a * bsvwDegree a := by
    rw [Fintype.card_eq_nat_card]
    exact Nat.le_of_lt (bsvw_galoisField_card_window hC ha).2
  rw [bsvwAugmentedRand_card_exact]
  have hpow : Fintype.card F ^ (n + 1) ≤
      (2 * C * a * bsvwDegree a) ^ (n + 1) := by
    exact Nat.pow_le_pow_left hfield _
  have hYsq : Fintype.card Y ^ 2 ≤ bsvwSeedBound C a ^ 2 :=
    Nat.pow_le_pow_left hY 2
  calc
    2 * Fintype.card F ^ (n + 1) * Fintype.card Y ^ 2 ≤
        2 * (2 * C * a * bsvwDegree a) ^ (n + 1) *
          bsvwSeedBound C a ^ 2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hpow) hYsq
    _ = 2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2 := by rfl

theorem bsvw_composedRandomnessCarrier_le_of_inner_polynomial
    {C n K A : ℕ} (hC : 6 ≤ C)
    {Y : Type} [Fintype Y]
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1))
    {δ γ : ℝ} {V : LinearInnerVerifier (ZMod 2) 2 K 25 1 δ γ}
    (hVRand : Fintype.card V.Rand ≤ K ^ A) :
    Fintype.card (BSVWAugmentedRand
        (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n) *
        Fintype.card V.Rand ≤
      2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
        bsvwSeedBound C (n + 1) ^ 2 * K ^ A := by
  have houter := bsvwAugmentedRand_card_le hC hY
  calc
    Fintype.card (BSVWAugmentedRand
          (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n) *
          Fintype.card V.Rand ≤
        (2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2) * K ^ A := by
      exact Nat.mul_le_mul houter hVRand
    _ = 2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2 * K ^ A := by ring

/-! ## Balanced carrier arithmetic -/

theorem bsvw_balancedCarrier_length_le_of_inner_polynomial
    {K A Nout RandOut : ℕ} {δ γ : ℝ}
    {V : LinearInnerVerifier (ZMod 2) 2 K 25 1 δ γ}
    (hVn : V.n ≤ K ^ A) (hVN : V.N ≤ K ^ A) :
    Prop53.balanceReplicas (Nout * V.n) (RandOut * V.N) * (Nout * V.n) +
        RandOut * V.N ≤ 2 * (Nout + RandOut) * K ^ A := by
  have hlength := Prop53.balancedLength_le_data_add_two_mul_proof
    (Nout * V.n) (RandOut * V.N)
  have hdata : Nout * V.n ≤ Nout * K ^ A :=
    Nat.mul_le_mul_left Nout hVn
  have hproof : RandOut * V.N ≤ RandOut * K ^ A :=
    Nat.mul_le_mul_left RandOut hVN
  calc
    Prop53.balanceReplicas (Nout * V.n) (RandOut * V.N) * (Nout * V.n) +
          RandOut * V.N ≤ Nout * V.n + 2 * (RandOut * V.N) := hlength
    _ ≤ 2 * (Nout * V.n) + 2 * (RandOut * V.N) := by omega
    _ ≤ 2 * (Nout * K ^ A) + 2 * (RandOut * K ^ A) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left 2 hdata)
        (Nat.mul_le_mul_left 2 hproof)
    _ = 2 * (Nout + RandOut) * K ^ A := by ring

theorem bsvw_balancedRandomnessCarrier_le_of_inner_polynomial
    {K A RandOut : ℕ} {δ γ : ℝ}
    {V : LinearInnerVerifier (ZMod 2) 2 K 25 1 δ γ}
    (hVRand : Fintype.card V.Rand ≤ K ^ A) :
    RandOut * Fintype.card V.Rand ≤ RandOut * K ^ A :=
  Nat.mul_le_mul_left RandOut hVRand

theorem bsvw_balancedCarrier_length_le
    {C n K A : ℕ} (hC : 6 ≤ C) (hn : 1 ≤ n)
    {Y : Type} [Fintype Y]
    (pivot : Y → Fin (n + 1))
    (hY : Fintype.card Y ≤ bsvwSeedBound C (n + 1))
    {δ γ : ℝ} {V : LinearInnerVerifier (ZMod 2) 2 K 25 1 δ γ}
    (hVn : V.n ≤ K ^ A) (hVN : V.N ≤ K ^ A) :
    let Nout := Nat.card (BSVWAugmentedCarrier
      (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot)
    let RandOut := Fintype.card (BSVWAugmentedRand
      (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n)
    Prop53.balanceReplicas (Nout * V.n) (RandOut * V.N) * (Nout * V.n) +
        RandOut * V.N ≤
      2 * (bsvwMessageBits C (n + 1) *
          ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
        2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2) * K ^ A := by
  dsimp only
  let Nout := Nat.card (BSVWAugmentedCarrier
    (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n pivot)
  let RandOut := Fintype.card (BSVWAugmentedRand
    (GaloisField 2 (bsvwFieldExponent C (n + 1))) Y n)
  have hbase := bsvw_balancedCarrier_length_le_of_inner_polynomial
    (Nout := Nout) (RandOut := RandOut) hVn hVN
  have hNout : Nout ≤ bsvwMessageBits C (n + 1) *
      ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) := by
    dsimp [Nout]
    exact bsvw_augmentedCarrier_card_le_message_mul_overhead
      hC hn pivot hY
  have hRandOut : RandOut ≤
      2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
        bsvwSeedBound C (n + 1) ^ 2 := by
    dsimp [RandOut]
    exact bsvwAugmentedRand_card_le hC hY
  have hsum : Nout + RandOut ≤
      bsvwMessageBits C (n + 1) *
          ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
        2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2 :=
    Nat.add_le_add hNout hRandOut
  calc
    Prop53.balanceReplicas (Nout * V.n) (RandOut * V.N) * (Nout * V.n) +
          RandOut * V.N ≤ 2 * (Nout + RandOut) * K ^ A := hbase
    _ ≤ 2 * (bsvwMessageBits C (n + 1) *
          ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
        2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
          bsvwSeedBound C (n + 1) ^ 2) * K ^ A := by
      calc
        2 * (Nout + RandOut) * K ^ A = (Nout + RandOut) * (2 * K ^ A) := by ring
        _ ≤ (bsvwMessageBits C (n + 1) *
            ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
          2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
            bsvwSeedBound C (n + 1) ^ 2) * (2 * K ^ A) :=
          Nat.mul_le_mul_right (2 * K ^ A) hsum
        _ = 2 * (bsvwMessageBits C (n + 1) *
            ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
          2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
            bsvwSeedBound C (n + 1) ^ 2) * K ^ A := by ring
        _ = 2 * (bsvwMessageBits C (n + 1) *
            ((bsvwSeedBound C (n + 1) + 2) * (2 * C) ^ n) +
          2 * (2 * C * (n + 1) * bsvwDegree (n + 1)) ^ (n + 1) *
            bsvwSeedBound C (n + 1) ^ 2) * K ^ A := by ring

set_option maxHeartbeats 2000000 in
/-- The balanced binary block length, after the two outer factors have been estimated and
before the polynomial Stage-2 symbol-width factor is absorbed into the final exponent. -/
theorem bsvwBinary_balancedLength_le_outerRate
    (h6 : 6 ≤ (6 : ℕ)) {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 h6)) :
    (bsvwBinaryBlockLength k : ℝ) ≤
      4 * (k : ℝ) * (2 : ℝ) ^
        ((79 + 5 / Real.log 2) * PCP.BSVW03.sqrtLog k *
          Real.log (PCP.BSVW03.sqrtLog k + 2)) *
        (bsvwBinaryAlphabetBits k : ℝ) ^ bsvwBinaryResourceExponent := by
  let ell := bsvwBinaryAlphabetBits k
  let Nout := bsvwBinaryOuterLength k
  let RandOut := Fintype.card (BSVWBinaryOuterRand k)
  let s := PCP.BSVW03.sqrtLog k
  let L := Real.log (s + 2)
  let B := 79 + 5 / Real.log 2
  have hspec := bsvwBinaryInnerVerifier_spec k
  have hbalanceNat := bsvw_balancedCarrier_length_le_of_inner_polynomial
    (K := ell) (A := bsvwBinaryResourceExponent)
    (Nout := Nout) (RandOut := RandOut) hspec.2.1 hspec.2.2.1
  change bsvwBinaryBlockLength k ≤
    2 * (Nout + RandOut) * ell ^ bsvwBinaryResourceExponent at hbalanceNat
  have hbalanceR :
      (bsvwBinaryBlockLength k : ℝ) ≤
        2 * ((Nout : ℝ) + RandOut) *
          (ell : ℝ) ^ bsvwBinaryResourceExponent := by
    have hcast :
        (bsvwBinaryBlockLength k : ℝ) ≤
          ((2 * (Nout + RandOut) * ell ^ bsvwBinaryResourceExponent : ℕ) : ℝ) :=
      (@Nat.cast_le ℝ _ _ _ _ _).2 hbalanceNat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow] using hcast
  have hNoutRaw := bsvwFamily_blockLength_le h6 hk
  have hNout :
      (Nout : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (B * s * L) := by
    have hOld :
        (Nout : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (39 * s) := by
      simpa [Nout, bsvwBinaryOuterLength, bsvwFamilyBlockLength, s] using hNoutRaw
    have ha : 2 ≤ bsvwSelectedIndex 6 h6 k + 1 := by
      have ht := bsvwConstructionThreshold_one_le 6 h6
      dsimp [bsvwSelectedIndex]
      omega
    have hIndex := bsvw_index_le_sqrtLog_message h6 ha
    have heq := bsvwTailIndex_spec h6 hk
    unfold bsvwTailMessage at heq
    change bsvwMessageBits 6 (bsvwSelectedIndex 6 h6 k + 1) = k at heq
    rw [heq] at hIndex
    have haR : (2 : ℝ) ≤ (bsvwSelectedIndex 6 h6 k + 1 : ℕ) := by
      exact_mod_cast ha
    have hIndex' : (2 : ℝ) ≤ s := haR.trans (by simpa [s] using hIndex)
    have hSnonneg : (0 : ℝ) ≤ s := le_trans (by norm_num) hIndex'
    have hLone : 1 ≤ L := by
      have hfour : (4 : ℝ) ≤ s + 2 := by linarith
      have hlogfour : (1 : ℝ) ≤ Real.log 4 := by
        have htwo := Real.log_two_gt_d9
        have he : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        rw [he]
        norm_num at htwo ⊢
        linarith
      exact hlogfour.trans (Real.log_le_log (by norm_num) hfour)
    have hB39 : (39 : ℝ) ≤ B := by
      dsimp [B]
      have : 0 ≤ 5 / Real.log 2 := by positivity
      linarith
    have hexp : (39 : ℝ) * s ≤ B * s * L := by
      calc
        (39 : ℝ) * s ≤ B * s :=
          mul_le_mul_of_nonneg_right hB39 hSnonneg
        _ = (B * s) * 1 := by ring
        _ ≤ (B * s) * L := mul_le_mul_of_nonneg_left hLone
          (mul_nonneg (by dsimp [B]; positivity) hSnonneg)
    exact hOld.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (Nat.cast_nonneg _))
  have hRand :
      (RandOut : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (B * s * L) := by
    simpa [RandOut, BSVWBinaryOuterRand, B, s, L] using
      bsvwSelected_augmentedRand_card_le_tailRate h6 hk
  calc
    (bsvwBinaryBlockLength k : ℝ) ≤
        2 * ((Nout : ℝ) + RandOut) *
          (ell : ℝ) ^ bsvwBinaryResourceExponent := hbalanceR
    _ ≤ 2 * ((k : ℝ) * (2 : ℝ) ^ (B * s * L) +
          (k : ℝ) * (2 : ℝ) ^ (B * s * L)) *
          (ell : ℝ) ^ bsvwBinaryResourceExponent := by
      gcongr
    _ = 4 * (k : ℝ) * (2 : ℝ) ^ (B * s * L) *
        (ell : ℝ) ^ bsvwBinaryResourceExponent := by ring
    _ = 4 * (k : ℝ) * (2 : ℝ) ^
        ((79 + 5 / Real.log 2) * PCP.BSVW03.sqrtLog k *
          Real.log (PCP.BSVW03.sqrtLog k + 2)) *
        (bsvwBinaryAlphabetBits k : ℝ) ^ bsvwBinaryResourceExponent := by rfl

set_option maxHeartbeats 2000000 in
/-- The block length of `bsvwBinaryLTCFamily` at an index `k` is at most
`k · 2^(C · s · log (s + 2))` with `s = sqrtLog k` and
`C = 80 + (5 + 4A) / log 2`, `A = bsvwBinaryResourceExponent`. -/
theorem bsvwBinary_blockLength_le_tailRate
    (h6 : 6 ≤ (6 : ℕ)) {k : ℕ}
    (hk : k ∈ Set.range (bsvwTailMessage 6 h6)) :
    (bsvwBinaryBlockLength k : ℝ) ≤
      (k : ℝ) * (2 : ℝ) ^
        ((80 + (5 + 4 * bsvwBinaryResourceExponent) / Real.log 2) *
          PCP.BSVW03.sqrtLog k *
          Real.log (PCP.BSVW03.sqrtLog k + 2)) := by
  let s := PCP.BSVW03.sqrtLog k
  let L := Real.log (s + 2)
  let A := bsvwBinaryResourceExponent
  let B := 79 + 5 / Real.log 2
  let E := 4 / Real.log 2
  let C := 80 + (5 + 4 * A) / Real.log 2
  have ha : 2 ≤ bsvwSelectedIndex 6 h6 k + 1 := by
    have ht := bsvwConstructionThreshold_one_le 6 h6
    dsimp [bsvwSelectedIndex]
    omega
  have hIndex := bsvw_index_le_sqrtLog_message h6 ha
  have heq := bsvwTailIndex_spec h6 hk
  unfold bsvwTailMessage at heq
  change bsvwMessageBits 6 (bsvwSelectedIndex 6 h6 k + 1) = k at heq
  rw [heq] at hIndex
  have haR : (2 : ℝ) ≤ (bsvwSelectedIndex 6 h6 k + 1 : ℕ) := by
    exact_mod_cast ha
  have hs2 : (2 : ℝ) ≤ s := haR.trans (by simpa [s] using hIndex)
  have hsnonneg : (0 : ℝ) ≤ s := le_trans (by norm_num) hs2
  have hLone : 1 ≤ L := by
    have hfour : (4 : ℝ) ≤ s + 2 := by linarith
    have hlogfour : (1 : ℝ) ≤ Real.log 4 := by
      have htwo := Real.log_two_gt_d9
      have he : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [he]
      norm_num at htwo ⊢
      linarith
    exact hlogfour.trans (Real.log_le_log (by norm_num) hfour)
  have hsLtwo : (2 : ℝ) ≤ s * L := by
    calc
      (2 : ℝ) = 2 * 1 := by ring
      _ ≤ s * L := mul_le_mul hs2 hLone (by norm_num) hsnonneg
  have houter := bsvwBinary_balancedLength_le_outerRate h6 hk
  have hEllRaw := bsvwFamily_alphabetBits_le h6 hk
  have hEll :
      (bsvwBinaryAlphabetBits k : ℝ) ≤ (2 : ℝ) ^ (E * s * L) := by
    simpa [bsvwBinaryAlphabetBits, bsvwFamilyAlphabetBits, E, s, L] using hEllRaw
  have hEllPow :
      (bsvwBinaryAlphabetBits k : ℝ) ^ A ≤
        (2 : ℝ) ^ ((A : ℝ) * E * s * L) := by
    calc
      (bsvwBinaryAlphabetBits k : ℝ) ^ A ≤
          ((2 : ℝ) ^ (E * s * L)) ^ A :=
        pow_le_pow_left₀ (by positivity) hEll A
      _ = (2 : ℝ) ^ ((A : ℝ) * E * s * L) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hpre :
      (bsvwBinaryBlockLength k : ℝ) ≤
        4 * (k : ℝ) * (2 : ℝ) ^ (B * s * L) *
          (2 : ℝ) ^ ((A : ℝ) * E * s * L) := by
    exact houter.trans (mul_le_mul_of_nonneg_left hEllPow (by positivity))
  have hCeq : C = B + (A : ℝ) * E + 1 := by
    dsimp [C, B, E]
    field_simp
    ring
  have hexp :
      2 + B * s * L + (A : ℝ) * E * s * L ≤ C * s * L := by
    rw [hCeq]
    nlinarith
  calc
    (bsvwBinaryBlockLength k : ℝ) ≤
        4 * (k : ℝ) * (2 : ℝ) ^ (B * s * L) *
          (2 : ℝ) ^ ((A : ℝ) * E * s * L) := hpre
    _ = (k : ℝ) * (2 : ℝ) ^
        (2 + B * s * L + (A : ℝ) * E * s * L) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      calc
        (2 : ℝ) ^ (2 : ℝ) * (k : ℝ) * (2 : ℝ) ^ (B * s * L) *
            (2 : ℝ) ^ ((A : ℝ) * E * s * L) =
            (k : ℝ) * (((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (B * s * L)) *
              (2 : ℝ) ^ ((A : ℝ) * E * s * L)) := by ring
        _ = (k : ℝ) * (2 : ℝ) ^
            (2 + B * s * L + (A : ℝ) * E * s * L) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (k : ℝ) * (2 : ℝ) ^ (C * s * L) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (Nat.cast_nonneg _)
    _ = (k : ℝ) * (2 : ℝ) ^
        ((80 + (5 + 4 * bsvwBinaryResourceExponent) / Real.log 2) *
          PCP.BSVW03.sqrtLog k *
          Real.log (PCP.BSVW03.sqrtLog k + 2)) := by rfl

/-- Theorem 5.2 of BSVW: there is a binary (one bit per symbol) locally testable code family
whose block length at index `k` is at most `k · 2^(C · s · (log (s + 2))^c)`,
`s = sqrtLog k`. The witness is `bsvwBinaryLTCFamily` with 25 queries and `c = 1`. -/
theorem bsvw_theorem5_2_exact :
    ∃ q : ℕ, ∃ Fam : PCP.BSVW03.LTCFamily (ZMod 2) q,
      (∀ k, Fam.alphabetBits k = 1) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ k ∈ Fam.Idx,
        (Fam.blockLength k : ℝ) ≤ (k : ℝ) *
          Real.rpow 2 (C * PCP.BSVW03.sqrtLog k *
            (Real.log (PCP.BSVW03.sqrtLog k + 2)) ^ c)) := by
  let h6 : 6 ≤ (6 : ℕ) := le_rfl
  let C : ℝ := 80 + (5 + 4 * bsvwBinaryResourceExponent) / Real.log 2
  refine ⟨25, bsvwBinaryLTCFamily, ?_, C, 1, ?_, by norm_num, ?_⟩
  · intro k
    rfl
  · dsimp [C]
    positivity
  · intro k hk
    change k ∈ Set.range (bsvwTailMessage 6 h6) at hk
    change (bsvwBinaryBlockLength k : ℝ) ≤
      (k : ℝ) * Real.rpow 2
        (C * PCP.BSVW03.sqrtLog k *
          (Real.log (PCP.BSVW03.sqrtLog k + 2)) ^ (1 : ℝ))
    rw [Real.rpow_one]
    dsimp [C]
    exact bsvwBinary_blockLength_le_tailRate h6 hk

/-- The statement of `PCP.BSVW03.theorem5_2` (Theorem 5.2 of BSVW): a binary locally testable
family mapping `k` bits to `k · 2^{Õ(√log k)}` bits. It is `bsvw_theorem5_2_exact` under the
name used by `PCP.BSVW03`. -/
theorem bsvw_theorem5_2_bridge :
    ∃ q : ℕ, ∃ Fam : PCP.BSVW03.LTCFamily (ZMod 2) q,
      (∀ k, Fam.alphabetBits k = 1) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ k ∈ Fam.Idx,
        (Fam.blockLength k : ℝ) ≤ (k : ℝ) *
          Real.rpow 2 (C * PCP.BSVW03.sqrtLog k *
            (Real.log (PCP.BSVW03.sqrtLog k + 2)) ^ c)) :=
  bsvw_theorem5_2_exact

/-!
The rate proof keeps the field factor and the sampler factors separate through coefficient
cancellation and combines them only in `bsvwBinary_balancedLength_le_outerRate`. The final
theorem then absorbs the Stage-2 factor `ell^A` and the balancing factor into one explicit
exponent.
-/

end

end
end PCP.GoldreichSudan
