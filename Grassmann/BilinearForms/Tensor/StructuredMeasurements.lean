import Mathlib.InformationTheory.Hamming
import Grassmann.BilinearForms.Tensor.VectorEndpoint

/-!
# Structured output measurements

This file formalizes the deterministic counting step of the structured list decoder.  Translation by
a vector on which a nonzero binary functional evaluates to one pairs its zero and one fibers.
Consequently exactly half of all output characters separate any fixed nonzero output
difference.  Removing at most one eighth of the characters still leaves at least three eighths
of all characters as good separators.  A sampling argument then produces `64 * (ell + 1)`
measurements forming a linear code of relative distance at least one quarter, and
nearest-codeword decoding turns accurate scalar answers into the vector output.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A vector on which the nonzero functional represented by `z` evaluates to one. -/
def outputCharacterToggleVector {ell : ℕ} (z : NonzeroVector ell) : Fin ell → F2 :=
  Pi.single (Classical.choose (exists_apply_eq_one_of_ne_zero z.2)) 1

@[simp] theorem dotProduct_outputCharacterToggleVector {ell : ℕ}
    (z : NonzeroVector ell) :
    dotProduct z.1 (outputCharacterToggleVector z) = 1 := by
  let i := Classical.choose (exists_apply_eq_one_of_ne_zero z.2)
  have hi : z.1 i = 1 := Classical.choose_spec (exists_apply_eq_one_of_ne_zero z.2)
  unfold outputCharacterToggleVector dotProduct
  change ∑ x, z.1 x * (Pi.single i (1 : F2) : Fin ell → F2) x = 1
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    simp [hji]
  · simp

/-- Translation by a separating character identifies the zero and one fibers of a nonzero
binary functional. -/
def outputCharacterZeroOneEquiv {ell : ℕ} (z : NonzeroVector ell) :
    {theta : Fin ell → F2 // dotProduct z.1 theta = 0} ≃
      {theta : Fin ell → F2 // dotProduct z.1 theta = 1} where
  toFun theta := ⟨theta.1 + outputCharacterToggleVector z, by
    rw [dotProduct_add, theta.2, dotProduct_outputCharacterToggleVector]
    exact zero_add 1⟩
  invFun theta := ⟨theta.1 + outputCharacterToggleVector z, by
    rw [dotProduct_add, theta.2, dotProduct_outputCharacterToggleVector]
    exact f2_add_self 1⟩
  left_inv theta := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, f2_add_self, add_zero]
  right_inv theta := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, f2_add_self, add_zero]

/-- Splitting according to the value of a binary functional partitions the whole character
space into its zero and one fibers. -/
def outputCharacterFiberSumEquiv {ell : ℕ} (z : Fin ell → F2) :
    (Fin ell → F2) ≃
      {theta : Fin ell → F2 // dotProduct z theta = 0} ⊕
        {theta : Fin ell → F2 // dotProduct z theta = 1} where
  toFun theta := if hzero : dotProduct z theta = 0 then
      Sum.inl ⟨theta, hzero⟩
    else
      Sum.inr ⟨theta, (f2_eq_zero_or_one (dotProduct z theta)).resolve_left hzero⟩
  invFun fiber := fiber.elim Subtype.val Subtype.val
  left_inv theta := by
    by_cases hzero : dotProduct z theta = 0
    · simp [hzero]
    · simp [hzero]
  right_inv fiber := by
    rcases fiber with theta | theta
    · simp [theta.2]
    · have hne : dotProduct z theta.1 ≠ 0 := by
        rw [theta.2]
        decide
      simp [hne]

/-- Exactly half of all binary output characters separate a fixed nonzero output difference. -/
theorem twice_card_outputCharacter_one_fiber {ell : ℕ} (z : NonzeroVector ell) :
    2 * Fintype.card {theta : Fin ell → F2 // dotProduct z.1 theta = 1} =
      Fintype.card (Fin ell → F2) := by
  have hzeroOne := Fintype.card_congr (outputCharacterZeroOneEquiv z)
  have hsplit := Fintype.card_congr (outputCharacterFiberSumEquiv z.1)
  rw [Fintype.card_sum] at hsplit
  omega

/-- The finite set of output characters that separate the nonzero difference `z`. -/
def outputCharacterSeparators {ell : ℕ} (z : NonzeroVector ell) :
    Finset (Fin ell → F2) :=
  Finset.univ.filter (fun theta ↦ dotProduct z.1 theta = 1)

/-- Finset form of the exact half-separation count. -/
theorem twice_card_outputCharacterSeparators {ell : ℕ} (z : NonzeroVector ell) :
    2 * (outputCharacterSeparators z).card = Fintype.card (Fin ell → F2) := by
  rw [outputCharacterSeparators, ← Fintype.card_subtype]
  exact twice_card_outputCharacter_one_fiber z

/-- If at most one eighth of all characters are bad, then at least three eighths of all characters
are good separators of every nonzero output difference `z`, stated over natural numbers as
`3 · 2^ell ≤ 8 · #{θ ∈ good | z · θ = 1}`. -/
theorem three_eighths_good_outputCharacterSeparators {ell : ℕ}
    (good : Finset (Fin ell → F2))
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2))
    (z : NonzeroVector ell) :
    3 * Fintype.card (Fin ell → F2) ≤
      8 * (good.filter (fun theta ↦ dotProduct z.1 theta = 1)).card := by
  let allSeparators := outputCharacterSeparators z
  let bad := (Finset.univ : Finset (Fin ell → F2)) \ good
  let goodSeparators := good.filter (fun theta ↦ dotProduct z.1 theta = 1)
  let badSeparators := bad.filter (fun theta ↦ dotProduct z.1 theta = 1)
  have hpartition : allSeparators = goodSeparators ∪ badSeparators := by
    ext theta
    by_cases hgood : theta ∈ good
    · simp [allSeparators, outputCharacterSeparators, goodSeparators,
        badSeparators, bad, hgood]
    · simp [allSeparators, outputCharacterSeparators, goodSeparators,
        badSeparators, bad, hgood]
  have hdisjoint : Disjoint goodSeparators badSeparators := by
    refine Finset.disjoint_left.mpr ?_
    intro theta hgood hbad'
    have hthetaGood : theta ∈ good := (Finset.mem_filter.mp hgood).1
    have hthetaBad : theta ∈ bad := (Finset.mem_filter.mp hbad').1
    exact (Finset.mem_sdiff.mp hthetaBad).2 hthetaGood
  have hcardPartition :
      allSeparators.card = goodSeparators.card + badSeparators.card := by
    rw [hpartition, Finset.card_union_of_disjoint hdisjoint]
  have hbadSeparators : badSeparators.card ≤ bad.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hhalf := twice_card_outputCharacterSeparators z
  change 2 * allSeparators.card = Fintype.card (Fin ell → F2) at hhalf
  rw [hcardPartition] at hhalf
  change 8 * bad.card ≤ Fintype.card (Fin ell → F2) at hbad
  change 3 * Fintype.card (Fin ell → F2) ≤ 8 * goodSeparators.card
  omega

/-- Exponential-moment weight for one sampled output character.  A character that
separates `z` receives weight `2/3`, and a nonseparator receives weight one. -/
def outputCharacterMeasurementWeight {ell : ℕ} (z : NonzeroVector ell)
    (theta : Fin ell → F2) : ℝ :=
  if dotProduct z.1 theta = 1 then 2 / 3 else 1

/-- Fixed-difference exponential-moment bound.

If at most one eighth of all characters are bad, then independent uniform samples from the
good subtype have multiplicative measurement weight at most `(7/8)^m` on average.  This is the
finite-product form of the concentration input used in the sampling argument. -/
theorem avg_outputCharacterMeasurementWeight_product_le {ell m : ℕ}
    (good : Finset (Fin ell → F2))
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2))
    (z : NonzeroVector ell) :
    Probability.avg (fun sample : Fin m → ↑good ↦
      ∏ j, outputCharacterMeasurementWeight z (sample j).1) ≤ (7 / 8 : ℝ) ^ m := by
  classical
  have hgoodNonempty : good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst good
    simp only [Finset.sdiff_empty, Finset.card_univ] at hbad
    have htotalPositive : 0 < Fintype.card (Fin ell → F2) := Fintype.card_pos
    omega
  let : Nonempty ↑good := by
    rcases hgoodNonempty with ⟨theta, htheta⟩
    exact ⟨⟨theta, htheta⟩⟩
  let separator := fun theta : Fin ell → F2 ↦ dotProduct z.1 theta = 1
  have hseparatorCount :
      3 * good.card ≤ 8 * (good.filter separator).card := by
    have hfull := three_eighths_good_outputCharacterSeparators good hbad z
    have hgoodCard : good.card ≤ Fintype.card (Fin ell → F2) := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ good)
    change 3 * Fintype.card (Fin ell → F2) ≤
      8 * (good.filter separator).card at hfull
    omega
  have hsubtypeSeparatorCard :
      ((Finset.univ : Finset ↑good).filter
        (fun theta ↦ separator theta.1)).card = (good.filter separator).card := by
    let e : {theta : ↑good // separator theta.1} ≃ ↑(good.filter separator) := {
      toFun := fun theta ↦
        ⟨theta.1.1, Finset.mem_filter.mpr ⟨theta.1.2, theta.2⟩⟩
      invFun := fun theta ↦
        ⟨⟨theta.1, (Finset.mem_filter.mp theta.2).1⟩,
          (Finset.mem_filter.mp theta.2).2⟩
      left_inv := by
        intro theta
        rfl
      right_inv := by
        intro theta
        rfl }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_coe] at hcard
    exact hcard
  have hgoodCardPositive : (0 : ℝ) < good.card := by
    exact_mod_cast Finset.card_pos.mpr hgoodNonempty
  have hseparatorDensity :
      (3 / 8 : ℝ) ≤ (good.filter separator).card / good.card := by
    rw [le_div_iff₀ hgoodCardPositive]
    have hseparatorCountReal :
        3 * (good.card : ℝ) ≤ 8 * ((good.filter separator).card : ℝ) := by
      exact_mod_cast hseparatorCount
    nlinarith
  have hcoordinateAverage :
      Probability.avg (fun theta : ↑good ↦
        outputCharacterMeasurementWeight z theta.1) ≤ 7 / 8 := by
    have hpoint : (fun theta : ↑good ↦
        outputCharacterMeasurementWeight z theta.1) =
        fun theta ↦ 1 - 1 / 3 * (if separator theta.1 then (1 : ℝ) else 0) := by
      funext theta
      by_cases hsep : separator theta.1
      · simp [outputCharacterMeasurementWeight, separator, hsep]
        norm_num
      · simp [outputCharacterMeasurementWeight, separator, hsep]
    rw [hpoint, Probability.avg_sub, Probability.avg_const, Probability.avg_mul_left,
      Probability.avg_dite_indicator, hsubtypeSeparatorCard, Fintype.card_coe]
    nlinarith
  have hcoordinateNonnegative :
      0 ≤ Probability.avg (fun theta : ↑good ↦
        outputCharacterMeasurementWeight z theta.1) := by
    apply Probability.avg_nonneg
    intro theta
    by_cases hsep : separator theta.1
    · simp [outputCharacterMeasurementWeight, separator, hsep]
      norm_num
    · simp [outputCharacterMeasurementWeight, separator, hsep]
  have hproductAverage :
      Probability.avg (fun sample : Fin m → ↑good ↦
        ∏ j, outputCharacterMeasurementWeight z (sample j).1) =
        (Probability.avg (fun theta : ↑good ↦
          outputCharacterMeasurementWeight z theta.1)) ^ m := by
    have hsum :
        (∑ sample : Fin m → ↑good,
          ∏ j, outputCharacterMeasurementWeight z (sample j).1) =
          ∏ _j : Fin m, ∑ theta : ↑good,
            outputCharacterMeasurementWeight z theta.1 := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have hcard : (Fintype.card (Fin m → ↑good) : ℝ) =
        (Fintype.card ↑good : ℝ) ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    unfold Probability.avg
    rw [hsum, hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
  rw [hproductAverage]
  gcongr

/-- Number of positions in a measurement sample that separate the output difference `z`. -/
def outputCharacterSeparatorCount {ell m : ℕ} (z : NonzeroVector ell)
    (sample : Fin m → (Fin ell → F2)) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter
    (fun j ↦ dotProduct z.1 (sample j) = 1)).card

/-- The multiplicative measurement weight is exactly `(2/3)` to the separator count. -/
theorem prod_outputCharacterMeasurementWeight_eq_pow_separatorCount
    {ell m : ℕ} (z : NonzeroVector ell) (sample : Fin m → (Fin ell → F2)) :
    (∏ j, outputCharacterMeasurementWeight z (sample j)) =
      (2 / 3 : ℝ) ^ outputCharacterSeparatorCount z sample := by
  classical
  unfold outputCharacterMeasurementWeight outputCharacterSeparatorCount
  rw [Finset.prod_ite]
  simp [div_pow]

/-- Fixed-difference Markov bound.

The fraction of good measurement samples containing fewer than `k` separators for `z` is at
most `(7/8)^m / (2/3)^k`.  This is the concentration estimate used in the final union bound
over all nonzero output differences. -/
theorem avg_indicator_outputCharacterSeparatorCount_lt_le {ell m : ℕ}
    (good : Finset (Fin ell → F2))
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2))
    (z : NonzeroVector ell) (k : ℕ) :
    Probability.avg (fun sample : Fin m → ↑good ↦
      if outputCharacterSeparatorCount z (fun j ↦ (sample j).1) < k then (1 : ℝ) else 0) ≤
        (7 / 8 : ℝ) ^ m / (2 / 3 : ℝ) ^ k := by
  classical
  have hgoodNonempty : good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst good
    simp only [Finset.sdiff_empty, Finset.card_univ] at hbad
    have htotalPositive : 0 < Fintype.card (Fin ell → F2) := Fintype.card_pos
    omega
  let : Nonempty ↑good := by
    rcases hgoodNonempty with ⟨theta, htheta⟩
    exact ⟨⟨theta, htheta⟩⟩
  let productWeight : (Fin m → ↑good) → ℝ := fun sample ↦
    ∏ j, outputCharacterMeasurementWeight z (sample j).1
  have hweightNonnegative : ∀ sample, 0 ≤ productWeight sample := by
    intro sample
    apply Finset.prod_nonneg
    intro j _
    by_cases hsep : dotProduct z.1 (sample j).1 = 1
    · simp [outputCharacterMeasurementWeight, hsep]
      norm_num
    · simp [outputCharacterMeasurementWeight, hsep]
  have hthresholdPositive : 0 < (2 / 3 : ℝ) ^ k := by
    positivity
  have hmarkov := Probability.avg_indicator_ge_le_div_avg
    productWeight hweightNonnegative ((2 / 3 : ℝ) ^ k) hthresholdPositive
  calc
    Probability.avg (fun sample : Fin m → ↑good ↦
        if outputCharacterSeparatorCount z (fun j ↦ (sample j).1) < k then
          (1 : ℝ)
        else 0) ≤
        Probability.avg (fun sample : Fin m → ↑good ↦
          if (2 / 3 : ℝ) ^ k ≤ productWeight sample then 1 else 0) := by
      apply Probability.avg_le_avg
      intro sample
      by_cases hfail : outputCharacterSeparatorCount z
          (fun j ↦ (sample j).1) < k
      · have hpower : (2 / 3 : ℝ) ^ k ≤
            (2 / 3 : ℝ) ^ outputCharacterSeparatorCount z
              (fun j ↦ (sample j).1) := by
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hfail)
        have hweight : productWeight sample =
            (2 / 3 : ℝ) ^ outputCharacterSeparatorCount z
              (fun j ↦ (sample j).1) := by
          exact prod_outputCharacterMeasurementWeight_eq_pow_separatorCount z
            (fun j ↦ (sample j).1)
        simp [hfail, hweight, hpower]
      · simp [hfail]
        split <;> norm_num
    _ ≤ Probability.avg productWeight / (2 / 3 : ℝ) ^ k := hmarkov
    _ ≤ (7 / 8 : ℝ) ^ m / (2 / 3 : ℝ) ^ k := by
      apply div_le_div_of_nonneg_right
      · exact avg_outputCharacterMeasurementWeight_product_le good hbad z
      · positivity

/-- Numerical fixed-difference failure bound.

Among sequences of `64 * (ell + 1)` good measurements, the fraction that separate a fixed
nonzero output difference in fewer than `16 * (ell + 1)` positions is at most
`(1/2)^(ell+1)`. -/
theorem avg_indicator_outputCharacterSeparatorCount_lt_quarter_le {ell : ℕ}
    (good : Finset (Fin ell → F2))
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2))
    (z : NonzeroVector ell) :
    Probability.avg (fun sample : Fin (64 * (ell + 1)) → ↑good ↦
      if outputCharacterSeparatorCount z (fun j ↦ (sample j).1) < 16 * (ell + 1) then
        (1 : ℝ)
      else 0) ≤ (1 / 2 : ℝ) ^ (ell + 1) := by
  have hmarkov := avg_indicator_outputCharacterSeparatorCount_lt_le
    (m := 64 * (ell + 1)) good hbad z (16 * (ell + 1))
  refine hmarkov.trans ?_
  have hbase : ((((7 / 8 : ℝ) ^ 4) / (2 / 3)) ^ 16) ≤ 1 / 2 := by
    norm_num
  calc
    (7 / 8 : ℝ) ^ (64 * (ell + 1)) / (2 / 3 : ℝ) ^ (16 * (ell + 1)) =
        (7 / 8 : ℝ) ^ (4 * (16 * (ell + 1))) /
          (2 / 3 : ℝ) ^ (16 * (ell + 1)) := by
      congr 2
      omega
    _ = ((7 / 8 : ℝ) ^ 4) ^ (16 * (ell + 1)) /
          (2 / 3 : ℝ) ^ (16 * (ell + 1)) := by
      rw [pow_mul]
    _ = (((7 / 8 : ℝ) ^ 4) / (2 / 3)) ^ (16 * (ell + 1)) := by
      exact (div_pow ((7 / 8 : ℝ) ^ 4) (2 / 3) (16 * (ell + 1))).symm
    _ = (((((7 / 8 : ℝ) ^ 4) / (2 / 3)) ^ 16) ^ (ell + 1)) := by
      rw [pow_mul]
    _ ≤ (1 / 2 : ℝ) ^ (ell + 1) := by
      gcongr

/-- **Finite structured measurement set.**

If at most one eighth of the output characters are bad, there is a sequence of exactly
`64 * (ell + 1)` good characters such that every nonzero output difference is separated in at
least `16 * (ell + 1)` positions.  Thus the resulting linear measurement code has relative
distance at least one quarter. -/
theorem exists_good_outputCharacterMeasurements {ell : ℕ}
    (good : Finset (Fin ell → F2))
    (hbad : 8 * ((Finset.univ : Finset (Fin ell → F2)) \ good).card ≤
      Fintype.card (Fin ell → F2)) :
    ∃ sample : Fin (64 * (ell + 1)) → (Fin ell → F2),
      (∀ j, sample j ∈ good) ∧
        ∀ z : NonzeroVector ell,
          16 * (ell + 1) ≤ outputCharacterSeparatorCount z sample := by
  classical
  have hgoodNonempty : good.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst good
    simp only [Finset.sdiff_empty, Finset.card_univ] at hbad
    have htotalPositive : 0 < Fintype.card (Fin ell → F2) := Fintype.card_pos
    omega
  let : Nonempty ↑good := by
    rcases hgoodNonempty with ⟨theta, htheta⟩
    exact ⟨⟨theta, htheta⟩⟩
  let failureIndicator := fun (z : NonzeroVector ell)
      (sample : Fin (64 * (ell + 1)) → ↑good) ↦
    if outputCharacterSeparatorCount z (fun j ↦ (sample j).1) < 16 * (ell + 1) then
      (1 : ℝ)
    else 0
  let totalFailure := fun sample : Fin (64 * (ell + 1)) → ↑good ↦
    ∑ z : NonzeroVector ell, failureIndicator z sample
  have havgTotalLe : Probability.avg totalFailure ≤
      (Fintype.card (NonzeroVector ell) : ℝ) * (1 / 2 : ℝ) ^ (ell + 1) := by
    calc
      Probability.avg totalFailure =
          ∑ z : NonzeroVector ell,
            Probability.avg (fun sample : Fin (64 * (ell + 1)) → ↑good ↦
              failureIndicator z sample) := by
        unfold totalFailure
        rw [Probability.avg_sum_comm]
      _ ≤ ∑ _z : NonzeroVector ell, (1 / 2 : ℝ) ^ (ell + 1) := by
        apply Finset.sum_le_sum
        intro z _
        exact avg_indicator_outputCharacterSeparatorCount_lt_quarter_le good hbad z
      _ = (Fintype.card (NonzeroVector ell) : ℝ) *
          (1 / 2 : ℝ) ^ (ell + 1) := by
        simp [nsmul_eq_mul]
  have hcardLt : Fintype.card (NonzeroVector ell) < 2 ^ ell := by
    have hproper := Fintype.card_subtype_lt
      (p := fun theta : Fin ell → F2 ↦ theta ≠ 0) (x := 0) (by simp)
    have htotal : Fintype.card (Fin ell → F2) = 2 ^ ell := by
      rw [Module.card_eq_pow_finrank (K := F2) (V := Fin ell → F2)]
      norm_num
    rw [htotal] at hproper
    exact hproper
  have hcardLtReal : (Fintype.card (NonzeroVector ell) : ℝ) < (2 : ℝ) ^ ell := by
    exact_mod_cast hcardLt
  have hpowerIdentity :
      (2 : ℝ) ^ ell * (1 / 2 : ℝ) ^ (ell + 1) = 1 / 2 := by
    rw [pow_succ]
    calc
      (2 : ℝ) ^ ell * ((1 / 2 : ℝ) ^ ell * (1 / 2)) =
          (((2 : ℝ) * (1 / 2)) ^ ell) * (1 / 2) := by
        rw [mul_pow]
        ring
      _ = 1 / 2 := by norm_num
  have htotalFailureBound :
      (Fintype.card (NonzeroVector ell) : ℝ) * (1 / 2 : ℝ) ^ (ell + 1) < 1 := by
    calc
      (Fintype.card (NonzeroVector ell) : ℝ) * (1 / 2 : ℝ) ^ (ell + 1) <
          (2 : ℝ) ^ ell * (1 / 2 : ℝ) ^ (ell + 1) := by
        exact mul_lt_mul_of_pos_right hcardLtReal (by positivity)
      _ = 1 / 2 := hpowerIdentity
      _ < 1 := by norm_num
  have havgTotalLt : Probability.avg totalFailure < 1 := havgTotalLe.trans_lt htotalFailureBound
  have hexists : ∃ sample : Fin (64 * (ell + 1)) → ↑good,
      totalFailure sample < 1 := by
    by_contra hnone
    push Not at hnone
    have hconstLe : Probability.avg (fun _sample : Fin (64 * (ell + 1)) → ↑good ↦ (1 : ℝ)) ≤
        Probability.avg totalFailure := by
      apply Probability.avg_le_avg
      exact hnone
    rw [Probability.avg_const] at hconstLe
    linarith
  rcases hexists with ⟨sample, hsampleFailure⟩
  refine ⟨fun j ↦ (sample j).1, fun j ↦ (sample j).2, ?_⟩
  intro z
  by_contra hseparation
  have hfail : outputCharacterSeparatorCount z (fun j ↦ (sample j).1) <
      16 * (ell + 1) := by
    omega
  have hterm : failureIndicator z sample = 1 := by
    simp [failureIndicator, hfail]
  have hsingle : failureIndicator z sample ≤ totalFailure sample := by
    unfold totalFailure
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun w ↦ failureIndicator w sample) (by
        intro w _
        unfold failureIndicator
        split <;> norm_num) (Finset.mem_univ z)
  rw [hterm] at hsingle
  linarith

/-- Linear measurement word associated to a sequence of output characters. -/
def outputMeasurementCode {ell m : ℕ} (measurements : Fin m → (Fin ell → F2))
    (y : Fin ell → F2) : Fin m → F2 :=
  fun j ↦ dotProduct (measurements j) y

/-- A separator lower bound is exactly a minimum-distance lower bound for the resulting
linear measurement code. -/
theorem outputMeasurementCode_minimumDistance {ell m d : ℕ}
    (measurements : Fin m → (Fin ell → F2))
    (hseparation : ∀ z : NonzeroVector ell,
      d ≤ outputCharacterSeparatorCount z measurements)
    (y y' : Fin ell → F2) (hne : y ≠ y') :
    d ≤ hammingDist (outputMeasurementCode measurements y)
      (outputMeasurementCode measurements y') := by
  have hsumNe : y + y' ≠ 0 := by
    intro hzero
    apply hne
    funext i
    have hi := congrFun hzero i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rcases f2_eq_zero_or_one (y i) with hy | hy <;>
      rcases f2_eq_zero_or_one (y' i) with hy' | hy' <;>
      simp [hy, hy'] at hi ⊢
  let z : NonzeroVector ell := ⟨y + y', hsumNe⟩
  apply (hseparation z).trans_eq
  unfold outputCharacterSeparatorCount hammingDist outputMeasurementCode
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dotProduct_comm (y + y') (measurements j), dotProduct_add]
  rcases f2_eq_zero_or_one (dotProduct (measurements j) y) with hy | hy <;>
    rcases f2_eq_zero_or_one (dotProduct (measurements j) y') with hy' | hy' <;>
    simp [hy, hy']

/-- Nearest-codeword decoding for the finite binary measurement code, with arbitrary
tie-breaking. -/
def nearestOutputMeasurementDecoder {ell m : ℕ}
    (measurements : Fin m → (Fin ell → F2)) (received : Fin m → F2) :
    Fin ell → F2 :=
  Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset (Fin ell → F2))
    (fun y ↦ hammingDist received (outputMeasurementCode measurements y))
    Finset.univ_nonempty)

/-- The nearest decoder is no farther from the received word than any specified codeword. -/
theorem nearestOutputMeasurementDecoder_distance_le {ell m : ℕ}
    (measurements : Fin m → (Fin ell → F2)) (received : Fin m → F2)
    (y : Fin ell → F2) :
    hammingDist received
        (outputMeasurementCode measurements
          (nearestOutputMeasurementDecoder measurements received)) ≤
      hammingDist received (outputMeasurementCode measurements y) := by
  exact (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset (Fin ell → F2))
    (fun y ↦ hammingDist received (outputMeasurementCode measurements y))
    Finset.univ_nonempty)).2 y (Finset.mem_univ y)

/-- A received word with fewer than half the minimum-distance number
of errors decodes to the original output. -/
theorem nearestOutputMeasurementDecoder_eq_of_two_mul_hammingDist_lt {ell m d : ℕ}
    (measurements : Fin m → (Fin ell → F2))
    (hseparation : ∀ z : NonzeroVector ell,
      d ≤ outputCharacterSeparatorCount z measurements)
    (received : Fin m → F2) (y : Fin ell → F2)
    (hclose : 2 * hammingDist received (outputMeasurementCode measurements y) < d) :
    nearestOutputMeasurementDecoder measurements received = y := by
  let decoded := nearestOutputMeasurementDecoder measurements received
  by_contra hdecoded
  have hminimum : d ≤ hammingDist
      (outputMeasurementCode measurements decoded)
      (outputMeasurementCode measurements y) :=
    outputMeasurementCode_minimumDistance measurements hseparation decoded y hdecoded
  have htriangle := hammingDist_triangle
    (outputMeasurementCode measurements decoded) received
    (outputMeasurementCode measurements y)
  rw [hammingDist_comm (outputMeasurementCode measurements decoded) received] at htriangle
  have hnearest : hammingDist received (outputMeasurementCode measurements decoded) ≤
      hammingDist received (outputMeasurementCode measurements y) :=
    nearestOutputMeasurementDecoder_distance_le measurements received y
  omega

/-- The binary answer of a multiplicative sign: `0` for the sign `1` and `1` otherwise. -/
def tensorSignBit (s : Sign) : F2 :=
  if s = 1 then 0 else 1

@[simp] theorem tensorSignBit_tensorF2Sign (b : F2) :
    tensorSignBit (tensorF2Sign b) = b := by
  rcases f2_eq_zero_or_one b with rfl | rfl
  · simp [tensorSignBit]
  · have hne : (-1 : Sign) ≠ 1 := by
      intro h
      have hcoe := congrArg Subtype.val h
      norm_num at hcoe
    rw [tensorF2Sign_one]
    unfold tensorSignBit
    rw [ite_eq_right hne]

@[simp] theorem tensorF2Sign_tensorSignBit (s : Sign) :
    tensorF2Sign (tensorSignBit s) = s := by
  rcases s.2 with hs | hs
  · have hne : s ≠ 1 := by
      intro h
      have hcoe := congrArg Subtype.val h
      norm_num [hs] at hcoe
    apply Subtype.ext
    simp [tensorSignBit, tensorF2Sign, hne, hs]
  · have heq : s = 1 := by
      apply Subtype.ext
      exact hs
    apply Subtype.ext
    simp [tensorSignBit, tensorF2Sign, heq]

/-- A binary answer disagrees with a bit exactly when its associated sign disagrees with the
corresponding multiplicative sign character. -/
theorem tensorSignBit_ne_iff (s : Sign) (b : F2) :
    tensorSignBit s ≠ b ↔ s ≠ tensorF2Sign b := by
  constructor
  · intro hbit hsign
    apply hbit
    rw [← tensorSignBit_tensorF2Sign b]
    exact congrArg tensorSignBit hsign
  · intro hsign hbit
    apply hsign
    rw [← hbit]
    exact (tensorF2Sign_tensorSignBit s).symm

/-- The binary received word formed from a finite family of scalar sign approximants. -/
def structuredReceivedWord {p r q m : ℕ}
    (h : Fin m → TensorSpace p r q → Sign) (T : TensorSpace p r q) : Fin m → F2 :=
  fun j ↦ tensorSignBit (h j T)

/-- The received-word error at one coordinate is exactly the scalar sign-approximation error. -/
theorem structuredReceivedWord_ne_outputMeasurementCode_iff {p r q ell m : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (measurements : Fin m → (Fin ell → F2))
    (h : Fin m → TensorSpace p r q → Sign)
    (T : TensorSpace p r q) (j : Fin m) :
    structuredReceivedWord h T j ≠ outputMeasurementCode measurements (F T) j ↔
      h j T ≠ tensorOutputCharacter F (measurements j) T := by
  unfold structuredReceivedWord outputMeasurementCode tensorOutputCharacter
  exact tensorSignBit_ne_iff _ _

/-- **Averaged received-word error.**

If every selected scalar sign approximates its corresponding output character with error at
most `delta`, then the expected number of erroneous coordinates in the resulting binary received
word is at most `m * delta`. -/
theorem avg_hammingDist_structuredReceivedWord_outputMeasurementCode_le
    {p r q ell m : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (measurements : Fin m → (Fin ell → F2))
    (h : Fin m → TensorSpace p r q → Sign) (delta : ℝ)
    (herror : ∀ j, Probability.avg (fun T : TensorSpace p r q ↦
      if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) ≤
        delta) :
    Probability.avg (fun T : TensorSpace p r q ↦
      (hammingDist (structuredReceivedWord h T)
        (outputMeasurementCode measurements (F T)) : ℝ)) ≤
      (m : ℝ) * delta := by
  have hpoint : ∀ T : TensorSpace p r q,
      (hammingDist (structuredReceivedWord h T)
          (outputMeasurementCode measurements (F T)) : ℝ) =
        ∑ j : Fin m,
          if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0 := by
    intro T
    calc
      (hammingDist (structuredReceivedWord h T)
          (outputMeasurementCode measurements (F T)) : ℝ) =
          ∑ j : Fin m,
            if structuredReceivedWord h T j ≠
                outputMeasurementCode measurements (F T) j then (1 : ℝ) else 0 := by
        unfold hammingDist
        exact (Finset.sum_boole (R := ℝ) (fun j : Fin m ↦
          structuredReceivedWord h T j ≠
            outputMeasurementCode measurements (F T) j) Finset.univ).symm
      _ = ∑ j : Fin m,
          if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [structuredReceivedWord_ne_outputMeasurementCode_iff]
  calc
    Probability.avg (fun T : TensorSpace p r q ↦
        (hammingDist (structuredReceivedWord h T)
          (outputMeasurementCode measurements (F T)) : ℝ)) =
        Probability.avg (fun T : TensorSpace p r q ↦
          ∑ j : Fin m,
            if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) :=
      Probability.avg_eq_of_const hpoint
    _ = ∑ j : Fin m, Probability.avg (fun T : TensorSpace p r q ↦
        if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) := by
      rw [Probability.avg_sum_comm]
    _ ≤ ∑ _j : Fin m, delta := by
      apply Finset.sum_le_sum
      intro j _
      exact herror j
    _ = (m : ℝ) * delta := by
      simp [nsmul_eq_mul]

/-- Decode the structured scalar answers by nearest-codeword decoding. -/
def structuredMeasurementDecoder {p r q ell m : ℕ}
    (measurements : Fin m → (Fin ell → F2))
    (h : Fin m → TensorSpace p r q → Sign) (T : TensorSpace p r q) : Fin ell → F2 :=
  nearestOutputMeasurementDecoder measurements (structuredReceivedWord h T)

/-- **Quantitative structured list decoding.**

For `64 * (ell + 1)` measurements separating every nonzero output difference in at least
`16 * (ell + 1)` positions (as supplied by `exists_good_outputCharacterMeasurements`), scalar
answers with individual error at most `delta` decode to the original vector output except on a
set of density at most `8 * delta`. -/
theorem avg_indicator_structuredMeasurementDecoder_ne_le {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (measurements : Fin (64 * (ell + 1)) → (Fin ell → F2))
    (hseparation : ∀ z : NonzeroVector ell,
      16 * (ell + 1) ≤ outputCharacterSeparatorCount z measurements)
    (h : Fin (64 * (ell + 1)) → TensorSpace p r q → Sign) (delta : ℝ)
    (herror : ∀ j, Probability.avg (fun T : TensorSpace p r q ↦
      if h j T ≠ tensorOutputCharacter F (measurements j) T then (1 : ℝ) else 0) ≤
        delta) :
    Probability.avg (fun T : TensorSpace p r q ↦
      if structuredMeasurementDecoder measurements h T ≠ F T then (1 : ℝ) else 0) ≤
      8 * delta := by
  let errorCount := fun T : TensorSpace p r q ↦
    (hammingDist (structuredReceivedWord h T)
      (outputMeasurementCode measurements (F T)) : ℝ)
  have havgErrorCount : Probability.avg errorCount ≤ (64 * (ell + 1) : ℕ) * delta := by
    exact avg_hammingDist_structuredReceivedWord_outputMeasurementCode_le
      F measurements h delta herror
  have herrorCountNonnegative : ∀ T, 0 ≤ errorCount T := by
    intro T
    unfold errorCount
    positivity
  have hthresholdPositive : 0 < ((8 * (ell + 1) : ℕ) : ℝ) := by
    positivity
  have hmarkov := Probability.avg_indicator_ge_le_div_avg errorCount herrorCountNonnegative
    ((8 * (ell + 1) : ℕ) : ℝ) hthresholdPositive
  calc
    Probability.avg (fun T : TensorSpace p r q ↦
        if structuredMeasurementDecoder measurements h T ≠ F T then (1 : ℝ) else 0) ≤
        Probability.avg (fun T : TensorSpace p r q ↦
          if ((8 * (ell + 1) : ℕ) : ℝ) ≤ errorCount T then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro T
      by_cases hfail : structuredMeasurementDecoder measurements h T ≠ F T
      · have hcount : 8 * (ell + 1) ≤
            hammingDist (structuredReceivedWord h T)
              (outputMeasurementCode measurements (F T)) := by
          by_contra hsmall
          have hclose : 2 * hammingDist (structuredReceivedWord h T)
              (outputMeasurementCode measurements (F T)) < 16 * (ell + 1) := by
            omega
          apply hfail
          unfold structuredMeasurementDecoder
          exact nearestOutputMeasurementDecoder_eq_of_two_mul_hammingDist_lt
            measurements hseparation (structuredReceivedWord h T) (F T) hclose
        have hcountReal : ((8 * (ell + 1) : ℕ) : ℝ) ≤ errorCount T := by
          unfold errorCount
          exact_mod_cast hcount
        rw [ite_eq_left hfail, ite_eq_left hcountReal]
      · rw [ite_eq_right hfail]
        split <;> norm_num
    _ ≤ Probability.avg errorCount / ((8 * (ell + 1) : ℕ) : ℝ) := hmarkov
    _ ≤ ((64 * (ell + 1) : ℕ) : ℝ) * delta /
        ((8 * (ell + 1) : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_right havgErrorCount hthresholdPositive.le
    _ = 8 * delta := by
      push_cast
      have hellPositive : (0 : ℝ) < ell + 1 := by positivity
      field_simp
      ring

end
end Grassmann.BilinearForms
