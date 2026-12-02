import UniqueGames.ConstantRegime.InfluenceList.Doob.MixedThirdPipeline
import UniqueGames.ConstantRegime.InfluenceList.Doob.LocalFiberReplacement

/-!
# Actual mixed-third Doob fiber availability

This file proves the finite-coordinate lower bounds needed to use the existing
regularized Borell one-coordinate theorem through the newer mixed-third Doob
fiber-error interface.  The key point is that the one-coordinate `q`-ary
correlated law has full support when `ρ < 1`: its mixed third moment controls
the common-influence scale of the two one-coordinate increments.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators

noncomputable section

/--
For a finite real vector, the square-root of its uniform second moment is
bounded by its unnormalized `L¹` norm.  This is the elementary ingredient that
turns the full-support lower bound on the pair law into a lower bound for the
mixed third moment.
-/
theorem sqrt_uniformSecondMoment_le_sum_abs
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    Real.sqrt (Probability.avg (fun ω : Ω => f ω ^ (2 : ℕ)))
      ≤ ∑ ω : Ω, |f ω| := by
  classical
  let S₁ : ℝ := ∑ ω : Ω, |f ω|
  let S₂ : ℝ := ∑ ω : Ω, f ω ^ (2 : ℕ)
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have hcard_ge_one : (1 : ℝ) ≤ Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have hS₁_nonneg : 0 ≤ S₁ := by
    exact Finset.sum_nonneg fun ω _hω => abs_nonneg (f ω)
  have hS₂_nonneg : 0 ≤ S₂ := by
    exact Finset.sum_nonneg fun ω _hω => sq_nonneg (f ω)
  have havg_le_sum :
      Probability.avg (fun ω : Ω => f ω ^ (2 : ℕ)) ≤ S₂ := by
    unfold Probability.avg S₂
    calc
      (∑ ω : Ω, f ω ^ (2 : ℕ)) / (Fintype.card Ω : ℝ)
          ≤ (∑ ω : Ω, f ω ^ (2 : ℕ)) / 1 := by
            exact div_le_div_of_nonneg_left hS₂_nonneg (by norm_num) hcard_ge_one
      _ = ∑ ω : Ω, f ω ^ (2 : ℕ) := by ring
  have hsum_sq_le :
      S₂ ≤ S₁ ^ (2 : ℕ) := by
    have hpoint :
        ∀ ω ∈ (Finset.univ : Finset Ω),
          f ω ^ (2 : ℕ) ≤ |f ω| * S₁ := by
      intro ω _hω
      have hsingle : |f ω| ≤ S₁ := by
        exact Finset.single_le_sum
          (fun η _hη => abs_nonneg (f η))
          (Finset.mem_univ ω)
      rw [← sq_abs (f ω)]
      have hmul := mul_le_mul_of_nonneg_left hsingle (abs_nonneg (f ω))
      simpa [pow_two] using hmul
    calc
      S₂ = ∑ ω : Ω, f ω ^ (2 : ℕ) := rfl
      _ ≤ ∑ ω : Ω, |f ω| * S₁ :=
          Finset.sum_le_sum hpoint
      _ = S₁ ^ (2 : ℕ) := by
          unfold S₁
          rw [← Finset.sum_mul]
          ring
  exact
    (Real.sqrt_le_iff).2
      ⟨hS₁_nonneg, le_trans havg_le_sum hsum_sq_le⟩

/-- The one-coordinate kernel is bounded below by its refresh component. -/
theorem longCodeCoordKernel_refresh_le
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (x y : LongCodeValue q) :
    (1 - ρ) / (q : ℝ) ≤ longCodeCoordKernel (q := q) ρ x y := by
  by_cases hxy : y = x
  · simp [longCodeCoordKernel, hxy]
    linarith
  · simp [longCodeCoordKernel, hxy]

/--
The one-coordinate correlated pair law has a uniform full-support lower bound.
-/
theorem longCodeCoordPairMass_weight_refresh_le
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (xy : LongCodeValue q × LongCodeValue q) :
    (1 - ρ) / (q : ℝ) ^ (2 : ℕ)
      ≤ (longCodeCoordPairMass (q := q) ρ hρ).weight xy := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hkernel :
      (1 - ρ) / (q : ℝ)
        ≤ longCodeCoordKernel (q := q) ρ xy.1 xy.2 :=
    longCodeCoordKernel_refresh_le (q := q) hρ.1 xy.1 xy.2
  calc
    (1 - ρ) / (q : ℝ) ^ (2 : ℕ)
        = (1 / (q : ℝ)) * ((1 - ρ) / (q : ℝ)) := by
          field_simp [ne_of_gt hq_pos]
    _ ≤ (1 / (q : ℝ)) *
          longCodeCoordKernel (q := q) ρ xy.1 xy.2 :=
          mul_le_mul_of_nonneg_left hkernel (by positivity)
    _ = (longCodeCoordPairMass (q := q) ρ hρ).weight xy := by
          rfl

/--
The first half of the mixed third moment controls
`E[A²] sqrt(E[B²])`, up to the full-support factor of the `q`-ary correlated
coordinate law.
-/
theorem longCodeCoordPairMass_lowers_leftMixedSqrt
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A B : LongCodeValue q → ℝ) :
    ((1 - ρ) / (q : ℝ)) *
        (longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A *
        Real.sqrt ((longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B)
      ≤
    (longCodeCoordPairMass (q := q) ρ hρ).avg
      (fun xy : LongCodeValue q × LongCodeValue q =>
        |A xy.1| ^ (2 : ℕ) * |B xy.2|) := by
  classical
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  let c : ℝ := (1 - ρ) / (q : ℝ) ^ (2 : ℕ)
  let sumA2 : ℝ := ∑ x : LongCodeValue q, |A x| ^ (2 : ℕ)
  let sumAbsB : ℝ := ∑ y : LongCodeValue q, |B y|
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hweight : ∀ xy : LongCodeValue q × LongCodeValue q, c ≤ mass.weight xy := by
    intro xy
    simpa [mass, c] using
      longCodeCoordPairMass_weight_refresh_le (q := q) (ρ := ρ) hρ xy
  have hterm_nonneg :
      ∀ xy : LongCodeValue q × LongCodeValue q,
        0 ≤ |A xy.1| ^ (2 : ℕ) * |B xy.2| := by
    intro xy
    exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hsum_lower :
      c * (sumA2 * sumAbsB)
        ≤ mass.avg
          (fun xy : LongCodeValue q × LongCodeValue q =>
            |A xy.1| ^ (2 : ℕ) * |B xy.2|) := by
    unfold FiniteProbabilityMass.avg
    have hsum :
        (∑ xy : LongCodeValue q × LongCodeValue q,
            c * (|A xy.1| ^ (2 : ℕ) * |B xy.2|))
          ≤
        ∑ xy : LongCodeValue q × LongCodeValue q,
            mass.weight xy * (|A xy.1| ^ (2 : ℕ) * |B xy.2|) :=
      Finset.sum_le_sum fun xy _hxy =>
        mul_le_mul_of_nonneg_right (hweight xy) (hterm_nonneg xy)
    have hprod :
        (∑ xy : LongCodeValue q × LongCodeValue q,
            c * (|A xy.1| ^ (2 : ℕ) * |B xy.2|))
          = c * (sumA2 * sumAbsB) := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ x : LongCodeValue q,
            ∑ y : LongCodeValue q, c * (|A x| ^ (2 : ℕ) * |B y|))
            =
          ∑ x : LongCodeValue q, (c * |A x| ^ (2 : ℕ)) *
            ∑ y : LongCodeValue q, |B y| := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro y _hy
            ring
        _ = (∑ x : LongCodeValue q, c * |A x| ^ (2 : ℕ)) *
            sumAbsB := by
            rw [Finset.sum_mul]
        _ = c * (sumA2 * sumAbsB) := by
            unfold sumA2 sumAbsB
            rw [← Finset.mul_sum]
            ring
    rw [← hprod]
    exact hsum
  have hleft_uniform :
      mass.leftSecondMoment A =
        Probability.avg (fun x : LongCodeValue q => A x ^ (2 : ℕ)) := by
    simpa [mass] using
      longCodeCoordPairMass_leftSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A
  have hright_uniform :
      mass.rightSecondMoment B =
        Probability.avg (fun y : LongCodeValue q => B y ^ (2 : ℕ)) := by
    simpa [mass] using
      longCodeCoordPairMass_rightSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B
  have hsumA2_uniform :
      sumA2 =
        (q : ℝ) * mass.leftSecondMoment A := by
    rw [hleft_uniform]
    unfold sumA2 Probability.avg
    have hsquares :
        (∑ x : LongCodeValue q, |A x| ^ (2 : ℕ)) =
          ∑ x : LongCodeValue q, A x ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro x _hx
      exact sq_abs (A x)
    rw [hsquares]
    simp [LongCodeValue, ZMod.card]
    field_simp [hq_ne]
  have hsqrt_le :
      Real.sqrt (mass.rightSecondMoment B) ≤ sumAbsB := by
    rw [hright_uniform]
    exact sqrt_uniformSecondMoment_le_sum_abs B
  have hcoef_nonneg :
      0 ≤ ((1 - ρ) / (q : ℝ)) * mass.leftSecondMoment A := by
    exact mul_nonneg
      (div_nonneg (sub_nonneg.mpr hρ.2) (le_of_lt hq_pos))
      (mass.secondMoment_nonneg
        (fun xy : LongCodeValue q × LongCodeValue q => A xy.1))
  have hscaled :
      ((1 - ρ) / (q : ℝ)) *
          mass.leftSecondMoment A *
          Real.sqrt (mass.rightSecondMoment B)
        ≤
      ((1 - ρ) / (q : ℝ)) *
          mass.leftSecondMoment A * sumAbsB := by
    exact mul_le_mul_of_nonneg_left hsqrt_le hcoef_nonneg
  calc
    ((1 - ρ) / (q : ℝ)) *
        mass.leftSecondMoment A *
        Real.sqrt (mass.rightSecondMoment B)
        ≤
      ((1 - ρ) / (q : ℝ)) *
        mass.leftSecondMoment A * sumAbsB := hscaled
    _ = c * (sumA2 * sumAbsB) := by
        rw [hsumA2_uniform]
        simp [c]
        field_simp [hq_ne]
    _ ≤
      mass.avg
        (fun xy : LongCodeValue q × LongCodeValue q =>
          |A xy.1| ^ (2 : ℕ) * |B xy.2|) := hsum_lower

/-- Symmetric lower bound for the other half of the mixed third moment. -/
theorem longCodeCoordPairMass_lowers_rightMixedSqrt
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (A B : LongCodeValue q → ℝ) :
    ((1 - ρ) / (q : ℝ)) *
        Real.sqrt ((longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A) *
        (longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B
      ≤
    (longCodeCoordPairMass (q := q) ρ hρ).avg
      (fun xy : LongCodeValue q × LongCodeValue q =>
        |A xy.1| * |B xy.2| ^ (2 : ℕ)) := by
  classical
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  let c : ℝ := (1 - ρ) / (q : ℝ) ^ (2 : ℕ)
  let sumAbsA : ℝ := ∑ x : LongCodeValue q, |A x|
  let sumB2 : ℝ := ∑ y : LongCodeValue q, |B y| ^ (2 : ℕ)
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hweight : ∀ xy : LongCodeValue q × LongCodeValue q, c ≤ mass.weight xy := by
    intro xy
    simpa [mass, c] using
      longCodeCoordPairMass_weight_refresh_le (q := q) (ρ := ρ) hρ xy
  have hterm_nonneg :
      ∀ xy : LongCodeValue q × LongCodeValue q,
        0 ≤ |A xy.1| * |B xy.2| ^ (2 : ℕ) := by
    intro xy
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hsum_lower :
      c * (sumAbsA * sumB2)
        ≤ mass.avg
          (fun xy : LongCodeValue q × LongCodeValue q =>
            |A xy.1| * |B xy.2| ^ (2 : ℕ)) := by
    unfold FiniteProbabilityMass.avg
    have hsum :
        (∑ xy : LongCodeValue q × LongCodeValue q,
            c * (|A xy.1| * |B xy.2| ^ (2 : ℕ)))
          ≤
        ∑ xy : LongCodeValue q × LongCodeValue q,
            mass.weight xy * (|A xy.1| * |B xy.2| ^ (2 : ℕ)) :=
      Finset.sum_le_sum fun xy _hxy =>
        mul_le_mul_of_nonneg_right (hweight xy) (hterm_nonneg xy)
    have hprod :
        (∑ xy : LongCodeValue q × LongCodeValue q,
            c * (|A xy.1| * |B xy.2| ^ (2 : ℕ)))
          = c * (sumAbsA * sumB2) := by
      rw [Fintype.sum_prod_type]
      calc
        (∑ x : LongCodeValue q,
            ∑ y : LongCodeValue q, c * (|A x| * |B y| ^ (2 : ℕ)))
            =
          ∑ x : LongCodeValue q, (c * |A x|) *
            ∑ y : LongCodeValue q, |B y| ^ (2 : ℕ) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro y _hy
            ring
        _ = (∑ x : LongCodeValue q, c * |A x|) * sumB2 := by
            rw [Finset.sum_mul]
        _ = c * (sumAbsA * sumB2) := by
            unfold sumAbsA sumB2
            rw [← Finset.mul_sum]
            ring
    rw [← hprod]
    exact hsum
  have hleft_uniform :
      mass.leftSecondMoment A =
        Probability.avg (fun x : LongCodeValue q => A x ^ (2 : ℕ)) := by
    simpa [mass] using
      longCodeCoordPairMass_leftSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ A
  have hright_uniform :
      mass.rightSecondMoment B =
        Probability.avg (fun y : LongCodeValue q => B y ^ (2 : ℕ)) := by
    simpa [mass] using
      longCodeCoordPairMass_rightSecondMoment_eq_uniform
        (q := q) (ρ := ρ) hρ B
  have hsumB2_uniform :
      sumB2 =
        (q : ℝ) * mass.rightSecondMoment B := by
    rw [hright_uniform]
    unfold sumB2 Probability.avg
    have hsquares :
        (∑ y : LongCodeValue q, |B y| ^ (2 : ℕ)) =
          ∑ y : LongCodeValue q, B y ^ (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro y _hy
      exact sq_abs (B y)
    rw [hsquares]
    simp [LongCodeValue, ZMod.card]
    field_simp [hq_ne]
  have hsqrt_le :
      Real.sqrt (mass.leftSecondMoment A) ≤ sumAbsA := by
    rw [hleft_uniform]
    exact sqrt_uniformSecondMoment_le_sum_abs A
  have hcoef_nonneg :
      0 ≤ ((1 - ρ) / (q : ℝ)) * mass.rightSecondMoment B := by
    exact mul_nonneg
      (div_nonneg (sub_nonneg.mpr hρ.2) (le_of_lt hq_pos))
      (mass.secondMoment_nonneg
        (fun xy : LongCodeValue q × LongCodeValue q => B xy.2))
  have hscaled :
      ((1 - ρ) / (q : ℝ)) *
          Real.sqrt (mass.leftSecondMoment A) *
          mass.rightSecondMoment B
        ≤
      ((1 - ρ) / (q : ℝ)) *
          sumAbsA * mass.rightSecondMoment B := by
    calc
      ((1 - ρ) / (q : ℝ)) *
          Real.sqrt (mass.leftSecondMoment A) *
          mass.rightSecondMoment B
          =
        Real.sqrt (mass.leftSecondMoment A) *
          (((1 - ρ) / (q : ℝ)) * mass.rightSecondMoment B) := by
          ring
      _ ≤ sumAbsA *
          (((1 - ρ) / (q : ℝ)) * mass.rightSecondMoment B) :=
          mul_le_mul_of_nonneg_right hsqrt_le hcoef_nonneg
      _ =
        ((1 - ρ) / (q : ℝ)) *
          sumAbsA * mass.rightSecondMoment B := by
          ring
  calc
    ((1 - ρ) / (q : ℝ)) *
        Real.sqrt (mass.leftSecondMoment A) *
        mass.rightSecondMoment B
        ≤
      ((1 - ρ) / (q : ℝ)) *
        sumAbsA * mass.rightSecondMoment B := hscaled
    _ = c * (sumAbsA * sumB2) := by
        rw [hsumB2_uniform]
        simp [c]
        field_simp [hq_ne]
    _ ≤
      mass.avg
        (fun xy : LongCodeValue q × LongCodeValue q =>
          |A xy.1| * |B xy.2| ^ (2 : ℕ)) := hsum_lower

/--
The mixed third moment of the actual full-support coordinate pair controls the
mixed square-root scale of the marginal second moments.
-/
theorem longCodeCoordPairMass_mixedMomentError_le
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hρlt : ρ < 1)
    (A B : LongCodeValue q → ℝ) :
    mixedMomentError
        ((longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A)
        ((longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B)
      ≤
    ((q : ℝ) / (1 - ρ)) *
      (longCodeCoordPairMass (q := q) ρ hρ).pairMixedThirdMoment A B := by
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hone_sub_pos : 0 < 1 - ρ := sub_pos.mpr hρlt
  have hleft :=
    longCodeCoordPairMass_lowers_leftMixedSqrt
      (q := q) (ρ := ρ) hρ A B
  have hright :=
    longCodeCoordPairMass_lowers_rightMixedSqrt
      (q := q) (ρ := ρ) hρ A B
  have hsum :
      ((1 - ρ) / (q : ℝ)) *
          mixedMomentError (mass.leftSecondMoment A) (mass.rightSecondMoment B)
        ≤ mass.pairMixedThirdMoment A B := by
    unfold mixedMomentError FiniteProbabilityMass.pairMixedThirdMoment
    unfold FiniteProbabilityMass.mixedThirdMoment
    rw [FiniteProbabilityMass.avg_add]
    linarith
  have hscale_nonneg : 0 ≤ (q : ℝ) / (1 - ρ) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hscale_nonneg
  have hfactor :
      ((q : ℝ) / (1 - ρ)) * ((1 - ρ) / (q : ℝ)) = 1 := by
    field_simp [ne_of_gt hq_pos, ne_of_gt hone_sub_pos]
  calc
    mixedMomentError (mass.leftSecondMoment A) (mass.rightSecondMoment B)
        = ((q : ℝ) / (1 - ρ)) *
            (((1 - ρ) / (q : ℝ)) *
              mixedMomentError (mass.leftSecondMoment A) (mass.rightSecondMoment B)) := by
          rw [← mul_assoc, hfactor]
          ring
    _ ≤ ((q : ℝ) / (1 - ρ)) * mass.pairMixedThirdMoment A B := hmul

/--
Consequently the common-influence scale is also controlled by the actual
mixed-third moment under the full-support coordinate law.
-/
theorem longCodeCoordPairMass_commonInfluenceError_le_mixedThird
    {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hρlt : ρ < 1)
    (A B : LongCodeValue q → ℝ) :
    commonInfluenceError
        ((longCodeCoordPairMass (q := q) ρ hρ).leftSecondMoment A)
        ((longCodeCoordPairMass (q := q) ρ hρ).rightSecondMoment B)
      ≤
    ((q : ℝ) / (1 - ρ)) *
      (longCodeCoordPairMass (q := q) ρ hρ).pairMixedThirdMoment A B := by
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hα : 0 ≤ mass.leftSecondMoment A :=
    mass.secondMoment_nonneg
      (fun xy : LongCodeValue q × LongCodeValue q => A xy.1)
  have hβ : 0 ≤ mass.rightSecondMoment B :=
    mass.secondMoment_nonneg
      (fun xy : LongCodeValue q × LongCodeValue q => B xy.2)
  exact le_trans (commonInfluenceError_le_mixedSqrt hα hβ)
    (longCodeCoordPairMass_mixedMomentError_le
      (q := q) (ρ := ρ) hρ hρlt A B)

/--
Convert the old common-influence Doob fiber replacement into the actual
mixed-third fiber replacement.  The only price is the full-support factor
`q / (1 - ρ)`, which is harmless for fixed alphabet and fixed `ρ < 1`.
-/
theorem longCodeDoobFiberMixedThirdReplacementStep_of_commonInfluence
    {q R : ℕ} [NeZero q] {ρ δ Ccommon Cmixed : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hρlt : ρ < 1)
    (hCcommon_nonneg : 0 ≤ Ccommon)
    (hscale : Ccommon * ((q : ℝ) / (1 - ρ)) ≤ Cmixed)
    (F G : LongCodeRealFunc q R)
    (hfiber : LongCodeDoobFiberReplacementStep ρ δ Ccommon hρ F G) :
    LongCodeDoobFiberMixedThirdReplacementStep ρ δ Cmixed hρ F G := by
  intro k hk xy
  let A : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1
  let B : LongCodeValue q → ℝ :=
    longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2
  let mass := longCodeCoordPairMass (q := q) ρ hρ
  have hA2 :
      mass.leftSecondMoment A =
        longCodeDoobFiberVariance (q := q) (R := R) k hk F xy.1 := by
    rw [longCodeCoordPairMass_leftSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ A]
    rfl
  have hB2 :
      mass.rightSecondMoment B =
        longCodeDoobFiberVariance (q := q) (R := R) k hk G xy.2 := by
    rw [longCodeCoordPairMass_rightSecondMoment_eq_uniform
      (q := q) (ρ := ρ) hρ B]
    rfl
  have hcommon_to_mixed :
      longCodeDoobFiberCommonInfluenceError
          (q := q) (R := R) k hk F G xy
        ≤
      ((q : ℝ) / (1 - ρ)) *
        longCodeDoobFiberMixedThirdMoment
          (q := q) (R := R) ρ hρ k hk F G xy := by
    have hraw :=
      longCodeCoordPairMass_commonInfluenceError_le_mixedThird
        (q := q) (ρ := ρ) hρ hρlt A B
    rw [hA2, hB2] at hraw
    simpa [longCodeDoobFiberCommonInfluenceError,
      longCodeDoobFiberMixedThirdMoment,
      FiniteProbabilityMass.pairMixedThirdMoment, A, B, mass]
      using hraw
  have hmixed_nonneg :
      0 ≤ longCodeDoobFiberMixedThirdMoment
          (q := q) (R := R) ρ hρ k hk F G xy := by
    unfold longCodeDoobFiberMixedThirdMoment
    exact (longCodeCoordPairMass (q := q) ρ hρ).avg_nonneg
      (fun ab : LongCodeValue q × LongCodeValue q =>
        add_nonneg
          (mul_nonneg (sq_nonneg _) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have herror :
      Ccommon * longCodeDoobFiberCommonInfluenceError
          (q := q) (R := R) k hk F G xy
        ≤
      Cmixed * longCodeDoobFiberMixedThirdMoment
          (q := q) (R := R) ρ hρ k hk F G xy := by
    calc
      Ccommon * longCodeDoobFiberCommonInfluenceError
          (q := q) (R := R) k hk F G xy
          ≤
        Ccommon * (((q : ℝ) / (1 - ρ)) *
          longCodeDoobFiberMixedThirdMoment
            (q := q) (R := R) ρ hρ k hk F G xy) :=
          mul_le_mul_of_nonneg_left hcommon_to_mixed hCcommon_nonneg
      _ =
        (Ccommon * ((q : ℝ) / (1 - ρ))) *
          longCodeDoobFiberMixedThirdMoment
            (q := q) (R := R) ρ hρ k hk F G xy := by
          ring
      _ ≤
        Cmixed * longCodeDoobFiberMixedThirdMoment
          (q := q) (R := R) ρ hρ k hk F G xy :=
          mul_le_mul_of_nonneg_right hscale hmixed_nonneg
  have hstep := hfiber k hk xy
  exact le_trans hstep (by
    gcongr
    exact herror)

end

end UniqueGames.ConstantRegime
