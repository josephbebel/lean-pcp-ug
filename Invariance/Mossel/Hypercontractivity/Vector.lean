import Invariance.Mossel.Truncation.MomentTail
import Mathlib.Analysis.MeanInequalities

/-!
# Vector hypercontractive moment bounds

This file formalizes the `q = 3` case of Proposition 3.19 of Mossel, *Gaussian bounds for noise
correlation of functions*, in the ordered-triple form used in the proof of the
multi-dimensional invariance principle (Theorem 4.1). The analytic core is a finite weighted
three-function Hölder inequality; the main result `avg_abs_orderedTriple_le_of_l3_le_l2` applies
scalar `L³/L²` hypercontractive bounds coordinatewise.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

theorem thirdAbsMoment_nonneg (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    0 ≤ P.thirdAbsMoment f := by
  exact P.avg_nonneg fun ω : Ω => pow_nonneg (abs_nonneg (f ω)) 3

lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  simpa [one_div, Real.rpow_natCast] using
    (Real.rpow_inv_rpow (x := x) hx (by norm_num : (3 : ℝ) ≠ 0))

/--
Finite three-function Hölder with exponent `3`.

This is the scalar inequality behind Proposition 3.19 of Mossel's paper:
`∑ abc ≤ ‖a‖₃ ‖b‖₃ ‖c‖₃` for nonnegative finite families.
-/
theorem finset_sum_mul_mul_le_rpow_sum_pow_three
    {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, a i * b i * c i ≤
      (∑ i ∈ s, a i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, b i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, c i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
  let bc : ι → ℝ := fun i => b i * c i
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := by
    constructor <;> norm_num
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := s) (f := a) (g := bc) hconj ha
    (fun i hi => mul_nonneg (hb i hi) (hc i hi))
  have htriple : (3 : ℝ).HolderTriple 3 (3 / 2) := by
    constructor <;> norm_num
  have h2 := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg
    (s := s) (f := b) (g := c) htriple hb hc
  have h2root :
      (∑ i ∈ s, (bc i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) ≤
        (∑ i ∈ s, b i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, c i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
    have hnon : 0 ≤ ∑ i ∈ s, (bc i) ^ (3 / 2 : ℝ) := by
      exact Finset.sum_nonneg fun i hi =>
        Real.rpow_nonneg (mul_nonneg (hb i hi) (hc i hi)) _
    have hBnon : 0 ≤ ∑ i ∈ s, b i ^ (3 : ℝ) := by
      exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) _
    have hCnon : 0 ≤ ∑ i ∈ s, c i ^ (3 : ℝ) := by
      exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hc i hi) _
    have hr := Real.rpow_le_rpow hnon h2 (by norm_num : 0 ≤ (2 / 3 : ℝ))
    calc
      (∑ i ∈ s, (bc i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
          ≤ (((∑ i ∈ s, b i ^ (3 : ℝ)) ^ (1 / 2 : ℝ)) *
              ((∑ i ∈ s, c i ^ (3 : ℝ)) ^ (1 / 2 : ℝ))) ^
                (2 / 3 : ℝ) := by
            simpa [bc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hr
      _ = (∑ i ∈ s, b i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, c i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hBnon _) (Real.rpow_nonneg hCnon _)]
            rw [← Real.rpow_mul hBnon, ← Real.rpow_mul hCnon]
            norm_num
  have h1' :
      ∑ i ∈ s, a i * b i * c i ≤
        (∑ i ∈ s, a i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, (bc i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
    simpa [bc, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, Real.rpow_natCast] using h1
  calc
    ∑ i ∈ s, a i * b i * c i
        ≤ (∑ i ∈ s, a i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, (bc i) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := h1'
    _ ≤ (∑ i ∈ s, a i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
        ((∑ i ∈ s, b i ^ (3 : ℝ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, c i ^ (3 : ℝ)) ^ (1 / 3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left h2root
            (Real.rpow_nonneg
              (Finset.sum_nonneg fun i hi => pow_nonneg (ha i hi) 3) _)
    _ = (∑ i ∈ s, a i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, b i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) *
          (∑ i ∈ s, c i ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
          simp
          ring

/--
Weighted three-function Hölder on a finite probability mass.

This is the finite expectation form
`E |fgh| ≤ (E |f|³)^(1/3) (E |g|³)^(1/3) (E |h|³)^(1/3)`.
-/
theorem avg_abs_triple_mul_le_thirdAbsMoment_rpow
    (P : FiniteProbabilityMass Ω) (f g h : Ω → ℝ) :
    P.avg (fun ω : Ω => |f ω * g ω * h ω|) ≤
      (P.thirdAbsMoment f) ^ (1 / 3 : ℝ) *
        (P.thirdAbsMoment g) ^ (1 / 3 : ℝ) *
          (P.thirdAbsMoment h) ^ (1 / 3 : ℝ) := by
  let a : Ω → ℝ := fun ω => P.weight ω ^ (1 / 3 : ℝ) * |f ω|
  let b : Ω → ℝ := fun ω => P.weight ω ^ (1 / 3 : ℝ) * |g ω|
  let c : Ω → ℝ := fun ω => P.weight ω ^ (1 / 3 : ℝ) * |h ω|
  have hholder := finset_sum_mul_mul_le_rpow_sum_pow_three
    (s := (Finset.univ : Finset Ω)) a b c
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (P.nonneg ω) _) (abs_nonneg _))
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (P.nonneg ω) _) (abs_nonneg _))
    (fun ω _ => mul_nonneg (Real.rpow_nonneg (P.nonneg ω) _) (abs_nonneg _))
  have hleft :
      (∑ ω : Ω, a ω * b ω * c ω)
        = P.avg (fun ω : Ω => |f ω * g ω * h ω|) := by
    unfold Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    have hroot := rpow_one_third_pow_three (P.nonneg ω)
    calc
      a ω * b ω * c ω
          = (P.weight ω ^ (1 / 3 : ℝ)) ^ (3 : ℕ) *
              |f ω| * |g ω| * |h ω| := by
            simp [a, b, c]
            ring
      _ = P.weight ω * |f ω| * |g ω| * |h ω| := by
            rw [hroot]
      _ = P.weight ω * |f ω * g ω * h ω| := by
            rw [abs_mul, abs_mul]
            ring
  have ha3 :
      (∑ ω : Ω, a ω ^ (3 : ℕ)) = P.thirdAbsMoment f := by
    unfold Probability.FiniteProbabilityMass.thirdAbsMoment
      Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    have hroot := rpow_one_third_pow_three (P.nonneg ω)
    calc
      a ω ^ (3 : ℕ)
          = (P.weight ω ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * |f ω| ^ (3 : ℕ) := by
            simp [a, mul_pow]
      _ = P.weight ω * |f ω| ^ (3 : ℕ) := by
            rw [hroot]
  have hb3 :
      (∑ ω : Ω, b ω ^ (3 : ℕ)) = P.thirdAbsMoment g := by
    unfold Probability.FiniteProbabilityMass.thirdAbsMoment
      Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    have hroot := rpow_one_third_pow_three (P.nonneg ω)
    calc
      b ω ^ (3 : ℕ)
          = (P.weight ω ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * |g ω| ^ (3 : ℕ) := by
            simp [b, mul_pow]
      _ = P.weight ω * |g ω| ^ (3 : ℕ) := by
            rw [hroot]
  have hc3 :
      (∑ ω : Ω, c ω ^ (3 : ℕ)) = P.thirdAbsMoment h := by
    unfold Probability.FiniteProbabilityMass.thirdAbsMoment
      Probability.FiniteProbabilityMass.avg
    refine Finset.sum_congr rfl ?_
    intro ω _hω
    have hroot := rpow_one_third_pow_three (P.nonneg ω)
    calc
      c ω ^ (3 : ℕ)
          = (P.weight ω ^ (1 / 3 : ℝ)) ^ (3 : ℕ) * |h ω| ^ (3 : ℕ) := by
            simp [c, mul_pow]
      _ = P.weight ω * |h ω| ^ (3 : ℕ) := by
            rw [hroot]
  simpa [hleft, ha3, hb3, hc3] using hholder

/--
Ordered-triple form of Proposition 3.19 of Mossel's paper for `q = 3`.

If every coordinate satisfies the scalar hypercontractive estimate `‖F_j‖₃ ≤ K ‖F_j‖₂`, then
every third-order vector monomial satisfies `E |F_a F_b F_c| ≤ K³ ‖F_a‖₂ ‖F_b‖₂ ‖F_c‖₂`.
-/
theorem avg_abs_orderedTriple_le_of_l3_le_l2
    {k : ℕ} (P : FiniteProbabilityMass Ω) (F : Fin k → Ω → ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hL3L2 : ∀ j : Fin k,
      (P.thirdAbsMoment (F j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (P.secondMoment (F j)))
    (a b c : Fin k) :
    P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|)
      ≤ K ^ (3 : ℕ) *
        Real.sqrt (P.secondMoment (F a)) *
          Real.sqrt (P.secondMoment (F b)) *
            Real.sqrt (P.secondMoment (F c)) := by
  let L3 : Fin k → ℝ := fun j => (P.thirdAbsMoment (F j)) ^ (1 / 3 : ℝ)
  let L2 : Fin k → ℝ := fun j => Real.sqrt (P.secondMoment (F j))
  have hholder :
      P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|)
        ≤ L3 a * L3 b * L3 c := by
    simpa [L3] using
      avg_abs_triple_mul_le_thirdAbsMoment_rpow P (F a) (F b) (F c)
  have hL3non : ∀ j : Fin k, 0 ≤ L3 j := by
    intro j
    exact Real.rpow_nonneg (thirdAbsMoment_nonneg P (F j)) _
  have hKL2non : ∀ j : Fin k, 0 ≤ K * L2 j := by
    intro j
    exact mul_nonneg hK (Real.sqrt_nonneg _)
  have hprod :
      L3 a * L3 b * L3 c ≤ (K * L2 a) * (K * L2 b) * (K * L2 c) := by
    calc
      L3 a * L3 b * L3 c
          ≤ (K * L2 a) * L3 b * L3 c := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hL3L2 a) (hL3non b)) (hL3non c)
      _ ≤ (K * L2 a) * (K * L2 b) * L3 c := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hL3L2 b) (hKL2non a)) (hL3non c)
      _ ≤ (K * L2 a) * (K * L2 b) * (K * L2 c) := by
            exact mul_le_mul_of_nonneg_left (hL3L2 c)
              (mul_nonneg (hKL2non a) (hKL2non b))
  calc
    P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|)
        ≤ L3 a * L3 b * L3 c := hholder
    _ ≤ (K * L2 a) * (K * L2 b) * (K * L2 c) := hprod
    _ = K ^ (3 : ℕ) * Real.sqrt (P.secondMoment (F a)) *
        Real.sqrt (P.secondMoment (F b)) *
          Real.sqrt (P.secondMoment (F c)) := by
        simp [L2]
        ring

/--
Summed ordered-triple form of the third-order hypercontractive estimate.

This is the bound on the third-order Taylor remainder terms in the proof of Theorem 4.1 of
Mossel's paper: if every coordinate second moment is at most the same influence budget `I`, the
sum over all ordered third-order monomials is at most `k³ K³ I^(3/2)`.
-/
theorem sum_orderedTriple_avg_abs_le_commonSecondMoment
    {k : ℕ} (P : FiniteProbabilityMass Ω) (F : Fin k → Ω → ℝ)
    {K I : ℝ} (hK : 0 ≤ K)
    (hL3L2 : ∀ j : Fin k,
      (P.thirdAbsMoment (F j)) ^ (1 / 3 : ℝ) ≤
        K * Real.sqrt (P.secondMoment (F j)))
    (hsecond : ∀ j : Fin k, P.secondMoment (F j) ≤ I) :
    (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|))
      ≤ (k : ℝ) ^ (3 : ℕ) *
        (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I) := by
  have hK3 : 0 ≤ K ^ (3 : ℕ) := pow_nonneg hK 3
  have hpoint : ∀ a b c : Fin k,
      P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|)
        ≤ K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I := by
    intro a b c
    have hbase := avg_abs_orderedTriple_le_of_l3_le_l2 P F hK hL3L2 a b c
    have hsqrt_prod :
        Real.sqrt (P.secondMoment (F a)) *
            Real.sqrt (P.secondMoment (F b)) *
              Real.sqrt (P.secondMoment (F c))
          ≤ Real.sqrt I * Real.sqrt I * Real.sqrt I := by
      gcongr
      · exact hsecond a
      · exact hsecond b
      · exact hsecond c
    calc
      P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|)
          ≤ K ^ (3 : ℕ) * Real.sqrt (P.secondMoment (F a)) *
            Real.sqrt (P.secondMoment (F b)) *
              Real.sqrt (P.secondMoment (F c)) := hbase
      _ = K ^ (3 : ℕ) *
            (Real.sqrt (P.secondMoment (F a)) *
              Real.sqrt (P.secondMoment (F b)) *
                Real.sqrt (P.secondMoment (F c))) := by
            ring
      _ ≤ K ^ (3 : ℕ) * (Real.sqrt I * Real.sqrt I * Real.sqrt I) := by
            exact mul_le_mul_of_nonneg_left hsqrt_prod hK3
      _ = K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I := by
            ring
  calc
    (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
      P.avg (fun ω : Ω => |F a ω * F b ω * F c ω|))
        ≤ ∑ a : Fin k, ∑ b : Fin k, ∑ _c : Fin k,
            K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I := by
          exact Finset.sum_le_sum fun a _ha =>
            Finset.sum_le_sum fun b _hb =>
              Finset.sum_le_sum fun c _hc => hpoint a b c
    _ = (k : ℝ) ^ (3 : ℕ) *
        (K ^ (3 : ℕ) * Real.sqrt I * Real.sqrt I * Real.sqrt I) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

end FiniteProbabilityMass

end

end Invariance.Mossel
