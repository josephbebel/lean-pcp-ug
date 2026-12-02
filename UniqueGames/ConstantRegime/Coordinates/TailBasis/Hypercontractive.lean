import Invariance.MOO.PropHyperconCoeff
import UniqueGames.ConstantRegime.Coordinates.TailBasis.Parseval

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.Hypercontractive

Abstract noisy `(2,3)` consequence for the paper-coordinate tail basis.

This file packages the remaining scalar tail-basis hypercontractive input as a clean proposition
and proves that such an input implies the averaged cube bound needed by the direct cubic
reduction route.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Noisy `(2,3,η)` input for the paper-coordinate tail basis. -/
def MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt
    (q : ℕ) [NeZero q]
    (η : ℝ) : Prop :=
  ∀ {R : ℕ},
    ∀ d : ℕ,
    ∀ k : Fin (R + 1),
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      ∀ c : LongCodePoint q R → ℂ,
        MemLp
          (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              p.1 p.2)
          3
          μ
        ∧
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) d k
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
          ≤
        (∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ)

theorem mooUniformQaryPaperCoordinateTailBasisAveragedCubeBound_of_hypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperCoordinateTailBasisHypercontractiveAt q η) :
    MooUniformQaryPaperCoordinateTailBasisAveragedCubeBound q := by
  intro d R k
  by_cases hd0 : d = 0
  · subst d
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp
    · dsimp
      intro c
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      have hzero :
          (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2)
            =
          (fun _ => (0 : ℂ)) := by
        funext p
        simp [longCodePaperCoordinateTailBasisSumC]
      have hmem0 :
          MemLp (fun _ : LongCodePoint q (R + 1) ×
              (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) => (0 : ℂ))
            3 μ := by
        simp
      have hzero_point :
          ∀ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2 = 0 := by
        intro p
        simpa using congrFun hzero p
      have hint0 :
          ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
              ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) 0 k c p.1 p.2‖ ^ (3 : ℝ)
            ∂μ
            =
          0 := by
        simp [hzero_point]
      refine ⟨?_, ?_⟩
      · simp [hzero]
      · rw [hint0]
        simp
  · rcases Nat.exists_eq_succ_of_ne_zero hd0 with ⟨d0, rfl⟩
    refine ⟨(η⁻¹ : ℝ) ^ (3 * d0 : ℕ), by positivity, ?_, ?_⟩
    · have hsqrt : Real.sqrt q + 2 ≤ 8 * Real.sqrt q := by
        have hsq : (1 : ℝ) ≤ Real.sqrt q := by
          have hq : (1 : ℝ) ≤ q := by
            exact_mod_cast (show 1 ≤ q from Nat.succ_le_of_lt (Nat.pos_of_neZero q))
          nlinarith [Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity), Real.sqrt_nonneg (q : ℝ)]
        linarith
      calc
        (Real.sqrt q + 2) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ))
          ≤
        (8 * Real.sqrt q) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) := by
            exact mul_le_mul_of_nonneg_right hsqrt (by positivity)
        _ = (η⁻¹ : ℝ) ^ (3 : ℕ) * ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) := by
            rw [hηcube]
        _ = (η⁻¹ : ℝ) ^ (3 + 3 * d0 : ℕ) := by
            rw [← pow_add]
        _ = (η⁻¹ : ℝ) ^ (3 * (d0 + 1) : ℕ) := by
            congr 1
            omega
        _ = (8 * Real.sqrt q) ^ (d0 + 1) := by
            rw [pow_mul, hηcube]
    · dsimp
      intro c
      let μx : Measure (LongCodePoint q (R + 1)) :=
        Measure.uniformOfFinset (Finset.univ : Finset (LongCodePoint q (R + 1)))
      let μz : Measure (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :=
        Gaussian.gaussianPi (longCodePaperGaussianDim q (R + 1))
      let μ := μx.prod μz
      let s : Finset (LongCodePoint q R) :=
        Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β < d0 + 1)
      let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
        ∫ p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ),
            ‖longCodePaperCoordinateTailBasisSumC (q := q) (R := R) (d0 + 1) k a p.1 p.2‖ ^ (3 : ℝ)
          ∂μ
      let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (a β) else 0
      let a : LongCodePoint q R → ℂ := fun β =>
        ((((η ^ longCodeDegree (q := q) β)⁻¹ : ℝ) : ℂ) * c β)
      have hscale :
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * a β)) = c := by
        funext β
        dsimp [a]
        have hpow_ne : (η ^ longCodeDegree (q := q) β : ℝ) ≠ 0 := by
          exact pow_ne_zero _ (ne_of_gt hη0)
        have hmulR :
            (η ^ longCodeDegree (q := q) β : ℝ) *
                (η ^ longCodeDegree (q := q) β)⁻¹ = 1 := by
          field_simp [hpow_ne]
        have hmulC :
            (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) *
                (((η ^ longCodeDegree (q := q) β)⁻¹ : ℝ) : ℂ)) = 1 := by
          exact_mod_cast hmulR
        have hmulCc := congrArg (fun z : ℂ => z * c β) hmulC
        simpa [mul_assoc] using hmulCc
      have hsdeg :
          ∀ β ∈ s, longCodeDegree (q := q) β ≤ d0 := by
        intro β hβ
        exact Nat.lt_succ_iff.mp ((Finset.mem_filter.mp hβ).2)
      have hnoise :
          ∀ a0 : LongCodePoint q R → ℂ,
            moment3 (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * a0 β))
              ≤
            (moment2 a0) ^ (3 / 2 : ℝ) := by
        intro a0
        unfold moment3 moment2
        simpa [μx, μz, μ] using (hHC (d0 + 1) k a0).2
      have hdiag :
          ∀ a0 : LongCodePoint q R → ℂ,
            moment2 a0 = Finset.sum s (fun β => Complex.normSq (a0 β)) := by
        intro a0
        simp [moment2, s, Finset.sum_filter]
      have hmain :=
        Invariance.MOO.cubicMoment_le_of_noisy23 s (fun β => longCodeDegree (q := q) β) d0
          moment3 moment2 η hη0 hη1 hnoise hdiag c hsdeg
      have hmem :
          MemLp
            (fun p : LongCodePoint q (R + 1) × (Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) =>
              longCodePaperCoordinateTailBasisSumC (q := q) (R := R) (d0 + 1) k c p.1 p.2)
            3
            μ := by
        have hscaled_mem := (hHC (d0 + 1) k a).1
        convert hscaled_mem using 1
        funext p
        rw [hscale]
      refine ⟨?_, ?_⟩
      · simpa [μx, μz, μ] using hmem
      · unfold moment3 at hmain
        have hmoment2 :
            moment2 c
              =
            ∑ β : LongCodePoint q R,
              if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0 := rfl
        have hpow :
            ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ)
              =
            ((η⁻¹ : ℝ) ^ (3 * d0 : ℕ)) *
              (∑ β : LongCodePoint q R,
                if longCodeDegree (q := q) β < d0 + 1 then Complex.normSq (c β) else 0) ^ (3 / 2 : ℝ) := by
          rw [hmoment2]
        simpa [μx, μz, μ] using hmain.trans_eq hpow

end

end UniqueGames.ConstantRegime
