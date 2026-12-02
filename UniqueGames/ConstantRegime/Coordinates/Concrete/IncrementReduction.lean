import UniqueGames.ConstantRegime.Coordinates.Concrete.AveragedCore
import UniqueGames.ConstantRegime.Coordinates.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Concrete.IncrementReduction

Existential increment reduction for the concrete paper-coordinate route.

The concrete replacement chain already exists in explicit form, and its forward increments are the
paper local terms with sign `Gaussian - Discrete`.  For the explicit-witness route, that
existential chain is enough: one does not need the stronger "for any chain" realization
interface.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQarySingleSwapAtExplicitWitness_of_concreteIncrementExistence
    {q : ℕ} [NeZero q]
    (hrealize : MooUniformQaryPaperCoordinateConcreteIncrementExistence q)
    (hcubic : MooUniformQaryPaperCoordinateConcreteCombinedCubicBound q)
    (hlocal : MooUniformQaryPaperCoordinateConcreteLocalAveragedBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ with
    ⟨G, Δ, hG0, hGR, hinc, hΔ⟩
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, hG0, hGR, ?_, ?_⟩
  · intro k hk
    have hΔk := hΔ ⟨k, hk⟩
    rw [hinc k hk, hΔk]
    have hnegavg :
        Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)
          =
        -Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x) := by
            calc
              Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)
                =
              Probability.avg (fun x : LongCodePoint q R =>
                  -(longCodePaperCoordinateDiscreteGaussianAveragedEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                    longCodePaperCoordinateGaussianEval
                      (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)) := by
                        refine avg_congr ?_
                        intro x
                        ring
              _ =
              -Probability.avg (fun x : LongCodePoint q R =>
                  longCodePaperCoordinateDiscreteGaussianAveragedEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
                  longCodePaperCoordinateGaussianEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x) := by
                      unfold Probability.avg
                      rw [Finset.sum_neg_distrib]
                      ring
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)|
        =
      |Probability.avg (fun x : LongCodePoint q R =>
          longCodePaperCoordinateDiscreteGaussianAveragedEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x -
          longCodePaperCoordinateGaussianEval
            (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x)| := by
            rw [hnegavg, abs_neg]
      _ ≤
        M * ((1 : ℝ) / 3) * (
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x z)) +
          Probability.avg (fun x : LongCodePoint q R =>
            longCodePaperCoordinateGaussianCubicMajorant
              (q := q) (R := R) γ d ⟨k, hk⟩ h x)) := by
              exact hlocal γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 ⟨k, hk⟩
      _ ≤
        mooUniformQaryPaperCoordinateError q d
          ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩) ^ (3 / 2 : ℝ)) M := by
            calc
              M * ((1 : ℝ) / 3) * (
                  Probability.avg (fun x : LongCodePoint q R =>
                    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z => longCodePaperCoordinateDiscreteCubicMajorant
                        (q := q) (R := R) γ d ⟨k, hk⟩ h x z)) +
                  Probability.avg (fun x : LongCodePoint q R =>
                    longCodePaperCoordinateGaussianCubicMajorant
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x))
                ≤
              M * ((1 : ℝ) / 3) *
                  ((8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))) := by
                      have hcubic_k :=
                        hcubic γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
                      have hM_nonneg : 0 ≤ M := by
                        exact le_trans (abs_nonneg (iteratedDeriv 3 Ψ 0)) (hC3.2 0)
                      nlinarith
              _ =
                mooUniformQaryPaperCoordinateError q d
                  ((longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩) ^ (3 / 2 : ℝ)) M := by
                    unfold mooUniformQaryPaperCoordinateError
                    ring
      _ = M * ((1 : ℝ) / 3) * B k := by
            have hBk :
                B k =
                  (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) := by
                      simp [B, hk]
            rw [hBk]
            unfold mooUniformQaryPaperCoordinateError
            ring
  · intro k hk
    simp [B, hk]

end

end UniqueGames.ConstantRegime
