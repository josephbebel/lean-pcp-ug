import UniqueGames.LongCodeMOO.RealChain.CommonApprox
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable
import UniqueGames.ConstantRegime.Coordinates.Reduction

/-!
# UniqueGames.ConstantRegime.RealChain.Averaged

Averaged real-chain comparisons retained in the `PaperChainAveragedLegacy` namespace.

The comparisons use:

* the correct start value at `k = 0`;
* the correct coordinatewise increment formula;
* the corrected pointwise common-approximation theorem.

The estimates are organized around `longCodePaperRealChainTestAverage`. The corrected `A1`
route uses `UniqueGames.LongCodeMOO.RealChain.AveragedBasic` for its averaged comparisons;
the explicit-canonical endpoint continuation retained here does not establish the required
identification with the corrected real-basis chain.
-/

namespace UniqueGames.ConstantRegime.PaperChainAveragedLegacy

open MeasureTheory ProbabilityTheory

noncomputable section

def longCodePaperRealChainDiscreteEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Probability.avg (fun a : LongCodeValue q =>
    Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
      longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) y))

def longCodePaperRealChainGaussianEval
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℝ :=
  Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
    (fun yk =>
      Ψ (longCodePaperRealChainBase (q := q) (R := R) γ d k h x y +
        longCodePaperRealGaussianBlock (q := q)
          (longCodePaperRealChainCoordCoeff (q := q) (R := R) γ d k h x y) yk))

def MooUniformQaryPaperRealChainEndpoint
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ,
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ R
          =
        Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z))

def MooUniformQaryPaperRealChainIncrementRealization
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
      ∀ i : Fin R,
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (i.1 + 1) -
            longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ i.1
          =
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianEval (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainDiscreteEval (q := q) (R := R) γ d i h Ψ x y))

def MooUniformQaryPaperRealChainDiscreteCubicBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainDiscreteCubicMajorant
              (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

def MooUniformQaryPaperRealChainGaussianCubicBound
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y => longCodePaperRealChainGaussianCubicMajorant
              (q := q) (R := R) γ d i h x y))
          ≤
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem abs_avg_longCodePaperRealChainCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i h Ψ x y -
            longCodePaperRealChainGaussianEval
              (q := q) (R := R) γ d i h Ψ x y))|
      ≤
    M * ((1 : ℝ) / 6) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))) := by
  let A := fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainDiscreteCubicMajorant
        (q := q) (R := R) γ d i h x y)
  let B := fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianCubicMajorant
        (q := q) (R := R) γ d i h x y)
  let c : ℝ := M * ((1 : ℝ) / 6)
  have havg_majorant :
      Probability.avg (fun x : LongCodePoint q R => c * (A x + B x))
        =
      c * (Probability.avg A + Probability.avg B) := by
    unfold Probability.avg
    calc
      (∑ x : LongCodePoint q R, c * (A x + B x)) / (Fintype.card (LongCodePoint q R) : ℝ)
          =
        (c * ∑ x : LongCodePoint q R, (A x + B x)) / (Fintype.card (LongCodePoint q R) : ℝ) := by
            rw [Finset.mul_sum]
      _ =
        (c * ((∑ x : LongCodePoint q R, A x) + ∑ x : LongCodePoint q R, B x)) /
          (Fintype.card (LongCodePoint q R) : ℝ) := by
            rw [Finset.sum_add_distrib]
      _ =
        c * ((∑ x : LongCodePoint q R, A x) / (Fintype.card (LongCodePoint q R) : ℝ) +
          (∑ x : LongCodePoint q R, B x) / (Fintype.card (LongCodePoint q R) : ℝ)) := by
            ring
      _ = c * (Probability.avg A + Probability.avg B) := by
            rfl
  refine le_trans (Probability.abs_avg_le_avg_abs _) ?_
  refine le_trans
    (Probability.avg_le_avg
      (α := LongCodePoint q R)
      (f := fun x =>
        |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d i h Ψ x y)|)
      (g := fun x => c * (A x + B x))
      (fun x => by
      let G := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        M * ((1 : ℝ) / 6) *
          (longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y +
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y)
      have hG_int :
          Integrable G (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
        dsimp [G]
        exact ((integrable_longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x).add
            (integrable_longCodePaperRealChainGaussianCubicMajorant
              (q := q) (R := R) γ d i h x)).const_mul
              (M * ((1 : ℝ) / 6))
      have hx :
          |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                longCodePaperRealChainDiscreteEval
                  (q := q) (R := R) γ d i h Ψ x y -
                longCodePaperRealChainGaussianEval
                  (q := q) (R := R) γ d i h Ψ x y)|
            ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) G := by
        refine abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_
        intro y
        dsimp [G]
        exact abs_longCodePaperRealChainCommonApprox_le
          (q := q) (R := R) γ d i h Ψ M hΨ x y
      calc
        |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d i h Ψ x y)|
          ≤
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) G := hx
        _ =
          M * ((1 : ℝ) / 6) *
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x y) +
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d i h x y)) := by
              have hdisc_int :=
                integrable_longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x
              have hgauss_int :=
                integrable_longCodePaperRealChainGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x
              let F := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x y
              let H := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealChainGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x y
              let c : ℝ := M * ((1 : ℝ) / 6)
              have hG_eq : G = fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                  (F y + H y) * c := by
                funext y
                dsimp [G, F, H, c]
                ring
              have hsum_mean :
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => F y + H y)
                    =
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) F
                    +
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) H := by
                let μ := Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
                change (∫ y, F y + H y ∂ μ) = (∫ y, F y ∂ μ) + ∫ y, H y ∂ μ
                exact MeasureTheory.integral_add hdisc_int hgauss_int
              have hmul_mean :
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => (F y + H y) * c)
                    =
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => F y + H y) * c := by
                let μ := Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
                change (∫ y, (F y + H y) * c ∂ μ) = (∫ y, F y + H y ∂ μ) * c
                exact MeasureTheory.integral_mul_const
                  (μ := μ) (r := c) (f := fun y => F y + H y)
              rw [hG_eq]
              rw [hmul_mean, hsum_mean]
              ring)) ?_
  exact le_of_eq (by simpa [A, B, c] using havg_majorant)

/--
Known false downstream route:
the explicit-witness and paper-bound wrappers below package a stronger claim than the honest
corrected real-chain `A1` theorem. They are kept for comparison/debugging, but the active
real-chain witness path imports `LongCodeMOOPaperRealChainAveragedBasic` instead.
-/
theorem mooUniformQarySingleSwapAtExplicitWitness_of_realChainData
    {q : ℕ} [NeZero q]
    (hend : MooUniformQaryPaperRealChainEndpoint q)
    (hrealize : MooUniformQaryPaperRealChainIncrementRealization q)
    (hdisc3 : MooUniformQaryPaperRealChainDiscreteCubicBound q)
    (hgauss3 : MooUniformQaryPaperRealChainGaussianCubicBound q) :
    MooUniformQarySingleSwapAtExplicitWitness q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  let G : ℕ → ℝ := longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ
  let B : ℕ → ℝ := fun k =>
    if hk : k < R then
      (8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))
    else 0
  refine ⟨G, B, ?_, ?_, ?_, ?_⟩
  · change longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ 0 =
      Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x))
    exact longCodePaperRealChainTestAverage_zero
      (q := q) (R := R) γ d h Ψ
  · change longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ R =
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z => Ψ (longCodeCanonicalGaussianPoly (q := q) (R := R) d h z))
    exact hend γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ
  · intro k hk
    rw [show G (k + 1) - G k =
        longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ (k + 1) -
          longCodePaperRealChainTestAverage (q := q) (R := R) γ d h Ψ k by rfl]
    rw [hrealize γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 ⟨k, hk⟩]
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))|
        =
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                (fun y =>
                  longCodePaperRealChainDiscreteEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                  longCodePaperRealChainGaussianEval
                    (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))| := by
            have hpoint_neg :
                (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y))
                  =
                (fun x : LongCodePoint q R =>
                  -Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
                    (fun y =>
                      longCodePaperRealChainDiscreteEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y -
                      longCodePaperRealChainGaussianEval
                        (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ x y)) := by
              funext x
              rw [Gaussian.gaussianMean_eq_of_pointwise]
              · unfold Gaussian.gaussianMean gaussianMean
                rw [MeasureTheory.integral_neg]
              · intro y
                ring
            rw [hpoint_neg]
            unfold Probability.avg
            simp [Finset.sum_neg_distrib, div_eq_mul_inv, mul_comm, abs_neg]
      _ ≤
        M * ((1 : ℝ) / 6) * (
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y)) +
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d ⟨k, hk⟩ h x y))) := by
            exact abs_avg_longCodePaperRealChainCommonApprox_le
              (q := q) (R := R) γ d ⟨k, hk⟩ h Ψ M hC3
      _ ≤
        M * ((1 : ℝ) / 6) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ)) +
           (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h ⟨k, hk⟩ ^ (3 / 2 : ℝ))) := by
            have hdisc :=
              hdisc3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hgauss :=
              hgauss3 γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf ⟨k, hk⟩
            have hsum := add_le_add hdisc hgauss
            have hfac : 0 ≤ M * ((1 : ℝ) / 6) := by
              have hM : 0 ≤ M := mooUniformThirdDerivBound_nonneg hC3
              positivity
            exact mul_le_mul_of_nonneg_left hsum hfac
      _ = M * ((1 : ℝ) / 3) * B k := by
          simp [B, hk]
          ring
  · intro k hk
    simp [B, hk]

/-!
The stronger paper-bound wrapper is intentionally not exported from the real-chain data.

The paper-bound interface asks for a stability comparison that does not follow from
`MooUniformQarySingleSwapAtExplicitWitness q` alone. Moreover, the explicit-canonical endpoint
identification is not supplied by the corrected real-basis chain. Its primitive witness route
uses the averaged comparisons in `UniqueGames.LongCodeMOO.RealChain.AveragedBasic`.
-/

end

end UniqueGames.ConstantRegime.PaperChainAveragedLegacy
