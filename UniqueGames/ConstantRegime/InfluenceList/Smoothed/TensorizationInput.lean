import UniqueGames.InfluenceList.Replacement.Tensorization
import UniqueGames.LongCodeMOO.Smoothed.InfluenceBudget
import UniqueGames.LongCodeMOO.Smoothed.SmoothingVariance

/-!
# UniqueGames.ConstantRegime.InfluenceList.Smoothed.TensorizationInput

Finite tensorization input for the smoothed bounded-function route.

The paper uses smoothed bounded endpoints: martingale increments have total
variance budget at most one, while each increment is dominated by the full
smoothed coordinate influence.  The no-common low-degree hypothesis then gives
the `sqrt (tau + lambda^(2(d+1)))` common-influence error.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Smoothed long-code no-common influence gives the finite common-influence
summation estimate for any martingale-increment profiles dominated by the full
smoothed coordinate influences and having total budget at most one.
-/
theorem sum_commonInfluenceStepError_le_two_sqrt_of_smoothedLongCodeNoCommon
    {q R : ℕ} [NeZero q] {lam τ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hα_nonneg : ∀ k, k < R → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < R → 0 ≤ β k)
    (hαsum : (Finset.range R).sum (fun k => α k) ≤ 1)
    (hβsum : (Finset.range R).sum (fun k => β k) ≤ 1)
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        α k ≤
          longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        β k ≤
          longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2)
            (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ) :
    ((Finset.range R).sum (fun k => commonInfluenceStepError α β k))
      ≤ 2 * Real.sqrt (τ + lam ^ (2 * (d + 1))) := by
  have hmin :
      ∀ k, k < R →
        min (α k) (β k) ≤ τ + lam ^ (2 * (d + 1)) := by
    intro k hk
    let i : Fin R := ⟨k, hk⟩
    have hweighted :
        min
          (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i)
          (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2)
            (longCodePermuteRealFunc (q := q) (R := R) π g) i)
            ≤ τ + lam ^ (2 * (d + 1)) :=
      min_longCodeWeightedInfluence_transport_le_tau_add_lamTail_of_noCommon_unitInterval
        (q := q) (R := R) hlam0 hlam1 d π f g i hf0 hf1 hg0 hg1 (hno i)
    have hdom :
        min (α k) (β k) ≤
          min
            (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i)
            (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2)
              (longCodePermuteRealFunc (q := q) (R := R) π g) i) :=
      min_le_min (hα_dom k hk) (hβ_dom k hk)
    exact hdom.trans hweighted
  have hsum :=
    sum_commonInfluenceStepError_le_two_mul_budget_mul_sqrt
      R α β (τ := τ + lam ^ (2 * (d + 1))) (B := 1)
      hα_nonneg hβ_nonneg hmin hαsum hβsum
  simpa using hsum

/--
Same smoothed tensorization input, but with the paper's natural martingale
budget: the sum of increment variances is bounded by the variance of the
smoothed endpoint.  Noise variance contraction then supplies the `≤ 1` budget.
-/
theorem sum_commonInfluenceStepError_le_two_sqrt_of_smoothedLongCodeNoCommon_noiseBudget
    {q R : ℕ} [NeZero q] {lam τ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hα_nonneg : ∀ k, k < R → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < R → 0 ≤ β k)
    (hαsum :
      (Finset.range R).sum (fun k => α k)
        ≤ longCodeVariance (longCodeNoise (q := q) (R := R) lam f))
    (hβsum :
      (Finset.range R).sum (fun k => β k)
        ≤
      longCodeVariance
        (longCodeNoise (q := q) (R := R) lam
          (longCodePermuteRealFunc (q := q) (R := R) π g)))
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        α k ≤
          longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        β k ≤
          longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2)
            (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ) :
    ((Finset.range R).sum (fun k => commonInfluenceStepError α β k))
      ≤ 2 * Real.sqrt (τ + lam ^ (2 * (d + 1))) := by
  have hαsum_one :
      (Finset.range R).sum (fun k => α k) ≤ 1 :=
    hαsum.trans
      (longCodeVariance_noise_le_one_of_unitInterval
        (q := q) (R := R) hlam0 hlam1 hf0 hf1)
  have hβsum_one :
      (Finset.range R).sum (fun k => β k) ≤ 1 := by
    have hvar :
        longCodeVariance
            (longCodeNoise (q := q) (R := R) lam
              (longCodePermuteRealFunc (q := q) (R := R) π g))
          ≤ 1 :=
      longCodeVariance_noise_le_one_of_unitInterval
        (q := q) (R := R) hlam0 hlam1
        (h := longCodePermuteRealFunc (q := q) (R := R) π g)
        (longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0)
        (longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1)
    exact hβsum.trans hvar
  exact
    sum_commonInfluenceStepError_le_two_sqrt_of_smoothedLongCodeNoCommon
      (q := q) (R := R) hlam0 hlam1 d π f g α β
      hf0 hf1 hg0 hg1 hα_nonneg hβ_nonneg hαsum_one hβsum_one
      hα_dom hβ_dom hno

end

end UniqueGames.ConstantRegime
