import UniqueGames.LongCodeMOO.Smoothed.InfluenceTail
import UniqueGames.LongCodeMOO.Zeta.TruncationDeterministic
import UniqueGames.LongCode.PermutationFourier

/-!
# Influence bounds for smoothed functions under coordinate permutations

When the one-coordinate replacement theorem is applied to smoothed bounded functions, the
hypotheses are on the influences `longCodeWeightedInfluence (lam^2) h i =
∑_{α i ≠ 0} lam^{2|α|} |ĥ(α)|^2` of the smoothed function, while the given bounds are on the
low-degree influences of the original one. `UniqueGames.LongCodeMOO.Smoothed.InfluenceTail`
bounds the former by the latter plus the tail `lam^{2(d+1)}`. This file proves that weighted
influences are covariant under a permutation of the coordinates, that the property "no
coordinate has large low-degree influence in both `f` and `g ∘ π`" passes to the smoothed
influences up to this tail, and that the sum of the smoothed influences is at most
`(d + R · lam^{2(d+1)}) · Var h`, hence at most `d + R · lam^{2(d+1)}` for a `[0, 1]`-valued
function.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Weighted influences are covariant under a permutation `π` of the coordinates: the influence of
`i` in the permuted function `longCodePermuteRealFunc π h` is the influence of `π i` in `h`. -/
theorem longCodeWeightedInfluence_permute
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (ρ : ℝ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeWeightedInfluence (q := q) (R := R) ρ
        (longCodePermuteRealFunc (q := q) (R := R) π h) i
      =
    longCodeWeightedInfluence (q := q) (R := R) ρ h (π i) := by
  classical
  unfold longCodeWeightedInfluence
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => α i ≠ 0
  let t : Finset (LongCodePoint q R) :=
    Finset.univ.filter fun α : LongCodePoint q R => α (π i) ≠ 0
  show Finset.sum s
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq
            (longCodeFourierCoeffReal (q := q) (R := R)
              (longCodePermuteRealFunc (q := q) (R := R) π h) α))
    =
    Finset.sum t
      (fun α =>
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  refine Finset.sum_bijective
    (longCodePermuteFreq (q := q) (R := R) π.symm)
    (longCodePermuteFreq_bijective (q := q) (R := R) π.symm)
    ?_ ?_
  · intro α
    constructor
    · intro hα
      simp [s, t, longCodePermuteFreq] at hα ⊢
      exact hα
    · intro hα
      simp [s, t, longCodePermuteFreq] at hα ⊢
      exact hα
  · intro α _hα
    simp [longCodeFourierCoeffReal_permute, longCodeDegree_permuteFreq]

/--
For `0 ≤ lam ≤ 1` and `[0, 1]`-valued `f`, `g`: if at coordinate `i` the smaller of the
degree-`≤ d` influences of `f` at `i` and of `g` at `π i` is at most `τ`, then the smaller of the
smoothed influences of `f` and of the permuted function `longCodePermuteRealFunc π g` at `i` is
at most `τ + lam^{2(d+1)}`.
-/
theorem min_longCodeWeightedInfluence_transport_le_tau_add_lamTail_of_noCommon_unitInterval
    {q R : ℕ} [NeZero q] {lam τ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) (i : Fin R)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hno :
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
          ≤ τ) :
    min
      (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) f i)
      (longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2)
        (longCodePermuteRealFunc (q := q) (R := R) π g) i)
        ≤ τ + lam ^ (2 * (d + 1)) := by
  have hno_perm :
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d
          (longCodePermuteRealFunc (q := q) (R := R) π g) i)
          ≤ τ := by
    rwa [longCodeLowDegreeInfluence_permute (q := q) (R := R) π d g i]
  exact
    min_longCodeWeightedInfluence_le_tau_add_lamTail_of_noCommon_unitInterval
      (q := q) (R := R) hlam0 hlam1 d f
      (longCodePermuteRealFunc (q := q) (R := R) π g) i
      hf0 hf1
      (longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0)
      (longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1)
      hno_perm

/--
For `0 ≤ lam ≤ 1`, the sum over all coordinates of the smoothed influences of `h` is at most
`(d + R · lam^{2(d+1)}) · Var h`.
-/
theorem sum_longCodeWeightedInfluence_le_degree_mul_variance_add_card_lamTail_mul_variance
    {q R : ℕ} [NeZero q] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) :
    (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
      ≤
    ((d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1))) * longCodeVariance h := by
  have hρ0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hρ1 : lam ^ 2 ≤ 1 := by nlinarith
  have hpoint :
      ∀ i : Fin R,
        longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i
          ≤
        longCodeLowDegreeInfluence (q := q) (R := R) d h i +
          lam ^ (2 * (d + 1)) * longCodeVariance h := by
    intro i
    have htail :=
      longCodeWeightedInfluence_le_lowDegreeInfluence_add_powTail_mul_variance
        (q := q) (R := R) (ρ := lam ^ 2) hρ0 hρ1 d h i
    simpa [pow_mul] using htail
  have hsum_point :
      (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
        ≤
      ∑ i : Fin R,
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i +
          lam ^ (2 * (d + 1)) * longCodeVariance h) := by
    exact Finset.sum_le_sum fun i _hi => hpoint i
  have hlow :
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i)
        ≤ (d : ℝ) * longCodeVariance h :=
    sum_longCodeLowDegreeInfluence_le (q := q) (R := R) d h
  calc
    (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
        ≤
      ∑ i : Fin R,
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i +
          lam ^ (2 * (d + 1)) * longCodeVariance h) := hsum_point
    _ =
      (∑ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i) +
        (R : ℝ) * (lam ^ (2 * (d + 1)) * longCodeVariance h) := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤
      (d : ℝ) * longCodeVariance h +
        (R : ℝ) * (lam ^ (2 * (d + 1)) * longCodeVariance h) := by
          linarith
    _ =
      ((d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1))) * longCodeVariance h := by
          ring

/-- For `0 ≤ lam ≤ 1` and `[0, 1]`-valued `h`, the sum of the smoothed influences of `h` is at most
`d + R · lam^{2(d+1)}`. -/
theorem sum_longCodeWeightedInfluence_le_degree_add_card_lamTail_of_unitInterval
    {q R : ℕ} [NeZero q] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (∑ i : Fin R, longCodeWeightedInfluence (q := q) (R := R) (lam ^ 2) h i)
      ≤ (d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1)) := by
  have hbudget :=
    sum_longCodeWeightedInfluence_le_degree_mul_variance_add_card_lamTail_mul_variance
      (q := q) (R := R) hlam0 hlam1 d h
  have hvar :
      longCodeVariance h ≤ 1 :=
    longCodeVariance_le_one_of_unitInterval (q := q) (R := R) hh0 hh1
  have hcoef_nonneg :
      0 ≤ (d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1)) := by
    exact add_nonneg (Nat.cast_nonneg d)
      (mul_nonneg (Nat.cast_nonneg R) (pow_nonneg hlam0 _))
  have htail :
      ((d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1))) * longCodeVariance h
        ≤ (d : ℝ) + (R : ℝ) * lam ^ (2 * (d + 1)) := by
    simpa using mul_le_mul_of_nonneg_left hvar hcoef_nonneg
  exact hbudget.trans htail

end

end
end UniqueGames
