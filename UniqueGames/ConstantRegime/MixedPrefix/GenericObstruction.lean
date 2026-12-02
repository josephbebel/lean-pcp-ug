import UniqueGames.ConstantRegime.MixedPrefix.FutureUnsmoothedReduction
import UniqueGames.LongCodeMOO.MixedPrefix.WeightedMassReduction
import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock
import UniqueGames.LongCodeMOO.Smoothed.LastCoordBlock
import UniqueGames.ConstantRegime.Coordinates.Direct.SecondMoment

/-!
# UniqueGames.ConstantRegime.MixedPrefix.GenericObstruction

Consequences of combining the future-support condition with the active fiber-second-moment law.

Once future low-degree Fourier mass has no backward support, every active low-degree frequency is
already a last-support frequency.  This identifies ordinary influence with last-support mass.
Combined with the pointwise active fiber-second-moment law, this yields a strong obstruction:
for `0 < γ < 1`, the active last-support mass must vanish.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

lemma longCodeLastCoordBlockPred_of_noBackSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hfuture :
      ∀ j : Fin R,
        i.1 < j.1 →
        ∀ β : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
          β j ≠ 0 →
          longCodeDegree (q := q) β ≤ d →
          β i = 0)
    {β : LongCodePoint q R}
    (hβcoeff : longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0)
    (hβi : β i ≠ 0)
    (hβdeg : longCodeDegree (q := q) β ≤ d) :
    longCodeLastCoordBlockPred (q := q) d i β := by
  refine ⟨hβi, hβdeg, ?_⟩
  intro j hij
  by_contra hβj
  exact hβi (hfuture j hij β hβcoeff hβj hβdeg)

theorem longCodeLowDegreeInfluence_eq_lastCoordMass_of_noBackSupport
    {q R : ℕ} [NeZero q]
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hfuture :
      ∀ j : Fin R,
        i.1 < j.1 →
        ∀ β : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
          β j ≠ 0 →
          longCodeDegree (q := q) β ≤ d →
          β i = 0) :
    longCodeLowDegreeInfluence (q := q) (R := R) d h i
      =
    ∑ α ∈ Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
  let T : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α)
  have hsub : T ⊆ S := by
    intro α hα
    simp only [T, S, Finset.mem_filter] at hα ⊢
    exact ⟨by simp, (hα.2).1, (hα.2).2.1⟩
  have hsum :
      ∑ α ∈ T, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
        =
      ∑ α ∈ S, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
    refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
    · intro α hα
      rcases Finset.mem_sdiff.mp hα with ⟨hαS, hαT⟩
      have hαi : α i ≠ 0 := (Finset.mem_filter.mp hαS).2.1
      have hαdeg : longCodeDegree (q := q) α ≤ d := (Finset.mem_filter.mp hαS).2.2
      have hcoeff : longCodeFourierCoeffReal (q := q) (R := R) h α = 0 := by
        by_contra hcoeff
        have hpred : longCodeLastCoordBlockPred (q := q) d i α :=
          longCodeLastCoordBlockPred_of_noBackSupport
            (q := q) (R := R) d i h hfuture hcoeff hαi hαdeg
        exact hαT (by simp [T, hpred])
      simp [hcoeff]
    · intro α hα
      rfl
  unfold longCodeLowDegreeInfluence
  change
    (∑ α ∈ S, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
      =
    ∑ α ∈ T, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  exact hsum.symm

theorem longCodeLowDegreeWeightedInfluence_le_mul_lastCoordMass_of_noBackSupport
    {q R : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hfuture :
      ∀ j : Fin R,
        i.1 < j.1 →
        ∀ β : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
          β j ≠ 0 →
          longCodeDegree (q := q) β ≤ d →
          β i = 0) :
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
      ≤
    ρ *
      ∑ α ∈ Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  classical
  let S : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d)
  let T : Finset (LongCodePoint q R) :=
    Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α)
  have hsub : T ⊆ S := by
    intro α hα
    have hpred : longCodeLastCoordBlockPred (q := q) d i α := (Finset.mem_filter.mp hα).2
    simp only [S, Finset.mem_filter]
    exact ⟨by simp, hpred.1, hpred.2.1⟩
  have hrepr :
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
        =
      ∑ α ∈ T,
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
    have hsum :
        ∑ α ∈ T,
          ρ ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
          =
        ∑ α ∈ S,
          ρ ^ longCodeDegree (q := q) α *
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
      refine Finset.sum_subset_zero_on_sdiff hsub ?_ ?_
      · intro α hα
        rcases Finset.mem_sdiff.mp hα with ⟨hαS, hαT⟩
        have hαi : α i ≠ 0 := (Finset.mem_filter.mp hαS).2.1
        have hαdeg : longCodeDegree (q := q) α ≤ d := (Finset.mem_filter.mp hαS).2.2
        have hcoeff : longCodeFourierCoeffReal (q := q) (R := R) h α = 0 := by
          by_contra hcoeff
          have hpred : longCodeLastCoordBlockPred (q := q) d i α :=
            longCodeLastCoordBlockPred_of_noBackSupport
              (q := q) (R := R) d i h hfuture hcoeff hαi hαdeg
          exact hαT (by simp [T, hpred])
        simp [hcoeff]
      · intro α hα
        rfl
    unfold longCodeLowDegreeWeightedInfluence
    change
      (∑ α ∈ S,
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        =
      ∑ α ∈ T,
        ρ ^ longCodeDegree (q := q) α *
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
    exact hsum.symm
  rw [hrepr]
  calc
    ∑ α ∈ T,
      ρ ^ longCodeDegree (q := q) α * Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
      ≤
    ∑ α ∈ T,
      ρ * Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
        refine Finset.sum_le_sum ?_
        intro α hα
        have hpred : longCodeLastCoordBlockPred (q := q) d i α := (Finset.mem_filter.mp hα).2
        have hdeg_pos : 1 ≤ longCodeDegree (q := q) α := by
          exact Nat.succ_le_of_lt (longCodeDegree_pos_of_ne_zero (q := q) (by
            intro hzero
            exact hpred.1 (by simp [hzero])))
        have hpow_le_of_pos :
            ∀ n : ℕ, 1 ≤ n → ρ ^ n ≤ ρ := by
          intro n hn
          cases n with
          | zero =>
              cases hn
          | succ m =>
              have hone : ρ ^ m ≤ 1 := pow_le_one₀ hρ0 hρ1
              calc
                ρ ^ Nat.succ m = ρ * ρ ^ m := by rw [pow_succ']
                _ ≤ ρ * 1 := by
                    exact mul_le_mul_of_nonneg_left hone hρ0
                _ = ρ := by ring
        have hpow_le : ρ ^ longCodeDegree (q := q) α ≤ ρ := by
          exact hpow_le_of_pos (longCodeDegree (q := q) α) hdeg_pos
        exact mul_le_mul_of_nonneg_right hpow_le (Complex.normSq_nonneg _)
    _ = ρ * ∑ α ∈ T, Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
        rw [Finset.mul_sum]

lemma lastCoordMass_nonneg
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    0 ≤
      ∑ α ∈ Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  exact Finset.sum_nonneg fun α hα => Complex.normSq_nonneg _

theorem longCodeLastCoordMass_eq_zero_of_noBackSupport_and_activeFiberLaw
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hfuture :
      ∀ j : Fin R,
        i.1 < j.1 →
        ∀ β : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
          β j ≠ 0 →
          longCodeDegree (q := q) β ≤ d →
          β i = 0)
    (hlaw :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)
          =
        ∑ α ∈ Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) :
    ∑ α ∈ Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) = 0 := by
  let M : ℝ :=
    ∑ α ∈ Finset.univ.filter
      (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)
  have havg_sq :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2) = M := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)) := by
            symm
            simpa using
              (avg_avg_update_eq_avg (q := q) (R := R) i
                (f := fun x : LongCodePoint q R =>
                  (longCodeSmoothedLowDegreeLastCoordBlock
                    (q := q) (R := R) γ d i h x) ^ 2))
      _ = Probability.avg (fun _x : LongCodePoint q R => M) := by
            refine avg_congr ?_
            intro x
            simp [M, hlaw x]
      _ = M := by
            unfold Probability.avg
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            have hcard : ((Fintype.card (LongCodePoint q R) : ℕ) : ℝ) ≠ 0 := by
              have : Nonempty (LongCodePoint q R) := ⟨0⟩
              exact_mod_cast (Fintype.card_ne_zero (α := LongCodePoint q R))
            field_simp [hcard]
  have hsq_le :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
        ≤ longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    exact avg_sq_longCodeSmoothedLowDegreeLastCoordBlock_le_weightedInfluence
      (q := q) (R := R) γ d i h
  have hweight_le :
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i
        ≤ ((1 - γ) ^ 2) * M := by
    simpa [M] using
      longCodeLowDegreeWeightedInfluence_le_mul_lastCoordMass_of_noBackSupport
        (q := q) (R := R) (hρ0 := by positivity) (hρ1 := by
          have hsub : 0 ≤ 1 - γ := by linarith
          nlinarith)
        d i h hfuture
  have hM_nonneg : 0 ≤ M := lastCoordMass_nonneg (q := q) (R := R) d i h
  have hweight_lt_one : (1 - γ) ^ 2 < 1 := by
    have hsub_pos : 0 < 1 - γ := by linarith
    have hsub_lt : 1 - γ < 1 := by linarith
    nlinarith
  rw [havg_sq] at hsq_le
  have : M ≤ ((1 - γ) ^ 2) * M := le_trans hsq_le hweight_le
  nlinarith

theorem longCodeLowDegreeInfluence_eq_zero_of_noBackSupport_and_activeFiberLaw
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hfuture :
      ∀ j : Fin R,
        i.1 < j.1 →
        ∀ β : LongCodePoint q R,
          longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
          β j ≠ 0 →
          longCodeDegree (q := q) β ≤ d →
          β i = 0)
    (hlaw :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)
          =
        ∑ α ∈ Finset.univ.filter
          (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α),
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) :
    longCodeLowDegreeInfluence (q := q) (R := R) d h i = 0 := by
  rw [longCodeLowDegreeInfluence_eq_lastCoordMass_of_noBackSupport (q := q) (R := R) d i h hfuture]
  exact longCodeLastCoordMass_eq_zero_of_noBackSupport_and_activeFiberLaw
    (q := q) (R := R) hγ0 hγ1 d i h hfuture hlaw

theorem longCodeLowDegreeInfluence_eq_zero_of_futureLowDegreeNoBackSupport_and_activeFiberSecondMomentLaw
    {q : ℕ} [NeZero q] {γ : ℝ}
    (hfuture : MooUniformQaryFutureLowDegreeNoBackSupport q)
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {R : ℕ} [NeZero R] (d : ℕ) (τ : ℝ) (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    ∀ i : Fin R, longCodeLowDegreeInfluence (q := q) (R := R) d h i = 0 := by
  intro i
  exact
    longCodeLowDegreeInfluence_eq_zero_of_noBackSupport_and_activeFiberLaw
      (q := q) (R := R) hγ0 hγ1 d i h
      (fun j hij β hβcoeff hβj hβdeg =>
        hfuture γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i.1 i.2 j hij β hβcoeff hβj hβdeg)
      (fun x =>
        hlaw γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i.1 i.2 x)

end

end UniqueGames.ConstantRegime
