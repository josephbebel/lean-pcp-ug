import UniqueGames.LongCodeMOO.MixedPrefix.BlockHypercontractiveReduction
import UniqueGames.LongCodeMOO.MixedPrefix.WeightedMassReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.SecondMoment
import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ThirdMoment

/-!
# UniqueGames.ConstantRegime.MixedPrefix.Discrete.HypercontractiveReduction

The generic discrete block cubic bound already follows from the pointwise active fiber second
moment law.

For each fixed base point `x`, the active block along the `i`-fiber is just a function on
`ZMod q`, so the one-dimensional estimate

`E |g|^3 ≤ sqrt q * (E g^2)^(3/2)`

applies.  If the fiber second moment is actually constant in `x` and equal to the last-support
Fourier mass, averaging over `x` immediately yields the mixed-prefix discrete hypercontractive
bound.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem mooUniformQaryDiscreteBlockHypercontractive_of_activeFiberSecondMomentLaw
    {q : ℕ} [NeZero q]
    (hlaw : MooUniformQaryActiveFiberSecondMomentLaw q) :
    MooUniformQaryDiscreteBlockHypercontractive q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf k hk
  let i : Fin R := ⟨k, hk⟩
  let M : ℝ :=
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
      (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
  let g : LongCodePoint q R → LongCodeValue q → ℝ :=
    fun x a =>
      longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
        (Function.update x i a)
  have hfiber_sq :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q => (g x a) ^ (2 : ℕ)) = M := by
    intro x
    simpa [g, M, i] using
      hlaw γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk x
  have hcube_le :
      ∀ x : LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q => |g x a| ^ (3 : ℕ))
          ≤ Real.sqrt q * M ^ (3 / 2 : ℝ) := by
    intro x
    calc
      Probability.avg (fun a : LongCodeValue q => |g x a| ^ (3 : ℕ))
          ≤ Real.sqrt q * (Probability.avg (fun a : LongCodeValue q => (g x a) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) :=
        avg_abs_cube_le_sqrt_q_mul_avg_sq_rpow_threeHalves (q := q) (g x)
      _ = Real.sqrt q * M ^ (3 / 2 : ℝ) := by rw [hfiber_sq x]
  have hleft_eq :
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q => |g x a| ^ (3 : ℕ))) := by
    symm
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q => |g x a| ^ (3 : ℕ)))
          =
        Probability.avg (fun x : LongCodePoint q R => |g x (x i)| ^ (3 : ℕ)) := by
            simpa [g] using
              (avg_avg_update_eq_avg (q := q) (R := R) i
                (f := fun x : LongCodePoint q R => |g x (x i)| ^ (3 : ℕ)))
      _ =
        Probability.avg (fun x : LongCodePoint q R =>
          |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) γ d i h x)| ^ (3 : ℕ)) := by
            refine avg_congr ?_
            intro x
            simp [g, i, longCodeSmoothedLowDegreeLastCoordBlock]
  have hsq_eq :
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ (2 : ℕ)) = M := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ (2 : ℕ))
          =
        Probability.avg (fun x : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q => (g x a) ^ (2 : ℕ))) := by
            symm
            simpa [g, i] using
              (avg_avg_update_eq_avg (q := q) (R := R) i
                (f := fun x : LongCodePoint q R =>
                  (longCodeSmoothedLowDegreeLastCoordBlock
                    (q := q) (R := R) γ d i h x) ^ (2 : ℕ)))
      _ = Probability.avg (fun _x : LongCodePoint q R => M) := by
            refine avg_congr ?_
            intro x
            simp [hfiber_sq x]
      _ = M := by
            unfold Probability.avg
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            have hcard : ((Fintype.card (LongCodePoint q R) : ℕ) : ℝ) ≠ 0 := by
              have : Nonempty (LongCodePoint q R) := ⟨0⟩
              exact_mod_cast (Fintype.card_ne_zero (α := LongCodePoint q R))
            field_simp [hcard]
  have hM_nonneg : 0 ≤ M := by
    rw [← hsq_eq]
    exact Probability.avg_nonneg fun x => by positivity
  have hmain0 :
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
        ≤ Real.sqrt q * M ^ (3 / 2 : ℝ) := by
    rw [hleft_eq]
    calc
      Probability.avg (fun x : LongCodePoint q R => Probability.avg (fun a : LongCodeValue q => |g x a| ^ (3 : ℕ)))
        ≤ Probability.avg (fun _x : LongCodePoint q R => Real.sqrt q * M ^ (3 / 2 : ℝ)) := by
            exact Probability.avg_le_avg hcube_le
      _ = Real.sqrt q * M ^ (3 / 2 : ℝ) := by
            unfold Probability.avg
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            have hcard : ((Fintype.card (LongCodePoint q R) : ℕ) : ℝ) ≠ 0 := by
              have : Nonempty (LongCodePoint q R) := ⟨0⟩
              exact_mod_cast (Fintype.card_ne_zero (α := LongCodePoint q R))
            field_simp [hcard]
  by_cases hd : d = 0
  · have hM_zero : M = 0 := by
      subst hd
      unfold M
      refine Finset.sum_eq_zero ?_
      intro α hα
      have hpred : longCodeLastCoordBlockPred (q := q) 0 i α := (Finset.mem_filter.mp hα).2
      have hdeg_pos : 0 < longCodeDegree (q := q) α :=
        longCodeDegree_pos_of_ne_zero (q := q) (by
          intro hzero
          exact hpred.1 (by simp [hzero]))
      have hdeg_zero : longCodeDegree (q := q) α = 0 :=
        Nat.eq_zero_of_le_zero hpred.2.1
      simp [hdeg_zero] at hdeg_pos
    have hsq_zero :
        Probability.avg (fun x : LongCodePoint q R =>
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ (2 : ℕ)) = 0 := by
      rw [hsq_eq, hM_zero]
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
          ≤ Real.sqrt q * M ^ (3 / 2 : ℝ) := hmain0
      _ = 0 := by simp [hM_zero]
      _ = (8 * Real.sqrt q) ^ d *
            (Probability.avg (fun x : LongCodePoint q R =>
              (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
            rw [hsq_zero]
            simp
  · have hdpos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
    have hq0 : 0 ≤ (q : ℝ) := by positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
    have hbase1 : (1 : ℝ) ≤ 8 * Real.sqrt q := by
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt q := by
        have hq1 : (1 : ℝ) ≤ q := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
        nlinarith [Real.sq_sqrt hq0]
      nlinarith
    have hpow_ge_base : 8 * Real.sqrt q ≤ (8 * Real.sqrt q : ℝ) ^ d := by
      cases' d with d
      · cases hd rfl
      · calc
          8 * Real.sqrt q = (8 * Real.sqrt q : ℝ) * 1 := by ring
          _ ≤ (8 * Real.sqrt q : ℝ) * (8 * Real.sqrt q : ℝ) ^ d := by
                gcongr
                exact one_le_pow₀ (n := d) hbase1
          _ = (8 * Real.sqrt q : ℝ) ^ (Nat.succ d) := by
                rw [pow_succ']
    have hsqrt_le_pow : Real.sqrt q ≤ (8 * Real.sqrt q : ℝ) ^ d := by
      nlinarith
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
          (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
          ≤ Real.sqrt q * M ^ (3 / 2 : ℝ) := hmain0
      _ ≤ (8 * Real.sqrt q) ^ d * M ^ (3 / 2 : ℝ) := by
            gcongr
      _ = (8 * Real.sqrt q) ^ d *
            (Probability.avg (fun x : LongCodePoint q R =>
              (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
            rw [hsq_eq]

end

end UniqueGames.ConstantRegime
