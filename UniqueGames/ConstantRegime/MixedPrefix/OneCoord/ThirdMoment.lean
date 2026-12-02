import UniqueGames.ConstantRegime.MixedPrefix.OneCoord.AverageEndgame
import Gaussian.Linear.Moment
import UniqueGames.LongCodeMOO.MixedPrefix.OneCoord.Obstruction

/-!
# UniqueGames.ConstantRegime.MixedPrefix.OneCoord.ThirdMoment

Third-moment bounds in the one-coordinate support regime.

The discrete block is reduced to a one-dimensional function on `ZMod q`, so a coarse
`L∞`/`L²` estimate yields an
`L³` bound with constant `sqrt q`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

lemma avg_abs_cube_le_sqrt_q_mul_avg_sq_rpow_threeHalves
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℝ) :
    Probability.avg (fun a : LongCodeValue q => |f a| ^ (3 : ℕ))
      ≤
    Real.sqrt q * (Probability.avg (fun a : LongCodeValue q => (f a) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let A : ℝ := Probability.avg (fun a : LongCodeValue q => (f a) ^ (2 : ℕ))
  have hA0 : 0 ≤ A := by
    unfold A
    exact Probability.avg_nonneg fun a => by positivity
  have hcard :
      (Fintype.card (LongCodeValue q) : ℝ) = q := by
    simp [LongCodeValue, ZMod.card]
  have hsum :
      Finset.sum Finset.univ (fun a : LongCodeValue q => (f a) ^ (2 : ℕ)) = (q : ℝ) * A := by
    have hq_ne : (q : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne q)
    calc
      Finset.sum Finset.univ (fun a : LongCodeValue q => (f a) ^ (2 : ℕ))
          =
        ((Finset.sum Finset.univ (fun a : LongCodeValue q => (f a) ^ (2 : ℕ))) / (q : ℝ)) * q := by
            rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one]
      _ = (q : ℝ) * A := by
            unfold A Probability.avg
            rw [hcard]
            ring
  have hpoint :
      ∀ a : LongCodeValue q,
        |f a| ^ (3 : ℕ) ≤ Real.sqrt ((q : ℝ) * A) * (f a) ^ (2 : ℕ) := by
    intro a
    have hsq_le :
        (f a) ^ (2 : ℕ) ≤ Finset.sum Finset.univ (fun b : LongCodeValue q => (f b) ^ (2 : ℕ)) := by
      exact Finset.single_le_sum
        (f := fun b : LongCodeValue q => (f b) ^ (2 : ℕ))
        (by intro b hb; positivity)
        (Finset.mem_univ a)
    have hsq_le' :
        (f a) ^ (2 : ℕ) ≤ (q : ℝ) * A := by
      calc
        (f a) ^ (2 : ℕ)
            ≤ Finset.sum Finset.univ (fun b : LongCodeValue q => (f b) ^ (2 : ℕ)) := hsq_le
        _ = (q : ℝ) * A := hsum
    have habs_sq :
        |f a| ^ (2 : ℕ) ≤ (q : ℝ) * A := by
      simpa [sq_abs] using hsq_le'
    have hqA0 : 0 ≤ (q : ℝ) * A := by
      positivity
    have habs_le :
        |f a| ≤ Real.sqrt ((q : ℝ) * A) := by
      exact Real.abs_le_sqrt (by simpa [pow_two] using habs_sq)
    have hsq0 : 0 ≤ (f a) ^ (2 : ℕ) := by positivity
    calc
      |f a| ^ (3 : ℕ) = (f a) ^ (2 : ℕ) * |f a| := by
        rw [pow_succ, sq_abs]
      _ ≤ (f a) ^ (2 : ℕ) * Real.sqrt ((q : ℝ) * A) := by
        exact mul_le_mul_of_nonneg_left habs_le hsq0
      _ = Real.sqrt ((q : ℝ) * A) * (f a) ^ (2 : ℕ) := by
        ring
  calc
    Probability.avg (fun a : LongCodeValue q => |f a| ^ (3 : ℕ))
        ≤
      Probability.avg (fun a : LongCodeValue q => Real.sqrt ((q : ℝ) * A) * (f a) ^ (2 : ℕ)) := by
          exact Slice.avg_le_avg_of_mono (fun a _ => hpoint a)
    _ = A * Real.sqrt ((q : ℝ) * A) := by
          calc
            Probability.avg (fun a : LongCodeValue q => Real.sqrt ((q : ℝ) * A) * (f a) ^ (2 : ℕ))
                = Real.sqrt ((q : ℝ) * A) *
                    Probability.avg (fun a : LongCodeValue q => (f a) ^ (2 : ℕ)) := by
                    simpa using
                      (Probability.avg_mul_left
                        (c := Real.sqrt ((q : ℝ) * A))
                        (f := fun a : LongCodeValue q => (f a) ^ (2 : ℕ)))
            _ = A * Real.sqrt ((q : ℝ) * A) := by
                  ring
    _ = Real.sqrt q * A ^ (3 / 2 : ℝ) := by
          have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
          have hAhalf :
              A ^ (3 / 2 : ℝ) = A * Real.sqrt A := by
            by_cases hA : A = 0
            · simp [hA]
            · have hApos : 0 < A := lt_of_le_of_ne hA0 (show 0 ≠ A by simpa [eq_comm] using hA)
              rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hApos]
              rw [Real.rpow_one, Real.sqrt_eq_rpow]
          rw [Real.sqrt_mul hq0 A, hAhalf]
          ring

lemma longCodeLowDegreeInfluence_zero
    {q R : ℕ} [NeZero q] (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeLowDegreeInfluence (q := q) (R := R) 0 h i = 0 := by
  unfold longCodeLowDegreeInfluence
  refine Finset.sum_eq_zero ?_
  intro α hα
  have hmem := Finset.mem_filter.mp hα
  have hi : α i ≠ 0 := hmem.2.1
  have hdeg : longCodeDegree (q := q) α ≤ 0 := hmem.2.2
  have hdeg0 : longCodeDegree (q := q) α = 0 := le_antisymm hdeg (Nat.zero_le _)
  have hineq : 1 ≤ longCodeDegree (q := q) α := by
    have hisupp : i ∈ longCodeSupport (q := q) α := by
      simp [longCodeSupport, hi]
    have hpos : 0 < (longCodeSupport (q := q) α).card := Finset.card_pos.mpr ⟨i, hisupp⟩
    simpa [longCodeDegree] using hpos
  omega

theorem avg_abs_re_smoothedLowDegreeLastCoordBlockC_pow_three_le_sqrt_q_mul_influence_rpow_threeHalves
    {q R : ℕ} [NeZero q]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (hsupp :
      ∀ β : LongCodePoint q R,
        longCodeFourierCoeffReal (q := q) (R := R) h β ≠ 0 →
        longCodeDegree (q := q) β ≤ d →
        ∀ i j : Fin R,
          β i ≠ 0 →
          i ≠ j →
          β j = 0) :
    Probability.avg (fun x : LongCodePoint q R =>
      |Complex.re
        (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
      ≤
    Real.sqrt q * (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
  let g : LongCodeValue q → ℝ := fun a =>
    longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h (Function.update 0 i a)
  have hfiber :
      Probability.avg (fun a : LongCodeValue q => |g a| ^ (3 : ℕ))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        |Complex.re
          (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)| ^ (3 : ℕ)) := by
    have hconst :
        ∀ y : LongCodePoint q R,
          Probability.avg (fun a : LongCodeValue q =>
            |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
              (Function.update y i a)| ^ (3 : ℕ))
            =
          Probability.avg (fun a : LongCodeValue q =>
            |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
              (Function.update 0 i a)| ^ (3 : ℕ)) := by
      intro y
      refine Probability.avg_eq_of_const ?_
      intro a
      have hxy :
          (Function.update y i a) i = (Function.update (0 : LongCodePoint q R) i a) i := by
        simp
      rw [longCodeSmoothedLowDegreeLastCoordBlock_eq_of_same_coord_of_lowDegreeOneCoordSupport
        (q := q) (R := R) γ d i h hsupp hxy]
    calc
      Probability.avg (fun a : LongCodeValue q => |g a| ^ (3 : ℕ))
          =
        Probability.avg (fun y : LongCodePoint q R =>
          Probability.avg (fun a : LongCodeValue q =>
            |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
              (Function.update y i a)| ^ (3 : ℕ))) := by
            symm
            have havg :
                Probability.avg
                  (fun y : LongCodePoint q R =>
                    Probability.avg (fun a : LongCodeValue q =>
                      |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h
                        (Function.update y i a)| ^ (3 : ℕ)))
                  =
                Probability.avg (fun _ : LongCodePoint q R =>
                    Probability.avg (fun a : LongCodeValue q => |g a| ^ (3 : ℕ))) := by
              exact avg_congr (fun y => by simpa [g] using hconst y)
            rw [havg, avg_const]
      _ =
        Probability.avg (fun x : LongCodePoint q R =>
          |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x| ^ (3 : ℕ)) := by
            rw [avg_avg_update_eq_avg (q := q) (R := R) i
              (f := fun x : LongCodePoint q R =>
                |longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d i h x| ^ (3 : ℕ))]
      _ =
        Probability.avg (fun x : LongCodePoint q R =>
          |Complex.re
            (longCodeSmoothedLowDegreeLastCoordBlockC (q := q) (R := R) γ d i h x)| ^ (3 : ℕ)) := by
            rfl
  have hlocal :=
    avg_abs_cube_le_sqrt_q_mul_avg_sq_rpow_threeHalves (q := q) g
  have hsq_le :
      Probability.avg (fun a : LongCodeValue q => (g a) ^ (2 : ℕ))
        ≤
      longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
    calc
      Probability.avg (fun a : LongCodeValue q => (g a) ^ (2 : ℕ))
          ≤
        Finset.sum
          (Finset.univ.filter
            (fun α : LongCodePoint q R => longCodeLastCoordBlockPred (q := q) d i α))
          (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
              simpa [g] using
                activeFiberSecondMoment_le_lastCoordMass_of_lowDegreeOneCoordSupport
                  (q := q) (R := R) hγ0 hγ1 d i h hsupp 0
      _ = longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
              symm
              exact longCodeLowDegreeInfluence_eq_lastCoordMass_of_lowDegreeOneCoordSupport
                (q := q) (R := R) d i h hsupp
  have hI0 :
      0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
    longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      |Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
        (q := q) (R := R) γ d i h x)| ^ (3 : ℕ))
        =
      Probability.avg (fun a : LongCodeValue q => |g a| ^ (3 : ℕ)) := by
          rw [hfiber]
    _ ≤ Real.sqrt q * (Probability.avg (fun a : LongCodeValue q => (g a) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) :=
      hlocal
    _ ≤ Real.sqrt q * (longCodeLowDegreeInfluence (q := q) (R := R) d h i) ^ (3 / 2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow
              (by exact Probability.avg_nonneg fun a => by positivity)
              hsq_le
              (by positivity))
            (Real.sqrt_nonneg _)

end

end UniqueGames.ConstantRegime
