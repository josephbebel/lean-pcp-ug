import UniqueGames.RichGames.Section4.Balance
import UniqueGames.RichGames.Section4.LowDegreeReal
import UniqueGames.RichGames.Section4.PairPullback
import Slice.SymmetricGroup.ThreeToFive
import UniqueGames.RichGames.Section4.RestrictInfluence
import UniqueGames.RichGames.Section4.IndexSurgery
import UniqueGames.RichGames.Section4.ConditionedDegree
import UniqueGames.RichGames.Section4.Lemma411
import UniqueGames.RichGames.Section4.LocalAntiConcentration
import UniqueGames.RichGames.Section4.Lemma411ProductDegree
import UniqueGames.RichGames.Section4.CoordinateProjection
import Probability.Average.MomentInterpolation

/-!
# Long-code influence, restriction, and fourth-moment estimates
-/

namespace UniqueGames.RichGames
open Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

variable {m : ℕ} [NeZero m]

/-- An influence is at most the variance: `I_j[u] = ∑_{α_j ≠ 0} |û(α)|² ≤ ∑_{α ≠ 0} |û(α)|²`. -/
theorem longCodeInfluence_le_variance {R : ℕ} (u : LongCodeRealFunc m R) (j : Fin R) :
    longCodeInfluence u j ≤ longCodeVariance u := by
  classical
  rw [longCodeInfluence_eq, longCodeVariance_eq_sum_nonzero_fourierMass]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun α _ _ => Complex.normSq_nonneg _)
  intro α hα
  rw [Finset.mem_filter] at hα ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro h0
  exact hα.2 (by rw [h0]; rfl)

/-- A non-constant character has degree at least one. -/
theorem one_le_longCodeDegree {R : ℕ} {α : LongCodePoint m R} (h : α ≠ 0) :
    1 ≤ longCodeDegree (q := m) α := by
  classical
  have hex : ∃ i, α i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (funext hcon)
  obtain ⟨i, hi⟩ := hex
  rw [longCodeDegree, longCodeSupport]
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩

/-- **`Var[u] ≤ ∑_i I_i^{≤d}[u] + ‖u^{>d}‖₂²`.**  Every non-constant character of degree at most
`d` is counted at least once by the degree-`d` influences, and the rest is exactly the
high-degree Fourier mass.

This is the inequality that makes the small-`n` regime of Lemma 3.2 work: it turns the two
hypotheses of Lemma 3.2 into a bound on the variance. -/
theorem longCodeVariance_le_sum_lowDegreeInfluence_add {R : ℕ} (d : ℕ)
    (u : LongCodeRealFunc m R) :
    longCodeVariance u
      ≤ (∑ i : Fin R, longCodeLowDegreeInfluence d u i)
        + longCodeHighDegreeFourierMass d u := by
  classical
  set c : LongCodePoint m R → ℝ := fun α =>
    Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) u α) with hc
  have hcnn : ∀ α, 0 ≤ c α := fun α => Complex.normSq_nonneg _
  have hlow : ∑ i : Fin R, longCodeLowDegreeInfluence d u i
      = ∑ α : LongCodePoint m R,
          (if longCodeDegree (q := m) α ≤ d then (longCodeDegree (q := m) α : ℝ) * c α
            else 0) := by
    simp only [longCodeLowDegreeInfluence, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hd : longCodeDegree (q := m) α ≤ d
    · have hstep : ∀ i : Fin R,
          (if α i ≠ 0 ∧ longCodeDegree (q := m) α ≤ d then c α else 0)
            = (if α i ≠ 0 then c α else 0) := by
        intro i; simp [hd]
      rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, ite_eq_left hd]
      rfl
    · simp [hd]
  have hvar : longCodeVariance u
      = ∑ α : LongCodePoint m R, (if α ≠ 0 then c α else 0) := by
    rw [longCodeVariance_eq_sum_nonzero_fourierMass, Finset.sum_filter]
  have hhigh : longCodeHighDegreeFourierMass d u
      = ∑ α : LongCodePoint m R, (if d < longCodeDegree (q := m) α then c α else 0) := by
    rw [longCodeHighDegreeFourierMass, Finset.sum_filter]
  rw [hvar, hlow, hhigh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  by_cases h0 : α = 0
  · have h1 : ¬ (α ≠ 0) := by simp [h0]
    have hdeg0 : (0 : ℝ) ≤ (longCodeDegree (q := m) α : ℝ) := Nat.cast_nonneg _
    rw [ite_eq_right h1]
    split_ifs <;> nlinarith [hcnn α, hdeg0]
  · rw [ite_eq_left h0]
    by_cases hd : longCodeDegree (q := m) α ≤ d
    · rw [ite_eq_left hd, ite_eq_right (not_lt.2 hd), add_zero]
      have hdeg : (1 : ℝ) ≤ (longCodeDegree (q := m) α : ℝ) := by
        exact_mod_cast one_le_longCodeDegree h0
      nlinarith [hcnn α]
    · rw [ite_eq_right hd, ite_eq_left (not_le.1 hd), zero_add]

/-- **The bias–variance identity** `E[(u - t)²] = Var[u] + (E[u] - t)²`. -/
theorem avg_sq_sub_eq_variance_add {R : ℕ} (u : LongCodeRealFunc m R) (t : ℝ) :
    Probability.avg (fun x : LongCodePoint m R => (u x - t) ^ 2)
      = longCodeVariance u + (longCodeMean u - t) ^ 2 := by
  classical
  have hcard : (Fintype.card (LongCodePoint m R) : ℝ) = (m : ℝ) ^ R := by
    rw [card_longCodePoint]; push_cast; ring
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint m R) : ℝ) := by
    rw [hcard]; positivity
  have hexp : (∑ x : LongCodePoint m R, (u x - t) ^ 2)
      = (∑ x : LongCodePoint m R, u x ^ 2) - 2 * t * (∑ x : LongCodePoint m R, u x)
        + (Fintype.card (LongCodePoint m R) : ℝ) * t ^ 2 := by
    have hpt : ∀ x : LongCodePoint m R, (u x - t) ^ 2 = u x ^ 2 - 2 * t * u x + t ^ 2 :=
      fun x => by ring
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNne : (Fintype.card (LongCodePoint m R) : ℝ) ≠ 0 := ne_of_gt hN
  rw [longCodeVariance, longCodeMean, Probability.avg, Probability.avg, Probability.avg, hexp]
  field_simp
  ring

/-- `Var[u] ≤ E[(u - t)²]` for every constant `t`: the mean is the minimiser. -/
theorem longCodeVariance_le_avg_sq_sub {R : ℕ} (u : LongCodeRealFunc m R) (t : ℝ) :
    longCodeVariance u ≤ Probability.avg (fun x : LongCodePoint m R => (u x - t) ^ 2) := by
  rw [avg_sq_sub_eq_variance_add]
  nlinarith [sq_nonneg (longCodeMean u - t)]

/-- The variance is the mean squared deviation. -/
theorem avg_sq_sub_mean_eq_variance {R : ℕ} (u : LongCodeRealFunc m R) :
    Probability.avg (fun x : LongCodePoint m R => (u x - longCodeMean u) ^ 2) = longCodeVariance u := by
  rw [avg_sq_sub_eq_variance_add]
  ring

theorem longCodeVariance_nonneg {R : ℕ} (u : LongCodeRealFunc m R) :
    0 ≤ longCodeVariance u := by
  classical
  rw [longCodeVariance_eq_sum_nonzero_fourierMass]
  exact Finset.sum_nonneg fun α _ => Complex.normSq_nonneg _

/-- The pull-back count is the fibre count of `(π, x) ↦ π⁻¹(x)`. -/
theorem sum_pullbackCount_mul (m n : ℕ) [NeZero m] (u : LongCodeRealFunc m (2 * n)) :
    ∑ z : LongCodePoint m (2 * n), (pullbackCount m n z : ℝ) * u z
      = ∑ p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n, u (pullback p.1.1 p.2) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n => pullback p.1.1 p.2)
    (s := (univ : Finset (TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n)))
    (t := (univ : Finset (LongCodePoint m (2 * n)))) (fun p _ => mem_univ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hterm : ∀ p ∈ (univ : Finset (TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n)).filter
      fun p => pullback p.1.1 p.2 = z, u (pullback p.1.1 p.2) = u z := by
    intro p hp
    rw [(Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, pullbackCount]

/-- **The pull-back distribution is exactly the `(π, x)`-average.**  Stated multiplicatively to
avoid the division. -/
theorem sum_pullbackDist_mul (m n : ℕ) [NeZero m] (u : LongCodeRealFunc m (2 * n)) :
    (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * u z)
        * ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (m : ℝ) ^ n)
      = ∑ π : TwoToOne (Fin (2 * n)) (Fin n), ∑ x : LongCodePoint m n, u (pullback π.1 x) := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hM : (Fintype.card (LongCodePoint m n) : ℝ) = (m : ℝ) ^ n := by
    rw [card_longCodePoint]; push_cast; ring
  have hMpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hprod : ∑ p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n, u (pullback p.1.1 p.2)
      = ∑ π : TwoToOne (Fin (2 * n)) (Fin n), ∑ x : LongCodePoint m n, u (pullback π.1 x) :=
    Fintype.sum_prod_type _
  rw [← hprod, ← sum_pullbackCount_mul m n u, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pullbackDist_eq_count, hM]
  field_simp

/-- `ν_{2n,m}` is a probability distribution. -/
theorem sum_pullbackDist_eq_one (m n : ℕ) [NeZero m] :
    ∑ z : LongCodePoint m (2 * n), pullbackDist m n z = 1 := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hMpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have h := sum_pullbackDist_mul m n (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  have hrhs : (∑ _π : TwoToOne (Fin (2 * n)) (Fin n), ∑ _x : LongCodePoint m n, (1 : ℝ))
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (m : ℝ) ^ n := by
    simp [Finset.card_univ]
  rw [hrhs] at h
  have hpos : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (m : ℝ) ^ n := by
    positivity
  exact mul_right_cancel₀ (ne_of_gt hpos) (h.trans (one_mul _).symm)

/-- **The `ν_{2n,m}`-mass of the imbalanced points**, from the Chebyshev bound of
`UniqueGames.RichGames.Section4.Balance`.  Uniform in `n`. -/
theorem sum_pullbackDist_not_isRoughlyBalanced_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) {K : ℝ}
    (hK : 0 < K) (n : ℕ) [∀ z : LongCodePoint m (2 * n), Decidable (IsRoughlyBalanced m n K z)] :
    (∑ z : LongCodePoint m (2 * n),
        pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1))
      ≤ 4 * ((m : ℝ) - 1) / (K * Real.log m) := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hMpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  set u : LongCodeRealFunc m (2 * n) :=
    fun z => if IsRoughlyBalanced m n K z then 0 else 1 with hu
  have h := sum_pullbackDist_mul m n u
  have hinner : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      (∑ x : LongCodePoint m n, u (pullback π.1 x))
        ≤ 4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n := by
    intro π
    have hcount : (∑ x : LongCodePoint m n, u (pullback π.1 x))
        = ((univ.filter fun x : LongCodePoint m n =>
            ¬ IsRoughlyBalanced m n K (pullback π.1 x)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hb : IsRoughlyBalanced m n K (pullback π.1 x) <;> simp [hu, hb]
    rw [hcount]
    exact card_not_isRoughlyBalanced_le m hm hK n π
  have hsum : (∑ π : TwoToOne (Fin (2 * n)) (Fin n), ∑ x : LongCodePoint m n,
      u (pullback π.1 x))
      ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * (4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n) := by
    calc (∑ π : TwoToOne (Fin (2 * n)) (Fin n), ∑ x : LongCodePoint m n, u (pullback π.1 x))
        ≤ ∑ _π : TwoToOne (Fin (2 * n)) (Fin n),
            4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n :=
          Finset.sum_le_sum fun π _ => hinner π
      _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
            * (4 * ((m : ℝ) - 1) / (K * Real.log m) * (m : ℝ) ^ n) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← h] at hsum
  have hpos : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (m : ℝ) ^ n := by
    positivity
  rw [← le_div_iff₀ hpos] at hsum
  refine hsum.trans ?_
  rw [div_le_iff₀ hpos]
  ring_nf
  exact le_rfl

/-- **The key estimate of the small regime.**  For a `[0,1]`-valued `f`, the average over `π` of
the variance of `f|_π` is at most `C(K,m)` times the variance of `f`, plus the `ν_{2n,m}`-mass of
the imbalanced points.

No union bound over the right coordinates `j` is taken, and that is the point: `Var[f|_π]` bounds
`I_j[f|_π]` for **every** `j` at once, so the error terms are never multiplied by `n`. -/
theorem avg_variance_restrict_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ f : LongCodeRealFunc m (2 * n),
      (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
      (∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π))
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        ≤ C * longCodeVariance f + 4 * ((m : ℝ) - 1) / (K * Real.log m) := by
  classical
  obtain ⟨C, hC, hbridge⟩ := expectation_pullbackDist_le m K hK
  refine ⟨C, hC, ?_⟩
  intro n f hf
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hMpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have hM2pos : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  set t : ℝ := longCodeMean f with ht
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · rw [ht, longCodeMean, Probability.avg]
      have : (0 : ℝ) ≤ ∑ z : LongCodePoint m (2 * n), f z :=
        Finset.sum_nonneg fun z _ => (hf z).1
      positivity
    · rw [ht, longCodeMean, Probability.avg]
      have hcard : (Fintype.card (LongCodePoint m (2 * n)) : ℝ) = (m : ℝ) ^ (2 * n) := by
        rw [card_longCodePoint]; push_cast; ring
      rw [hcard, div_le_one hM2pos]
      calc (∑ z : LongCodePoint m (2 * n), f z)
          ≤ ∑ _z : LongCodePoint m (2 * n), (1 : ℝ) := Finset.sum_le_sum fun z _ => (hf z).2
        _ = (m : ℝ) ^ (2 * n) := by
            rw [Finset.sum_const, Finset.card_univ, card_longCodePoint, nsmul_eq_mul]
            push_cast; ring
  -- the pointwise bound `(f z - t)² ≤ 1`
  have hbdd : ∀ z : LongCodePoint m (2 * n), (f z - t) ^ 2 ≤ 1 := by
    intro z
    have h1 := hf z
    nlinarith [h1.1, h1.2, ht01.1, ht01.2]
  -- (1) each variance is bounded by the shifted second moment
  have hstep1 : (∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π))
      ≤ ∑ π : TwoToOne (Fin (2 * n)) (Fin n),
          Probability.avg (fun x : LongCodePoint m n => (f (pullback π.1 x) - t) ^ 2) :=
    Finset.sum_le_sum fun π _ => longCodeVariance_le_avg_sq_sub (restrict f π) t
  -- (2) the average over `π` is the `ν`-expectation
  have hstep2 : (∑ π : TwoToOne (Fin (2 * n)) (Fin n),
        Probability.avg (fun x : LongCodePoint m n => (f (pullback π.1 x) - t) ^ 2))
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * (f z - t) ^ 2 := by
    have h := sum_pullbackDist_mul m n (fun z => (f z - t) ^ 2)
    have hcard : (Fintype.card (LongCodePoint m n) : ℝ) = (m : ℝ) ^ n := by
      rw [card_longCodePoint]; push_cast; ring
    have hrw : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
        Probability.avg (fun x : LongCodePoint m n => (f (pullback π.1 x) - t) ^ 2)
          = (∑ x : LongCodePoint m n, (f (pullback π.1 x) - t) ^ 2) / (m : ℝ) ^ n := by
      intro π; rw [Probability.avg, hcard]
    rw [Finset.sum_congr rfl fun π _ => hrw π, ← Finset.sum_div, ← h]
    field_simp
  -- (3) split the `ν`-expectation at the balanced points
  have hsplit : ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * (f z - t) ^ 2
      ≤ C * longCodeVariance f + 4 * ((m : ℝ) - 1) / (K * Real.log m) := by
    set h₁ : LongCodeRealFunc m (2 * n) :=
      fun z => if IsRoughlyBalanced m n K z then (f z - t) ^ 2 else 0 with hh₁
    have hdecomp : ∀ z : LongCodePoint m (2 * n),
        pullbackDist m n z * (f z - t) ^ 2
          ≤ pullbackDist m n z * h₁ z
            + pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1) := by
      intro z
      have hν := pullbackDist_nonneg m n z
      by_cases hb : IsRoughlyBalanced m n K z
      · simp [hh₁, hb]
      · simp only [hh₁, hb, ite_false, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (hbdd z) hν
    have hbal : (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * h₁ z)
        ≤ C * longCodeVariance f := by
      have hb := hbridge n h₁ (fun z => by
          by_cases hb : IsRoughlyBalanced m n K z
          · simp only [hh₁, hb, ite_true]; positivity
          · simp [hh₁, hb])
        (fun z hz => by simp [hh₁, hz])
      refine hb.trans ?_
      have hle : (∑ z : LongCodePoint m (2 * n), h₁ z)
          ≤ ∑ z : LongCodePoint m (2 * n), (f z - t) ^ 2 := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hb' : IsRoughlyBalanced m n K z
        · simp [hh₁, hb']
        · simp only [hh₁, hb', ite_false]; positivity
      have hvar : (∑ z : LongCodePoint m (2 * n), (f z - t) ^ 2)
          = (m : ℝ) ^ (2 * n) * longCodeVariance f := by
        have hcard : (Fintype.card (LongCodePoint m (2 * n)) : ℝ) = (m : ℝ) ^ (2 * n) := by
          rw [card_longCodePoint]; push_cast; ring
        have := avg_sq_sub_mean_eq_variance (m := m) (R := 2 * n) f
        rw [Probability.avg, hcard] at this
        rw [← ht] at this
        field_simp at this
        linarith [this]
      calc C * ((∑ z : LongCodePoint m (2 * n), h₁ z) / (m : ℝ) ^ (2 * n))
          ≤ C * ((∑ z : LongCodePoint m (2 * n), (f z - t) ^ 2) / (m : ℝ) ^ (2 * n)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC.le
            exact div_le_div_of_nonneg_right hle hM2pos.le
        _ = C * longCodeVariance f := by rw [hvar]; field_simp
    have hunb := sum_pullbackDist_not_isRoughlyBalanced_le m hm hK n
    calc ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * (f z - t) ^ 2
        ≤ ∑ z : LongCodePoint m (2 * n), (pullbackDist m n z * h₁ z
            + pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1)) :=
          Finset.sum_le_sum fun z _ => hdecomp z
      _ = (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * h₁ z)
            + ∑ z : LongCodePoint m (2 * n),
                pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1) :=
          Finset.sum_add_distrib
      _ ≤ C * longCodeVariance f + 4 * ((m : ℝ) - 1) / (K * Real.log m) := by
          linarith [hbal, hunb]
  rw [div_le_iff₀ hS]
  calc (∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π))
      ≤ ∑ π : TwoToOne (Fin (2 * n)) (Fin n),
          Probability.avg (fun x : LongCodePoint m n => (f (pullback π.1 x) - t) ^ 2) := hstep1
    _ = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
          * ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * (f z - t) ^ 2 := hstep2
    _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
          * (C * longCodeVariance f + 4 * ((m : ℝ) - 1) / (K * Real.log m)) :=
        mul_le_mul_of_nonneg_left hsplit hS.le
    _ = (C * longCodeVariance f + 4 * ((m : ℝ) - 1) / (K * Real.log m))
          * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by ring

/-- **Markov.**  The fraction of `π` for which *some* coordinate of `f|_π` has influence at least
`δ` is at most `δ⁻¹` times the average variance of `f|_π`.  The union bound over `j` is avoided:
one variance dominates all the influences at once. -/
theorem badFraction_le_avg_variance (m n : ℕ) [NeZero m] {δ : ℝ} (hδ : 0 < δ)
    (f : LongCodeRealFunc m (2 * n)) :
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
      ≤ ((∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π))
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)) / δ := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set B : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j with hB
  have hpt : ∀ π ∈ B, δ ≤ longCodeVariance (restrict f π) := by
    intro π hπ
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hπ).2
    exact hj.trans (longCodeInfluence_le_variance _ j)
  have hlow : δ * (B.card : ℝ) ≤ ∑ π ∈ B, longCodeVariance (restrict f π) := by
    calc δ * (B.card : ℝ) = ∑ _π ∈ B, δ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π ∈ B, longCodeVariance (restrict f π) := Finset.sum_le_sum hpt
  have hall : (∑ π ∈ B, longCodeVariance (restrict f π))
      ≤ ∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun π _ _ => longCodeVariance_nonneg _)
  rw [div_div, div_le_div_iff₀ hS (by positivity)]
  nlinarith [hlow, hall, hS.le, hδ.le]

/-- **Lemma 3.2 for `n` below any prescribed threshold**, proved by the variance
argument described in the module docstring.

The quantifier order is the one Remark 3.3 demands and the one Lemma 3.2 needs: `γ` is produced
**before** the threshold `N₀` (hence before `d`), and only `τ` depends on `N₀`. -/
theorem noInfluential_smallRegime (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, n ≤ N₀ → ∀ d : ℕ, ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        (∀ i, longCodeLowDegreeInfluence d f i ≤ τ) →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  classical
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : 0 < Real.log m := Real.log_pos hm1
  set K : ℝ := 12 * (m : ℝ) / (δ * ζ * Real.log m) + 1 with hKdef
  have hK : 0 < K := by rw [hKdef]; positivity
  -- the imbalance term is small, uniformly in `n`
  have hKbound : 4 * ((m : ℝ) - 1) / (K * Real.log m) ≤ δ * ζ / 3 := by
    have hKlog : (0 : ℝ) < K * Real.log m := by positivity
    rw [div_le_iff₀ hKlog, hKdef]
    have hexp : (12 * (m : ℝ) / (δ * ζ * Real.log m) + 1) * Real.log m
        = 12 * (m : ℝ) / (δ * ζ) + Real.log m := by
      field_simp
    rw [hexp]
    have h1 : δ * ζ / 3 * (12 * (m : ℝ) / (δ * ζ)) = 4 * (m : ℝ) := by
      field_simp
      ring
    have h2 : (0 : ℝ) ≤ δ * ζ / 3 * Real.log m := by positivity
    nlinarith [h1, h2]
  obtain ⟨C, hC, hAvg⟩ := avg_variance_restrict_le m hm K hK
  refine ⟨δ * ζ / (3 * C), by positivity, ?_⟩
  intro N₀
  refine ⟨δ * ζ / (3 * C * (2 * (N₀ : ℝ) + 1)), by positivity, ?_⟩
  intro n hn d f hf htail hinf
  set γ : ℝ := δ * ζ / (3 * C) with hγ
  set τ : ℝ := δ * ζ / (3 * C * (2 * (N₀ : ℝ) + 1)) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- (1) the variance of `f` is small
  have hsum : (∑ i : Fin (2 * n), longCodeLowDegreeInfluence d f i) ≤ 2 * (n : ℝ) * τ := by
    calc (∑ i : Fin (2 * n), longCodeLowDegreeInfluence d f i)
        ≤ ∑ _i : Fin (2 * n), τ := Finset.sum_le_sum fun i _ => hinf i
      _ = 2 * (n : ℝ) * τ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hvarf : longCodeVariance f ≤ 2 * (n : ℝ) * τ + γ :=
    (longCodeVariance_le_sum_lowDegreeInfluence_add d f).trans (by linarith [hsum, htail])
  -- (2) the two parameter estimates
  have hnR : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hτbound : C * (2 * (n : ℝ) * τ) ≤ δ * ζ / 3 := by
    have hden : (0 : ℝ) < 3 * C * (2 * (N₀ : ℝ) + 1) := by positivity
    have hstep : C * (2 * (n : ℝ) * τ) ≤ C * (2 * (N₀ : ℝ) * τ) := by
      have h' : 2 * (n : ℝ) * τ ≤ 2 * (N₀ : ℝ) * τ := by nlinarith [hτ0.le]
      nlinarith [hC.le]
    refine hstep.trans ?_
    have hkey : C * (2 * (N₀ : ℝ) * τ)
        = δ * ζ * (2 * (N₀ : ℝ)) / (3 * (2 * (N₀ : ℝ) + 1)) := by
      rw [hτ]
      field_simp
    rw [hkey, div_le_div_iff₀ (by positivity) (by positivity : (0:ℝ) < 3)]
    nlinarith [mul_pos hδ hζ, Nat.cast_nonneg (α := ℝ) N₀]
  have hγeq : C * γ = δ * ζ / 3 := by
    rw [hγ]
    field_simp
  have hγbound : C * γ ≤ δ * ζ / 3 := le_of_eq hγeq
  -- (3) assemble
  have hmain := hAvg n f hf
  have hcombine : (∑ π : TwoToOne (Fin (2 * n)) (Fin n), longCodeVariance (restrict f π))
      / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ δ * ζ := by
    refine hmain.trans ?_
    have : C * longCodeVariance f ≤ C * (2 * (n : ℝ) * τ + γ) :=
      mul_le_mul_of_nonneg_left hvarf hC.le
    nlinarith [this, hτbound, hγbound, hKbound]
  refine (badFraction_le_avg_variance m n hδ f).trans ?_
  rw [div_le_iff₀ hδ]
  nlinarith [hcombine, hδ.le]

/-- An influence is at most the second moment: `I_j[u] ≤ Var[u] ≤ E[u²]`. -/
theorem longCodeInfluence_le_avg_sq {R : ℕ} (u : LongCodeRealFunc m R) (j : Fin R) :
    longCodeInfluence u j ≤ Probability.avg (fun x : LongCodePoint m R => u x ^ 2) := by
  have h1 := longCodeInfluence_le_variance u j
  have h2 : longCodeVariance u
      = Probability.avg (fun x : LongCodePoint m R => u x ^ 2) - (longCodeMean u) ^ 2 := rfl
  nlinarith [sq_nonneg (longCodeMean u)]

/-- **Influence is `3`-subadditive over a three-term sum**, `(a+b+c)² ≤ 3(a²+b²+c²)` applied to
the exact shift identity of Lemma 2.4.  This is the first display in the proof of
`TR19-141` Lemma 4.12. -/
theorem longCodeInfluence_add_three_le {R : ℕ} (a b c : LongCodeRealFunc m R) (j : Fin R) :
    longCodeInfluence (fun z => a z + b z + c z) j
      ≤ 3 * (longCodeInfluence a j + longCodeInfluence b j + longCodeInfluence c j) := by
  classical
  have hq : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint m R) : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 := sum_sq_unitShift_eq (q := m) (R := R) (fun z => a z + b z + c z) j
  have ha := sum_sq_unitShift_eq (q := m) (R := R) a j
  have hb := sum_sq_unitShift_eq (q := m) (R := R) b j
  have hc := sum_sq_unitShift_eq (q := m) (R := R) c j
  have hpt : (∑ z : LongCodePoint m R, ∑ s : ZMod m,
        ((a z + b z + c z) - (a (z + unitShift j s) + b (z + unitShift j s)
          + c (z + unitShift j s))) ^ 2)
      ≤ 3 * ((∑ z : LongCodePoint m R, ∑ s : ZMod m, (a z - a (z + unitShift j s)) ^ 2)
          + (∑ z : LongCodePoint m R, ∑ s : ZMod m, (b z - b (z + unitShift j s)) ^ 2)
          + ∑ z : LongCodePoint m R, ∑ s : ZMod m, (c z - c (z + unitShift j s)) ^ 2) := by
    have hle : (∑ z : LongCodePoint m R, ∑ s : ZMod m,
          ((a z + b z + c z) - (a (z + unitShift j s) + b (z + unitShift j s)
            + c (z + unitShift j s))) ^ 2)
        ≤ ∑ z : LongCodePoint m R, ∑ s : ZMod m,
            3 * ((a z - a (z + unitShift j s)) ^ 2 + (b z - b (z + unitShift j s)) ^ 2
              + (c z - c (z + unitShift j s)) ^ 2) := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun s _ => ?_
      nlinarith [sq_nonneg ((a z - a (z + unitShift j s)) - (b z - b (z + unitShift j s))),
        sq_nonneg ((a z - a (z + unitShift j s)) - (c z - c (z + unitShift j s))),
        sq_nonneg ((b z - b (z + unitShift j s)) - (c z - c (z + unitShift j s)))]
    refine hle.trans (le_of_eq ?_)
    simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  rw [h0, ha, hb, hc] at hpt
  have hpos : (0 : ℝ) < 2 * (m : ℝ) * (Fintype.card (LongCodePoint m R) : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith [hpt]

/-- The restriction along `π` of a pointwise sum is the pointwise sum of the restrictions. -/
theorem restrict_add_three {n : ℕ} (a b c : LongCodeRealFunc m (2 * n))
    (π : TwoToOne (Fin (2 * n)) (Fin n)) :
    restrict (fun z => a z + b z + c z) π
      = fun x => restrict a π x + restrict b π x + restrict c π x := rfl

/-- **The `π`-average of a restricted average is the `ν_{2n,m}`-expectation.**  This is
`sum_pullbackDist_mul` with the `[m]^n`-average folded in. -/
theorem sum_avg_restrict_eq (m n : ℕ) [NeZero m] (w : LongCodeRealFunc m (2 * n)) :
    (∑ π : TwoToOne (Fin (2 * n)) (Fin n),
        Probability.avg (fun x : LongCodePoint m n => w (pullback π.1 x)))
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
          * ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * w z := by
  classical
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hMpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have h := sum_pullbackDist_mul m n w
  have hcard : (Fintype.card (LongCodePoint m n) : ℝ) = (m : ℝ) ^ n := by
    rw [card_longCodePoint]; push_cast; ring
  have hrw : ∀ π : TwoToOne (Fin (2 * n)) (Fin n),
      Probability.avg (fun x : LongCodePoint m n => w (pullback π.1 x))
        = (∑ x : LongCodePoint m n, w (pullback π.1 x)) / (m : ℝ) ^ n := by
    intro π; rw [Probability.avg, hcard]
  rw [Finset.sum_congr rfl fun π _ => hrw π, ← Finset.sum_div, ← h]
  field_simp

/-- `sum_avg_restrict_eq` for a squared integrand, phrased with `restrict`. -/
theorem sum_avg_sq_restrict_eq (m n : ℕ) [NeZero m] (w : LongCodeRealFunc m (2 * n)) :
    (∑ π : TwoToOne (Fin (2 * n)) (Fin n),
        Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2))
      = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
          * ∑ z : LongCodePoint m (2 * n), pullbackDist m n z * w z ^ 2 :=
  sum_avg_restrict_eq m n (fun z => w z ^ 2)

open scoped Classical in
/-- **The set `E` of `TR19-141` §4.2**: the `K`-roughly balanced points of `[m]^{2n}`. -/
noncomputable def balancedSet (m n : ℕ) [NeZero m] (K : ℝ) :
    Finset (LongCodePoint m (2 * n)) :=
  Finset.univ.filter fun z => IsRoughlyBalanced m n K z

theorem mem_balancedSet {m n : ℕ} [NeZero m] {K : ℝ} {z : LongCodePoint m (2 * n)} :
    z ∈ balancedSet m n K ↔ IsRoughlyBalanced m n K z := by
  classical
  simp [balancedSet]

/-- **TR19-141 §4.5, boundary-to-count-shell reduction.**  If a one-coordinate shift crosses the
roughly balanced set, one symbol count lies in a width-two shell around the rough-balance cutoff.
This is only the combinatorial reduction; the `O(n⁻¹ᐟ²)` density estimate for the shell is the
local anti-concentration bound `exists_card_symbolCountShell_div_pow_le`. -/
theorem mem_shiftBoundary_balancedSet_countShell (n : ℕ) (K : ℝ) (i : Fin (2 * n))
    (z : LongCodePoint m (2 * n))
    (hz : z ∈ shiftBoundary (balancedSet m n K) i) :
    ∃ s : ZMod m,
      Real.sqrt (K * Real.log m * (n / m)) - 1 <
          |(symbolCount z s : ℝ) - 2 * n / m| ∧
        |(symbolCount z s : ℝ) - 2 * n / m| ≤
          Real.sqrt (K * Real.log m * (n / m)) + 1 := by
  rcases mem_shiftBoundary.mp hz with ⟨a, hcross⟩
  let z' : LongCodePoint m (2 * n) := z + unitShift i a
  change ¬ (z ∈ balancedSet m n K ↔ z' ∈ balancedSet m n K) at hcross
  have hham : (univ.filter fun l => z l ≠ z' l).card ≤ 1 := by
    have hsub : (univ.filter fun l => z l ≠ z' l) ⊆ ({i} : Finset (Fin (2 * n))) := by
      intro l hl
      by_contra hli'
      have hli : l ≠ i := by simpa using hli'
      have heq : z' l = z l := by
        simp [z', Pi.add_apply, unitShift, hli]
      exact (Finset.mem_filter.mp hl).2 heq.symm
    exact (Finset.card_le_card hsub).trans (by simp)
  have hcount (s : ZMod m) :
      |(symbolCount z s : ℝ) - symbolCount z' s| ≤ 1 := by
    exact_mod_cast (abs_symbolCount_sub_le_of_hamming hham s)
  by_cases hzE : z ∈ balancedSet m n K
  · have hz'E : ¬ z' ∈ balancedSet m n K := by
      intro hz'E
      exact hcross ⟨(fun _ => hz'E), (fun _ => hzE)⟩
    have hzrough : IsRoughlyBalanced m n K z := mem_balancedSet.mp hzE
    have hz'not : ¬ IsRoughlyBalanced m n K z' := by
      intro h
      exact hz'E (mem_balancedSet.mpr h)
    have hex : ∃ s : ZMod m,
        ¬ |(symbolCount z' s : ℝ) - 2 * n / m| ≤
          Real.sqrt (K * Real.log m * (n / m)) := by
      simpa [IsRoughlyBalanced, symbolCount] using hz'not
    rcases hex with ⟨s, hs⟩
    have hs' : Real.sqrt (K * Real.log m * (n / m)) <
        |(symbolCount z' s : ℝ) - 2 * n / m| := lt_of_not_ge hs
    have hrough : |(symbolCount z s : ℝ) - 2 * n / m| ≤
        Real.sqrt (K * Real.log m * (n / m)) := by
      simpa [IsRoughlyBalanced, symbolCount] using hzrough s
    have htri :
        |(symbolCount z' s : ℝ) - 2 * n / m| ≤
          |(symbolCount z' s : ℝ) - symbolCount z s| +
            |(symbolCount z s : ℝ) - 2 * n / m| := by
      calc
        |(symbolCount z' s : ℝ) - 2 * n / m| =
            |((symbolCount z' s : ℝ) - symbolCount z s) +
              ((symbolCount z s : ℝ) - 2 * n / m)| := by ring_nf
        _ ≤ |(symbolCount z' s : ℝ) - symbolCount z s| +
            |(symbolCount z s : ℝ) - 2 * n / m| := abs_add_le _ _
    have hdiff := hcount s
    have hdiff' : |(symbolCount z' s : ℝ) - symbolCount z s| ≤ 1 := by
      simpa [abs_sub_comm] using hdiff
    refine ⟨s, ?_, ?_⟩
    · linarith
    · linarith
  · have hz'E : z' ∈ balancedSet m n K := by
      by_contra hz'E
      exact hcross (by simp [hzE, hz'E])
    have hznot : ¬ IsRoughlyBalanced m n K z := by
      intro h
      exact hzE (mem_balancedSet.mpr h)
    have hex : ∃ s : ZMod m,
        ¬ |(symbolCount z s : ℝ) - 2 * n / m| ≤
          Real.sqrt (K * Real.log m * (n / m)) := by
      simpa [IsRoughlyBalanced, symbolCount] using hznot
    rcases hex with ⟨s, hs⟩
    have hs' : Real.sqrt (K * Real.log m * (n / m)) <
        |(symbolCount z s : ℝ) - 2 * n / m| := lt_of_not_ge hs
    have hrough : |(symbolCount z' s : ℝ) - 2 * n / m| ≤
        Real.sqrt (K * Real.log m * (n / m)) := by
      simpa [IsRoughlyBalanced, symbolCount] using (mem_balancedSet.mp hz'E) s
    have htri :
        |(symbolCount z s : ℝ) - 2 * n / m| ≤
          |(symbolCount z s : ℝ) - symbolCount z' s| +
            |(symbolCount z' s : ℝ) - 2 * n / m| := by
      calc
        |(symbolCount z s : ℝ) - 2 * n / m| =
            |((symbolCount z s : ℝ) - symbolCount z' s) +
              ((symbolCount z' s : ℝ) - 2 * n / m)| := by ring_nf
        _ ≤ |(symbolCount z s : ℝ) - symbolCount z' s| +
            |(symbolCount z' s : ℝ) - 2 * n / m| := abs_add_le _ _
    have hdiff := hcount s
    have hdiff' : |(symbolCount z s : ℝ) - symbolCount z' s| ≤ 1 := hdiff
    refine ⟨s, ?_, ?_⟩
    · linarith
    · linarith

/-- **TR19-141 §4.5, boundary shell aggregate.**  The boundary of the roughly balanced set is
contained in the union of the constant-size count shells supplied by
`mem_shiftBoundary_balancedSet_countShell`; the local anti-concentration estimate then gives its
uniform `O_m(n⁻¹ᐟ²)` density.  This density bound is used in the proof of the summed Lemma 4.11
(`sum_influence_truncLowDegree_pow_le`). -/
theorem exists_card_shiftBoundary_balancedSet_div_pow_le
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → ∀ i : Fin (2 * n),
      ((shiftBoundary (balancedSet m n K) i).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
        (m : ℝ) *
          (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
  obtain ⟨N₀, hshell⟩ := exists_card_symbolCountShell_div_pow_le m hm K
  refine ⟨N₀, ?_⟩
  intro n hn i
  have hsub : shiftBoundary (balancedSet m n K) i ⊆
      (Finset.univ : Finset (ZMod m)).biUnion (fun s : ZMod m =>
        symbolCountShell m n K s) := by
    intro z hz
    obtain ⟨s, hs₁, hs₂⟩ := mem_shiftBoundary_balancedSet_countShell n K i z hz
    refine Finset.mem_biUnion.2 ⟨s, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [symbolCountShell] using ⟨hs₁, hs₂⟩
  have hcard : (shiftBoundary (balancedSet m n K) i).card ≤
      ∑ s : ZMod m, (symbolCountShell m n K s).card := by
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardR : ((shiftBoundary (balancedSet m n K) i).card : ℝ) ≤
      ∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ) := by
    exact_mod_cast hcard
  have hbound : ∀ s : ZMod m,
      ((symbolCountShell m n K s).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
        6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) :=
    fun s => hshell n hn s
  have hsum : (∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ)) /
        (m : ℝ) ^ (2 * n) ≤
      ∑ s : ZMod m,
        (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
    calc
      (∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ)) /
          (m : ℝ) ^ (2 * n) =
          ∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ) /
            (m : ℝ) ^ (2 * n) := by rw [Finset.sum_div]
      _ ≤ ∑ s : ZMod m,
          (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) :=
        Finset.sum_le_sum fun s _ => hbound s
  have hcardDiv : ((shiftBoundary (balancedSet m n K) i).card : ℝ) /
        (m : ℝ) ^ (2 * n) ≤
      (∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ)) /
        (m : ℝ) ^ (2 * n) := by
    exact div_le_div_of_nonneg_right hcardR (by positivity)
  calc
    ((shiftBoundary (balancedSet m n K) i).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
        (∑ s : ZMod m, ((symbolCountShell m n K s).card : ℝ)) /
          (m : ℝ) ^ (2 * n) := hcardDiv
    _ ≤ ∑ s : ZMod m,
        (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := hsum
    _ = (m : ℝ) *
        (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- **`TR19-141` Lemma 4.12.**  Split `f = u + v` (in the application `u = f^{≤d}`, `v = f^{>d}`)
and let `E` be the set of `K`-roughly balanced points.  Then, except on a `ζ`-fraction of the
2-to-1 maps `π`, **every** coordinate satisfies

`I_j[f|_π] ≤ 3 · I_j[(u·1_E)|_π] + δ`.

The paper states this for `max_j`; the proof gives the stronger per-coordinate form, because the
error term `3(‖(v·1_E)|_π‖₂² + ‖(f·1_Ē)|_π‖₂²)` does not depend on `j`.

The two ingredients are exactly the ones the paper names: Lemma 4.4
(`expectation_pullbackDist_le`) for the `v·1_E` part — this is where "one can switch to the
uniform distribution" — and the Chebyshev bound `sum_pullbackDist_not_isRoughlyBalanced_le` for
the `f·1_Ē` part.

**Quantifier order.**  `K` is produced from `δ` and `ζ` alone (the paper's `K = O(log 1/δζ)`), and
only then `γ`.  Neither depends on `d`, which is Remark 3.3's requirement: here `d` enters only
through the *inputs* `u` and `v`. -/
theorem restrictInfluence_le_truncate_offBad (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ K : ℝ, 0 < K ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ (n : ℕ) (f u v : LongCodeRealFunc m (2 * n)),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        (∀ z, f z = u z + v z) →
        Probability.avg (fun z => v z ^ 2) ≤ γ →
        ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ¬ ∀ j : Fin n, longCodeInfluence (restrict f π) j
                ≤ 3 * longCodeInfluence
                      (restrict (fun z => if z ∈ balancedSet m n K then u z else 0) π) j
                  + δ).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤ ζ := by
  classical
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog : 0 < Real.log m := Real.log_pos hm1
  set K : ℝ := 24 * (m : ℝ) / (δ * ζ * Real.log m) + 1 with hKdef
  have hK : 0 < K := by rw [hKdef]; positivity
  have hKbound : 4 * ((m : ℝ) - 1) / (K * Real.log m) ≤ δ * ζ / 6 := by
    have hKlog : (0 : ℝ) < K * Real.log m := by positivity
    rw [div_le_iff₀ hKlog, hKdef]
    have hexp : (24 * (m : ℝ) / (δ * ζ * Real.log m) + 1) * Real.log m
        = 24 * (m : ℝ) / (δ * ζ) + Real.log m := by field_simp
    rw [hexp]
    have h1 : δ * ζ / 6 * (24 * (m : ℝ) / (δ * ζ)) = 4 * (m : ℝ) := by
      field_simp
      ring
    have h2 : (0 : ℝ) ≤ δ * ζ / 6 * Real.log m := by positivity
    nlinarith [h1, h2]
  obtain ⟨C, hC, hbridge⟩ := expectation_pullbackDist_le m K hK
  refine ⟨K, hK, δ * ζ / (6 * C), by positivity, ?_⟩
  intro n f u v hf hdec hv
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hM2 : (Fintype.card (LongCodePoint m (2 * n)) : ℝ) = (m : ℝ) ^ (2 * n) := by
    rw [card_longCodePoint]; push_cast; ring
  have hM2pos : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  set E : Finset (LongCodePoint m (2 * n)) := balancedSet m n K with hEdef
  set g : LongCodeRealFunc m (2 * n) := fun z => if z ∈ E then u z else 0 with hgdef
  set w : LongCodeRealFunc m (2 * n) := fun z => if z ∈ E then v z else 0 with hwdef
  set r : LongCodeRealFunc m (2 * n) := fun z => if z ∈ E then 0 else f z with hrdef
  -- the paper's `f = g + h + q`
  have hfeq : f = fun z => g z + w z + r z := by
    funext z
    by_cases hz : z ∈ E
    · simp [hgdef, hwdef, hrdef, hz, hdec z]
    · simp [hgdef, hwdef, hrdef, hz]
  -- the two `L²` error terms are non-negative
  have havg_nonneg : ∀ (y : LongCodeRealFunc m (2 * n)) (π : TwoToOne (Fin (2 * n)) (Fin n)),
      (0 : ℝ) ≤ Probability.avg (fun x : LongCodePoint m n => (restrict y π x) ^ 2) := by
    intro y π
    have h1 : (0 : ℝ) ≤ ∑ x : LongCodePoint m n, (restrict y π x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    exact div_nonneg h1 (by positivity)
  -- the bad set: the `π` whose two error terms are not jointly small
  set Bad : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter (fun π => δ < 3 * (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
      + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2))) with hBaddef
  have hincl : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ¬ ∀ j : Fin n, longCodeInfluence (restrict f π) j
            ≤ 3 * longCodeInfluence (restrict g π) j + δ) ⊆ Bad := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    rw [hBaddef, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hcon
    push Not at hcon
    refine hπ.2 (fun j => ?_)
    have hrw : restrict f π = fun x => restrict g π x + restrict w π x + restrict r π x := by
      rw [hfeq]; rfl
    have hkey : longCodeInfluence (restrict f π) j
        ≤ 3 * (longCodeInfluence (restrict g π) j + longCodeInfluence (restrict w π) j
            + longCodeInfluence (restrict r π) j) := by
      rw [hrw]
      exact longCodeInfluence_add_three_le _ _ _ j
    have h1 := longCodeInfluence_le_avg_sq (restrict w π) j
    have h2 := longCodeInfluence_le_avg_sq (restrict r π) j
    linarith
  -- the `ν`-mass of the high-degree part, by Lemma 4.4
  have b1 : (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * w z ^ 2) ≤ δ * ζ / 6 := by
    have hnn : ∀ z, 0 ≤ w z ^ 2 := fun z => sq_nonneg _
    have hsupp : ∀ z, ¬ IsRoughlyBalanced m n K z → w z ^ 2 = 0 := by
      intro z hz
      have hzE : z ∉ E := by
        rw [hEdef]
        exact fun hmem => hz (mem_balancedSet.1 hmem)
      simp [hwdef, hzE]
    have hb := hbridge n (fun z => w z ^ 2) hnn hsupp
    have havg : (∑ z : LongCodePoint m (2 * n), w z ^ 2) / (m : ℝ) ^ (2 * n)
        = Probability.avg (fun z : LongCodePoint m (2 * n) => w z ^ 2) := by
      rw [Probability.avg, hM2]
    have hle : Probability.avg (fun z : LongCodePoint m (2 * n) => w z ^ 2)
        ≤ Probability.avg (fun z : LongCodePoint m (2 * n) => v z ^ 2) := by
      refine avg_le_avg ?_
      intro z
      by_cases hz : z ∈ E
      · simp [hwdef, hz]
      · simp only [hwdef, hz, ite_false]
        simpa using sq_nonneg (v z)
    have hγ : C * (δ * ζ / (6 * C)) = δ * ζ / 6 := by field_simp
    calc (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * w z ^ 2)
        ≤ C * ((∑ z : LongCodePoint m (2 * n), w z ^ 2) / (m : ℝ) ^ (2 * n)) := hb
      _ ≤ C * (δ * ζ / (6 * C)) := by
          rw [havg]
          exact mul_le_mul_of_nonneg_left (hle.trans hv) hC.le
      _ = δ * ζ / 6 := hγ
  -- the `ν`-mass of the imbalanced points, by Chebyshev
  have b2 : (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * r z ^ 2) ≤ δ * ζ / 6 := by
    have hpt : ∀ z : LongCodePoint m (2 * n), pullbackDist m n z * r z ^ 2
        ≤ pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1) := by
      intro z
      have hν := pullbackDist_nonneg m n z
      by_cases hz : IsRoughlyBalanced m n K z
      · have hzE : z ∈ E := by rw [hEdef]; exact mem_balancedSet.2 hz
        simp [hrdef, hzE, hz]
      · have hzE : z ∉ E := by
          rw [hEdef]
          exact fun hmem => hz (mem_balancedSet.1 hmem)
        simp only [hrdef, hzE, ite_false, hz]
        have hfz := hf z
        have hfz2 : f z ^ 2 ≤ 1 := by nlinarith [hfz.1, hfz.2]
        have := mul_le_mul_of_nonneg_left hfz2 hν
        linarith
    have hunb := sum_pullbackDist_not_isRoughlyBalanced_le m hm hK n
    calc (∑ z : LongCodePoint m (2 * n), pullbackDist m n z * r z ^ 2)
        ≤ ∑ z : LongCodePoint m (2 * n),
            pullbackDist m n z * (if IsRoughlyBalanced m n K z then 0 else 1) :=
          Finset.sum_le_sum fun z _ => hpt z
      _ ≤ 4 * ((m : ℝ) - 1) / (K * Real.log m) := hunb
      _ ≤ δ * ζ / 6 := hKbound
  -- Markov
  have hmean : (∑ π : TwoToOne (Fin (2 * n)) (Fin n),
      (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
        + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)))
      ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (δ * ζ / 3) := by
    rw [Finset.sum_add_distrib, sum_avg_sq_restrict_eq m n w, sum_avg_sq_restrict_eq m n r]
    nlinarith [b1, b2, hS.le]
  have hmarkov : δ * (Bad.card : ℝ)
      ≤ 3 * ∑ π : TwoToOne (Fin (2 * n)) (Fin n),
          (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
            + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)) := by
    have hlow : δ * (Bad.card : ℝ)
        ≤ ∑ π ∈ Bad, 3 * (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
            + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)) := by
      calc δ * (Bad.card : ℝ) = ∑ _π ∈ Bad, δ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ π ∈ Bad, 3 * (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
              + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            rw [hBaddef, Finset.mem_filter] at hπ
            exact hπ.2.le
    have hall : (∑ π ∈ Bad, 3 * (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
          + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)))
        ≤ ∑ π : TwoToOne (Fin (2 * n)) (Fin n),
            3 * (Probability.avg (fun x : LongCodePoint m n => (restrict w π x) ^ 2)
              + Probability.avg (fun x : LongCodePoint m n => (restrict r π x) ^ 2)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun π _ _ => ?_
      have := havg_nonneg w π
      have := havg_nonneg r π
      linarith
    rw [Finset.mul_sum]
    linarith
  have hcard : ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ¬ ∀ j : Fin n, longCodeInfluence (restrict f π) j
            ≤ 3 * longCodeInfluence (restrict g π) j + δ).card : ℝ) ≤ (Bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hincl
  have hfinal : δ * (Bad.card : ℝ)
      ≤ δ * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)) := by
    nlinarith [hmarkov, hmean]
  have hBadle : (Bad.card : ℝ)
      ≤ ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) :=
    le_of_mul_le_mul_left hfinal hδ
  rw [div_le_iff₀ hS]
  linarith [hcard, hBadle]

/-- **`g = f^{≤d} · 1_E`** of `TR19-141` §4: the low-degree part of `f`, zeroed out off the
`K`-roughly balanced points. -/
def truncLowDegree (m : ℕ) [NeZero m] (n : ℕ) (K : ℝ) (d : ℕ)
    (f : LongCodeRealFunc m (2 * n)) : LongCodeRealFunc m (2 * n) :=
  fun z => if z ∈ balancedSet m n K then lowDegreePartReal d f z else 0

theorem truncLowDegree_eq (m : ℕ) [NeZero m] (n : ℕ) (K : ℝ) (d : ℕ)
    (f : LongCodeRealFunc m (2 * n)) :
    truncLowDegree m n K d f
      = fun z => if z ∈ balancedSet m n K then lowDegreePartReal d f z else 0 := rfl

/-- **The degree count of §4.3** (the footnote on the degree of `G`).  For fixed `x, x'`, the
function `ρ ↦ (g(π_ρ⁻¹ x) - g(π_ρ⁻¹ x'))²` on the reduced 2-to-1 maps `ρ : [2(n-1)] → [n-1]` has
degree at most `2d`, where `g = truncLowDegree m n K d f` and `π_ρ = condInsertMap ρ` is `ρ` with
the fibre `{i, i'} ↦ j` inserted.  It gives `condInsert_truncLowDegree_influence_mem_degreeLE`,
step (b) of the proof of Lemma 4.9. -/
theorem condInsert_truncLowDegree_sq_mem_degreeLE {m n d : ℕ} [NeZero m]
    {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (hdn : 2 * d ≤ n - 1) (K : ℝ) (f : LongCodeRealFunc m (2 * n))
    (x x' : LongCodePoint m n) :
    (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
      (truncLowDegree m n K d f
          (pullback (condInsertMap (j := j) ρ hii') x) -
        truncLowDegree m n K d f
          (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2)
      ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
  classical
  let ρ₀ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) :=
    Classical.choice (inferInstance :
      Nonempty (TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))))
  let π : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) →
      TwoToOne (Fin (2 * n)) (Fin n) := fun ρ =>
    ⟨condInsertMap (j := j) ρ hii', condInsertMap_isDToOne (j := j) ρ hii'⟩
  let bx : Prop := IsRoughlyBalanced m n K (pullback (π ρ₀).1 x)
  let bx' : Prop := IsRoughlyBalanced m n K (pullback (π ρ₀).1 x')
  have hbalx (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) :
      (pullback (condInsertMap (j := j) ρ hii') x ∈ balancedSet m n K) ↔ bx := by
    rw [mem_balancedSet]
    simpa [π, bx] using
      (isRoughlyBalanced_pullback_invariant (π ρ) (π ρ₀) x)
  have hbalx' (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) :
      (pullback (condInsertMap (j := j) ρ hii') x' ∈ balancedSet m n K) ↔ bx' := by
    rw [mem_balancedSet]
    simpa [π, bx'] using
      (isRoughlyBalanced_pullback_invariant (π ρ) (π ρ₀) x')
  by_cases hbx : bx
  · by_cases hbx' : bx'
    · have hdeg := condInsert_lowDegree_linear_sq_mem_degreeLE hii' hdn
        (j := j) 1 1 f x x'
      have heq :
          (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
            (truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) =
          (fun ρ =>
            (1 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              1 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) := by
        funext ρ
        have hmemx := (hbalx ρ).2 hbx
        have hmemx' := (hbalx' ρ).2 hbx'
        simp [truncLowDegree, hmemx, hmemx']
      rw [heq]
      exact hdeg
    · have hdeg := condInsert_lowDegree_linear_sq_mem_degreeLE hii' hdn
        (j := j) 1 0 f x x'
      have heq :
          (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
            (truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) =
          (fun ρ =>
            (1 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              0 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) := by
        funext ρ
        have hmemx := (hbalx ρ).2 hbx
        have hnotx' : ¬ pullback (condInsertMap (j := j) ρ hii') x' ∈
            balancedSet m n K := by
          intro hmem
          exact hbx' ((hbalx' ρ).1 (by simpa [mem_balancedSet] using hmem))
        simp [truncLowDegree, hmemx, hnotx']
      rw [heq]
      exact hdeg
  · by_cases hbx' : bx'
    · have hdeg := condInsert_lowDegree_linear_sq_mem_degreeLE hii' hdn
        (j := j) 0 1 f x x'
      have heq :
          (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
            (truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) =
          (fun ρ =>
            (0 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              1 * lowDegreePartReal d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) := by
        funext ρ
        have hnotx : ¬ pullback (condInsertMap (j := j) ρ hii') x ∈
            balancedSet m n K := by
          intro hmem
          exact hbx ((hbalx ρ).1 (by simpa [mem_balancedSet] using hmem))
        have hmemx' := (hbalx' ρ).2 hbx'
        simp [truncLowDegree, hnotx, hmemx']
      rw [heq]
      exact hdeg
    · have hnotx : ∀ ρ, ¬ pullback (condInsertMap (j := j) ρ hii') x ∈
          balancedSet m n K := by
        intro ρ hmem
        exact hbx ((hbalx ρ).1 (by simpa [mem_balancedSet] using hmem))
      have hnotx' : ∀ ρ, ¬ pullback (condInsertMap (j := j) ρ hii') x' ∈
          balancedSet m n K := by
        intro ρ hmem
        exact hbx' ((hbalx' ρ).1 (by simpa [mem_balancedSet] using hmem))
      have hzero :
          (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
            (truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x) -
              truncLowDegree m n K d f
                (pullback (condInsertMap (j := j) ρ hii') x')) ^ 2) = 0 := by
        funext ρ
        simp [truncLowDegree, hnotx ρ, hnotx' ρ]
      rw [hzero]
      exact Submodule.zero_mem _

/-- The influence `I_j[g|_{π_ρ}]` of `g = truncLowDegree m n K d f`, as a function of the reduced
2-to-1 map `ρ` (with the fibre `{i, i'} ↦ j` inserted by `condInsertMap`), has degree at most
`2d`. -/
theorem condInsert_truncLowDegree_influence_mem_degreeLE {m n d : ℕ} [NeZero m]
    {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (hdn : 2 * d ≤ n - 1) (K : ℝ) (f : LongCodeRealFunc m (2 * n)) :
    (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
      longCodeInfluence (restrict (truncLowDegree m n K d f)
        ⟨condInsertMap (j := j) ρ hii', condInsertMap_isDToOne (j := j) ρ hii'⟩) j)
      ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
  classical
  let g : LongCodeRealFunc m (2 * n) := truncLowDegree m n K d f
  let π : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) →
      TwoToOne (Fin (2 * n)) (Fin n) := fun ρ =>
    ⟨condInsertMap (j := j) ρ hii', condInsertMap_isDToOne (j := j) ρ hii'⟩
  let M : ℝ := 2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
  have hM : M ≠ 0 := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have hcard0 : (0 : ℝ) < (Fintype.card (LongCodePoint m n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    dsimp [M]
    positivity
  let D : LongCodePoint m n → ZMod m →
      TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ := fun x s ρ =>
    (g (pullback (condInsertMap (j := j) ρ hii') x) -
      g (pullback (condInsertMap (j := j) ρ hii') (x + unitShift j s))) ^ 2
  have hD (x : LongCodePoint m n) (s : ZMod m) :
      (fun ρ => D x s ρ) ∈ twoToOneDegreeLE (n - 1) (2 * d) := by
    simpa [D, g] using
      (condInsert_truncLowDegree_sq_mem_degreeLE hii' hdn K f x (x + unitShift j s))
  have hsum :
      (fun ρ => ∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ) ∈
        twoToOneDegreeLE (n - 1) (2 * d) := by
    have hsum' :
        (∑ x : LongCodePoint m n, (fun ρ => ∑ s : ZMod m, D x s ρ)) ∈
          twoToOneDegreeLE (n - 1) (2 * d) := by
      refine Submodule.sum_mem (twoToOneDegreeLE (n - 1) (2 * d)) ?_
      intro x hx
      have hinner :
          (fun ρ => ∑ s : ZMod m, D x s ρ) =
            ∑ s : ZMod m, (fun ρ => D x s ρ) := by
        funext ρ
        rw [Finset.sum_apply]
      rw [hinner]
      refine Submodule.sum_mem (twoToOneDegreeLE (n - 1) (2 * d)) ?_
      intro s hs
      exact hD x s
    have hfun :
        (fun ρ => ∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ) =
          ∑ x : LongCodePoint m n, (fun ρ => ∑ s : ZMod m, D x s ρ) := by
      funext ρ
      rw [Finset.sum_apply]
    rw [hfun]
    exact hsum'
  have hsqDiff (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) :
      (∑ x : LongCodePoint m n, sqDiffPair g i i' (pullback (π ρ).1 x)) =
        ∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ := by
    apply Finset.sum_congr rfl
    intro x hx
    have hi : (π ρ).1 i = j := by simp [π, condInsertMap]
    have hi' : (π ρ).1 i' = j := by simp [π, condInsertMap]
    unfold sqDiffPair D
    apply Finset.sum_congr rfl
    intro s hs
    rw [pullback_add_unitShift (π ρ) hii' hi hi']
  have hG :
      (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
        longCodeInfluence (restrict g (π ρ)) j) =
        (M : ℝ)⁻¹ • (fun ρ => ∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ) := by
    funext ρ
    have hi : (π ρ).1 i = j := by simp [π, condInsertMap]
    have hi' : (π ρ).1 i' = j := by simp [π, condInsertMap]
    have hInf := influence_restrict_eq g (π ρ) hii' hi hi'
    rw [hsqDiff ρ] at hInf
    change longCodeInfluence (restrict g (π ρ)) j =
      M⁻¹ * (∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ)
    have hInf' : M * longCodeInfluence (restrict g (π ρ)) j =
        ∑ x : LongCodePoint m n, ∑ s : ZMod m, D x s ρ := by
      simpa [M] using hInf
    rw [← hInf']
    field_simp [hM]
  rw [hG]
  exact Submodule.smul_mem _ _ hsum

/-- **`∑_i I_i^{≤d}[f] ≤ d`** for a `[0,1]`-valued `f`.  This is the paper's "the total influence
of `f^{≤d}` is `O(d)`", used in §4.5 to turn `∑_i I_i^{≤d}[f]⁴ ≤ τ³ ∑_i I_i^{≤d}[f]` into
`τ³ · d`. -/
theorem sum_lowDegreeInfluence_le {R : ℕ} (d : ℕ) (f : LongCodeRealFunc m R)
    (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin R, longCodeLowDegreeInfluence d f i) ≤ (d : ℝ) := by
  classical
  have hcnn : ∀ α : LongCodePoint m R,
      0 ≤ Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) :=
    fun α => Complex.normSq_nonneg _
  have hlow : ∑ i : Fin R, longCodeLowDegreeInfluence d f i
      = ∑ α : LongCodePoint m R,
          (if longCodeDegree (q := m) α ≤ d then
            (longCodeDegree (q := m) α : ℝ)
              * Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α)
            else 0) := by
    simp only [longCodeLowDegreeInfluence, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hd : longCodeDegree (q := m) α ≤ d
    · have hstep : ∀ i : Fin R,
          (if α i ≠ 0 ∧ longCodeDegree (q := m) α ≤ d then
              Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) else 0)
            = (if α i ≠ 0 then
              Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) else 0) := by
        intro i; simp [hd]
      rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, ite_eq_left hd]
      rfl
    · simp [hd]
  have hbound : ∀ α : LongCodePoint m R,
      (if longCodeDegree (q := m) α ≤ d then
          (longCodeDegree (q := m) α : ℝ)
            * Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α)
        else 0)
        ≤ (d : ℝ) * Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) := by
    intro α
    by_cases hd : longCodeDegree (q := m) α ≤ d
    · simp only [hd, ite_true]
      have hle : ((longCodeDegree (q := m) α : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith [hcnn α]
    · simp only [hd, ite_false]
      have := hcnn α
      positivity
  have hN : (0 : ℝ) < (Fintype.card (LongCodePoint m R) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsumc :
      (∑ α : LongCodePoint m R,
        Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α)) ≤ 1 := by
    have hpar := sum_sq_eq (q := m) (R := R) f
    have hle : (∑ z : LongCodePoint m R, f z ^ 2)
        ≤ (Fintype.card (LongCodePoint m R) : ℝ) := by
      calc (∑ z : LongCodePoint m R, f z ^ 2) ≤ ∑ _z : LongCodePoint m R, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have h := hf z
            nlinarith [h.1, h.2]
        _ = (Fintype.card (LongCodePoint m R) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hpar] at hle
    nlinarith [hle, hN]
  have hnn : (0 : ℝ) ≤ ∑ α : LongCodePoint m R,
      Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) :=
    Finset.sum_nonneg fun α _ => hcnn α
  calc (∑ i : Fin R, longCodeLowDegreeInfluence d f i)
      = ∑ α : LongCodePoint m R,
          (if longCodeDegree (q := m) α ≤ d then
            (longCodeDegree (q := m) α : ℝ)
              * Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α)
            else 0) := hlow
    _ ≤ ∑ α : LongCodePoint m R,
          (d : ℝ) * Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) :=
        Finset.sum_le_sum fun α _ => hbound α
    _ = (d : ℝ) * ∑ α : LongCodePoint m R,
          Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) f α) := by
        rw [Finset.mul_sum]
    _ ≤ (d : ℝ) := by nlinarith [hsumc, hnn, Nat.cast_nonneg (α := ℝ) d]

-- The theorem below is the summed fourth-power estimate used in §4.5.  The paper's pointwise
-- Lemma 4.11 reads `I_i[g] ≤ C(m) I_i^{≤d}[f] + C(d,m) n^{-3/8}`; raising its error to the fourth
-- power and summing over the `2n` coordinates gives `O(n^{-1/2})`, which is absorbed into `ε`.
-- The `d`-free estimate `influence_truncate_le_of_decomp` does not suffice here: its constant
-- per-coordinate error `4γ` contributes `2n (4γ)⁴` after summation.  Only the summed form is
-- stated.
/-- **`TR19-141` Lemma 4.11**, summed as in the first display of §4.5's "Proof of Lemma 3.2".
The `ε` absorbs the paper's `C(d,m)·n^{-3/8}` boundary term, whose fourth power summed over the
`2n` coordinates is `O(n^{-1/2})`; `C` is the paper's `C(m)`, uniform in `n`, `τ` and `f`. -/
theorem sum_influence_truncLowDegree_pow_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ)
    (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → ∀ τ : ℝ,
      ∀ f : LongCodeRealFunc m (2 * n), (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        (∑ i ∈ univ.filter (fun i : Fin (2 * n) => longCodeLowDegreeInfluence d f i ≤ τ),
            longCodeInfluence (truncLowDegree m n K d f) i ^ 4)
          ≤ C * (∑ i ∈ univ.filter (fun i : Fin (2 * n) =>
                  longCodeLowDegreeInfluence d f i ≤ τ),
                longCodeLowDegreeInfluence d f i ^ 4) + ε := by
  let θ : ℝ := 1 / (4 * (m : ℝ))
  have hθpos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ : UniformQaryTheta24Bound (m : ℝ) θ := by
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by positivity
    have hsqrt : Real.sqrt (m : ℝ) ≤ m := by
      have hs := Real.sq_sqrt (le_of_lt hmpos)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (m : ℝ) ^ 3 := by gcongr
    have hmle_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have hm1 : (1 : ℝ) ≤ m := by nlinarith [hmR]
      calc
        (m : ℝ) = m * 1 * 1 := by ring
        _ ≤ m * m * m := by gcongr
        _ = m ^ 3 := by ring
    dsimp [θ]
    unfold UniformQaryTheta24Bound
    constructor
    · positivity
    constructor
    · field_simp
      nlinarith
    constructor
    · field_simp
      nlinarith [hm3, hmle_m3, hsqrt]
    · field_simp
      nlinarith [hm3]
  let Q : ℝ :=
    (θ⁻¹ ^ (4 * d)) ^ 2 * ((θ⁻¹ ^ (2 * d)) ^ 2) ^ 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  obtain ⟨Nshell, hshell⟩ :=
    exists_card_shiftBoundary_balancedSet_div_pow_le m hm K
  have hm1pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := by
    have hm1 : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (show 0 < m - 1 by omega)
    exact Real.sqrt_pos.2 hm1
  let B : ℝ :=
    (m : ℝ) * (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ))) /
      Real.sqrt ((m - 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  refine ⟨128, by norm_num, ?_⟩
  intro ε hε
  obtain ⟨Nε, hNε⟩ := exists_nat_gt ((256 * B ^ 3 * Q / ε) ^ 2)
  let N₀ : ℕ := max Nshell Nε
  refine ⟨N₀, ?_⟩
  intro n hn τ f hf
  have hnShell : Nshell < n := lt_of_le_of_lt (Nat.le_max_left _ _) hn
  have hnε : Nε < n := lt_of_le_of_lt (Nat.le_max_right _ _) hn
  have hn0 : 0 < n := by omega
  have hsqrtnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
  have hmu : ∀ i : Fin (2 * n),
      ((shiftBoundary (balancedSet m n K) i).card : ℝ) /
          (m : ℝ) ^ (2 * n) ≤ B / Real.sqrt (n : ℝ) := by
    intro i
    have h := hshell n hnShell i
    calc
      ((shiftBoundary (balancedSet m n K) i).card : ℝ) / (m : ℝ) ^ (2 * n) ≤
          (m : ℝ) *
            (6 * (Real.exp 1 * Real.sqrt 2 * (m : ℝ)) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))) := h
      _ = B / Real.sqrt (n : ℝ) := by
        dsimp [B]
        field_simp [ne_of_gt hm1pos, ne_of_gt hsqrtnpos]
  have hNsq : (256 * B ^ 3 * Q / ε) ^ 2 < (n : ℝ) := by
    have hNεR : (Nε : ℝ) < n := by exact_mod_cast hnε
    exact lt_trans hNε hNεR
  have hsqrtL : 256 * B ^ 3 * Q / ε < Real.sqrt (n : ℝ) := by
    have hsqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]
    have hLnonneg : 0 ≤ 256 * B ^ 3 * Q / ε := by positivity
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hfrac : 256 * B ^ 3 * Q / Real.sqrt (n : ℝ) < ε := by
    apply (div_lt_iff₀ hsqrtnpos).2
    have hident : 256 * B ^ 3 * Q =
        (256 * B ^ 3 * Q / ε) * ε := by
      field_simp [ne_of_gt hε]
    rw [hident]
    nlinarith
  have hcollapse :
      128 * ((2 * (n : ℝ)) * (B / Real.sqrt (n : ℝ)) ^ 3 * Q) =
        256 * B ^ 3 * Q / Real.sqrt (n : ℝ) := by
    have hsqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hsqrtnpos]
    rw [hsqrt_sq]
    ring
  have herr :
      128 * ((2 * (n : ℝ)) * (B / Real.sqrt (n : ℝ)) ^ 3 * Q) ≤ ε := by
    rw [hcollapse]
    exact hfrac.le
  let u : LongCodeRealFunc m (2 * n) := lowDegreePartReal d f
  have hu2f2 : Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2) ≤
      Probability.avg (fun z : LongCodePoint m (2 * n) => f z ^ 2) := by
    have hcoef :
        (∑ α : LongCodePoint m (2 * n),
          Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) u α)) ≤
          ∑ α : LongCodePoint m (2 * n),
            Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) f α) := by
      refine Finset.sum_le_sum fun α _ => ?_
      rw [show u = lowDegreePartReal d f by rfl,
        longCodeFourierCoeffReal_lowDegreePartReal]
      by_cases hdeg : longCodeDegree (q := m) α ≤ d
      · simp [hdeg]
      · simp [hdeg, Complex.normSq_nonneg]
    have hsum : (∑ z : LongCodePoint m (2 * n), u z ^ 2) ≤
        ∑ z : LongCodePoint m (2 * n), f z ^ 2 := by
      calc
        (∑ z : LongCodePoint m (2 * n), u z ^ 2) =
            (Fintype.card (LongCodePoint m (2 * n)) : ℝ) *
              ∑ α : LongCodePoint m (2 * n),
                Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) u α) :=
          sum_sq_eq u
        _ ≤ (Fintype.card (LongCodePoint m (2 * n)) : ℝ) *
              ∑ α : LongCodePoint m (2 * n),
                Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) f α) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = ∑ z : LongCodePoint m (2 * n), f z ^ 2 :=
          (sum_sq_eq f).symm
    unfold Probability.avg
    exact div_le_div_of_nonneg_right hsum (by positivity)
  have hf2 : Probability.avg (fun z : LongCodePoint m (2 * n) => f z ^ 2) ≤ 1 := by
    calc
      Probability.avg (fun z : LongCodePoint m (2 * n) => f z ^ 2) ≤
          Probability.avg (fun _ : LongCodePoint m (2 * n) => (1 : ℝ)) := by
        apply avg_le_avg
        intro z
        have hz := hf z
        nlinarith [hz.1, hz.2]
      _ = 1 := by
        simp [Probability.avg]
  have hu2 : Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2) ≤ 1 :=
    hu2f2.trans hf2
  have hu8 : Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 8) ≤ Q := by
    have h8 := lowDegreePartReal_eighth_moment_le
      (q := m) (R := 2 * n) (d := d) hθ hθpos f
    have hu2nonneg : 0 ≤ Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2) :=
      Probability.avg_nonneg (fun z => sq_nonneg _)
    have hu2sq : (Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2)) ^ 2 ≤ 1 := by
      nlinarith
    have hu2sq2 :
        (Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2) ^ 2) ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (show 0 ≤
          Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2) ^ 2 by positivity)
        (show 0 ≤ (1 : ℝ) by positivity)).2 hu2sq
      simpa using h
    dsimp [Q]
    calc
      Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 8) ≤
          (θ⁻¹ ^ (4 * d)) ^ 2 *
            ((θ⁻¹ ^ (2 * d)) ^ 2 *
              (Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2)) ^ 2) ^ 2 := by
        simpa [u] using h8
      _ ≤ (θ⁻¹ ^ (4 * d)) ^ 2 * ((θ⁻¹ ^ (2 * d)) ^ 2) ^ 2 := by
        have hbase :
            ((θ⁻¹ ^ (2 * d)) ^ 2 *
              (Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 2)) ^ 2) ^ 2 ≤
              ((θ⁻¹ ^ (2 * d)) ^ 2) ^ 2 := by
          rw [mul_pow]
          simpa using (mul_le_mul_of_nonneg_left hu2sq2
            (show 0 ≤ ((θ⁻¹ ^ (2 * d)) ^ 2) ^ 2 by positivity))
        exact mul_le_mul_of_nonneg_left hbase (by positivity)
  have hsumB :
      ∑ i : Fin (2 * n),
        (Probability.avg (fun z : LongCodePoint m (2 * n) =>
          if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4 ≤
        (2 * (n : ℝ)) * (B / Real.sqrt (n : ℝ)) ^ 3 * Q := by
    calc
      ∑ i : Fin (2 * n),
          (Probability.avg (fun z : LongCodePoint m (2 * n) =>
            if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4 ≤
          ∑ i : Fin (2 * n),
            (((shiftBoundary (balancedSet m n K) i).card : ℝ) /
              (m : ℝ) ^ (2 * n)) ^ 3 *
              Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 8) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcard : (Fintype.card (LongCodePoint m (2 * n)) : ℝ) =
            (m : ℝ) ^ (2 * n) := by
          rw [card_longCodePoint]
          push_cast
          ring
        have h := avg_sq_set_pow_four_le u (shiftBoundary (balancedSet m n K) i)
        rw [hcard] at h
        exact h
      _ ≤ ∑ _i : Fin (2 * n), (B / Real.sqrt (n : ℝ)) ^ 3 * Q := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hμi := hmu i
        have hμnonneg : 0 ≤
            ((shiftBoundary (balancedSet m n K) i).card : ℝ) /
              (m : ℝ) ^ (2 * n) := by positivity
        have hpow :
            (((shiftBoundary (balancedSet m n K) i).card : ℝ) /
              (m : ℝ) ^ (2 * n)) ^ 3 ≤ (B / Real.sqrt (n : ℝ)) ^ 3 := by
          gcongr
        have hu8nonneg : 0 ≤ Probability.avg (fun z : LongCodePoint m (2 * n) => u z ^ 8) :=
          Probability.avg_nonneg (fun z => by positivity)
        have hprod := mul_le_mul hpow hu8 hu8nonneg (by positivity)
        exact hprod
      _ = (2 * (n : ℝ)) * (B / Real.sqrt (n : ℝ)) ^ 3 * Q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fin]
        push_cast
        ring
  let S : Finset (Fin (2 * n)) :=
    univ.filter (fun i : Fin (2 * n) => longCodeLowDegreeInfluence d f i ≤ τ)
  have hsumInf :
      (∑ i ∈ S, longCodeInfluence (truncLowDegree m n K d f) i ^ 4) ≤
        128 * (∑ i ∈ S, longCodeLowDegreeInfluence d f i ^ 4) + ε := by
    have hterm : ∀ i : Fin (2 * n),
        longCodeInfluence (truncLowDegree m n K d f) i ^ 4 ≤
          128 * (longCodeLowDegreeInfluence d f i ^ 4 +
            (Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4) := by
      intro i
      have htrunc : longCodeInfluence (truncLowDegree m n K d f) i ≤
          2 * longCodeLowDegreeInfluence d f i + 2 *
            Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0) := by
        rw [show truncLowDegree m n K d f =
            fun z => if z ∈ balancedSet m n K then u z else 0 by
              rw [truncLowDegree_eq]
              ]
        have h := influence_truncate_le u (balancedSet m n K) i
        rw [show u = lowDegreePartReal d f by rfl,
          longCodeInfluence_lowDegreePartReal] at h
        simpa [u] using h
      have hleft : 0 ≤ longCodeInfluence (truncLowDegree m n K d f) i :=
        longCodeInfluence_nonneg _ _
      have ha : 0 ≤ longCodeLowDegreeInfluence d f i := by
        rw [longCodeLowDegreeInfluence]
        exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
      have hb : 0 ≤ Probability.avg (fun z : LongCodePoint m (2 * n) =>
          if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0) := by
        exact Probability.avg_nonneg (fun z => by split <;> positivity)
      have hadd : (2 * longCodeLowDegreeInfluence d f i + 2 *
          Probability.avg (fun z : LongCodePoint m (2 * n) =>
            if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4 ≤
          128 * (longCodeLowDegreeInfluence d f i ^ 4 +
            (Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4) := by
        nlinarith [sq_nonneg (longCodeLowDegreeInfluence d f i -
            Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)),
          sq_nonneg ((longCodeLowDegreeInfluence d f i) ^ 2 -
            (Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 2),
          sq_nonneg (longCodeLowDegreeInfluence d f i +
            Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0))]
      have hpow : longCodeInfluence (truncLowDegree m n K d f) i ^ 4 ≤
          (2 * longCodeLowDegreeInfluence d f i + 2 *
            Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4 := by
        gcongr
      exact hpow.trans hadd
    calc
      (∑ i ∈ S, longCodeInfluence (truncLowDegree m n K d f) i ^ 4) ≤
          ∑ i ∈ S, 128 * (longCodeLowDegreeInfluence d f i ^ 4 +
            (Probability.avg (fun z : LongCodePoint m (2 * n) =>
              if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4) := by
        exact Finset.sum_le_sum fun i hi => hterm i
      _ = 128 * (∑ i ∈ S, longCodeLowDegreeInfluence d f i ^ 4) +
          128 * (∑ i ∈ S, (Probability.avg (fun z : LongCodePoint m (2 * n) =>
            if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4) := by
        simp only [mul_add]
        rw [Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
      _ ≤ 128 * (∑ i ∈ S, longCodeLowDegreeInfluence d f i ^ 4) +
          128 * (∑ i : Fin (2 * n), (Probability.avg (fun z : LongCodePoint m (2 * n) =>
            if z ∈ shiftBoundary (balancedSet m n K) i then u z ^ 2 else 0)) ^ 4) := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun i _ _ => by positivity)) (by norm_num)
      _ ≤ 128 * (∑ i ∈ S, longCodeLowDegreeInfluence d f i ^ 4) + ε := by
        apply add_le_add_right
        exact (mul_le_mul_of_nonneg_left hsumB (by norm_num)).trans herr
  simpa [S] using hsumInf

/-- The sub-specification carrying only the `k`-th pair conditions on exactly `π(i) = π(i') = j`. -/
theorem specMaps_single_eq_condMaps {n d : ℕ} (S : PairingSpec n d) (k : Fin d) :
    specMaps (S.single k) = condMaps n (S.fst k) (S.snd k) (S.tgt k) := by
  rw [specMaps_single, condMaps]

/-- …and therefore carries the same pull-back law: `μ_cond` of a one-pair specification is the
`ν̃_{2n,m}` of Remark 4.3. -/
theorem pullbackDistSpec_single_eq_pullbackDistCond (m : ℕ) [NeZero m] {n d : ℕ}
    (S : PairingSpec n d) (k : Fin d) (z : LongCodePoint m (2 * n)) :
    pullbackDistSpec m (S.single k) z
      = pullbackDistCond m n (S.fst k) (S.snd k) (S.tgt k) z := by
  classical
  have h1 : (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
        p.1 ∈ specMaps (S.single k) ∧ pullback p.1.1 p.2 = z)
      = univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
        (p.1.1 (S.fst k) = S.tgt k ∧ p.1.1 (S.snd k) = S.tgt k) ∧ pullback p.1.1 p.2 = z := by
    refine Finset.filter_congr fun p _ => ?_
    rw [specMaps_single]
    simp
  rw [pullbackDistSpec, pullbackDistCond, pullbackCondCount, h1, specMaps_single_eq_condMaps]

/-- **`TR19-141` Lemma 4.8, the first step of the paper's chain (3)**, with both sides on the
pre-conditioned space.  For a single `π` with `π(i) = π(i') = j`, Lemma 2.4
(`influence_restrict_eq`) writes `G[π] = I_j[g|_π]` as an average over the pull-backs of a fixed
function of `z` — fixed because the shift direction `1_{π⁻¹(j)} = 1_i + 1_{i'}` is *pre-defined*
and does not move with `π` (this is exactly what `ERRATA.md` E20 is about).  Squaring is then a
product of two independent averages, which is the paper's

`E_{π(A)=B}[I_n[g|_π]²] = E_{π(A)=B}[E_{x₁,x₂}[h(π⁻¹x₁) h(π⁻¹x₂)]]`

before the pair `(z₁, z₂) = (π⁻¹x₁, π⁻¹x₂)` is recognized as a single pull-back over the product
alphabet — the step that needs the relabelling `ZMod m × ZMod m ≃ ZMod (m*m)`. -/
theorem sq_influence_restrict_eq_double_sum {m n : ℕ} [NeZero m] (g : LongCodeRealFunc m (2 * n))
    (π : TwoToOne (Fin (2 * n)) (Fin n)) {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
        * longCodeInfluence (restrict g π) j ^ 2
      = ∑ x₁ : LongCodePoint m n, ∑ x₂ : LongCodePoint m n,
          sqDiffPair g i i' (pullback π.1 x₁) * sqDiffPair g i i' (pullback π.1 x₂) := by
  have h := influence_restrict_eq g π hii' hi hi'
  calc (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) ^ 2
        * longCodeInfluence (restrict g π) j ^ 2
      = (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
            * longCodeInfluence (restrict g π) j)
        * (2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)
            * longCodeInfluence (restrict g π) j) := by ring
    _ = (∑ x : LongCodePoint m n, sqDiffPair g i i' (pullback π.1 x))
        * ∑ x : LongCodePoint m n, sqDiffPair g i i' (pullback π.1 x) := by rw [h]
    _ = _ := Fintype.sum_mul_sum _ _

/-- A pairing specification on the reduced domain `[2(n-1)] → [n-1]`, transported to `[2n] → [n]`
along `condSourceEquiv hii'` and `condTargetEquiv j`: its pairs avoid `i, i'` and its targets
avoid `j`. -/
def complementSpec {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (S : PairingSpec (n - 1) k) : PairingSpec n k where
  fst := fun a => (condSourceEquiv hii' (S.fst a)).1
  snd := fun a => (condSourceEquiv hii' (S.snd a)).1
  tgt := fun a => (condTargetEquiv j (S.tgt a)).1
  fst_inj := by
    intro a b hab
    apply S.fst_inj
    apply (condSourceEquiv hii').injective
    apply Subtype.ext
    exact hab
  snd_inj := by
    intro a b hab
    apply S.snd_inj
    apply (condSourceEquiv hii').injective
    apply Subtype.ext
    exact hab
  fst_ne_snd := by
    intro a b hab
    apply S.fst_ne_snd a b
    apply (condSourceEquiv hii').injective
    apply Subtype.ext
    exact hab
  tgt_inj := by
    intro a b hab
    apply S.tgt_inj
    apply (condTargetEquiv j).injective
    apply Subtype.ext
    exact hab

@[simp] theorem complementSpec_fst {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) (a : Fin k) :
    (complementSpec hii' (j := j) S).fst a = (condSourceEquiv hii' (S.fst a)).1 := rfl

@[simp] theorem complementSpec_snd {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) (a : Fin k) :
    (complementSpec hii' (j := j) S).snd a = (condSourceEquiv hii' (S.snd a)).1 := rfl

@[simp] theorem complementSpec_tgt {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) (a : Fin k) :
    (complementSpec hii' (j := j) S).tgt a = (condTargetEquiv j (S.tgt a)).1 := rfl

theorem condInsertMap_complementSpec_fst {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k)
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (a : Fin k) :
    condInsertMap (j := j) ρ hii' ((complementSpec hii' (j := j) S).fst a) =
      (condTargetEquiv j (ρ.1 (S.fst a))).1 := by
  have hli : ((condSourceEquiv hii' (S.fst a)).1 : Fin (2 * n)) ≠ i := by
    exact (mem_erase.1 (mem_erase.1 (condSourceEquiv hii' (S.fst a)).2).2).1
  have hli' : ((condSourceEquiv hii' (S.fst a)).1 : Fin (2 * n)) ≠ i' := by
    exact (mem_erase.1 (condSourceEquiv hii' (S.fst a)).2).1
  have hpoint : condSourcePoint ((condSourceEquiv hii' (S.fst a)).1) hli hli' =
      condSourceEquiv hii' (S.fst a) := by
    apply Subtype.ext
    rfl
  simp [complementSpec, condInsertMap, condInsertMapSub, Function.comp_apply,
    hli, hli', hpoint]

theorem condInsertMap_complementSpec_snd {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k)
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) (a : Fin k) :
    condInsertMap (j := j) ρ hii' ((complementSpec hii' (j := j) S).snd a) =
      (condTargetEquiv j (ρ.1 (S.snd a))).1 := by
  have hli : ((condSourceEquiv hii' (S.snd a)).1 : Fin (2 * n)) ≠ i := by
    exact (mem_erase.1 (mem_erase.1 (condSourceEquiv hii' (S.snd a)).2).2).1
  have hli' : ((condSourceEquiv hii' (S.snd a)).1 : Fin (2 * n)) ≠ i' := by
    exact (mem_erase.1 (condSourceEquiv hii' (S.snd a)).2).1
  have hpoint : condSourcePoint ((condSourceEquiv hii' (S.snd a)).1) hli hli' =
      condSourceEquiv hii' (S.snd a) := by
    apply Subtype.ext
    rfl
  simp [complementSpec, condInsertMap, condInsertMapSub, Function.comp_apply,
    hli, hli', hpoint]

theorem complementSpec_pairSet_disjoint {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) :
    i ∉ (complementSpec hii' (j := j) S).pairSet ∧
      i' ∉ (complementSpec hii' (j := j) S).pairSet := by
  constructor <;> intro h
  · rw [PairingSpec.mem_pairSet] at h
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (mem_erase.1 (mem_erase.1 (condSourceEquiv hii' (S.fst a)).2).2).1
        (by simpa [complementSpec] using ha)
    · exact (mem_erase.1 (mem_erase.1 (condSourceEquiv hii' (S.snd a)).2).2).1
        (by simpa [complementSpec] using ha)
  · rw [PairingSpec.mem_pairSet] at h
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact (mem_erase.1 (condSourceEquiv hii' (S.fst a)).2).1
        (by simpa [complementSpec] using ha)
    · exact (mem_erase.1 (condSourceEquiv hii' (S.snd a)).2).1
        (by simpa [complementSpec] using ha)

theorem complementSpec_tgt_disjoint {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) :
    j ∉ (complementSpec hii' (j := j) S).tgtSet := by
  rw [PairingSpec.mem_tgtSet]
  rintro ⟨a, ha⟩
  exact (mem_erase.1 (condTargetEquiv j (S.tgt a)).2).1
    (by simpa [complementSpec] using ha)

theorem condMapInsert_mem_complementSpec_cons_iff {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k)
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) :
    (condMapInsert (j := j) ρ hii').1 ∈
        specMaps (PairingSpec.cons i i' j (complementSpec hii' (j := j) S) hii'
          (complementSpec_pairSet_disjoint hii' S).1
          (complementSpec_pairSet_disjoint hii' S).2
          (complementSpec_tgt_disjoint hii' S)) ↔
      ρ ∈ specMaps S := by
  let Sc := complementSpec hii' (j := j) S
  let Sf := PairingSpec.cons i i' j Sc hii'
    (complementSpec_pairSet_disjoint hii' S).1
    (complementSpec_pairSet_disjoint hii' S).2
    (complementSpec_tgt_disjoint hii' S)
  have hfst : ∀ a : Fin k,
      condInsertMap (j := j) ρ hii' (Sc.fst a) = Sf.tgt a.succ ↔
        ρ.1 (S.fst a) = S.tgt a := by
    intro a
    rw [condInsertMap_complementSpec_fst hii' S ρ a]
    change (condTargetEquiv j (ρ.1 (S.fst a))).1 =
        (condTargetEquiv j (S.tgt a)).1 ↔ _
    constructor
    · intro h
      exact (condTargetEquiv j).injective (Subtype.ext h)
    · intro h
      exact congrArg Subtype.val (congrArg (condTargetEquiv j) h)
  have hsnd : ∀ a : Fin k,
      condInsertMap (j := j) ρ hii' (Sc.snd a) = Sf.tgt a.succ ↔
        ρ.1 (S.snd a) = S.tgt a := by
    intro a
    rw [condInsertMap_complementSpec_snd hii' S ρ a]
    change (condTargetEquiv j (ρ.1 (S.snd a))).1 =
        (condTargetEquiv j (S.tgt a)).1 ↔ _
    constructor
    · intro h
      exact (condTargetEquiv j).injective (Subtype.ext h)
    · intro h
      exact congrArg Subtype.val (congrArg (condTargetEquiv j) h)
  rw [mem_specMaps_iff, mem_specMaps_iff]
  constructor
  · intro h a
    have ha := h a.succ
    change condInsertMap (j := j) ρ hii' (Sc.fst a) = Sf.tgt a.succ ∧
      condInsertMap (j := j) ρ hii' (Sc.snd a) = Sf.tgt a.succ at ha
    exact ⟨(hfst a).1 ha.1, (hsnd a).1 ha.2⟩
  · intro h a
    induction a using Fin.cases with
    | zero =>
      change condInsertMap (j := j) ρ hii' i = j ∧
        condInsertMap (j := j) ρ hii' i' = j
      simp [condInsertMap]
    | succ a =>
      exact ⟨(hfst a).2 (h a |>.1), (hsnd a).2 (h a |>.2)⟩

theorem condMaps_spec_average_reindex {n k : ℕ} {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (S : PairingSpec (n - 1) k) (H : TwoToOne (Fin (2 * n)) (Fin n) → ℝ) :
    (∑ π ∈ specMaps (PairingSpec.cons i i' j (complementSpec hii' (j := j) S) hii'
        (complementSpec_pairSet_disjoint hii' S).1
        (complementSpec_pairSet_disjoint hii' S).2
        (complementSpec_tgt_disjoint hii' S)), H π)
        / ((specMaps (PairingSpec.cons i i' j (complementSpec hii' (j := j) S) hii'
          (complementSpec_pairSet_disjoint hii' S).1
          (complementSpec_pairSet_disjoint hii' S).2
          (complementSpec_tgt_disjoint hii' S))).card : ℝ)
      = (∑ ρ ∈ specMaps S, H (condMapInsert (j := j) ρ hii').1)
        / ((specMaps S).card : ℝ) := by
  classical
  let Sc := complementSpec hii' (j := j) S
  let Sf := PairingSpec.cons i i' j Sc hii'
    (complementSpec_pairSet_disjoint hii' S).1
    (complementSpec_pairSet_disjoint hii' S).2
    (complementSpec_tgt_disjoint hii' S)
  let e : {ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) // ρ ∈ specMaps S} ≃
      {π : TwoToOne (Fin (2 * n)) (Fin n) // π ∈ specMaps Sf} := by
    let toFun : {ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) // ρ ∈ specMaps S} →
        {π : TwoToOne (Fin (2 * n)) (Fin n) // π ∈ specMaps Sf} := fun ρ =>
      ⟨condMapInsert (j := j) ρ.1 hii',
        (condMapInsert_mem_complementSpec_cons_iff hii' S ρ.1).2 ρ.2⟩
    let invFun : {π : TwoToOne (Fin (2 * n)) (Fin n) // π ∈ specMaps Sf} →
        {ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) // ρ ∈ specMaps S} := fun π => by
      have hhead := (mem_specMaps_iff.1 π.2) 0
      have hi : π.1.1 i = j := by simpa [Sf, Sc, complementSpec] using hhead.1
      have hi' : π.1.1 i' = j := by simpa [Sf, Sc, complementSpec] using hhead.2
      let p : condMaps n i i' j := ⟨π.1, by simp [condMaps, hi, hi']⟩
      exact ⟨condMapRemove (j := j) hii' p,
        (condMapInsert_mem_complementSpec_cons_iff hii' S _).1 (by
          rw [condMapInsert_remove (j := j) hii' p]
          exact π.2)⟩
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro ρ
      apply Subtype.ext
      exact condMapRemove_insert (j := j) ρ.1 hii'
    · intro π
      apply Subtype.ext
      have hhead := (mem_specMaps_iff.1 π.2) 0
      have hi : π.1.1 i = j := by simpa [Sf, Sc, complementSpec] using hhead.1
      have hi' : π.1.1 i' = j := by simpa [Sf, Sc, complementSpec] using hhead.2
      let p : condMaps n i i' j := ⟨π.1, by simp [condMaps, hi, hi']⟩
      change (condMapInsert (j := j) (condMapRemove (j := j) hii' p) hii').1 = π.1
      exact congrArg Subtype.val (condMapInsert_remove (j := j) hii' p)
  have hsum : (∑ π ∈ specMaps Sf, H π) =
      ∑ ρ ∈ specMaps S, H (condMapInsert (j := j) ρ hii').1 := by
    calc
      (∑ π ∈ specMaps Sf, H π) = ∑ π : {π : TwoToOne (Fin (2 * n)) (Fin n) // π ∈ specMaps Sf},
          H π.1 := Finset.sum_subtype (specMaps Sf) (fun _ => Iff.rfl) H
      _ = ∑ ρ : {ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) // ρ ∈ specMaps S},
          H (condMapInsert (j := j) ρ.val hii').1 := by
        exact (Fintype.sum_equiv e
          (fun ρ => H (condMapInsert (j := j) ρ.val hii').1)
          (fun π => H π.1) (fun ρ => rfl)).symm
      _ = ∑ ρ ∈ specMaps S, H (condMapInsert (j := j) ρ hii').1 := by
        symm
        exact Finset.sum_subtype (specMaps S) (fun _ => Iff.rfl)
          (fun ρ => H (condMapInsert (j := j) ρ hii').1)
  have hcard : (specMaps Sf).card = (specMaps S).card := by
    simpa [e] using Fintype.card_congr e.symm
  have hratio : (∑ π ∈ specMaps Sf, H π) / ((specMaps Sf).card : ℝ) =
      (∑ ρ ∈ specMaps S, H (condMapInsert (j := j) ρ hii').1) /
        ((specMaps S).card : ℝ) := by
    rw [hsum, hcard]
  simpa [Sf, Sc] using hratio

/-- **The conditioned influence function is pseudo-random** (Definition 2.11, at `2 · (2d)`
pairs).  For `g` supported on the `K`-roughly balanced points, the function
`ρ ↦ I_j[g|_{π_ρ}]` on reduced 2-to-1 maps (with the fibre `{i, i'} ↦ j` inserted) is
pseudo-random with parameter `C · E_{condMaps}[I_j[g|_π]²] + C'/(n+1) · E[g⁴]`.  This is Lemma 4.8
(`avgSq_influence_restrict_spec_le`) read through `complementSpec` and
`condMaps_spec_average_reindex`.  The count `2 · (2d)` is forced by Definition 2.11: a degree-`2d`
function is tested on `4d` pairs, in addition to the prescribed influence pair. -/
theorem condInsert_influence_isPseudoRandom (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ)
    (hK : 0 < K) (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (n : ℕ) (i i' : Fin (2 * n)) (j : Fin n) (hii' : i ≠ i'),
        ∀ g : LongCodeRealFunc m (2 * n),
          (∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0) →
          IsPseudoRandomTwoToOne (2 * d)
            (C * ((∑ π ∈ condMaps n i i' j,
                longCodeInfluence (restrict g π) j ^ 2) /
                ((condMaps n i i' j).card : ℝ))
              + C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4))
            (fun ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) =>
              longCodeInfluence (restrict g (condMapInsert (j := j) ρ hii').1) j) := by
  obtain ⟨C, C', hC, hC', hbound⟩ :=
    avgSq_influence_restrict_spec_le m hm K hK (2 * (2 * d))
  refine ⟨C, C', hC, hC', ?_⟩
  intro n i i' j hii' g hg
  let F : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1)) → ℝ :=
    fun ρ => longCodeInfluence (restrict g (condMapInsert (j := j) ρ hii').1) j
  change IsPseudoRandomTwoToOne (2 * d)
    (C * ((∑ π ∈ condMaps n i i' j, longCodeInfluence (restrict g π) j ^ 2) /
        ((condMaps n i i' j).card : ℝ))
      + C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4)) F
  intro S₁ S₂ T hS hT
  let S : PairingSpec (n - 1) (2 * (2 * d)) :=
    PairingSpec.ofPairSystem (S₁ := S₁) (S₂ := S₂) (T := T) hS hT
  let Sc := complementSpec hii' (j := j) S
  let Sf := PairingSpec.cons i i' j Sc hii'
    (complementSpec_pairSet_disjoint hii' S).1
    (complementSpec_pairSet_disjoint hii' S).2
    (complementSpec_tgt_disjoint hii' S)
  have hbound' := hbound n Sf g hg
  rw [specMaps_single_eq_condMaps] at hbound'
  have hbound'' :
      (∑ π ∈ specMaps Sf, (longCodeInfluence (restrict g π) j) ^ 2) /
          ((specMaps Sf).card : ℝ) ≤
        C * ((∑ π ∈ condMaps n i i' j, longCodeInfluence (restrict g π) j ^ 2) /
          ((condMaps n i i' j).card : ℝ))
          + C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4) := by
    simpa [Sf] using hbound'
  calc
    twoToOneCondSq F S₁ S₂ T =
        (∑ ρ ∈ specMaps S, (longCodeInfluence
          (restrict g (condMapInsert (j := j) ρ hii').1) j) ^ 2) /
          ((specMaps S).card : ℝ) := by
            have htarget : twoToOneCondSq F S.fst S.snd S.tgt =
                (∑ ρ ∈ specMaps S, (longCodeInfluence
                  (restrict g (condMapInsert (j := j) ρ hii').1) j) ^ 2) /
                  ((specMaps S).card : ℝ) := by
              rw [twoToOneCondSq_eq]
            simpa [S, PairingSpec.ofPairSystem] using htarget
    _ = (∑ π ∈ specMaps Sf, (longCodeInfluence (restrict g π) j) ^ 2) /
          ((specMaps Sf).card : ℝ) := by
            symm
            exact condMaps_spec_average_reindex hii' S
              (fun π => longCodeInfluence (restrict g π) j ^ 2)
    _ ≤ _ := hbound''

/-- **The composition check for `TR19-141` Lemma 4.8** (`ERRATA.md` E20).

Lemma 4.9 is stated over `condMaps n i i' j`, and the hypercontractive input it needs is
Definition 2.11's conditional second moment `twoToOneCondSq` at a *complete* pair condition.  This
is the statement that the restated Lemma 4.8 supplies it: for any complete pair system whose
`0`-th pair is the influence pair `{i, i'} ↦ j`, the conditional second moment of
`G[π] = I_j[g|_π]` is at most `C` times its second moment over `condMaps n i i' j` — the
pre-conditioned space — plus a term that vanishes as `n → ∞`.

The proof is a pure translation: `PairingSpec.ofPairSystem` turns the pair system into a
`PairingSpec n (d+1)`, `twoToOneCondSq_eq` identifies the left-hand side with Lemma 4.8's, and
`specMaps_single_eq_condMaps` identifies the right-hand side with Lemma 4.8's.  Nothing beyond
Lemma 4.8 is used, so this checks the restatement. -/
theorem twoToOneCondSq_influence_restrict_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K)
    (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (n : ℕ) (i i' : Fin (2 * n)) (j : Fin n)
        (S₁ S₂ : Fin (d + 1) → Fin (2 * n)) (T : Fin (d + 1) → Fin n),
        IsPairSystem S₁ S₂ → Function.Injective T →
        S₁ 0 = i → S₂ 0 = i' → T 0 = j →
        ∀ g : LongCodeRealFunc m (2 * n),
          (∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0) →
          twoToOneCondSq (fun π => longCodeInfluence (restrict g π) j) S₁ S₂ T
            ≤ C * ((∑ π ∈ condMaps n i i' j, longCodeInfluence (restrict g π) j ^ 2)
                    / ((condMaps n i i' j).card : ℝ))
              + C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4) := by
  obtain ⟨C, C', hC, hC', h48⟩ := avgSq_influence_restrict_spec_le m hm K hK d
  refine ⟨C, C', hC, hC', ?_⟩
  rintro n i i' j S₁ S₂ T hS hT rfl rfl rfl g hg
  have h := h48 n (PairingSpec.ofPairSystem hS hT) g hg
  rw [specMaps_single_eq_condMaps] at h
  exact h

export Probability (avg_sq_pow_three_le_avg_one_sq_mul_avg_four fourthMoment_le_of_interpolation)
/-- A fourth-moment bound for the truncated low-degree part, uniform in `n` and `K`: for
`[0,1]`-valued `f`, `E[(f^{≤d}·1_E)⁴] ≤ Q(m, d)`.  This is the bounded-input consequence of the
degree-`d` `L² → L⁴` estimate; it is used below only to make Lemma 4.10's finite-`n` error tend
to zero. -/
theorem truncLowDegree_fourth_moment_le (m : ℕ) [NeZero m] (hm : 2 ≤ m) (d : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ n : ℕ, ∀ K : ℝ,
      ∀ f : LongCodeRealFunc m (2 * n), (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        Probability.avg (fun z => (truncLowDegree m n K d f z) ^ 4) ≤ Q := by
  let θ : ℝ := 1 / (4 * (m : ℝ))
  have hθpos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ : UniformQaryTheta24Bound (m : ℝ) θ := by
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by positivity
    have hsqrt : Real.sqrt (m : ℝ) ≤ m := by
      have hs := Real.sq_sqrt (le_of_lt hmpos)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (m : ℝ) ^ 3 := by gcongr
    have hmle_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have hm1 : (1 : ℝ) ≤ m := by nlinarith [hmR]
      calc
        (m : ℝ) = m * 1 * 1 := by ring
        _ ≤ m * m * m := by gcongr
        _ = m ^ 3 := by ring
    dsimp [θ]
    unfold UniformQaryTheta24Bound
    constructor
    · positivity
    constructor
    · field_simp
      nlinarith
    constructor
    · field_simp
      nlinarith [hm3, hmle_m3, hsqrt]
    · field_simp
      nlinarith [hm3]
  let Q : ℝ := (θ⁻¹ ^ (2 * d)) ^ 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    positivity
  refine ⟨Q, hQ, ?_⟩
  intro n K f hf
  have hproj : Probability.avg (fun x : LongCodePoint m (2 * n) =>
      (lowDegreePartReal d f x) ^ 2) ≤
      Probability.avg (fun x : LongCodePoint m (2 * n) => f x ^ 2) := by
    have hlow := sum_sq_eq (lowDegreePartReal d f)
    have hfull := sum_sq_eq f
    have hcoeff : ∀ α : LongCodePoint m (2 * n),
        Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n)
          (lowDegreePartReal d f) α) =
          if longCodeDegree (q := m) α ≤ d then
            Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) f α) else 0 := by
      intro α
      rw [longCodeFourierCoeffReal_lowDegreePartReal]
      by_cases hα : longCodeDegree (q := m) α ≤ d <;> simp [hα]
    rw [Finset.sum_congr rfl (fun α _ => hcoeff α)] at hlow
    have hsum :
        (∑ α : LongCodePoint m (2 * n),
          if longCodeDegree (q := m) α ≤ d then
            Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) f α) else 0)
          ≤ ∑ α : LongCodePoint m (2 * n),
            Complex.normSq (longCodeFourierCoeffReal (q := m) (R := 2 * n) f α) := by
      exact Finset.sum_le_sum fun α _ => by
        by_cases hα : longCodeDegree (q := m) α ≤ d
        · simp [hα]
        · simp [hα, Complex.normSq_nonneg]
    have hcard : (0 : ℝ) < (Fintype.card (LongCodePoint m (2 * n)) : ℝ) := by
      positivity
    rw [show Probability.avg (fun x : LongCodePoint m (2 * n) =>
          (lowDegreePartReal d f x) ^ 2) =
        (∑ x : LongCodePoint m (2 * n), lowDegreePartReal d f x ^ 2) /
          (Fintype.card (LongCodePoint m (2 * n)) : ℝ) by rfl,
      show Probability.avg (fun x : LongCodePoint m (2 * n) => f x ^ 2) =
        (∑ x : LongCodePoint m (2 * n), f x ^ 2) /
          (Fintype.card (LongCodePoint m (2 * n)) : ℝ) by rfl]
    rw [hlow, hfull]
    apply div_le_div_of_nonneg_right _ hcard.le
    exact mul_le_mul_of_nonneg_left hsum hcard.le
  have hf2 : Probability.avg (fun x : LongCodePoint m (2 * n) => f x ^ 2) ≤ 1 := by
    calc
      Probability.avg (fun x : LongCodePoint m (2 * n) => f x ^ 2) ≤
          Probability.avg (fun _ : LongCodePoint m (2 * n) => (1 : ℝ)) := by
        apply avg_le_avg
        intro z
        have hz := hf z
        nlinarith [hz.1, hz.2]
      _ = 1 := by simp [Probability.avg]
  have hlow2 : Probability.avg (fun x : LongCodePoint m (2 * n) =>
      (lowDegreePartReal d f x) ^ 2) ≤ 1 := hproj.trans hf2
  have hlow2nonneg : 0 ≤ Probability.avg (fun x : LongCodePoint m (2 * n) =>
      (lowDegreePartReal d f x) ^ 2) :=
    Probability.avg_nonneg (fun x => sq_nonneg _)
  have hlow2sq : (Probability.avg (fun x : LongCodePoint m (2 * n) =>
      (lowDegreePartReal d f x) ^ 2)) ^ 2 ≤ 1 := by
    nlinarith
  have hlow4 := lowDegreePartReal_fourth_moment_le
    (m := m) (R := 2 * n) (d := d) hθ hθpos f
  have htrunc : ∀ z : LongCodePoint m (2 * n),
      (truncLowDegree m n K d f z) ^ 4 ≤ (lowDegreePartReal d f z) ^ 4 := by
    intro z
    by_cases hz : z ∈ balancedSet m n K
    · simp [truncLowDegree, hz]
    · simp [truncLowDegree, hz]
      positivity
  calc
    Probability.avg (fun z : LongCodePoint m (2 * n) =>
        (truncLowDegree m n K d f z) ^ 4) ≤
        Probability.avg (fun z : LongCodePoint m (2 * n) =>
          (lowDegreePartReal d f z) ^ 4) := avg_le_avg htrunc
    _ ≤ Q * (Probability.avg (fun z : LongCodePoint m (2 * n) =>
          (lowDegreePartReal d f z) ^ 2)) ^ 2 := by
      simpa [Q] using hlow4
    _ ≤ Q * 1 := mul_le_mul_of_nonneg_left hlow2sq hQ
    _ = Q := by ring

/-- Lemma 3.2's bad set is Lemma 3.1's when *every* coordinate is degree-`d` uninfluential. -/
theorem noInfluentialFraction_le_badRestrictionFraction (n d : ℕ) (δ τ : ℝ)
    (f : LongCodeRealFunc m (2 * n)) (h : ∀ i, longCodeLowDegreeInfluence d f i ≤ τ) :
    ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
        / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
      ≤ badRestrictionFraction n d δ τ f := by
  classical
  have hS : (0 : ℝ) ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hS
  have hsub : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j)
      ⊆ univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ := by
    intro π hπ
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, hj, fun i _ => h i⟩⟩
  exact_mod_cast Finset.card_le_card hsub

/-- **Lemma 3.1's bad set is contained in Lemma 3.2's**: requiring in addition that neither
`f`-preimage of `j` be degree-`d` influential only shrinks the set of bad `π`. -/
theorem badRestrictionFraction_le_noInfluentialFraction (n d : ℕ) (δ τ : ℝ)
    (f : LongCodeRealFunc m (2 * n)) :
    badRestrictionFraction n d δ τ f
      ≤ ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
            ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j).card : ℝ)
          / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
  classical
  have hS : (0 : ℝ) ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by positivity
  refine div_le_div_of_nonneg_right ?_ hS
  have hsub : (univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
          ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ)
      ⊆ univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
        ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j := by
    intro π hπ
    obtain ⟨j, hj, _⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j, hj⟩⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Degree-`0` influences vanish: a character with `α i ≠ 0` has degree at least `1`. -/
theorem longCodeLowDegreeInfluence_zero (N : ℕ) (f : LongCodeRealFunc m N) (i : Fin N) :
    longCodeLowDegreeInfluence 0 f i = 0 := by
  classical
  rw [longCodeLowDegreeInfluence]
  refine Finset.sum_eq_zero ?_
  intro α hα
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
  exfalso
  have hmem : i ∈ longCodeSupport (q := m) α := by
    simp only [longCodeSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hα.1
  have hpos : 0 < (longCodeSupport (q := m) α).card := Finset.card_pos.2 ⟨i, hmem⟩
  have hdeg : longCodeDegree (q := m) α ≤ 0 := hα.2
  rw [longCodeDegree] at hdeg
  omega

/-- **Lemma 3.1's small regime on the no-influential-coordinate sub-range**: if in
addition *every* degree-`d` influence of `f` is at most `τ`, Lemma 3.2's small regime
(`noInfluential_smallRegime`) already gives the conclusion, because Lemma 3.1's bad set is the
smaller one. -/
theorem badRestriction_smallRegime_of_noInfluential (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, n ≤ N₀ → ∀ d : ℕ, ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        (∀ i, longCodeLowDegreeInfluence d f i ≤ τ) →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  obtain ⟨γ, hγ, hsmall⟩ := noInfluential_smallRegime m hm δ ζ hδ hζ
  refine ⟨γ, hγ, ?_⟩
  intro N₀
  obtain ⟨τ, hτ, hbound⟩ := hsmall N₀
  refine ⟨τ, hτ, ?_⟩
  intro n hn d f hf htail hinf
  exact (badRestrictionFraction_le_noInfluentialFraction n d δ τ f).trans
    (hbound n hn d f hf htail hinf)

/-- **Lemma 3.1's small regime at `d = 0`**, with *no* extra hypothesis: at
degree `0` every low-degree influence vanishes identically, so
`badRestriction_smallRegime_of_noInfluential` applies. -/
theorem badRestriction_smallRegime_degZero (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, n ≤ N₀ → ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass 0 f ≤ γ →
        badRestrictionFraction n 0 δ τ f ≤ ζ := by
  obtain ⟨γ, hγ, h⟩ := badRestriction_smallRegime_of_noInfluential m hm δ ζ hδ hζ
  refine ⟨γ, hγ, ?_⟩
  intro N₀
  obtain ⟨τ, hτ, hb⟩ := h N₀
  exact ⟨τ, hτ, fun n hn f hf htail =>
    hb n hn 0 f hf htail (fun i => by rw [longCodeLowDegreeInfluence_zero]; exact hτ.le)⟩

/-- `I_i[f] ≤ I_i^{≤d}[f] + ‖f^{>d}‖₂²`.  A character `α` with `α i ≠ 0` either has degree at most
`d`, and is then counted by the degree-`d` influence, or has degree more than `d`, and is then
counted by the high-degree Fourier mass. -/
theorem longCodeInfluence_le_lowDegreeInfluence_add {R : ℕ} (d : ℕ)
    (u : LongCodeRealFunc m R) (i : Fin R) :
    longCodeInfluence u i
      ≤ longCodeLowDegreeInfluence d u i + longCodeHighDegreeFourierMass d u := by
  classical
  rw [longCodeInfluence_eq]
  set c : LongCodePoint m R → ℝ :=
    fun α => Complex.normSq (longCodeFourierCoeffReal (q := m) (R := R) u α) with hc
  have hcnn : ∀ α, 0 ≤ c α := fun α => Complex.normSq_nonneg _
  have hsplit :
      (∑ α ∈ (univ.filter fun α : LongCodePoint m R => α i ≠ 0).filter
            fun α => longCodeDegree (q := m) α ≤ d, c α)
        + (∑ α ∈ (univ.filter fun α : LongCodePoint m R => α i ≠ 0).filter
            fun α => ¬ longCodeDegree (q := m) α ≤ d, c α)
        = ∑ α ∈ univ.filter fun α : LongCodePoint m R => α i ≠ 0, c α :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [longCodeLowDegreeInfluence, Finset.filter_filter]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun α _ _ => hcnn α
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
    exact not_le.1 hα.2

/-- **The crude, balance-free bound on the conditional pull-back distribution.**  `ν̃_{2n,m} ≤ 1`
pointwise (`pullbackDistCond_le_one`), so for a nonnegative `h`,
`E_{ν̃}[h] ≤ ∑_z h(z) = m^{2n} · E_unif[h]`.

Unlike `expectation_pullbackDistCond_le` this needs **no** hypothesis on the support of `h`; the
price is the factor `m^{2n}`, which is affordable exactly when `n` is bounded by a constant fixed
in advance.  This is the `n`-below-the-threshold case of `expectation_pullbackDistCond_le`,
isolated so that it can be used with no `K` at all. -/
theorem expectation_pullbackDistCond_le_crude (m n : ℕ) [NeZero m] (i i' : Fin (2 * n))
    (j : Fin n) (h : LongCodeRealFunc m (2 * n)) (hpos : ∀ z, 0 ≤ h z) :
    (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
      ≤ (m : ℝ) ^ (2 * n) * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
  classical
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmp : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  rw [mul_div_cancel₀ _ (ne_of_gt hmp)]
  calc (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
      ≤ ∑ z : LongCodePoint m (2 * n), 1 * h z :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_right (pullbackDistCond_le_one m n i i' j z) (hpos z)
    _ = ∑ z : LongCodePoint m (2 * n), h z := by simp

/-- **Lemma 4.6 with the crude constant `2 m^{2n}` and no balance hypothesis.**  This is
`influence_restrict_le` with `expectation_pullbackDistCond_le` replaced by
`expectation_pullbackDistCond_le_crude`; the truncation `g = f^{≤d} 1_E` — the whole reason §4
introduces the set `E` — is therefore not needed, and the bound applies to `f` itself.

The constant `2 m^{2n}` is useless for large `n`, but for `n` below a threshold fixed in advance
it is a constant, and it is what makes the bounded regime of Lemma 3.1 go through. -/
theorem influence_restrict_le_crude (m n : ℕ) [NeZero m] (g : LongCodeRealFunc m (2 * n))
    (j : Fin n) (i i' : Fin (2 * n)) (hii' : i ≠ i') :
    (∑ π ∈ condMaps n i i' j, longCodeInfluence (restrict g π) j)
        / ((condMaps n i i' j).card : ℝ)
      ≤ 2 * (m : ℝ) ^ (2 * n) * (longCodeInfluence g i + longCodeInfluence g i') := by
  classical
  have hInonneg : 0 ≤ longCodeInfluence g i + longCodeInfluence g i' :=
    add_nonneg (longCodeInfluence_nonneg g i) (longCodeInfluence_nonneg g i')
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmpow : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  set T : Finset (TwoToOne (Fin (2 * n)) (Fin n)) := condMaps n i i' j with hT
  set A : ℝ := ∑ π ∈ T, longCodeInfluence (restrict g π) j with hA
  rcases Nat.eq_zero_or_pos T.card with hTc | hTc
  · rw [hTc]
    simp only [Nat.cast_zero, div_zero]
    positivity
  have hTcR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTc
  have hN₁ : (0 : ℝ) < (Fintype.card (LongCodePoint m n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN₁ne : (Fintype.card (LongCodePoint m n) : ℝ) ≠ 0 := ne_of_gt hN₁
  have hTne : ((condMaps n i i' j).card : ℝ) ≠ 0 := by rw [← hT]; exact ne_of_gt hTcR
  set Q : ℝ := ∑ z : LongCodePoint m (2 * n),
    (pullbackCondCount m n i i' j z : ℝ) * sqDiffPair g i i' z with hQdef
  set Pmass : ℝ := ∑ z : LongCodePoint m (2 * n),
    pullbackDistCond m n i i' j z * sqDiffPair g i i' z with hPmassdef
  -- (1) the conditional sum of influences, via Lemma 2.4
  have h1 : 2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) * A = Q := by
    rw [hQdef, ← sum_cond_pullback m n i i' j (sqDiffPair g i i'), hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hπ' := (Finset.mem_filter.1 hπ).2
    exact influence_restrict_eq g π hii' hπ'.1 hπ'.2
  -- (2) `Pmass` is `Q` normalized
  have h2 : Pmass * ((T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) = Q := by
    rw [hPmassdef, hQdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold pullbackDistCond
    rw [hT]
    field_simp
  -- (3) the crude bound `expectation_pullbackDistCond_le_crude`, in place of Remark 4.3
  have h3 : Pmass ≤ (m : ℝ) ^ (2 * n)
      * ((∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z) / (m : ℝ) ^ (2 * n)) :=
    expectation_pullbackDistCond_le_crude m n i i' j (sqDiffPair g i i')
      (fun z => sqDiffPair_nonneg g i i' z)
  -- (4) the splitting of the paired shift
  have h4 : (∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z)
      ≤ 4 * (m : ℝ) * (m : ℝ) ^ (2 * n)
          * (longCodeInfluence g i + longCodeInfluence g i') := by
    have := sum_sqDiffPair_le g i i'
    rwa [show ((Fintype.card (LongCodePoint m (2 * n)) : ℝ)) = (m : ℝ) ^ (2 * n) by
      rw [card_longCodePoint]; push_cast; ring] at this
  have h5 : Pmass ≤ 4 * (m : ℝ) ^ (2 * n) * (m : ℝ)
      * (longCodeInfluence g i + longCodeInfluence g i') := by
    refine h3.trans ?_
    rw [mul_div_cancel₀ _ (ne_of_gt hmpow)]
    calc (∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z)
        ≤ 4 * (m : ℝ) * (m : ℝ) ^ (2 * n)
            * (longCodeInfluence g i + longCodeInfluence g i') := h4
      _ = 4 * (m : ℝ) ^ (2 * n) * (m : ℝ)
            * (longCodeInfluence g i + longCodeInfluence g i') := by ring
  -- (5) cancel the size of `[m]^n`
  have h6 : 2 * (m : ℝ) * A = Pmass * (T.card : ℝ) := by
    refine mul_right_cancel₀ hN₁ne ?_
    calc 2 * (m : ℝ) * A * (Fintype.card (LongCodePoint m n) : ℝ)
        = 2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) * A := by ring
      _ = Q := h1
      _ = Pmass * ((T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) := h2.symm
      _ = Pmass * (T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) := by ring
  rw [div_le_iff₀ hTcR]
  have h7 : 2 * (m : ℝ) * A
      ≤ 2 * (m : ℝ)
        * (2 * (m : ℝ) ^ (2 * n) * (longCodeInfluence g i + longCodeInfluence g i')
            * (T.card : ℝ)) := by
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_right h5 hTcR.le]
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- **Markov inside one fibre.**  If every `π` in `X` sends both `i` and `i'` to `j` and has
`I_j[f|_π] ≥ δ`, then `X` is small: `δ |X| ≤ |S_{2n,n}| · 2 m^{2n} · b`, where `b` bounds
`I_i[f] + I_{i'}[f]`.

This is the only place the crude Lemma 4.6 (`influence_restrict_le_crude`) is used, and it is used
once per ordered pair `(i, i')` — no union bound over the *right* coordinates has happened yet. -/
theorem card_mul_le_of_influence_bound (m n : ℕ) [NeZero m] {δ b : ℝ} (hb : 0 ≤ b)
    (f : LongCodeRealFunc m (2 * n)) (j : Fin n) (i i' : Fin (2 * n)) (hii' : i ≠ i')
    (hbound : longCodeInfluence f i + longCodeInfluence f i' ≤ b)
    (X : Finset (TwoToOne (Fin (2 * n)) (Fin n)))
    (hX : ∀ π ∈ X, (π.1 i = j ∧ π.1 i' = j) ∧ δ ≤ longCodeInfluence (restrict f π) j) :
    δ * (X.card : ℝ)
      ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (2 * (m : ℝ) ^ (2 * n) * b) := by
  classical
  set T : Finset (TwoToOne (Fin (2 * n)) (Fin n)) := condMaps n i i' j with hT
  have hmpow : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hXT : X ⊆ T := fun π hπ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hX π hπ).1⟩
  have h1 : δ * (X.card : ℝ) ≤ ∑ π ∈ X, longCodeInfluence (restrict f π) j := by
    calc δ * (X.card : ℝ) = ∑ _π ∈ X, δ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ π ∈ X, longCodeInfluence (restrict f π) j :=
          Finset.sum_le_sum fun π hπ => (hX π hπ).2
  have h2 : (∑ π ∈ X, longCodeInfluence (restrict f π) j)
      ≤ ∑ π ∈ T, longCodeInfluence (restrict f π) j :=
    Finset.sum_le_sum_of_subset_of_nonneg hXT fun π _ _ => longCodeInfluence_nonneg _ _
  have h3 : (∑ π ∈ T, longCodeInfluence (restrict f π) j)
      ≤ (T.card : ℝ) * (2 * (m : ℝ) ^ (2 * n) * b) := by
    rcases Nat.eq_zero_or_pos T.card with h0 | hpos
    · have hempty : T = ∅ := Finset.card_eq_zero.1 h0
      rw [hempty]
      simp
    · have hposR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
      have hc := influence_restrict_le_crude m n f j i i' hii'
      rw [← hT, div_le_iff₀ hposR] at hc
      refine hc.trans ?_
      have hstep : 2 * (m : ℝ) ^ (2 * n) * (longCodeInfluence f i + longCodeInfluence f i')
          ≤ 2 * (m : ℝ) ^ (2 * n) * b := by
        have : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (2 * n) := by positivity
        nlinarith [hbound]
      nlinarith [hposR.le, hstep]
  have h4 : (T.card : ℝ) ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Finset.card_le_univ T
  have h5 : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (2 * n) * b := by positivity
  calc δ * (X.card : ℝ) ≤ ∑ π ∈ T, longCodeInfluence (restrict f π) j := h1.trans h2
    _ ≤ (T.card : ℝ) * (2 * (m : ℝ) ^ (2 * n) * b) := h3
    _ ≤ (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * (2 * (m : ℝ) ^ (2 * n) * b) :=
        mul_le_mul_of_nonneg_right h4 h5

/-- **Lemma 3.1 for `n` below a threshold `M` that is fixed *before* `γ`**.

This is `badRestriction_smallRegime` with exactly one quantifier moved: there `γ` is produced
before the threshold `N₀` and has to work for every threshold at once, here `γ` may depend on `M`.
`badRestriction_smallRegime` below proves the statement with the stronger order.

The proof is the crude one, and it is available precisely because `γ` may depend on `M`:

* `I_i[f] ≤ I_i^{≤d}[f] + ‖f^{>d}‖₂² ≤ τ + γ` for the two preimages of a *bad* `j`
  (`longCodeInfluence_le_lowDegreeInfluence_add`; this is where Lemma 3.1's extra clause
  `π⁻¹(j) ∩ L = ∅` is used, and it is the only place it is used);
* Lemma 4.6 with the crude constant `2 m^{2n}` and *no* truncation `g = f^{≤d} 1_E`
  (`influence_restrict_le_crude`), then Markov, bounds each fibre `{π : π⁻¹(j) = {i,i'}}`
  (`card_mul_le_of_influence_bound`);
* a union bound over the at most `n · (2n)²` pairs `(j, (i,i'))`, which costs a factor
  `n³ m^{2n} ≤ M³ m^{2M}` on `τ + γ` — affordable, and *only* affordable, because both `τ` and `γ`
  are chosen after `M`.

The boundedness hypothesis `f z ∈ [0,1]` is not needed for this argument; it is kept so that the
statement is comparable, hypothesis for hypothesis, with `badRestriction_smallRegime`. -/
theorem badRestriction_boundedRegime (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) (M : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, n ≤ M → ∀ d : ℕ, ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  classical
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  set V : ℝ := 16 * ((M : ℝ) + 1) ^ 3 * (m : ℝ) ^ (2 * M) with hVdef
  have hV : 0 < V := by rw [hVdef]; positivity
  refine ⟨δ * ζ / (4 * V), by positivity, δ * ζ / (4 * V), by positivity, ?_⟩
  intro n hn d f _hf htail
  set γ : ℝ := δ * ζ / (4 * V) with hγdef
  set τ : ℝ := δ * ζ / (4 * V) with hτdef
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  have hS : (0 : ℝ) < (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hmpow : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  -- the bad set, its slices by the right coordinate `j`, and their slices by the fibre `(i,i')`
  set Bj : Fin n → Finset (TwoToOne (Fin (2 * n)) (Fin n)) := fun j =>
    univ.filter fun π => δ ≤ longCodeInfluence (restrict f π) j ∧
      ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ with hBjdef
  set Pairs : Finset (Fin (2 * n) × Fin (2 * n)) := univ.filter fun p => p.1 ≠ p.2 with hPairsdef
  set Cp : Fin n → Fin (2 * n) × Fin (2 * n) → Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    fun j p => (Bj j).filter fun π => π.1 p.1 = j ∧ π.1 p.2 = j with hCpdef
  set B : Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
    univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
      ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
        ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ with hBdef
  -- (a) the union bound over the right coordinates
  have hBsub : B ⊆ (univ : Finset (Fin n)).biUnion Bj := by
    intro π hπ
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hπ).2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  -- (b) the union bound over the ordered pairs realising the fibre
  have hBjsub : ∀ j : Fin n, Bj j ⊆ Pairs.biUnion (Cp j) := by
    intro j π hπ
    have hfib : 1 < (univ.filter fun l : Fin (2 * n) => π.1 l = j).card := by
      rw [π.2 j]; norm_num
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hfib
    refine Finset.mem_biUnion.2 ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hπ, ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩⟩
  -- (c) each fibre slice is small
  set E : ℝ := (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
      * (2 * (m : ℝ) ^ (2 * n) * (2 * (τ + γ))) / δ with hEdef
  have hCpcard : ∀ (j : Fin n) (p : Fin (2 * n) × Fin (2 * n)), p ∈ Pairs →
      ((Cp j p).card : ℝ) ≤ E := by
    intro j p hp
    have hii' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    rcases Finset.eq_empty_or_nonempty (Cp j p) with hemp | ⟨π₀, hπ₀⟩
    · rw [hemp, hEdef]
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · -- the two preimages of `j` are not degree-`d` influential, hence have small full influence
      have hπ₀' := Finset.mem_filter.1 hπ₀
      have hτcond : ∀ i, π₀.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ :=
        ((Finset.mem_filter.1 hπ₀'.1).2).2
      have hb1 : longCodeInfluence f p.1 ≤ τ + γ :=
        (longCodeInfluence_le_lowDegreeInfluence_add d f p.1).trans
          (add_le_add (hτcond p.1 hπ₀'.2.1) htail)
      have hb2 : longCodeInfluence f p.2 ≤ τ + γ :=
        (longCodeInfluence_le_lowDegreeInfluence_add d f p.2).trans
          (add_le_add (hτcond p.2 hπ₀'.2.2) htail)
      have hbound : longCodeInfluence f p.1 + longCodeInfluence f p.2 ≤ 2 * (τ + γ) := by
        linarith
      have hmain := card_mul_le_of_influence_bound m n (by positivity) f j p.1 p.2 hii'
        hbound (Cp j p) (fun π hπ => by
          have h' := Finset.mem_filter.1 hπ
          exact ⟨h'.2, ((Finset.mem_filter.1 h'.1).2).1⟩)
      rw [hEdef, le_div_iff₀ hδ]
      linarith [hmain]
  -- (d) assemble the two union bounds
  have hcard1 : B.card ≤ ∑ j : Fin n, (Bj j).card :=
    (Finset.card_le_card hBsub).trans (Finset.card_biUnion_le)
  have hcard2 : ∀ j : Fin n, ((Bj j).card : ℝ) ≤ ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := by
    intro j
    have h := (Finset.card_le_card (hBjsub j)).trans (Finset.card_biUnion_le)
    calc ((Bj j).card : ℝ) ≤ ((∑ p ∈ Pairs, (Cp j p).card : ℕ) : ℝ) := by exact_mod_cast h
      _ = ∑ p ∈ Pairs, ((Cp j p).card : ℝ) := by push_cast; rfl
  have hEnn : 0 ≤ E := by rw [hEdef]; positivity
  have hPairs4 : (Pairs.card : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
    have h := Finset.card_le_univ Pairs
    rw [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Pairs.card : ℝ) ≤ ((2 * n * (2 * n) : ℕ) : ℝ) := by exact_mod_cast h
    calc (Pairs.card : ℝ) ≤ ((2 * n * (2 * n) : ℕ) : ℝ) := h'
      _ = (2 * (n : ℝ)) ^ 2 := by push_cast; ring
  have hstep : (B.card : ℝ) ≤ (n : ℝ) * ((2 * (n : ℝ)) ^ 2 * E) := by
    have h1 : (B.card : ℝ) ≤ ∑ j : Fin n, ((Bj j).card : ℝ) := by
      calc (B.card : ℝ) ≤ ((∑ j : Fin n, (Bj j).card : ℕ) : ℝ) := by exact_mod_cast hcard1
        _ = ∑ j : Fin n, ((Bj j).card : ℝ) := by push_cast; rfl
    have h2 : ∀ j : Fin n, ((Bj j).card : ℝ) ≤ (2 * (n : ℝ)) ^ 2 * E := by
      intro j
      refine (hcard2 j).trans ?_
      calc (∑ p ∈ Pairs, ((Cp j p).card : ℝ)) ≤ ∑ _p ∈ Pairs, E :=
            Finset.sum_le_sum fun p hp => hCpcard j p hp
        _ = (Pairs.card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ)) ^ 2 * E := mul_le_mul_of_nonneg_right hPairs4 hEnn
    refine h1.trans ?_
    calc (∑ j : Fin n, ((Bj j).card : ℝ)) ≤ ∑ _j : Fin n, (2 * (n : ℝ)) ^ 2 * E :=
          Finset.sum_le_sum fun j _ => h2 j
      _ = (n : ℝ) * ((2 * (n : ℝ)) ^ 2 * E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- (e) the arithmetic: `8 n³ m^{2n} ≤ V`
  have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hpowle : (m : ℝ) ^ (2 * n) ≤ (m : ℝ) ^ (2 * M) :=
    pow_le_pow_right₀ hm1 (by omega)
  have hVge : 8 * (n : ℝ) ^ 3 * (m : ℝ) ^ (2 * n) ≤ V := by
    rw [hVdef]
    have h1 : (n : ℝ) ^ 3 ≤ ((M : ℝ) + 1) ^ 3 := by
      refine pow_le_pow_left₀ hnn (by linarith) 3
    have h2 : (0 : ℝ) < ((M : ℝ) + 1) ^ 3 := by positivity
    nlinarith [hmpow.le, hpowle, h1, h2, pow_pos hm0 (2 * M)]
  have hEval : (n : ℝ) * ((2 * (n : ℝ)) ^ 2 * E)
      ≤ ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := by
    have hτγ : τ + γ = δ * ζ / (2 * V) := by rw [hγdef, hτdef]; field_simp; ring
    have hEeq : E = (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
        * (2 * (m : ℝ) ^ (2 * n) * ζ) / V := by
      rw [hEdef, hτγ]
      field_simp
    have hLHS : (n : ℝ) * ((2 * (n : ℝ)) ^ 2
          * ((Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)
              * (2 * (m : ℝ) ^ (2 * n) * ζ) / V))
        = (8 * (n : ℝ) ^ 3 * (m : ℝ) ^ (2 * n))
            * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)) / V := by
      field_simp
      ring
    rw [hEeq, hLHS, div_le_iff₀ hV]
    have hkey : 8 * (n : ℝ) ^ 3 * (m : ℝ) ^ (2 * n)
        * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ))
        ≤ V * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)) :=
      mul_le_mul_of_nonneg_right hVge (by positivity)
    calc 8 * (n : ℝ) ^ 3 * (m : ℝ) ^ (2 * n)
          * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ))
        ≤ V * (ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ)) := hkey
      _ = ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) * V := by ring
  rw [badRestrictionFraction, div_le_iff₀ hS]
  calc ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
          ∃ j : Fin n, δ ≤ longCodeInfluence (restrict f π) j ∧
            ∀ i, π.1 i = j → longCodeLowDegreeInfluence d f i ≤ τ).card : ℝ)
      = (B.card : ℝ) := by rw [hBdef]
    _ ≤ (n : ℝ) * ((2 * (n : ℝ)) ^ 2 * E) := hstep
    _ ≤ ζ * (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) := hEval

/-- **Lemma 3.1 for `n` below a prescribed threshold.**  Retain the coordinates
`L = {i | τ < I_i^{≤d}(f)}` by conditional averaging.  The bounded residual has energy at most
`γ + 2nτ`, and on a fibre disjoint from `L` it has the same restricted influence as `f`.  Apply
`noInfluential_smallRegime` at degree zero to `(f - E[f|L] + 1)/2`.

The quantifier order is that of Remark 3.3: `γ` precedes both the threshold and the degree.
`ugTest_soundness` does not use this theorem: it fixes the source soundness `η` after the
threshold `N₀` and uses `exists_strategy_winProb_ge_inv` (value `≥ 1/n'`) for the range
`n' ≤ N₀`, so it needs only `decode_of_badRestriction_largeRegime`. -/
theorem badRestriction_smallRegime (m : ℕ) [NeZero m] (hm : 2 ≤ m) (δ ζ : ℝ)
    (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N₀ : ℕ, ∃ τ : ℝ, 0 < τ ∧
      ∀ n : ℕ, n ≤ N₀ → ∀ d : ℕ, ∀ f : LongCodeRealFunc m (2 * n),
        (∀ z, f z ∈ Set.Icc (0 : ℝ) 1) →
        longCodeHighDegreeFourierMass d f ≤ γ →
        badRestrictionFraction n d δ τ f ≤ ζ := by
  classical
  obtain ⟨γ, hγ, hsmall⟩ := noInfluential_smallRegime m hm (δ / 4) ζ (by positivity) hζ
  refine ⟨γ, hγ, ?_⟩
  intro N₀
  obtain ⟨η, hη, hsmall⟩ := hsmall N₀
  let τ := γ / ((N₀ : ℝ) + 1)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  refine ⟨τ, hτ, ?_⟩
  intro n hn d f hf htail
  let L : Finset (Fin (2 * n)) := univ.filter (fun i => τ < longCodeLowDegreeInfluence d f i)
  let g := longCodeRetainAverage L f
  let h : LongCodeRealFunc m (2 * n) := fun z => (f z - g z + 1) / 2
  have hg (z : LongCodePoint m (2 * n)) : g z ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact Probability.avg_nonneg (fun y => (hf _).1)
    · have h' := Probability.avg_le_avg (fun y : LongCodePoint m (2 * n) =>
        (hf (fun i => if i ∈ L then z i else y i)).2)
      rw [Probability.avg_const] at h'
      exact h'
  have hh (z : LongCodePoint m (2 * n)) : h z ∈ Set.Icc (0 : ℝ) 1 := by
    have hfz := hf z
    have hgz := hg z
    dsimp [h]
    constructor <;> linarith [hfz.1, hfz.2, hgz.1, hgz.2]
  have hlow : ∑ i ∈ univ.filter (fun i : Fin (2 * n) => i ∉ L),
      longCodeLowDegreeInfluence d f i ≤ 2 * (n : ℝ) * τ := by
    calc
      _ ≤ ∑ i ∈ univ.filter (fun i : Fin (2 * n) => i ∉ L), τ := by
        apply sum_le_sum
        intro i hi
        have hiL := (mem_filter.mp hi).2
        have hnot : ¬ τ < longCodeLowDegreeInfluence d f i := by
          intro hlt
          exact hiL (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        exact le_of_not_gt hnot
      _ ≤ ∑ _ : Fin (2 * n), τ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hτ.le)
      _ = _ := by simp
  have henergy : Probability.avg (fun z => (f z - g z) ^ 2) ≤ γ + 2 * (n : ℝ) * τ :=
    (avg_sq_sub_retainAverage_le L d f).trans (add_le_add htail hlow)
  have hbudget : (γ + 2 * (n : ℝ) * τ)/4 ≤ γ := by
    have hnR : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
    have hNt : ((N₀ : ℝ) + 1) * τ = γ := by dsimp [τ]; field_simp
    nlinarith [hτ.le, mul_le_mul_of_nonneg_right hnR hτ.le]
  have hvar : longCodeVariance h ≤ γ := by
    apply (longCodeVariance_le_avg_sq_sub h (1 / 2)).trans
    have heq : Probability.avg (fun z => (h z - 1 / 2) ^ 2) =
        Probability.avg (fun z => (f z - g z) ^ 2) / 4 := by
      have hpt (z : LongCodePoint m (2 * n)) :
          (h z - 1 / 2) ^ 2 = (1 / 4) * (f z - g z) ^ 2 := by dsimp [h]; ring
      simp_rw [hpt]
      rw [Probability.avg_mul_left]
      ring
    rw [heq]
    exact (div_le_div_of_nonneg_right henergy (by norm_num)).trans hbudget
  have htail0 : longCodeHighDegreeFourierMass 0 h ≤ γ := by
    have heq : longCodeHighDegreeFourierMass 0 h = longCodeVariance h := by
      rw [longCodeVariance_eq_sum_nonzero_fourierMass]
      apply sum_congr _ (fun _ _ => rfl)
      ext α
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hpos hzero
        subst α
        simp [longCodeDegree, longCodeSupport] at hpos
      · intro hnonzero
        exact one_le_longCodeDegree hnonzero
    rw [heq]
    exact hvar
  have hprob := hsmall n hn 0 h hh htail0 (fun i => by
    rw [longCodeLowDegreeInfluence_zero]; exact hη.le)
  apply le_trans _ hprob
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro π hπ
  obtain ⟨j, hj, hpre⟩ := (mem_filter.mp hπ).2
  refine mem_filter.mpr ⟨mem_univ _, j, ?_⟩
  have hdep : ∀ x y : LongCodePoint m (2 * n), (∀ i ∈ L, x i = y i) → g x = g y := by
    intro x y hxy
    apply congrArg Probability.avg
    funext z
    congr 1
    funext i
    by_cases hi : i ∈ L <;> simp [hi, hxy]
  have havoid : ∀ i ∈ L, π.1 i ≠ j := by
    intro i hi hij
    have hlt := (mem_filter.mp hi).2
    exact (not_lt_of_ge (hpre i hij)) hlt
  have hi := longCodeInfluence_restrict_retainedResidual f g L hdep π j havoid
  change longCodeInfluence (restrict h π) j = _ at hi
  rw [hi]
  exact div_le_div_of_nonneg_right hj (by norm_num)

end

end UniqueGames.RichGames
