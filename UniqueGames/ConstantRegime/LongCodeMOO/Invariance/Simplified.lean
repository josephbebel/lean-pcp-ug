import UniqueGames.LongCodeMOO.Invariance.Paper

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Invariance.Simplified

Simplified uniform-`q` MOO invariance bounds.

The exact paper-strength theorem uses the prefactor

`((1 : ℝ) / 3) * d * (8 * sqrt q)^d`.

For note-level use it is convenient to collapse this to the coarser bound

`(10 * sqrt q)^d`

when `d ≥ 1`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem mooUniformQary_prefactor_le_ten_pow
    (d : ℕ) :
    ((1 : ℝ) / 3) * d * 8 ^ d ≤ 10 ^ d := by
  have hstep :
      ∀ n : ℕ,
        4 ≤ n →
        (((1 : ℝ) / 3) * n * 8 ^ n ≤ 10 ^ n) →
        (((1 : ℝ) / 3) * (n + 1) * 8 ^ (n + 1) ≤ 10 ^ (n + 1)) := by
    intro n hn hprev
    have hnpos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) hn
    have hratio : 8 * (((n : ℝ) + 1) / n) ≤ 10 := by
      have hfrac : (((n : ℝ) + 1) / n) ≤ 5 / 4 := by
        have hnle : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := hnpos
        have hmul : 4 * (n + 1 : ℝ) ≤ 5 * n := by nlinarith
        exact (div_le_iff₀ hn0).2 (by nlinarith)
      nlinarith
    calc
      ((1 : ℝ) / 3) * (n + 1) * 8 ^ (n + 1)
        = 8 * (((n : ℝ) + 1) / n) * (((1 : ℝ) / 3) * n * 8 ^ n) := by
            field_simp [ne_of_gt hnpos]
            ring_nf
      _ ≤ 10 * (10 ^ n) := by
            gcongr
      _ = 10 ^ (n + 1) := by
            rw [show (10 : ℝ) * 10 ^ n = 10 ^ 1 * 10 ^ n by norm_num]
            rw [← pow_add]
            simp [Nat.add_comm]
  have hbase : ∀ n : ℕ, n ≤ 4 → ((1 : ℝ) / 3) * n * 8 ^ n ≤ 10 ^ n := by
    intro n hn
    interval_cases n <;> norm_num
  by_cases h4 : d ≤ 4
  · exact hbase d h4
  · have hd4 : 4 ≤ d := by omega
    have htail : ∀ m : ℕ, ((1 : ℝ) / 3) * (m + 4) * 8 ^ (m + 4) ≤ 10 ^ (m + 4) := by
      intro m
      induction m with
      | zero =>
          norm_num
      | succ m hm =>
          have hm4 : 4 ≤ m + 4 := by omega
          have hm' : ((1 : ℝ) / 3) * ((m + 4 : ℕ) : ℝ) * 8 ^ (m + 4) ≤ 10 ^ (m + 4) := by
            simpa using hm
          have hsucc := hstep (m + 4) hm4 hm'
          have hcast : ((m : ℝ) + 1 + 4) = (m : ℝ) + 4 + 1 := by ring
          simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, hcast] using hsucc
    have hsub : (d - 4) + 4 = d := Nat.sub_add_cancel hd4
    have hsubR : (((d - 4 : ℕ) : ℝ) + 4) = d := by
      exact_mod_cast hsub
    simpa [hsub, hsubR] using htail (d - 4)

theorem mooUniformQaryPaperScalarError_le_simple
    {q : ℕ} [NeZero q] (d : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    mooUniformQaryPaperScalarError q d τ
      ≤
    (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
  unfold mooUniformQaryPaperScalarError
  have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  calc
    ((1 : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)
      = (((1 : ℝ) / 3) * d * 8 ^ d) * (Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
          rw [mul_pow]
          ring
    _ ≤ 10 ^ d * (Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
          gcongr
          exact mooUniformQary_prefactor_le_ten_pow d
    _ = (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
          rw [mul_pow]

theorem mooUniformQaryPaperTestError_le_simple
    {q : ℕ} [NeZero q] (d : ℕ)
    (τ M : ℝ) (hτ : 0 ≤ τ) (hM : 0 ≤ M) :
    mooUniformQaryPaperTestError q d τ M
      ≤
    M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
  unfold mooUniformQaryPaperTestError
  calc
    M * mooUniformQaryPaperScalarError q d τ
      ≤ M * ((10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)) := by
          gcongr
          exact mooUniformQaryPaperScalarError_le_simple (q := q) d τ hτ
    _ = M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by ring

theorem mooUniformQaryThirdDerivInvariancePaperBound_simplified
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hpaper : MooUniformQaryThirdDerivInvariancePaperBound q ρ) :
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      1 ≤ d →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |gaussianMean n s - 1 / q|
            ≤ (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
          |longCodeLowDegreeWeightedFourierMass (q := q) (R := R) (1 - γ) d h -
              Gaussian.gaussianNoiseStability n ρ s|
            ≤ (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) ∧
          ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
            MooUniformThirdDerivBound Ψ M →
            0 ≤ M →
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean n (fun z => Ψ (s z))|
              ≤ M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
  intro γ d τ hγ0 hγ1 hd hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hpaper γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf with
    ⟨n, s, hsMeas, hsInt, hsSqInt, hsMean, hsStab, hΨ⟩
  refine ⟨n, s, hsMeas, hsInt, hsSqInt, ?_, ?_, ?_⟩
  · exact le_trans hsMean
      (mooUniformQaryPaperScalarError_le_simple (q := q) d τ (le_of_lt hτ0))
  · exact le_trans hsStab
      (mooUniformQaryPaperScalarError_le_simple (q := q) d τ (le_of_lt hτ0))
  · intro Ψ M hC3 hM
    have hsimple :
        ((M : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)
          ≤
        M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
      have hscalar :=
        mooUniformQaryPaperScalarError_le_simple (q := q) d τ (le_of_lt hτ0)
      calc
        ((M : ℝ) / 3) * d * (8 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)
          = M * mooUniformQaryPaperScalarError q d τ := by
              unfold mooUniformQaryPaperScalarError
              ring
        _ ≤ M * ((10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ)) := by
              exact mul_le_mul_of_nonneg_left hscalar hM
        _ = M * (10 * Real.sqrt q) ^ d * τ ^ (1 / 2 : ℝ) := by
              ring
    exact le_trans (hΨ Ψ M hC3) hsimple

end

end UniqueGames.ConstantRegime
