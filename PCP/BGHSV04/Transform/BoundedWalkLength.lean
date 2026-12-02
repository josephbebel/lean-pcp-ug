import PCP.BGHSV04.Transform.ErrorReduction

/-!
# Lemma 2.11 with an explicitly bounded walk length

Lemma 2.11 reduces the soundness error of a robust PCPP verifier by running it on the vertices of
an expander walk (Goldreich's expander-walk hitter).
`goldreichPoweredWalkHitterRepeat_of_parameters` (module `PCP.BGHSV04.Transform.ErrorReduction`)
gives a walk length `t` with only `0 < t`, so the factor `t` it multiplies into the query count
cannot be bounded by `poly(m, log n, 1/γ, 1/δ)`.  This file proves versions with the explicit
upper bound `goldreichWalkLengthBound s ε γ` on `t`.

**The bound is not logarithmic.**  The walk length must satisfy two conditions: the Boolean
hitting estimate `((1+s)/2)^{t-1} ≤ ε` (logarithmic in `1/ε`) and the real-valued deviation bound
`2/(t·γ²) ≤ ε`, which forces `t ≥ 2/(εγ²)`, linear in `1/ε` and quadratic in `1/γ`.  Since the
second condition dominates, nothing is lost by proving the first through Bernoulli's inequality
rather than `Real.log`: `((1+s)/2)^k ≤ ε` as soon as `k ≥ 2/(ε(1-s))`.  This keeps the proofs
within `⌈·⌉₊` and elementary algebra.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The explicit bound on the Lemma 2.11 walk length: `⌈2/(ε(1-s))⌉ + ⌈2/(εγ²)⌉ + 1`.

The first summand covers the Boolean hitting estimate `((1+s)/2)^{t-1} ≤ ε` (via Bernoulli's
inequality, see `geomWalk_pow_le_of_ceil`), the second the real-valued deviation bound
`2/(t·γ²) ≤ ε`. -/
def goldreichWalkLengthBound (s ε γ : ℝ) : ℕ :=
  ⌈2 / (ε * (1 - s))⌉₊ + ⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ + 1

/-- Bernoulli's inequality in the form `(1-g)^k ≤ 1/(1+kg)`, from `(1-g)(1+g) ≤ 1`. -/
theorem one_sub_pow_mul_one_add_le_one {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (k : ℕ) :
    (1 - g) ^ k * (1 + (k : ℝ) * g) ≤ 1 := by
  have hb : 1 + (k : ℝ) * g ≤ (1 + g) ^ k := one_add_mul_le_pow (by linarith) k
  have hnn : (0 : ℝ) ≤ (1 - g) ^ k := pow_nonneg (by linarith) k
  have hprod : (1 - g) ^ k * (1 + g) ^ k = (1 - g * g) ^ k := by
    rw [← mul_pow]; ring_nf
  calc (1 - g) ^ k * (1 + (k : ℝ) * g)
      ≤ (1 - g) ^ k * (1 + g) ^ k := mul_le_mul_of_nonneg_left hb hnn
    _ = (1 - g * g) ^ k := hprod
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- A consequence of Bernoulli's inequality: `k·g ≥ 1/ε` forces `(1-g)^k ≤ ε`. -/
theorem one_sub_pow_le_of_le_mul {g ε : ℝ} {k : ℕ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hε0 : 0 < ε) (hk : 1 / ε ≤ (k : ℝ) * g) : (1 - g) ^ k ≤ ε := by
  have hmain := one_sub_pow_mul_one_add_le_one hg0 hg1 k
  have hnn : (0 : ℝ) ≤ (1 - g) ^ k := pow_nonneg (by linarith) k
  have h1 : (1 - g) ^ k * (1 / ε) ≤ 1 := by nlinarith
  have h2 : (1 - g) ^ k / ε ≤ 1 := by rw [div_eq_mul_one_div]; exact h1
  exact (div_le_one hε0).mp h2

/-- The Boolean hitting estimate `((1+s)/2)^k ≤ ε` at the explicit exponent `k = ⌈2/(ε(1-s))⌉₊`. -/
theorem geomWalk_pow_le_of_ceil {s ε : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hε0 : 0 < ε) :
    ((1 + s) / 2) ^ ⌈2 / (ε * (1 - s))⌉₊ ≤ ε := by
  have hs : (0 : ℝ) < 1 - s := by linarith
  have hk : 2 / (ε * (1 - s)) ≤ (⌈2 / (ε * (1 - s))⌉₊ : ℝ) := Nat.le_ceil _
  have heq : 2 / (ε * (1 - s)) * ((1 - s) / 2) = 1 / ε := by
    field_simp
  have hmul : 1 / ε ≤ (⌈2 / (ε * (1 - s))⌉₊ : ℝ) * ((1 - s) / 2) := by
    have := mul_le_mul_of_nonneg_right hk (by linarith : (0 : ℝ) ≤ (1 - s) / 2)
    linarith [heq ▸ this]
  have hrw : (1 + s) / 2 = 1 - (1 - s) / 2 := by ring
  rw [hrw]
  exact one_sub_pow_le_of_le_mul (by linarith) (by linarith) hε0 hmul

/-- The real-valued deviation bound `2/(tγ²) ≤ ε` for every `t ≥ ⌈2/(εγ²)⌉₊ + 1`. -/
theorem tailBudget_of_ceil {ε γ : ℝ} {t : ℕ} (hε0 : 0 < ε) (hγ : 0 < γ)
    (ht : ⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ + 1 ≤ t) :
    2 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε := by
  have hB : 0 < ε * γ ^ (2 : ℕ) := by positivity
  have hceil : 2 / (ε * γ ^ (2 : ℕ)) ≤ (⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ : ℝ) := Nat.le_ceil _
  have hcast : ((⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ : ℕ) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hlt : 2 / (ε * γ ^ (2 : ℕ)) < (t : ℝ) := by linarith
  have hmul : 2 < (t : ℝ) * (ε * γ ^ (2 : ℕ)) := (div_lt_iff₀ hB).mp hlt
  have hden : 0 < (t : ℝ) * γ ^ (2 : ℕ) := by
    have : (0 : ℝ) < (t : ℝ) := by nlinarith [div_pos (by norm_num : (0:ℝ) < 2) hB]
    positivity
  exact (div_le_iff₀ hden).2 (by nlinarith)

/-- **`goldreich_walkLength_of_parameters` with a bounded walk length.**

For `0 ≤ s < 1`, `ε > 0` and `γ > 0` there is a walk length `0 < t ≤ goldreichWalkLengthBound s ε γ`
with `((1+s)/2)^{t-1} ≤ ε` and `2/(tγ²) ≤ ε`.  The hypothesis `ε ≤ 1` is not needed. -/
theorem exists_goldreich_walkLength_le {s ε γ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hε0 : 0 < ε) (hγ : 0 < γ) :
    ∃ t : ℕ, 0 < t ∧ t ≤ goldreichWalkLengthBound s ε γ ∧
      ((1 + s) / 2) ^ (t - 1) ≤ ε ∧ 2 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε := by
  refine ⟨max (⌈2 / (ε * (1 - s))⌉₊ + 1) (⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ + 1), by omega,
    by simp only [goldreichWalkLengthBound]; omega, ?_, tailBudget_of_ceil hε0 hγ (by omega)⟩
  have hexp : ⌈2 / (ε * (1 - s))⌉₊ ≤
      max (⌈2 / (ε * (1 - s))⌉₊ + 1) (⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ + 1) - 1 := by omega
  refine le_trans (pow_le_pow_of_le_one (by linarith) (by linarith) hexp) ?_
  exact geomWalk_pow_le_of_ceil hs0 hs1 hε0

/-- The walk-length bound in terms of `⌈1/·⌉₊`, the form used in
`generalMainConstructQueryBase`: it is at most
`2⌈1/ε⌉⌈1/(1-s)⌉ + 2⌈1/ε⌉⌈1/γ⌉² + 1`. -/
theorem goldreichWalkLengthBound_le {s ε γ : ℝ} (hs1 : s < 1) (hε0 : 0 < ε) (hγ : 0 < γ) :
    goldreichWalkLengthBound s ε γ ≤
      2 * ⌈1 / ε⌉₊ * ⌈1 / (1 - s)⌉₊ + 2 * ⌈1 / ε⌉₊ * ⌈1 / γ⌉₊ ^ 2 + 1 := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → ⌈2 / (a * b)⌉₊ ≤ 2 * ⌈1 / a⌉₊ * ⌈1 / b⌉₊ := by
    intro a b ha hb
    refine Nat.ceil_le.2 ?_
    have h1 : 1 / a ≤ (⌈1 / a⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 1 / b ≤ (⌈1 / b⌉₊ : ℝ) := Nat.le_ceil _
    have heq : 2 / (a * b) = 2 * (1 / a) * (1 / b) := by field_simp
    have hstep : 2 * (1 / a) * (1 / b) ≤ 2 * (⌈1 / a⌉₊ : ℝ) * (⌈1 / b⌉₊ : ℝ) := by
      have hb0 : (0 : ℝ) < 1 / b := by positivity
      nlinarith [one_div_pos.2 ha]
    push_cast
    linarith [heq ▸ hstep]
  have hs : (0 : ℝ) < 1 - s := by linarith
  have h1 := key ε (1 - s) hε0 hs
  have h2 := key ε (γ ^ (2 : ℕ)) hε0 (by positivity)
  have h3 : ⌈1 / γ ^ (2 : ℕ)⌉₊ ≤ ⌈1 / γ⌉₊ ^ 2 := by
    refine Nat.ceil_le.2 ?_
    have h4 : 1 / γ ≤ (⌈1 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have heq : 1 / γ ^ (2 : ℕ) = (1 / γ) * (1 / γ) := by field_simp
    push_cast
    nlinarith [one_div_pos.2 hγ]
  simp only [goldreichWalkLengthBound]
  calc ⌈2 / (ε * (1 - s))⌉₊ + ⌈2 / (ε * γ ^ (2 : ℕ))⌉₊ + 1
      ≤ 2 * ⌈1 / ε⌉₊ * ⌈1 / (1 - s)⌉₊ + 2 * ⌈1 / ε⌉₊ * ⌈1 / γ ^ (2 : ℕ)⌉₊ + 1 := by omega
    _ ≤ 2 * ⌈1 / ε⌉₊ * ⌈1 / (1 - s)⌉₊ + 2 * ⌈1 / ε⌉₊ * ⌈1 / γ⌉₊ ^ 2 + 1 := by
        have := Nat.mul_le_mul_left (2 * ⌈1 / ε⌉₊) h3
        omega

open PCP in
set_option maxHeartbeats 3000000 in
/-- **`goldreichPoweredWalkHitterRepeat_of_parameters` with a bounded walk length.**

The conclusion of `goldreichPoweredWalkHitterRepeat_of_parameters` (the repeated verifier
`PCPPVerifier.hitterRepeat Vver H` has robust soundness error `ε` at robustness `ρ - γ`), together
with the explicit bound `t ≤ goldreichWalkLengthBound s ε γ`, which bounds the factor by which the
query count grows by `poly(1/γ, 1/(1-s), 1/ε)`. -/
theorem goldreichPoweredWalkHitterRepeat_of_parameters_le
    {X : Type*} {K proofLen answerBits queryCount : Nat}
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hε0 : 0 < ε)
    (hγ : 0 < γ) (hq : 0 < queryCount)
    (Vver : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        Vver.toQueryVerifier.acceptLocal x R w})
    (hrobust : Vver.RobustSoundness ρ) :
    ∃ (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t ∧ t ≤ goldreichWalkLengthBound s ε γ ∧
        0 < @Fintype.card Sample sampleFintype ∧
          @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t ∧
            ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
              (PCPPVerifier.hitterRepeat Vver H).RobustSoundnessProb (ρ - γ) ε := by
  obtain ⟨t, ht, htle, hwalk, hreal⟩ := exists_goldreich_walkLength_le hs0 hs1 hε0 hγ
  obtain ⟨Sample, sampleFintype, hcard, H, hbits, hrobustRep⟩ :=
    goldreichPoweredWalkHitterRepeat_of_walkLength hs0 hs1 ht hwalk hreal hq Vver hlocal
      hrobust hγ
  exact ⟨t, Sample, sampleFintype, ht, htle, hcard, hbits, H, hrobustRep⟩

end

end
end PCP.BGHSV04
