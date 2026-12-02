import PCP.BSVW03.LowDegree.Test
import PCP.LDT.Sampling
import PCP.BGHSV04.Claim85.CharacterSurvival

/-!
# BSVW §4.4 — the definitions of Lemma 4.4, and two counting steps

This file defines the quantities in which Lemma 4.4 (§4.4) of

> Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient Low Degree Tests and Short PCPs
> via Epsilon-Biased Sets* (STOC'03)

is stated (`ldTestRejectionProbOn`, `tableDistance`, `IsMaxAgreementOracle`), and proves two
elementary steps:

* `card_lowRate_ge_of_avg_le` — the counting step behind Lemma 4.4's item 1: the set of "good"
  directions is large.  This is Markov's inequality.
* `sum_halving_le_four_mul` — per-round distances `2δ/2^i` sum to at most `4δ`, the distance
  bound of Theorem 4.1 as printed.

Lemma 4.4 is `PCP.BSVW03.exists_oneRoundCorrection` (in `PCP.BSVW03.LowDegree.Lemma44`, whose
docstrings list how the proved statement departs from the printed one).  Theorem 4.1 (§4.1),
quoted in the last section of this file, is `PCP.BSVW03.exists_lowDegreeAnalysis'` and
`PCP.BSVW03.exists_lowDegreeAnalysis_alpha` in `PCP.BSVW03.LowDegree.Theorem41`.
-/

namespace PCP.BSVW03
section

open DHK
open scoped BigOperators
open Probability

noncomputable section

/-! ### The good-direction count (Markov) -/

/-- **The counting step behind Lemma 4.4 item 1.**

If a nonnegative per-direction rejection rate has average at most `γ · δ'`, then at least a
`1 - γ` fraction of directions have rate at most `δ'`.

This is exactly the paper's "From the fact that the acceptance probability is at least `1 - γδ'`,
it follows that `|T'| ≥ |T| · (1 - γ)`" (§4.4), and it is Markov's inequality. -/
theorem card_lowRate_ge_of_avg_le {Ω : Type*} [Fintype Ω] (rate : Ω → ℝ)
    (hnn : ∀ w, 0 ≤ rate w) {γ δ' : ℝ} (hδ' : 0 < δ')
    (havg : Probability.avg rate ≤ γ * δ') :
    (1 - γ) * (Fintype.card Ω : ℝ) ≤
      ((Finset.univ.filter (fun w => rate w ≤ δ')).card : ℝ) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Fintype.card_eq_zero]
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Markov: the bad event `δ' < rate` has probability at most `γ`.
  have hmarkov : eventProb (fun w : Ω => δ' < rate w) * δ' ≤ Probability.avg rate :=
    PCP.eventProb_mul_le_avg_of_event_imp_le _ rate hnn (fun w hw => hw.le)
  have hbad : eventProb (fun w : Ω => δ' < rate w) ≤ γ := by
    have := hmarkov.trans havg
    exact le_of_mul_le_mul_right (by linarith) hδ'
  -- The two filters partition `univ`.
  have hpart :
      (Finset.univ.filter (fun w : Ω => δ' < rate w)).card +
        (Finset.univ.filter (fun w : Ω => rate w ≤ δ')).card = Fintype.card Ω := by
    have hfeq : (Finset.univ.filter (fun w : Ω => rate w ≤ δ')) =
        (Finset.univ.filter (fun w : Ω => ¬ (δ' < rate w))) := by
      apply Finset.filter_congr
      intro w _
      simp [not_lt]
    rw [hfeq, Finset.card_filter_add_card_filter_not]
    exact Finset.card_univ
  -- Convert the probability bound into a cardinality bound.
  have hbadcard : ((Finset.univ.filter (fun w : Ω => δ' < rate w)).card : ℝ) ≤
      γ * (Fintype.card Ω : ℝ) := by
    have hEq : eventProb (fun w : Ω => δ' < rate w) =
        ((Finset.univ.filter (fun w : Ω => δ' < rate w)).card : ℝ) / (Fintype.card Ω : ℝ) := by
      rw [eventProb_eq_filter_card_div]
    rw [hEq] at hbad
    exact (div_le_iff₀ hcard).mp hbad
  have hsum : ((Finset.univ.filter (fun w : Ω => δ' < rate w)).card : ℝ) +
      ((Finset.univ.filter (fun w : Ω => rate w ≤ δ')).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hpart
  linarith

/-! ### Geometric accumulation of the per-round distances

Lemma 4.4 item 2, as printed, gives `Δ(f', f) ≤ 2δ` in each round.  Iterating with the round
parameter halving, the accumulated distance is at most `4δ`, the distance bound in the conclusion
of the printed Theorem 4.1. -/

/-- `∑_{i < n} 2 · (δ / 2^i) ≤ 4δ` for `0 ≤ δ`. -/
theorem sum_halving_le_four_mul {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (∑ i ∈ Finset.range n, 2 * (δ / 2 ^ i)) ≤ 4 * δ := by
  have hgeom : (∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1)]
    have hpow : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
    have heq : ((((1 : ℝ) / 2) ^ n - 1) / ((1 : ℝ) / 2 - 1)) =
        2 - 2 * ((1 : ℝ) / 2) ^ n := by
      field_simp
      ring
    rw [heq]
    linarith
  have hrw : (∑ i ∈ Finset.range n, 2 * (δ / 2 ^ i)) =
      2 * δ * ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, one_pow]
    ring
  rw [hrw]
  nlinarith [hgeom, hδ]

/-! ### The test restricted to a subset of directions

Lemma 4.4 shrinks the direction set from `T` to `T' ⊆ T`, so the statement needs the test run over
an arbitrary subset of the directions. -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

/-- The rejection probability of `LDTest_T^{f,g}`: as `ldTestRejectionProb`, but drawing the
direction index uniformly from a subset `T` of `Y`. -/
def ldTestRejectionProbOn (L : LineSystem direction) (T : Finset Y)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) : ℝ :=
  eventProb (fun s : (Fin m → F) × {y : Y // y ∈ T} =>
    lineReadback L g (L.through s.1 s.2.1) s.1 ≠ f s.1)

/-- The relative Hamming distance `Δ(f', f)` between two tables. -/
def tableDistance (f' f : (Fin m → F) → F) : ℝ :=
  eventProb (fun x : Fin m → F => f' x ≠ f x)

/-- The paper's optimal lines-oracle `f_𝕃` (§4): it assigns to each line the
degree-`d` polynomial of maximal agreement with `f` on that line.

`IsMaxAgreementOracle L d f g` asserts that every `g ℓ` has degree at most `d` and agrees with `f`
on `ℓ` at least as often as any other polynomial of degree at most `d`.  Such an oracle always
exists, since on each line the maximum over the finite set of degree-`d` polynomials is
attained. -/
def IsMaxAgreementOracle (L : LineSystem direction) (d : ℕ)
    (f : (Fin m → F) → F) (g : L.Line → Polynomial F) : Prop :=
  (∀ ℓ, (g ℓ).natDegree ≤ d) ∧
    ∀ (ℓ : L.Line) (q : Polynomial F), q.natDegree ≤ d →
      (Finset.univ.filter (fun t : F => q.eval t = f (L.point ℓ t))).card ≤
        (Finset.univ.filter (fun t : F => (g ℓ).eval t = f (L.point ℓ t))).card

/-! ### Theorem 4.1

**Theorem 4.1 (Low Degree Analysis)** (§4.1):

> There exists a universal constant `α > 0` such that the following holds.  Let `d ≤ |𝔽|/3`,
> `m ≤ α|𝔽|/log|𝔽|`, `S ⊆ 𝔽^m` be a `λ`-biased set for `λ ≤ α/(m log|𝔽|)`, and `δ ≤ α`.  If
> `Pr[LDTest_S^{f,g} accepts] ≥ 1 - δ`, then `f` has distance at most `4δ` from some polynomial of
> total degree `md`.

Note the degree in the conclusion is the larger `m·d`, not the test's line-degree parameter `d`;
§4.1 describes the augmented test that repairs this, and the paper's footnote 3
records the same caveat.

It is proved as `PCP.BSVW03.exists_lowDegreeAnalysis'` and
`PCP.BSVW03.exists_lowDegreeAnalysis_alpha` (the latter in BSVW's `∃ α` parameter shape above, at
`α = 2^{-100}`) in `PCP.BSVW03.LowDegree.Theorem41`, which imports this file.  Its module
docstring lists every way those statements depart from BSVW's printed one (`5·d ≤ |𝔽|` instead
of `3·d ≤ |𝔽|`, conclusion `2³⁰δ` instead of `4δ`, and three extra structural hypotheses). -/

end

end
end PCP.BSVW03
