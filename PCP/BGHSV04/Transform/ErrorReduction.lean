import PCP.BGHSV04.Basic
import PCP.RobustLTC.MProduct
import Codes.ListDecoding.LocalDecoding
import PCP.Repetition.Independent
import PCP.Repetition.ExpanderWalkHitter
import Probability.Average.Fubini

/-!
# Robust error reduction for short PCPPs

This file formalizes the finite transformation behind Lemma 2.11 of *Robust PCPs of Proximity*
(error reduction of a robust PCPP by sampler repetition), given the sampler's real-valued
deviation estimate, together with the concentration estimates that supply that deviation bound:
pairwise-independent (affine) sampling, as in Lemma 2.12; independent tuples; and powered
expander walks in the sense of Goldreich's expander-walk hitter.

The product-distance calculation is kept explicit because `RobustLTC.distanceToCode` returns `0`
for an empty accepting set; the transfer theorems therefore assume that every local accepting set
is nonempty.

The asymptotic randomness, query and decision-complexity bounds of the lemmas are not formalized
here; only the soundness transfer and the finite randomness accounting of the samplers are.

## Main results

* `PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound`: the finite step of
  Lemma 2.11.
* `PairwiseIndependent.lowerTail_eventProb_le_half` and
  `PCPPVerifier.affineHitterRepeat_robustSoundnessProb_of_expected_robustness`: Lemma 2.12 with
  `8 / ρ` repetitions in place of the printed `2 / ρ` (`ERRATA.md` E141).
* `goldreichPoweredWalkHitterRepeat_of_parameters`: one repetition length that serves both the
  Boolean hitting bound and the real-valued deviation bound of the powered walk sampler.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The product of a family of finite local accepting-view sets. -/
def productCode {A B F : Type*} (C : A → Set (B → F)) : Set ((A × B) → F) :=
  {w | ∀ a, (fun b => w (a, b)) ∈ C a}

/-- Relative Hamming distance on a product index set `A × B` is the average over `a` of the
distances of the fibers at `a`. -/
theorem relativeDistance_product_eq_avg
    {A B F : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [Fintype F] [DecidableEq A] [DecidableEq B] [DecidableEq F]
    (w c : (A × B) → F) :
    relativeDistance w c =
      Probability.avg (fun a : A =>
        relativeDistance (fun b : B => w (a, b)) (fun b : B => c (a, b))) := by
  classical
  have hham :
      hammingDistance w c =
        ∑ a : A, hammingDistance (fun b : B => w (a, b))
          (fun b : B => c (a, b)) := by
    unfold hammingDistance
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  unfold relativeDistance Probability.avg
  rw [hham, Fintype.card_prod]
  rw [Nat.cast_mul]
  rw [Nat.cast_sum]
  rw [Finset.sum_div, Finset.sum_div]
  simp_rw [div_div]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [mul_comm]

/-- Distance to a product of nonempty finite codes is the average of the component distances. -/
theorem distanceToCode_product_eq_avg
    {A B F : Type*} [Fintype A] [Fintype B] [Fintype F]
    [DecidableEq A] [DecidableEq B] [DecidableEq F]
    [Nonempty A] [Nonempty B]
    (C : A → Set (B → F)) (hC : ∀ a, (C a).Nonempty)
    (w : (A × B) → F) :
    distanceToCode (productCode C) w =
      Probability.avg (fun a : A => distanceToCode (C a) (fun b : B => w (a, b))) := by
  classical
  apply le_antisymm
  · choose c hc hmin using fun a =>
      exists_closest_word (r := fun b : B => w (a, b)) (hC a)
    have hcode : (fun p : A × B => c p.1 p.2) ∈ productCode C := by
      intro a
      exact hc a
    apply le_trans (distanceToCode_le hcode)
    rw [relativeDistance_product_eq_avg]
    calc
      Probability.avg (fun a : A =>
          relativeDistance (fun b : B => w (a, b))
            (fun b : B => c (a, b).1 (a, b).2)) =
          Probability.avg (fun a : A =>
            relativeDistance (fun b : B => w (a, b)) (c a)) := by
        congr 1
      _ = Probability.avg (fun a : A => distanceToCode (C a) (fun b : B => w (a, b))) := by
        congr 1
        funext a
        exact (hmin a).symm
      _ ≤ Probability.avg (fun a : A => distanceToCode (C a) (fun b : B => w (a, b))) := le_rfl
  · have hcode : (productCode C).Nonempty := by
      choose c hc using hC
      exact ⟨fun p => c p.1 p.2, fun a => by simp [hc]⟩
    obtain ⟨c, hc, hmin⟩ := exists_closest_word (C := productCode C) (r := w) hcode
    rw [hmin, relativeDistance_product_eq_avg]
    apply Probability.avg_le_avg
    intro a
    exact distanceToCode_le (hc a)

/-!
## Pairwise-independent concentration

The following results are the finite second-moment part of Lemma 2.12. The marginal and
off-diagonal evaluation laws are stated directly for the real-valued function `f`, so no
particular query map is assumed.
-/

namespace PairwiseIndependent

set_option linter.style.haveILetI false

/-- An injective map `Fin t → K` for `t ≤ |K|`, obtained from an enumeration of `K`; it supplies
`t` distinct evaluation points for the affine sampler. -/
noncomputable def finEmbedding {K : Type*} [Fintype K]
    {t : ℕ} (h : t ≤ Fintype.card K) : Fin t → K :=
  (Fintype.equivFin K).symm ∘ Fin.castLE h

theorem finEmbedding_injective {K : Type*} [Fintype K]
    {t : ℕ} (h : t ≤ Fintype.card K) :
    Function.Injective (finEmbedding h) := by
  exact (Fintype.equivFin K).symm.injective.comp (Fin.castLE_injective h)

/-- Second-moment identity for a sampler whose coordinates have the uniform marginal and are
pairwise independent on `f`: the mean squared deviation of the sample average is
`(avg f² - (avg f)²) / t`. -/
theorem avg_sq_deviation_eq
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample] [Nonempty Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ)
    (hmean : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j)) = Probability.avg f)
    (hsq : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)))
    (hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)) =
        (Probability.avg f) ^ (2 : ℕ)) :
    Probability.avg (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) =
      (Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) - (Probability.avg f) ^ (2 : ℕ)) /
        (t : ℝ) := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let μ : ℝ := Probability.avg f
  let x : Sample → Fin t → ℝ := fun ω j => f (queries ω j)
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  have hcard : (Fintype.card (Fin t) : ℝ) = t := by simp
  have hcenter (ω : Sample) :
      (Probability.avg (fun j : Fin t => x ω j) - μ) ^ (2 : ℕ) =
        (1 / (t : ℝ) ^ (2 : ℕ)) *
          ((∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) -
            2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j) +
            (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ)) := by
    simp only [Probability.avg, hcard, x]
    have hmul :
        (∑ j : Fin t, f (queries ω j)) * (∑ k : Fin t, f (queries ω k)) =
          ∑ j : Fin t, ∑ k : Fin t, f (queries ω j) * f (queries ω k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Finset.mul_sum]
    field_simp [htR]
    rw [← hmul]
    ring
  have hdouble :
      Probability.avg (fun ω : Sample =>
        ∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) =
        ∑ j : Fin t, ∑ k : Fin t,
          Probability.avg (fun ω : Sample => x ω j * x ω k) := by
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [Probability.avg_sum_comm]
  have hsingle :
      Probability.avg (fun ω : Sample => ∑ j : Fin t, x ω j) =
        ∑ j : Fin t, Probability.avg (fun ω : Sample => x ω j) := by
    exact Probability.avg_sum_comm (fun ω : Sample => x ω)
  have hdoubleValue :
      (∑ j : Fin t, ∑ k : Fin t,
          Probability.avg (fun ω : Sample => x ω j * x ω k)) =
        (t : ℝ) * Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) +
          ((t : ℝ) ^ (2 : ℕ) - (t : ℝ)) * μ ^ (2 : ℕ) := by
    simp only [x, μ]
    have hdiag : ∀ j : Fin t,
        Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω j)) =
          Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) := by
      intro j
      simpa [pow_two] using hsq j
    have hsum :
        (∑ j : Fin t, ∑ k : Fin t,
            Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k))) =
          (∑ j : Fin t, Probability.avg (fun ω : Sample =>
            f (queries ω j) ^ (2 : ℕ))) +
            (∑ j : Fin t, (∑ k ∈ (Finset.univ.erase j),
              Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _hj
      have hsplit := Finset.sum_erase_add
        (Finset.univ : Finset (Fin t))
        (fun k : Fin t => Probability.avg (fun ω : Sample =>
          f (queries ω j) * f (queries ω k))) (Finset.mem_univ j)
      calc
        (∑ k : Fin t, Probability.avg (fun ω : Sample =>
            f (queries ω j) * f (queries ω k))) =
            (∑ k ∈ (Finset.univ.erase j),
              Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k))) +
              Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω j)) :=
          hsplit.symm
        _ = Probability.avg (fun ω : Sample => f (queries ω j) ^ (2 : ℕ)) +
              (∑ k ∈ (Finset.univ.erase j),
                Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k))) := by
          rw [hdiag j, hsq j]
          ring
    rw [hsum]
    have hdiagSum :
        (∑ j : Fin t, Probability.avg (fun ω : Sample =>
            f (queries ω j) ^ (2 : ℕ))) =
          (t : ℝ) * Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) := by
      calc
        (∑ j : Fin t, Probability.avg (fun ω : Sample =>
            f (queries ω j) ^ (2 : ℕ))) =
            ∑ j : Fin t, Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) := by
              apply Finset.sum_congr rfl
              intro j _hj
              exact hsq j
        _ = (t : ℝ) * Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) := by simp
    have herase : ∀ j : Fin t,
        (∑ k ∈ (Finset.univ.erase j),
            Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k))) =
          ((t : ℝ) - 1) * μ ^ (2 : ℕ) := by
      intro j
      calc
        (∑ k ∈ (Finset.univ.erase j),
            Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k))) =
            ∑ k ∈ (Finset.univ.erase j), μ ^ (2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hne : j ≠ k := by
                exact Ne.symm (by simpa using hk)
              exact hpair j k hne
        _ = ((t : ℝ) - 1) * μ ^ (2 : ℕ) := by
          have ht1 : 1 ≤ t := ht
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
          simp only [Finset.card_univ, nsmul_eq_mul]
          rw [Fintype.card_fin]
          rw [Nat.cast_sub ht1]
          ring
    rw [hdiagSum]
    have heraseSum :
        (∑ j : Fin t, (∑ k ∈ (Finset.univ.erase j),
            Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)))) =
          (t : ℝ) * ((t : ℝ) - 1) * μ ^ (2 : ℕ) := by
      calc
        (∑ j : Fin t, (∑ k ∈ (Finset.univ.erase j),
            Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)))) =
            ∑ j : Fin t, ((t : ℝ) - 1) * μ ^ (2 : ℕ) := by
              apply Finset.sum_congr rfl
              intro j _hj
              exact herase j
        _ = (t : ℝ) * ((t : ℝ) - 1) * μ ^ (2 : ℕ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
    rw [heraseSum]
    ring
  have hsingleValue :
      Probability.avg (fun ω : Sample => ∑ j : Fin t, x ω j) =
        (t : ℝ) * μ := by
    rw [hsingle]
    simp only [x, μ]
    have hsumMean :
        (∑ j : Fin t, Probability.avg (fun ω : Sample => f (queries ω j))) =
          ∑ j : Fin t, Probability.avg f := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact hmean j
    rw [hsumMean]
    simp
  have hsplitAvg :
      Probability.avg (fun ω : Sample =>
          (∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) -
            2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j) +
            (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ)) =
        Probability.avg (fun ω : Sample => ∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) -
            Probability.avg (fun ω : Sample =>
              2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j)) +
            Probability.avg (fun _ω : Sample =>
              (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ)) := by
    rw [Probability.avg_add, Probability.avg_sub]
  rw [show (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) =
      (fun ω : Sample =>
        (1 / (t : ℝ) ^ (2 : ℕ)) *
          ((∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) -
            2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j) +
            (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ))) by
        funext ω
        exact hcenter ω]
  calc
    Probability.avg (fun ω : Sample =>
        (1 / (t : ℝ) ^ (2 : ℕ)) *
          ((∑ j : Fin t, ∑ k : Fin t, x ω j * x ω k) -
            2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j) +
            (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ))) =
        (1 / (t : ℝ) ^ (2 : ℕ)) *
          (Probability.avg (fun ω : Sample => ∑ j : Fin t, ∑ k : Fin t,
            x ω j * x ω k) -
            Probability.avg (fun ω : Sample =>
              2 * (t : ℝ) * μ * (∑ j : Fin t, x ω j)) +
            Probability.avg (fun _ω : Sample =>
              (t : ℝ) ^ (2 : ℕ) * μ ^ (2 : ℕ))) := by
          rw [Probability.avg_mul_left, hsplitAvg]
    _ = (Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) - (Probability.avg f) ^ (2 : ℕ)) /
        (t : ℝ) := by
          rw [hdouble, hdoubleValue, Probability.avg_mul_left, hsingleValue,
            Probability.avg_const]
          simp only [μ]
          field_simp [htR]
          ring

theorem avg_sq_deviation_le_avg_div
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample] [Nonempty Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ)
    (hmean : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j)) = Probability.avg f)
    (hsq : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)))
    (hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)) =
        (Probability.avg f) ^ (2 : ℕ))
    (hbound : ∀ R : Rand, 0 ≤ f R ∧ f R ≤ 1) :
    Probability.avg (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) ≤
      Probability.avg f / (t : ℝ) := by
  have hidentity := avg_sq_deviation_eq ht queries f hmean hsq hpair
  have hsq_le :
      Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) ≤ Probability.avg f := by
    apply Probability.avg_le_avg'
    intro R
    have hR := hbound R
    nlinarith
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  rw [hidentity]
  calc
    (Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) - (Probability.avg f) ^ (2 : ℕ)) /
        (t : ℝ) ≤
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) / (t : ℝ) := by
          exact div_le_div_of_nonneg_right
            (sub_le_self _ (sq_nonneg _)) (le_of_lt htpos)
    _ ≤ Probability.avg f / (t : ℝ) :=
      div_le_div_of_nonneg_right hsq_le (le_of_lt htpos)

/-- For `f` with values in `[0, 1]`, the mean squared deviation of the pairwise-independent sample
average is at most `μ (1 - μ) / t`, where `μ = avg f`. Keeping the factor `1 - μ`, rather than the
coarser `μ / t`, is what gives a repetition count linear in `1 / ρ` in
`lowerTail_eventProb_le_half`. -/

theorem avg_sq_deviation_le_mean_mul_one_sub_div
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample]
    [Nonempty Rand] [Nonempty Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ)
    (hmean : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j)) = Probability.avg f)
    (hsq : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)))
    (hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)) =
        (Probability.avg f) ^ (2 : ℕ))
    (hbound : ∀ R : Rand, 0 ≤ f R ∧ f R ≤ 1) :
    Probability.avg (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) ≤
      Probability.avg f * (1 - Probability.avg f) / (t : ℝ) := by
  have hidentity := avg_sq_deviation_eq ht queries f hmean hsq hpair
  have hsq_le : Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) ≤ Probability.avg f := by
    apply Probability.avg_le_avg'
    intro R
    have hR := hbound R
    nlinarith
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  rw [hidentity]
  calc
    (Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) - (Probability.avg f) ^ (2 : ℕ)) /
        (t : ℝ) ≤ (Probability.avg f - (Probability.avg f) ^ (2 : ℕ)) / (t : ℝ) := by
          exact div_le_div_of_nonneg_right (sub_le_sub_right hsq_le _)
            (le_of_lt htpos)
    _ = Probability.avg f * (1 - Probability.avg f) / (t : ℝ) := by ring_nf

/-- Chebyshev's inequality for the sample average: a second-moment bound `v` gives deviation
probability at most `v / γ²` at distance `γ`. -/
theorem deviation_eventProb_le_of_second_moment
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ) {γ v : ℝ}
    (hsecond : Probability.avg (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) ≤ v)
    (hγ : 0 < γ) :
    Probability.eventProb (fun ω : Sample =>
      γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|) ≤
      v / γ ^ (2 : ℕ) := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hγsq : 0 < γ ^ (2 : ℕ) := sq_pos_of_pos hγ
  have hpoint : ∀ ω : Sample,
      Codes.Agreement.propIndicator
          (γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|) ≤
        (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ) /
          γ ^ (2 : ℕ) := by
    intro ω
    by_cases hω : γ ≤
        |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|
    · have habs : 0 ≤
          |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f| := abs_nonneg _
      have hsq : γ ^ (2 : ℕ) ≤
          (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ) := by
        have hprod := mul_nonneg (sub_nonneg.mpr hω)
          (add_nonneg (le_of_lt hγ) habs)
        nlinarith [sq_abs
          (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f)]
      simp only [Codes.Agreement.propIndicator, hω, ↓reduceIte]
      exact (le_div_iff₀ hγsq).mpr (by simpa using hsq)
    · simp only [Codes.Agreement.propIndicator, hω, ↓reduceIte]
      exact div_nonneg (sq_nonneg _) (le_of_lt hγsq)
  change Probability.avg (fun ω : Sample =>
    Codes.Agreement.propIndicator
      (γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|)) ≤ _
  calc
    Probability.avg (fun ω : Sample =>
        Codes.Agreement.propIndicator
          (γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|)) ≤
        Probability.avg (fun ω : Sample =>
          (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ) /
            γ ^ (2 : ℕ)) := Probability.avg_le_avg' hpoint
    _ = Probability.avg (fun ω : Sample =>
          (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) /
          γ ^ (2 : ℕ) := by
      rw [show (fun ω : Sample =>
          (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ) /
            γ ^ (2 : ℕ)) =
          (fun ω : Sample =>
            (γ ^ (2 : ℕ))⁻¹ *
              (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) by
            funext ω
            field_simp [ne_of_gt hγsq]]
      rw [Probability.avg_mul_left]
      ring
    _ ≤ v / γ ^ (2 : ℕ) := by
      exact div_le_div_of_nonneg_right hsecond (le_of_lt hγsq)

theorem pairwise_deviation_eventProb_le
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ) {γ : ℝ}
    (hsecond : Probability.avg (fun ω : Sample =>
      (Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f) ^ (2 : ℕ)) ≤
      Probability.avg f / (t : ℝ))
    (hγ : 0 < γ) :
    Probability.eventProb (fun ω : Sample =>
      γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|) ≤
      Probability.avg f / ((t : ℝ) * γ ^ (2 : ℕ)) := by
  have h := deviation_eventProb_le_of_second_moment ht queries f
    (v := Probability.avg f / (t : ℝ)) hsecond hγ
  calc
    Probability.eventProb (fun ω : Sample =>
        γ ≤ |Probability.avg (fun j : Fin t => f (queries ω j)) - Probability.avg f|) ≤
        (Probability.avg f / (t : ℝ)) / γ ^ (2 : ℕ) := h
    _ = Probability.avg f / ((t : ℝ) * γ ^ (2 : ℕ)) := by
      have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hγsq : 0 < γ ^ (2 : ℕ) := sq_pos_of_pos hγ
      field_simp [ne_of_gt htpos, ne_of_gt hγsq]

/-- One-sided tail bound for the pairwise-independent step of Lemma 2.12, with corrected constant.

For `f` with values in `[0, 1]` and pairwise-independent coordinates, if `0 < ρ ≤ μ := avg f`
and `t ≥ 8 / ρ`, then the sample average is at most `ρ / 2` with probability at most `1 / 2`.
The paper uses `t = 2 / ρ`, which pairwise independence alone does not justify; keeping the
variance factor `μ (1 - μ)` gives the same linear scale with constant `8 / ρ`. See
`PCP/BGHSV04/ERRATA.md` E141. -/
theorem lowerTail_eventProb_le_half
    {Rand Sample : Type*} [Fintype Rand] [Fintype Sample]
    [Nonempty Rand] [Nonempty Sample]
    {t : ℕ} (ht : 0 < t)
    (queries : Sample → Fin t → Rand) (f : Rand → ℝ)
    (hmean : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j)) = Probability.avg f)
    (hsq : ∀ j : Fin t,
      Probability.avg (fun ω : Sample => f (queries ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)))
    (hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : Sample => f (queries ω j) * f (queries ω k)) =
        (Probability.avg f) ^ (2 : ℕ))
    (hbound : ∀ R : Rand, 0 ≤ f R ∧ f R ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hmeanρ : ρ ≤ Probability.avg f)
    (htρ : 8 / ρ ≤ (t : ℝ)) :
    Probability.eventProb (fun ω : Sample =>
      Probability.avg (fun j : Fin t => f (queries ω j)) ≤ ρ / 2) ≤ 1 / 2 := by
  let μ : ℝ := Probability.avg f
  let S : Sample → ℝ := fun ω => Probability.avg (fun j : Fin t => f (queries ω j))
  have hμ0 : 0 ≤ μ := by
    dsimp [μ]
    rw [← Probability.avg_const (α := Rand) 0]
    apply Probability.avg_le_avg
    intro R
    exact (hbound R).1
  have hμ1 : μ ≤ 1 := by
    dsimp [μ]
    rw [← Probability.avg_const (α := Rand) 1]
    apply Probability.avg_le_avg
    intro R
    exact (hbound R).2
  have hρμ : ρ ≤ μ := by simpa [μ] using hmeanρ
  have hμpos : 0 < μ := lt_of_lt_of_le hρ hρμ
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have htrho : (8 : ℝ) ≤ (t : ℝ) * ρ := by
    exact (div_le_iff₀ hρ).mp htρ
  have htmu : (8 : ℝ) ≤ (t : ℝ) * μ := by
    exact le_trans htrho (mul_le_mul_of_nonneg_left hρμ htpos.le)
  have hgap : 0 < μ - ρ / 2 := by linarith
  have hgapSq : μ ^ (2 : ℕ) / 4 ≤ (μ - ρ / 2) ^ (2 : ℕ) := by
    nlinarith
  have hsecondBound :
      Probability.avg (fun ω : Sample => (S ω - μ) ^ (2 : ℕ)) ≤
        μ * (1 - μ) / (t : ℝ) := by
    simpa [S, μ] using
      avg_sq_deviation_le_mean_mul_one_sub_div ht queries f hmean hsq hpair hbound
  have htail0 := deviation_eventProb_le_of_second_moment ht queries f
    (v := μ * (1 - μ) / (t : ℝ)) hsecondBound hgap
  have htail : Probability.eventProb (fun ω : Sample =>
      μ - ρ / 2 ≤ |S ω - μ|) ≤
      (μ * (1 - μ) / (t : ℝ)) /
        (μ - ρ / 2) ^ (2 : ℕ) := by
    simpa [S, μ] using htail0
  have hvarianceRatio :
      μ * (1 - μ) / (t : ℝ) /
          (μ - ρ / 2) ^ (2 : ℕ) ≤ 1 / 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hgap)).2
    have hmuone : 0 ≤ 1 - μ := by linarith
    have hsmall : 2 * μ * (1 - μ) ≤ 2 * μ := by
      nlinarith
    have hscale : 2 * μ ≤ (t : ℝ) * μ ^ (2 : ℕ) / 4 := by
      nlinarith
    have hlarge :
        2 * μ * (1 - μ) ≤ (t : ℝ) * (μ - ρ / 2) ^ (2 : ℕ) := by
      nlinarith [hgapSq, hscale]
    field_simp [ne_of_gt htpos, ne_of_gt (sq_pos_of_pos hgap)]
    nlinarith [hlarge]
  have hsubset : ∀ ω : Sample,
      S ω ≤ ρ / 2 → μ - ρ / 2 ≤ |S ω - μ| := by
    intro ω hω
    have hnonpos : S ω - μ ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  calc
    Probability.eventProb (fun ω : Sample => S ω ≤ ρ / 2) ≤
        (μ * (1 - μ) / (t : ℝ)) /
          (μ - ρ / 2) ^ (2 : ℕ) := by
            exact (Probability.eventProb_mono hsubset).trans htail
    _ ≤ 1 / 2 := hvarianceRatio

/-- The shear `(a, b) ↦ (a + b c, b)` of `K × K`, used to show that each affine query
`a + b c` is uniform. -/
def affineOneEquiv {K : Type*} [Field K] (c : K) : K × K ≃ K × K where
  toFun p := (p.1 + p.2 * c, p.2)
  invFun p := (p.1 - p.2 * c, p.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp

/-- For `c ≠ d`, the bijection `(a, b) ↦ (a + b c, a + b d)` of `K × K`, used to show that two
affine queries at distinct points are independent and uniform. -/
def affinePairEquiv {K : Type*} [Field K]
    (c d : K) (hcd : c ≠ d) : K × K ≃ K × K where
  toFun p := (p.1 + p.2 * c, p.1 + p.2 * d)
  invFun p :=
    let b := (p.2 - p.1) / (d - c)
    (p.1 - b * c, b)
  left_inv p := by
    rcases p with ⟨a, b⟩
    dsimp
    have hdc : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
    let z : K := (d - c)⁻¹
    have hz : (d - c) * z = 1 := by
      dsimp [z]
      exact mul_inv_cancel₀ hdc
    have hscale (b : K) : b * (d - c) * z = b := by
      calc
        b * (d - c) * z = b * ((d - c) * z) := by ring
        _ = b * 1 := by rw [hz]
        _ = b := by ring
    simp only [div_eq_mul_inv]
    change
      (a + b * c - ((a + b * d - (a + b * c)) * z) * c,
        (a + b * d - (a + b * c)) * z) = (a, b)
    apply Prod.ext
    · rw [show a + b * d - (a + b * c) = b * (d - c) by ring]
      rw [hscale]
      ring
    · rw [show a + b * d - (a + b * c) = b * (d - c) by ring]
      exact hscale b
  right_inv p := by
    rcases p with ⟨u, v⟩
    dsimp
    have hdc : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcd)
    let z : K := (d - c)⁻¹
    have hz : (d - c) * z = 1 := by
      dsimp [z]
      exact mul_inv_cancel₀ hdc
    have hscale : (v - u) * z * (d - c) = v - u := by
      calc
        (v - u) * z * (d - c) = (v - u) * ((d - c) * z) := by ring
        _ = (v - u) * 1 := by rw [hz]
        _ = v - u := by ring
    simp only [div_eq_mul_inv]
    change
      (u - ((v - u) * z) * c + ((v - u) * z) * c,
        u - ((v - u) * z) * c + ((v - u) * z) * d) = (u, v)
    apply Prod.ext
    · ring
    · calc
        u - ((v - u) * z) * c + ((v - u) * z) * d =
            u + (v - u) * z * (d - c) := by ring
        _ = v := by rw [hscale]; ring

theorem affine_marginal_avg {K : Type*} [Field K] [Fintype K]
    (f : K → ℝ) (c : K) :
    Probability.avg (fun p : K × K => f (p.1 + p.2 * c)) = Probability.avg f := by
  let e := affineOneEquiv c
  calc
    Probability.avg (fun p : K × K => f (p.1 + p.2 * c)) =
        Probability.avg (fun p : K × K => f (e p).1) := by rfl
    _ = Probability.avg (fun p : K × K => f p.1) := Probability.avg_equiv e (fun p : K × K => f p.1)
    _ = Probability.avg f := Probability.avg_product_right_const f

theorem affine_pair_avg {K : Type*} [Field K] [Fintype K]
    (f : K → ℝ) (c d : K) (hcd : c ≠ d) :
    Probability.avg (fun p : K × K =>
      f (p.1 + p.2 * c) * f (p.1 + p.2 * d)) =
      (Probability.avg f) * (Probability.avg f) := by
  let e := affinePairEquiv c d hcd
  calc
    Probability.avg (fun p : K × K =>
        f (p.1 + p.2 * c) * f (p.1 + p.2 * d)) =
        Probability.avg (fun p : K × K => f (e p).1 * f (e p).2) := by rfl
    _ = Probability.avg (fun p : K × K => f p.1 * f p.2) :=
      Probability.avg_equiv e (fun p : K × K => f p.1 * f p.2)
    _ = Probability.avg (fun a : K => Probability.avg (fun b : K => f a * f b)) :=
      Probability.avg_prod_eq_avg_avg (fun a b : K => f a * f b)
    _ = (Probability.avg f) * (Probability.avg f) := by
      calc
        Probability.avg (fun a : K => Probability.avg (fun b : K => f a * f b)) =
            Probability.avg (fun a : K => (Probability.avg f) * f a) := by
              congr 1
              funext a
              rw [Probability.avg_mul_left]
              ring
        _ = (Probability.avg f) * (Probability.avg f) := by
          rw [Probability.avg_mul_left]

/-- The pairwise-independent hitter sampler on `K`: a seed `(a, b) ∈ K × K` queries the `t`
points `a + b · ι j` along a line, for distinct `ι j`. It hits every event of density at most
`s < 1` with error `s / (t (1 - s))`, by Chebyshev's inequality. -/
def affineHitterSampler {K : Type*} [Field K] [Fintype K]
    {t : ℕ} (ht : 0 < t) (ι : Fin t → K)
    (hι : Function.Injective ι) {s ε : ℝ}
    (_hs0 : 0 ≤ s) (hs1 : s < 1)
    (hε : s / ((t : ℝ) * (1 - s)) ≤ ε) :
    PCP.HitterSampler K (K × K) t s ε := by
  let q : K × K → Fin t → K := fun p j => p.1 + p.2 * ι j
  refine { queries := q, sound := ?_ }
  intro A hA
  classical
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let f : K → ℝ := fun R => if A R then 1 else 0
  let p : ℝ := Probability.avg f
  have hp : p = Probability.eventProb A := by
    rfl
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact Probability.eventProb_nonneg A
  have hpA : p ≤ s := by simpa [hp] using hA
  have hp1 : p < 1 := lt_of_le_of_lt hpA hs1
  have hfsq : (fun R : K => f R ^ (2 : ℕ)) = f := by
    funext R
    by_cases hR : A R <;> simp [f, hR]
  have hmean : ∀ j : Fin t,
      Probability.avg (fun ω : K × K => f (q ω j)) = Probability.avg f := by
    intro j
    exact affine_marginal_avg f (ι j)
  have hsq : ∀ j : Fin t,
      Probability.avg (fun ω : K × K => f (q ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : K => f R ^ (2 : ℕ)) := by
    intro j
    exact affine_marginal_avg (fun R : K => f R ^ (2 : ℕ)) (ι j)
  have hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : K × K => f (q ω j) * f (q ω k)) =
        (Probability.avg f) ^ (2 : ℕ) := by
    intro j k hjk
    simpa [pow_two] using affine_pair_avg f (ι j) (ι k) (fun heq => hjk (hι heq))
  have hidentity := avg_sq_deviation_eq ht q f hmean hsq hpair
  have hvar : Probability.avg (fun ω : K × K =>
      (Probability.avg (fun j : Fin t => f (q ω j)) - p) ^ (2 : ℕ)) ≤
      p * (1 - p) / (t : ℝ) := by
    rw [show (fun ω : K × K =>
        (Probability.avg (fun j : Fin t => f (q ω j)) - p) ^ (2 : ℕ)) =
        (fun ω : K × K =>
          (Probability.avg (fun j : Fin t => f (q ω j)) - Probability.avg f) ^ (2 : ℕ)) by
          funext ω
          rfl]
    rw [hidentity, hfsq]
    simp only [p]
    ring_nf
    exact le_rfl
  have htail := deviation_eventProb_le_of_second_moment ht q f hvar
    (sub_pos.mpr hp1)
  have hsubset : ∀ ω : K × K,
      (∀ j : Fin t, A (q ω j)) →
        1 - p ≤ |Probability.avg (fun j : Fin t => f (q ω j)) - p| := by
    intro ω hall
    have hsample : Probability.avg (fun j : Fin t => f (q ω j)) = 1 := by
      have hconst : (fun j : Fin t => f (q ω j)) = (fun _ => (1 : ℝ)) := by
        funext j
        simp [f, hall j]
      rw [hconst, Probability.avg_const]
    rw [hsample]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hp1))]
  have hall : Probability.eventProb (fun ω : K × K =>
      ∀ j : Fin t, A (q ω j)) ≤
      p * (1 - p) / (t : ℝ) / (1 - p) ^ (2 : ℕ) :=
    (Probability.eventProb_mono hsubset).trans htail
  have hprob : Probability.eventProb (fun ω : K × K =>
      ∀ j : Fin t, A (q ω j)) ≤
      p / ((t : ℝ) * (1 - p)) := by
    calc
      Probability.eventProb (fun ω : K × K => ∀ j : Fin t, A (q ω j)) ≤
          p * (1 - p) / (t : ℝ) / (1 - p) ^ (2 : ℕ) := hall
      _ = p / ((t : ℝ) * (1 - p)) := by
        field_simp [ne_of_gt (sub_pos.mpr hp1), ne_of_gt (by exact_mod_cast ht)]
  calc
    Probability.eventProb (fun ω : K × K => ∀ j : Fin t, A (q ω j)) ≤
        p / ((t : ℝ) * (1 - p)) := hprob
    _ ≤ s / ((t : ℝ) * (1 - s)) := by
      have hfrac : p / (1 - p) ≤ s / (1 - s) := by
        apply (div_le_div_iff₀ (sub_pos.mpr hp1) (sub_pos.mpr hs1)).mpr
        nlinarith
      calc
        p / ((t : ℝ) * (1 - p)) = (p / (1 - p)) / (t : ℝ) := by
          field_simp [ne_of_gt (sub_pos.mpr hp1), ne_of_gt (by exact_mod_cast ht)]
        _ ≤ (s / (1 - s)) / (t : ℝ) :=
          div_le_div_of_nonneg_right hfrac (by exact_mod_cast (Nat.zero_le t))
        _ = s / ((t : ℝ) * (1 - s)) := by
          field_simp [ne_of_gt (sub_pos.mpr hs1), ne_of_gt (by exact_mod_cast ht)]
    _ ≤ ε := hε

/-- Deviation bound for the affine sampler: for `f` with values in `[0, 1]`, the sample average
deviates from `avg f` by at least `γ` with probability at most `1 / (t γ²)`. -/
theorem affine_deviation_eventProb_le
    {K : Type*} [Field K] [Fintype K]
    {t : ℕ} (ht : 0 < t) (ι : Fin t → K)
    (hι : Function.Injective ι) (f : K → ℝ) {γ : ℝ}
    (hbound : ∀ R, 0 ≤ f R ∧ f R ≤ 1) (hγ : 0 < γ) :
    Probability.eventProb (fun ω : K × K =>
      γ ≤ |Probability.avg (fun j : Fin t => f (ω.1 + ω.2 * ι j)) - Probability.avg f|) ≤
      1 / ((t : ℝ) * γ ^ (2 : ℕ)) := by
  let q : K × K → Fin t → K := fun p j => p.1 + p.2 * ι j
  have hmean : ∀ j : Fin t,
      Probability.avg (fun ω : K × K => f (q ω j)) = Probability.avg f := by
    intro j
    exact affine_marginal_avg f (ι j)
  have hsq : ∀ j : Fin t,
      Probability.avg (fun ω : K × K => f (q ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : K => f R ^ (2 : ℕ)) := by
    intro j
    exact affine_marginal_avg (fun R : K => f R ^ (2 : ℕ)) (ι j)
  have hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : K × K => f (q ω j) * f (q ω k)) =
        (Probability.avg f) ^ (2 : ℕ) := by
    intro j k hjk
    simpa [pow_two] using affine_pair_avg f (ι j) (ι k) (fun heq => hjk (hι heq))
  have hsecond := avg_sq_deviation_le_avg_div ht q f hmean hsq hpair hbound
  have htail := deviation_eventProb_le_of_second_moment ht q f hsecond hγ
  have hfavg : Probability.avg f ≤ 1 := by
    calc
      Probability.avg f ≤ Probability.avg (fun _ : K => (1 : ℝ)) := by
        apply Probability.avg_le_avg'
        intro R
        exact (hbound R).2
      _ = 1 := Probability.avg_const 1
  have hden : 0 ≤ (t : ℝ) * γ ^ (2 : ℕ) := by
    positivity
  change Probability.eventProb (fun ω : K × K =>
      γ ≤ |Probability.avg (fun j : Fin t => f (q ω j)) - Probability.avg f|) ≤ _
  calc
    Probability.eventProb (fun ω : K × K =>
        γ ≤ |Probability.avg (fun j : Fin t => f (q ω j)) - Probability.avg f|) ≤
        Probability.avg f / (t : ℝ) / γ ^ (2 : ℕ) := htail
    _ = Probability.avg f / ((t : ℝ) * γ ^ (2 : ℕ)) := by
      field_simp [ne_of_gt (by exact_mod_cast ht), ne_of_gt (sq_pos_of_pos hγ)]
    _ ≤ 1 / ((t : ℝ) * γ ^ (2 : ℕ)) :=
      div_le_div_of_nonneg_right hfavg hden

/-- Randomness accounting for the affine sampler: for `t > 0` the seed space `K × K` satisfies
`PCP.AdditiveRandomBitsBound K (K × K) t`, that is `log₂ |K × K| ≤ log₂ |K| + C t`. The constant
chosen is `C = log₂ |K| + 1`, so it depends on `K`. -/

theorem additiveRandomBitsBound_affineSeed
    {K : Type} [Field K] [Fintype K] [Nonempty K] {t : Nat} (ht : 0 < t) :
    PCP.AdditiveRandomBitsBound K (K × K) t := by
  classical
  let n : ℝ := Fintype.card K
  have hnpos : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos
  have hnle : 1 ≤ n := by
    dsimp [n]
    have hcard : 0 < Fintype.card K := Fintype.card_pos
    have hcard1 : 1 ≤ Fintype.card K := by omega
    exact_mod_cast hcard1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnle
  let C : ℝ := Real.log n / Real.log 2 + 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact add_pos_of_nonneg_of_pos (div_nonneg hlogn hlog2.le) zero_lt_one
  · rw [Fintype.card_prod, Nat.cast_mul]
    rw [Real.log_mul hnpos.ne' hnpos.ne']
    dsimp [C, n]
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.succ_le_iff.mp ht)
    have hlogn' : 0 ≤ Real.log (Fintype.card K : ℝ) := by
      simpa using hlogn
    have hL_nonneg : 0 ≤ Real.log (Fintype.card K : ℝ) / Real.log 2 :=
      div_nonneg hlogn' hlog2.le
    have hLmul : Real.log (Fintype.card K : ℝ) / Real.log 2 ≤
        (Real.log (Fintype.card K : ℝ) / Real.log 2) * (t : ℝ) := by
      calc
        Real.log (Fintype.card K : ℝ) / Real.log 2 =
            (Real.log (Fintype.card K : ℝ) / Real.log 2) * 1 := by ring
        _ ≤ (Real.log (Fintype.card K : ℝ) / Real.log 2) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left htR hL_nonneg
    calc
      (Real.log (Fintype.card K : ℝ) + Real.log (Fintype.card K : ℝ)) /
          Real.log 2 = 2 * (Real.log (Fintype.card K : ℝ) / Real.log 2) := by ring
      _ ≤ Real.log (Fintype.card K : ℝ) / Real.log 2 +
          (Real.log (Fintype.card K : ℝ) / Real.log 2 + 1) * (t : ℝ) := by
        nlinarith
      _ = Real.log (Fintype.card K : ℝ) / Real.log 2 +
          (Real.log (Fintype.card K : ℝ) / Real.log 2 + 1) * (t : ℝ) := by rfl

end PairwiseIndependent

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- Real-valued deviation for the concrete powered Goldreich walk sampler. -/
theorem goldreich_poweredWalk_deviation_eventProb_le
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) {r t : Nat} (ht : 0 < t)
    (hr : (lam / (D : ℝ)) ^ r ≤ 1 / 4)
    (f : EuclideanSpace ℝ V)
    (hf : ∀ v : V, 0 ≤ f v ∧ f v ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) :
    Probability.eventProb (fun ω : PoweredSample V D r t =>
      γ ≤ |Probability.avg (fun j : Fin t =>
        f (poweredQueries (nbrStep G hreg) ω j)) - Probability.avg f|) ≤
      (1 + 2 * ((lam / (D : ℝ)) ^ r) /
        (1 - ((lam / (D : ℝ)) ^ r))) /
        ((t : ℝ) * γ ^ (2 : Nat)) := by
  have hvar := poweredQueries_centered_square_le G hreg W hDpos ht hr f
  have henergy := perpVec_energy_le_one f hf
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hα0 : 0 ≤ (lam / (D : ℝ)) ^ r := by
    exact pow_nonneg (div_nonneg W.lam_nonneg hDreal.le) r
  have hα1 : (lam / (D : ℝ)) ^ r < 1 := lt_of_le_of_lt hr (by norm_num)
  let C : ℝ := 1 + 2 * ((lam / (D : ℝ)) ^ r) /
    (1 - ((lam / (D : ℝ)) ^ r))
  have hden : 0 < 1 - ((lam / (D : ℝ)) ^ r) := by linarith
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hsc0 : 0 ≤ 1 / (t : ℝ) ^ (2 : Nat) * ((t : ℝ) * C) := by
    positivity
  have hsecond :
      Probability.avg (fun ω : PoweredSample V D r t =>
        (Probability.avg (fun j : Fin t =>
          f (poweredQueries (nbrStep G hreg) ω j)) - Probability.avg f) ^ (2 : Nat)) ≤
        C / (t : ℝ) := by
    calc
      _ ≤ (1 / (t : ℝ) ^ (2 : Nat)) * ((t : ℝ) * C) *
          Probability.avg (fun v : V => (perpVec f v) ^ (2 : Nat)) := by
            simpa [C] using hvar
      _ ≤ (1 / (t : ℝ) ^ (2 : Nat)) * ((t : ℝ) * C) * 1 := by
            exact mul_le_mul_of_nonneg_left henergy hsc0
      _ = C / (t : ℝ) := by
            dsimp [C]
            field_simp [ne_of_gt htR]
  have htail := PairwiseIndependent.deviation_eventProb_le_of_second_moment ht
    (fun ω : PoweredSample V D r t =>
      fun j : Fin t => poweredQueries (nbrStep G hreg) ω j) f hsecond hγ
  calc
    Probability.eventProb (fun ω : PoweredSample V D r t =>
        γ ≤ |Probability.avg (fun j : Fin t =>
          f (poweredQueries (nbrStep G hreg) ω j)) - Probability.avg f|) ≤
        (C / (t : ℝ)) / γ ^ (2 : Nat) := htail
    _ = C / ((t : ℝ) * γ ^ (2 : Nat)) := by
      field_simp [ne_of_gt htR, ne_of_gt hγ]

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- Construct the concrete powered-walk sampler together with its Boolean and real guarantees. -/
theorem goldreichPoweredWalkHitter_of_parameters
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) {r t : Nat} (ht : 0 < t)
    {s ε γ : ℝ} (hs0 : 0 ≤ s) (_hs1 : s < 1)
    (hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε)
    (hgap : (lam / (D : ℝ)) ^ r ≤ (1 - s) / 2)
    (hr : (lam / (D : ℝ)) ^ r ≤ 1 / 4)
    (hreal :
      (1 + 2 * ((lam / (D : ℝ)) ^ r) /
        (1 - ((lam / (D : ℝ)) ^ r))) /
        ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε)
    (hγ : 0 < γ) :
    ∃ H : HitterSampler V (PoweredSample V D r t) t s ε,
      ∀ f : EuclideanSpace ℝ V, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
        Probability.eventProb (fun ω : PoweredSample V D r t =>
          γ ≤ |Probability.avg (fun j : Fin t =>
            f (H.queries ω j)) - Probability.avg f|) ≤ ε := by
  have htheta0 : 0 ≤ (1 + s) / 2 := by linarith
  have hbound : ∀ A : V → Prop, Probability.eventProb A ≤ s →
      Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ (1 + s) / 2 := by
    intro A hA
    calc
      Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ s + (1 - s) / 2 :=
        add_le_add hA hgap
      _ = (1 + s) / 2 := by ring
  refine ⟨{ queries := fun ω j => poweredQueries (nbrStep G hreg) ω j, sound := ?_ }, ?_⟩
  · intro A hA
    have hcore := expanderWalk_restrictedHit_le_of_bound G hreg W hDpos htheta0 r t
      hbound A hA
    exact le_trans hcore hwalk
  · intro f hf
    simpa using le_trans
      (goldreich_poweredWalk_deviation_eventProb_le G hreg W hDpos ht hr f hf hγ)
      hreal

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- Transport the concrete powered sampler from `Fin |Rand|` to an arbitrary finite random space.

The same powered exponent is chosen for the Boolean gap and the real-valued tail; the latter is
bounded by `2 / (t * γ^2)` once the powered spectral ratio is at most `1 / 4`. -/
theorem goldreichPoweredWalkHitter_of_walkLength
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    {s ε γ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {t : Nat} (ht : 0 < t)
    (hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε)
    (hreal : 2 / ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε)
    (hγ : 0 < γ) :
    ∃ (Sample : Type) (sampleFintype : Fintype Sample),
      0 < @Fintype.card Sample sampleFintype ∧
        ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
          @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t ∧
            ∀ f : EuclideanSpace ℝ Rand, (∀ v, 0 ≤ f v ∧ f v ≤ 1) →
              Probability.eventProb (fun ω : Sample =>
                γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε := by
  classical
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    let e : Unit ≃ Rand := Fintype.equivOfCardEq (by simp [hcard1])
    refine ⟨Unit, inferInstance, by simp, ?_⟩
    refine ⟨{ queries := fun _ _ => e (), sound := ?_ }, ?_, ?_⟩
    · intro A hA
      have hAr : ¬ A (e ()) := by
        exact not_of_card_eq_one_eventProb_le_of_lt_one hcard1 hs1 A hA (e ())
      have hmono : Probability.eventProb (fun _ : Unit => ∀ _ : Fin t, A (e ())) ≤
          Probability.eventProb (fun _ : Unit => False) := by
        apply Probability.eventProb_mono
        intro _ h
        exact hAr (h ⟨0, ht⟩)
      have heta0 : 0 ≤ ε := by
        exact le_trans (pow_nonneg (by linarith : 0 ≤ (1 + s) / 2) _) hwalk
      exact le_trans (hmono.trans (by simp)) heta0
    · exact ⟨1, one_pos, by rw [hcard1]; simp⟩
    · intro f hf
      have havg : Probability.avg (fun _ : Unit => f (e ())) = Probability.avg f := by
        exact Probability.avg_equiv e f
      let : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      have hfin : Probability.avg (fun _ : Fin t => f (e ())) = f (e ()) := by
        exact Probability.avg_const _
      have hzero : Probability.eventProb (fun _ : Unit =>
          γ ≤ |Probability.avg (fun _ : Fin t => f (e ())) - Probability.avg f|) = 0 := by
        have hpoint : f (e ()) = Probability.avg f := by
          calc
            f (e ()) = Probability.avg (fun _ : Unit => f (e ())) :=
              (Probability.avg_const _).symm
            _ = Probability.avg f := havg
        rw [hfin, hpoint]
        simp [not_le_of_gt hγ]
      exact hzero.le.trans (le_trans (by positivity) hwalk)
  · set N := Fintype.card Rand with hNdef
    have hNpos : 0 < N := by
      rw [hNdef]
      omega
    obtain ⟨G, D, lam, hreg, hDpos, hlam0, hlamD, ⟨W⟩⟩ :=
      exists_signedSpectralWitness N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    have hdelta : 0 < min ((1 - s) / 2) (1 / 4 : ℝ) := by
      apply lt_min
      · linarith
      · norm_num
    obtain ⟨r, hr⟩ := exists_pow_spectralGap_le hDpos hlamD hdelta
    have hrgap : (lam / (D : ℝ)) ^ r ≤ (1 - s) / 2 :=
      le_trans hr (min_le_left _ _)
    have hrquarter : (lam / (D : ℝ)) ^ r ≤ (1 / 4 : ℝ) :=
      le_trans hr (min_le_right _ _)
    have htheta0 : 0 ≤ (1 + s) / 2 := by linarith
    have hbound : ∀ A : Fin N → Prop, Probability.eventProb A ≤ s →
        Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ (1 + s) / 2 := by
      intro A hA
      calc
        Probability.eventProb A + (lam / (D : ℝ)) ^ r ≤ s + (1 - s) / 2 :=
          add_le_add hA hrgap
        _ = (1 + s) / 2 := by ring
    refine ⟨PoweredSample (Fin N) D r t, inferInstance, ?_, ?_⟩
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_pos hNpos (pow_pos (pow_pos hDpos r) _)
    · refine ⟨{ queries := fun ω j => e (poweredQueries (nbrStep G hreg) ω j), sound := ?_ }, ?_, ?_⟩
      · intro A hA
        have hAe : Probability.eventProb (A ∘ e) ≤ s := by
          rwa [Probability.eventProb_equiv e (A ∘ e) A (fun v => Iff.rfl)]
        have hcore := expanderWalk_restrictedHit_le_of_bound G hreg W hDpos htheta0 r t
          hbound (A ∘ e) hAe
        exact le_trans hcore hwalk
      · have hVbound : AdditiveRandomBitsBound (Fin N)
            (PoweredSample (Fin N) D r t) t :=
          additiveRandomBitsBound_poweredSample D r t hDpos
        exact additiveRandomBitsBound_of_card_eq (by rw [Fintype.card_fin]) hVbound
      · intro f hf
        let g : EuclideanSpace ℝ (Fin N) := genVec (fun v => f (e v))
        have hg : ∀ v : Fin N, 0 ≤ g v ∧ g v ≤ 1 := by
          intro v
          simpa [g, genVec] using hf (e v)
        have htail := goldreich_poweredWalk_deviation_eventProb_le G hreg W hDpos ht
          hrquarter g hg hγ
        have havg : Probability.avg (fun v : Fin N => f (e v)) = Probability.avg f :=
          Probability.avg_equiv e f
        have hmean : Probability.avg g = Probability.avg f := by
          simpa [g, genVec] using havg
        have htail' := le_trans htail (by
          have hfactor :
              (1 + 2 * ((lam / (D : ℝ)) ^ r) /
                (1 - ((lam / (D : ℝ)) ^ r))) ≤ (2 : ℝ) := by
            have hα0 : 0 ≤ (lam / (D : ℝ)) ^ r := by
              exact pow_nonneg (div_nonneg hlam0 (by positivity)) r
            have hα1 : (lam / (D : ℝ)) ^ r < 1 :=
              lt_of_le_of_lt hrquarter (by norm_num)
            have hden : 0 < 1 - ((lam / (D : ℝ)) ^ r) := by linarith
            have hfrac : 2 * ((lam / (D : ℝ)) ^ r) /
                (1 - ((lam / (D : ℝ)) ^ r)) ≤ 1 := by
              apply (div_le_iff₀ hden).2
              nlinarith
            linarith
          exact div_le_div_of_nonneg_right hfactor (by positivity))
        rw [hmean] at htail'
        exact htail'.trans hreal

open PCP in
set_option maxHeartbeats 3000000 in
/-- Choose one finite repetition length for both sampler estimates in Lemma 2.11.

The Boolean walk estimate is obtained first at a geometric length. Enlarging that length to exceed
`2 / (ε * γ^2)` preserves the Boolean estimate and supplies the real-valued tail budget. -/
theorem goldreich_walkLength_of_parameters
    {s ε γ : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 < γ) :
    ∃ t : Nat, 0 < t ∧ ((1 + s) / 2) ^ (t - 1) ≤ ε ∧
      2 / ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε := by
  have htheta0 : 0 < (1 + s) / 2 := by linarith
  have htheta1 : (1 + s) / 2 < 1 := by linarith
  obtain ⟨t₀, ht₀, hwalk₀, _hbound₀⟩ :=
    exists_geometric_walkLength htheta0 htheta1 hε0 hε1
  have hB : 0 < ε * γ ^ (2 : Nat) := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (ε * γ ^ (2 : Nat)))
  have hn0 : 0 < n := by
    have hx : 0 < 2 / (ε * γ ^ (2 : Nat)) := by positivity
    have : (0 : ℝ) < n := lt_trans hx hn
    exact_mod_cast this
  let t := max t₀ n
  have ht : 0 < t := by
    dsimp [t]
    omega
  have ht₀t : t₀ ≤ t := by exact Nat.le_max_left _ _
  have hnt : n ≤ t := by exact Nat.le_max_right _ _
  have hexp : t₀ - 1 ≤ t - 1 := by omega
  have hpow : ((1 + s) / 2) ^ (t - 1) ≤ ((1 + s) / 2) ^ (t₀ - 1) := by
    exact pow_le_pow_of_le_one htheta0.le htheta1.le hexp
  have hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε := hpow.trans hwalk₀
  have hmul : 2 < (n : ℝ) * (ε * γ ^ (2 : Nat)) := by
    exact (div_lt_iff₀ hB).mp hn
  have hntR : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
  have hprod : (n : ℝ) * (ε * γ ^ (2 : Nat)) ≤
      (t : ℝ) * (ε * γ ^ (2 : Nat)) :=
    mul_le_mul_of_nonneg_right hntR hB.le
  have hmul' : 2 ≤ (t : ℝ) * (ε * γ ^ (2 : Nat)) :=
    le_of_lt (hmul.trans_le hprod)
  have hden : 0 < (t : ℝ) * γ ^ (2 : Nat) := by positivity
  have hreal : 2 / ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε := by
    apply (div_le_iff₀ hden).2
    nlinarith [hmul']
  exact ⟨t, ht, hwalk, hreal⟩

/-!
## Independent tuple concentration

Independent repetition uses the full tuple space `Fin t → Rand`. The following coordinate
reindexing facts give its one-coordinate and two-coordinate uniform marginals, which are then
fed into the pairwise-independent second-moment bounds above.
-/

namespace IndependentSampler

theorem avg_pi_eval {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    {t : ℕ} (ht : 0 < t) (p : Fin t) (f : Rand → ℝ) :
    Probability.avg (fun ω : Fin t → Rand => f (ω p)) = Probability.avg f := by
  cases t with
  | zero => exact Fin.elim0 p
  | succ n =>
      let e : Rand × (Fin n → Rand) ≃ (Fin (n + 1) → Rand) :=
        Fin.insertNthEquiv (fun _ : Fin (n + 1) => Rand) p
      calc
        Probability.avg (fun ω : Fin (n + 1) → Rand => f (ω p)) =
            Probability.avg (fun z : Rand × (Fin n → Rand) => f ((e z) p)) := by
              exact (Probability.avg_equiv e (fun ω : Fin (n + 1) → Rand => f (ω p))).symm
        _ = Probability.avg (fun z : Rand × (Fin n → Rand) => f z.1) := by
              congr 1
              funext z
              simp [e]
        _ = Probability.avg f := Probability.avg_product_right_const f

theorem avg_pi_eval_mul {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    {t : ℕ} (ht : 0 < t) (j k : Fin t) (hjk : j ≠ k) (f : Rand → ℝ) :
    Probability.avg (fun ω : Fin t → Rand => f (ω j) * f (ω k)) =
      (Probability.avg f) * (Probability.avg f) := by
  cases t with
  | zero => exact Fin.elim0 j
  | succ n =>
      obtain ⟨q, hq⟩ :=
        Fin.exists_succAbove_eq (x := k) (y := j) (Ne.symm hjk)
      let e : Rand × (Fin n → Rand) ≃ (Fin (n + 1) → Rand) :=
        Fin.insertNthEquiv (fun _ : Fin (n + 1) => Rand) j
      have htail : 0 < n := by
        by_contra hn
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst n
        exact Fin.elim0 q
      calc
        Probability.avg (fun ω : Fin (n + 1) → Rand => f (ω j) * f (ω k)) =
            Probability.avg (fun z : Rand × (Fin n → Rand) =>
              f ((e z) j) * f ((e z) k)) := by
              exact (Probability.avg_equiv e
                (fun ω : Fin (n + 1) → Rand => f (ω j) * f (ω k))).symm
        _ = Probability.avg (fun z : Rand × (Fin n → Rand) =>
              f z.1 * f (z.2 q)) := by
              congr 1
              funext z
              simp [e]
              rw [← hq]
              simp
        _ = Probability.avg (fun a : Rand =>
              Probability.avg (fun b : Fin n → Rand => f a * f (b q))) := by
              exact Probability.avg_prod_eq_avg_avg
                (fun (a : Rand) (b : Fin n → Rand) => f a * f (b q))
        _ = Probability.avg (fun a : Rand => f a * Probability.avg f) := by
              congr 1
              funext a
              rw [Probability.avg_mul_left]
              rw [avg_pi_eval htail q f]
        _ = Probability.avg f * Probability.avg f := by
              have h := Probability.avg_mul_left (Probability.avg f) f
              simpa [mul_comm] using h

/-- Deviation bound for `t` independent uniform samples: for `f` with values in `[0, 1]`, the
sample average deviates from `avg f` by at least `γ` with probability at most `1 / (t γ²)`. -/
theorem deviation_eventProb_le
    {Rand : Type*} [Fintype Rand] [Nonempty Rand]
    {t : ℕ} (ht : 0 < t) (f : Rand → ℝ) {γ : ℝ}
    (hbound : ∀ R, 0 ≤ f R ∧ f R ≤ 1) (hγ : 0 < γ) :
    Probability.eventProb (fun ω : Fin t → Rand =>
      γ ≤ |Probability.avg (fun j : Fin t => f (ω j)) - Probability.avg f|) ≤
      1 / ((t : ℝ) * γ ^ (2 : ℕ)) := by
  have hmean : ∀ j : Fin t,
      Probability.avg (fun ω : Fin t → Rand => f (ω j)) = Probability.avg f := by
    intro j
    exact avg_pi_eval ht j f
  have hsq : ∀ j : Fin t,
      Probability.avg (fun ω : Fin t → Rand => f (ω j) ^ (2 : ℕ)) =
        Probability.avg (fun R : Rand => f R ^ (2 : ℕ)) := by
    intro j
    exact avg_pi_eval ht j (fun R => f R ^ (2 : ℕ))
  have hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : Fin t → Rand => f (ω j) * f (ω k)) =
        (Probability.avg f) ^ (2 : ℕ) := by
    intro j k hjk
    rw [avg_pi_eval_mul ht j k hjk f]
    ring
  have hsecond := PairwiseIndependent.avg_sq_deviation_le_avg_div
    ht (fun ω : Fin t → Rand => fun j : Fin t => ω j) f hmean hsq hpair hbound
  have hfavg : Probability.avg f ≤ 1 := by
    rw [← Probability.avg_const (α := Rand) 1]
    apply Probability.avg_le_avg
    intro R
    exact (hbound R).2
  have htail := PairwiseIndependent.pairwise_deviation_eventProb_le
    ht (fun ω : Fin t → Rand => fun j : Fin t => ω j) f hsecond hγ
  calc
    Probability.eventProb (fun ω : Fin t → Rand =>
        γ ≤ |Probability.avg (fun j : Fin t => f (ω j)) - Probability.avg f|) ≤
        Probability.avg f / ((t : ℝ) * γ ^ (2 : ℕ)) := by
          simpa using htail
    _ ≤ 1 / ((t : ℝ) * γ ^ (2 : ℕ)) := by
          apply div_le_div_of_nonneg_right hfavg
          positivity

end IndependentSampler

namespace PCPPVerifier

open PCP

set_option linter.style.haveILetI false

/-!
## Ordinary soundness of Goldreich-walk repetition

`PCP.goldreich_expanderWalk_hitter_density` constructs the Boolean expander-walk hitter and its
additive random-bit bound. This section applies that sampler to the PCPP repetition
construction. It states ordinary soundness only; robust soundness needs a real-valued deviation
estimate, which this section does not use.
-/

/-- Repeating a PCPP verifier with soundness error `s < 1` along an expander-walk hitter gives
soundness error `ε`, for some walk length `t > 0` whose seed space satisfies
`PCP.AdditiveRandomBitsBound`. -/
theorem goldreichHitterRepeat_soundness
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type}
    [Fintype Rand] [Nonempty Rand]
    {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t ∧
        PCP.AdditiveRandomBitsBound Rand Sample t ∧
          ∃ H : @PCP.HitterSampler Rand Sample inferInstance sampleFintype t s ε,
            ∀ x y, IsFarFromLanguage L x y δ →
              ∀ π : Fin proofLen → Fin (2 ^ answerBits),
                Probability.eventProb (fun ω : Sample =>
                  (hitterRepeat V H).toQueryVerifier.accepts x
                    (combineProof y π) ω) ≤ ε := by
  obtain ⟨t, Sample, sampleFintype, ht, _hwalk, ⟨H, hbits⟩⟩ :=
    PCP.goldreich_expanderWalk_hitter_density Rand s ε hs0 hs1 hε0 hε1
  refine ⟨t, Sample, sampleFintype, ht, hbits, H, ?_⟩
  exact (hitterRepeat V H).soundness

/--
The repeated verifier's local distance is the average of its block distances.

The hypotheses `ht` and `hq` exclude empty repetition and query index sets, and `hlocal` excludes
the empty-code case of `distanceToCode`; without it the totalized distance convention makes
the product identity false.
-/
theorem hitterRepeat_localDistToAccept_eq_avg
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (x : X) (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (ω : Sample) :
    (hitterRepeat V H).localDistToAccept x (combineProof y π) ω =
      Probability.avg (fun j : Fin t =>
        V.localDistToAccept x (combineProof y π) (H.queries ω j)) := by
  haveI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  haveI : Nonempty (Fin queryCount) := ⟨⟨0, hq⟩⟩
  let C : Fin t → Set (Fin queryCount → Fin (2 ^ answerBits)) := fun j =>
    {w | V.toQueryVerifier.acceptLocal x (H.queries ω j) w}
  let e : Fin (t * queryCount) ≃ Fin t × Fin queryCount := finProdFinEquiv.symm
  let wflat : Fin (t * queryCount) → Fin (2 ^ answerBits) :=
    (hitterRepeat V H).toQueryVerifier.localView x (combineProof y π) ω
  have hC : ∀ j : Fin t, (C j).Nonempty := by
    intro j
    exact hlocal x (H.queries ω j)
  have hCprod : (productCode C).Nonempty := by
    choose c hc using hC
    exact ⟨fun p => c p.1 p.2, fun j => hc j⟩
  have hset :
      {w : Fin (t * queryCount) → Fin (2 ^ answerBits) |
        (hitterRepeatQueryVerifier V H).acceptLocal x ω w} =
        {w | RobustLTC.MProduct.reindexWord e w ∈ productCode C} := by
    ext w
    simp [productCode, C, e, RobustLTC.MProduct.reindexWord,
      hitterRepeatQueryVerifier]
  unfold PCPPVerifier.localDistToAccept
  change distanceToCode
      {w : Fin (t * queryCount) → Fin (2 ^ answerBits) |
        (hitterRepeatQueryVerifier V H).acceptLocal x ω w} wflat = _
  rw [hset]
  rw [RobustLTC.MProduct.distanceToCode_reindex_eq e (productCode C) hCprod wflat]
  rw [distanceToCode_product_eq_avg C hC (RobustLTC.MProduct.reindexWord e wflat)]
  apply congrArg Probability.avg
  funext j
  congr 1
  funext k
  change (hitterRepeatQueryVerifier V H).localView x (combineProof y π) ω
      (finProdFinEquiv (j, k)) = _
  exact hitterRepeatQueryVerifier_localView V H x (combineProof y π) ω j k

set_option linter.style.haveILetI true

/--
Robustness transfer through the repeated verifier, given a bounded real-valued deviation estimate
for the sampler.

This is the finite transformation step of Lemma 2.11: if the base verifier has expected
robustness `ρ` and the sampler's average of every `[0, 1]`-valued function deviates from its mean
by at least `γ` with probability at most `ε`, then the repeated verifier has robustness `ρ - γ`
with error `ε`. The sampler is arbitrary; the deviation inequality is a hypothesis about the
query map used.
-/
theorem hitterRepeat_robustSoundnessProb_of_deviation_bound
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hrobust : V.RobustSoundness ρ)
    (hγ : 0 ≤ γ)
    (havg : ∀ f : Rand → ℝ, (∀ R, 0 ≤ f R ∧ f R ≤ 1) →
      Probability.eventProb (fun ω : Sample =>
        γ ≤ |Probability.avg (fun j : Fin t => f (H.queries ω j)) - Probability.avg f|) ≤ ε) :
    (hitterRepeat V H).RobustSoundnessProb (ρ - γ) ε := by
  intro x y hfar π
  let D : Rand → ℝ := fun R => V.localDistToAccept x (combineProof y π) R
  have hD : ∀ R, 0 ≤ D R ∧ D R ≤ 1 := by
    intro R
    constructor
    · exact RobustLTC.distanceToCode_nonneg _ _
    · exact V.localDistToAccept_le_one x (combineProof y π) R
  have htail := havg D hD
  have hbase : ρ ≤ Probability.avg D := hrobust x y hfar π
  have hpoint : ∀ ω : Sample,
      (hitterRepeat V H).localDistToAccept x (combineProof y π) ω ≤ ρ - γ →
        γ ≤ |Probability.avg (fun j : Fin t => D (H.queries ω j)) - Probability.avg D| := by
    intro ω hω
    have hdist := hitterRepeat_localDistToAccept_eq_avg ht hq V H hlocal x y π ω
    rw [hdist] at hω
    have hnonpos : Probability.avg (fun j : Fin t => D (H.queries ω j)) - Probability.avg D ≤ 0 := by
      linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  exact (Probability.eventProb_mono hpoint).trans htail

/-- Lemma 2.11 for independent repetition: `t` independent copies give robustness `ρ - γ` with
error `ε` when `s^t ≤ ε` and `1 / (t γ²) ≤ ε`. -/
theorem independentHitterRepeat_robustSoundnessProb
    {X : Type*} {KeyLen proofLen answerBits queryCount : ℕ} {F : Type*}
    [Fintype F] [Nonempty F]
    {L : PairLanguage X KeyLen answerBits} {δ s ε γ ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X KeyLen proofLen answerBits queryCount F L δ s)
    (hpow : s ^ t ≤ ε)
    (hεdev : 1 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hrobust : V.RobustSoundness ρ) (hγ : 0 < γ) :
    (hitterRepeat V
      (PCP.HitterSampler.independent (Rand := F) t hpow)).RobustSoundnessProb
        (ρ - γ) ε := by
  let H := PCP.HitterSampler.independent (Rand := F) t hpow
  apply hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hq V H hlocal hrobust (le_of_lt hγ)
  intro f hbound
  exact le_trans (IndependentSampler.deviation_eventProb_le ht f hbound hγ) hεdev

/-- Lemma 2.11 for the affine pairwise-independent sampler: robustness `ρ - γ` with error `ε`
when `s / (t (1 - s)) ≤ ε` and `1 / (t γ²) ≤ ε`. -/
theorem affineHitterRepeat_robustSoundnessProb
    {X : Type*} {KeyLen proofLen answerBits queryCount : ℕ} {F : Type*}
    [Field F] [Fintype F]
    {L : PairLanguage X KeyLen answerBits} {δ s ε γ ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X KeyLen proofLen answerBits queryCount F L δ s)
    (ι : Fin t → F) (hι : Function.Injective ι)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hεhit : s / ((t : ℝ) * (1 - s)) ≤ ε)
    (hεdev : 1 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hrobust : V.RobustSoundness ρ) (hγ : 0 < γ) :
    (hitterRepeat V
      (PairwiseIndependent.affineHitterSampler ht ι hι hs0 hs1 hεhit)).RobustSoundnessProb
        (ρ - γ) ε := by
  let H := PairwiseIndependent.affineHitterSampler ht ι hι hs0 hs1 hεhit
  apply hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hq V H hlocal hrobust (le_of_lt hγ)
  intro f hbound
  exact le_trans (PairwiseIndependent.affine_deviation_eventProb_le ht ι hι f hbound hγ)
    hεdev

/-- Lemma 2.12 for the affine sampler, with `8 / ρ` repetitions (`ERRATA.md` E141): a verifier
with expected robustness `ρ > 0`, repeated `t ≥ 8 / ρ` times along a line, has robustness
`ρ / 2` with error `1 / 2`.

The proof applies the one-sided bound `PairwiseIndependent.lowerTail_eventProb_le_half` directly
at threshold `ρ / 2`, rather than the weaker two-sided deviation transfer above. -/
theorem affineHitterRepeat_robustSoundnessProb_of_expected_robustness
    {X : Type*} {KeyLen proofLen answerBits queryCount : ℕ} {F : Type*}
    [Field F] [Fintype F]
    {L : PairLanguage X KeyLen answerBits} {δ s ε ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X KeyLen proofLen answerBits queryCount F L δ s)
    (ι : Fin t → F) (hι : Function.Injective ι)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hεhit : s / ((t : ℝ) * (1 - s)) ≤ ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hrobust : V.RobustSoundness ρ) (hρ : 0 < ρ)
    (htρ : 8 / ρ ≤ (t : ℝ)) :
    (hitterRepeat V
      (PairwiseIndependent.affineHitterSampler ht ι hι hs0 hs1 hεhit)).RobustSoundnessProb
        (ρ / 2) (1 / 2) := by
  let H := PairwiseIndependent.affineHitterSampler ht ι hι hs0 hs1 hεhit
  intro x y hfar π
  let D : F → ℝ := fun R => V.localDistToAccept x (combineProof y π) R
  have hD : ∀ R, 0 ≤ D R ∧ D R ≤ 1 := by
    intro R
    constructor
    · exact RobustLTC.distanceToCode_nonneg _ _
    · exact V.localDistToAccept_le_one x (combineProof y π) R
  have hbase : ρ ≤ Probability.avg D := by
    simpa [D] using hrobust x y hfar π
  have hmean : ∀ j : Fin t,
      Probability.avg (fun ω : F × F => D (ω.1 + ω.2 * ι j)) = Probability.avg D := by
    intro j
    exact PairwiseIndependent.affine_marginal_avg D (ι j)
  have hsq : ∀ j : Fin t,
      Probability.avg (fun ω : F × F => D (ω.1 + ω.2 * ι j) ^ (2 : ℕ)) =
        Probability.avg (fun R : F => D R ^ (2 : ℕ)) := by
    intro j
    exact PairwiseIndependent.affine_marginal_avg (fun R : F => D R ^ (2 : ℕ)) (ι j)
  have hpair : ∀ (j k : Fin t), j ≠ k →
      Probability.avg (fun ω : F × F =>
        D (ω.1 + ω.2 * ι j) * D (ω.1 + ω.2 * ι k)) =
        (Probability.avg D) ^ (2 : ℕ) := by
    intro j k hjk
    simpa [pow_two] using PairwiseIndependent.affine_pair_avg D (ι j) (ι k)
      (fun heq => hjk (hι heq))
  have htail := PairwiseIndependent.lowerTail_eventProb_le_half ht
    (fun ω : F × F => fun j : Fin t => ω.1 + ω.2 * ι j) D hmean hsq hpair hD hρ hbase htρ
  have hevent :
      (fun ω : F × F =>
        (hitterRepeat V H).localDistToAccept x (combineProof y π) ω ≤ ρ / 2) =
      (fun ω : F × F =>
        Probability.avg (fun j : Fin t => D (ω.1 + ω.2 * ι j)) ≤ ρ / 2) := by
    funext ω
    rw [hitterRepeat_localDistToAccept_eq_avg ht hq V H hlocal x y π ω]
    rfl
  rw [hevent]
  exact htail

/-- `affineHitterRepeat_robustSoundnessProb` together with the randomness bound of the affine
seed. -/

theorem affineHitterRepeat_robustSoundnessProb_with_randomness
    {X : Type*} {KeyLen proofLen answerBits queryCount : ℕ} {F : Type}
    [Field F] [Fintype F]
    {L : PairLanguage X KeyLen answerBits} {δ s ε γ ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCPPVerifier X KeyLen proofLen answerBits queryCount F L δ s)
    (ι : Fin t → F) (hι : Function.Injective ι)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hεhit : s / ((t : ℝ) * (1 - s)) ≤ ε)
    (hεdev : 1 / ((t : ℝ) * γ ^ (2 : ℕ)) ≤ ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hrobust : V.RobustSoundness ρ) (hγ : 0 < γ) :
    PCP.AdditiveRandomBitsBound F (F × F) t ∧
      (hitterRepeat V
        (PairwiseIndependent.affineHitterSampler ht ι hι hs0 hs1 hεhit)).RobustSoundnessProb
        (ρ - γ) ε := by
  refine ⟨PairwiseIndependent.additiveRandomBitsBound_affineSeed ht, ?_⟩
  exact affineHitterRepeat_robustSoundnessProb ht hq V ι hι hs0 hs1 hεhit hεdev hlocal
    hrobust hγ

end PCPPVerifier

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- Lemma 2.11 for the powered Goldreich walk sampler on an arbitrary finite random space, given a
walk length `t` satisfying the Boolean hitting bound `hwalk` and the real-valued tail bound
`hreal`. -/
theorem goldreichPoweredWalkHitterRepeat_of_walkLength
    {X : Type*} {K proofLen answerBits queryCount : Nat}
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) {t : Nat} (ht : 0 < t)
    (hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε)
    (hreal : 2 / ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε)
    (hq : 0 < queryCount)
    (Vver : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        Vver.toQueryVerifier.acceptLocal x R w})
    (hrobust : Vver.RobustSoundness ρ) (hγ : 0 < γ) :
    ∃ (Sample : Type) (sampleFintype : Fintype Sample),
      0 < @Fintype.card Sample sampleFintype ∧
        ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
          @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t ∧
            (PCPPVerifier.hitterRepeat Vver H).RobustSoundnessProb (ρ - γ) ε := by
  obtain ⟨Sample, sampleFintype, hcard, H, hbits, hdev⟩ :=
    goldreichPoweredWalkHitter_of_walkLength Rand hs0 hs1 ht hwalk hreal hγ
  let : Fintype Sample := sampleFintype
  refine ⟨Sample, sampleFintype, hcard, H, hbits, ?_⟩
  apply PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hq Vver H hlocal hrobust (le_of_lt hγ)
  intro f hf
  have hgen : ∀ v : Rand, 0 ≤ genVec f v ∧ genVec f v ≤ 1 := by
    intro v
    simpa [genVec] using hf v
  simpa [genVec, Probability.avg] using hdev (genVec f) hgen

open PCP in
set_option maxHeartbeats 3000000 in
/-- Finite Lemma 2.11 parameter choice: one repetition length for both estimates. -/
theorem goldreichPoweredWalkHitterRepeat_of_parameters
    {X : Type*} {K proofLen answerBits queryCount : Nat}
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : 0 < γ) (hq : 0 < queryCount)
    (Vver : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        Vver.toQueryVerifier.acceptLocal x R w})
    (hrobust : Vver.RobustSoundness ρ) :
    ∃ (t : Nat) (Sample : Type) (sampleFintype : Fintype Sample),
      0 < t ∧ 0 < @Fintype.card Sample sampleFintype ∧
        @AdditiveRandomBitsBound Rand Sample inferInstance sampleFintype t ∧
          ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t s ε,
            (PCPPVerifier.hitterRepeat Vver H).RobustSoundnessProb (ρ - γ) ε := by
  obtain ⟨t, ht, hwalk, hreal⟩ :=
    goldreich_walkLength_of_parameters hs0 hs1 hε0 hε1 hγ
  obtain ⟨Sample, sampleFintype, hcard, H, hbits, hrobustRep⟩ :=
    goldreichPoweredWalkHitterRepeat_of_walkLength hs0 hs1 ht hwalk hreal hq Vver hlocal
      hrobust hγ
  exact ⟨t, Sample, sampleFintype, ht, hcard, hbits, H, hrobustRep⟩

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 3000000 in
/-- Lemma 2.11 for the powered walk sampler on a given regular expander `G` with spectral bound
`lam`, with explicit conditions on the power `r` and the walk length `t`. -/
theorem goldreichPoweredWalkHitterRepeat_robustSoundnessProb_of_parameters
    {X : Type*} {K proofLen answerBits queryCount : Nat} {V : Type}
    [Fintype V] [DecidableEq V] [Nonempty V]
    {L : PairLanguage X K answerBits} {δ s ε γ ρ : ℝ}
    (G : PCP.Dinur.ConstraintGraph V Unit) {D : Nat}
    (hreg : G.IsRegularWithLoops D) {lam : ℝ}
    (W : SignedSpectralGapWitness G D lam)
    (hDpos : 0 < D) {r t : Nat} (ht : 0 < t)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hwalk : ((1 + s) / 2) ^ (t - 1) ≤ ε)
    (hgap : (lam / (D : ℝ)) ^ r ≤ (1 - s) / 2)
    (hr : (lam / (D : ℝ)) ^ r ≤ 1 / 4)
    (hreal :
      (1 + 2 * ((lam / (D : ℝ)) ^ r) /
        (1 - ((lam / (D : ℝ)) ^ r))) /
        ((t : ℝ) * γ ^ (2 : Nat)) ≤ ε)
    (hq : 0 < queryCount)
    (Vver : PCPPVerifier X K proofLen answerBits queryCount V L δ s)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        Vver.toQueryVerifier.acceptLocal x R w})
    (hrobust : Vver.RobustSoundness ρ) (hγ : 0 < γ) :
    ∃ H : HitterSampler V (PoweredSample V D r t) t s ε,
      (PCPPVerifier.hitterRepeat Vver H).RobustSoundnessProb (ρ - γ) ε := by
  obtain ⟨H, hdev⟩ := goldreichPoweredWalkHitter_of_parameters G hreg W hDpos ht
    hs0 hs1 hwalk hgap hr hreal hγ
  refine ⟨H, ?_⟩
  apply PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound
    ht hq Vver H hlocal hrobust (le_of_lt hγ)
  intro f hf
  have hgen : ∀ v : V, 0 ≤ genVec f v ∧ genVec f v ≤ 1 := by
    intro v
    simpa [genVec] using hf v
  simpa [genVec, Probability.avg] using hdev (genVec f) hgen

end

end
end PCP.BGHSV04
