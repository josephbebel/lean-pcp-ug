import Slice.LowDegreeTest.Section7.TerminalCompletion
import Slice.LowDegreeTest.Section7.LargeDistance
import Slice.LowDegreeTest.Section7.SmallDistanceTail

/-!
# Section 7: the chain of partial matchings in the large distance case

The large distance case of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*Low-Degree Testing Over Boolean Slices* (ECCC TR26-152), with equation (21) corrected as in
`ERRATA.md` E222. The perfect matching is built one edge at a time. As long as the restricted
function stays far from degree `d` (distance above `ε₁ = 2^(-(4d+8))`), equation (20) keeps it
far after the next edge with probability `section7StepSurvivalFactor`; once it drops to the middle
range, the corrected equation (21) bounds the remaining completion; at the terminal half-size `k`,
Proposition 4.2 gives an inverse-factorial bound. The argument follows the stopping-time
composition of Amireddy–Srinivasan–Sudan [ASS23], keeping the residual perfect matching at every
step. The result is `section7PrefixChain_completionProbability_ge`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-- The probability bound of equation (20) at residual half-size `n` and the paper's parameter
`t = 20d`: `1 - 2(20d)² / C(2n, 2)`. -/
noncomputable def section7StepSurvivalFactor (d n : ℕ) : ℝ :=
  1 - ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) /
    (((2 * n).choose 2 : ℕ) : ℝ)

/-- The product of the equation-(20) factors `section7StepSurvivalFactor d (k + s)` for
`s = 1, …, t`, the probability of staying far from degree `d` while the residual half-size goes
from `k + t` down to `k`. -/
noncomputable def section7PathSurvivalFactor (k d : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
      section7StepSurvivalFactor d (k + t + 1) *
        section7PathSurvivalFactor k d t

/-- `min (2^(-20d) / 4) (1 / (2k)!)`: a common lower bound for the two ways the chain stops, the
corrected equation (21) in the middle range (first argument) and Proposition 4.2 at terminal
half-size `k` (second argument). -/
noncomputable def section7TerminalTailFactor (k d : ℕ) : ℝ :=
  min ((1 / (2 : ℝ) ^ (20 * d)) / 4)
    (1 / (Nat.factorial (2 * k) : ℝ))

lemma section7_choose_two_vertices (n : ℕ) :
    (2 * n).choose 2 = n * (2 * n - 1) := by
  rw [Nat.choose_two_right]
  have hmul :
      (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by
    ring
  rw [hmul]
  simp

lemma section7StepSurvivalFactor_ge_half
    {d n : ℕ} (hd : 1 ≤ d) (hsize : 80 * d ≤ n) :
    (1 / 2 : ℝ) ≤ section7StepSurvivalFactor d n := by
  have hsecond : 20 * d ≤ 2 * n - 1 := by omega
  have hmul :
      (80 * d) * (20 * d) ≤ n * (2 * n - 1) :=
    Nat.mul_le_mul hsize hsecond
  have hdouble :
      2 * (2 * (20 * d) * (20 * d)) ≤ (2 * n).choose 2 := by
    rw [section7_choose_two_vertices]
    calc
      2 * (2 * (20 * d) * (20 * d)) =
          (80 * d) * (20 * d) := by ring
      _ ≤ n * (2 * n - 1) := hmul
  have hdenpos : 0 < (2 * n).choose 2 :=
    Nat.choose_pos (by omega)
  have hdoubleR :
      (2 : ℝ) * ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) ≤
        (((2 * n).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hdouble
  have hdenposR :
      (0 : ℝ) < (((2 * n).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hdenpos
  have hratio :
      ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) /
          (((2 * n).choose 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hdenposR]
    nlinarith
  unfold section7StepSurvivalFactor
  linarith

lemma section7StepSurvivalFactor_le_one
    {d n : ℕ} (hd : 1 ≤ d) (hsize : 80 * d ≤ n) :
    section7StepSurvivalFactor d n ≤ 1 := by
  have hdenpos : 0 < (2 * n).choose 2 :=
    Nat.choose_pos (by omega)
  have hdenposR :
      (0 : ℝ) < (((2 * n).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hdenpos
  unfold section7StepSurvivalFactor
  have hratio :
      0 ≤ ((2 * (20 * d) * (20 * d) : ℕ) : ℝ) /
        (((2 * n).choose 2 : ℕ) : ℝ) := by
    positivity
  linarith

lemma section7PathSurvivalFactor_pos
    {k d t : ℕ} (hd : 1 ≤ d) (hsize : 80 * d ≤ k) :
    0 < section7PathSurvivalFactor k d t := by
  induction t with
  | zero => simp [section7PathSurvivalFactor]
  | succ t iht =>
      rw [section7PathSurvivalFactor]
      exact mul_pos
        (lt_of_lt_of_le (by norm_num)
          (section7StepSurvivalFactor_ge_half hd (by omega)))
        iht

lemma section7PathSurvivalFactor_le_one
    {k d t : ℕ} (hd : 1 ≤ d) (hsize : 80 * d ≤ k) :
    section7PathSurvivalFactor k d t ≤ 1 := by
  induction t with
  | zero => simp [section7PathSurvivalFactor]
  | succ t iht =>
      rw [section7PathSurvivalFactor]
      exact (mul_le_of_le_one_left (section7PathSurvivalFactor_pos hd hsize).le
        (section7StepSurvivalFactor_le_one hd (by omega))).trans iht

lemma section7TerminalTailFactor_nonneg (k d : ℕ) :
    0 ≤ section7TerminalTailFactor k d := by
  unfold section7TerminalTailFactor
  positivity

lemma section7TerminalTailFactor_le_middle (k d : ℕ) :
    section7TerminalTailFactor k d ≤
      (1 / (2 : ℝ) ^ (20 * d)) / 4 := by
  exact min_le_left _ _

lemma section7TerminalTailFactor_le_terminal (k d : ℕ) :
    section7TerminalTailFactor k d ≤
      1 / (Nat.factorial (2 * k) : ℝ) := by
  exact min_le_right _ _

/-- Equations (20)–(26), corrected. There is `C ≥ 256` such that for `d ≥ 1`, `80d ≤ k`,
`(d + 1)^C ≤ k` and `f` on `{0,1}^n₁ × Slice (2 (k + t)) (k + t)` at distance more than
`2^(-(4d+8))` from degree `d`, a uniform perfect matching `M` has restriction distance at least
`2^(-20d) / 4` with probability at least
`section7TerminalTailFactor k d * section7PathSurvivalFactor k d t`. The proof is by induction on
`t`: a far child recurses, the first middle child uses the corrected equation (21), and at `t = 0`
equation (25) (via Proposition 4.2) applies. -/
theorem section7PrefixChain_completionProbability_ge :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ (k t n₁ d : ℕ) (G : Type u) [AddCommGroup G],
        1 ≤ d →
        80 * d ≤ k →
        (d + 1) ^ C ≤ k →
        ∀ f : BooleanCube n₁ → Slice (2 * (k + t)) (k + t) → G,
          1 / (2 : ℝ) ^ (4 * d + 8) <
              (mixedFunctionDistance (d := d) f : ℝ) →
          section7TerminalTailFactor k d *
              section7PathSurvivalFactor k d t ≤
            Probability.eventProb (fun M : PerfectMatching (k + t) =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨C, hC, hsmall⟩ :=
    equation21_corrected_smallDistanceCompletionTail.{u}
  refine ⟨C, hC, ?_⟩
  intro k t n₁ d G instG hd hlarge hsize f hhigh
  induction t generalizing n₁ with
  | zero =>
      have hk : 2 ≤ k := by omega
      have hdk : d + 1 ≤ k := by omega
      have hepsilonHigh :
          1 / (2 : ℝ) ^ (20 * d) <
            1 / (2 : ℝ) ^ (4 * d + 8) := by
        apply one_div_lt_one_div_of_lt
        · positivity
        · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      have hglobalR :
          1 / (2 : ℝ) ^ (20 * d) <
            (mixedFunctionDistance (d := d) f : ℝ) :=
        hepsilonHigh.trans hhigh
      have hglobalQ :
          (1 / 2 : ℚ) ^ (20 * d) <
            mixedFunctionDistance (d := d) f := by
        apply (Rat.cast_lt (K := ℝ)).mp
        norm_num [div_pow]
        simpa [one_div] using hglobalR
      have hcutoffQ :
          (1 / 2 : ℚ) ^ (20 * d) <
            (1 / 2 : ℚ) ^ (d + 3) := by
        rw [div_pow, div_pow]
        norm_num only [one_pow]
        apply one_div_lt_one_div_of_lt
        · positivity
        · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      have hterminal := equation25_terminalCompletionProbability_ge
        hk hd hdk f ((1 / 2 : ℚ) ^ (20 * d)) hglobalQ hcutoffQ
      have hevent :
          Probability.eventProb (fun M : PerfectMatching k =>
              (((1 / 2 : ℚ) ^ (20 * d) : ℚ) : ℝ) <
                (matchingRestrictionDistance (d := d) M f : ℝ)) ≤
            Probability.eventProb (fun M : PerfectMatching k =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) := by
        apply Probability.eventProb_mono
        intro M hM
        have hepsilonCast :
            (((1 / 2 : ℚ) ^ (20 * d) : ℚ) : ℝ) =
              1 / (2 : ℝ) ^ (20 * d) := by
          norm_num [div_pow]
        rw [hepsilonCast] at hM
        have hquarter :
          (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
            1 / (2 : ℝ) ^ (20 * d) := by
          have hnonneg :
              0 ≤ 1 / (2 : ℝ) ^ (20 * d) := by
            positivity
          nlinarith
        exact hquarter.trans hM.le
      rw [section7PathSurvivalFactor, mul_one]
      exact (section7TerminalTailFactor_le_terminal k d).trans
        (hterminal.trans hevent)
  | succ t iht =>
      have hn : 2 ≤ k + (t + 1) := by omega
      let g (e : Section7EdgeSample (k + (t + 1))) :
          BooleanCube (n₁ + 1) → Slice (2 * (k + t)) (k + t) → G := by
        simpa only [show k + (t + 1) - 1 = k + t by omega] using
          section7RelabelledEdgeRestriction hn (fun z => f z.1 z.2)
            e.1.2 e.1.1 (ne_of_lt (section7EdgeSample_order e))
      have hdistance (e : Section7EdgeSample (k + (t + 1))) :
          lemma61EdgeDegreeDistance (d := d) (by omega)
              (fun z => f z.1 z.2) e.1.2 e.1.1
                (ne_of_lt (section7EdgeSample_order e)) =
            (mixedFunctionDistance (d := d) (g e) : ℝ) := by
        simpa [g] using
          section7_lemma61EdgeDegreeDistance_eq_mixedFunctionDistance
            hn (fun z => f z.1 z.2) e.1.2 e.1.1
              (ne_of_lt (section7EdgeSample_order e))
      have hstep :
          section7StepSurvivalFactor d (k + (t + 1)) ≤
            Probability.eventProb (fun e : Section7EdgeSample (k + (t + 1)) =>
              1 / (2 : ℝ) ^ (20 * d) <
                (mixedFunctionDistance (d := d) (g e) : ℝ)) := by
        have h := equation20_badEdgeProbability_ge_paperParameters
          hd (by omega : 80 * d ≤ k + (t + 1)) f hhigh
        simpa only [section7StepSurvivalFactor, hdistance] using h
      have hscaleNonneg :
          0 ≤ section7TerminalTailFactor k d *
            section7PathSurvivalFactor k d t :=
        mul_nonneg (section7TerminalTailFactor_nonneg k d)
          (section7PathSurvivalFactor_pos hd hlarge).le
      have hmul :
          section7StepSurvivalFactor d (k + (t + 1)) *
              (section7TerminalTailFactor k d *
                section7PathSurvivalFactor k d t) ≤
            (section7TerminalTailFactor k d *
                section7PathSurvivalFactor k d t) *
              Probability.eventProb (fun e : Section7EdgeSample (k + (t + 1)) =>
                1 / (2 : ℝ) ^ (20 * d) <
                  (mixedFunctionDistance (d := d) (g e) : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hstep hscaleNonneg
        nlinarith
      have havg :
          (section7TerminalTailFactor k d *
              section7PathSurvivalFactor k d t) *
              Probability.eventProb (fun e : Section7EdgeSample (k + (t + 1)) =>
                1 / (2 : ℝ) ^ (20 * d) <
                  (mixedFunctionDistance (d := d) (g e) : ℝ)) =
            Probability.avg (fun e : Section7EdgeSample (k + (t + 1)) =>
              if 1 / (2 : ℝ) ^ (20 * d) <
                  (mixedFunctionDistance (d := d) (g e) : ℝ) then
                section7TerminalTailFactor k d *
                  section7PathSurvivalFactor k d t
              else 0) := by
        unfold Probability.eventProb
        rw [← Probability.avg_mul_left]
        apply congrArg Probability.avg
        funext e
        by_cases hgood : 1 / (2 : ℝ) ^ (20 * d) <
            (mixedFunctionDistance (d := d) (g e) : ℝ) <;>
          simp
      have hfiber (e : Section7EdgeSample (k + (t + 1))) :
          (if 1 / (2 : ℝ) ^ (20 * d) <
              (mixedFunctionDistance (d := d) (g e) : ℝ) then
            section7TerminalTailFactor k d *
              section7PathSurvivalFactor k d t
          else 0) ≤
            Probability.eventProb (fun R : PerfectMatching (k + t) =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) R (g e) : ℝ)) := by
        by_cases hgood : 1 / (2 : ℝ) ^ (20 * d) <
            (mixedFunctionDistance (d := d) (g e) : ℝ)
        · simp only [hgood, ite_true]
          by_cases hchildHigh : 1 / (2 : ℝ) ^ (4 * d + 8) <
              (mixedFunctionDistance (d := d) (g e) : ℝ)
          · exact iht (n₁ := n₁ + 1) (g e) hchildHigh
          · have hscaleLe :
                section7TerminalTailFactor k d *
                    section7PathSurvivalFactor k d t ≤
                  section7TerminalTailFactor k d :=
              mul_le_of_le_one_right
                (section7TerminalTailFactor_nonneg k d)
                (section7PathSurvivalFactor_le_one hd hlarge)
            have hmiddle := hsmall (n₁ + 1) (k + t) d G hd
              (1 / (2 : ℝ) ^ (20 * d)) (g e) (by positivity)
              hgood.le (le_of_not_gt hchildHigh) (by omega)
            exact hscaleLe.trans
              ((section7TerminalTailFactor_le_middle k d).trans hmiddle)
        · simp only [hgood, ite_false]
          exact Probability.eventProb_nonneg _
      have hdecomp :
          Probability.eventProb (fun M : PerfectMatching (k + (t + 1)) =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) =
            Probability.avg (fun e : Section7EdgeSample (k + (t + 1)) =>
              Probability.eventProb (fun R : PerfectMatching (k + t) =>
                (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                  (matchingRestrictionDistance (d := d) R (g e) : ℝ))) := by
        simpa [g] using
          section7MatchingDistance_eventProb_decompose (d := d) hn
            (fun z => f z.1 z.2)
            (fun q => (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤ (q : ℝ))
      rw [section7PathSurvivalFactor]
      calc
        section7TerminalTailFactor k d *
              (section7StepSurvivalFactor d (k + t + 1) *
                section7PathSurvivalFactor k d t) =
            section7StepSurvivalFactor d (k + (t + 1)) *
              (section7TerminalTailFactor k d *
                section7PathSurvivalFactor k d t) := by
          ring_nf
        _ ≤ (section7TerminalTailFactor k d *
                section7PathSurvivalFactor k d t) *
              Probability.eventProb (fun e : Section7EdgeSample (k + (t + 1)) =>
                1 / (2 : ℝ) ^ (20 * d) <
                  (mixedFunctionDistance (d := d) (g e) : ℝ)) := hmul
        _ = Probability.avg (fun e : Section7EdgeSample (k + (t + 1)) =>
              if 1 / (2 : ℝ) ^ (20 * d) <
                  (mixedFunctionDistance (d := d) (g e) : ℝ) then
                section7TerminalTailFactor k d *
                  section7PathSurvivalFactor k d t
              else 0) := havg
        _ ≤ Probability.avg (fun e : Section7EdgeSample (k + (t + 1)) =>
              Probability.eventProb (fun R : PerfectMatching (k + t) =>
                (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                  (matchingRestrictionDistance (d := d) R (g e) : ℝ))) :=
          Probability.avg_le_avg hfiber
        _ = Probability.eventProb (fun M : PerfectMatching (k + (t + 1)) =>
              (1 / (2 : ℝ) ^ (20 * d)) / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) :=
          hdecomp.symm

end

end Slice.LowDegreeTest
