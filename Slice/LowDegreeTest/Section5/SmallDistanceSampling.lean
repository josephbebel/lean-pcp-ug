import Slice.LowDegreeTest.Section5.SmallDistance
import Slice.LowDegreeTest.Section4.Proposition42
import Probability.Events.Bounds

/-!
# Lemma 5.2: the small distance lemma

Lemma 5.2 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean
Slices* (ECCC TR26-152): there is `C ≥ 256` such that for `d ≥ 1`, `n₀ ≥ (d + 1)^C` and `f` on
`{0,1}^n₁ × Slice (2 n₀) n₀` with `δ_d(f) ≤ 2^(-(4d+8))`, the average over perfect matchings `M`
of `δ_d(f^(M))` is at least `δ_d(f) / 2` (`lemma52_small_distance`). The proof follows the
paper: equation (5) rewrites the two-sample moment as the average of the squared restriction
disagreement, Lemma 5.1 bounds it from above, and the resulting contradiction gives (4), that
few matchings are bad; on the good matchings Lemma 2.13 identifies the restriction distance
with the restriction disagreement.
-/

namespace Slice.LowDegreeTest

open Gaussian
open scoped BigOperators

noncomputable section

/-- Equation (5) of Lemma 5.2, the Fubini step: for the disagreement function of `f` and `p`,
`matchingSamplingMoment` equals the average over matchings `M` of the squared restriction
disagreement along `M`. -/
theorem matchingSamplingMoment_eq_restrictionDisagreement_sq
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    matchingSamplingMoment
      (fun S : Slice (2 * n₀) n₀ =>
        Probability.eventProb (fun x : BooleanCube n₁ =>
          f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))) =
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) := by
  classical
  have hPMnonempty : Nonempty (PerfectMatching n₀) := perfectMatching_nonempty n₀
  have hCubeNonempty : Nonempty (BooleanCube n₀) := ⟨fun _ => false⟩
  have hProductNonempty :
      Nonempty (PerfectMatching n₀ × BooleanCube n₀) := by
    rcases hPMnonempty with ⟨M⟩
    rcases hCubeNonempty with ⟨b⟩
    exact ⟨(M, b)⟩
  let g : Slice (2 * n₀) n₀ → ℝ := fun S =>
    Probability.eventProb (fun x : BooleanCube n₁ =>
      f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))
  have hfixed (M : PerfectMatching n₀) :
      matchingRestrictionDisagreement M f p =
        Probability.avg (fun b : BooleanCube n₀ => g (matchingCompletion M b)) := by
    unfold matchingRestrictionDisagreement
    rw [Probability.eventProb_prod_eq_avg_left]
    apply Probability.avg_eq_of_const
    intro b
    simp [g, eval_matchingMixedSubstitutePolynomial]
  let e : PerfectMatching n₀ × (BooleanCube n₀ × BooleanCube n₀) ≃
      (PerfectMatching n₀ × BooleanCube n₀) × BooleanCube n₀ :=
    (Equiv.prodAssoc (PerfectMatching n₀) (BooleanCube n₀) (BooleanCube n₀)).symm
  have hreindex :
      matchingSamplingMoment g =
        Probability.avg (fun q : (PerfectMatching n₀ × BooleanCube n₀) × BooleanCube n₀ =>
          g (matchingCompletion q.1.1 q.1.2) *
            g (matchingCompletion q.1.1 q.2)) := by
    simpa [matchingSamplingMoment, e] using
      (Probability.avg_equiv e (fun q : (PerfectMatching n₀ × BooleanCube n₀) × BooleanCube n₀ =>
        g (matchingCompletion q.1.1 q.1.2) *
          g (matchingCompletion q.1.1 q.2)))
  calc
    matchingSamplingMoment g =
        Probability.avg (fun q : (PerfectMatching n₀ × BooleanCube n₀) × BooleanCube n₀ =>
          g (matchingCompletion q.1.1 q.1.2) *
            g (matchingCompletion q.1.1 q.2)) := hreindex
    _ = Probability.avg (fun mb : PerfectMatching n₀ × BooleanCube n₀ =>
          Probability.avg (fun c : BooleanCube n₀ =>
            g (matchingCompletion mb.1 mb.2) * g (matchingCompletion mb.1 c))) :=
      @Probability.avg_prod_eq_avg_avg
        (PerfectMatching n₀ × BooleanCube n₀) (BooleanCube n₀)
        inferInstance inferInstance hProductNonempty hCubeNonempty
        (fun (mb : PerfectMatching n₀ × BooleanCube n₀) (c : BooleanCube n₀) =>
          g (matchingCompletion mb.1 mb.2) * g (matchingCompletion mb.1 c))
    _ = Probability.avg (fun M : PerfectMatching n₀ =>
          Probability.avg (fun b : BooleanCube n₀ =>
            Probability.avg (fun c : BooleanCube n₀ =>
              g (matchingCompletion M b) * g (matchingCompletion M c)))) := by
      exact @Probability.avg_prod_eq_avg_avg
        (PerfectMatching n₀) (BooleanCube n₀)
        inferInstance inferInstance hPMnonempty hCubeNonempty
        (fun (M : PerfectMatching n₀) (b : BooleanCube n₀) =>
          Probability.avg (fun c : BooleanCube n₀ =>
            g (matchingCompletion M b) * g (matchingCompletion M c)))
    _ = Probability.avg (fun M : PerfectMatching n₀ =>
          (matchingRestrictionDisagreement M f p) ^ 2) := by
      apply Probability.avg_eq_of_const
      intro M
      calc
        Probability.avg (fun b : BooleanCube n₀ =>
            Probability.avg (fun c : BooleanCube n₀ =>
              g (matchingCompletion M b) * g (matchingCompletion M c))) =
            Probability.avg (fun b : BooleanCube n₀ =>
              g (matchingCompletion M b) *
                Probability.avg (fun c : BooleanCube n₀ => g (matchingCompletion M c))) := by
          apply Probability.avg_eq_of_const
          intro b
          rw [Probability.avg_mul_left]
        _ = Probability.avg (fun b : BooleanCube n₀ =>
            g (matchingCompletion M b) * matchingRestrictionDisagreement M f p) := by
          apply Probability.avg_eq_of_const
          intro b
          rw [hfixed M]
        _ = matchingRestrictionDisagreement M f p *
            Probability.avg (fun b : BooleanCube n₀ => g (matchingCompletion M b)) := by
          calc
            Probability.avg (fun b : BooleanCube n₀ =>
                g (matchingCompletion M b) * matchingRestrictionDisagreement M f p) =
                Probability.avg (fun b : BooleanCube n₀ =>
                  matchingRestrictionDisagreement M f p *
                    g (matchingCompletion M b)) := by
              apply Probability.avg_eq_of_const
              intro b
              ring
            _ = matchingRestrictionDisagreement M f p *
                Probability.avg (fun b : BooleanCube n₀ => g (matchingCompletion M b)) :=
              Probability.avg_mul_left _ _
        _ = (matchingRestrictionDisagreement M f p) ^ 2 := by
          rw [hfixed M]
          ring

/-- The upper bound from Lemma 5.1: for `n₀ ≥ 2^256` and positive disagreement
`δ = sourceDisagreement f p`, there is `α > 0` with
`avg_M (disagreement along M)² ≤ δ^(2 - 2 / n₀^α) + δ · 2^(-n₀^α)`. -/
theorem lemma52_matchingSquare_upper_bound
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (hn₀ : 2 ^ 256 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hδ : 0 < sourceDisagreement f p) :
    ∃ α : ℝ, 0 < α ∧
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) ≤
        Real.rpow (sourceDisagreement f p)
            (2 - 2 / Real.rpow (n₀ : ℝ) α) +
          sourceDisagreement f p *
            Real.rpow 2 (-Real.rpow (n₀ : ℝ) α) := by
  let g : Slice (2 * n₀) n₀ → ℝ := fun S =>
    Probability.eventProb (fun x : BooleanCube n₁ =>
      f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))
  have hg : ∀ z : Slice (2 * n₀) n₀, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    exact ⟨Probability.eventProb_nonneg _, Probability.eventProb_le_one _⟩
  have havg : Probability.avg g = sourceDisagreement f p := by
    unfold sourceDisagreement
    rw [Probability.eventProb_prod_eq_avg_left]
  obtain ⟨α, hα, hbound⟩ := lemma51_matching_sampling
  refine ⟨α, hα, ?_⟩
  rw [← matchingSamplingMoment_eq_restrictionDisagreement_sq f p]
  simpa [g] using
    hbound n₀ hn₀ (sourceDisagreement f p) hδ g hg havg

/-- The lower bound (5) in the proof of Lemma 5.2: if more than a `δ / 2` fraction of matchings
have restriction disagreement above `2^(-(d+1))`, with `δ > 0`, then the average squared
restriction disagreement exceeds `δ / 2^(2d+3)`. -/
theorem lemma52_matchingMoment_lower_bound
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (δ : ℝ)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hδ : 0 < δ)
    (hbad :
      δ / 2 <
        Probability.eventProb (fun M : PerfectMatching n₀ =>
          (1 / (2 : ℝ) ^ (d + 1)) <
            matchingRestrictionDisagreement M f p)) :
    δ / (2 : ℝ) ^ (2 * d + 3) <
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) := by
  let t : ℝ := 1 / (2 : ℝ) ^ (d + 1)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hnonneg : ∀ M : PerfectMatching n₀,
      0 ≤ matchingRestrictionDisagreement M f p := by
    intro M
    exact Probability.eventProb_nonneg _
  have hpoint : ∀ M : PerfectMatching n₀,
      (if t < matchingRestrictionDisagreement M f p then t ^ 2 else 0) ≤
        (matchingRestrictionDisagreement M f p) ^ 2 := by
    intro M
    by_cases hM : t < matchingRestrictionDisagreement M f p
    · rw [ite_eq_left hM]
      have hMnonneg := hnonneg M
      nlinarith [sq_nonneg (matchingRestrictionDisagreement M f p - t)]
    · rw [ite_eq_right hM]
      exact sq_nonneg _
  have hindicator :
      Probability.avg (fun M : PerfectMatching n₀ =>
        if t < matchingRestrictionDisagreement M f p then (1 : ℝ) else 0) =
        Probability.eventProb (fun M : PerfectMatching n₀ =>
          t < matchingRestrictionDisagreement M f p) := by
    rfl
  have hmoment :
      t ^ 2 * Probability.eventProb (fun M : PerfectMatching n₀ =>
          t < matchingRestrictionDisagreement M f p) ≤
        Probability.avg (fun M : PerfectMatching n₀ =>
          (matchingRestrictionDisagreement M f p) ^ 2) := by
    calc
      t ^ 2 * Probability.eventProb (fun M : PerfectMatching n₀ =>
          t < matchingRestrictionDisagreement M f p) =
          Probability.avg (fun M : PerfectMatching n₀ =>
            if t < matchingRestrictionDisagreement M f p then t ^ 2 else 0) := by
        rw [← hindicator]
        calc
          t ^ 2 * Probability.avg (fun M : PerfectMatching n₀ =>
                if t < matchingRestrictionDisagreement M f p then (1 : ℝ) else 0) =
              Probability.avg (fun M : PerfectMatching n₀ =>
                t ^ 2 * (if t < matchingRestrictionDisagreement M f p then
                  (1 : ℝ) else 0)) := (Probability.avg_mul_left _ _).symm
          _ = Probability.avg (fun M : PerfectMatching n₀ =>
              if t < matchingRestrictionDisagreement M f p then t ^ 2 else 0) := by
            apply Probability.avg_eq_of_const
            intro M
            split <;> ring
      _ ≤ Probability.avg (fun M : PerfectMatching n₀ =>
          (matchingRestrictionDisagreement M f p) ^ 2) :=
        Probability.avg_le_avg hpoint
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hstrict :
      (δ / 2) * t ^ 2 <
        t ^ 2 * Probability.eventProb (fun M : PerfectMatching n₀ =>
          t < matchingRestrictionDisagreement M f p) := by
    nlinarith
  have hcombined :
      (δ / 2) * t ^ 2 <
        Probability.avg (fun M : PerfectMatching n₀ =>
          (matchingRestrictionDisagreement M f p) ^ 2) :=
    lt_of_lt_of_le (by simpa [mul_comm] using hstrict) hmoment
  calc
    δ / (2 : ℝ) ^ (2 * d + 3) = (δ / 2) * t ^ 2 := by
      dsimp [t]
      field_simp
      ring
    _ < Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) := hcombined

/-- Lemma 2.13 on a matching restriction: if a degree-`d` polynomial `p` on the matching cube
satisfies `2 · |error set of p| ≤ 2^(n₁ + n₀ - d)`, then the least error count over degree-`d`
polynomials along `M` (`matchingRestrictionErrorCard`) equals the error count of `p`. -/
theorem matchingRestrictionErrorCard_eq_of_small_error
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d)
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (hsmall :
      2 * (matchingErrorSet M f p).card ≤ 2 ^ (n₁ + n₀ - d)) :
    matchingRestrictionErrorCard (d := d) M f =
      (matchingErrorSet M f p).card := by
  apply Nat.le_antisymm
  · exact matchingRestrictionErrorCard_min M f hp
  · by_contra hnot
    have hlt :
        matchingRestrictionErrorCard (d := d) M f <
          (matchingErrorSet M f p).card :=
      Nat.lt_of_not_ge hnot
    obtain ⟨q, hq, hqcard⟩ :=
      matchingRestrictionErrorCard_spec (d := d) M f
    have hqcardlt :
        (matchingErrorSet M f q).card <
          (matchingErrorSet M f p).card := by
      rw [hqcard]
      exact hlt
    have hdis_le := card_matchingCubeDisagreement_le_error_sum M f p q
    have hdis_lt :
        (cubeDisagreement (flattenGroupPolynomial p)
          (flattenGroupPolynomial q)).card <
          2 ^ (n₁ + n₀ - d) := by
      calc
        (cubeDisagreement (flattenGroupPolynomial p)
            (flattenGroupPolynomial q)).card ≤
            (matchingErrorSet M f p).card +
              (matchingErrorSet M f q).card := hdis_le
        _ < (matchingErrorSet M f p).card +
            (matchingErrorSet M f p).card := by
          exact Nat.add_lt_add_left hqcardlt _
        _ ≤ 2 * (matchingErrorSet M f p).card := by omega
        _ ≤ 2 ^ (n₁ + n₀ - d) := hsmall
    have hpflat :
        (flattenGroupPolynomial p).HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (finSumFinEquiv (m := n₁) (n := n₀)) p d hp
    have hqflat :
        (flattenGroupPolynomial q).HasDegreeAtMost d :=
      hasDegreeAtMost_groupPolynomialMap
        (finSumFinEquiv (m := n₁) (n := n₀)) q d hq
    have heq := cube_eq_of_disagreement_card_lt hd
      (flattenGroupPolynomial p) (flattenGroupPolynomial q)
      hpflat hqflat hdis_lt
    have heq_match :
        ∀ x : BooleanCube n₁, ∀ b : BooleanCube n₀,
          GroupPolynomial.eval p matchingCoordinate (x, b) =
            GroupPolynomial.eval q matchingCoordinate (x, b) := by
      intro x b
      have heq' := heq (flattenBooleanCube x b)
      rw [eval_flattenGroupPolynomial, eval_flattenGroupPolynomial] at heq'
      exact heq'
    have hseteq :
        matchingErrorSet M f p = matchingErrorSet M f q := by
      ext y
      rw [mem_matchingErrorSet, mem_matchingErrorSet]
      rw [heq_match y.1 y.2]
    have hcardeq :
        (matchingErrorSet M f p).card =
          (matchingErrorSet M f q).card := by
      rw [hseteq]
    omega

/-- If a degree-`d` source polynomial `p` has restriction disagreement at most `2^(-(d+1))` along
`M`, then the distance of the restriction `f^(M)` to degree `d` equals that disagreement. -/
theorem matchingRestrictionDistance_eq_disagreement_of_small_error
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (hdis :
      matchingRestrictionDisagreement M f p ≤
        1 / (2 : ℝ) ^ (d + 1)) :
    (matchingRestrictionDistance (d := d) M f : ℝ) =
      matchingRestrictionDisagreement M f p := by
  let q : GroupPolynomial (MatchingVariable n₁ n₀) G :=
    matchingMixedSubstitutePolynomial M p
  have hq : q.HasDegreeAtMost d := by
    exact hasDegreeAtMost_matchingMixedSubstitutePolynomial M p hp
  have hfrac :
      matchingRestrictionDisagreement M f p =
        ((matchingErrorSet M f q).card : ℝ) /
          (2 : ℝ) ^ (n₁ + n₀) := by
    calc
      matchingRestrictionDisagreement M f p =
          Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
            y ∈ matchingErrorSet M f q) := by
        unfold matchingRestrictionDisagreement
        apply congrArg (fun E : (BooleanCube n₁ × BooleanCube n₀) → Prop =>
          Probability.eventProb E)
        funext y
        apply propext
        simp only [mem_matchingErrorSet, q]
        constructor
        · intro h hEq
          exact h hEq.symm
        · intro h hEq
          exact h hEq.symm
      _ = ((matchingErrorSet M f q).card : ℝ) /
          (Fintype.card (BooleanCube n₁ × BooleanCube n₀) : ℝ) :=
        matchingError_eventProb_eq_card_div M f q
      _ = ((matchingErrorSet M f q).card : ℝ) /
          (2 : ℝ) ^ (n₁ + n₀) := by
        rw [card_booleanCube_product]
        norm_num [Nat.cast_pow]
  have hcardR :
      ((matchingErrorSet M f q).card : ℝ) /
          (2 : ℝ) ^ (n₁ + n₀) ≤
        1 / (2 : ℝ) ^ (d + 1) := by
    rw [← hfrac]
    exact hdis
  have hcardR' :
      (2 : ℝ) * (matchingErrorSet M f q).card ≤
        (2 : ℝ) ^ (n₁ + n₀ - d) := by
    have hden : 0 < (2 : ℝ) ^ (n₁ + n₀) := by positivity
    have hmul := (div_le_iff₀ hden).mp hcardR
    have hpow :
        (1 / (2 : ℝ) ^ (d + 1)) * (2 : ℝ) ^ (n₁ + n₀) * 2 =
          (2 : ℝ) ^ (n₁ + n₀ - d) := by
      rw [show n₁ + n₀ = (n₁ + n₀ - d) + d by omega, pow_add]
      field_simp
      rw [show n₁ + n₀ - d + d - d = n₁ + n₀ - d by omega]
      ring
    calc
      (2 : ℝ) * (matchingErrorSet M f q).card ≤
          (2 : ℝ) * ((1 / (2 : ℝ) ^ (d + 1)) *
            (2 : ℝ) ^ (n₁ + n₀)) := by
        gcongr
      _ = (1 / (2 : ℝ) ^ (d + 1)) *
            (2 : ℝ) ^ (n₁ + n₀) * 2 := by ring
      _ = (2 : ℝ) ^ (n₁ + n₀ - d) := hpow
  have hsmall :
      2 * (matchingErrorSet M f q).card ≤
        2 ^ (n₁ + n₀ - d) := by
    exact_mod_cast hcardR'
  have hcardeq := matchingRestrictionErrorCard_eq_of_small_error
    hd M f q hq hsmall
  unfold matchingRestrictionDistance
  rw [hcardeq]
  norm_num [Nat.cast_pow]
  exact hfrac.symm

/-- The numerical inequality that contradicts (5): for `0 < δ ≤ 2^(-(4d+8))`, `N > 4` and
`N ≥ 2d + 4`, `δ^(2 - 2/N) + δ · 2^(-N) < δ / 2^(2d+3)`. It is applied with `N = n₀^α`. -/
theorem lemma52_matchingSampling_endpoint
    {d : ℕ} {δ N : ℝ}
    (hδ : 0 < δ)
    (hδsmall : δ ≤ 1 / (2 : ℝ) ^ (4 * d + 8))
    (hN : 4 < N)
    (hNtail : (2 * d + 4 : ℕ) ≤ N) :
    Real.rpow δ (2 - 2 / N) + δ * Real.rpow 2 (-N) <
      δ / (2 : ℝ) ^ (2 * d + 3) := by
  have hpow2 :
      (2 : ℝ) ^ (4 * d + 8) =
        ((2 : ℝ) ^ (2 * d + 4)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (4 * d + 8) := by
    rw [show 4 * d + 8 = 1 + (4 * d + 7) by omega, pow_add]
    norm_num
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * d + 7) :=
      one_le_pow₀ (by norm_num)
    nlinarith
  have hfrac_lt_one : 1 / (2 : ℝ) ^ (4 * d + 8) < 1 := by
    apply (div_lt_iff₀
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 * d + 8))).2
    nlinarith
  have hδltone : δ < 1 := lt_of_le_of_lt hδsmall hfrac_lt_one
  have hNpos : 0 < N := lt_trans (by norm_num) hN
  have hfracN : 2 / N < (1 : ℝ) / 2 := by
    apply (div_lt_iff₀ hNpos).2
    nlinarith
  have hexp : (3 : ℝ) / 2 < 2 - 2 / N := by
    linarith
  have hsqrt : Real.sqrt δ ≤ 1 / (2 : ℝ) ^ (2 * d + 4) := by
    apply (Real.sqrt_le_left (by positivity : (0 : ℝ) ≤
      1 / (2 : ℝ) ^ (2 * d + 4))).2
    calc
      δ ≤ 1 / (2 : ℝ) ^ (4 * d + 8) := hδsmall
      _ = (1 / (2 : ℝ) ^ (2 * d + 4)) ^ 2 := by
        rw [div_pow, hpow2]
        norm_num
  have hfirst :
      Real.rpow δ (2 - 2 / N) <
        δ / (2 : ℝ) ^ (2 * d + 4) := by
    have hpow :
        Real.rpow δ (3 / 2 : ℝ) ≤ δ / (2 : ℝ) ^ (2 * d + 4) := by
      have hsplit :
          Real.rpow δ (3 / 2 : ℝ) = δ * Real.sqrt δ := by
        have hsqrt_eq : Real.rpow δ (1 / 2) = Real.sqrt δ := by
          symm
          exact Real.sqrt_eq_rpow δ
        calc
          Real.rpow δ (3 / 2 : ℝ) =
              Real.rpow δ (1 + 1 / 2) := by norm_num
          _ = Real.rpow δ 1 * Real.rpow δ (1 / 2) :=
            Real.rpow_add hδ 1 (1 / 2)
          _ = δ * Real.sqrt δ := by
            rw [show Real.rpow δ 1 = δ by simp,
              hsqrt_eq]
      rw [hsplit]
      calc
        δ * Real.sqrt δ ≤ δ * (1 / (2 : ℝ) ^ (2 * d + 4)) :=
          mul_le_mul_of_nonneg_left hsqrt hδ.le
        _ = δ / (2 : ℝ) ^ (2 * d + 4) := by ring
    exact lt_of_lt_of_le
      (Real.rpow_lt_rpow_of_exponent_gt hδ hδltone hexp) hpow
  have htail :
      Real.rpow 2 (-N) ≤ 1 / (2 : ℝ) ^ (2 * d + 4) := by
    have hNK : ((2 * d + 4 : ℕ) : ℝ) ≤ N := hNtail
    have hexp' : -N ≤ -((2 * d + 4 : ℕ) : ℝ) := by
      linarith
    have h := Real.rpow_le_rpow_of_exponent_le
      (x := (2 : ℝ)) (y := -N)
      (z := -((2 * d + 4 : ℕ) : ℝ)) (by norm_num) hexp'
    have h' : Real.rpow 2 (-N) ≤
        (Real.rpow 2 ((2 * d + 4 : ℕ) : ℝ))⁻¹ := by
      calc
        Real.rpow 2 (-N) ≤
            Real.rpow 2 (-((2 * d + 4 : ℕ) : ℝ)) := h
        _ = (Real.rpow 2 ((2 * d + 4 : ℕ) : ℝ))⁻¹ :=
          Real.rpow_neg (x := (2 : ℝ)) (by norm_num) _
    have hnatpow :
        Real.rpow (2 : ℝ) ((2 * d + 4 : ℕ) : ℝ) =
          (2 : ℝ) ^ (2 * d + 4) := by
      exact Real.rpow_natCast 2 (2 * d + 4)
    calc
      Real.rpow 2 (-N) ≤
          (Real.rpow 2 ((2 * d + 4 : ℕ) : ℝ))⁻¹ := h'
      _ = 1 / (2 : ℝ) ^ (2 * d + 4) := by
        rw [hnatpow]
        simp [div_eq_mul_inv]
  have hsum :
      δ / (2 : ℝ) ^ (2 * d + 4) + δ / (2 : ℝ) ^ (2 * d + 4) =
        δ / (2 : ℝ) ^ (2 * d + 3) := by
    have hpow : (2 : ℝ) ^ (2 * d + 4) =
        2 * (2 : ℝ) ^ (2 * d + 3) := by
      rw [show 2 * d + 4 = (2 * d + 3) + 1 by omega, pow_add]
      ring
    rw [hpow]
    field_simp
    ring
  have htail_mul :
      δ * Real.rpow 2 (-N) ≤ δ / (2 : ℝ) ^ (2 * d + 4) := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left htail hδ.le
  calc
    Real.rpow δ (2 - 2 / N) + δ * Real.rpow 2 (-N) <
        δ / (2 : ℝ) ^ (2 * d + 4) + δ / (2 : ℝ) ^ (2 * d + 4) := by
      exact add_lt_add_of_lt_of_le hfirst htail_mul
    _ = δ / (2 : ℝ) ^ (2 * d + 3) := hsum

/-- For every exponent `α > 0` there is `C ≥ 256` such that `n₀ ≥ (d + 1)^C` with `d ≥ 1` implies
`n₀ ≥ 2^256`, `n₀ ≥ d + 1`, `n₀^α > 4` and `n₀^α ≥ 2d + 4`. -/
theorem lemma52_sampling_scale_for_exponent
    (α : ℝ) (hα : 0 < α) :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ d n₀ : ℕ, 1 ≤ d → (d + 1) ^ C ≤ n₀ →
        2 ^ 256 ≤ n₀ ∧
        d + 1 ≤ n₀ ∧
        4 < Real.rpow (n₀ : ℝ) α ∧
        (2 * d + 4 : ℕ) ≤ Real.rpow (n₀ : ℝ) α := by
  obtain ⟨C₀, hC₀⟩ := exists_nat_ge (3 / α)
  let C : ℕ := max C₀ 256
  refine ⟨C, ?_, ?_⟩
  · exact le_max_right _ _
  · have hC0C : (C₀ : ℝ) ≤ C := by
      exact_mod_cast (le_max_left C₀ 256)
    have hCratio : (3 / α : ℝ) ≤ C := le_trans hC₀ hC0C
    have hCalpha : (3 : ℝ) ≤ (C : ℝ) * α := by
      have hmul := mul_le_mul_of_nonneg_right hCratio hα.le
      have heq : (3 / α : ℝ) * α = 3 := by
        field_simp
      rw [heq] at hmul
      exact hmul
    intro d n₀ hd hsize
    have hbase2 : 2 ≤ d + 1 := by omega
    have hbase1 : 1 ≤ d + 1 := by omega
    have hbase1R : (1 : ℝ) ≤ (d + 1 : ℝ) := by
      exact_mod_cast hbase1
    have hCpos : 0 < C := by
      have : 0 < 256 := by norm_num
      exact lt_of_lt_of_le this (le_max_right _ _)
    have hpowbase : 2 ^ C ≤ (d + 1) ^ C :=
      Nat.pow_le_pow_left hbase2 C
    have hpowexp : 2 ^ 256 ≤ 2 ^ C :=
      Nat.pow_le_pow_right (by norm_num) (by
        exact le_max_right _ _)
    have hnlarge : 2 ^ 256 ≤ n₀ :=
      le_trans hpowexp (le_trans hpowbase hsize)
    have hnd : d + 1 ≤ n₀ :=
      le_trans (Nat.le_pow hCpos) hsize
    have hsizeR : ((d + 1 : ℕ) ^ C : ℝ) ≤ (n₀ : ℝ) := by
      exact_mod_cast hsize
    have hsizeR' : ((d + 1 : ℝ) ^ C) ≤ (n₀ : ℝ) := by
      simpa [Nat.cast_pow] using hsizeR
    have hbasepow :
        Real.rpow ((d + 1 : ℝ) ^ C) α =
          Real.rpow (d + 1 : ℝ) ((C : ℝ) * α) := by
      have hnatpow :
          Real.rpow (d + 1 : ℝ) (C : ℝ) = (d + 1 : ℝ) ^ C := by
        exact Real.rpow_natCast _ _
      rw [← hnatpow]
      exact (Real.rpow_mul (by positivity) (C : ℝ) α).symm
    have hNlower :
        Real.rpow (d + 1 : ℝ) 3 ≤ Real.rpow (n₀ : ℝ) α := by
      calc
        Real.rpow (d + 1 : ℝ) 3 ≤
            Real.rpow (d + 1 : ℝ) ((C : ℝ) * α) :=
          Real.rpow_le_rpow_of_exponent_le hbase1R hCalpha
        _ = Real.rpow ((d + 1 : ℝ) ^ C) α := hbasepow.symm
        _ ≤ Real.rpow (n₀ : ℝ) α :=
          Real.rpow_le_rpow (by positivity) hsizeR' hα.le
    have hpoly : 2 * d + 4 ≤ (d + 1) ^ 3 := by
      have hsq : 4 ≤ (d + 1) ^ 2 := by
        have h := Nat.pow_le_pow_left hbase2 2
        norm_num at h ⊢
        exact h
      have hmul := Nat.mul_le_mul_left (d + 1) hsq
      calc
        2 * d + 4 ≤ 4 * (d + 1) := by omega
        _ = (d + 1) * 4 := by ring
        _ ≤ (d + 1) * (d + 1) ^ 2 := hmul
        _ = (d + 1) ^ 3 := by ring
    have hpolyR :
        ((2 * d + 4 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) ^ 3 : ℝ) := by
      exact_mod_cast hpoly
    have hbase2R : (2 : ℝ) ≤ (d + 1 : ℝ) := by
      exact_mod_cast hbase2
    have hbase3 :
        (8 : ℝ) ≤ Real.rpow (d + 1 : ℝ) 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
        hbase2R 3
      norm_num at h ⊢
      simpa [Real.rpow_natCast] using h
    have hN8 : (8 : ℝ) ≤ Real.rpow (n₀ : ℝ) α :=
      le_trans hbase3 hNlower
    have hN4 : 4 < Real.rpow (n₀ : ℝ) α :=
      lt_of_lt_of_le (by norm_num) hN8
    have hNtail :
        ((2 * d + 4 : ℕ) : ℝ) ≤ Real.rpow (n₀ : ℝ) α :=
      le_trans hpolyR (by
        simpa [Nat.cast_pow] using hNlower)
    exact ⟨hnlarge, hnd, hN4, hNtail⟩

/-- Equation (4): given the upper bound of Lemma 5.1 with `n₀^α > 4` and `n₀^α ≥ 2d + 4`, and
`0 < δ ≤ 2^(-(4d+8))` for `δ = sourceDisagreement f p`, the fraction of matchings with
restriction disagreement above `2^(-(d+1))` is at most `δ / 2`. -/
theorem lemma52_badProbability_le_half_of_sampling_bound
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hδ : 0 < sourceDisagreement f p)
    (hδsmall :
      sourceDisagreement f p ≤ 1 / (2 : ℝ) ^ (4 * d + 8))
    (α : ℝ)
    (hN : 4 < Real.rpow (n₀ : ℝ) α)
    (hNtail : (2 * d + 4 : ℕ) ≤ Real.rpow (n₀ : ℝ) α)
    (hupper :
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) ≤
      Real.rpow (sourceDisagreement f p)
          (2 - 2 / Real.rpow (n₀ : ℝ) α) +
        sourceDisagreement f p *
          Real.rpow 2 (-Real.rpow (n₀ : ℝ) α)) :
    Probability.eventProb (fun M : PerfectMatching n₀ =>
      (1 / (2 : ℝ) ^ (d + 1)) <
        matchingRestrictionDisagreement M f p) ≤
      sourceDisagreement f p / 2 := by
  by_contra hbad
  have hbad' :
      sourceDisagreement f p / 2 <
        Probability.eventProb (fun M : PerfectMatching n₀ =>
          (1 / (2 : ℝ) ^ (d + 1)) <
            matchingRestrictionDisagreement M f p) :=
    lt_of_not_ge hbad
  have hlower := lemma52_matchingMoment_lower_bound
    (d := d) (sourceDisagreement f p) f p hδ hbad'
  have hend := lemma52_matchingSampling_endpoint
    hδ hδsmall hN hNtail
  linarith

/-- If at most a `δ / 2` fraction of matchings have restriction disagreement above `2^(-(d+1))`,
where `δ = sourceDisagreement f p` and `p` has degree at most `d`, then the average restriction
distance is at least `δ / 2`. On the good matchings the distance equals the disagreement; each
bad matching loses at most `1`. -/
theorem lemma52_matchingDistance_avg_ge_half_sourceDisagreement
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G)
    (hp : p.HasDegreeAtMost d)
    (hbad :
      Probability.eventProb (fun M : PerfectMatching n₀ =>
        (1 / (2 : ℝ) ^ (d + 1)) <
          matchingRestrictionDisagreement M f p) ≤
        sourceDisagreement f p / 2) :
    sourceDisagreement f p / 2 ≤
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  have havg := matchingRestrictionDisagreement_avg_eq_sourceDisagreement f p
  have hpoint :
      ∀ M : PerfectMatching n₀,
        matchingRestrictionDisagreement M f p -
            (if (1 / (2 : ℝ) ^ (d + 1)) <
                matchingRestrictionDisagreement M f p then 1 else 0) ≤
          (matchingRestrictionDistance (d := d) M f : ℝ) := by
    intro M
    by_cases hM :
        (1 / (2 : ℝ) ^ (d + 1)) <
          matchingRestrictionDisagreement M f p
    · have hdist_nonneg :
          0 ≤ (matchingRestrictionDistance (d := d) M f : ℝ) := by
        unfold matchingRestrictionDistance
        positivity
      have hdis_le_one : matchingRestrictionDisagreement M f p ≤ 1 := by
        unfold matchingRestrictionDisagreement
        exact Probability.eventProb_le_one _
      simp only [ite_eq_left hM]
      linarith
    · have hEq :=
        matchingRestrictionDistance_eq_disagreement_of_small_error
          hd hnd M f p hp (le_of_not_gt hM)
      simpa only [ite_eq_right hM, sub_zero] using hEq.ge
  have hprob_indicator :
      Probability.avg (fun M : PerfectMatching n₀ =>
        if (1 / (2 : ℝ) ^ (d + 1)) <
            matchingRestrictionDisagreement M f p then (1 : ℝ) else 0) =
        Probability.eventProb (fun M : PerfectMatching n₀ =>
          (1 / (2 : ℝ) ^ (d + 1)) <
            matchingRestrictionDisagreement M f p) := rfl
  calc
    sourceDisagreement f p / 2 ≤
        sourceDisagreement f p -
          Probability.eventProb (fun M : PerfectMatching n₀ =>
            (1 / (2 : ℝ) ^ (d + 1)) <
              matchingRestrictionDisagreement M f p) := by
      linarith [hbad]
    _ = Probability.avg (fun M : PerfectMatching n₀ =>
        matchingRestrictionDisagreement M f p -
          (if (1 / (2 : ℝ) ^ (d + 1)) <
              matchingRestrictionDisagreement M f p then (1 : ℝ) else 0)) := by
      rw [Probability.avg_sub, havg, hprob_indicator]
    _ ≤ (Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDistance (d := d) M f : ℝ))) := by
      exact Probability.avg_le_avg hpoint

/-- Lemma 5.2 for a fixed comparison polynomial: there is `C ≥ 256` such that for `d ≥ 1`,
`(d + 1)^C ≤ n₀` and a degree-`d` source polynomial `p` with
`0 < sourceDisagreement f p ≤ 2^(-(4d+8))`, the average over matchings of the restriction
distance is at least half that disagreement. -/
theorem lemma52_matchingDistance_avg_ge_half_of_small_disagreement
    : ∃ C : ℕ, 256 ≤ C ∧
      ∀ (n₁ n₀ d : ℕ) (G : Type*) [AddCommGroup G],
        1 ≤ d →
        ∀ (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
          (p : GroupPolynomial (SourceVariable n₁ n₀) G),
          p.HasDegreeAtMost d →
          0 < sourceDisagreement f p →
          sourceDisagreement f p ≤ 1 / (2 : ℝ) ^ (4 * d + 8) →
          (d + 1) ^ C ≤ n₀ →
          sourceDisagreement f p / 2 ≤
            Probability.avg (fun M : PerfectMatching n₀ =>
              (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨α, hα, hbound⟩ := lemma51_matching_sampling
  obtain ⟨C, hC, hscale⟩ :=
    lemma52_sampling_scale_for_exponent α hα
  refine ⟨C, hC, ?_⟩
  intro n₁ n₀ d G instG hd f p hp hδ hδsmall hsize
  obtain ⟨hnlarge, hnd, hN, hNtail⟩ := hscale d n₀ hd hsize
  let g : Slice (2 * n₀) n₀ → ℝ := fun S =>
    Probability.eventProb (fun x : BooleanCube n₁ =>
      f x S ≠ GroupPolynomial.eval p sourceCoordinate (x, S))
  have hg : ∀ z : Slice (2 * n₀) n₀, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    exact ⟨Probability.eventProb_nonneg _, Probability.eventProb_le_one _⟩
  have havg : Probability.avg g = sourceDisagreement f p := by
    unfold sourceDisagreement
    rw [Probability.eventProb_prod_eq_avg_left]
  have hupper :
      Probability.avg (fun M : PerfectMatching n₀ =>
        (matchingRestrictionDisagreement M f p) ^ 2) ≤
      Real.rpow (sourceDisagreement f p)
          (2 - 2 / Real.rpow (n₀ : ℝ) α) +
        sourceDisagreement f p *
          Real.rpow 2 (-Real.rpow (n₀ : ℝ) α) := by
    rw [← matchingSamplingMoment_eq_restrictionDisagreement_sq f p]
    simpa [g] using
      hbound n₀ hnlarge (sourceDisagreement f p) hδ g hg havg
  have hbad := lemma52_badProbability_le_half_of_sampling_bound
    f p hδ hδsmall α hN hNtail hupper
  exact lemma52_matchingDistance_avg_ge_half_sourceDisagreement
    hd hnd f p hp hbad

/-- Some degree-`d` source polynomial `p` has `sourceDisagreement f p` equal to the distance
`mixedFunctionDistance f` of `f` to degree `d`. -/
theorem lemma52_minimizer_sourceDisagreement_eq_distance
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    ∃ p : GroupPolynomial (SourceVariable n₁ n₀) G,
      p.HasDegreeAtMost d ∧
      sourceDisagreement f p =
        (mixedFunctionDistance (d := d) f : ℝ) := by
  rcases mixedFunctionErrorCard_spec f with ⟨F, hF, hcard⟩
  rcases hF with ⟨p, hp, hpF⟩
  refine ⟨p, hp, ?_⟩
  have hevent :
      (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
        f z.1 z.2 ≠ GroupPolynomial.eval p sourceCoordinate z) =
      (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
        z ∈ globalErrorSet f F) := by
    funext z
    simp [globalErrorSet, hpF]
  unfold sourceDisagreement
  rw [hevent]
  rw [globalError_eventProb_eq_card_div]
  rw [hcard]
  simp [mixedFunctionDistance]

/-- Lemma 5.2 (small distance lemma). There is `C ≥ 256` such that for `d ≥ 1`,
`(d + 1)^C ≤ n₀` and `f` on `{0,1}^n₁ × Slice (2 n₀) n₀` with
`mixedFunctionDistance f ≤ 2^(-(4d+8))`, the average over perfect matchings `M` of
`matchingRestrictionDistance M f` is at least `mixedFunctionDistance f / 2`. -/
theorem lemma52_small_distance
    : ∃ C : ℕ, 256 ≤ C ∧
      ∀ (n₁ n₀ d : ℕ) (G : Type*) [AddCommGroup G],
        1 ≤ d →
        ∀ (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G),
          (mixedFunctionDistance (d := d) f : ℝ) ≤
            1 / (2 : ℝ) ^ (4 * d + 8) →
          (d + 1) ^ C ≤ n₀ →
          (mixedFunctionDistance (d := d) f : ℝ) / 2 ≤
            Probability.avg (fun M : PerfectMatching n₀ =>
              (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨C, hC, hchosen⟩ :=
    lemma52_matchingDistance_avg_ge_half_of_small_disagreement
  refine ⟨C, hC, ?_⟩
  intro n₁ n₀ d G instG hd f hδsmall hsize
  obtain ⟨p, hp, hsource⟩ :=
    lemma52_minimizer_sourceDisagreement_eq_distance f
  by_cases hδ : 0 < sourceDisagreement f p
  · have hδsmall' :
        sourceDisagreement f p ≤ 1 / (2 : ℝ) ^ (4 * d + 8) := by
      rw [hsource]
      exact hδsmall
    have hresult := hchosen n₁ n₀ d G hd f p hp hδ hδsmall' hsize
    simpa [hsource] using hresult
  · have hδzero : sourceDisagreement f p = 0 := by
      apply le_antisymm
      · exact le_of_not_gt hδ
      · exact Probability.eventProb_nonneg _
    have hdistzero :
        (mixedFunctionDistance (d := d) f : ℝ) = 0 := by
      rw [← hsource]
      exact hδzero
    have hPMnonempty : Nonempty (PerfectMatching n₀) :=
      perfectMatching_nonempty n₀
    calc
      (mixedFunctionDistance (d := d) f : ℝ) / 2 = 0 := by
        rw [hdistzero]
        norm_num
      _ ≤ Probability.avg (fun M : PerfectMatching n₀ =>
          (matchingRestrictionDistance (d := d) M f : ℝ)) := by
        exact @Probability.avg_nonneg (PerfectMatching n₀) inferInstance hPMnonempty
          (fun M => (matchingRestrictionDistance (d := d) M f : ℝ))
          (by
            intro M
            unfold matchingRestrictionDistance
            positivity)

end
end Slice.LowDegreeTest
