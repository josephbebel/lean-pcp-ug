import Slice.LowDegreeTest.Matching.CompletionFibers
import Slice.LowDegreeTest.Section5.SmallDistance
import Slice.LowDegreeTest.Section5.SmallDistanceSampling
import Slice.LowDegreeTest.Section8.Lemma81
import Probability.Events.Averaging
import PCP.Composition.Soundness

/-!
# Small distance is preserved by random matchings on the slice

Lemma 5.2 (small distance lemma) of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree
Testing Over Boolean Slices* (ECCC TR26-152), for the balanced slice alone (no cube factor,
`n₁ = 0`). There is a constant `C ≥ 256` such that if `f` on `Slice (2 n) n` is within
`2^(-(4d+8))` of degree `d` and `n ≥ (d + 1)^C`, then the average over perfect matchings `M` of
the cube distance of `b ↦ f (matchingCompletion M b)` to degree `d` is at least half the slice
distance (`matchingSmallDistance_preservation`). The proof applies the matching sampling bound of
Lemma 5.1 to the indicator of disagreement between `f` and a closest polynomial.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The disagreement set of two cube polynomials has at most as many points as their two error
sets against any common function `f` together. -/
lemma cubeDisagreement_card_le_error_sum
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n → G)
    (p q : GroupPolynomial (Fin n) G) :
    (cubeDisagreement p q).card ≤
      cubeMismatchCount f p + cubeMismatchCount f q := by
  classical
  have hsub :
      cubeDisagreement p q ⊆
        (Finset.univ.filter (fun b : BooleanCube n =>
          f b ≠ GroupPolynomial.eval p (fun b k => b k) b)) ∪
          (Finset.univ.filter (fun b : BooleanCube n =>
            f b ≠ GroupPolynomial.eval q (fun b k => b k) b)) := by
    intro b hb
    rw [cubeDisagreement, Finset.mem_filter] at hb
    rcases hb with ⟨_, hpq⟩
    by_cases hp : f b ≠ GroupPolynomial.eval p (fun b k => b k) b
    · exact Finset.mem_union.mpr <|
        Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
    · by_cases hq : f b ≠ GroupPolynomial.eval q (fun b k => b k) b
      · exact Finset.mem_union.mpr <|
          Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
      · exfalso
        apply hpq
        exact (not_ne_iff.mp hp).symm.trans (not_ne_iff.mp hq)
  calc
    (cubeDisagreement p q).card ≤
        ((Finset.univ.filter (fun b : BooleanCube n =>
          f b ≠ GroupPolynomial.eval p (fun b k => b k) b)) ∪
          (Finset.univ.filter (fun b : BooleanCube n =>
            f b ≠ GroupPolynomial.eval q (fun b k => b k) b))).card :=
      Finset.card_le_card hsub
    _ ≤
        (Finset.univ.filter (fun b : BooleanCube n =>
          f b ≠ GroupPolynomial.eval p (fun b k => b k) b)).card +
          (Finset.univ.filter (fun b : BooleanCube n =>
            f b ≠ GroupPolynomial.eval q (fun b k => b k) b)).card :=
      Finset.card_union_le _ _
    _ = cubeMismatchCount f p + cubeMismatchCount f q := by
      rfl

/-- A degree-`d` cube polynomial whose normalized error against `f` is at most `2^(-(d+1))` is a
closest degree-`d` polynomial to `f`, by the uniqueness threshold for cube polynomials. -/
lemma cube_closestPolynomial_of_error_fraction_le
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (hd : 1 ≤ d) (hdn : d ≤ n)
    (f : BooleanCube n → G)
    (p : GroupPolynomial (Fin n) G)
    (hp : p.HasDegreeAtMost d)
    (hsmall : (cubeMismatchCount f p : ℝ) /
        (Fintype.card (BooleanCube n) : ℝ) ≤
      1 / (2 : ℝ) ^ (d + 1)) :
    cubeMismatchCount f p =
      (cubeDistanceCounts d f).min'
        (cubeDistanceCounts_nonempty f) := by
  classical
  let : Nonempty (BooleanCube n) := ⟨fun _ => false⟩
  have hmem :
      cubeMismatchCount f p ∈ cubeDistanceCounts d f := by
    apply Finset.mem_filter.mpr
    constructor
    · simpa [cubeMismatchCount] using
        (Finset.card_filter_le
          (s := (Finset.univ : Finset (BooleanCube n)))
          (p := fun x =>
            f x ≠ GroupPolynomial.eval p (fun b k => b k) x))
    · exact ⟨p, hp, rfl⟩
  have hminle :
      (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) ≤ cubeMismatchCount f p :=
    Finset.min'_le _ _ hmem
  by_contra hne
  have hlt :
      (cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) < cubeMismatchCount f p :=
    lt_of_le_of_ne hminle (Ne.symm hne)
  obtain ⟨q, hq, hqmin⟩ := cube_exists_closestPolynomial (d := d) f
  have hcard_le := cubeDisagreement_card_le_error_sum f p q
  rw [hqmin] at hcard_le
  have hqreal :
      (cubeMismatchCount f p : ℝ) ≤
        (1 / (2 : ℝ) ^ (d + 1)) *
          (Fintype.card (BooleanCube n) : ℝ) := by
    exact (div_le_iff₀ (by positivity)).mp hsmall
  have hcard_cube :
      (Fintype.card (BooleanCube n) : ℝ) = (2 : ℝ) ^ n := by
    simp [BooleanCube]
  rw [hcard_cube] at hqreal
  have hfactor :
      2 * (1 / (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ n) =
        (2 : ℝ) ^ (n - d) := by
    rw [pow_succ]
    have hpow := pow_sub₀ (2 : ℝ) (by norm_num) hdn
    rw [hpow]
    field_simp
  have h2q :
      2 * (cubeMismatchCount f p : ℝ) ≤
        (2 : ℝ) ^ (n - d) := by
    calc
      2 * (cubeMismatchCount f p : ℝ) ≤
          2 * (1 / (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ n) := by
        gcongr
      _ = (2 : ℝ) ^ (n - d) := hfactor
  have hsum_lt :
      ((cubeDistanceCounts d f).min'
          (cubeDistanceCounts_nonempty f) : ℝ) +
          (cubeMismatchCount f p : ℝ) <
        2 * (cubeMismatchCount f p : ℝ) := by
    have hlt' :
        (cubeDistanceCounts d f).min'
            (cubeDistanceCounts_nonempty f) +
            cubeMismatchCount f p <
          cubeMismatchCount f p + cubeMismatchCount f p := by
      omega
    rw [two_mul]
    exact_mod_cast hlt'
  have hcard_lt_real :
      ((cubeDisagreement p q).card : ℝ) <
        (2 : ℝ) ^ (n - d) := by
    have hcard_le' :
        (cubeDisagreement p q).card ≤
          (cubeDistanceCounts d f).min'
            (cubeDistanceCounts_nonempty f) +
            cubeMismatchCount f p := by
      simpa [Nat.add_comm] using hcard_le
    calc
      ((cubeDisagreement p q).card : ℝ) ≤
          ((cubeDistanceCounts d f).min'
              (cubeDistanceCounts_nonempty f) : ℝ) +
            (cubeMismatchCount f p : ℝ) := by
        exact_mod_cast hcard_le'
      _ < 2 * (cubeMismatchCount f p : ℝ) := hsum_lt
      _ ≤ (2 : ℝ) ^ (n - d) := h2q
  have hcard_lt : (cubeDisagreement p q).card < 2 ^ (n - d) := by
    exact_mod_cast hcard_lt_real
  have heq := cube_eq_of_disagreement_card_lt hd p q hp hq hcard_lt
  have hmis : cubeMismatchCount f p = cubeMismatchCount f q := by
    unfold cubeMismatchCount
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heq b]
  exact hne (hmis.trans hqmin)

/-! ### Slice sampling through random matchings -/

/-- Uniform sampling of a balanced slice is the pushforward of uniform
matching-and-cube sampling under `matchingCompletion`. -/
theorem matchingCompletion_eventProb_eq_avg_fiber {n : ℕ}
    (E : Slice (2 * n) n → Prop) :
    Probability.eventProb E =
      Probability.avg (fun M : PerfectMatching n =>
        Probability.eventProb (fun b : BooleanCube n =>
          E (matchingCompletion M b))) := by
  classical
  let Ω := PerfectMatching n × BooleanCube n
  let map : Ω → Slice (2 * n) n :=
    fun q => matchingCompletion q.1 q.2
  obtain ⟨M₀⟩ := perfectMatching_nonempty n
  let S₀ : Slice (2 * n) n :=
    matchingCompletion M₀ (fun _ => false)
  have hd : 0 < Fintype.card (matchingCompletionFiber S₀) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨M₀, fun _ => false⟩, rfl⟩
  have hreg : ∀ S : Slice (2 * n) n,
      Fintype.card {q : Ω // map q = S} =
        Fintype.card (matchingCompletionFiber S₀) := by
    intro S
    change Fintype.card (matchingCompletionFiber S) =
      Fintype.card (matchingCompletionFiber S₀)
    exact matchingCompletionFiber_card_eq S S₀
  have hpush :
      Probability.eventProb (fun q : Ω => E (map q)) =
        Probability.eventProb E := by
    exact Probability.eventProb_comp_eq_of_fiber_card_const_pos
      map E hd hreg
  have hprod :
      Probability.eventProb (fun q : Ω => E (map q)) =
        Probability.avg (fun M : PerfectMatching n =>
          Probability.eventProb (fun b : BooleanCube n =>
            E (matchingCompletion M b))) := by
    change
      Probability.eventProb (fun q : PerfectMatching n × BooleanCube n =>
        E (matchingCompletion q.1 q.2)) = _
    rw [Probability.eventProb_prod_eq_avg_right]
  exact hpush.symm.trans hprod

/-- Equation (3) in the proof of Lemma 5.2, as a disagreement probability: the average over
matchings `M` of the probability that `f ∘ matchingCompletion M` differs from the substituted
polynomial `matchingSubstitutePolynomial M p` equals the probability that `f` differs from `p` on
the slice. -/
theorem matchingPolynomialDisagreement_avg_eq_sliceDisagreement
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Slice (2 * n) n → G)
    (p : GroupPolynomial (Fin (2 * n)) G) :
    Probability.avg (fun M : PerfectMatching n =>
      Probability.eventProb (fun b : BooleanCube n =>
        f (matchingCompletion M b) ≠
          GroupPolynomial.eval (matchingSubstitutePolynomial M p)
            (fun b k => b k) b)) =
      Probability.eventProb (fun S : Slice (2 * n) n =>
        f S ≠ GroupPolynomial.eval p sliceCoordinate S) := by
  let E : Slice (2 * n) n → Prop := fun S =>
    f S ≠ GroupPolynomial.eval p sliceCoordinate S
  have h := matchingCompletion_eventProb_eq_avg_fiber E
  rw [h]
  apply congrArg Probability.avg
  funext M
  apply congrArg Probability.eventProb
  funext b
  rw [eval_matchingSubstitutePolynomial]
  rfl

/-- The two independent cube samples in equation (5) of Lemma 5.2 combine into the square of the
fiber average: `matchingSamplingMoment g` is the average over matchings `M` of the squared mean of
`g ∘ matchingCompletion M`. -/
theorem matchingSamplingMoment_eq_avg_fiber_sq
    {n : ℕ} (g : Slice (2 * n) n → ℝ) :
    matchingSamplingMoment g =
      Probability.avg (fun M : PerfectMatching n =>
        (Probability.avg (fun b : BooleanCube n =>
          g (matchingCompletion M b))) ^ 2) := by
  classical
  let : Nonempty (PerfectMatching n) := perfectMatching_nonempty n
  let : Nonempty (BooleanCube n) := ⟨fun _ => false⟩
  unfold matchingSamplingMoment
  have houter := Probability.avg_prod_eq_avg_avg
    (fun M : PerfectMatching n =>
      fun bs : BooleanCube n × BooleanCube n =>
        g (matchingCompletion M bs.1) *
          g (matchingCompletion M bs.2))
  rw [show
    Probability.avg (fun q : PerfectMatching n × (BooleanCube n × BooleanCube n) =>
        g (matchingCompletion q.1 q.2.1) *
          g (matchingCompletion q.1 q.2.2)) =
      Probability.avg (fun M : PerfectMatching n =>
        Probability.avg (fun bs : BooleanCube n × BooleanCube n =>
          g (matchingCompletion M bs.1) *
            g (matchingCompletion M bs.2))) by
      simpa using houter]
  apply congrArg Probability.avg
  funext M
  have hpair := Probability.avg_prod_eq_avg_avg
    (fun b₁ : BooleanCube n => fun b₂ : BooleanCube n =>
      g (matchingCompletion M b₁) * g (matchingCompletion M b₂))
  calc
    Probability.avg (fun q : BooleanCube n × BooleanCube n =>
        g (matchingCompletion M q.1) *
          g (matchingCompletion M q.2)) =
        Probability.avg (fun b₁ : BooleanCube n =>
          Probability.avg (fun b₂ : BooleanCube n =>
            g (matchingCompletion M b₁) *
              g (matchingCompletion M b₂))) := by
      simpa using hpair
    _ = Probability.avg (fun b₁ : BooleanCube n =>
          g (matchingCompletion M b₁) *
            Probability.avg (fun b₂ : BooleanCube n =>
              g (matchingCompletion M b₂))) := by
      apply congrArg Probability.avg
      funext b₁
      rw [Probability.avg_mul_left]
    _ = (Probability.avg (fun b : BooleanCube n =>
          g (matchingCompletion M b))) ^ 2 := by
      have hcomm :
          (fun b₁ : BooleanCube n =>
            g (matchingCompletion M b₁) *
              Probability.avg (fun b₂ : BooleanCube n =>
                g (matchingCompletion M b₂))) =
          (fun b₁ : BooleanCube n =>
            Probability.avg (fun b₂ : BooleanCube n =>
                g (matchingCompletion M b₂)) *
              g (matchingCompletion M b₁)) := by
        funext b₁
        rw [mul_comm]
      rw [hcomm, Probability.avg_mul_left]
      ring

/-- The lower bound (5) in the proof of Lemma 5.2: if more than a `δ / 2` fraction of matchings
have `q M > 2^(-(d+1))`, with `q ≥ 0` and `δ > 0`, then the average of `q M ^ 2` exceeds
`δ / 2^(2d+3)`. -/
theorem matchingFiberSquare_lower_of_badProbability
    {n d : ℕ} (δ : ℝ) (q : PerfectMatching n → ℝ)
    (hq : ∀ M : PerfectMatching n, 0 ≤ q M)
    (hδ : 0 < δ)
    (hbad :
      δ / 2 <
        Probability.eventProb (fun M : PerfectMatching n =>
          (1 / (2 : ℝ) ^ (d + 1)) < q M)) :
    δ / (2 : ℝ) ^ (2 * d + 3) <
      Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) := by
  let t : ℝ := 1 / (2 : ℝ) ^ (d + 1)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hpoint : ∀ M : PerfectMatching n,
      (if t < q M then t ^ 2 else 0) ≤ (q M) ^ 2 := by
    intro M
    by_cases hM : t < q M
    · rw [ite_eq_left hM]
      have hMnonneg := hq M
      nlinarith [sq_nonneg (q M - t)]
    · rw [ite_eq_right hM]
      exact sq_nonneg _
  have hindicator :
      Probability.avg (fun M : PerfectMatching n =>
        if t < q M then (1 : ℝ) else 0) =
        Probability.eventProb (fun M : PerfectMatching n => t < q M) := by
    rfl
  have hmoment :
      t ^ 2 * Probability.eventProb (fun M : PerfectMatching n => t < q M) ≤
        Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) := by
    calc
      t ^ 2 * Probability.eventProb (fun M : PerfectMatching n => t < q M) =
          Probability.avg (fun M : PerfectMatching n =>
            if t < q M then t ^ 2 else 0) := by
        rw [← hindicator]
        calc
          t ^ 2 * Probability.avg (fun M : PerfectMatching n =>
                if t < q M then (1 : ℝ) else 0) =
              Probability.avg (fun M : PerfectMatching n =>
                t ^ 2 * (if t < q M then (1 : ℝ) else 0)) :=
            (Probability.avg_mul_left _ _).symm
          _ = Probability.avg (fun M : PerfectMatching n =>
              if t < q M then t ^ 2 else 0) := by
            apply Probability.avg_eq_of_const
            intro M
            split <;> ring
      _ ≤ Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) :=
        Probability.avg_le_avg hpoint
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hstrict :
      (δ / 2) * t ^ 2 <
        t ^ 2 * Probability.eventProb (fun M : PerfectMatching n => t < q M) := by
    nlinarith
  have hcombined :
      (δ / 2) * t ^ 2 <
        Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) :=
    lt_of_lt_of_le (by simpa [mul_comm] using hstrict) hmoment
  calc
    δ / (2 : ℝ) ^ (2 * d + 3) = (δ / 2) * t ^ 2 := by
      dsimp [t]
      field_simp
      ring
    _ < Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) := hcombined

/-- Lemma 5.2 for the balanced slice. There is `C ≥ 256` such that for `1 ≤ d`,
`(d + 1)^C ≤ n` and `f` on `Slice (2 * n) n` at distance at most `2^(-(4d+8))` from degree `d`,
the average over perfect matchings `M` of the cube distance of `f ∘ matchingCompletion M` to
degree `d` is at least half the distance of `f`. The proof compares the fiber-square average of
the disagreement indicator, bounded above by Lemma 5.1 and below by (5), and then uses the cube
uniqueness threshold on the matchings whose fiber error is small. -/
theorem matchingSmallDistance_preservation
    : ∃ C : ℕ, 256 ≤ C ∧
      ∀ (n d : ℕ) (G : Type*) [AddCommGroup G],
        1 ≤ d →
        ∀ (f : Slice (2 * n) n → G),
          claim81SliceDegreeDistance (d := d) f ≤
            1 / (2 : ℝ) ^ (4 * d + 8) →
          (d + 1) ^ C ≤ n →
          claim81SliceDegreeDistance (d := d) f / 2 ≤
            Probability.avg (fun M : PerfectMatching n =>
              cubeDegreeDistance (d := d)
                (fun b : BooleanCube n => f (matchingCompletion M b))) := by
  obtain ⟨α, hα, hbound⟩ := lemma51_matching_sampling
  obtain ⟨C, hC, hscale⟩ :=
    lemma52_sampling_scale_for_exponent α hα
  refine ⟨C, hC, ?_⟩
  intro n d G instG hd f hδsmall hsize
  obtain ⟨hnlarge, hnd, hN, hNtail⟩ := hscale d n hd hsize
  have hdn : d ≤ n := by omega
  let : Nonempty (PerfectMatching n) := perfectMatching_nonempty n
  let : Nonempty (BooleanCube n) := ⟨fun _ => false⟩
  obtain ⟨p, hp, hpmin⟩ := claim81Slice_exists_closestPolynomial f
  let δ : ℝ := claim81SliceDegreeDistance (d := d) f
  have hδnonneg : 0 ≤ δ := by
    dsimp [δ, claim81SliceDegreeDistance]
    positivity
  have hδsmall' : δ ≤ 1 / (2 : ℝ) ^ (4 * d + 8) := by
    simpa [δ] using hδsmall
  by_cases hδ : 0 < δ
  · let g : Slice (2 * n) n → ℝ := fun S =>
      if f S ≠ GroupPolynomial.eval p sliceCoordinate S then 1 else 0
    let q : PerfectMatching n → ℝ := fun M =>
      Probability.avg (fun b : BooleanCube n => g (matchingCompletion M b))
    have hg : ∀ z : Slice (2 * n) n, 0 ≤ g z ∧ g z ≤ 1 := by
      intro z
      dsimp [g]
      split <;> norm_num
    have hmean : Probability.avg q = δ := by
      calc
        Probability.avg q =
            Probability.avg (fun M : PerfectMatching n =>
              Probability.eventProb (fun b : BooleanCube n =>
                f (matchingCompletion M b) ≠
                  GroupPolynomial.eval (matchingSubstitutePolynomial M p)
                    (fun b k => b k) b)) := by
          apply congrArg Probability.avg
          funext M
          dsimp [q, g]
          unfold Probability.eventProb
          apply congrArg Probability.avg
          funext b
          dsimp
          have heval := eval_matchingSubstitutePolynomial M p b
          have hcoord :
              (fun (T : Slice (2 * n) n) v =>
                if v ∈ T.1 then true else false) = sliceCoordinate := by
            funext T v
            rfl
          simp only [heval, hcoord]
        _ = Probability.eventProb (fun S : Slice (2 * n) n =>
            f S ≠ GroupPolynomial.eval p sliceCoordinate S) :=
          matchingPolynomialDisagreement_avg_eq_sliceDisagreement f p
        _ = δ := by
          simpa [δ] using
            claim81_closestPolynomial_eventProb_eq_distance f p hpmin
    have hmeanG : Probability.avg g = δ := by
      calc
        Probability.avg g = Probability.eventProb (fun S : Slice (2 * n) n =>
            f S ≠ GroupPolynomial.eval p sliceCoordinate S) := by
          apply congrArg Probability.avg
          funext S
          simp [g]
        _ = δ := by
          simpa [δ] using
            claim81_closestPolynomial_eventProb_eq_distance f p hpmin
    have hupper :
        Probability.avg (fun M : PerfectMatching n => (q M) ^ 2) ≤
          Real.rpow δ (2 - 2 / Real.rpow (n : ℝ) α) +
            δ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
      rw [← matchingSamplingMoment_eq_avg_fiber_sq g]
      simpa [q] using hbound n hnlarge δ hδ g hg hmeanG
    have hq : ∀ M : PerfectMatching n, 0 ≤ q M := by
      intro M
      dsimp [q]
      apply Probability.avg_nonneg
      intro b
      exact (hg (matchingCompletion M b)).1
    have hbad :
        Probability.eventProb (fun M : PerfectMatching n =>
          (1 / (2 : ℝ) ^ (d + 1)) < q M) ≤ δ / 2 := by
      by_contra hnot
      have hbad' :
          δ / 2 <
            Probability.eventProb (fun M : PerfectMatching n =>
              (1 / (2 : ℝ) ^ (d + 1)) < q M) :=
        lt_of_not_ge hnot
      have hlower := matchingFiberSquare_lower_of_badProbability
        δ q hq hδ hbad'
      have hend := lemma52_matchingSampling_endpoint
        hδ hδsmall' hN hNtail
      linarith
    have hpoint : ∀ M : PerfectMatching n,
        q M -
            (if (1 / (2 : ℝ) ^ (d + 1)) < q M then 1 else 0) ≤
          cubeDegreeDistance (d := d)
            (fun b : BooleanCube n => f (matchingCompletion M b)) := by
      intro M
      by_cases hM :
          (1 / (2 : ℝ) ^ (d + 1)) < q M
      · have hdist_nonneg :
            0 ≤ cubeDegreeDistance (d := d)
              (fun b : BooleanCube n => f (matchingCompletion M b)) := by
          unfold cubeDegreeDistance
          positivity
        have hqle : q M ≤ 1 := by
          dsimp [q]
          calc
            Probability.avg (fun b : BooleanCube n =>
                g (matchingCompletion M b)) ≤
                Probability.avg (fun _ : BooleanCube n => (1 : ℝ)) := by
              apply Probability.avg_le_avg
              intro b
              exact (hg (matchingCompletion M b)).2
            _ = 1 := by simp [Probability.avg_const]
        simp only [ite_eq_left hM]
        linarith
      · have hsmall : q M ≤ 1 / (2 : ℝ) ^ (d + 1) :=
          le_of_not_gt hM
        let fM : BooleanCube n → G := fun b =>
          f (matchingCompletion M b)
        let qM : GroupPolynomial (Fin n) G :=
          matchingSubstitutePolynomial M p
        have hqM : qM.HasDegreeAtMost d := by
          dsimp [qM]
          exact hasDegreeAtMost_matchingSubstitutePolynomial M p hp
        have hfrac :
            (cubeMismatchCount fM qM : ℝ) /
                (Fintype.card (BooleanCube n) : ℝ) = q M := by
          change
            ((Finset.card ((Finset.univ : Finset (BooleanCube n)).filter
              (fun b : BooleanCube n =>
                fM b ≠ GroupPolynomial.eval qM (fun b k => b k) b)) : ℝ) /
                (Fintype.card (BooleanCube n) : ℝ)) =
              Probability.avg (fun b : BooleanCube n =>
                g (matchingCompletion M b))
          have hgeq :
              Probability.avg (fun b : BooleanCube n =>
                g (matchingCompletion M b)) =
              Probability.avg (fun b : BooleanCube n =>
                if fM b ≠ GroupPolynomial.eval qM (fun b k => b k) b
                then (1 : ℝ) else 0) := by
            apply congrArg Probability.avg
            funext b
            dsimp [g, fM, qM]
            have hcoord :
                (fun (T : Slice (2 * n) n) v =>
                  if v ∈ T.1 then true else false) = sliceCoordinate := by
              funext T v
              rfl
            have heval := eval_matchingSubstitutePolynomial M p b
            simp only [heval, hcoord]
          rw [hgeq]
          exact (Probability.avg_dite_indicator (fun b : BooleanCube n =>
            fM b ≠ GroupPolynomial.eval qM (fun b k => b k) b)).symm
        have hsmall' :
            (cubeMismatchCount fM qM : ℝ) /
                (Fintype.card (BooleanCube n) : ℝ) ≤
              1 / (2 : ℝ) ^ (d + 1) := by
          rw [hfrac]
          exact hsmall
        have hminM := cube_closestPolynomial_of_error_fraction_le
          hd hdn fM qM hqM hsmall'
        have hdistM := cube_closestPolynomial_distance_eq fM qM hminM
        have hEq : q M = cubeDegreeDistance (d := d) fM := by
          calc
            q M = (cubeMismatchCount fM qM : ℝ) /
                (Fintype.card (BooleanCube n) : ℝ) := hfrac.symm
            _ = cubeDegreeDistance (d := d) fM := hdistM
        simpa only [ite_eq_right hM, sub_zero, fM] using hEq.le
    have hprob :
        Probability.avg (fun M : PerfectMatching n =>
          if (1 / (2 : ℝ) ^ (d + 1)) < q M then (1 : ℝ) else 0) =
        Probability.eventProb (fun M : PerfectMatching n =>
          (1 / (2 : ℝ) ^ (d + 1)) < q M) := by
      rfl
    change δ / 2 ≤
      Probability.avg (fun M : PerfectMatching n =>
        cubeDegreeDistance (d := d)
          (fun b : BooleanCube n => f (matchingCompletion M b)))
    calc
      δ / 2 ≤ δ -
          Probability.eventProb (fun M : PerfectMatching n =>
            (1 / (2 : ℝ) ^ (d + 1)) < q M) := by
        linarith
      _ = Probability.avg (fun M : PerfectMatching n =>
          q M -
            (if (1 / (2 : ℝ) ^ (d + 1)) < q M then (1 : ℝ) else 0)) := by
        rw [Probability.avg_sub, hmean, hprob]
      _ ≤ Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b : BooleanCube n => f (matchingCompletion M b))) :=
        Probability.avg_le_avg hpoint
  · have hδzero : δ = 0 := le_antisymm (le_of_not_gt hδ) hδnonneg
    change δ / 2 ≤
      Probability.avg (fun M : PerfectMatching n =>
        cubeDegreeDistance (d := d)
          (fun b : BooleanCube n => f (matchingCompletion M b)))
    calc
      δ / 2 = 0 := by rw [hδzero]; norm_num
      _ ≤ Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b : BooleanCube n => f (matchingCompletion M b))) := by
        apply Probability.avg_nonneg
        intro M
        unfold cubeDegreeDistance
        positivity

end

end Slice.LowDegreeTest
