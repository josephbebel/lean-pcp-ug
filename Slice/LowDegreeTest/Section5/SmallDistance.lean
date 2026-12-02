import Slice.LowDegreeTest.Section4.ErrorProbability
import Slice.LowDegreeTest.Matching.PermutationCount
import Slice.LowDegreeTest.UniformSlicePermutation
import Slice.LowDegreeTest.Section5.EqualityConstraintCount
import Boolean.FKN.CubeFourier
import Probability.Events.Chernoff
import Probability.Average.Fubini
import Probability.Average.L2Triangle
import Probability.Average.Sigma
import Slice.Harmonic.CharacterNorm.Hypergeometric
import Slice.Harmonic.Equivariant.Diagonalization
import Slice.YoungBasis.Basic
import Slice.Fourier.Noise.HarmonicHeat
import Slice.Fourier.Noise.StabilityRegularization
import Boolean.Hypercontractivity.LogSobolev
import Boolean.Hypercontractivity.Gross
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# TR26-152 Lemma 5.1: sampling the balanced slice by random matchings

This file proves Lemma 5.1 of TR26-152 (Amireddy, Behera, Srinivasan, Sudan and Willumsgaard,
*Low-Degree Testing Over Boolean Slices*). Let `g` be a function on the balanced slice
`Slice (2 * n) n` with values in `[0, 1]` and mean `ρ`. Choose a uniform perfect matching of
`Fin (2 * n)` and two independent points of the cube `{0,1}^n` it spans. The main result,
`lemma51_matching_sampling`, bounds the expected product of `g` at the two completions
(`matchingSamplingMoment g`) by `ρ^(2 - 2/n^α) + ρ · 2^(-n^α)` for `n ≥ 2^256`.

The proof follows ABSS25 (Amireddy, Behera, Srinivasan and Sudan, *A Near-Optimal Polynomial
Distance Lemma over Boolean Slices*), Section 3 and Appendix B. The matching kernel is a radial
operator of the Johnson scheme and is expanded in the degree projections. Low-degree
coefficients are controlled through the matching probabilities of ABSS25 Claim 3.15, and high
degrees through hypercontractivity of the slice noise operator (ABSS25 Lemma 3.11). That
hypercontractivity is derived here, by Gross's argument, from the Lee–Yau log-Sobolev inequality
for the slice, which is proved by induction on the two urns of the Bernoulli–Laplace model. The
file also contains the even-parity Cayley-graph character estimate used in ABSS25 Section 3.1.

The file opens with the disagreement probabilities `matchingRestrictionDisagreement` and
`sourceDisagreement` and the Fubini identity relating them, used in the proof of Lemma 5.2.

## Main results

* `lemma51_matching_sampling`: TR26-152 Lemma 5.1.
* `matchingKernelWeight_pairBound`: the same bound for the matching kernel `matchingKernelWeight`.
* `matchingAbssSliceNoise_hypercontractive`: ABSS25 Lemma 3.11.
* `matchingSlice_logSobolev`: the log-Sobolev inequality for the slice `Slice N r`.
* `matchingKernelSpectral_good_selfGood_probability_bound`: ABSS25 Claim 3.15.
-/

namespace Slice.LowDegreeTest

open Gaussian
open Boolean.CubeFourier
open scoped BigOperators
open scoped symmDiff
open Probability

noncomputable section

/-- The probability, over `(x, b) ∈ {0,1}^n₁ × {0,1}^n₀`, that the restriction of `f` along the
perfect matching `M` disagrees with the restriction of `p`: `f x (matchingCompletion M b)` differs
from the substituted polynomial `matchingMixedSubstitutePolynomial M p` at `(x, b)`. -/
def matchingRestrictionDisagreement
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) : ℝ :=
  Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
    f y.1 (matchingCompletion M y.2) ≠
      GroupPolynomial.eval (matchingMixedSubstitutePolynomial M p)
        matchingCoordinate y)

/-- The probability, over a uniform point `(x, S)` of `{0,1}^n₁ × Slice (2 * n₀) n₀`, that `f x S`
differs from the value of the polynomial `p` at `(x, S)`. -/
def sourceDisagreement
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) : ℝ :=
  Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
    f z.1 z.2 ≠ GroupPolynomial.eval p sourceCoordinate z)

/-- Averaging the restricted disagreement over a uniform perfect matching gives the disagreement on
the whole domain, because the completion map has fibers of constant size. -/
theorem matchingRestrictionDisagreement_avg_eq_sourceDisagreement
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (SourceVariable n₁ n₀) G) :
    Probability.avg (fun M : PerfectMatching n₀ =>
      matchingRestrictionDisagreement M f p) =
      sourceDisagreement f p := by
  classical
  let Ω := PerfectMatching n₀ × (BooleanCube n₁ × BooleanCube n₀)
  let β := BooleanCube n₁ × Slice (2 * n₀) n₀
  let map : Ω → β := matchingCompletionMap
  let globalEvent : β → Prop := fun z =>
    f z.1 z.2 ≠ GroupPolynomial.eval p sourceCoordinate z
  let localEvent : Ω → Prop := fun q =>
    f q.2.1 (matchingCompletion q.1 q.2.2) ≠
      GroupPolynomial.eval (matchingMixedSubstitutePolynomial q.1 p)
        matchingCoordinate q.2
  have hpull (q : Ω) :
      localEvent q ↔ globalEvent (map q) := by
    dsimp [localEvent, globalEvent, map, matchingCompletionMap]
    rw [eval_matchingMixedSubstitutePolynomial]
  obtain ⟨M₀⟩ := perfectMatching_nonempty n₀
  let z₀ : β := (fun _ => false, matchingCompletion M₀ (fun _ => false))
  have hfiber_nonempty : Nonempty (matchingCompletionMapFiber z₀) := by
    refine ⟨⟨(M₀, (z₀.1, fun _ => false)), ?_⟩⟩
    simp [z₀, matchingCompletionMap]
  have hd : 0 < Fintype.card (matchingCompletionMapFiber z₀) :=
    Fintype.card_pos_iff.mpr hfiber_nonempty
  have hreg : ∀ z : β,
      Fintype.card {q : Ω // map q = z} =
        Fintype.card (matchingCompletionMapFiber z₀) := by
    intro z
    exact matchingCompletion_map_fiber_card_constant z₀ z
  have hpush :
      Probability.eventProb (fun q : Ω => globalEvent (map q)) =
        Probability.eventProb globalEvent := by
    exact Probability.eventProb_comp_eq_of_fiber_card_const_pos
      map globalEvent hd hreg
  have hprod :
      Probability.eventProb localEvent =
        Probability.avg (fun M : PerfectMatching n₀ =>
          Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
            localEvent (M, y))) := by
    exact Probability.eventProb_prod_eq_avg_right localEvent
  calc
    Probability.avg (fun M : PerfectMatching n₀ =>
        matchingRestrictionDisagreement M f p) =
        Probability.avg (fun M : PerfectMatching n₀ =>
          Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
            localEvent (M, y))) := by
      apply Probability.avg_eq_of_const
      intro M
      rfl
    _ = Probability.eventProb localEvent := hprod.symm
    _ = Probability.eventProb (fun q : Ω => globalEvent (map q)) := by
      apply congrArg (fun E : Ω → Prop => Probability.eventProb E)
      funext q
      exact propext (hpull q)
    _ = Probability.eventProb globalEvent := hpush
    _ = sourceDisagreement f p := by rfl

/-- The matching sampling moment of `g` on the balanced slice: the expectation, over a uniform
perfect matching `M` and independent uniform `b, b' ∈ {0,1}^n`, of
`g (matchingCompletion M b) * g (matchingCompletion M b')`. -/
def matchingSamplingMoment
    {n : ℕ} (g : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun q : PerfectMatching n × (BooleanCube n × BooleanCube n) =>
    g (matchingCompletion q.1 q.2.1) * g (matchingCompletion q.1 q.2.2))

/-- The matching kernel moment: the average over `S` in the balanced slice of `g S` times the
mean of `g` over the completions of matchings in the completion fiber of `S`, with an
independent cube point. `matchingKernelMoment_eq_matchingKernelWeight_sum` rewrites it with the
kernel `matchingKernelWeight`. -/

def matchingKernelMoment
    {n : ℕ} (g : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun S : Slice (2 * n) n =>
    Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
      g S * g (matchingCompletion q.1.val.1 q.2)))

/-- The matching kernel `K(S, T)`: starting from `S`, choose `(M, b)` uniformly among the pairs
whose completion is `S` and an independent `b'`; `K(S, T)` is the probability that the
completion of `M` at `b'` is `T`. -/

noncomputable def matchingKernelWeight
    {n : ℕ} (S T : Slice (2 * n) n) : ℝ :=
  Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
    if matchingCompletion q.1.val.1 q.2 = T then 1 else 0)

theorem matchingKernelMoment_eq_matchingKernelWeight_sum
    {n : ℕ} (g : Slice (2 * n) n → ℝ) :
    matchingKernelMoment g =
      Probability.avg (fun S : Slice (2 * n) n =>
        ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g S * g T)) := by
  classical
  apply Probability.avg_eq_of_const
  intro S
  calc
    Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
        g S * g (matchingCompletion q.1.val.1 q.2)) =
        Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          ∑ T : Slice (2 * n) n,
            (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) *
              (g S * g T)) := by
      apply Probability.avg_eq_of_const
      intro q
      simp
    _ = ∑ T : Slice (2 * n) n,
        Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) *
            (g S * g T)) := Probability.avg_sum_comm _
    _ = ∑ T : Slice (2 * n) n,
        matchingKernelWeight S T * (g S * g T) := by
      apply Finset.sum_congr rfl
      intro T _
      simpa [matchingKernelWeight, mul_comm] using
          (Probability.avg_mul_left (g S * g T)
          (fun q : matchingCompletionFiber S × BooleanCube n =>
            if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0))

theorem matchingKernelWeight_nonneg
    {n : ℕ} (S T : Slice (2 * n) n) :
    0 ≤ matchingKernelWeight S T := by
  classical
  obtain ⟨M, b, hM⟩ := exists_matchingCompletion_eq S
  let q₀ : matchingCompletionFiber S × BooleanCube n :=
    (⟨(M, b), hM⟩, fun _ => false)
  have hq₀_nonempty : Nonempty (matchingCompletionFiber S × BooleanCube n) := ⟨q₀⟩
  unfold matchingKernelWeight
  apply @Probability.avg_nonneg _ inferInstance hq₀_nonempty
  intro q
  split <;> norm_num

theorem matchingKernelWeight_sum_eq_one
    {n : ℕ} (S : Slice (2 * n) n) :
    ∑ T : Slice (2 * n) n, matchingKernelWeight S T = 1 := by
  classical
  obtain ⟨M, b, hM⟩ := exists_matchingCompletion_eq S
  let q₀ : matchingCompletionFiber S × BooleanCube n :=
    (⟨(M, b), hM⟩, fun _ => false)
  have hq₀_nonempty : Nonempty (matchingCompletionFiber S × BooleanCube n) := ⟨q₀⟩
  calc
    ∑ T : Slice (2 * n) n, matchingKernelWeight S T =
        Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          ∑ T : Slice (2 * n) n,
            (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0)) := by
      rw [Probability.avg_sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rfl
    _ = Probability.avg (fun _ : matchingCompletionFiber S × BooleanCube n => 1) := by
      apply Probability.avg_eq_of_const
      intro q
      simp
    _ = 1 := @Probability.avg_const _ inferInstance hq₀_nonempty 1

theorem matchingKernelWeight_transport
    {n : ℕ} {S T S' T' : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hS : S.1.image σ = S'.1)
    (hSinv : S'.1.image σ.symm = S.1)
    (hT : T.1.image σ = T'.1)
    (hTinv : T'.1.image σ.symm = T.1) :
    matchingKernelWeight S T = matchingKernelWeight S' T' := by
  classical
  let fiberEquiv :=
    matchingCompletionFiberTransport_equiv σ hS hSinv
  have htransport (q : matchingCompletionFiber S) :
      (fiberEquiv q).val.1 = matchingTransport q.val.1 σ := by
    rfl
  let qEquiv :
      (matchingCompletionFiber S × BooleanCube n) ≃
        (matchingCompletionFiber S' × BooleanCube n) :=
    { toFun := fun q =>
        (fiberEquiv q.1, matchingTransportCube q.1.val.1 σ q.2)
      invFun := fun q =>
        (fiberEquiv.symm q.1,
          matchingTransportCube q.1.val.1 σ.symm q.2)
      left_inv := by
        intro q
        apply Prod.ext
        · simp [fiberEquiv]
        · change matchingTransportCube (fiberEquiv q.1).val.1 σ.symm
            (matchingTransportCube q.1.val.1 σ q.2) = q.2
          rw [htransport q.1]
          exact matchingTransportCube_involutive q.1.val.1 σ q.2
      right_inv := by
        intro q
        let q₀ := fiberEquiv.symm q.1
        have h0 : (fiberEquiv q₀).val.1 = q.1.val.1 := by
          exact congrArg (fun z : matchingCompletionFiber S' => z.val.1)
            (fiberEquiv.apply_symm_apply q.1)
        have h0' : matchingTransport q₀.val.1 σ = q.1.val.1 := by
          exact (htransport q₀).symm.trans h0
        have hq₀ : matchingTransport q.1.val.1 σ.symm = q₀.val.1 := by
          calc
            matchingTransport q.1.val.1 σ.symm =
                matchingTransport (matchingTransport q₀.val.1 σ) σ.symm := by
                  rw [h0']
            _ = q₀.val.1 := matchingTransport_involutive q₀.val.1 σ
        apply Prod.ext
        · simp
        · change matchingTransportCube q₀.val.1 σ
            (matchingTransportCube q.1.val.1 σ.symm q.2) = q.2
          rw [← hq₀]
          exact matchingTransportCube_involutive q.1.val.1 σ.symm q.2 }
  have hindicator (q : matchingCompletionFiber S × BooleanCube n) :
      (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) =
        (if matchingCompletion (qEquiv q).1.val.1 (qEquiv q).2 = T'
          then 1 else 0) := by
    by_cases hq : matchingCompletion q.1.val.1 q.2 = T
    · have hq' : matchingCompletion (qEquiv q).1.val.1 (qEquiv q).2 = T' := by
        change matchingCompletion (matchingTransport q.1.val.1 σ)
          (matchingTransportCube q.1.val.1 σ q.2) = T'
        apply Subtype.ext
        rw [matchingTransport_completion_image]
        rw [congrArg Subtype.val hq]
        exact hT
      simp [hq, hq']
    · have hq' : matchingCompletion (qEquiv q).1.val.1 (qEquiv q).2 ≠ T' := by
        intro heq
        change matchingCompletion (matchingTransport q.1.val.1 σ)
          (matchingTransportCube q.1.val.1 σ q.2) = T' at heq
        apply hq
        apply Subtype.ext
        have himage := matchingTransport_completion_image q.1.val.1 σ q.2
        calc
          (matchingCompletion q.1.val.1 q.2).1 =
              ((matchingCompletion q.1.val.1 q.2).1.image σ).image σ.symm := by
                rw [Finset.image_image]
                simp
          _ = (matchingCompletion (matchingTransport q.1.val.1 σ)
                (matchingTransportCube q.1.val.1 σ q.2)).1.image σ.symm := by
                rw [himage]
          _ = T'.1.image σ.symm := by
                rw [congrArg Subtype.val heq]
          _ = T.1 := hTinv
      simp [hq, hq']
  let f : matchingCompletionFiber S' × BooleanCube n → ℝ := fun q =>
    if matchingCompletion q.1.val.1 q.2 = T' then 1 else 0
  calc
    matchingKernelWeight S T =
        Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) := rfl
    _ = Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          if matchingCompletion (qEquiv q).1.val.1 (qEquiv q).2 = T'
            then (1 : ℝ) else 0) := by
      apply Probability.avg_eq_of_const
      intro q
      exact hindicator q
    _ = Probability.avg f := by
      simpa [f] using (Probability.avg_equiv qEquiv f)
    _ = matchingKernelWeight S' T' := rfl

/-! The canonical lower/upper partition `Fin (2 * n) = {0, …, n - 1} ⊔ {n, …, 2n - 1}`, used to
count one completion fiber. By permutation covariance (`matchingKernelWeight_transport`) the
fiber cardinality is computed at the lower slice, where a matching in the fiber is a pair of
permutations of `Fin n`. -/

/-- The splitting `Fin n ⊕ Fin n ≃ Fin (2 * n)` sending `inl k` to `k` and `inr k` to `n + k`. -/
def matchingKernelHalfEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv

/-- The lower vertex `k` of `Fin (2 * n)`. -/
def matchingKernelLowerVertex (n : ℕ) (k : Fin n) : Fin (2 * n) :=
  matchingKernelHalfEquiv n (Sum.inl k)

/-- The upper vertex `n + k` of `Fin (2 * n)`. -/
def matchingKernelUpperVertex (n : ℕ) (k : Fin n) : Fin (2 * n) :=
  matchingKernelHalfEquiv n (Sum.inr k)

lemma matchingKernelLowerVertex_val (n : ℕ) (k : Fin n) :
    (matchingKernelLowerVertex n k).val = k.val := by
  simp [matchingKernelLowerVertex, matchingKernelHalfEquiv]

lemma matchingKernelUpperVertex_val (n : ℕ) (k : Fin n) :
    (matchingKernelUpperVertex n k).val = n + k.val := by
  simp [matchingKernelUpperVertex, matchingKernelHalfEquiv]
  omega

/-- The lower slice `{0, …, n - 1}` of `Slice (2 * n) n`. -/
def matchingKernelLowerSlice (n : ℕ) : Slice (2 * n) n :=
  ⟨Finset.univ.image (matchingKernelLowerVertex n), by
    rw [Finset.card_image_of_injective _]
    · simp
    · intro k l h
      apply Fin.ext
      simpa [matchingKernelLowerVertex_val] using congrArg Fin.val h⟩

lemma matchingKernelLowerSlice_mem_iff (n : ℕ) (v : Fin (2 * n)) :
    v ∈ (matchingKernelLowerSlice n).1 ↔ v.val < n := by
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨k, -, hk⟩
    rw [← hk, matchingKernelLowerVertex_val]
    exact k.isLt
  · intro hv
    apply Finset.mem_image.mpr
    refine ⟨⟨v.val, hv⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp [matchingKernelLowerVertex_val]

lemma matchingKernelUpperSlice_not_mem_iff (n : ℕ) (v : Fin (2 * n)) :
    v ∉ (matchingKernelLowerSlice n).1 ↔ n ≤ v.val := by
  rw [matchingKernelLowerSlice_mem_iff]
  omega

lemma matchingKernelCanonicalFiber_bit_true {n : ℕ}
    {q : matchingCompletionFiber (matchingKernelLowerSlice n)}
    (k : Fin n) : q.1.2 k = true := by
  by_contra hb
  have hb' : q.1.2 k = false := Bool.eq_false_of_ne_true hb
  have hright : q.1.1.right k ∈ (matchingKernelLowerSlice n).1 := by
    have hmem := matchingCompletion_mem_right_iff q.1.1 q.1.2 k |>.mpr hb'
    have hqval : (matchingCompletion q.1.1 q.1.2).1 =
        (matchingKernelLowerSlice n).1 := congrArg Subtype.val q.2
    exact hqval ▸ hmem
  have hleftval : (q.1.1.left k).val < n := by
    have hrightval : (q.1.1.right k).val < n :=
      (matchingKernelLowerSlice_mem_iff n _).mp hright
    have hlt := q.1.1.left_lt_right k
    omega
  have hleft : q.1.1.left k ∈ (matchingKernelLowerSlice n).1 :=
    (matchingKernelLowerSlice_mem_iff n _).mpr hleftval
  have hmem := matchingCompletion_mem_left_iff q.1.1 q.1.2 k |>.mp
    (by
      have hqval : (matchingCompletion q.1.1 q.1.2).1 =
          (matchingKernelLowerSlice n).1 := congrArg Subtype.val q.2
      exact hqval.symm ▸ hleft)
  exact hb hmem

lemma matchingKernelCanonicalFiber_left_mem {n : ℕ}
    {q : matchingCompletionFiber (matchingKernelLowerSlice n)}
    (k : Fin n) : q.1.1.left k ∈ (matchingKernelLowerSlice n).1 := by
  have hb := matchingKernelCanonicalFiber_bit_true (q := q) k
  have hmem := matchingCompletion_mem_left_iff q.1.1 q.1.2 k |>.mpr hb
  have hqval : (matchingCompletion q.1.1 q.1.2).1 =
      (matchingKernelLowerSlice n).1 := congrArg Subtype.val q.2
  exact hqval ▸ hmem

lemma matchingKernelCanonicalFiber_right_not_mem {n : ℕ}
    {q : matchingCompletionFiber (matchingKernelLowerSlice n)}
    (k : Fin n) : q.1.1.right k ∉ (matchingKernelLowerSlice n).1 := by
  intro hright
  have hb := matchingCompletion_mem_right_iff q.1.1 q.1.2 k |>.mp
    (by
      have hqval : (matchingCompletion q.1.1 q.1.2).1 =
          (matchingKernelLowerSlice n).1 := congrArg Subtype.val q.2
      exact hqval.symm ▸ hright)
  exact Bool.false_ne_true
    (hb.symm.trans (matchingKernelCanonicalFiber_bit_true (q := q) k))

/-- The index `k` of a lower vertex `v = k`; on upper vertices it returns the junk value `0`. -/
def matchingKernelLowerIndex (n : ℕ) (hn : 0 < n)
    (v : Fin (2 * n)) : Fin n :=
  match (matchingKernelHalfEquiv n).symm v with
  | Sum.inl k => k
  | Sum.inr _ => ⟨0, hn⟩

/-- The index `k` of an upper vertex `v = n + k`; on lower vertices it returns the junk value
`0`. -/
def matchingKernelUpperIndex (n : ℕ) (hn : 0 < n)
    (v : Fin (2 * n)) : Fin n :=
  match (matchingKernelHalfEquiv n).symm v with
  | Sum.inl _ => ⟨0, hn⟩
  | Sum.inr k => k

lemma matchingKernelLowerIndex_spec {n : ℕ} (hn : 0 < n)
    {v : Fin (2 * n)} (hv : v ∈ (matchingKernelLowerSlice n).1) :
    matchingKernelLowerVertex n (matchingKernelLowerIndex n hn v) = v := by
  have hv' : v.val < n := (matchingKernelLowerSlice_mem_iff n v).mp hv
  have hs := (matchingKernelHalfEquiv n).apply_symm_apply v
  cases h : (matchingKernelHalfEquiv n).symm v with
  | inl k =>
      simpa [matchingKernelLowerIndex, h, matchingKernelLowerVertex] using hs
  | inr k =>
      rw [h] at hs
      have hsval := congrArg Fin.val hs
      simp [matchingKernelHalfEquiv] at hsval
      omega

lemma matchingKernelUpperIndex_spec {n : ℕ} (hn : 0 < n)
    {v : Fin (2 * n)} (hv : v ∉ (matchingKernelLowerSlice n).1) :
    matchingKernelUpperVertex n (matchingKernelUpperIndex n hn v) = v := by
  have hv' : n ≤ v.val := (matchingKernelUpperSlice_not_mem_iff n v).mp hv
  have hs := (matchingKernelHalfEquiv n).apply_symm_apply v
  cases h : (matchingKernelHalfEquiv n).symm v with
  | inl k =>
      rw [h] at hs
      have hsval := congrArg Fin.val hs
      simp [matchingKernelHalfEquiv] at hsval
      omega
  | inr k =>
      simpa [matchingKernelUpperIndex, h, matchingKernelUpperVertex] using hs

lemma matchingKernelLowerIndex_lowerVertex {n : ℕ} (hn : 0 < n)
    (k : Fin n) :
    matchingKernelLowerIndex n hn (matchingKernelLowerVertex n k) = k := by
  have hv := matchingKernelLowerIndex_spec hn
    (v := matchingKernelLowerVertex n k)
    ((matchingKernelLowerSlice_mem_iff n _).mpr
      (by simp [matchingKernelLowerVertex_val, k.isLt]))
  have hinj : Function.Injective (matchingKernelLowerVertex n) := by
    intro a b h
    have hs := congrArg (matchingKernelHalfEquiv n).symm h
    simpa [matchingKernelLowerVertex] using hs
  exact hinj hv

lemma matchingKernelUpperIndex_upperVertex {n : ℕ} (hn : 0 < n)
    (k : Fin n) :
    matchingKernelUpperIndex n hn (matchingKernelUpperVertex n k) = k := by
  have hv := matchingKernelUpperIndex_spec hn
    (v := matchingKernelUpperVertex n k)
    ((matchingKernelUpperSlice_not_mem_iff n _).mpr
      (by simp [matchingKernelUpperVertex_val]))
  have hinj : Function.Injective (matchingKernelUpperVertex n) := by
    intro a b h
    have hs := congrArg (matchingKernelHalfEquiv n).symm h
    simpa [matchingKernelUpperVertex] using hs
  exact hinj hv

/-- The canonical perfect matching with edges `{p k, n + r k}`, joining the lower vertex `p k` to
the upper vertex `n + r k`, for permutations `p, r` of `Fin n`. -/
def matchingKernelCanonicalMatching {n : ℕ}
    (p r : Equiv.Perm (Fin n)) : PerfectMatching n :=
  { left := fun k => matchingKernelLowerVertex n (p k)
    right := fun k => matchingKernelUpperVertex n (r k)
    left_lt_right := by
      intro k
      change (matchingKernelLowerVertex n (p k)).val <
        (matchingKernelUpperVertex n (r k)).val
      rw [matchingKernelLowerVertex_val, matchingKernelUpperVertex_val]
      omega
    vertices_injective := by
      intro a b h
      cases a with
      | inl k =>
          cases b with
          | inl l =>
              have hp : p k = p l := by
                apply Fin.ext
                simpa [matchingKernelLowerVertex_val] using congrArg Fin.val h
              have hkl : k = l := p.injective hp
              cases hkl
              rfl
          | inr l =>
              have hval := congrArg Fin.val h
              simp [matchingKernelLowerVertex_val, matchingKernelUpperVertex_val] at hval
              omega
      | inr k =>
          cases b with
          | inl l =>
              have hval := congrArg Fin.val h
              simp [matchingKernelLowerVertex_val, matchingKernelUpperVertex_val] at hval
              omega
          | inr l =>
              have hr : r k = r l := by
                apply Fin.ext
                simpa [matchingKernelUpperVertex_val] using congrArg Fin.val h
              have hkl : k = l := r.injective hr
              cases hkl
              rfl
    vertices_surjective := by
      intro v
      obtain ⟨s, hs⟩ := (matchingKernelHalfEquiv n).surjective v
      cases s with
      | inl k =>
          refine ⟨Sum.inl (p.symm k), ?_⟩
          simpa [matchingKernelLowerVertex, matchingKernelLowerVertex_val] using hs
      | inr k =>
          refine ⟨Sum.inr (r.symm k), ?_⟩
          simpa [matchingKernelUpperVertex, matchingKernelUpperVertex_val] using hs }

lemma matchingKernelCanonicalMatching_completion {n : ℕ}
    (p r : Equiv.Perm (Fin n)) :
    matchingCompletion (matchingKernelCanonicalMatching p r) (fun _ => true) =
      matchingKernelLowerSlice n := by
  apply Subtype.ext
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨k, -, hk⟩
    rw [matchingKernelLowerSlice_mem_iff]
    have hsel : matchingSelectedVertex (matchingKernelCanonicalMatching p r)
        (fun _ => true) k = matchingKernelLowerVertex n (p k) := by
      simp [matchingSelectedVertex, matchingKernelCanonicalMatching]
    rw [hsel] at hk
    rw [← hk]
    change (matchingKernelLowerVertex n (p k)).val < n
    rw [matchingKernelLowerVertex_val]
    exact (p k).isLt
  · intro hv
    rw [matchingKernelLowerSlice_mem_iff] at hv
    apply Finset.mem_image.mpr
    refine ⟨p.symm ⟨v.val, hv⟩, Finset.mem_univ _, ?_⟩
    have hsel : matchingSelectedVertex (matchingKernelCanonicalMatching p r)
        (fun _ => true) (p.symm ⟨v.val, hv⟩) =
        matchingKernelLowerVertex n (p (p.symm ⟨v.val, hv⟩)) := by
      simp [matchingSelectedVertex, matchingKernelCanonicalMatching]
    rw [hsel]
    apply Fin.ext
    simp [matchingKernelLowerVertex_val]

/-- For `(M, b)` in the completion fiber of the lower slice, the permutation `k ↦` index of the
left endpoint of edge `k` (a lower vertex). -/
noncomputable def matchingKernelCanonicalLeftPerm {n : ℕ} (hn : 0 < n)
    (q : matchingCompletionFiber (matchingKernelLowerSlice n)) :
    Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun k =>
    matchingKernelLowerIndex n hn (q.1.1.left k)
  have hinj : Function.Injective f := by
    intro k l h
    change matchingKernelLowerIndex n hn (q.1.1.left k) =
      matchingKernelLowerIndex n hn (q.1.1.left l) at h
    have hleft : q.1.1.left k = q.1.1.left l := by
      calc
        q.1.1.left k = matchingKernelLowerVertex n
            (matchingKernelLowerIndex n hn (q.1.1.left k)) :=
          (matchingKernelLowerIndex_spec hn
            (matchingKernelCanonicalFiber_left_mem k)).symm
        _ = matchingKernelLowerVertex n
            (matchingKernelLowerIndex n hn (q.1.1.left l)) := congrArg _ h
        _ = q.1.1.left l := matchingKernelLowerIndex_spec hn
          (matchingKernelCanonicalFiber_left_mem l)
    have hs : (Sum.inl k : Fin n ⊕ Fin n) = Sum.inl l :=
      q.1.1.vertices_injective hleft
    exact Sum.inl.inj hs
  exact Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- For `(M, b)` in the completion fiber of the lower slice, the permutation `k ↦` index of the
right endpoint of edge `k` (an upper vertex). -/
noncomputable def matchingKernelCanonicalRightPerm {n : ℕ} (hn : 0 < n)
    (q : matchingCompletionFiber (matchingKernelLowerSlice n)) :
    Equiv.Perm (Fin n) := by
  let f : Fin n → Fin n := fun k =>
    matchingKernelUpperIndex n hn (q.1.1.right k)
  have hinj : Function.Injective f := by
    intro k l h
    change matchingKernelUpperIndex n hn (q.1.1.right k) =
      matchingKernelUpperIndex n hn (q.1.1.right l) at h
    have hright : q.1.1.right k = q.1.1.right l := by
      calc
        q.1.1.right k = matchingKernelUpperVertex n
            (matchingKernelUpperIndex n hn (q.1.1.right k)) :=
          (matchingKernelUpperIndex_spec hn
            (matchingKernelCanonicalFiber_right_not_mem k)).symm
        _ = matchingKernelUpperVertex n
            (matchingKernelUpperIndex n hn (q.1.1.right l)) := congrArg _ h
        _ = q.1.1.right l := matchingKernelUpperIndex_spec hn
          (matchingKernelCanonicalFiber_right_not_mem l)
    have hs : (Sum.inr k : Fin n ⊕ Fin n) = Sum.inr l :=
      q.1.1.vertices_injective hright
    exact Sum.inr.inj hs
  exact Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

/-- The completion fiber of the lower slice is in bijection with pairs of permutations of `Fin n`,
through the canonical matchings (with all left endpoints selected). -/
def matchingKernelCanonicalFiberEquiv {n : ℕ} (hn : 0 < n) :
    matchingCompletionFiber (matchingKernelLowerSlice n) ≃
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  { toFun := fun q =>
      (matchingKernelCanonicalLeftPerm hn q, matchingKernelCanonicalRightPerm hn q)
    invFun := fun pr =>
      ⟨(matchingKernelCanonicalMatching pr.1 pr.2, fun _ => true), by
        rw [matchingKernelCanonicalMatching_completion]⟩
    left_inv := by
      intro q
      apply Subtype.ext
      apply Prod.ext
      · let M := matchingKernelCanonicalMatching
          (matchingKernelCanonicalLeftPerm hn q)
          (matchingKernelCanonicalRightPerm hn q)
        let N := q.1.1
        have hleft : M.left = N.left := by
          dsimp [M, N]
          funext k
          simp only [matchingKernelCanonicalMatching]
          rw [show matchingKernelCanonicalLeftPerm hn q k =
            matchingKernelLowerIndex n hn (q.1.1.left k) by rfl]
          exact matchingKernelLowerIndex_spec hn
            (matchingKernelCanonicalFiber_left_mem (q := q) k)
        have hright : M.right = N.right := by
          dsimp [M, N]
          funext k
          simp only [matchingKernelCanonicalMatching]
          rw [show matchingKernelCanonicalRightPerm hn q k =
            matchingKernelUpperIndex n hn (q.1.1.right k) by rfl]
          exact matchingKernelUpperIndex_spec hn
            (matchingKernelCanonicalFiber_right_not_mem (q := q) k)
        have matching_ext : ∀ {A B : PerfectMatching n},
            A.left = B.left → A.right = B.right → A = B := by
          intro A B hA hB
          cases A with
          | mk left right hlt hin hsur =>
              cases B with
              | mk left' right' hlt' hin' hsur' =>
                  simp only [PerfectMatching.mk.injEq]
                  exact ⟨hA, hB⟩
        exact matching_ext hleft hright
      · funext k
        simpa using (matchingKernelCanonicalFiber_bit_true (q := q) k).symm
    right_inv := by
      intro pr
      apply Prod.ext
      · apply Equiv.ext
        intro k
        change matchingKernelLowerIndex n hn
          ((matchingKernelCanonicalMatching pr.1 pr.2).left k) = pr.1 k
        change matchingKernelLowerIndex n hn
          (matchingKernelLowerVertex n (pr.1 k)) = pr.1 k
        exact matchingKernelLowerIndex_lowerVertex hn (pr.1 k)
      · apply Equiv.ext
        intro k
        change matchingKernelUpperIndex n hn
          ((matchingKernelCanonicalMatching pr.1 pr.2).right k) = pr.2 k
        change matchingKernelUpperIndex n hn
          (matchingKernelUpperVertex n (pr.2 k)) = pr.2 k
        exact matchingKernelUpperIndex_upperVertex hn (pr.2 k) }

lemma matchingKernelCanonicalFiber_card {n : ℕ} (hn : 0 < n) :
    Fintype.card (matchingCompletionFiber (matchingKernelLowerSlice n)) =
      Nat.factorial n * Nat.factorial n := by
  rw [Fintype.card_congr (matchingKernelCanonicalFiberEquiv hn)]
  rw [Fintype.card_prod, Fintype.card_perm]
  simp

lemma matchingKernelFiber_card {n : ℕ} (hn : 0 < n)
    (S : Slice (2 * n) n) :
    Fintype.card (matchingCompletionFiber S) = Nat.factorial n * Nat.factorial n := by
  calc
    Fintype.card (matchingCompletionFiber S) =
        Fintype.card (matchingCompletionFiber (matchingKernelLowerSlice n)) :=
      matchingCompletionFiber_card_eq S (matchingKernelLowerSlice n)
    _ = Nat.factorial n * Nat.factorial n := matchingKernelCanonicalFiber_card hn

/-- The indices `k` whose lower vertex `k` lies in `T`. -/
def matchingKernelTargetLowerIndices {n : ℕ}
    (T : Slice (2 * n) n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => matchingKernelLowerVertex n k ∈ T.1)

/-- The indices `k` whose upper vertex `n + k` lies in `T`. -/
def matchingKernelTargetUpperIndices {n : ℕ}
    (T : Slice (2 * n) n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => matchingKernelUpperVertex n k ∈ T.1)

lemma matchingKernelTargetLower_image {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    (matchingKernelTargetLowerIndices T).image (matchingKernelLowerVertex n) =
      T.1 ∩ (matchingKernelLowerSlice n).1 := by
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, hkv⟩
    have hT : matchingKernelLowerVertex n k ∈ T.1 :=
      (Finset.mem_filter.mp hk).2
    have hL : matchingKernelLowerVertex n k ∈
        (matchingKernelLowerSlice n).1 :=
      (matchingKernelLowerSlice_mem_iff n _).mpr (by
        simp [matchingKernelLowerVertex_val, k.isLt])
    rw [← hkv]
    exact Finset.mem_inter.mpr ⟨hT, hL⟩
  · intro hv
    have hL := (Finset.mem_inter.mp hv).2
    let k := matchingKernelLowerIndex n hn v
    have hkv : matchingKernelLowerVertex n k = v :=
      matchingKernelLowerIndex_spec hn hL
    apply Finset.mem_image.mpr
    refine ⟨k, ?_, hkv⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hkv]
    exact (Finset.mem_inter.mp hv).1

lemma matchingKernelTargetUpper_image {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    (matchingKernelTargetUpperIndices T).image (matchingKernelUpperVertex n) =
      T.1 \ (matchingKernelLowerSlice n).1 := by
  ext v
  constructor
  · intro hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, hkv⟩
    have hT : matchingKernelUpperVertex n k ∈ T.1 :=
      (Finset.mem_filter.mp hk).2
    have hnot : matchingKernelUpperVertex n k ∉
        (matchingKernelLowerSlice n).1 :=
      (matchingKernelUpperSlice_not_mem_iff n _).mpr (by
        simp [matchingKernelUpperVertex_val])
    rw [← hkv]
    exact Finset.mem_sdiff.mpr ⟨hT, hnot⟩
  · intro hv
    have hnot := (Finset.mem_sdiff.mp hv).2
    let k := matchingKernelUpperIndex n hn v
    have hkv : matchingKernelUpperVertex n k = v :=
      matchingKernelUpperIndex_spec hn hnot
    apply Finset.mem_image.mpr
    refine ⟨k, ?_, hkv⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hkv]
    exact (Finset.mem_sdiff.mp hv).1

lemma matchingKernelTargetUpper_card_eq_sourceDiff {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    (matchingKernelTargetUpperIndices T).card =
      ((matchingKernelLowerSlice n).1 \ T.1).card := by
  classical
  have hLcard : (matchingKernelLowerSlice n).1.card = n :=
    (matchingKernelLowerSlice n).2
  have hTcard : T.1.card = n := T.2
  have hupper :
      (matchingKernelTargetUpperIndices T).card =
        (T.1 \ (matchingKernelLowerSlice n).1).card := by
    have hinj : Function.Injective (matchingKernelUpperVertex n) := by
      intro k l h
      apply Fin.ext
      simpa [matchingKernelUpperVertex_val] using congrArg Fin.val h
    have hcard := congrArg Finset.card (matchingKernelTargetUpper_image hn T)
    rw [Finset.card_image_of_injective _ hinj] at hcard
    exact hcard
  have hlower :
      (matchingKernelTargetLowerIndices T).card =
        (T.1 ∩ (matchingKernelLowerSlice n).1).card := by
    have hinj : Function.Injective (matchingKernelLowerVertex n) := by
      intro k l h
      apply Fin.ext
      simpa [matchingKernelLowerVertex_val] using congrArg Fin.val h
    have hcard := congrArg Finset.card (matchingKernelTargetLower_image hn T)
    rw [Finset.card_image_of_injective _ hinj] at hcard
    exact hcard
  have hTsplit := Finset.card_sdiff_add_card_inter T
    (matchingKernelLowerSlice n).1
  have hLsplit := Finset.card_sdiff_add_card_inter
    (matchingKernelLowerSlice n).1 T.1
  have hinter :
      (T.1 ∩ (matchingKernelLowerSlice n).1).card =
        ((matchingKernelLowerSlice n).1 ∩ T.1).card := by
    rw [Finset.inter_comm]
  omega

/-- For the canonical matching with edges `{p k, n + r k}`, the completion at `y` is `T` exactly
when `y k` selects the lower endpoint `p k` precisely when it lies in `T`, and the upper endpoint
`n + r k` precisely when that lies in `T` (`canonicalCompletion_eq_target_iff`). Counting these
events gives `n! * Δ! * (n - Δ)!`, where `Δ = |S \ T|` for the lower slice `S`. -/

def canonicalTargetAgreement {n : ℕ} (T : Slice (2 * n) n)
    (p r : Equiv.Perm (Fin n)) (y : BooleanCube n) : Prop :=
  (∀ k, y k = true ↔ p k ∈ matchingKernelTargetLowerIndices T) ∧
    (∀ k, y k = false ↔ r k ∈ matchingKernelTargetUpperIndices T)

lemma canonicalCompletion_eq_target_iff {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) (p r : Equiv.Perm (Fin n)) (y : BooleanCube n) :
    matchingCompletion (matchingKernelCanonicalMatching p r) y = T ↔
      canonicalTargetAgreement T p r y := by
  constructor
  · intro h
    constructor
    · intro k
      have hleft := matchingCompletion_mem_left_iff
        (matchingKernelCanonicalMatching p r) y k
      have hT :
          matchingKernelLowerVertex n (p k) ∈ T.1 ↔ y k = true := by
        calc
          matchingKernelLowerVertex n (p k) ∈ T.1 ↔
              (matchingKernelCanonicalMatching p r).left k ∈ T.1 := by
                rfl
          _ ↔ (matchingKernelCanonicalMatching p r).left k ∈
              (matchingCompletion (matchingKernelCanonicalMatching p r) y).1 := by
                rw [congrArg Subtype.val h]
          _ ↔ y k = true := hleft
      simpa [matchingKernelTargetLowerIndices] using hT.symm
    · intro k
      have hright := matchingCompletion_mem_right_iff
        (matchingKernelCanonicalMatching p r) y k
      have hT :
          matchingKernelUpperVertex n (r k) ∈ T.1 ↔ y k = false := by
        calc
          matchingKernelUpperVertex n (r k) ∈ T.1 ↔
              (matchingKernelCanonicalMatching p r).right k ∈ T.1 := by
                rfl
          _ ↔ (matchingKernelCanonicalMatching p r).right k ∈
              (matchingCompletion (matchingKernelCanonicalMatching p r) y).1 := by
                rw [congrArg Subtype.val h]
          _ ↔ y k = false := hright
      simpa [matchingKernelTargetUpperIndices] using hT.symm
  · rintro ⟨hleft, hright⟩
    apply Subtype.ext
    ext v
    by_cases hvL : v ∈ (matchingKernelLowerSlice n).1
    · let i := matchingKernelLowerIndex n hn v
      have hvi : matchingKernelLowerVertex n i = v :=
        matchingKernelLowerIndex_spec hn hvL
      have htarget : v ∈ T.1 ↔ i ∈ matchingKernelTargetLowerIndices T := by
        rw [← hvi]
        simp [matchingKernelTargetLowerIndices]
      have hsource : v ∈
          (matchingCompletion (matchingKernelCanonicalMatching p r) y).1 ↔
          y (p.symm i) = true := by
        rw [← hvi]
        have hmem := matchingCompletion_mem_left_iff
          (matchingKernelCanonicalMatching p r) y (p.symm i)
        simpa [matchingKernelCanonicalMatching] using hmem
      rw [hsource, htarget]
      simpa using (hleft (p.symm i))
    · let i := matchingKernelUpperIndex n hn v
      have hvi : matchingKernelUpperVertex n i = v :=
        matchingKernelUpperIndex_spec hn hvL
      have htarget : v ∈ T.1 ↔ i ∈ matchingKernelTargetUpperIndices T := by
        rw [← hvi]
        simp [matchingKernelTargetUpperIndices]
      have hsource : v ∈
          (matchingCompletion (matchingKernelCanonicalMatching p r) y).1 ↔
          y (r.symm i) = false := by
        rw [← hvi]
        have hmem := matchingCompletion_mem_right_iff
          (matchingKernelCanonicalMatching p r) y (r.symm i)
        simpa [matchingKernelCanonicalMatching] using hmem
      rw [hsource, htarget]
      simpa using (hright (r.symm i))

/-- The edges `k` of the canonical matching whose lower endpoint `p k` is not in `T`; for the
completion to be `T` these edges must select their upper endpoint. -/
def canonicalRightSourceIndices {n : ℕ} (T : Slice (2 * n) n)
    (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter
    (fun k => p k ∉ matchingKernelTargetLowerIndices T)

lemma canonicalRightSourceIndices_image {n : ℕ} (T : Slice (2 * n) n)
    (p : Equiv.Perm (Fin n)) :
    (canonicalRightSourceIndices T p).image p =
      (matchingKernelTargetLowerIndices T)ᶜ := by
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hknot : p k ∉ matchingKernelTargetLowerIndices T :=
      (Finset.mem_filter.mp hk).2
    simpa using hknot
  · intro hj
    have hjnot : j ∉ matchingKernelTargetLowerIndices T := by
      simpa using hj
    obtain ⟨k, hkp⟩ := p.surjective j
    apply Finset.mem_image.mpr
    refine ⟨k, ?_, hkp⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa [hkp] using hjnot⟩

lemma canonicalRightSourceIndices_card {n : ℕ} (T : Slice (2 * n) n)
    (p : Equiv.Perm (Fin n)) :
    (canonicalRightSourceIndices T p).card =
      n - (matchingKernelTargetLowerIndices T).card := by
  have hcard := congrArg Finset.card
    (canonicalRightSourceIndices_image T p)
  rw [Finset.card_image_of_injective _ p.injective] at hcard
  simpa [Finset.card_compl, Fintype.card_fin] using hcard

lemma matchingKernelTargetLower_card {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    (matchingKernelTargetLowerIndices T).card =
      (T.1 ∩ (matchingKernelLowerSlice n).1).card := by
  have hinj : Function.Injective (matchingKernelLowerVertex n) := by
    intro k l h
    apply Fin.ext
    simpa [matchingKernelLowerVertex_val] using congrArg Fin.val h
  have hcard := congrArg Finset.card (matchingKernelTargetLower_image hn T)
  rw [Finset.card_image_of_injective _ hinj] at hcard
  exact hcard

lemma matchingKernelTargetUpper_card_eq_compl_lower_card {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    (matchingKernelTargetUpperIndices T).card =
      n - (matchingKernelTargetLowerIndices T).card := by
  have hupper := matchingKernelTargetUpper_card_eq_sourceDiff hn T
  have hLcard : (matchingKernelLowerSlice n).1.card = n :=
    (matchingKernelLowerSlice n).2
  have hsplit := Finset.card_sdiff_add_card_inter
    (matchingKernelLowerSlice n).1 T.1
  have hA := matchingKernelTargetLower_card hn T
  have hinter :
      (T.1 ∩ (matchingKernelLowerSlice n).1).card =
        ((matchingKernelLowerSlice n).1 ∩ T.1).card := by
    rw [Finset.inter_comm]
  omega

lemma canonicalRightSourceIndices_card_eq_targetUpper {n : ℕ}
    (hn : 0 < n) (T : Slice (2 * n) n) (p : Equiv.Perm (Fin n)) :
    (canonicalRightSourceIndices T p).card =
      (matchingKernelTargetUpperIndices T).card := by
  rw [canonicalRightSourceIndices_card, matchingKernelTargetUpper_card_eq_compl_lower_card
    hn T]

/-- The pairs `((M, b), y)`, with `(M, b)` in the completion fiber of the lower slice and `y` a cube
point, whose completion `matchingCompletion M y` is `T`. -/
def canonicalEventFiber {n : ℕ} (T : Slice (2 * n) n) :=
  {q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n //
    matchingCompletion q.1.val.1 q.2 = T}

noncomputable instance canonicalEventFiber_fintype {n : ℕ}
    (T : Slice (2 * n) n) : Fintype (canonicalEventFiber T) := by
  unfold canonicalEventFiber
  infer_instance

/-- The pairs `(p, r)` of permutations such that `r` maps `canonicalRightSourceIndices T p` onto the
upper indices of `T`. `canonicalEventEquivSigma` identifies it with `canonicalEventFiber T`. -/
def canonicalEventSigma {n : ℕ} (T : Slice (2 * n) n) :=
  Σ p : Equiv.Perm (Fin n),
    finsetPermImageFiber (canonicalRightSourceIndices T p)
      (matchingKernelTargetUpperIndices T)

noncomputable instance canonicalEventSigma_fintype {n : ℕ}
    (T : Slice (2 * n) n) : Fintype (canonicalEventSigma T) := by
  unfold canonicalEventSigma
  infer_instance

lemma mem_image_perm_iff {n : ℕ} (U : Finset (Fin n))
    (p : Equiv.Perm (Fin n)) (k : Fin n) :
    p k ∈ U.image p ↔ k ∈ U := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, hp⟩
    have hkj : j = k := p.injective hp
    simpa [hkj] using hj
  · intro hk
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩

lemma canonicalRightPerm_image_of_event {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) (p r : Equiv.Perm (Fin n)) (y : BooleanCube n)
    (h : matchingCompletion (matchingKernelCanonicalMatching p r) y = T) :
    (canonicalRightSourceIndices T p).image r =
      matchingKernelTargetUpperIndices T := by
  have hagree := (canonicalCompletion_eq_target_iff hn T p r y).mp h
  ext j
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, hr⟩
    have hknot : p k ∉ matchingKernelTargetLowerIndices T :=
      (Finset.mem_filter.mp hk).2
    have hy : y k = false := by
      cases hyk : y k with
      | false => rfl
      | true => exact (hknot ((hagree.1 k).mp hyk)).elim
    have hright : r k ∈ matchingKernelTargetUpperIndices T :=
      (hagree.2 k).mp hy
    rw [← hr]
    exact hright
  · intro hj
    let k : Fin n := r.symm j
    have hrj : r k ∈ matchingKernelTargetUpperIndices T := by
      simpa [k] using hj
    have hy : y k = false := (hagree.2 k).mpr hrj
    have hknot : p k ∉ matchingKernelTargetLowerIndices T := by
      intro hk
      have hytrue : y k = true := (hagree.1 k).mpr hk
      cases hy.symm.trans hytrue
    apply Finset.mem_image.mpr
    refine ⟨k, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hknot⟩
    · simp [k]

/-- The cube point selecting, on edge `k` of the canonical matching, the lower endpoint `p k`
exactly when it lies in `T`. -/
def canonicalCube {n : ℕ} (T : Slice (2 * n) n)
    (p : Equiv.Perm (Fin n)) : BooleanCube n :=
  fun k => if p k ∈ matchingKernelTargetLowerIndices T then true else false

lemma canonicalCube_agreement {n : ℕ}
    (T : Slice (2 * n) n) (p : Equiv.Perm (Fin n))
    (r : finsetPermImageFiber (canonicalRightSourceIndices T p)
      (matchingKernelTargetUpperIndices T)) :
    canonicalTargetAgreement T p r.1 (canonicalCube T p) := by
  constructor
  · intro k
    simp [canonicalCube]
  · intro k
    have hmem : r.1 k ∈ matchingKernelTargetUpperIndices T ↔
        k ∈ canonicalRightSourceIndices T p := by
      calc
        r.1 k ∈ matchingKernelTargetUpperIndices T ↔
            r.1 k ∈ (canonicalRightSourceIndices T p).image r.1 := by
              rw [r.2]
        _ ↔ k ∈ canonicalRightSourceIndices T p :=
          mem_image_perm_iff _ r.1 k
    have hu : k ∈ canonicalRightSourceIndices T p ↔
        p k ∉ matchingKernelTargetLowerIndices T := by
      simp [canonicalRightSourceIndices]
    have hfalse : canonicalCube T p k = false ↔
        p k ∉ matchingKernelTargetLowerIndices T := by
      by_cases hk : p k ∈ matchingKernelTargetLowerIndices T <;>
        simp [canonicalCube, hk]
    exact hfalse.trans (hu.symm.trans hmem.symm)

/-- The forward map of `canonicalEventEquivSigma`. -/
noncomputable def canonicalEventToSigma {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) : canonicalEventFiber T → canonicalEventSigma T :=
  fun q => by
    let e := matchingKernelCanonicalFiberEquiv hn
    let pr := e q.1.1
    have hmatch : matchingKernelCanonicalMatching pr.1 pr.2 = q.1.1.val.1 := by
      have heq := e.left_inv q.1.1
      exact congrArg (fun q' : matchingCompletionFiber (matchingKernelLowerSlice n) =>
        q'.val.1) heq
    have hcan : matchingCompletion (matchingKernelCanonicalMatching pr.1 pr.2)
        q.1.2 = T := by
      rw [hmatch]
      exact q.2
    exact ⟨pr.1, ⟨pr.2,
      canonicalRightPerm_image_of_event hn T pr.1 pr.2 q.1.2 hcan⟩⟩

/-- The inverse map of `canonicalEventEquivSigma`: `(p, r)` goes to the canonical matching of
`(p, r)` with cube point `canonicalCube T p`. -/
noncomputable def canonicalSigmaToEvent {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) : canonicalEventSigma T → canonicalEventFiber T :=
  fun z =>
    let p := z.1
    let r := z.2.1
    let y := canonicalCube T p
    let M : matchingCompletionFiber (matchingKernelLowerSlice n) :=
      ⟨(matchingKernelCanonicalMatching p r, fun _ => true), by
        rw [matchingKernelCanonicalMatching_completion]⟩
    ⟨(M, y), by
      change matchingCompletion (matchingKernelCanonicalMatching p r) y = T
      exact (canonicalCompletion_eq_target_iff hn T p r y).mpr
        (canonicalCube_agreement T p z.2)⟩

/-- The event fiber `canonicalEventFiber T` is in bijection with `canonicalEventSigma T`. -/
noncomputable def canonicalEventEquivSigma {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) : canonicalEventFiber T ≃ canonicalEventSigma T :=
  { toFun := canonicalEventToSigma hn T
    invFun := canonicalSigmaToEvent hn T
    left_inv := by
      intro q
      let e := matchingKernelCanonicalFiberEquiv hn
      let pr := e q.1.1
      have hagree := (canonicalCompletion_eq_target_iff hn T pr.1 pr.2
        q.1.2).mp (by
          have hmatch : matchingKernelCanonicalMatching pr.1 pr.2 = q.1.1.val.1 := by
            have heq := e.left_inv q.1.1
            exact congrArg (fun q' : matchingCompletionFiber
              (matchingKernelLowerSlice n) => q'.val.1) heq
          rw [hmatch]
          exact q.2)
      have hy : q.1.2 = canonicalCube T pr.1 := by
        funext k
        by_cases hk : pr.1 k ∈ matchingKernelTargetLowerIndices T
        · rw [show canonicalCube T pr.1 k = true by simp [canonicalCube, hk]]
          exact (hagree.1 k).mpr hk
        · rw [show canonicalCube T pr.1 k = false by simp [canonicalCube, hk]]
          cases hv : q.1.2 k with
          | false => rfl
          | true => exact (hk ((hagree.1 k).mp hv)).elim
      apply Subtype.ext
      apply Prod.ext
      · apply e.injective
        change e (e.symm pr) = pr
        exact e.apply_symm_apply pr
      · exact hy.symm
    right_inv := by
      intro z
      have hfst :
          (canonicalEventToSigma hn T (canonicalSigmaToEvent hn T z)).1 = z.1 := by
        change ((matchingKernelCanonicalFiberEquiv hn)
            ((matchingKernelCanonicalFiberEquiv hn).symm (z.1, z.2.1))).1 = z.1
        exact congrArg Prod.fst
          ((matchingKernelCanonicalFiberEquiv hn).apply_symm_apply
            (z.1, z.2.1))
      have hperm :
          (canonicalEventToSigma hn T (canonicalSigmaToEvent hn T z)).2.1 = z.2.1 := by
        change ((matchingKernelCanonicalFiberEquiv hn)
            ((matchingKernelCanonicalFiberEquiv hn).symm (z.1, z.2.1))).2 = z.2.1
        exact congrArg Prod.snd
          ((matchingKernelCanonicalFiberEquiv hn).apply_symm_apply
            (z.1, z.2.1))
      exact Sigma.subtype_ext hfst hperm }

lemma canonicalEventFiber_card {n : ℕ} (hn : 0 < n)
    (T : Slice (2 * n) n) :
    Fintype.card (canonicalEventFiber T) =
      Nat.factorial n * Nat.factorial
          ((matchingKernelLowerSlice n).1 \ T.1).card *
        Nat.factorial (n - ((matchingKernelLowerSlice n).1 \ T.1).card) := by
  classical
  rw [Fintype.card_congr (canonicalEventEquivSigma hn T)]
  change Fintype.card
      (Σ p : Equiv.Perm (Fin n),
        finsetPermImageFiber (canonicalRightSourceIndices T p)
          (matchingKernelTargetUpperIndices T)) = _
  rw [Fintype.card_sigma]
  calc
    (∑ p : Equiv.Perm (Fin n),
        Fintype.card
          (finsetPermImageFiber (canonicalRightSourceIndices T p)
            (matchingKernelTargetUpperIndices T))) =
        ∑ _p : Equiv.Perm (Fin n),
          Nat.factorial (matchingKernelTargetUpperIndices T).card *
            Nat.factorial (n - (matchingKernelTargetUpperIndices T).card) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hcard := canonicalRightSourceIndices_card_eq_targetUpper hn T p
      rw [finsetPermImageFiber_card _ _ hcard, hcard]
    _ = Fintype.card (Equiv.Perm (Fin n)) *
          (Nat.factorial (matchingKernelTargetUpperIndices T).card *
            Nat.factorial (n - (matchingKernelTargetUpperIndices T).card)) := by
      rw [Finset.sum_const]
      simp [Finset.card_univ]
    _ = Nat.factorial n * Nat.factorial
          (matchingKernelTargetUpperIndices T).card *
        Nat.factorial (n - (matchingKernelTargetUpperIndices T).card) := by
      simp [Fintype.card_perm, Fintype.card_fin, Nat.mul_assoc]
    _ = Nat.factorial n * Nat.factorial
          ((matchingKernelLowerSlice n).1 \ T.1).card *
        Nat.factorial (n - ((matchingKernelLowerSlice n).1 \ T.1).card) := by
      rw [matchingKernelTargetUpper_card_eq_sourceDiff hn T]

/-- A coordinate permutation `σ` carrying `S` to `S'` induces a bijection between the completion
fiber of `S` times the cube and that of `S'` times the cube. -/
noncomputable def eventProductTransportEquiv {n : ℕ}
    {S S' : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hS : S.1.image σ = S'.1)
    (hSinv : S'.1.image σ.symm = S.1) :
    (matchingCompletionFiber S × BooleanCube n) ≃
      (matchingCompletionFiber S' × BooleanCube n) := by
  let fiberEquiv := matchingCompletionFiberTransport_equiv σ hS hSinv
  refine
    { toFun := fun q =>
        (fiberEquiv q.1, matchingTransportCube q.1.val.1 σ q.2)
      invFun := fun q =>
        (fiberEquiv.symm q.1,
          matchingTransportCube q.1.val.1 σ.symm q.2)
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    apply Prod.ext
    · simp [fiberEquiv]
    · change matchingTransportCube (fiberEquiv q.1).val.1 σ.symm
        (matchingTransportCube q.1.val.1 σ q.2) = q.2
      have htransport : (fiberEquiv q.1).val.1 =
          matchingTransport q.1.val.1 σ := by
        rfl
      rw [htransport]
      exact matchingTransportCube_involutive q.1.val.1 σ q.2
  · intro q
    let q₀ := fiberEquiv.symm q.1
    have h0 : (fiberEquiv q₀).val.1 = q.1.val.1 := by
      exact congrArg (fun z : matchingCompletionFiber S' => z.val.1)
        (fiberEquiv.apply_symm_apply q.1)
    have htransport : matchingTransport q₀.val.1 σ = q.1.val.1 := by
      have htransport' : (fiberEquiv q₀).val.1 =
          matchingTransport q₀.val.1 σ := by
        rfl
      exact htransport'.symm.trans h0
    have hq₀ : matchingTransport q.1.val.1 σ.symm = q₀.val.1 := by
      calc
        matchingTransport q.1.val.1 σ.symm =
            matchingTransport (matchingTransport q₀.val.1 σ) σ.symm := by
              rw [htransport]
        _ = q₀.val.1 := matchingTransport_involutive q₀.val.1 σ
    apply Prod.ext
    · simp [fiberEquiv]
    · change matchingTransportCube q₀.val.1 σ
        (matchingTransportCube q.1.val.1 σ.symm q.2) = q.2
      rw [← hq₀]
      exact matchingTransportCube_involutive q.1.val.1 σ.symm q.2

/-- The restriction of `eventProductTransportEquiv σ` to the events whose completion is `T`,
resp. `T'`, for `σ` carrying `S` to `S'` and `T` to `T'`. It shows that the event counts, and hence
the kernel, are invariant under coordinate permutations (`event_card_transport`). -/
noncomputable def eventTransportEquiv {n : ℕ}
    {S T S' T' : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hS : S.1.image σ = S'.1)
    (hSinv : S'.1.image σ.symm = S.1)
    (hT : T.1.image σ = T'.1)
    (hTinv : T'.1.image σ.symm = T.1) :
    {q : matchingCompletionFiber S × BooleanCube n //
      matchingCompletion q.1.val.1 q.2 = T} ≃
    {q : matchingCompletionFiber S' × BooleanCube n //
      matchingCompletion q.1.val.1 q.2 = T'} := by
  let qEquiv := eventProductTransportEquiv σ hS hSinv
  refine
    { toFun := fun q => ⟨qEquiv q.1, ?_⟩
      invFun := fun q => ⟨qEquiv.symm q.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change matchingCompletion (matchingTransport q.1.1.val.1 σ)
      (matchingTransportCube q.1.1.val.1 σ q.1.2) = T'
    apply Subtype.ext
    rw [matchingTransport_completion_image]
    rw [congrArg Subtype.val q.2]
    exact hT
  · change matchingCompletion (matchingTransport q.1.1.val.1 σ.symm)
      (matchingTransportCube q.1.1.val.1 σ.symm q.1.2) = T
    apply Subtype.ext
    rw [matchingTransport_completion_image]
    rw [congrArg Subtype.val q.2]
    exact hTinv
  · intro q
    apply Subtype.ext
    exact qEquiv.left_inv q.1
  · intro q
    apply Subtype.ext
    exact qEquiv.right_inv q.1

lemma event_card_transport {n : ℕ}
    {S T S' T' : Slice (2 * n) n}
    (σ : Fin (2 * n) ≃ Fin (2 * n))
    (hS : S.1.image σ = S'.1)
    (hSinv : S'.1.image σ.symm = S.1)
    (hT : T.1.image σ = T'.1)
    (hTinv : T'.1.image σ.symm = T.1) :
    Fintype.card
        {q : matchingCompletionFiber S × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T} =
      Fintype.card
        {q : matchingCompletionFiber S' × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T'} :=
  Fintype.card_congr (eventTransportEquiv σ hS hSinv hT hTinv)

lemma event_card_arbitrary {n : ℕ} (hn : 0 < n)
    (S T : Slice (2 * n) n) :
    Fintype.card
        {q : matchingCompletionFiber S × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T} =
      Nat.factorial n * Nat.factorial ((S.1 \ T.1).card) *
        Nat.factorial (n - (S.1 \ T.1).card) := by
  classical
  let S₀ := matchingKernelLowerSlice n
  obtain ⟨σ, hS, hSinv⟩ := exists_slice_vertexEquiv_image_eq S S₀
  have hTcard : (T.1.image σ).card = n := by
    rw [Finset.card_image_of_injective _ σ.injective]
    exact T.2
  let T' : Slice (2 * n) n := ⟨T.1.image σ, hTcard⟩
  have hT : T.1.image σ = T'.1 := by
    rfl
  have hTinv : T'.1.image σ.symm = T.1 := by
    change (T.1.image σ).image σ.symm = T.1
    rw [Finset.image_image]
    simp [Function.comp_def]
  have hdiff : (S.1 \ T.1).image σ = S₀.1 \ T'.1 := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, huv⟩
      have huS : u ∈ S.1 := (Finset.mem_sdiff.mp hu).1
      have huT : u ∉ T.1 := (Finset.mem_sdiff.mp hu).2
      have hvS : v ∈ S₀.1 := by
        rw [← hS]
        exact Finset.mem_image.mpr ⟨u, huS, huv⟩
      have hvT : v ∉ T'.1 := by
        intro hvT'
        have hvTimg : v ∈ T.1.image σ := by
          rw [hT]
          exact hvT'
        rcases Finset.mem_image.mp hvTimg with ⟨w, hw, hwv⟩
        have huw : u = w := σ.injective (huv.trans hwv.symm)
        exact huT (huw ▸ hw)
      exact Finset.mem_sdiff.mpr ⟨hvS, hvT⟩
    · intro hv
      have hvS : v ∈ S.1.image σ := by
        rw [hS]
        exact (Finset.mem_sdiff.mp hv).1
      rcases Finset.mem_image.mp hvS with ⟨u, huS, huv⟩
      have huT : u ∉ T.1 := by
        intro huT
        have hvT : v ∈ T'.1 := by
          rw [← hT]
          exact Finset.mem_image.mpr ⟨u, huT, huv⟩
        exact (Finset.mem_sdiff.mp hv).2 hvT
      exact Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huS, huT⟩, huv⟩
  have hdiffcard : (S.1 \ T.1).card = (S₀.1 \ T'.1).card := by
    have hcard := congrArg Finset.card hdiff
    rw [Finset.card_image_of_injective _ σ.injective] at hcard
    exact hcard
  calc
    Fintype.card
        {q : matchingCompletionFiber S × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T} =
        Fintype.card
        {q : matchingCompletionFiber S₀ × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T'} :=
      event_card_transport σ hS hSinv hT hTinv
    _ = Nat.factorial n * Nat.factorial (S₀.1 \ T'.1).card *
          Nat.factorial (n - (S₀.1 \ T'.1).card) := by
      simpa [canonicalEventFiber, S₀] using
        canonicalEventFiber_card hn T'
    _ = Nat.factorial n * Nat.factorial (S.1 \ T.1).card *
          Nat.factorial (n - (S.1 \ T.1).card) := by
      rw [← hdiffcard]

theorem matchingKernelEvent_card
    {n : ℕ} (hn : 0 < n) (S T : Slice (2 * n) n) :
    Fintype.card
        {q : matchingCompletionFiber S × BooleanCube n //
          matchingCompletion q.1.val.1 q.2 = T} =
      Nat.factorial n * Nat.factorial ((S.1 \ T.1).card) *
        Nat.factorial (n - (S.1 \ T.1).card) := by
  exact event_card_arbitrary hn S T

theorem matchingKernelWeight_eq_event_card_div
    {n : ℕ} (S T : Slice (2 * n) n) :
    matchingKernelWeight S T =
      (Fintype.card
          {q : matchingCompletionFiber S × BooleanCube n //
            matchingCompletion q.1.val.1 q.2 = T} : ℝ) /
        (Fintype.card (matchingCompletionFiber S × BooleanCube n) : ℝ) := by
  classical
  unfold matchingKernelWeight
  rw [Probability.avg_dite_indicator]
  rw [Fintype.card_subtype]

theorem matchingKernelWeight_eq_factorial
    {n : ℕ} (hn : 0 < n) (S T : Slice (2 * n) n) :
    matchingKernelWeight S T =
      (Nat.factorial n * Nat.factorial ((S.1 \ T.1).card) *
          Nat.factorial (n - (S.1 \ T.1).card) : ℝ) /
        ((Nat.factorial n * Nat.factorial n) * 2 ^ n) := by
  rw [matchingKernelWeight_eq_event_card_div]
  rw [matchingKernelEvent_card hn S T]
  rw [Fintype.card_prod, matchingKernelFiber_card hn S]
  have hcube : Fintype.card (BooleanCube n) = 2 ^ n := by
    simp [BooleanCube, Fintype.card_fin, Fintype.card_bool]
  rw [hcube]
  norm_num [Nat.cast_mul, Nat.cast_pow]

/-- The matching kernel in closed form: `K(S, T) = 1 / (2^n · C(n, |S \ T|))`. It depends on
`S` and `T` only through the disagreement radius `|S \ T|`, and is the normalized
even-parity Cayley weight of ABSS25. -/

theorem matchingKernelWeight_eq_choose
    {n : ℕ} (hn : 0 < n) (S T : Slice (2 * n) n) :
    matchingKernelWeight S T =
      1 / ((2 ^ n : ℕ) * Nat.choose n ((S.1 \ T.1).card) : ℝ) := by
  rw [matchingKernelWeight_eq_factorial hn S T]
  have hdiff_le : (S.1 \ T.1).card ≤ n := by
    have hcard := Finset.card_le_card (Finset.sdiff_subset :
      S.1 \ T.1 ⊆ S.1)
    simpa [S.property] using hcard
  have hchoose_pos : 0 < Nat.choose n ((S.1 \ T.1).card) :=
    Nat.choose_pos hdiff_le
  have hchoose :
      Nat.choose n ((S.1 \ T.1).card) *
          Nat.factorial ((S.1 \ T.1).card) *
          Nat.factorial (n - (S.1 \ T.1).card) =
        Nat.factorial n :=
    Nat.choose_mul_factorial_mul_factorial hdiff_le
  have hchooseR :
      (Nat.choose n ((S.1 \ T.1).card) : ℝ) *
          (Nat.factorial ((S.1 \ T.1).card) : ℝ) *
          (Nat.factorial (n - (S.1 \ T.1).card) : ℝ) =
        (Nat.factorial n : ℝ) := by
    exact_mod_cast hchoose
  have hdenom1 :
      (Nat.factorial n : ℝ) * Nat.factorial n * (2 : ℝ) ^ n ≠ 0 := by
    positivity
  have hdenom2 :
      ((2 ^ n : ℕ) : ℝ) * (Nat.choose n ((S.1 \ T.1).card) : ℝ) ≠ 0 := by
    positivity
  apply (div_eq_div_iff hdenom1 hdenom2).2
  calc
    (Nat.factorial n : ℝ) *
          (Nat.factorial ((S.1 \ T.1).card) : ℝ) *
          (Nat.factorial (n - (S.1 \ T.1).card) : ℝ) *
          (((2 ^ n : ℕ) : ℝ) * (Nat.choose n ((S.1 \ T.1).card) : ℝ))
        = (Nat.factorial n : ℝ) * (2 : ℝ) ^ n *
          ((Nat.choose n ((S.1 \ T.1).card) : ℝ) *
            (Nat.factorial ((S.1 \ T.1).card) : ℝ) *
            (Nat.factorial (n - (S.1 \ T.1).card) : ℝ)) := by
              norm_num [Nat.cast_pow]
              ring
    _ = (Nat.factorial n : ℝ) * (2 : ℝ) ^ n *
          (Nat.factorial n : ℝ) := by rw [hchooseR]
    _ = 1 * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) *
          (2 : ℝ) ^ n) := by ring

/-- The matching kernel as a linear operator `(K f)(S) = Σ_T K(S, T) f(T)` on functions on the
balanced slice. The closed form `matchingKernelWeight_eq_choose` shows it is self-adjoint
(`matchingKernelOperator_bilinear_symm`). -/

noncomputable def matchingKernelOperator
    {n : ℕ} :
    (Slice (2 * n) n → ℝ) →ₗ[ℝ] (Slice (2 * n) n → ℝ) where
  toFun f := fun S => ∑ T : Slice (2 * n) n, matchingKernelWeight S T * f T
  map_add' f g := by
    funext S
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      (∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (a * f T)) =
          ∑ T : Slice (2 * n) n,
            a * (matchingKernelWeight S T * f T) := by
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = a * ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * f T := by
        rw [Finset.mul_sum]

theorem matchingKernelOperator_apply_const
    {n : ℕ} (c : ℝ) (S : Slice (2 * n) n) :
    matchingKernelOperator (fun _ : Slice (2 * n) n => c) S = c := by
  simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (∑ T : Slice (2 * n) n, matchingKernelWeight S T * c) =
      (∑ T : Slice (2 * n) n, matchingKernelWeight S T) * c by
    rw [Finset.sum_mul]]
  rw [matchingKernelWeight_sum_eq_one]
  simp

/-- The row of the matching operator at the lower slice is the average of `f` over completions
of the matching-completion fiber of the lower slice, with an independent cube point. The
companion `matchingKernelOperator_lowerSlice_perm_avg` writes it as an average over two
independent permutations and a cube point, the form used in the ABSS25 eigenvalue
calculation. -/

lemma matchingKernelOperator_lowerSlice_avg
    {n : ℕ} (f : Slice (2 * n) n → ℝ) :
    matchingKernelOperator f (matchingKernelLowerSlice n) =
      Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
        f (matchingCompletion q.1.val.1 q.2)) := by
  classical
  simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (∑ T : Slice (2 * n) n,
        matchingKernelWeight (matchingKernelLowerSlice n) T * f T) =
        ∑ T : Slice (2 * n) n,
          Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) * f T) := by
      apply Finset.sum_congr rfl
      intro T hT
      have h :=
        (Probability.avg_mul_left (f T)
          (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0)).symm
      have h₁ :
          Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            f T * (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0)) =
          Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            if matchingCompletion q.1.val.1 q.2 = T then f T else 0) := by
        apply Probability.avg_eq_of_const
        intro q
        split <;> ring
      have h₂ :
          Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            if matchingCompletion q.1.val.1 q.2 = T then f T else 0) =
          Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
            (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) * f T) := by
        apply Probability.avg_eq_of_const
        intro q
        split <;> ring
      calc
        matchingKernelWeight (matchingKernelLowerSlice n) T * f T =
            Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
              if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) * f T := by
                rfl
        _ = f T * Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
              if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) := by ring
        _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
              f T * (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0)) := h
        _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
              if matchingCompletion q.1.val.1 q.2 = T then f T else 0) := h₁
        _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
              (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) * f T) := h₂
    _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
          ∑ T : Slice (2 * n) n,
            (if matchingCompletion q.1.val.1 q.2 = T then (1 : ℝ) else 0) * f T) :=
      (Probability.avg_sum_comm _).symm
    _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
          f (matchingCompletion q.1.val.1 q.2)) := by
      apply Probability.avg_eq_of_const
      intro q
      simp

lemma matchingKernelOperator_lowerSlice_perm_avg
    {n : ℕ} (hn : 0 < n) (f : Slice (2 * n) n → ℝ) :
    matchingKernelOperator f (matchingKernelLowerSlice n) =
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        Probability.avg (fun b : BooleanCube n =>
          f (matchingCompletion (matchingKernelCanonicalMatching pr.1 pr.2) b))) := by
  let e₀ := matchingKernelCanonicalFiberEquiv hn
  let e := Equiv.prodCongr e₀ (Equiv.refl (BooleanCube n))
  have htransport :
      Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
        f (matchingCompletion q.1.val.1 q.2)) =
      Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
        f (matchingCompletion
          (matchingKernelCanonicalMatching (e₀ q.1).1 (e₀ q.1).2) q.2)) := by
    apply Probability.avg_eq_of_const
    intro q
    have heq := e₀.left_inv q.1
    have hmatch :
        matchingKernelCanonicalMatching (e₀ q.1).1 (e₀ q.1).2 =
          q.1.val.1 := by
      exact congrArg
        (fun q' : matchingCompletionFiber (matchingKernelLowerSlice n) => q'.val.1)
        heq
    rw [hmatch]
  calc
    matchingKernelOperator f (matchingKernelLowerSlice n) =
        Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
          f (matchingCompletion q.1.val.1 q.2)) :=
      matchingKernelOperator_lowerSlice_avg f
    _ = Probability.avg (fun q : matchingCompletionFiber (matchingKernelLowerSlice n) × BooleanCube n =>
          f (matchingCompletion
            (matchingKernelCanonicalMatching (e₀ q.1).1 (e₀ q.1).2) q.2)) := htransport
    _ = Probability.avg (fun z : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) × BooleanCube n =>
          f (matchingCompletion
            (matchingKernelCanonicalMatching z.1.1 z.1.2) z.2)) := by
      have h := Probability.avg_equiv e
        (fun z : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) × BooleanCube n =>
          f (matchingCompletion
            (matchingKernelCanonicalMatching z.1.1 z.1.2) z.2))
      simpa [e] using h
    _ = Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        Probability.avg (fun b : BooleanCube n =>
          f (matchingCompletion (matchingKernelCanonicalMatching pr.1 pr.2) b))) := by
      simpa using
        Probability.avg_prod_eq_avg_avg
          (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            fun b : BooleanCube n =>
              f (matchingCompletion (matchingKernelCanonicalMatching pr.1 pr.2) b))

theorem matchingKernelOperator_bilinear_symm
    {n : ℕ} (hn : 0 < n)
    (f h : Slice (2 * n) n → ℝ) :
    Probability.avg (fun S => f S * matchingKernelOperator h S) =
      Probability.avg (fun S => h S * matchingKernelOperator f S) := by
  classical
  unfold Probability.avg matchingKernelOperator
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  apply Finset.sum_congr rfl
  intro S hS
  rw [matchingKernelWeight_eq_choose hn T S,
    matchingKernelWeight_eq_choose hn S T]
  have hdiff := Finset.card_sdiff_comm (s := T.1) (t := S.1)
    (by simp [T.property, S.property])
  rw [hdiff]
  ring

/-- Centering `g` at its mean `ρ` isolates the constant Johnson eigenspace:
`E_S Σ_T K(S, T) g(S) g(T) = ρ² + ⟨g - ρ, K (g - ρ)⟩`. -/

theorem matchingKernelPairForm_eq_centeredQuadratic
    {n : ℕ} (hn : 0 < n) (ρ : ℝ) (g : Slice (2 * n) n → ℝ)
    (havg : Probability.avg g = ρ) :
    Probability.avg (fun S : Slice (2 * n) n =>
      ∑ T : Slice (2 * n) n,
        matchingKernelWeight S T * (g S * g T)) =
      ρ ^ 2 +
        l2Inner (fun S : Slice (2 * n) n => g S - ρ)
          (matchingKernelOperator (fun S : Slice (2 * n) n => g S - ρ)) := by
  classical
  have hSliceCardPos : 0 < Fintype.card (Slice (2 * n) n) :=
    card_slice_pos (by omega)
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp hSliceCardPos
  let h : Slice (2 * n) n → ℝ := fun S => g S - ρ
  have hmean : Probability.avg h = 0 := by
    dsimp [h]
    rw [Probability.avg_sub,
      @Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty ρ, havg]
    ring
  have hK :
      matchingKernelOperator h =
        fun S => matchingKernelOperator g S - ρ := by
    funext S
    simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g T - ρ)) =
          ∑ T : Slice (2 * n) n,
            (matchingKernelWeight S T * g T -
              matchingKernelWeight S T * ρ) := by
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = (∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * g T) -
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * ρ := by
        rw [Finset.sum_sub_distrib]
      _ = matchingKernelOperator g S -
          (∑ T : Slice (2 * n) n, matchingKernelWeight S T) * ρ := by
        simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_mul]
      _ = matchingKernelOperator g S - ρ := by
        rw [matchingKernelWeight_sum_eq_one]
        ring
  have hKg :
      matchingKernelOperator g =
        fun S => matchingKernelOperator h S + ρ := by
    funext S
    have hs := congrFun hK S
    linarith
  have hKone :
      matchingKernelOperator (fun _ : Slice (2 * n) n => (1 : ℝ)) =
        fun _ => 1 := by
    funext S
    exact matchingKernelOperator_apply_const 1 S
  have hmeanKh : Probability.avg (matchingKernelOperator h) = 0 := by
    have hsymm := matchingKernelOperator_bilinear_symm hn
      (fun _ : Slice (2 * n) n => (1 : ℝ)) h
    rw [hKone] at hsymm
    calc
      Probability.avg (matchingKernelOperator h) =
          Probability.avg (fun S : Slice (2 * n) n =>
            (1 : ℝ) * matchingKernelOperator h S) := by
              simp
      _ = Probability.avg (fun S : Slice (2 * n) n => h S * 1) := hsymm
      _ = Probability.avg h := by simp
      _ = 0 := hmean
  have hgh :
      g = fun S : Slice (2 * n) n => h S + ρ := by
    funext S
    dsimp [h]
    ring
  have hform :
      Probability.avg (fun S : Slice (2 * n) n =>
        ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g S * g T)) =
        l2Inner g (matchingKernelOperator g) := by
    unfold l2Inner
    congr 1
    funext S
    simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk]
    calc
      (∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g S * g T)) =
          ∑ T : Slice (2 * n) n,
            g S * (matchingKernelWeight S T * g T) := by
        apply Finset.sum_congr rfl
        intro T hT
        ring
      _ = g S * ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * g T := by
        rw [Finset.mul_sum]
  calc
    Probability.avg (fun S : Slice (2 * n) n =>
        ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g S * g T)) =
        l2Inner g (matchingKernelOperator g) := hform
    _ = l2Inner (fun S : Slice (2 * n) n => h S + ρ)
        (matchingKernelOperator g) := by rw [hgh]
    _ = l2Inner (fun S : Slice (2 * n) n => h S + ρ)
        (fun S => matchingKernelOperator h S + ρ) := by rw [hKg]
    _ = Probability.avg (fun S : Slice (2 * n) n =>
        h S * matchingKernelOperator h S +
          ρ * matchingKernelOperator h S +
          ρ * h S + ρ ^ 2) := by
      unfold l2Inner
      congr 1
      funext S
      ring
    _ = l2Inner h (matchingKernelOperator h) +
          ρ * Probability.avg (matchingKernelOperator h) +
          ρ * Probability.avg h + ρ ^ 2 := by
      unfold l2Inner
      rw [Probability.avg_add, Probability.avg_add, Probability.avg_add]
      rw [Probability.avg_mul_left, Probability.avg_mul_left]
      have hconst :
          Probability.avg (fun _ : Slice (2 * n) n => ρ ^ 2) = ρ ^ 2 :=
        Probability.avg_const _
      rw [hconst]
    _ = ρ ^ 2 + l2Inner h (matchingKernelOperator h) := by
      rw [hmeanKh, hmean]
      ring

/-- The matching kernel as a function of the intersection size `u = |S ∩ T|`:
`u ↦ 1 / (2^n · C(n, n - u))`. `SliceKernel.op` indexes radial kernels by intersection
cardinality, so `matchingKernelOperator_eq_sliceKernelOp` reindexes the closed form by
`|S \ T| = n - |S ∩ T|`. -/

noncomputable def matchingKernelOrbitKernel (n : ℕ) : ℕ → ℝ :=
  fun u => 1 / ((2 ^ n : ℕ) * Nat.choose n (n - u) : ℝ)

theorem matchingKernelOperator_eq_sliceKernelOp
    {n : ℕ} (hn : 0 < n) :
    matchingKernelOperator (n := n) =
      Slice.SliceKernel.op (n := 2 * n) (r := n)
        (matchingKernelOrbitKernel n) := by
  apply LinearMap.ext
  intro f
  funext S
  simp only [matchingKernelOperator, LinearMap.coe_mk, AddHom.coe_mk,
    Slice.SliceKernel.op_apply]
  apply Finset.sum_congr rfl
  intro T hT
  rw [matchingKernelWeight_eq_choose hn S T]
  have hsplit :
      (S.1 \ T.1).card + (S.1 ∩ T.1).card = n := by
    have h := Finset.card_sdiff_add_card_inter S.1 T.1
    simp [S.2]
  rw [show (S.1 \ T.1).card = n - (S.1 ∩ T.1).card by omega]
  rfl

theorem matchingKernelOperator_isSnEquivariant
    {n : ℕ} (hn : 0 < n) :
    Slice.SliceKernel.IsSnEquivariant (n := 2 * n) (r := n)
      (matchingKernelOperator (n := n)) := by
  rw [matchingKernelOperator_eq_sliceKernelOp hn]
  intro σ f
  exact Slice.SliceKernel.permAct_op σ (matchingKernelOrbitKernel n) f

/-- The matching operator is a linear combination `Σ_s c_s P_s` of the Johnson degree
projections `P_s`. -/

theorem matchingKernelOperator_degreeDecomposition
    {n : ℕ} (hn : 0 < n) :
    ∃ c : Fin (maxDeg (2 * n) n + 1) → ℝ,
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1 := by
  have htwo : n < 2 * n := by omega
  exact Slice.SnCommutant.exists_sum_smul_degreeProjOp_eq_of_isSnEquivariant
    (n := 2 * n) (r := n) hn htwo (matchingKernelOperator (n := n))
    (matchingKernelOperator_isSnEquivariant hn)

/-- The quadratic form of the matching operator in the Johnson decomposition:
`⟨f, K f⟩ = Σ_s c_s ‖P_s f‖²` for some coefficients `c_s`. The coefficients are bounded later by
the ABSS25 good/bad matching calculation. -/

theorem matchingKernelOperator_degreeSquareExpansion
    {n : ℕ} (hn : 0 < n) :
    ∃ c : ℕ → ℝ, ∀ f : Slice (2 * n) n → ℝ,
      l2Inner f (matchingKernelOperator f) =
        ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
          c s * l2NormSq (degreeProj s f) := by
  have hslice : n < 2 * n := by omega
  rcases matchingKernelOperator_degreeDecomposition hn with ⟨cFin, hA⟩
  let c : ℕ → ℝ := fun s =>
    if hs : s < maxDeg (2 * n) n + 1 then cFin ⟨s, hs⟩ else 0
  refine ⟨c, ?_⟩
  intro f
  have hA_apply :
      matchingKernelOperator f =
        fun S =>
          ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            c s * degreeProj s f S := by
    ext S
    have hA' :
        matchingKernelOperator (n := n) =
          ∑ s : Fin (maxDeg (2 * n) n + 1),
            (cFin s) • _root_.Slice.SnCommutant.degreeProjOp
              (n := 2 * n) (r := n) s.1 := by
      simpa using hA
    have hAf : (matchingKernelOperator f) S =
        (∑ s : Fin (maxDeg (2 * n) n + 1),
          (cFin s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) f S := by
      simp [hA']
    have hFin :
        (matchingKernelOperator f) S =
          ∑ s : Fin (maxDeg (2 * n) n + 1),
            cFin s * degreeProj s.1 f S := by
      simpa [Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
        smul_eq_mul, mul_assoc] using hAf
    have hRange :
        (∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            c s * degreeProj s f S) =
          ∑ x : Fin (maxDeg (2 * n) n + 1),
            cFin x * degreeProj x.1 f S := by
      have h :=
        Fin.sum_univ_eq_sum_range
          (f := fun s : ℕ =>
            c s * degreeProj s f S)
          (n := maxDeg (2 * n) n + 1)
      have h' :
          (∑ x : Fin (maxDeg (2 * n) n + 1),
              cFin x * degreeProj x.1 f S) =
            ∑ x : Fin (maxDeg (2 * n) n + 1),
              c x.1 * degreeProj x.1 f S := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hx' : (x : ℕ) < maxDeg (2 * n) n + 1 := x.is_lt
        have hxle : (x : ℕ) ≤ maxDeg (2 * n) n :=
          Nat.lt_succ_iff.mp hx'
        have hx'' : (⟨x.1, hx'⟩ : Fin (maxDeg (2 * n) n + 1)) = x := by
          ext
          rfl
        have hx''' : c x.1 = cFin x := by
          simp [c, hxle, hx'']
        simp [hx''']
      calc
        (∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            c s * degreeProj s f S) =
            ∑ x : Fin (maxDeg (2 * n) n + 1),
              c x.1 * degreeProj x.1 f S := by
                simpa using h.symm
        _ = ∑ x : Fin (maxDeg (2 * n) n + 1),
              cFin x * degreeProj x.1 f S := by
                simpa using h'.symm
    exact hFin.trans hRange.symm
  calc
    l2Inner f (matchingKernelOperator f) =
        l2Inner f
          (fun S =>
            ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
              c s * degreeProj s f S) := by
              rw [hA_apply]
    _ = ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
        c s * l2NormSq (degreeProj s f) := by
          simpa using
            (_root_.Slice.SnCommutant.l2Inner_degreeProjOp_sum_smul_eq
              (n := 2 * n) (r := n) hn hslice f c)

/-- The quadratic-form expansion for a given finite coefficient family `c` with
`K = Σ_s c_s P_s`: `⟨f, K f⟩ = Σ_s c_s ‖P_s f‖²`. This form is used in the degree split of the
noise bound. -/

theorem matchingKernelOperator_degreeSquareExpansion_fin
    {n : ℕ} (hn : 0 < n)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1)
    (f : Slice (2 * n) n → ℝ) :
    l2Inner f (matchingKernelOperator f) =
      ∑ s : Fin (maxDeg (2 * n) n + 1),
        c s * l2NormSq (degreeProj s.1 f) := by
  let cNat : ℕ → ℝ := fun s =>
    if hs : s < maxDeg (2 * n) n + 1 then c ⟨s, hs⟩ else 0
  have hFin :
      matchingKernelOperator f =
        fun S : Slice (2 * n) n =>
          ∑ s : Fin (maxDeg (2 * n) n + 1),
            c s * degreeProj s.1 f S := by
    funext S
    have hAf :
        (matchingKernelOperator f) S =
          (∑ s : Fin (maxDeg (2 * n) n + 1),
            (c s) • _root_.Slice.SnCommutant.degreeProjOp
              (n := 2 * n) (r := n) s.1) f S := by
      simp [hdecomp]
    simpa [Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul] using hAf
  have hK :
      matchingKernelOperator f =
        fun S : Slice (2 * n) n =>
          ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            cNat s * degreeProj s f S := by
    rw [hFin]
    funext S
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro s hs
    simp [cNat]; omega
  have hdiag :=
    _root_.Slice.SnCommutant.l2Inner_degreeProjOp_sum_smul_eq
      (n := 2 * n) (r := n) hn (by omega) f cNat
  calc
    l2Inner f (matchingKernelOperator f) =
        l2Inner f
          (fun S : Slice (2 * n) n =>
            ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
              cNat s * degreeProj s f S) := by rw [hK]
    _ = ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
          cNat s * l2NormSq (degreeProj s f) := hdiag
    _ = ∑ s : Fin (maxDeg (2 * n) n + 1),
          c s * l2NormSq (degreeProj s.1 f) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro s hs
      simp [cNat]; omega

/-! The test vector for the matching-kernel eigenvalue calculation is the harmonic product
`χ_{A,B}` on the first `t` lower/upper coordinate pairs, with `A = {0, …, t - 1}` and
`B = {n, …, n + t - 1}`. Through the Young basis it is a vector of the Johnson degree-`t`
eigenspace (`matchingKernelSpectralTest_mem_Edeg`). -/

/-- The first `t` indices `{0, …, t - 1}` of `Fin n`. -/
def matchingKernelSpectralIndices {n t : ℕ} (ht : t ≤ n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin t)).image
    (fun i => (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin n))

/-- The lower vertices `{0, …, t - 1}` of `Fin (2 * n)`. -/
def matchingKernelSpectralLeftSet {n t : ℕ} (ht : t ≤ n) : Finset (Fin (2 * n)) :=
  (matchingKernelSpectralIndices ht).image (matchingKernelLowerVertex n)

/-- The upper vertices `{n, …, n + t - 1}` of `Fin (2 * n)`. -/
def matchingKernelSpectralRightSet {n t : ℕ} (ht : t ≤ n) : Finset (Fin (2 * n)) :=
  (matchingKernelSpectralIndices ht).image (matchingKernelUpperVertex n)

theorem matchingKernelSpectralIndices_card {n t : ℕ} (ht : t ≤ n) :
    (matchingKernelSpectralIndices ht).card = t := by
  unfold matchingKernelSpectralIndices
  rw [Finset.card_image_iff.mpr]
  · simp
  · intro i hi j hj hij
    apply Fin.ext
    simpa using congrArg Fin.val hij

theorem matchingKernelSpectralLeftSet_card {n t : ℕ} (ht : t ≤ n) :
    (matchingKernelSpectralLeftSet ht).card = t := by
  unfold matchingKernelSpectralLeftSet
  rw [Finset.card_image_iff.mpr]
  · exact matchingKernelSpectralIndices_card ht
  · intro i hi j hj hij
    have hsum : (Sum.inl i : Fin n ⊕ Fin n) = Sum.inl j := by
      apply (matchingKernelHalfEquiv n).injective
      simpa [matchingKernelLowerVertex] using hij
    exact Sum.inl.inj hsum

theorem matchingKernelSpectralRightSet_card {n t : ℕ} (ht : t ≤ n) :
    (matchingKernelSpectralRightSet ht).card = t := by
  unfold matchingKernelSpectralRightSet
  rw [Finset.card_image_iff.mpr]
  · exact matchingKernelSpectralIndices_card ht
  · intro i hi j hj hij
    have hsum : (Sum.inr i : Fin n ⊕ Fin n) = Sum.inr j := by
      apply (matchingKernelHalfEquiv n).injective
      simpa [matchingKernelUpperVertex] using hij
    exact Sum.inr.inj hsum

theorem matchingKernelSpectralLeftSet_disjoint_rightSet {n t : ℕ} (ht : t ≤ n) :
    Disjoint (matchingKernelSpectralLeftSet ht)
      (matchingKernelSpectralRightSet ht) := by
  unfold matchingKernelSpectralLeftSet matchingKernelSpectralRightSet
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨j, hj, h⟩
  have hval : n + j.val = i.val := by
    simpa [matchingKernelLowerVertex_val, matchingKernelUpperVertex_val] using
      congrArg Fin.val h
  omega

theorem matchingKernelSpectralTest_mem_Edeg
    {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n) :
    (Slice.restrictSlice (n := 2 * n) (r := n)
      (Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
        (matchingKernelSpectralRightSet ht))) ∈
      Slice.Fourier.Edeg (2 * n) n t := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  have hA := matchingKernelSpectralLeftSet_card ht
  have hB := matchingKernelSpectralRightSet_card ht
  have hpure := Slice.YoungBasis.chiAB_hasPureDegree
    (A := matchingKernelSpectralLeftSet ht)
    (B := matchingKernelSpectralRightSet ht)
  have hdeg : t ≤ min n ((2 * n) - n) := by omega
  have hpure' :
      MultilinearPoly.hasPureDegree
        (Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
          (matchingKernelSpectralRightSet ht)) t := by
    simpa [hA] using hpure
  exact
    Slice.YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree
      (hr := hn0) (hrn := h2n)
      (p := Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
        (matchingKernelSpectralRightSet ht))
      (hp_harm := Slice.YoungBasis.chiAB_harmonic
        (A := matchingKernelSpectralLeftSet ht)
        (B := matchingKernelSpectralRightSet ht))
      (hp_pure := hpure') (hdeg := hdeg)

/-! The ABSS25 bad-matching cancellation, stated on the Boolean cube of a canonical matching
before it is transported to the Young-basis test vector. -/

/-- The index `i < t` as an element of `Fin n`. -/
def matchingKernelSpectralIndex {n t : ℕ} (ht : t ≤ n) (i : Fin t) : Fin n :=
  ⟨i.val, lt_of_lt_of_le i.isLt ht⟩

/-- Flip the two cube coordinates `a` and `b`. -/
def matchingKernelSpectralToggleTwo {n : ℕ} (a b : Fin n)
    (x : BooleanCube n) : BooleanCube n :=
  Boolean.Cube.flipAt a (Boolean.Cube.flipAt b x)

lemma matchingKernelSpectralToggleTwo_involutive {n : ℕ} (a b : Fin n) :
    Function.Involutive (matchingKernelSpectralToggleTwo a b) := by
  intro x
  change Boolean.Cube.flipAt a (Boolean.Cube.flipAt b
    (Boolean.Cube.flipAt a (Boolean.Cube.flipAt b x))) = x
  calc
    Boolean.Cube.flipAt a (Boolean.Cube.flipAt b
        (Boolean.Cube.flipAt a (Boolean.Cube.flipAt b x))) =
        Boolean.Cube.flipAt b (Boolean.Cube.flipAt a
          (Boolean.Cube.flipAt a (Boolean.Cube.flipAt b x))) := Boolean.Cube.flipAt_comm a b _
    _ = x := by simp

lemma matchingKernelSpectral_avg_prod_cancel
    {n t : ℕ} {a b : Fin n} (i : Fin t)
    (F : Fin t → BooleanCube n → ℝ)
    (hi : ∀ x, F i (matchingKernelSpectralToggleTwo a b x) = - F i x)
    (hother : ∀ j, j ≠ i → ∀ x,
      F j (matchingKernelSpectralToggleTwo a b x) = F j x) :
    Probability.avg (fun x => ∏ j : Fin t, F j x) = 0 := by
  let σ : BooleanCube n → BooleanCube n := matchingKernelSpectralToggleTwo a b
  have hσ : Function.Involutive σ := matchingKernelSpectralToggleTwo_involutive a b
  have hprod : ∀ x : BooleanCube n,
      (∏ j : Fin t, F j (σ x)) = -(∏ j : Fin t, F j x) := by
    intro x
    calc
      (∏ j : Fin t, F j (σ x)) =
          F i (σ x) * (∏ j ∈ (Finset.univ : Finset (Fin t)) \ {i},
            F j (σ x)) := by
              rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
                (s := (Finset.univ : Finset (Fin t))) (i := i)
                (Finset.mem_univ i)]
      _ = (-F i x) * (∏ j ∈ (Finset.univ : Finset (Fin t)) \ {i},
            F j x) := by
              rw [hi x]
              congr 1
              apply Finset.prod_congr rfl
              intro j hj
              exact hother j (by simpa using (Finset.mem_sdiff.mp hj).2) x
      _ = -(F i x * (∏ j ∈ (Finset.univ : Finset (Fin t)) \ {i},
            F j x)) := by ring
      _ = -(∏ j : Fin t, F j x) := by
              rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
                (s := (Finset.univ : Finset (Fin t))) (i := i)
                (Finset.mem_univ i)]
  have hsum :
      (∑ x : BooleanCube n, ∏ j : Fin t, F j x) = 0 := by
    rw [Boolean.Cube.sum_symm_by_involution σ hσ]
    have hzero :
        (∑ x : BooleanCube n,
          (∏ j : Fin t, F j x + ∏ j : Fin t, F j (σ x))) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [hprod]
      ring
    rw [hzero]
    ring
  unfold Probability.avg
  rw [hsum]
  ring

/-- The `i`-th factor `x_{i} - x_{n+i}` of the test vector, evaluated at the completion of the
canonical matching `(p, r)` at `x`: the lower vertex `i` is selected when `x (p⁻¹ i)` is true, and
the upper vertex `n + i` when `x (r⁻¹ i)` is false. -/
def matchingKernelSpectralFactor {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (x : BooleanCube n) (i : Fin t) : ℝ :=
  (if x (p.symm (matchingKernelSpectralIndex ht i)) then 1 else 0) -
    (if x (r.symm (matchingKernelSpectralIndex ht i)) then 0 else 1)

lemma matchingKernelSpectralFactor_ne_zero_iff
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (b : BooleanCube n) (i : Fin t) :
    matchingKernelSpectralFactor ht p r b i ≠ 0 ↔
      b (p.symm (matchingKernelSpectralIndex ht i)) =
        b (r.symm (matchingKernelSpectralIndex ht i)) := by
  by_cases hpa : b (p.symm (matchingKernelSpectralIndex ht i)) <;>
    by_cases hra : b (r.symm (matchingKernelSpectralIndex ht i)) <;>
    simp [matchingKernelSpectralFactor, hpa, hra]

/-- The index `i < t` is bad for the canonical matching `(p, r)`: the upper partner `r (p⁻¹ i)` of
the lower vertex `i` and the lower partner `p (r⁻¹ i)` of the upper vertex `n + i` both have
index at least `t`. -/
def matchingKernelSpectralBadAt {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t) : Prop :=
  t ≤ (r (p.symm (matchingKernelSpectralIndex ht i))).val ∧
    t ≤ (p (r.symm (matchingKernelSpectralIndex ht i))).val

/-- ABSS25's good matchings, in canonical permutation coordinates: no index `i < t` is bad in
the sense of `matchingKernelSpectralBadAt`. -/

def matchingKernelSpectralGood {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin t, ¬ matchingKernelSpectralBadAt ht p r i

/-- The lower vertex `i` and the upper vertex `n + i` are joined by an edge of the canonical
matching `(p, r)`. -/
def matchingKernelSpectralSelfEdge {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t) : Prop :=
  r (p.symm (matchingKernelSpectralIndex ht i)) =
    matchingKernelSpectralIndex ht i

/-- ABSS25's self-good matchings: good, and every set of `t / 2` indices `i < t` contains a self
edge. -/
def matchingKernelSpectralSelfGood {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) : Prop :=
  matchingKernelSpectralGood ht p r ∧
    ∀ U : Finset (Fin t), U.card = t / 2 →
      ∃ i ∈ U, matchingKernelSpectralSelfEdge ht p r i

/-- The (one or two) edges of the canonical matching `(p, r)` incident to the lower vertex `i` and
the upper vertex `n + i`, as cube coordinates. -/
def matchingKernelSpectralConstraintEdge {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t) : Finset (Fin n) :=
  {p.symm (matchingKernelSpectralIndex ht i),
    r.symm (matchingKernelSpectralIndex ht i)}

lemma matchingKernelSpectralConstraintEdge_card_eq_two
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t)
    (hi : ¬ matchingKernelSpectralSelfEdge ht p r i) :
    (matchingKernelSpectralConstraintEdge ht p r i).card = 2 := by
  have hne : p.symm (matchingKernelSpectralIndex ht i) ≠
      r.symm (matchingKernelSpectralIndex ht i) := by
    intro hab
    apply hi
    have hcross : r (p.symm (matchingKernelSpectralIndex ht i)) =
        matchingKernelSpectralIndex ht i := by
      rw [hab]
      exact r.apply_symm_apply _
    exact hcross
  simp [matchingKernelSpectralConstraintEdge, hne]

lemma matchingKernelSpectralConstraint_incidence_card_le_two
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (U : Finset (Fin t)) (v : Fin n) :
    (U.filter (fun i =>
      v ∈ matchingKernelSpectralConstraintEdge ht p r i)).card ≤ 2 := by
  classical
  let left : Finset (Fin t) := U.filter (fun i =>
    v = p.symm (matchingKernelSpectralIndex ht i))
  let right : Finset (Fin t) := U.filter (fun i =>
    v = r.symm (matchingKernelSpectralIndex ht i))
  have hleft : left.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' : i ∈ U ∧ v = p.symm (matchingKernelSpectralIndex ht i) := by
      simpa [left] using hi
    have hj' : j ∈ U ∧ v = p.symm (matchingKernelSpectralIndex ht j) := by
      simpa [left] using hj
    apply Fin.ext
    have heq : matchingKernelSpectralIndex ht i =
        matchingKernelSpectralIndex ht j :=
      p.symm.injective (hi'.2.symm.trans hj'.2)
    simpa [matchingKernelSpectralIndex] using congrArg Fin.val heq
  have hright : right.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' : i ∈ U ∧ v = r.symm (matchingKernelSpectralIndex ht i) := by
      simpa [right] using hi
    have hj' : j ∈ U ∧ v = r.symm (matchingKernelSpectralIndex ht j) := by
      simpa [right] using hj
    apply Fin.ext
    have heq : matchingKernelSpectralIndex ht i =
        matchingKernelSpectralIndex ht j :=
      r.symm.injective (hi'.2.symm.trans hj'.2)
    simpa [matchingKernelSpectralIndex] using congrArg Fin.val heq
  have hsub : U.filter (fun i =>
      v ∈ matchingKernelSpectralConstraintEdge ht p r i) ⊆ left ∪ right := by
    intro i hi
    have hi' : i ∈ U ∧
        (v = p.symm (matchingKernelSpectralIndex ht i) ∨
          v = r.symm (matchingKernelSpectralIndex ht i)) := by
      simpa [matchingKernelSpectralConstraintEdge] using hi
    rcases hi'.2 with hleft' | hright'
    · exact Finset.mem_union.mpr (Or.inl
        (by simpa [left] using ⟨hi'.1, hleft'⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (by simpa [right] using ⟨hi'.1, hright'⟩))
  calc
    (U.filter (fun i =>
        v ∈ matchingKernelSpectralConstraintEdge ht p r i)).card ≤
        (left ∪ right).card := Finset.card_le_card hsub
    _ ≤ left.card + right.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hleft hright
    _ = 2 := rfl

lemma matchingKernelSpectralBadAt_coords_ne {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i j : Fin t) (hji : j ≠ i)
    (hi : matchingKernelSpectralBadAt ht p r i) :
    p.symm (matchingKernelSpectralIndex ht j) ≠
        p.symm (matchingKernelSpectralIndex ht i) ∧
    p.symm (matchingKernelSpectralIndex ht j) ≠
        r.symm (matchingKernelSpectralIndex ht i) ∧
    r.symm (matchingKernelSpectralIndex ht j) ≠
        p.symm (matchingKernelSpectralIndex ht i) ∧
    r.symm (matchingKernelSpectralIndex ht j) ≠
        r.symm (matchingKernelSpectralIndex ht i) := by
  have hjlt : (matchingKernelSpectralIndex ht j).val < t := by
    exact j.isLt
  constructor
  · intro h
    apply hji
    apply Fin.ext
    have h' := congrArg Fin.val (p.symm.injective h)
    simpa [matchingKernelSpectralIndex] using h'
  constructor
  · intro h
    have h' := congrArg p h
    have hEq : matchingKernelSpectralIndex ht j =
        p (r.symm (matchingKernelSpectralIndex ht i)) := by
      simpa using h'
    have hbad : t ≤ (matchingKernelSpectralIndex ht j).val := by
      calc
        t ≤ (p (r.symm (matchingKernelSpectralIndex ht i))).val := hi.2
        _ = (matchingKernelSpectralIndex ht j).val := congrArg Fin.val hEq.symm
    omega
  constructor
  · intro h
    have h' := congrArg r h
    have hEq : matchingKernelSpectralIndex ht j =
        r (p.symm (matchingKernelSpectralIndex ht i)) := by
      simpa using h'
    have hbad : t ≤ (matchingKernelSpectralIndex ht j).val := by
      calc
        t ≤ (r (p.symm (matchingKernelSpectralIndex ht i))).val := hi.1
        _ = (matchingKernelSpectralIndex ht j).val := congrArg Fin.val hEq.symm
    omega
  · intro h
    apply hji
    apply Fin.ext
    have h' := congrArg Fin.val (r.symm.injective h)
    simpa [matchingKernelSpectralIndex] using h'

lemma matchingKernelSpectralFactor_badAt_toggle {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t)
    (hi : matchingKernelSpectralBadAt ht p r i) (x : BooleanCube n) :
    matchingKernelSpectralFactor ht p r
        (matchingKernelSpectralToggleTwo
          (p.symm (matchingKernelSpectralIndex ht i))
          (r.symm (matchingKernelSpectralIndex ht i)) x) i =
      -matchingKernelSpectralFactor ht p r x i := by
  have hab : p.symm (matchingKernelSpectralIndex ht i) ≠
      r.symm (matchingKernelSpectralIndex ht i) := by
    intro hab
    have hcross : r (p.symm (matchingKernelSpectralIndex ht i)) =
        matchingKernelSpectralIndex ht i := by
      rw [hab]
      exact r.apply_symm_apply _
    have hbad : t ≤ (matchingKernelSpectralIndex ht i).val := by
      calc
        t ≤ (r (p.symm (matchingKernelSpectralIndex ht i))).val := hi.1
        _ = (matchingKernelSpectralIndex ht i).val := congrArg Fin.val hcross
    have hlt : (matchingKernelSpectralIndex ht i).val < t := by
      exact i.isLt
    omega
  simpa [matchingKernelSpectralFactor] using
    (show
      ((if (matchingKernelSpectralToggleTwo
          (p.symm (matchingKernelSpectralIndex ht i))
          (r.symm (matchingKernelSpectralIndex ht i)) x)
            (p.symm (matchingKernelSpectralIndex ht i)) then (1 : ℝ) else 0) -
        (if (matchingKernelSpectralToggleTwo
          (p.symm (matchingKernelSpectralIndex ht i))
          (r.symm (matchingKernelSpectralIndex ht i)) x)
            (r.symm (matchingKernelSpectralIndex ht i)) then 0 else 1)) =
      -((if x (p.symm (matchingKernelSpectralIndex ht i)) then (1 : ℝ) else 0) -
        (if x (r.symm (matchingKernelSpectralIndex ht i)) then 0 else 1)) by
      by_cases hxa : x (p.symm (matchingKernelSpectralIndex ht i)) <;>
        by_cases hxb : x (r.symm (matchingKernelSpectralIndex ht i)) <;>
        simp [matchingKernelSpectralToggleTwo, Boolean.Cube.flipAt, Function.update,
          hab, hxa, hxb, Ne.symm hab])

lemma matchingKernelSpectralFactor_badAt_invariant {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i j : Fin t) (hji : j ≠ i)
    (hi : matchingKernelSpectralBadAt ht p r i) (x : BooleanCube n) :
    matchingKernelSpectralFactor ht p r
        (matchingKernelSpectralToggleTwo
          (p.symm (matchingKernelSpectralIndex ht i))
          (r.symm (matchingKernelSpectralIndex ht i)) x) j =
      matchingKernelSpectralFactor ht p r x j := by
  have hcoords := matchingKernelSpectralBadAt_coords_ne ht p r i j hji hi
  have hpj : matchingKernelSpectralToggleTwo
      (p.symm (matchingKernelSpectralIndex ht i))
      (r.symm (matchingKernelSpectralIndex ht i)) x
        (p.symm (matchingKernelSpectralIndex ht j)) =
      x (p.symm (matchingKernelSpectralIndex ht j)) := by
    simp [matchingKernelSpectralToggleTwo, Boolean.Cube.flipAt, Function.update,
      hcoords.1, hcoords.2.1]
  have hrj : matchingKernelSpectralToggleTwo
      (p.symm (matchingKernelSpectralIndex ht i))
      (r.symm (matchingKernelSpectralIndex ht i)) x
        (r.symm (matchingKernelSpectralIndex ht j)) =
      x (r.symm (matchingKernelSpectralIndex ht j)) := by
    simp [matchingKernelSpectralToggleTwo, Boolean.Cube.flipAt, Function.update,
      hcoords.2.2.2, hcoords.2.2.1]
  simp [matchingKernelSpectralFactor, hpj, hrj]

theorem matchingKernelSpectralBadAt_avg_zero {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t)
    (hi : matchingKernelSpectralBadAt ht p r i) :
    Probability.avg (fun x : BooleanCube n =>
      ∏ j : Fin t, matchingKernelSpectralFactor ht p r x j) = 0 := by
  apply matchingKernelSpectral_avg_prod_cancel i
  · exact matchingKernelSpectralFactor_badAt_toggle ht p r i hi
  · intro j hji x
    exact matchingKernelSpectralFactor_badAt_invariant ht p r i j hji hi x

theorem matchingKernelSpectralCoeff_good_split {n t : ℕ} (ht : t ≤ n) :
    Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      Probability.avg (fun b : BooleanCube n =>
        ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)) =
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralGood ht pr.1 pr.2 then
          Probability.avg (fun b : BooleanCube n =>
            ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
        else 0) := by
  classical
  apply Probability.avg_eq_of_const
  intro pr
  by_cases hgood : matchingKernelSpectralGood ht pr.1 pr.2
  · simp [hgood]
  · have hbad : ∃ i : Fin t, matchingKernelSpectralBadAt ht pr.1 pr.2 i := by
      simpa only [matchingKernelSpectralGood, not_forall, not_not] using hgood
    obtain ⟨i, hi⟩ := hbad
    have hzero := matchingKernelSpectralBadAt_avg_zero ht pr.1 pr.2 i hi
    simp [hgood, hzero]

theorem matchingKernelSpectralCoeff_good_selfGood_split {n t : ℕ} (ht : t ≤ n) :
    Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      if matchingKernelSpectralGood ht pr.1 pr.2 then
        Probability.avg (fun b : BooleanCube n =>
          ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
      else 0) =
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        (if matchingKernelSpectralSelfGood ht pr.1 pr.2 then
          Probability.avg (fun b : BooleanCube n =>
            ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
        else 0) +
        (if matchingKernelSpectralGood ht pr.1 pr.2 ∧
            ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then
          Probability.avg (fun b : BooleanCube n =>
            ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
        else 0)) := by
  classical
  apply Probability.avg_eq_of_const
  intro pr
  by_cases hgood : matchingKernelSpectralGood ht pr.1 pr.2
  · by_cases hself : matchingKernelSpectralSelfGood ht pr.1 pr.2
    · simp [hgood, hself]
    · simp [hgood, hself]
  · simp [hgood, matchingKernelSpectralSelfGood]

lemma matchingKernelSpectralSelfGood_selfEdge_card_gt_complement_half
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n))
    (hself : matchingKernelSpectralSelfGood ht p r) :
    t - t / 2 <
      (Finset.univ.filter (fun i : Fin t =>
        matchingKernelSpectralSelfEdge ht p r i)).card := by
  classical
  let F : Finset (Fin t) :=
    Finset.univ.filter (fun i => matchingKernelSpectralSelfEdge ht p r i)
  let N : Finset (Fin t) :=
    Finset.univ.filter (fun i => ¬ matchingKernelSpectralSelfEdge ht p r i)
  have hsplit : F.card + N.card = t := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t)))
      (p := fun i => matchingKernelSpectralSelfEdge ht p r i)
    simpa [F, N] using h
  by_contra hnot
  have hFle : F.card ≤ t - t / 2 := Nat.le_of_not_gt hnot
  have hNcard : t / 2 ≤ N.card := by omega
  obtain ⟨U, hUN, hUcard⟩ :=
    Finset.exists_subset_card_eq (s := N) hNcard
  obtain ⟨i, hiU, hiSelf⟩ := hself.2 U hUcard
  exact (Finset.mem_filter.mp (hUN hiU)).2 hiSelf

/-- The probability that a uniform permutation maps a fixed set `S` of size `m` into `B` is
`C(|B|, m) · m! · (n - m)! / n!`. This count is used in the low-cutoff part of ABSS25
Claim 3.15. -/

lemma matchingKernelSpectral_avg_perm_maps_fixed_subset
    {n : ℕ} (S B : Finset (Fin n)) (m : ℕ) (hSm : S.card = m) :
    Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if ∀ i ∈ S, q i ∈ B then (1 : ℝ) else 0) =
      ((B.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
  classical
  let K : Finset (Finset (Fin n)) := Finset.powersetCard m B
  have hpoint : ∀ q : Equiv.Perm (Fin n),
      (if ∀ i ∈ S, q i ∈ B then (1 : ℝ) else 0) =
        ∑ V : K, if S.image q = V.1 then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : ∀ i ∈ S, q i ∈ B
    · have hcard : (S.image q).card = m := by
        rw [Finset.card_image_of_injective S q.injective, hSm]
      have hmem : S.image q ∈ K := by
        exact Finset.mem_powersetCard.mpr ⟨by
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨i, hiS, rfl⟩
          exact hq i hiS, hcard⟩
      have hsum :
          (∑ V : K, if S.image q = V.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨S.image q, hmem⟩ : K)]
        · simp
        · intro V hV hne
          rw [ite_eq_right]
          intro hEq
          exact hne (Subtype.ext hEq.symm)
        · simp
      rw [hsum]
      rw [ite_eq_left hq]
    · rw [ite_eq_right hq]
      have hzero : ∀ V : K, S.image q ≠ V.1 := by
        intro V hEq
        apply hq
        intro i hiS
        have hiimg : q i ∈ S.image q := Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        rw [hEq] at hiimg
        exact (Finset.mem_powersetCard.mp V.2).1 hiimg
      have hsum :
          (∑ V : K, if S.image q = V.1 then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro V hV
        rw [ite_eq_right (hzero V)]
      rw [hsum]
  have havg := Probability.avg_eq_of_const (f := fun q : Equiv.Perm (Fin n) =>
    (if ∀ i ∈ S, q i ∈ B then (1 : ℝ) else 0))
    (g := fun q : Equiv.Perm (Fin n) =>
      ∑ V : K, if S.image q = V.1 then (1 : ℝ) else 0) hpoint
  rw [havg]
  rw [Probability.avg_sum_comm]
  calc
    (∑ V : K, Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if S.image q = V.1 then (1 : ℝ) else 0)) =
        ∑ V : K, (((Nat.factorial m : ℕ) : ℝ) *
          ((Nat.factorial (n - m) : ℕ) : ℝ) /
            ((Nat.factorial n : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro V hV
      rw [Probability.avg_dite_indicator]
      rw [← Slice.card_subtype_eq_card_filter]
      change Fintype.card (finsetPermImageFiber S V.1) /
          Fintype.card (Equiv.Perm (Fin n)) =
        ((Nat.factorial m : ℕ) : ℝ) *
          ((Nat.factorial (n - m) : ℕ) : ℝ) /
            ((Nat.factorial n : ℕ) : ℝ)
      have hVm : V.1.card = m := (Finset.mem_powersetCard.mp V.2).2
      rw [finsetPermImageFiber_card S V.1 (hSm.trans hVm.symm)]
      simp only [Fintype.card_perm]
      rw [hSm]
      norm_num
    _ = ((B.card.choose m : ℕ) : ℝ) *
          ((Nat.factorial m : ℕ) : ℝ) *
          ((Nat.factorial (n - m) : ℕ) : ℝ) /
            ((Nat.factorial n : ℕ) : ℝ) := by
      simp [K, Finset.card_powersetCard]
      ring

lemma matchingKernelSpectral_avg_perm_maps_some_subset
    {n : ℕ} (A : Finset (Fin n)) (m : ℕ) :
    Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun i => q i ∈ A)).card then (1 : ℝ) else 0) ≤
      ((A.card.choose m : ℕ) : ℝ) *
        ((A.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
  classical
  let K : Finset (Finset (Fin n)) := Finset.powersetCard m A
  have hpoint : ∀ q : Equiv.Perm (Fin n),
      (if m ≤ (A.filter (fun i => q i ∈ A)).card then (1 : ℝ) else 0) ≤
        ∑ S : K, if ∀ i ∈ S.1, q i ∈ A then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : m ≤ (A.filter (fun i => q i ∈ A)).card
    · rw [ite_eq_left hq]
      obtain ⟨S, hST, hScard⟩ :=
        Finset.exists_subset_card_eq (s := A.filter (fun i => q i ∈ A)) hq
      have hSA : S ⊆ A := fun i hi =>
        (Finset.mem_filter.mp (hST hi)).1
      have hSK : S ∈ K := by
        exact Finset.mem_powersetCard.mpr ⟨hSA, hScard⟩
      let S' : K := ⟨S, hSK⟩
      have hSfixed : ∀ i ∈ S, q i ∈ A := by
        intro i hi
        exact (Finset.mem_filter.mp (hST hi)).2
      have hsingle :
          (if ∀ i ∈ S'.1, q i ∈ A then (1 : ℝ) else 0) ≤
            ∑ T : K, if ∀ i ∈ T.1, q i ∈ A then (1 : ℝ) else 0 := by
        refine Finset.single_le_sum
          (f := fun T : K =>
            if ∀ i ∈ T.1, q i ∈ A then (1 : ℝ) else 0)
          (s := (Finset.univ : Finset K)) ?_ (Finset.mem_univ S')
        intro T hT
        positivity
      rw [ite_eq_left hSfixed] at hsingle
      exact hsingle
    · rw [ite_eq_right hq]
      exact Finset.sum_nonneg (fun T hT => by positivity)
  have havg := Probability.avg_le_avg hpoint
  calc
    Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun i => q i ∈ A)).card then (1 : ℝ) else 0) ≤
        Probability.avg (fun q : Equiv.Perm (Fin n) =>
          ∑ S : K, if ∀ i ∈ S.1, q i ∈ A then (1 : ℝ) else 0) := havg
    _ = ∑ S : K, Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if ∀ i ∈ S.1, q i ∈ A then (1 : ℝ) else 0) := by
      simpa using Probability.avg_sum_comm
        (fun q : Equiv.Perm (Fin n) => fun S : K =>
          if ∀ i ∈ S.1, q i ∈ A then (1 : ℝ) else 0)
    _ = ∑ S : K, (((A.card.choose m : ℕ) : ℝ) *
          ((Nat.factorial m : ℕ) : ℝ) *
          ((Nat.factorial (n - m) : ℕ) : ℝ) /
            ((Nat.factorial n : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact matchingKernelSpectral_avg_perm_maps_fixed_subset S.1 A m
        (Finset.mem_powersetCard.mp S.2).2
    _ = ((A.card.choose m : ℕ) : ℝ) *
        ((A.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
      simp [K, Finset.card_powersetCard]
      ring

/-- If the pair `(id, q)` is good, then at least `(t + 1) / 2` of the first-block indices
`j < t` have `q j < t`. The proof: every first-block index has a first-block predecessor or
successor under `q`, and the two directed sets of internal edges have the same cardinality.
This is the structural step of the low-cutoff count. -/

lemma matchingKernelSpectral_good_refl_internal_image
    {n t : ℕ} (ht : t ≤ n) (q : Equiv.Perm (Fin n)) :
    let A : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => j.val < t)
    matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q →
      (t + 1) / 2 ≤ (A.filter (fun j => q j ∈ A)).card := by
  dsimp only
  intro hgood
  classical
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => j.val < t)
  let O : Finset (Fin n) := A.filter (fun j => q j ∈ A)
  let I : Finset (Fin n) := A.filter (fun j => q.symm j ∈ A)
  have he : Fin t ≃ {j : Fin n // j.val < t} := by
    exact Equiv.ofBijective
      (fun i : Fin t =>
        ⟨⟨i.val, lt_of_lt_of_le i.isLt ht⟩, i.isLt⟩)
      ⟨by
        intro i j hij
        apply Fin.ext
        exact congrArg (fun x => x.1.1) hij
      , by
        intro j
        exact ⟨⟨j.1.val, j.2⟩, Subtype.ext rfl⟩⟩
  have hsubcard : Fintype.card {j : Fin n // j.val < t} = t := by
    rw [← Fintype.card_congr he]
    simp
  have hAcard : A.card = t := by
    simpa [A] using (Fintype.card_subtype (fun j : Fin n => j.val < t)).symm.trans
      (by exact hsubcard)
  have hmemA (j : Fin n) : j ∈ A ↔ j.val < t := by
    simp [A]
  have hOI : O.image q = I := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨i, hiO, hqij⟩
      have hiA : i ∈ A := (Finset.mem_filter.mp hiO).1
      have hqiA : q i ∈ A := (Finset.mem_filter.mp hiO).2
      have hjA : j ∈ A := by simpa [← hqij] using hqiA
      have hsymmA : q.symm j ∈ A := by
        rw [← hqij]
        simpa using hiA
      exact Finset.mem_filter.mpr ⟨hjA, hsymmA⟩
    · intro hj
      have hjA : j ∈ A := (Finset.mem_filter.mp hj).1
      have hsymmA : q.symm j ∈ A := (Finset.mem_filter.mp hj).2
      have hqiA : q (q.symm j) ∈ A := by simpa
      refine Finset.mem_image.mpr
        ⟨q.symm j, Finset.mem_filter.mpr ⟨hsymmA, hqiA⟩, ?_⟩
      exact q.apply_symm_apply j
  have hOcard : O.card = I.card := by
    rw [← Finset.card_image_of_injective O q.injective, hOI]
  have hcover : A ⊆ O ∪ I := by
    intro j hjA
    let i : Fin t := ⟨j.val, (hmemA j).mp hjA⟩
    have hij : matchingKernelSpectralIndex ht i = j := by
      apply Fin.ext
      rfl
    have hgi := hgood i
    have hnotbad :
        ¬ (t ≤ (q (matchingKernelSpectralIndex ht i)).val ∧
          t ≤ (q.symm (matchingKernelSpectralIndex ht i)).val) := by
      simpa [matchingKernelSpectralGood, matchingKernelSpectralBadAt,
        matchingKernelSpectralIndex] using hgi
    by_cases hqA : q j ∈ A
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hjA, hqA⟩))
    · apply Finset.mem_union.mpr
      right
      have hqlarge : t ≤ (q j).val := by
        exact Nat.le_of_not_gt (fun hlt =>
          hqA ((hmemA (q j)).mpr hlt))
      have hsymm_lt : (q.symm j).val < t := by
        by_contra hsymm_not
        apply hnotbad
        constructor
        · simpa [hij] using hqlarge
        · simpa [hij] using Nat.le_of_not_gt hsymm_not
      exact Finset.mem_filter.mpr ⟨hjA, (hmemA _).mpr hsymm_lt⟩
  have hcardle : t ≤ O.card + I.card := by
    calc
      t = A.card := hAcard.symm
      _ ≤ (O ∪ I).card := Finset.card_le_card hcover
      _ ≤ O.card + I.card := Finset.card_union_le _ _
  change (t + 1) / 2 ≤ O.card
  omega

/-- The permutations of `Fin n` fixing every element of `S` number `(n - |S|)!`. This is the
fixed-point count for the self-good case of ABSS25 Claim 3.15. -/

lemma matchingKernelSpectral_perm_fixing_finset_card
    {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card {q : Equiv.Perm (Fin n) // ∀ i ∈ S, q i = i} =
      Nat.factorial (n - S.card) := by
  classical
  let e :=
    Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∉ S)
  have he :
      Equiv.Perm {a : Fin n // a ∉ S} ≃
        {q : Equiv.Perm (Fin n) // ∀ i, i ∈ S → q i = i} := by
    simpa [e] using e
  rw [← Fintype.card_congr he, Fintype.card_perm]
  simp [Fintype.card_subtype_compl, Fintype.card_coe]

lemma matchingKernelSpectral_avg_perm_fixed_subset
    {n : ℕ} (A : Finset (Fin n)) (m : ℕ) :
    Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun i => q i = i)).card then (1 : ℝ) else 0) ≤
      ((A.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
  classical
  let K : Finset (Finset (Fin n)) := Finset.powersetCard m A
  have hpoint : ∀ q : Equiv.Perm (Fin n),
      (if m ≤ (A.filter (fun i => q i = i)).card then (1 : ℝ) else 0) ≤
        ∑ S : K, if ∀ i ∈ S.1, q i = i then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : m ≤ (A.filter (fun i => q i = i)).card
    · rw [ite_eq_left hq]
      obtain ⟨S, hST, hScard⟩ :=
        Finset.exists_subset_card_eq (s := A.filter (fun i => q i = i)) hq
      have hSA : S ⊆ A := fun i hi =>
        (Finset.mem_filter.mp (hST hi)).1
      have hSK : S ∈ K := by
        exact Finset.mem_powersetCard.mpr ⟨hSA, hScard⟩
      let S' : K := ⟨S, hSK⟩
      have hSfixed : ∀ i ∈ S, q i = i := by
        intro i hi
        exact (Finset.mem_filter.mp (hST hi)).2
      have hsingle :
          (if ∀ i ∈ S'.1, q i = i then (1 : ℝ) else 0) ≤
            ∑ T : K, if ∀ i ∈ T.1, q i = i then (1 : ℝ) else 0 := by
        refine Finset.single_le_sum
          (f := fun T : K =>
            if ∀ i ∈ T.1, q i = i then (1 : ℝ) else 0)
          (s := (Finset.univ : Finset K)) ?_ (Finset.mem_univ S')
        intro T hT
        positivity
      rw [ite_eq_left hSfixed] at hsingle
      exact hsingle
    · rw [ite_eq_right hq]
      exact Finset.sum_nonneg (fun T hT => by positivity)
  have havg := Probability.avg_le_avg hpoint
  calc
    Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun i => q i = i)).card then (1 : ℝ) else 0) ≤
      Probability.avg (fun q : Equiv.Perm (Fin n) =>
        ∑ S : K, if ∀ i ∈ S.1, q i = i then (1 : ℝ) else 0) := havg
    _ = ∑ S : K, Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if ∀ i ∈ S.1, q i = i then (1 : ℝ) else 0) := by
      simpa using Probability.avg_sum_comm
        (fun q : Equiv.Perm (Fin n) => fun S : K =>
          if ∀ i ∈ S.1, q i = i then (1 : ℝ) else 0)
    _ = ∑ S : K, ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Probability.avg_dite_indicator]
      rw [← Slice.card_subtype_eq_card_filter]
      rw [matchingKernelSpectral_perm_fixing_finset_card S.1]
      simp only [Fintype.card_perm, Fintype.card_fin]
      have hScard : S.1.card = m :=
        (Finset.mem_powersetCard.mp S.2).2
      simp only [hScard]
    _ = ((A.card.choose m : ℕ) : ℝ) *
          ((Nat.factorial (n - m) : ℕ) : ℝ) /
            ((Nat.factorial n : ℕ) : ℝ) := by
      rw [Finset.sum_const]
      simp [K, Finset.card_powersetCard]
      ring

/-- The probability that a pair of permutations is self-good is at most
`C(t, t - t/2 + 1) · (n - (t - t/2 + 1))! / n!`. The proof changes variables to the relative
permutation and takes a union bound over subsets of self edges. -/

lemma matchingKernelSpectral_selfGood_avg_le_factorial_count
    {n t : ℕ} (ht : t ≤ n) :
    Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
      ((Nat.choose t (t - t / 2 + 1) : ℕ) : ℝ) *
        ((Nat.factorial (n - (t - t / 2 + 1)) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
  classical
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => j.val < t)
  let m : ℕ := t - t / 2 + 1
  have hcov :
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) =
        Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
            (1 : ℝ) else 0) := by
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) =
        Probability.avg (fun p : Equiv.Perm (Fin n) =>
          Probability.avg (fun r : Equiv.Perm (Fin n) =>
            if matchingKernelSpectralSelfGood ht p r then (1 : ℝ) else 0)) := by
          simpa only using
            Probability.avg_prod_eq_avg_avg
              (fun p : Equiv.Perm (Fin n) => fun r : Equiv.Perm (Fin n) =>
                if matchingKernelSpectralSelfGood ht p r then (1 : ℝ) else 0)
      _ = Probability.avg (fun p : Equiv.Perm (Fin n) =>
            Probability.avg (fun q : Equiv.Perm (Fin n) =>
              if matchingKernelSpectralSelfGood ht p (p.trans q) then
                (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro p
        let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
          { toFun := fun q => p.trans q
            invFun := fun r => p.symm.trans r
            left_inv := by
              intro q
              ext x
              simp [Equiv.trans_apply]
            right_inv := by
              intro r
              ext x
              simp [Equiv.trans_apply] }
        symm
        exact Probability.avg_equiv e (fun r : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralSelfGood ht p r then (1 : ℝ) else 0)
      _ = Probability.avg (fun p : Equiv.Perm (Fin n) =>
            Probability.avg (fun q : Equiv.Perm (Fin n) =>
              if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
                (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro p
        apply Probability.avg_eq_of_const
        intro q
        simp [matchingKernelSpectralSelfGood, matchingKernelSpectralGood,
          matchingKernelSpectralBadAt, matchingKernelSpectralSelfEdge,
          Equiv.trans_apply]
      _ = Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
            (1 : ℝ) else 0) := by
        have hconst := Probability.avg_const
          (α := Equiv.Perm (Fin n))
          (Probability.avg (fun q : Equiv.Perm (Fin n) =>
            if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
              (1 : ℝ) else 0))
        simpa using hconst
  have hpoint : ∀ q : Equiv.Perm (Fin n),
      (if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
        (1 : ℝ) else 0) ≤
        if m ≤ (A.filter (fun j => q j = j)).card then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q
    · rw [ite_eq_left hq, ite_eq_left]
      have hself :=
        matchingKernelSpectralSelfGood_selfEdge_card_gt_complement_half
          ht (Equiv.refl (Fin n)) q hq
      have hfilter :
          (Finset.univ.filter (fun i : Fin t =>
            matchingKernelSpectralSelfEdge ht (Equiv.refl (Fin n)) q i)).card =
            (A.filter (fun j => q j = j)).card := by
        let e : Fin t ↪ Fin n :=
          ⟨matchingKernelSpectralIndex ht, by
            intro i j hij
            apply Fin.ext
            change matchingKernelSpectralIndex ht i =
              matchingKernelSpectralIndex ht j at hij
            simpa [matchingKernelSpectralIndex] using congrArg Fin.val hij⟩
        have hA : A = Finset.univ.map e := by
          ext j
          constructor
          · intro hj
            have hjlt : j.val < t := by simpa [A] using hj
            exact Finset.mem_map.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, by
              apply Fin.ext
              rfl⟩
          · intro hj
            rcases Finset.mem_map.mp hj with ⟨i, hi, hije⟩
            have hjlt : j.val < t := by
              rw [← hije]
              change i.val < t
              exact i.isLt
            simpa [A] using hjlt
        rw [hA, Finset.filter_map, Finset.card_map]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        change q (matchingKernelSpectralIndex ht i) =
            matchingKernelSpectralIndex ht i ↔
          matchingKernelSpectralSelfEdge ht (Equiv.refl (Fin n)) q i
        simp [matchingKernelSpectralSelfEdge, matchingKernelSpectralIndex]
      rw [← hfilter]
      omega
    · rw [ite_eq_right hq]
      positivity
  have havg := Probability.avg_le_avg hpoint
  calc
    _ = Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if matchingKernelSpectralSelfGood ht (Equiv.refl (Fin n)) q then
        (1 : ℝ) else 0) := hcov
    _ ≤ Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun j => q j = j)).card then (1 : ℝ) else 0) := havg
    _ ≤ ((A.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) :=
      matchingKernelSpectral_avg_perm_fixed_subset A m
    _ = ((Nat.choose t (t - t / 2 + 1) : ℕ) : ℝ) *
        ((Nat.factorial (n - (t - t / 2 + 1)) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
      have hAcard : A.card = t := by
        have he : Fin t ≃ {j : Fin n // j.val < t} := by
          exact Equiv.ofBijective
            (fun i : Fin t =>
              ⟨⟨i.val, lt_of_lt_of_le i.isLt ht⟩, i.isLt⟩)
            ⟨by
              intro i j hij
              apply Fin.ext
              exact congrArg (fun x => x.1.1) hij
            , by
              intro j
              exact ⟨⟨j.1.val, j.2⟩, Subtype.ext rfl⟩⟩
        have hsubcard : Fintype.card {j : Fin n // j.val < t} = t := by
          rw [← Fintype.card_congr he]
          simp
        simpa [A] using
          (Fintype.card_subtype (fun j : Fin n => j.val < t)).symm.trans
            (by exact hsubcard)
      simp [hAcard, m]

lemma matchingKernelSpectral_good_avg_le_image_count
    {n t : ℕ} (ht : t ≤ n) :
    Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
      ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial (n - ((t + 1) / 2)) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
  classical
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => j.val < t)
  let m : ℕ := (t + 1) / 2
  have hcov :
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) =
        Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
            (1 : ℝ) else 0) := by
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) =
        Probability.avg (fun p : Equiv.Perm (Fin n) =>
          Probability.avg (fun r : Equiv.Perm (Fin n) =>
            if matchingKernelSpectralGood ht p r then (1 : ℝ) else 0)) := by
          simpa only using
            Probability.avg_prod_eq_avg_avg
              (fun p : Equiv.Perm (Fin n) => fun r : Equiv.Perm (Fin n) =>
                if matchingKernelSpectralGood ht p r then (1 : ℝ) else 0)
      _ = Probability.avg (fun p : Equiv.Perm (Fin n) =>
            Probability.avg (fun q : Equiv.Perm (Fin n) =>
              if matchingKernelSpectralGood ht p (p.trans q) then
                (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro p
        let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
          { toFun := fun q => p.trans q
            invFun := fun r => p.symm.trans r
            left_inv := by
              intro q
              ext x
              simp [Equiv.trans_apply]
            right_inv := by
              intro r
              ext x
              simp [Equiv.trans_apply] }
        symm
        exact Probability.avg_equiv e (fun r : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralGood ht p r then (1 : ℝ) else 0)
      _ = Probability.avg (fun p : Equiv.Perm (Fin n) =>
            Probability.avg (fun q : Equiv.Perm (Fin n) =>
              if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
                (1 : ℝ) else 0)) := by
        apply Probability.avg_eq_of_const
        intro p
        apply Probability.avg_eq_of_const
        intro q
        simp [matchingKernelSpectralGood, matchingKernelSpectralBadAt,
          Equiv.trans_apply]
      _ = Probability.avg (fun q : Equiv.Perm (Fin n) =>
          if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
            (1 : ℝ) else 0) := by
        have hconst := Probability.avg_const
          (α := Equiv.Perm (Fin n))
          (Probability.avg (fun q : Equiv.Perm (Fin n) =>
            if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
              (1 : ℝ) else 0))
        simpa using hconst
  have hpoint : ∀ q : Equiv.Perm (Fin n),
      (if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
        (1 : ℝ) else 0) ≤
        if m ≤ (A.filter (fun j => q j ∈ A)).card then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q
    · rw [ite_eq_left hq, ite_eq_left]
      simpa [A, m] using
        matchingKernelSpectral_good_refl_internal_image ht q hq
    · rw [ite_eq_right hq]
      positivity
  have havg := Probability.avg_le_avg hpoint
  calc
    _ = Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if matchingKernelSpectralGood ht (Equiv.refl (Fin n)) q then
        (1 : ℝ) else 0) := hcov
    _ ≤ Probability.avg (fun q : Equiv.Perm (Fin n) =>
      if m ≤ (A.filter (fun j => q j ∈ A)).card then (1 : ℝ) else 0) := havg
    _ ≤ ((A.card.choose m : ℕ) : ℝ) *
        ((A.card.choose m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) :=
      matchingKernelSpectral_avg_perm_maps_some_subset A m
    _ = ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial (n - ((t + 1) / 2)) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) := by
      have he : Fin t ≃ {j : Fin n // j.val < t} := by
        exact Equiv.ofBijective
          (fun i : Fin t =>
            ⟨⟨i.val, lt_of_lt_of_le i.isLt ht⟩, i.isLt⟩)
          ⟨by
            intro i j hij
            apply Fin.ext
            exact congrArg (fun x => x.1.1) hij
          , by
            intro j
            exact ⟨⟨j.1.val, j.2⟩, Subtype.ext rfl⟩⟩
      have hsubcard : Fintype.card {j : Fin n // j.val < t} = t := by
        rw [← Fintype.card_congr he]
        simp
      have hAcard : A.card = t := by
        simpa [A] using
          (Fintype.card_subtype (fun j : Fin n => j.val < t)).symm.trans
            (by exact hsubcard)
      simp [hAcard, m]

/-- `C(t, m) / C(n, m) ≤ (t / n)^m` for `m ≤ t ≤ n`, one of the elementary estimates of ABSS25
Appendix A.2 used in the cutoff arithmetic. -/

lemma matchingKernelSpectral_choose_ratio_le_pow
    {n t m : ℕ} (hn : 0 < n) (hm : m ≤ t) (ht : t ≤ n) :
    ((Nat.choose t m : ℕ) : ℝ) / (Nat.choose n m : ℕ) ≤
      ((t : ℝ) / (n : ℝ)) ^ m := by
  have hdesc_t : (t.descFactorial m : ℝ) =
      ∏ i ∈ Finset.range m, ((t : ℝ) - (i : ℝ)) := by
    symm
    exact ForMathlib.prod_sub_eq_descFactorial hm
  have hdesc_n : (n.descFactorial m : ℝ) =
      ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) := by
    symm
    exact ForMathlib.prod_sub_eq_descFactorial (hm.trans ht)
  have hprod :
      ∏ i ∈ Finset.range m, ((t : ℝ) - (i : ℝ)) ≤
        ∏ i ∈ Finset.range m,
          (((n : ℝ) - (i : ℝ)) * ((t : ℝ) / (n : ℝ))) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hit : i ≤ t := (Nat.lt_of_lt_of_le hi_lt hm).le
      have hti : (i : ℝ) ≤ t := by exact_mod_cast hit
      linarith
    · intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hit : i ≤ t := (Nat.lt_of_lt_of_le hi_lt hm).le
      have hni_nat : i ≤ n :=
        (Nat.lt_of_lt_of_le hi_lt (hm.trans ht)).le
      have hti : (i : ℝ) ≤ t := by exact_mod_cast hit
      have hni : (i : ℝ) ≤ n := by exact_mod_cast hni_nat
      have htnR : (t : ℝ) ≤ n := by exact_mod_cast ht
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_eq_mul_inv]
      field_simp
      nlinarith
  have hprod' :
      (t.descFactorial m : ℝ) ≤
        (n.descFactorial m : ℝ) * ((t : ℝ) / (n : ℝ)) ^ m := by
    rw [hdesc_t, hdesc_n]
    calc
      (∏ i ∈ Finset.range m, ((t : ℝ) - (i : ℝ))) ≤
          ∏ i ∈ Finset.range m,
            (((n : ℝ) - (i : ℝ)) * ((t : ℝ) / (n : ℝ))) := hprod
      _ = (∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ))) *
          ((t : ℝ) / (n : ℝ)) ^ m := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        simp
  have hchoose :
      ((Nat.choose t m : ℕ) : ℝ) / (Nat.choose n m : ℕ) =
        (t.descFactorial m : ℝ) / (n.descFactorial m : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  rw [hchoose]
  have hden : 0 < (n.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (hm.trans ht))
  exact (div_le_iff₀ hden).2 (by simpa [mul_comm] using hprod')

lemma matchingKernelSpectral_good_count_le_power
    {n t m : ℕ} (hn : 0 < n) (hm : m ≤ t) (ht : t ≤ n) :
    ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) ≤
      ((2 ^ t : ℕ) : ℝ) * ((t : ℝ) / (n : ℝ)) ^ m := by
  have heq : ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.factorial m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) =
      ((Nat.choose t m : ℕ) : ℝ) *
        (((Nat.choose t m : ℕ) : ℝ) / ((Nat.choose n m : ℕ) : ℝ)) := by
    have hchoose := Nat.choose_mul_factorial_mul_factorial (n := n) (k := m)
      (hm.trans ht)
    have hcast : (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (n - m) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hchoose
    rw [show (Nat.factorial n : ℝ) =
        (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) *
          (Nat.factorial (n - m) : ℝ) by exact hcast.symm]
    field_simp
  rw [heq]
  have hct : (Nat.choose t m : ℝ) ≤ (2 ^ t : ℕ) := by
    exact_mod_cast Nat.choose_le_two_pow t m
  have hratio := matchingKernelSpectral_choose_ratio_le_pow hn hm ht
  have hpow0 : 0 ≤ ((t : ℝ) / (n : ℝ)) ^ m := by positivity
  calc
    (Nat.choose t m : ℝ) *
        (((Nat.choose t m : ℕ) : ℝ) / ((Nat.choose n m : ℕ) : ℝ)) ≤
        (Nat.choose t m : ℝ) * ((t : ℝ) / (n : ℝ)) ^ m := by
      exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ ≤ ((2 ^ t : ℕ) : ℝ) * ((t : ℝ) / (n : ℝ)) ^ m :=
      mul_le_mul_of_nonneg_right hct hpow0

lemma matchingKernelSpectral_selfGood_count_le_inv_factorial
    {n t m : ℕ} (hm : m ≤ t) (ht : t ≤ n) :
    ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) ≤
      1 / ((Nat.factorial m : ℕ) : ℝ) := by
  have hchoose : (Nat.choose t m : ℕ) ≤ Nat.choose n m :=
    Nat.choose_le_choose m ht
  have hchooseR : (Nat.choose t m : ℝ) ≤ Nat.choose n m := by
    exact_mod_cast hchoose
  have hpos : 0 < (Nat.choose n m : ℝ) := by
    exact_mod_cast Nat.choose_pos (hm.trans ht)
  have heq : ((Nat.choose t m : ℕ) : ℝ) *
        ((Nat.factorial (n - m) : ℕ) : ℝ) /
      ((Nat.factorial n : ℕ) : ℝ) =
      ((Nat.choose t m : ℕ) : ℝ) / ((Nat.choose n m : ℕ) : ℝ) /
        ((Nat.factorial m : ℕ) : ℝ) := by
    have hchooseEq := Nat.choose_mul_factorial_mul_factorial (n := n) (k := m)
      (hm.trans ht)
    have hcast : (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) *
        (Nat.factorial (n - m) : ℝ) = (Nat.factorial n : ℝ) := by
      exact_mod_cast hchooseEq
    rw [show (Nat.factorial n : ℝ) =
        (Nat.choose n m : ℝ) * (Nat.factorial m : ℝ) *
          (Nat.factorial (n - m) : ℝ) by exact hcast.symm]
    field_simp
  rw [heq]
  have hfacpos : 0 < (Nat.factorial m : ℝ) := by positivity
  have hratio : (Nat.choose t m : ℝ) / (Nat.choose n m : ℕ) ≤ 1 := by
    exact (div_le_iff₀ hpos).2 (by linarith)
  exact div_le_div_of_nonneg_right hratio (le_of_lt hfacpos)

lemma matchingKernelSpectral_good_count_low_cutoff
    {n t : ℕ} (hn2 : 2 ≤ n) (ht1 : 1 ≤ t) (ht : t ≤ n)
    (hcut : (t : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ)) :
    ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial ((t + 1) / 2) : ℕ) : ℝ) *
        ((Nat.factorial (n - ((t + 1) / 2)) : ℕ) : ℝ) /
          ((Nat.factorial n : ℕ) : ℝ) ≤
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
  by_cases ht_one : t = 1
  · subst t
    have hfac : (Nat.factorial (n - 1) : ℝ) * (n : ℝ) =
        (Nat.factorial n : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (n := n) (k := 1)
        (by omega : 1 ≤ n)
      simp [Nat.descFactorial] at h
      exact_mod_cast h
    have hcount :
        ((Nat.choose 1 ((1 + 1) / 2) : ℕ) : ℝ) *
            ((Nat.choose 1 ((1 + 1) / 2) : ℕ) : ℝ) *
            ((Nat.factorial ((1 + 1) / 2) : ℕ) : ℝ) *
            ((Nat.factorial (n - ((1 + 1) / 2)) : ℕ) : ℝ) /
              ((Nat.factorial n : ℕ) : ℝ) = 1 / (n : ℝ) := by
      norm_num
      field_simp
      nlinarith
    rw [hcount]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow : (1 : ℝ) / n ≤ Real.rpow (n : ℝ) (-(1 / 64 : ℝ)) := by
      calc
        (1 : ℝ) / n = (n : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_one]
          simp
        _ ≤ Real.rpow (n : ℝ) (-(1 / 64 : ℝ)) := by
          exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    simpa only [Nat.cast_one, one_mul, mul_one] using hpow
  · have ht2 : 2 ≤ t := by omega
    let m : ℕ := (t + 1) / 2
    have hn : 0 < n := by omega
    have hnm : (0 : ℝ) < n := by exact_mod_cast hn
    have hbase : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
    have hbase_pos : (0 : ℝ) < (t : ℝ) / n := by positivity
    have hbase_one : (t : ℝ) / n ≤ 1 := by
      apply (div_le_iff₀ hnm).2
      norm_num
      exact_mod_cast ht
    have htm : t ≤ 2 * m := by
      dsimp [m]
      omega
    have htmR : (t : ℝ) / 2 ≤ (m : ℝ) := by
      have htmR' : (t : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast htm
      linarith
    have h16 : 16 ≤ n := by
      have htwo : (2 : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) := by
        calc
          (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
          _ ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) := hcut
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 4
      have hr : (Real.rpow (n : ℝ) (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) := by
        norm_num [pow_succ]
        rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
        rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
        rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
        norm_num
      rw [hr] at hp
      norm_num at hp ⊢
      exact_mod_cast hp
    have h2root : (2 : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) := by
      have h16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16
      have hroot : Real.rpow (16 : ℝ) (1 / 4 : ℝ) ≤
          Real.rpow (n : ℝ) (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h16R (by norm_num)
      have h16root : Real.rpow (16 : ℝ) (1 / 4 : ℝ) = 2 := by
        have hpow : (2 : ℝ) ^ (4 : ℝ) = 16 := by
          change (2 : ℝ) ^ ((4 : ℕ) : ℝ) = 16
          rw [Real.rpow_natCast]
          norm_num
        have h := Real.rpow_mul (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)
          (4 : ℝ) (1 / 4 : ℝ)
        have h' : Real.rpow (2 : ℝ) (4 * (1 / 4 : ℝ)) =
            Real.rpow (16 : ℝ) (1 / 4 : ℝ) := by
          calc
            _ = Real.rpow ((2 : ℝ) ^ (4 : ℝ)) (1 / 4 : ℝ) := h
            _ = _ := by rw [hpow]
        rw [show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num] at h'
        simpa using h'.symm
      rw [h16root] at hroot
      exact hroot
    have h2pow : ((2 ^ t : ℕ) : ℝ) ≤
        Real.rpow (n : ℝ) ((1 / 4 : ℝ) * (t : ℝ)) := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2root t
      calc
        ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by norm_num
        _ ≤ (Real.rpow (n : ℝ) (1 / 4 : ℝ)) ^ t := hpow
        _ = Real.rpow (n : ℝ) ((1 / 4 : ℝ) * (t : ℝ)) := by
          calc
            _ = Real.rpow (Real.rpow (n : ℝ) (1 / 4 : ℝ)) (t : ℝ) :=
              (Real.rpow_natCast _ t).symm
            _ = _ := (Real.rpow_mul (by exact_mod_cast hn.le) _ _).symm
    have hxn : (t : ℝ) / n ≤ Real.rpow (n : ℝ) (-3 / 4 : ℝ) := by
      have hden : Real.rpow (n : ℝ) (1 : ℝ) = (n : ℝ) := Real.rpow_one _
      have hsub := Real.rpow_sub (x := (n : ℝ))
        (by exact_mod_cast hn : (0 : ℝ) < n) (1 / 4 : ℝ) (1 : ℝ)
      calc
        (t : ℝ) / n ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) / n :=
          div_le_div_of_nonneg_right hcut (le_of_lt hnm)
        _ = Real.rpow (n : ℝ) (1 / 4 : ℝ) / Real.rpow (n : ℝ) 1 := by
          rw [hden]
        _ = Real.rpow (n : ℝ) ((1 / 4 : ℝ) - 1) := hsub.symm
        _ = Real.rpow (n : ℝ) (-3 / 4 : ℝ) := by congr 1; norm_num
    have hxm : ((t : ℝ) / n) ^ m ≤
        Real.rpow (n : ℝ) ((-3 / 4 : ℝ) * ((t : ℝ) / 2)) := by
      have hxm0 := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_one htmR
      have htR : (0 : ℝ) ≤ (t : ℝ) / 2 := by positivity
      calc
        ((t : ℝ) / n) ^ m =
            Real.rpow ((t : ℝ) / n) (m : ℝ) := (Real.rpow_natCast _ m).symm
        _ ≤ Real.rpow ((t : ℝ) / n) ((t : ℝ) / 2) := hxm0
        _ ≤ Real.rpow (n : ℝ) ((-3 / 4 : ℝ) * ((t : ℝ) / 2)) := by
          calc
            _ ≤ Real.rpow (Real.rpow (n : ℝ) (-3 / 4 : ℝ)) ((t : ℝ) / 2) :=
              Real.rpow_le_rpow hbase hxn htR
            _ = _ := (Real.rpow_mul (by exact_mod_cast hn.le) _ _).symm
    have hcount := matchingKernelSpectral_good_count_le_power
      (n := n) (t := t) (m := m) hn (by dsimp [m]; omega) ht
    calc
      _ ≤ ((2 ^ t : ℕ) : ℝ) * ((t : ℝ) / n) ^ m := by simpa [m] using hcount
      _ ≤ Real.rpow (n : ℝ) ((1 / 4 : ℝ) * (t : ℝ)) *
          ((t : ℝ) / n) ^ m := mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ ≤ Real.rpow (n : ℝ) ((1 / 4 : ℝ) * (t : ℝ)) *
          Real.rpow (n : ℝ) ((-3 / 4 : ℝ) * ((t : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hxm (by
          exact Real.rpow_nonneg (by exact_mod_cast hn.le) _)
      _ = Real.rpow (n : ℝ) (-((1 / 8 : ℝ) * (t : ℝ))) := by
        have hadd := Real.rpow_add (x := (n : ℝ))
          (by exact_mod_cast hn : (0 : ℝ) < n)
          ((1 / 4 : ℝ) * (t : ℝ)) ((-3 / 4 : ℝ) * ((t : ℝ) / 2))
        calc
          _ = Real.rpow (n : ℝ)
              ((1 / 4 : ℝ) * (t : ℝ) + (-3 / 4 : ℝ) * ((t : ℝ) / 2)) :=
            hadd.symm
          _ = _ := by congr 1; ring
      _ ≤ Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact_mod_cast (show 1 ≤ n by omega)
        · have htR : (0 : ℝ) ≤ t := by positivity
          nlinarith

lemma matchingKernelSpectral_selfGood_count_high_cutoff
    {n t : ℕ} (hn2 : 2 ≤ n) (ht1 : 1 ≤ t)
    (hhigh : Real.rpow (n : ℝ) (1 / 4 : ℝ) < (t : ℝ)) :
    1 / ((Nat.factorial (t - t / 2 + 1) : ℕ) : ℝ) ≤
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
  have hn : 0 < n := by omega
  by_cases ht7 : 7 ≤ t
  · have hpow := pow_lt_pow_left₀ hhigh
      (Real.rpow_nonneg (by exact_mod_cast hn.le) _)
      (by norm_num : (4 : ℕ) ≠ 0)
    have hr : (Real.rpow (n : ℝ) (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) := by
      norm_num [pow_succ]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      norm_num
    have hn_lt_t4 : (n : ℝ) < (t : ℝ) ^ (4 : ℕ) := by
      rw [← hr]
      exact hpow
    have hnt :
        Real.rpow (n : ℝ) ((t : ℝ) / 64) <
          Real.rpow (t : ℝ) ((t : ℝ) / 16) := by
      have hexp : 0 < (t : ℝ) / 64 := by positivity
      have hnt' := Real.rpow_lt_rpow (by exact_mod_cast hn.le) hn_lt_t4 hexp
      calc
        Real.rpow (n : ℝ) ((t : ℝ) / 64) <
            Real.rpow ((t : ℝ) ^ (4 : ℕ)) ((t : ℝ) / 64) := hnt'
        _ = Real.rpow (t : ℝ) ((t : ℝ) / 16) := by
          have ht_rpow4 :
              Real.rpow (t : ℝ) (4 : ℝ) = (t : ℝ) ^ (4 : ℕ) :=
            Real.rpow_natCast _ _
          calc
            _ = Real.rpow (Real.rpow (t : ℝ) (4 : ℝ)) ((t : ℝ) / 64) := by
              rw [ht_rpow4]
            _ = Real.rpow (t : ℝ) ((4 : ℝ) * ((t : ℝ) / 64)) :=
              (Real.rpow_mul (x := (t : ℝ)) (by positivity)
                (4 : ℝ) ((t : ℝ) / 64)).symm
            _ = _ := by
              congr 1
              ring
    have hfac : Real.rpow (t : ℝ) ((t : ℝ) / 16) ≤
        (Nat.factorial (t - t / 2 + 1) : ℝ) := by
      let m : ℕ := t - t / 2 + 1
      let k : ℕ := m / 2
      have hm_ge : 2 * k ≤ m := by
        dsimp [k]
        omega
      have hk_m : k ≤ m := by omega
      have htkNat : t ≤ 4 * k := by
        dsimp [k, m]
        omega
      have htk : (t : ℝ) / 4 ≤ (k : ℝ) := by
        have htkR : (t : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast htkNat
        linarith
      have hkpos : 0 < k := by
        dsimp [k, m]
        omega
      have hkk : k ≤ m - k := by omega
      have hpow : k ^ k ≤ k ^ (m - k) :=
        Nat.pow_le_pow_right hkpos hkk
      have hfac' := Nat.factorial_mul_pow_sub_le_factorial
        (n := k) (m := m) hk_m
      have hmul : k ^ (m - k) ≤ k.factorial * k ^ (m - k) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
      have hfacNat : k ^ k ≤ m.factorial := hpow.trans (hmul.trans hfac')
      have hfacR : (k : ℝ) ^ k ≤ (m.factorial : ℝ) := by
        exact_mod_cast hfacNat
      have hbase : (1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (show 1 ≤ k by omega)
      have hpow_base :
          Real.rpow (t : ℝ) ((t : ℝ) / 16) ≤
            Real.rpow ((t : ℝ) / 4) ((t : ℝ) / 4) := by
        have ht3' : (343 : ℝ) ≤ (t : ℝ) ^ (3 : ℕ) := by
          have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7)
            (by exact_mod_cast ht7 : (7 : ℝ) ≤ (t : ℝ)) 3
          calc
            (343 : ℝ) = (7 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (t : ℝ) ^ (3 : ℕ) := h
        have ht3 : (256 : ℝ) ≤ (t : ℝ) ^ (3 : ℕ) := by linarith
        have h4 : (t : ℝ) ≤ ((t : ℝ) / 4) ^ (4 : ℕ) := by
          have hmul3 := mul_le_mul_of_nonneg_right ht3
            (by positivity : (0 : ℝ) ≤ t)
          nlinarith
        have hpow0 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ t) h4
          (by positivity : (0 : ℝ) ≤ (t : ℝ) / 16)
        have hbase4 :
            Real.rpow ((t : ℝ) / 4) (4 : ℝ) = ((t : ℝ) / 4) ^ (4 : ℕ) :=
          Real.rpow_natCast _ _
        calc
          Real.rpow (t : ℝ) ((t : ℝ) / 16) ≤
              Real.rpow (((t : ℝ) / 4) ^ (4 : ℕ)) ((t : ℝ) / 16) := hpow0
          _ = Real.rpow (Real.rpow ((t : ℝ) / 4) (4 : ℝ))
              ((t : ℝ) / 16) := by
            rw [hbase4]
          _ = Real.rpow ((t : ℝ) / 4)
              ((4 : ℝ) * ((t : ℝ) / 16)) :=
            (Real.rpow_mul (x := (t : ℝ) / 4)
              (by positivity) (4 : ℝ) ((t : ℝ) / 16)).symm
          _ = Real.rpow ((t : ℝ) / 4) ((t : ℝ) / 4) := by
            congr 1
            ring
      have hpow_k :
          Real.rpow ((t : ℝ) / 4) ((t : ℝ) / 4) ≤ (k : ℝ) ^ k := by
        calc
          Real.rpow ((t : ℝ) / 4) ((t : ℝ) / 4) ≤
              Real.rpow (k : ℝ) ((t : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) htk (by positivity)
          _ ≤ Real.rpow (k : ℝ) (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase
              (by exact_mod_cast htk)
          _ = (k : ℝ) ^ k := Real.rpow_natCast _ _
      simpa [m] using hpow_base.trans (hpow_k.trans hfacR)
    have hposA : 0 < Real.rpow (n : ℝ) ((t : ℝ) / 64) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hposFac : 0 < (Nat.factorial (t - t / 2 + 1) : ℝ) := by
      positivity
    have hone : 1 / (Nat.factorial (t - t / 2 + 1) : ℝ) ≤
        1 / Real.rpow (n : ℝ) ((t : ℝ) / 64) :=
      one_div_le_one_div_of_le hposA (le_trans (le_of_lt hnt) hfac)
    calc
      1 / (Nat.factorial (t - t / 2 + 1) : ℝ) ≤
          1 / Real.rpow (n : ℝ) ((t : ℝ) / 64) := hone
      _ = Real.rpow (n : ℝ) (-((t : ℝ) / 64)) := by
        change 1 / ((n : ℝ) ^ ((t : ℝ) / 64)) =
          (n : ℝ) ^ (-((t : ℝ) / 64))
        simpa [one_div] using
          (Real.rpow_neg (x := (n : ℝ))
            (by exact_mod_cast hn.le) ((t : ℝ) / 64)).symm
      _ = Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
        have h_exp : -((t : ℝ) / 64) =
            -((1 / 64 : ℝ) * (t : ℝ)) := by ring
        exact congrArg (Real.rpow (n : ℝ)) h_exp
  · have ht6 : t ≤ 6 := by omega
    have hpow := pow_lt_pow_left₀ hhigh
      (Real.rpow_nonneg (by exact_mod_cast hn.le) _)
      (by norm_num : (4 : ℕ) ≠ 0)
    have hr : (Real.rpow (n : ℝ) (1 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) := by
      norm_num [pow_succ]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n)]
      norm_num
    have hn_lt_t4 : (n : ℝ) < (t : ℝ) ^ (4 : ℕ) := by
      rw [← hr]
      exact hpow
    have hbound :
        Real.rpow (n : ℝ) ((t : ℝ) / 64) ≤
          Real.rpow (t : ℝ) ((t : ℝ) / 16) := by
      calc
        Real.rpow (n : ℝ) ((t : ℝ) / 64) ≤
            Real.rpow ((t : ℝ) ^ (4 : ℕ)) ((t : ℝ) / 64) := by
          exact le_of_lt (Real.rpow_lt_rpow (by exact_mod_cast hn.le)
            hn_lt_t4 (by positivity))
        _ = Real.rpow (t : ℝ) ((t : ℝ) / 16) := by
          have ht_rpow4 :
              Real.rpow (t : ℝ) (4 : ℝ) = (t : ℝ) ^ (4 : ℕ) :=
            Real.rpow_natCast _ _
          calc
            _ = Real.rpow (Real.rpow (t : ℝ) (4 : ℝ)) ((t : ℝ) / 64) := by
              rw [ht_rpow4]
            _ = Real.rpow (t : ℝ) ((4 : ℝ) * ((t : ℝ) / 64)) :=
              (Real.rpow_mul (x := (t : ℝ)) (by positivity)
                (4 : ℝ) ((t : ℝ) / 64)).symm
            _ = _ := by
              congr 1
              ring
    have hbase :
        Real.rpow (t : ℝ) ((t : ℝ) / 16) ≤
          Real.rpow (6 : ℝ) ((t : ℝ) / 16) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht6) (by positivity)
    have hexp :
        Real.rpow (6 : ℝ) ((t : ℝ) / 16) ≤
          Real.rpow (6 : ℝ) ((3 : ℝ) / 8) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · norm_num
      · have htR : (t : ℝ) ≤ 6 := by exact_mod_cast ht6
        nlinarith
    have h6 : Real.rpow (6 : ℝ) ((3 : ℝ) / 8) ≤ 2 := by
      have hpowbase : (6 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have hpowroot := Real.rpow_le_rpow (by positivity) hpowbase
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 8)
      calc
        Real.rpow (6 : ℝ) ((3 : ℝ) / 8) =
            Real.rpow (Real.rpow (6 : ℝ) (3 : ℝ)) ((1 : ℝ) / 8) := by
          have hmulr := Real.rpow_mul (x := (6 : ℝ))
            (by norm_num : (0 : ℝ) ≤ 6) (3 : ℝ) ((1 : ℝ) / 8)
          calc
            _ = Real.rpow (6 : ℝ) ((3 : ℝ) * ((1 : ℝ) / 8)) := by
              congr 1
              ring
            _ = _ := hmulr
        _ = Real.rpow ((6 : ℝ) ^ (3 : ℕ)) ((1 : ℝ) / 8) := by
          have h6rpow :
              Real.rpow (6 : ℝ) (3 : ℝ) = (6 : ℝ) ^ (3 : ℕ) :=
            Real.rpow_natCast _ _
          rw [h6rpow]
        _ ≤ Real.rpow ((2 : ℝ) ^ (8 : ℕ)) ((1 : ℝ) / 8) := hpowroot
        _ = 2 := by
          have h2rpow :
              Real.rpow (2 : ℝ) (8 : ℝ) = (2 : ℝ) ^ (8 : ℕ) :=
            Real.rpow_natCast _ _
          calc
            _ = Real.rpow (Real.rpow (2 : ℝ) (8 : ℝ)) ((1 : ℝ) / 8) := by
              rw [h2rpow]
            _ = Real.rpow (2 : ℝ) ((8 : ℝ) * ((1 : ℝ) / 8)) :=
              (Real.rpow_mul (x := (2 : ℝ)) (by norm_num)
                (8 : ℝ) ((1 : ℝ) / 8)).symm
            _ = 2 := by norm_num [Real.rpow_one]
    have hA : Real.rpow (n : ℝ) ((t : ℝ) / 64) ≤ 2 :=
      hbound.trans (hbase.trans (hexp.trans h6))
    have hposA : 0 < Real.rpow (n : ℝ) ((t : ℝ) / 64) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hhalf : (1 / 2 : ℝ) ≤
        Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
      have hinv : (1 / 2 : ℝ) ≤
          1 / Real.rpow (n : ℝ) ((t : ℝ) / 64) :=
        one_div_le_one_div_of_le hposA hA
      calc
        (1 / 2 : ℝ) ≤ 1 / Real.rpow (n : ℝ) ((t : ℝ) / 64) := hinv
        _ = Real.rpow (n : ℝ) (-((t : ℝ) / 64)) := by
          change 1 / ((n : ℝ) ^ ((t : ℝ) / 64)) =
            (n : ℝ) ^ (-((t : ℝ) / 64))
          simpa [one_div] using
            (Real.rpow_neg (x := (n : ℝ))
              (by exact_mod_cast hn.le) ((t : ℝ) / 64)).symm
        _ = Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := by
          have h_exp : -((t : ℝ) / 64) =
              -((1 / 64 : ℝ) * (t : ℝ)) := by ring
          exact congrArg (Real.rpow (n : ℝ)) h_exp
    have hm2 : 2 ≤ t - t / 2 + 1 := by omega
    have hfac2 : 2 ≤ Nat.factorial (t - t / 2 + 1) := by
      have hfac := Nat.factorial_mul_pow_sub_le_factorial
        (n := 2) (m := t - t / 2 + 1) hm2
      have hpow2 : 1 ≤ 2 ^ (t - t / 2 + 1 - 2) :=
        one_le_pow₀ (by norm_num)
      have hmul : 2 ≤ Nat.factorial 2 * 2 ^ (t - t / 2 + 1 - 2) := by
        have h := Nat.mul_le_mul_left 2 hpow2
        norm_num at h ⊢
        exact h
      exact hmul.trans hfac
    have hfac2R : (2 : ℝ) ≤ (Nat.factorial (t - t / 2 + 1) : ℝ) := by
      exact_mod_cast hfac2
    have hsmall : 1 / (Nat.factorial (t - t / 2 + 1) : ℝ) ≤
        (1 / 2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hfac2R
    exact hsmall.trans hhalf

/-- ABSS25 Claim 3.15: for `2 ≤ n` and `1 ≤ t ≤ n`, the probability that a uniform pair of
permutations is good is at most `n^(-t/64)` when `t ≤ n^(1/4)`, and the probability that it is
self-good is at most `n^(-t/64)` when `t > n^(1/4)`. -/

theorem matchingKernelSpectral_good_selfGood_probability_bound :
    ∀ n : ℕ, 2 ≤ n →
      ∀ t : ℕ, 1 ≤ t → ∀ ht : t ≤ n,
        ((t : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) →
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
            Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ))) ∧
        (Real.rpow (n : ℝ) (1 / 4 : ℝ) < (t : ℝ) →
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
            Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ))) := by
  intro n hn2 t ht1 ht
  constructor
  · intro hlow
    have hcount := matchingKernelSpectral_good_avg_le_image_count ht
    have hbound := matchingKernelSpectral_good_count_low_cutoff
      hn2 ht1 ht hlow
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
          ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
            ((Nat.choose t ((t + 1) / 2) : ℕ) : ℝ) *
            ((Nat.factorial ((t + 1) / 2) : ℕ) : ℝ) *
            ((Nat.factorial (n - ((t + 1) / 2)) : ℕ) : ℝ) /
              ((Nat.factorial n : ℕ) : ℝ) := hcount
      _ ≤ Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := hbound
      _ = Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) := by
        congr 1
        ring
  · intro hhigh
    have ht2 : 2 ≤ t := by
      have hnR : (1 : ℝ) < (n : ℝ) := by
        exact_mod_cast (show 1 < n by omega)
      have hroot : (1 : ℝ) < Real.rpow (n : ℝ) (1 / 4 : ℝ) := by
        have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
          hnR (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))
        simpa [Real.rpow_one] using h
      have htR : (1 : ℝ) < (t : ℝ) := lt_trans hroot hhigh
      have htNat : 1 < t := by exact_mod_cast htR
      omega
    have hcount := matchingKernelSpectral_selfGood_avg_le_factorial_count ht
    have hmajor := matchingKernelSpectral_selfGood_count_le_inv_factorial
      (m := t - t / 2 + 1) (by omega) ht
    have hbound := matchingKernelSpectral_selfGood_count_high_cutoff
      hn2 ht1 hhigh
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) ≤
          ((Nat.choose t (t - t / 2 + 1) : ℕ) : ℝ) *
            ((Nat.factorial (n - (t - t / 2 + 1)) : ℕ) : ℝ) /
              ((Nat.factorial n : ℕ) : ℝ) := hcount
      _ ≤ 1 / ((Nat.factorial (t - t / 2 + 1) : ℕ) : ℝ) := hmajor
      _ ≤ Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) := hbound
      _ = Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) := by
        congr 1
        ring

/-- ABSS25 Observation 3.17: if `t` is even and `U` is a set of `t/2` indices containing no self
edge, then all factors indexed by `U` are nonzero on at most a `2^(-t/4)` fraction of the
Boolean assignments. -/

theorem matchingKernelSpectral_nonSelfGood_support_bound
    {n t : ℕ} (ht : t ≤ n) (htEven : Even t)
    (p r : Equiv.Perm (Fin n)) (U : Finset (Fin t))
    (hUcard : U.card = t / 2)
    (hUnoself : ∀ i ∈ U, ¬ matchingKernelSpectralSelfEdge ht p r i) :
    Probability.avg (fun b : BooleanCube n =>
      if ∀ i ∈ U,
          matchingKernelSpectralFactor ht p r b i ≠ 0 then (1 : ℝ) else 0) ≤
      Real.rpow (2 : ℝ) (-((t : ℝ) / 4)) := by
  classical
  let a : U → Fin n :=
    fun i => p.symm (matchingKernelSpectralIndex ht i.1)
  let b : U → Fin n :=
    fun i => r.symm (matchingKernelSpectralIndex ht i.1)
  have hainj : Function.Injective a := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    have hidx :
        matchingKernelSpectralIndex ht i.1 =
          matchingKernelSpectralIndex ht j.1 :=
      p.symm.injective hij
    simpa [matchingKernelSpectralIndex] using congrArg Fin.val hidx
  have hne : ∀ i : U, a i ≠ b i := by
    intro i hab
    apply hUnoself i.1 i.2
    dsimp [a, b] at hab ⊢
    calc
      r (p.symm (matchingKernelSpectralIndex ht i.1)) =
          r (r.symm (matchingKernelSpectralIndex ht i.1)) := congrArg r hab
      _ = matchingKernelSpectralIndex ht i.1 := r.apply_symm_apply _
  have hsupport :
      Probability.avg (fun b0 : BooleanCube n =>
        if ∀ i ∈ U,
            matchingKernelSpectralFactor ht p r b0 i ≠ 0 then (1 : ℝ) else 0) =
        Probability.avg (fun b0 : BooleanCube n =>
          if ∀ i : U, b0 (a i) = b0 (b i) then (1 : ℝ) else 0) := by
    apply Probability.avg_eq_of_const
    intro b0
    congr 1
    apply propext
    constructor
    · intro h i
      exact (matchingKernelSpectralFactor_ne_zero_iff ht p r b0 i.1).mp
        (h i.1 i.2)
    · intro h i hiU
      exact (matchingKernelSpectralFactor_ne_zero_iff ht p r b0 i).mpr
        (h ⟨i, hiU⟩)
  have hcardEven : 2 * U.card = t := by
    rcases htEven with ⟨k, hk⟩
    omega
  have hcardSubtype : Fintype.card U = U.card := by
    simp
  have hexp :
      (Fintype.card U : ℝ) / 2 = (t : ℝ) / 4 := by
    calc
      (Fintype.card U : ℝ) / 2 = (U.card : ℝ) / 2 := by
        rw [hcardSubtype]
      _ = ((2 * U.card : ℕ) : ℝ) / 4 := by
        norm_num [Nat.cast_mul]
        ring
      _ = (t : ℝ) / 4 := by rw [hcardEven]
  calc
    Probability.avg (fun b0 : BooleanCube n =>
        if ∀ i ∈ U,
            matchingKernelSpectralFactor ht p r b0 i ≠ 0 then (1 : ℝ) else 0) =
        Probability.avg (fun b0 : BooleanCube n =>
          if ∀ i : U, b0 (a i) = b0 (b i) then (1 : ℝ) else 0) := hsupport
    _ ≤ Real.rpow (2 : ℝ) (-((Fintype.card U : ℝ) / 2)) :=
      booleanEqualityConstraint_avg_le a b hainj hne
    _ = Real.rpow (2 : ℝ) (-((t : ℝ) / 4)) := by rw [hexp]

/-- The absolute value of the cube average of the product of the factors is at most the
probability that all factors indexed by `U` are nonzero, since each factor lies in
`{-1, 0, 1}`. Together with `matchingKernelSpectral_nonSelfGood_support_bound` this is the last
step of ABSS25 Observation 3.17. -/

lemma matchingKernelSpectral_nonSelfGood_product_abs_le_support
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (U : Finset (Fin t)) :
    |Probability.avg (fun b : BooleanCube n =>
      ∏ i : Fin t, matchingKernelSpectralFactor ht p r b i)| ≤
      Probability.avg (fun b : BooleanCube n =>
        if ∀ i ∈ U,
            matchingKernelSpectralFactor ht p r b i ≠ 0 then (1 : ℝ) else 0) := by
  classical
  calc
    |Probability.avg (fun b : BooleanCube n =>
        ∏ i : Fin t, matchingKernelSpectralFactor ht p r b i)| ≤
        Probability.avg (fun b : BooleanCube n =>
          |∏ i : Fin t, matchingKernelSpectralFactor ht p r b i|) :=
      Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun b : BooleanCube n =>
        if ∀ i ∈ U,
            matchingKernelSpectralFactor ht p r b i ≠ 0 then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro b
      by_cases hsupport : ∀ i ∈ U,
          matchingKernelSpectralFactor ht p r b i ≠ 0
      · rw [ite_eq_left hsupport]
        rw [Finset.abs_prod]
        apply Finset.prod_le_one₀
        · intro i hi
          exact abs_nonneg _
        · intro i hi
          by_cases hleft : b (p.symm (matchingKernelSpectralIndex ht i))
          <;> by_cases hright : b (r.symm (matchingKernelSpectralIndex ht i))
          <;> simp [matchingKernelSpectralFactor, hleft, hright]
      · have hzero : ∃ i ∈ U,
            matchingKernelSpectralFactor ht p r b i = 0 := by
          by_contra hnozero
          apply hsupport
          intro i hi hfi
          exact hnozero ⟨i, hi, hfi⟩
        obtain ⟨i, hiU, hfi⟩ := hzero
        have hprod :
            (∏ j : Fin t, matchingKernelSpectralFactor ht p r b j) = 0 :=
          Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin t)))
            (i := i) (Finset.mem_univ i) hfi
        rw [ite_eq_right hsupport, hprod]
        simp

/-- The `i`-th factor `[a_i ∈ S] - [b_i ∈ S]` of `χ_{A,B}` at `S`, where `a_i` and `b_i` are the
`i`-th elements of `A` and `B` in increasing order. -/
def matchingKernelSpectralABFactor {N r : ℕ} (A B : Finset (Fin N))
    (hcard : A.card = B.card) (S : Slice N r) (i : Fin A.card) : ℝ :=
  (if A.orderEmbOfFin rfl i ∈ S.1 then 1 else 0) -
    (if B.orderEmbOfFin hcard.symm i ∈ S.1 then 1 else 0)

lemma matchingKernelSpectralChiAB_good_eval
    {N r : ℕ} (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice N r)
    (hgood : _root_.Slice.YoungBasis.chiABSliceCond A B hcard S.1) :
    _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
      _root_.Slice.YoungBasis.chiAB_coeff A B
        (_root_.Slice.YoungBasis.ChiABCount.selectSet A B hcard
          (fun i => decide (A.orderEmbOfFin rfl i ∈ S.1))) := by
  classical
  let c : Fin A.card → Bool := fun i =>
    decide (A.orderEmbOfFin rfl i ∈ S.1)
  let U0 : Finset (Fin N) := _root_.Slice.YoungBasis.ChiABCount.selectSet A B hcard c
  have hU0_cond : _root_.Slice.YoungBasis.chiABCond A B hcard U0 := by
    exact _root_.Slice.YoungBasis.chiABCond_selectSet A B hcard hdisj c
  have hxor :=
    (_root_.Slice.YoungBasis.chiABSliceCond_iff_xor
      (A := A) (B := B) (S := S.1) hcard).1 hgood
  have hU0_subS : U0 ⊆ S.1 := by
    intro x hx
    rcases (_root_.Slice.YoungBasis.ChiABCount.mem_selectSet_iff
      (n := N) (A := A) (B := B) hcard c x).1 hx with ⟨i, rfl⟩
    by_cases hci : c i = true
    · have ha : A.orderEmbOfFin rfl i ∈ S.1 := by
        have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
          simpa [c] using hci
        simpa [decide_eq_true_eq] using hdec
      simp [hci, ha]
    · have hci' : c i = false := by
        cases h : c i <;> simp [h] at hci ⊢
      have ha_not : A.orderEmbOfFin rfl i ∉ S.1 := by
        have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := by
          simpa [c] using hci'
        simpa [decide_eq_false_iff_not] using hdec
      have hb : B.orderEmbOfFin hcard.symm i ∈ S.1 := by
        rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
        · exact False.elim (ha_not ha')
        · exact hb'
      simp [hci, hb]
  have hfilter :
      S.1.powerset.filter (_root_.Slice.YoungBasis.chiABCond A B hcard) = {U0} := by
    ext U
    constructor
    · intro hU
      have hU_sub : U ⊆ S.1 := by
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hcond : _root_.Slice.YoungBasis.chiABCond A B hcard U :=
        (Finset.mem_filter.mp hU).2
      have hsub : U ⊆ U0 := by
        intro x hxU
        have hxS : x ∈ S.1 := hU_sub hxU
        have hxAB : x ∈ A ∪ B := hcond.2.1 hxU
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) := by
            simp
          have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by
            simpa [hRangeA] using hxA
          rcases hxRange with ⟨i, rfl⟩
          have hci : c i = true := by
            have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
              simpa [decide_eq_true_eq] using hxS
            simpa [c] using hdec
          exact (_root_.Slice.YoungBasis.ChiABCount.mem_selectSet_left_iff
            (n := N) (A := A) (B := B) hcard hdisj c i).2 hci
        · have hRangeB : Set.range (B.orderEmbOfFin hcard.symm) = (B : Set (Fin N)) := by
            simp
          have hxRange : x ∈ Set.range (B.orderEmbOfFin hcard.symm) := by
            simpa [hRangeB] using hxB
          rcases hxRange with ⟨i, rfl⟩
          have ha_not : A.orderEmbOfFin rfl i ∉ S.1 := by
            rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
            · exact False.elim (hb' hxS)
            · exact ha'
          have hci : c i = false := by
            have hdec : decide (A.orderEmbOfFin rfl i ∈ S.1) = false := by
              simpa [decide_eq_false_iff_not] using ha_not
            simpa [c] using hdec
          exact (_root_.Slice.YoungBasis.ChiABCount.mem_selectSet_right_iff
            (n := N) (A := A) (B := B) hcard hdisj c i).2 hci
      have hcardU : U.card = B.card := hcond.2.2.1
      have hcardU0 : U0.card = A.card :=
        _root_.Slice.YoungBasis.ChiABCount.card_selectSet
          (n := N) (A := A) (B := B) hcard hdisj c
      have hcardEq : U0.card ≤ U.card := by
        simp [hcardU, hcardU0, hcard]
      have hEq : U = U0 := Finset.eq_of_subset_of_card_le hsub hcardEq
      simp [hEq]
    · intro hU
      have hUeq : U = U0 := Finset.mem_singleton.mp hU
      subst hUeq
      refine Finset.mem_filter.mpr ?_
      constructor
      · exact Finset.mem_powerset.mpr hU0_subS
      · exact hU0_cond
  have heval :
      _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
        ∑ U ∈ S.1.powerset.filter (_root_.Slice.YoungBasis.chiABCond A B hcard),
          _root_.Slice.YoungBasis.chiAB_coeff A B U := by
    have h₁ :
        _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
          ∑ U ∈ S.1.powerset, _root_.Slice.YoungBasis.chiAB_coeff A B U := by
      simp [_root_.Slice.restrictSlice, _root_.Slice.YoungBasis.chiAB,
        _root_.Slice.MultilinearPoly.eval_indicatorVec]
    have h₂ :=
      _root_.Slice.YoungBasis.sum_powerset_chiAB_coeff_eq_sum_filter_chiABCond
        A B S.1 hcard
    calc
      _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
          ∑ U ∈ S.1.powerset, _root_.Slice.YoungBasis.chiAB_coeff A B U := h₁
      _ = ∑ U ∈ S.1.powerset.filter (_root_.Slice.YoungBasis.chiABCond A B hcard),
          _root_.Slice.YoungBasis.chiAB_coeff A B U := h₂
  rw [heval, hfilter]
  simp [U0, c]

lemma matchingKernelSpectralChiAB_good_product_eq_sign
    {N r : ℕ} (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (S : Slice N r)
    (hgood : _root_.Slice.YoungBasis.chiABSliceCond A B hcard S.1) :
    (∏ i : Fin A.card, matchingKernelSpectralABFactor A B hcard S i) =
      (-1 : ℝ) ^ (B.card - (S.1 ∩ A).card) := by
  classical
  have hxor :=
    (_root_.Slice.YoungBasis.chiABSliceCond_iff_xor
      (A := A) (B := B) (S := S.1) hcard).1 hgood
  have hfactor : ∀ i : Fin A.card,
      matchingKernelSpectralABFactor A B hcard S i =
        (if A.orderEmbOfFin rfl i ∈ S.1 then (1 : ℝ) else -1) := by
    intro i
    by_cases ha : A.orderEmbOfFin rfl i ∈ S.1
    · have hb : B.orderEmbOfFin hcard.symm i ∉ S.1 := by
        rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
        · exact hb'
        · exact False.elim (ha' ha)
      simp [matchingKernelSpectralABFactor, ha, hb]
    · have hb : B.orderEmbOfFin hcard.symm i ∈ S.1 := by
        rcases hxor i with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
        · exact False.elim (ha ha')
        · exact hb'
      simp [matchingKernelSpectralABFactor, ha, hb]
  rw [show (∏ i : Fin A.card, matchingKernelSpectralABFactor A B hcard S i) =
      ∏ i : Fin A.card,
        (if A.orderEmbOfFin rfl i ∈ S.1 then (1 : ℝ) else -1) by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfactor i]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, one_mul]
  have hfilter_card :
      (Finset.univ.filter (fun i : Fin A.card =>
        ¬ A.orderEmbOfFin rfl i ∈ S.1)).card =
        A.card - (S.1 ∩ A).card := by
    have himage :
        (Finset.univ.filter (fun i : Fin A.card =>
          ¬ A.orderEmbOfFin rfl i ∈ S.1)).image
            (A.orderEmbOfFin rfl) = A \ S.1 := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨by simp, Finset.mem_filter.mp hi |>.2⟩
      · intro hx
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
        have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) := by
          simp
        have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by
          simpa [hRangeA] using hxA
        obtain ⟨i, hi⟩ := hxRange
        apply Finset.mem_image.mpr
        refine ⟨i, ?_, hi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [hi] using (Finset.mem_sdiff.mp hx).2⟩
    have hcard_image := congrArg Finset.card himage
    rw [Finset.card_image_of_injective _ (A.orderEmbOfFin rfl).injective] at hcard_image
    rw [Finset.card_sdiff, Finset.inter_comm] at hcard_image
    simpa [Finset.inter_comm] using hcard_image
  rw [hfilter_card]
  rw [hcard]

lemma matchingKernelSpectralChiAB_selectSet_inter_left_eq
    {N r : ℕ} (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice N r) :
    _root_.Slice.YoungBasis.ChiABCount.selectSet A B hcard
        (fun i => decide (A.orderEmbOfFin rfl i ∈ S.1)) ∩ A =
      S.1 ∩ A := by
  classical
  ext x
  constructor
  · intro hx
    have hxU := (Finset.mem_inter.mp hx).1
    have hxA := (Finset.mem_inter.mp hx).2
    have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) := by
      simp
    have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      simpa [hRangeA] using hxA
    obtain ⟨i, hi⟩ := hxRange
    have hci : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
      apply (_root_.Slice.YoungBasis.ChiABCount.mem_selectSet_left_iff
        (n := N) (A := A) (B := B) hcard hdisj
        (fun j => decide (A.orderEmbOfFin rfl j ∈ S.1)) i).1
      simpa [hi] using hxU
    have hS : x ∈ S.1 := by
      simpa [decide_eq_true_eq, hi] using hci
    exact Finset.mem_inter.mpr ⟨hS, hxA⟩
  · intro hx
    have hxS := (Finset.mem_inter.mp hx).1
    have hxA := (Finset.mem_inter.mp hx).2
    have hRangeA : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin N)) := by
      simp
    have hxRange : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      simpa [hRangeA] using hxA
    obtain ⟨i, hi⟩ := hxRange
    have hci : decide (A.orderEmbOfFin rfl i ∈ S.1) = true := by
      simpa [decide_eq_true_eq, hi] using hxS
    have hxU : x ∈ _root_.Slice.YoungBasis.ChiABCount.selectSet A B hcard
        (fun j => decide (A.orderEmbOfFin rfl j ∈ S.1)) := by
      have hxU' := (_root_.Slice.YoungBasis.ChiABCount.mem_selectSet_left_iff
        (n := N) (A := A) (B := B) hcard hdisj
        (fun j => decide (A.orderEmbOfFin rfl j ∈ S.1)) i).2 hci
      simpa [hi] using hxU'
    exact Finset.mem_inter.mpr ⟨hxU, hxA⟩

lemma matchingKernelSpectralChiAB_good_eval_sign
    {N r : ℕ} (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice N r)
    (hgood : _root_.Slice.YoungBasis.chiABSliceCond A B hcard S.1) :
    _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
      (-1 : ℝ) ^ (B.card - (S.1 ∩ A).card) := by
  classical
  let c : Fin A.card → Bool := fun i =>
    decide (A.orderEmbOfFin rfl i ∈ S.1)
  let U0 : Finset (Fin N) := _root_.Slice.YoungBasis.ChiABCount.selectSet A B hcard c
  have hU0_cond : _root_.Slice.YoungBasis.chiABCond A B hcard U0 := by
    exact _root_.Slice.YoungBasis.chiABCond_selectSet A B hcard hdisj c
  have heval := matchingKernelSpectralChiAB_good_eval A B hcard hdisj S hgood
  have hinter : U0 ∩ A = S.1 ∩ A := by
    simpa [U0, c] using
      matchingKernelSpectralChiAB_selectSet_inter_left_eq A B hcard hdisj S
  calc
    _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
        _root_.Slice.YoungBasis.chiAB_coeff A B U0 := by
          simpa [U0, c] using heval
    _ = (-1 : ℝ) ^ (B.card - (U0 ∩ A).card) :=
      _root_.Slice.YoungBasis.chiAB_coeff_eq_sign_of_chiABCond
        A B U0 hcard hU0_cond
    _ = (-1 : ℝ) ^ (B.card - (S.1 ∩ A).card) := by rw [hinter]

lemma matchingKernelSpectralChiAB_eval_product
    {N r : ℕ} (A B : Finset (Fin N)) (hcard : A.card = B.card)
    (hdisj : Disjoint A B) (S : Slice N r) :
    _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
      ∏ i : Fin A.card, matchingKernelSpectralABFactor A B hcard S i := by
  classical
  by_cases hgood : _root_.Slice.YoungBasis.chiABSliceCond A B hcard S.1
  · calc
      _root_.Slice.restrictSlice (n := N) (r := r) (_root_.Slice.YoungBasis.chiAB A B) S =
          (-1 : ℝ) ^ (B.card - (S.1 ∩ A).card) :=
        matchingKernelSpectralChiAB_good_eval_sign A B hcard hdisj S hgood
      _ = ∏ i : Fin A.card, matchingKernelSpectralABFactor A B hcard S i :=
        (matchingKernelSpectralChiAB_good_product_eq_sign A B hcard S hgood).symm
  · have hnotxor : ¬ (∀ i : Fin A.card,
        Xor (A.orderEmbOfFin rfl i ∈ S.1)
          (B.orderEmbOfFin hcard.symm i ∈ S.1)) := by
      intro hall
      apply hgood
      exact (_root_.Slice.YoungBasis.chiABSliceCond_iff_xor
        (A := A) (B := B) (S := S.1) hcard).2 hall
    obtain ⟨i, hi⟩ := Classical.not_forall.mp hnotxor
    have hfactor : matchingKernelSpectralABFactor A B hcard S i = 0 := by
      by_cases ha : A.orderEmbOfFin rfl i ∈ S.1
      · by_cases hb : B.orderEmbOfFin hcard.symm i ∈ S.1
        · simp [matchingKernelSpectralABFactor, ha, hb]
        · exfalso
          exact hi (Or.inl ⟨ha, hb⟩)
      · by_cases hb : B.orderEmbOfFin hcard.symm i ∈ S.1
        · exfalso
          exact hi (Or.inr ⟨hb, ha⟩)
        · simp [matchingKernelSpectralABFactor, ha, hb]
    have hprod : (∏ j : Fin A.card,
        matchingKernelSpectralABFactor A B hcard S j) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hfactor
    have hsq :
        (_root_.Slice.restrictSlice (n := N) (r := r)
          (_root_.Slice.YoungBasis.chiAB A B) S) ^ 2 = 0 := by
      simpa [hgood] using
        (_root_.Slice.YoungBasis.restrictSlice_chiAB_sq_eq_indicator
          (n := N) (r := r) A B hcard hdisj S)
    have hvalue :
        _root_.Slice.restrictSlice (n := N) (r := r)
          (_root_.Slice.YoungBasis.chiAB A B) S = 0 := by
      nlinarith
    rw [hvalue, hprod]

/-- The test vector `χ_{A,B}` evaluated at the completion of the canonical matching `(p, r)` at
`b` is the product of the factors `matchingKernelSpectralFactor`. -/

theorem matchingKernelSpectralCanonical_chiAB_eq_factor
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (b : BooleanCube n) :
    Slice.restrictSlice (n := 2 * n) (r := n)
        (Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
          (matchingKernelSpectralRightSet ht))
        (matchingCompletion (matchingKernelCanonicalMatching p r) b) =
      ∏ i : Fin t, matchingKernelSpectralFactor ht p r b i := by
  let A := matchingKernelSpectralLeftSet ht
  let B := matchingKernelSpectralRightSet ht
  let S := matchingCompletion (matchingKernelCanonicalMatching p r) b
  have hA : A.card = t := matchingKernelSpectralLeftSet_card ht
  have hB : B.card = t := matchingKernelSpectralRightSet_card ht
  have hAB : A.card = B.card := hA.trans hB.symm
  have hdisj : Disjoint A B :=
    matchingKernelSpectralLeftSet_disjoint_rightSet ht
  have hgen :
      Slice.restrictSlice (n := 2 * n) (r := n)
          (Slice.YoungBasis.chiAB A B) S =
        ∏ i : Fin A.card, matchingKernelSpectralABFactor A B hAB S i :=
    matchingKernelSpectralChiAB_eval_product A B hAB hdisj S
  let e : Fin A.card ≃ Fin t := Fin.castOrderIso hA
  have hleft_orderAB :
      (fun i : Fin A.card =>
        matchingKernelLowerVertex n
          (matchingKernelSpectralIndex ht (e i))) =
        A.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      exact Finset.mem_image.mpr
        ⟨matchingKernelSpectralIndex ht (e i),
          Finset.mem_image.mpr ⟨e i, Finset.mem_univ _, rfl⟩, rfl⟩
    · intro i j hij
      change (matchingKernelLowerVertex n
        (matchingKernelSpectralIndex ht (e i))).val <
          (matchingKernelLowerVertex n
            (matchingKernelSpectralIndex ht (e j))).val
      simpa [matchingKernelLowerVertex_val, matchingKernelSpectralIndex, e] using hij
  have hright_orderAB :
      (fun i : Fin A.card =>
        matchingKernelUpperVertex n
          (matchingKernelSpectralIndex ht (e i))) =
        B.orderEmbOfFin hAB.symm := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      exact Finset.mem_image.mpr
        ⟨matchingKernelSpectralIndex ht (e i),
          Finset.mem_image.mpr ⟨e i, Finset.mem_univ _, rfl⟩, rfl⟩
    · intro i j hij
      change (matchingKernelUpperVertex n
        (matchingKernelSpectralIndex ht (e i))).val <
          (matchingKernelUpperVertex n
            (matchingKernelSpectralIndex ht (e j))).val
      simpa [matchingKernelUpperVertex_val, matchingKernelSpectralIndex, e] using hij
  have hprod :
      (∏ i : Fin A.card, matchingKernelSpectralABFactor A B hAB S i) =
        ∏ k : Fin t, matchingKernelSpectralFactor ht p r b k := by
    apply Fintype.prod_equiv e
    intro i
    have hleft_eval :
        matchingKernelLowerVertex n
            (matchingKernelSpectralIndex ht (e i)) =
          A.orderEmbOfFin rfl i :=
      congrFun hleft_orderAB i
    have hright_eval :
        matchingKernelUpperVertex n
            (matchingKernelSpectralIndex ht (e i)) =
          B.orderEmbOfFin hAB.symm i :=
      congrFun hright_orderAB i
    have hleft_mem :
        matchingKernelLowerVertex n
            (matchingKernelSpectralIndex ht (e i)) ∈ S.1 ↔
          b (p.symm (matchingKernelSpectralIndex ht (e i))) = true := by
      have h := matchingCompletion_mem_left_iff
        (matchingKernelCanonicalMatching p r) b
        (p.symm (matchingKernelSpectralIndex ht (e i)))
      simpa [S, matchingKernelCanonicalMatching] using h
    have hright_mem :
        matchingKernelUpperVertex n
            (matchingKernelSpectralIndex ht (e i)) ∈ S.1 ↔
          b (r.symm (matchingKernelSpectralIndex ht (e i))) = false := by
      have h := matchingCompletion_mem_right_iff
        (matchingKernelCanonicalMatching p r) b
        (r.symm (matchingKernelSpectralIndex ht (e i)))
      simpa [S, matchingKernelCanonicalMatching] using h
    unfold matchingKernelSpectralABFactor matchingKernelSpectralFactor
    rw [← hleft_eval, ← hright_eval]
    cases hp : b (p.symm (matchingKernelSpectralIndex ht (e i))) <;>
      cases hr : b (r.symm (matchingKernelSpectralIndex ht (e i))) <;>
      simp [hleft_mem, hright_mem, hp, hr]
  calc
    Slice.restrictSlice (n := 2 * n) (r := n)
        (Slice.YoungBasis.chiAB A B) S =
        ∏ i : Fin A.card, matchingKernelSpectralABFactor A B hAB S i := hgen
    _ = ∏ k : Fin t, matchingKernelSpectralFactor ht p r b k := hprod

/-- Evaluating the Johnson decomposition `K = Σ_s c_s P_s` on the degree-`t` test vector at the
lower slice isolates the coefficient `c_t`. The test vector is nonzero at the lower slice, so
`c_t` is obtained by a point evaluation. -/

theorem matchingKernelSpectralCoeff_eq_lowerSlice_eval
    {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) :
    c ⟨t, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.lt_succ_of_le ht⟩ =
      matchingKernelOperator
        (_root_.Slice.restrictSlice (n := 2 * n) (r := n)
          (_root_.Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
            (matchingKernelSpectralRightSet ht)))
        (matchingKernelLowerSlice n) := by
  classical
  let φ : Slice (2 * n) n → ℝ :=
    _root_.Slice.restrictSlice (n := 2 * n) (r := n)
      (_root_.Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
        (matchingKernelSpectralRightSet ht))
  have hφdeg : φ ∈ _root_.Slice.Fourier.Edeg (2 * n) n t := by
    exact matchingKernelSpectralTest_mem_Edeg hn ht
  have hmax : maxDeg (2 * n) n = n := by
    unfold maxDeg
    rw [show 2 * n - n = n by omega]
    exact Nat.min_self n
  have htmax : t ≤ maxDeg (2 * n) n := by
    simpa only [hmax] using ht
  let e : Fin (maxDeg (2 * n) n + 1) :=
    ⟨t, Nat.lt_succ_of_le htmax⟩
  have hproj (s : Fin (maxDeg (2 * n) n + 1)) :
      _root_.Slice.SnCommutant.degreeProjOp (n := 2 * n) (r := n) s.1 φ =
        if s.1 = t then φ else 0 := by
    exact _root_.Slice.SnCommutant.degreeProjOp_apply_of_mem_Edeg
      (n := 2 * n) (r := n) (by omega) (by omega) s.1 t
      (Nat.le_of_lt_succ s.isLt) htmax φ hφdeg
  have hprojAt (s : Fin (maxDeg (2 * n) n + 1)) :
      _root_.Slice.SnCommutant.degreeProjOp (n := 2 * n) (r := n) s.1 φ
          (matchingKernelLowerSlice n) =
        (if s.1 = t then φ (matchingKernelLowerSlice n) else 0) := by
    rw [hproj]
    split <;> rfl
  have hφlower : φ (matchingKernelLowerSlice n) = 1 := by
    have hcanon :=
      matchingKernelSpectralCanonical_chiAB_eq_factor ht
        (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) (fun _ => true)
    rw [matchingKernelCanonicalMatching_completion] at hcanon
    simpa [φ, matchingKernelSpectralFactor] using hcanon
  have happly := congrArg
    (fun L : (Slice (2 * n) n → ℝ) →ₗ[ℝ] (Slice (2 * n) n → ℝ) =>
      L φ (matchingKernelLowerSlice n)) hdecomp
  have hsum :
      (∑ s : Fin (maxDeg (2 * n) n + 1),
          ((c s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) φ
            (matchingKernelLowerSlice n)) =
        c e := by
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hprojAt]
    calc
      (∑ s : Fin (maxDeg (2 * n) n + 1),
          c s * (if s.1 = t then φ (matchingKernelLowerSlice n) else 0)) =
          ∑ s : Fin (maxDeg (2 * n) n + 1),
            (if s = e then c s * φ (matchingKernelLowerSlice n) else 0) := by
        apply Finset.sum_congr rfl
        intro s hs
        by_cases hse : s = e
        · subst s
          simp [e]
        · have hval : s.1 ≠ t := by
            intro hst
            apply hse
            apply Fin.ext
            exact hst
          simp [hse, hval]
      _ = c e * φ (matchingKernelLowerSlice n) := by
        rw [Finset.sum_ite_eq']
        simp [e]
      _ = c e := by rw [hφlower]; ring
  calc
    c e = (∑ s : Fin (maxDeg (2 * n) n + 1),
        ((c s) • _root_.Slice.SnCommutant.degreeProjOp
          (n := 2 * n) (r := n) s.1) φ
          (matchingKernelLowerSlice n)) := hsum.symm
    _ = matchingKernelOperator φ (matchingKernelLowerSlice n) := by
      simpa [Finset.sum_apply] using happly.symm
    _ = matchingKernelOperator
        (_root_.Slice.restrictSlice (n := 2 * n) (r := n)
          (_root_.Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
            (matchingKernelSpectralRightSet ht)))
        (matchingKernelLowerSlice n) := by rfl

/-- The coefficient `c_t` as an average over the canonical matching fiber: an average over two
independent permutations and a cube point of the product of the factors. This is the average
used in the ABSS25 good/bad matching calculation. -/

theorem matchingKernelSpectralCoeff_eq_perm_avg
    {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) :
    c ⟨t, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.lt_succ_of_le ht⟩ =
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        Probability.avg (fun b : BooleanCube n =>
          ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)) := by
  let φ : Slice (2 * n) n → ℝ :=
    _root_.Slice.restrictSlice (n := 2 * n) (r := n)
      (_root_.Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
        (matchingKernelSpectralRightSet ht))
  have hcoeff := matchingKernelSpectralCoeff_eq_lowerSlice_eval hn ht c hdecomp
  calc
    c ⟨t, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.lt_succ_of_le ht⟩ =
        matchingKernelOperator φ (matchingKernelLowerSlice n) := by
      simpa [φ] using hcoeff
    _ = Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        Probability.avg (fun b : BooleanCube n =>
          φ (matchingCompletion
            (matchingKernelCanonicalMatching pr.1 pr.2) b))) :=
      matchingKernelOperator_lowerSlice_perm_avg (by omega) φ
    _ = Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        Probability.avg (fun b : BooleanCube n =>
          ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)) := by
      apply Probability.avg_eq_of_const
      intro pr
      apply Probability.avg_eq_of_const
      intro b
      have hpoint := matchingKernelSpectralCanonical_chiAB_eq_factor
        ht (pr.1) (pr.2) b
      simpa [φ] using hpoint

/-- `|c_t|` is at most the probability that a uniform pair of permutations is good. Bad pairs
contribute zero by the cancellation `matchingKernelSpectralBadAt_avg_zero`; the probability is
bounded by ABSS25 Claim 3.15. -/

theorem matchingKernelSpectralCoeff_abs_le_good
    {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) :
    |c ⟨t, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.lt_succ_of_le ht⟩| ≤
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) := by
  let prodAvg : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
    fun pr => Probability.avg (fun b : BooleanCube n =>
      ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
  have hcoeff := matchingKernelSpectralCoeff_eq_perm_avg hn ht c hdecomp
  have hsplit := matchingKernelSpectralCoeff_good_split ht
  rw [hcoeff, hsplit]
  calc
    |Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralGood ht pr.1 pr.2 then prodAvg pr else 0)| ≤
        Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          abs (if matchingKernelSpectralGood ht pr.1 pr.2 then prodAvg pr else 0)) :=
      Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        if matchingKernelSpectralGood ht pr.1 pr.2 then (1 : ℝ) else 0) := by
      apply Probability.avg_le_avg
      intro pr
      by_cases hgood : matchingKernelSpectralGood ht pr.1 pr.2
      · simp only [ite_eq_left hgood]
        have havg :
            |prodAvg pr| ≤
              Probability.avg (fun b : BooleanCube n =>
                |∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i|) :=
          Probability.abs_avg_le_avg_abs _
        calc
          |prodAvg pr| ≤
              Probability.avg (fun b : BooleanCube n =>
                |∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i|) := havg
          _ ≤ 1 := by
            have hpoint : ∀ b : BooleanCube n,
                |∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i| ≤ 1 := by
              intro b
              rw [Finset.abs_prod]
              apply Finset.prod_le_one₀
              · intro i hi
                exact abs_nonneg _
              · intro i hi
                by_cases hleft : b (pr.1.symm (matchingKernelSpectralIndex ht i))
                <;> by_cases hright : b (pr.2.symm (matchingKernelSpectralIndex ht i))
                <;> simp [matchingKernelSpectralFactor, hleft, hright]
            have havg_point := Probability.avg_le_avg hpoint
            simpa [Probability.avg_const] using havg_point
      · simp [hgood]

/-- Low cutoff: for `2 ≤ n` and `1 ≤ t ≤ n^(1/4)`, every coefficient family `c` with
`K = Σ_s c_s P_s` has `|c_t| ≤ n^(-t/64)`, by ABSS25 Claim 3.15. -/

theorem matchingKernelSpectralCoeff_abs_le_low_cutoff :
    ∀ n : ℕ, 2 ≤ n →
      ∀ t : ℕ, 1 ≤ t → ∀ ht : t ≤ n,
        (t : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ) →
        ∀ c : Fin (maxDeg (2 * n) n + 1) → ℝ,
          (matchingKernelOperator (n := n) =
            ∑ s : Fin (maxDeg (2 * n) n + 1),
              (c s) • Slice.SnCommutant.degreeProjOp
                (n := 2 * n) (r := n) s.1) →
          |c ⟨t, by
            have hmax : maxDeg (2 * n) n = n := by
              unfold maxDeg
              rw [show 2 * n - n = n by omega]
              exact Nat.min_self n
            simpa only [hmax] using Nat.lt_succ_of_le ht⟩| ≤
            Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) := by
  intro n hn t ht1 ht hcut c hdecomp
  have hcoef := matchingKernelSpectralCoeff_abs_le_good hn ht c hdecomp
  have hgood := (matchingKernelSpectral_good_selfGood_probability_bound
    n hn t ht1 ht).1 hcut
  exact hcoef.trans hgood

theorem matchingKernelSpectralCoeff_zero_eq_one
    {n : ℕ} (hn : 2 ≤ n)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1) :
    c ⟨0, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.zero_lt_succ n⟩ = 1 := by
  have hcoeff := matchingKernelSpectralCoeff_eq_perm_avg
    hn (show 0 ≤ n by omega) c hdecomp
  simpa [Probability.avg_const] using hcoeff

/-- For `n^(1/128) ≥ 4` and `1 ≤ t ≤ n`, the low-cutoff bound `n^(-t/64)` is at most the square
of the noise multiplier `η^(t (1 - (t - 1)/(2n)))` at `η = n^(-1/256) / 2`. So the factor `1/2` in
the noise parameter costs nothing at this scale. -/

lemma matchingKernel_low_cutoff_noise_endpoint
    {n t : ℕ} (hn : 0 < n) (ht1 : 1 ≤ t) (ht : t ≤ n)
    (hN : 4 ≤ Real.rpow (n : ℝ) (1 / 128 : ℝ)) :
    Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) ≤
      (((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^
        ((t : ℝ) *
          (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnR1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by omega)
  have htR0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have htminus0 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have htminusNat : 0 ≤ t - 1 := by omega
    exact_mod_cast htminusNat
  let η : ℝ := (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ))
  let E : ℝ := (t : ℝ) *
    (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))
  have hbase0 : 0 ≤ Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) :=
    Real.rpow_nonneg (by exact_mod_cast hn.le) _
  have hbase_le : Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) ≤ 1 / 4 := by
    have hinv : 1 / Real.rpow (n : ℝ) (1 / 128 : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) hN
    calc
      Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) =
          1 / Real.rpow (n : ℝ) (1 / 128 : ℝ) := by
        simpa [one_div] using (Real.rpow_neg hnR.le (1 / 128 : ℝ))
      _ ≤ 1 / 4 := hinv
  have hbase_mul :
      Real.rpow (n : ℝ) (-(1 / 64 : ℝ)) ≤
        (1 / 4 : ℝ) * Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
    have hadd := Real.rpow_add (x := (n : ℝ)) hnR
      (-(1 / 128 : ℝ)) (-(1 / 128 : ℝ))
    have hmul := mul_le_mul_of_nonneg_right hbase_le hbase0
    calc
      Real.rpow (n : ℝ) (-(1 / 64 : ℝ)) =
          Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) *
            Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
        convert hadd using 1; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
        nlinarith
  have hηsq :
      η ^ 2 = (1 / 4 : ℝ) * Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
    calc
      η ^ 2 =
          ((1 / 2 : ℝ) ^ 2) *
            (Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^ 2 := by
        dsimp [η]
        rw [mul_pow]
      _ = (1 / 4 : ℝ) * Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
        have hpow :
            (Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^ (2 : ℕ) =
              Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
          calc
            (Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^ (2 : ℕ) =
                (Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^ (2 : ℝ) := by
                  exact (Real.rpow_natCast
                    (Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) 2).symm
            _ = Real.rpow (n : ℝ)
                  ((-(1 / 256 : ℝ)) * (2 : ℝ)) :=
              (Real.rpow_mul (x := (n : ℝ)) hnR.le _ _).symm
            _ = Real.rpow (n : ℝ) (-(1 / 128 : ℝ)) := by
              congr 1
              norm_num
        rw [hpow]
        norm_num
  have hbase_sq :
      Real.rpow (n : ℝ) (-(1 / 64 : ℝ)) ≤ η ^ 2 := by
    rw [hηsq]
    exact hbase_mul
  have hbase_pow :
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) ≤
        (η ^ 2) ^ t := by
    calc
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) =
          (Real.rpow (n : ℝ) (-(1 / 64 : ℝ))) ^ t := by
        calc
          _ = Real.rpow (n : ℝ) ((-(1 / 64 : ℝ)) * (t : ℝ)) := by
            congr 1
            ring
          _ = (Real.rpow (n : ℝ) (-(1 / 64 : ℝ))) ^ (t : ℝ) :=
            Real.rpow_mul (x := (n : ℝ)) hnR.le _ _
          _ = _ := by
            exact Real.rpow_natCast _ _
      _ ≤ (η ^ 2) ^ t :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by exact_mod_cast hn.le) _)
          hbase_sq t
  have hηpos : 0 < η := by
    dsimp [η]
    positivity
  have hηle : η ≤ 1 := by
    dsimp [η]
    have hpow_le : Real.rpow (n : ℝ) (-(1 / 256 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by norm_num)
    calc
      (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ)) ≤
          (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ ≤ 1 := by norm_num
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    have hden : (0 : ℝ) < (2 * n : ℕ) := by positivity
    have hnum : (t : ℝ) - 1 ≤ ((2 * n : ℕ) : ℝ) := by
      norm_num [Nat.cast_mul]
      nlinarith [show (t : ℝ) ≤ (n : ℝ) by exact_mod_cast ht]
    have hfrac : ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hden).mpr hnum
    exact mul_nonneg htR0 (sub_nonneg.mpr hfrac)
  have hE_le_t : E ≤ (t : ℝ) := by
    dsimp [E]
    have hden : (0 : ℝ) < (2 * n : ℕ) := by positivity
    have hfrac : 0 ≤ ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ) :=
      div_nonneg htminus0 (le_of_lt hden)
    nlinarith [mul_nonneg htR0 hfrac]
  have hηpow2t :
      (η ^ 2) ^ t = Real.rpow η (2 * (t : ℝ)) := by
    have hbase : η ^ 2 = Real.rpow η (2 : ℝ) :=
      (Real.rpow_natCast η 2).symm
    rw [hbase]
    calc
      (Real.rpow η (2 : ℝ)) ^ t =
          (Real.rpow η (2 : ℝ)) ^ (t : ℝ) := by
            exact (Real.rpow_natCast (Real.rpow η (2 : ℝ)) t).symm
      _ = Real.rpow η ((2 : ℝ) * (t : ℝ)) :=
        (Real.rpow_mul (x := η) (le_of_lt hηpos) _ _).symm
      _ = _ := by rfl
  have hpow_eta :
      (η ^ 2) ^ t ≤ (Real.rpow η E) ^ 2 := by
    rw [hηpow2t]
    calc
      Real.rpow η (2 * (t : ℝ)) ≤ Real.rpow η (2 * E) := by
        apply Real.rpow_le_rpow_of_exponent_ge hηpos hηle
        nlinarith
      _ = (Real.rpow η E) ^ 2 := by
        calc
          Real.rpow η (2 * E) = Real.rpow η (E * (2 : ℝ)) := by
            congr 1
            ring
          _ = (Real.rpow η E) ^ (2 : ℝ) :=
            Real.rpow_mul (x := η) (le_of_lt hηpos) _ _
          _ = (Real.rpow η E) ^ 2 := by
            exact Real.rpow_natCast _ _
  simpa [η, E] using hbase_pow.trans hpow_eta

lemma matchingKernel_high_cutoff_noise_tail_endpoint
    {n t : ℕ} (hn2 : 2 ≤ n)
    (hhigh : Real.rpow (n : ℝ) (1 / 4 : ℝ) < (t : ℝ))
    (hscale :
      Real.rpow (n : ℝ) (1 / 16 : ℝ) + 1 ≤
        Real.rpow (n : ℝ) (1 / 4 : ℝ) / 64) :
    Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) +
        Real.rpow 2 (-((t : ℝ) / 4)) ≤
      Real.rpow 2 (-Real.rpow (n : ℝ) (1 / 16 : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have ht64 : (0 : ℝ) ≤ (t : ℝ) / 64 := by positivity
  have htfrac : (t : ℝ) / 64 ≥
      Real.rpow (n : ℝ) (1 / 16 : ℝ) + 1 := by
    nlinarith [hhigh, hscale]
  have hnt : Real.rpow (2 : ℝ) ((t : ℝ) / 64) ≤
      Real.rpow (n : ℝ) ((t : ℝ) / 64) := by
    exact Real.rpow_le_rpow (by norm_num) hnR ht64
  have hfirst :
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) ≤
        Real.rpow 2 (-((t : ℝ) / 64)) := by
    calc
      Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) =
          Real.rpow (n : ℝ) (-((t : ℝ) / 64)) := by
            congr 1
            ring
      _ = 1 / Real.rpow (n : ℝ) ((t : ℝ) / 64) := by
        have hneg := Real.rpow_neg (x := (n : ℝ))
          (by exact_mod_cast (show 0 ≤ n by omega)) ((t : ℝ) / 64)
        simpa [one_div] using hneg
      _ ≤ 1 / Real.rpow 2 ((t : ℝ) / 64) :=
        one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos (by norm_num) _) hnt
      _ = Real.rpow 2 (-((t : ℝ) / 64)) := by
        have hneg := Real.rpow_neg (x := (2 : ℝ))
          (by norm_num) ((t : ℝ) / 64)
        simpa [one_div] using hneg.symm
  have hsecond :
      Real.rpow 2 (-((t : ℝ) / 4)) ≤
        Real.rpow 2 (-((t : ℝ) / 64)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hsum :
      Real.rpow 2 (-((t : ℝ) / 64)) +
          Real.rpow 2 (-((t : ℝ) / 64)) =
        Real.rpow 2 (1 - (t : ℝ) / 64) := by
    calc
      _ = 2 * Real.rpow 2 (-((t : ℝ) / 64)) := by ring
      _ = Real.rpow 2 (1 : ℝ) * Real.rpow 2 (-((t : ℝ) / 64)) := by
        norm_num
      _ = Real.rpow 2 (1 - (t : ℝ) / 64) :=
        (Real.rpow_add (x := (2 : ℝ)) (by norm_num) 1
          (-((t : ℝ) / 64))).symm
  calc
    Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (t : ℝ))) +
          Real.rpow 2 (-((t : ℝ) / 4)) ≤
        Real.rpow 2 (-((t : ℝ) / 64)) +
          Real.rpow 2 (-((t : ℝ) / 64)) := by
      exact add_le_add hfirst hsecond
    _ = Real.rpow 2 (1 - (t : ℝ) / 64) := hsum
    _ ≤ Real.rpow 2 (-Real.rpow (n : ℝ) (1 / 16 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith

lemma matchingKernel_high_cutoff_scale
    {n : ℕ} (hn : 2 ^ 48 ≤ n) :
    Real.rpow (n : ℝ) (1 / 16 : ℝ) + 1 ≤
      Real.rpow (n : ℝ) (1 / 4 : ℝ) / 64 := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  let y : ℝ := Real.rpow (n : ℝ) (1 / 16 : ℝ)
  have hy0 : 0 ≤ y := by
    dsimp [y]
    exact Real.rpow_nonneg (by exact_mod_cast hn0.le) _
  have hy : (8 : ℝ) ≤ y := by
    have hbase : (2 : ℝ) ^ (48 : ℕ) ≤ n := by
      exact_mod_cast hn
    have hpow := Real.rpow_le_rpow
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ))
      hbase (by norm_num : (0 : ℝ) ≤ (1 / 16 : ℝ))
    have h48 : Real.rpow (2 : ℝ) (48 : ℝ) = (2 : ℝ) ^ (48 : ℕ) :=
      Real.rpow_natCast _ _
    dsimp [y]
    calc
      (8 : ℝ) = Real.rpow (2 : ℝ) (48 * (1 / 16 : ℝ)) := by norm_num
      _ = Real.rpow (Real.rpow (2 : ℝ) (48 : ℝ)) (1 / 16 : ℝ) :=
        Real.rpow_mul (x := (2 : ℝ)) (by norm_num) _ _
      _ ≤ Real.rpow ((2 : ℝ) ^ (48 : ℕ)) (1 / 16 : ℝ) := by
        rw [h48]
      _ ≤ Real.rpow (n : ℝ) (1 / 16 : ℝ) := hpow
  have hy2 : (64 : ℝ) ≤ y ^ 2 := by
    have hmul :=
      mul_nonneg (sub_nonneg.mpr hy) (by nlinarith [hy] : 0 ≤ y + 8)
    nlinarith
  have hy3 : (512 : ℝ) ≤ y ^ 3 := by
    have h64y : (512 : ℝ) ≤ 64 * y := by nlinarith [hy]
    have hmul := mul_le_mul_of_nonneg_right hy2 hy0
    calc
      (512 : ℝ) ≤ 64 * y := h64y
      _ ≤ y ^ 2 * y := hmul
      _ = y ^ 3 := by ring
  have hpoly : 64 * y + 64 ≤ y ^ 4 := by
    have hleft : 64 * y + 64 ≤ 512 * y := by nlinarith [hy]
    have hmul := mul_le_mul_of_nonneg_right hy3 hy0
    calc
      64 * y + 64 ≤ 512 * y := hleft
      _ ≤ y ^ 3 * y := hmul
      _ = y ^ 4 := by ring
  have hydiv : y + 1 ≤ y ^ 4 / 64 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).2
    nlinarith [hpoly]
  have hquart : Real.rpow (n : ℝ) (1 / 4 : ℝ) = y ^ 4 := by
    dsimp [y]
    calc
      Real.rpow (n : ℝ) (1 / 4 : ℝ) =
          Real.rpow (n : ℝ) ((1 / 16 : ℝ) * (4 : ℝ)) := by
            congr 1
            norm_num
      _ = (Real.rpow (n : ℝ) (1 / 16 : ℝ)) ^ (4 : ℝ) :=
        Real.rpow_mul (x := (n : ℝ)) hnR.le _ _
      _ = (Real.rpow (n : ℝ) (1 / 16 : ℝ)) ^ (4 : ℕ) := by
        exact Real.rpow_natCast _ _
  rw [hquart]
  exact hydiv

lemma matchingKernel_low_cutoff_scale
    {n : ℕ} (hn : 2 ^ 256 ≤ n) :
    (4 : ℝ) ≤ Real.rpow (n : ℝ) (1 / 128 : ℝ) := by
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbase : (2 : ℝ) ^ (256 : ℕ) ≤ n := by
    exact_mod_cast hn
  have hpow := Real.rpow_le_rpow
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ))
    hbase (by norm_num : (0 : ℝ) ≤ (1 / 128 : ℝ))
  have h256 : Real.rpow (2 : ℝ) (256 : ℝ) = (2 : ℝ) ^ (256 : ℕ) :=
    Real.rpow_natCast _ _
  calc
    (4 : ℝ) = Real.rpow (2 : ℝ) (256 * (1 / 128 : ℝ)) := by norm_num
    _ = Real.rpow (Real.rpow (2 : ℝ) (256 : ℝ)) (1 / 128 : ℝ) :=
      Real.rpow_mul (x := (2 : ℝ)) (by norm_num) _ _
    _ ≤ Real.rpow ((2 : ℝ) ^ (256 : ℕ)) (1 / 128 : ℝ) := by
      rw [h256]
    _ ≤ Real.rpow (n : ℝ) (1 / 128 : ℝ) := hpow

/-- High cutoff: for `2 ≤ n`, even `t` with `2 ≤ t ≤ n` and `t > n^(1/4)`, every coefficient family
`c` with `K = Σ_s c_s P_s` has `|c_t| ≤ n^(-t/64) + 2^(-t/4)`. The first term is the self-good
probability of ABSS25 Claim 3.15; good pairs that are not self-good contribute the second
through the half-sized support witness of Observation 3.17. -/

theorem matchingKernelSpectralCoeff_abs_le_high_cutoff :
    ∀ n : ℕ, 2 ≤ n →
      ∀ t : ℕ, 2 ≤ t → ∀ ht : t ≤ n, Even t →
        Real.rpow (n : ℝ) (1 / 4 : ℝ) < (t : ℝ) →
        ∀ c : Fin (maxDeg (2 * n) n + 1) → ℝ,
          (matchingKernelOperator (n := n) =
            ∑ s : Fin (maxDeg (2 * n) n + 1),
              (c s) • Slice.SnCommutant.degreeProjOp
                (n := 2 * n) (r := n) s.1) →
          |c ⟨t, by
            have hmax : maxDeg (2 * n) n = n := by
              unfold maxDeg
              rw [show 2 * n - n = n by omega]
              exact Nat.min_self n
            simpa only [hmax] using Nat.lt_succ_of_le ht⟩| ≤
            Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) +
              Real.rpow 2 (-((t : ℝ) / 4)) := by
  classical
  intro n hn t ht2 ht htEven hhigh c hdecomp
  let e : Fin (maxDeg (2 * n) n + 1) :=
    ⟨t, by
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      simpa only [hmax] using Nat.lt_succ_of_le ht⟩
  let I : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ :=
    fun pr => Probability.avg (fun b : BooleanCube n =>
      ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
  have hcoeff := matchingKernelSpectralCoeff_eq_perm_avg hn ht c hdecomp
  have hsplit := matchingKernelSpectralCoeff_good_split ht
  have hselfsplit := matchingKernelSpectralCoeff_good_selfGood_split ht
  have hrewrite :
      c e =
        Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          (if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0) +
          (if matchingKernelSpectralGood ht pr.1 pr.2 ∧
              ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0)) := by
    calc
      c e =
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            Probability.avg (fun b : BooleanCube n =>
              ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)) := by
        simpa [e, I] using hcoeff
      _ =
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            if matchingKernelSpectralGood ht pr.1 pr.2 then
              Probability.avg (fun b : BooleanCube n =>
                ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
            else 0) := hsplit
      _ =
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            (if matchingKernelSpectralSelfGood ht pr.1 pr.2 then
              Probability.avg (fun b : BooleanCube n =>
                ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
            else 0) +
            (if matchingKernelSpectralGood ht pr.1 pr.2 ∧
                ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then
              Probability.avg (fun b : BooleanCube n =>
                ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)
            else 0)) := hselfsplit
      _ = _ := by rfl
  have hIabs (pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
      |I pr| ≤ 1 := by
    dsimp [I]
    calc
      |Probability.avg (fun b : BooleanCube n =>
          ∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i)| ≤
          Probability.avg (fun b : BooleanCube n =>
            |∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i|) :=
        Probability.abs_avg_le_avg_abs _
      _ ≤ 1 := by
        have hpoint : ∀ b : BooleanCube n,
            |∏ i : Fin t, matchingKernelSpectralFactor ht pr.1 pr.2 b i| ≤ 1 := by
          intro b
          rw [Finset.abs_prod]
          apply Finset.prod_le_one₀
          · intro i hi
            exact abs_nonneg _
          · intro i hi
            by_cases hleft : b (pr.1.symm (matchingKernelSpectralIndex ht i))
            <;> by_cases hright : b (pr.2.symm (matchingKernelSpectralIndex ht i))
            <;> simp [matchingKernelSpectralFactor, hleft, hright]
        have havg_point := Probability.avg_le_avg hpoint
        simpa [Probability.avg_const] using havg_point
  have hself :
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        |if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) ≤
        Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) := by
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) =
          Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            if matchingKernelSpectralSelfGood ht pr.1 pr.2 then |I pr| else 0) := by
        apply Probability.avg_eq_of_const
        intro pr
        by_cases hself : matchingKernelSpectralSelfGood ht pr.1 pr.2 <;>
          simp [hself]
      _ ≤ Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            if matchingKernelSpectralSelfGood ht pr.1 pr.2 then (1 : ℝ) else 0) := by
        apply Probability.avg_le_avg
        intro pr
        by_cases hself : matchingKernelSpectralSelfGood ht pr.1 pr.2
        · simp only [ite_eq_left hself]
          exact hIabs pr
        · simp [hself]
      _ ≤ Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) :=
        (matchingKernelSpectral_good_selfGood_probability_bound
          n hn t (by omega) ht).2 hhigh
  have hnonself :
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
        |if matchingKernelSpectralGood ht pr.1 pr.2 ∧
            ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) ≤
        Real.rpow 2 (-((t : ℝ) / 4)) := by
    have hpoint : ∀ pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        |if matchingKernelSpectralGood ht pr.1 pr.2 ∧
            ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0| ≤
          Real.rpow 2 (-((t : ℝ) / 4)) := by
      intro pr
      by_cases hbranch :
          matchingKernelSpectralGood ht pr.1 pr.2 ∧
            ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2
      · simp only [ite_eq_left hbranch]
        have hnotall :
            ¬ (∀ U : Finset (Fin t), U.card = t / 2 →
              ∃ i ∈ U, matchingKernelSpectralSelfEdge ht pr.1 pr.2 i) := by
          intro hall
          apply hbranch.2
          exact ⟨hbranch.1, hall⟩
        obtain ⟨U, hU⟩ := Classical.not_forall.mp hnotall
        have hUcard : U.card = t / 2 := by
          by_contra hcard
          apply hU
          intro hcard'
          exact (hcard hcard').elim
        have hUnoself : ∀ i ∈ U,
            ¬ matchingKernelSpectralSelfEdge ht pr.1 pr.2 i := by
          have hnoexists : ¬ ∃ i ∈ U,
              matchingKernelSpectralSelfEdge ht pr.1 pr.2 i := by
            intro hex
            apply hU
            intro _
            exact hex
          intro i hi hselfedge
          exact hnoexists ⟨i, hi, hselfedge⟩
        exact
          (matchingKernelSpectral_nonSelfGood_product_abs_le_support
            ht pr.1 pr.2 U).trans
            (matchingKernelSpectral_nonSelfGood_support_bound
              ht htEven pr.1 pr.2 U hUcard hUnoself)
      · simp only [ite_eq_right hbranch, abs_zero]
        exact Real.rpow_nonneg (by norm_num) _
    calc
      Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |if matchingKernelSpectralGood ht pr.1 pr.2 ∧
              ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) ≤
          Probability.avg (fun _ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
            Real.rpow 2 (-((t : ℝ) / 4))) :=
        Probability.avg_le_avg hpoint
      _ = Real.rpow 2 (-((t : ℝ) / 4)) := by
        simp [Probability.avg_const]
  calc
    |c e| ≤
        Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |(if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0) +
            (if matchingKernelSpectralGood ht pr.1 pr.2 ∧
                ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0)|) := by
      rw [hrewrite]
      exact Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0| +
            |if matchingKernelSpectralGood ht pr.1 pr.2 ∧
                ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) := by
      apply Probability.avg_le_avg
      intro pr
      exact abs_add_le _ _
    _ = Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |if matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) +
        Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
          |if matchingKernelSpectralGood ht pr.1 pr.2 ∧
              ¬ matchingKernelSpectralSelfGood ht pr.1 pr.2 then I pr else 0|) := by
      exact Probability.avg_add _ _
    _ ≤ Real.rpow (n : ℝ) (-(1 / 64 : ℝ) * (t : ℝ)) +
        Real.rpow 2 (-((t : ℝ) / 4)) :=
      add_le_add hself hnonself

theorem matchingKernelSpectralBadAt_chiAB_avg_zero
    {n t : ℕ} (ht : t ≤ n)
    (p r : Equiv.Perm (Fin n)) (i : Fin t)
    (hi : matchingKernelSpectralBadAt ht p r i) :
    Probability.avg (fun b : BooleanCube n =>
      Slice.restrictSlice (n := 2 * n) (r := n)
        (Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
          (matchingKernelSpectralRightSet ht))
        (matchingCompletion (matchingKernelCanonicalMatching p r) b)) = 0 := by
  calc
    Probability.avg (fun b : BooleanCube n =>
        Slice.restrictSlice (n := 2 * n) (r := n)
          (Slice.YoungBasis.chiAB (matchingKernelSpectralLeftSet ht)
            (matchingKernelSpectralRightSet ht))
          (matchingCompletion (matchingKernelCanonicalMatching p r) b)) =
        Probability.avg (fun b : BooleanCube n =>
          ∏ j : Fin t, matchingKernelSpectralFactor ht p r b j) := by
            apply Probability.avg_eq_of_const
            intro b
            exact matchingKernelSpectralCanonical_chiAB_eq_factor ht p r b
    _ = 0 := matchingKernelSpectralBadAt_avg_zero ht p r i hi

/-! The ABSS25 low-degree argument views the balanced slice inside the even-parity Boolean cube
`{0,1}^(2n)`. The following definitions describe that embedding and the disagreement `S ∆ T` of
two slice points. -/

/-- The indicator vector of a slice point in `{0,1}^(2n)`. -/
def matchingSliceIndicator {n : ℕ} (S : Slice (2 * n) n) : BooleanCube (2 * n) :=
  fun i => decide (i ∈ S.1)

/-- The support `{i : x i = true}` of a cube point. -/
def matchingParitySupport {N : ℕ} (x : BooleanCube N) : Finset (Fin N) :=
  Finset.univ.filter (fun i => x i = true)

/-- The indicator vector of the symmetric difference `S ∆ T`. -/
def matchingSliceXor {n : ℕ} (S T : Slice (2 * n) n) : BooleanCube (2 * n) :=
  fun i => Bool.xor (matchingSliceIndicator S i) (matchingSliceIndicator T i)

theorem matchingSliceXor_support_eq
    {n : ℕ} (S T : Slice (2 * n) n) :
    matchingParitySupport (matchingSliceXor S T) =
      S.1 ∆ T.1 := by
  ext i
  simp [matchingParitySupport, matchingSliceXor, matchingSliceIndicator,
    Finset.mem_symmDiff, Bool.xor]
  tauto

theorem matchingSliceXor_support_card
    {n : ℕ} (S T : Slice (2 * n) n) :
    (matchingParitySupport (matchingSliceXor S T)).card =
      2 * (S.1 \ T.1).card := by
  classical
  rw [matchingSliceXor_support_eq]
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · have hdiff := Finset.card_sdiff_comm (s := S.1) (t := T.1)
      (by simp [S.property, T.property])
    omega
  · apply Finset.disjoint_left.2
    intro i hiST hiTS
    exact (Finset.mem_sdiff.mp hiST).2 (Finset.mem_sdiff.mp hiTS).1

theorem matchingSliceXor_mem_evenParity
    {n : ℕ} (S T : Slice (2 * n) n) :
    Even (matchingParitySupport (matchingSliceXor S T)).card := by
  rw [matchingSliceXor_support_card]
  exact even_two_mul _

/-- The even-parity cube: points of `{0,1}^(2n)` of even Hamming weight. -/
def matchingEvenParityCube (n : ℕ) :=
  {x : BooleanCube (2 * n) // Even (matchingParitySupport x).card}

/-- The Cayley weight `1 / (2^n · C(n, |x| / 2))` of an even-parity point `x`. For `x = S ∆ T` it
is the matching kernel `K(S, T)` (`matchingKernelWeight_eq_evenParityCayleyWeight`). -/
def matchingEvenParityCayleyWeight {n : ℕ}
    (x : matchingEvenParityCube n) : ℝ :=
  1 / ((2 ^ n : ℕ) *
    Nat.choose n ((matchingParitySupport x.1).card / 2) : ℝ)

/-- The indicator vector of a finite set. -/
def matchingCubePoint {N : ℕ} (S : Finset (Fin N)) : BooleanCube N :=
  fun i => decide (i ∈ S)

theorem matchingCubePoint_support_eq {N : ℕ} (S : Finset (Fin N)) :
    matchingParitySupport (matchingCubePoint S) = S := by
  ext i
  simp [matchingParitySupport, matchingCubePoint]

theorem matchingCubePoint_matchingParitySupport {N : ℕ}
    (x : BooleanCube N) :
    matchingCubePoint (matchingParitySupport x) = x := by
  funext i
  cases hxi : x i <;>
    simp [matchingCubePoint, matchingParitySupport, hxi]

theorem matchingKernelWeight_eq_evenParityCayleyWeight
    {n : ℕ} (hn : 0 < n) (S T : Slice (2 * n) n) :
    matchingKernelWeight S T =
      matchingEvenParityCayleyWeight
        ⟨matchingSliceXor S T, matchingSliceXor_mem_evenParity S T⟩ := by
  have hcard :
      (matchingParitySupport (matchingSliceXor S T)).card / 2 =
        (S.1 \ T.1).card := by
    rw [matchingSliceXor_support_card]
    simp
  change matchingKernelWeight S T =
    1 / ((2 ^ n : ℕ) *
      Nat.choose n ((matchingParitySupport (matchingSliceXor S T)).card / 2) : ℝ)
  rw [hcard]
  exact matchingKernelWeight_eq_choose hn S T

/-! The even-parity cube is an additive group under coordinatewise XOR. The following
declarations formalize the character diagonalization of its Cayley graph used in ABSS25
Section 3.1, which feeds the eigenvalue estimate in `matchingKernelWeight_pairBound`. -/

/-- Coordinatewise XOR of two cube points. -/
def matchingCubeXor {N : ℕ} (x y : BooleanCube N) : BooleanCube N :=
  fun i => Bool.xor (x i) (y i)

theorem matchingCubeXor_support_eq
    {N : ℕ} (x y : BooleanCube N) :
    matchingParitySupport (matchingCubeXor x y) =
      matchingParitySupport x ∆ matchingParitySupport y := by
  ext i
  simp only [matchingParitySupport, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_symmDiff]
  cases hxi : x i <;> cases hyi : y i <;>
    simp [matchingCubeXor, hxi, hyi, Bool.xor]

theorem matchingCubeXor_support_card
    {N : ℕ} (x y : BooleanCube N) :
    (matchingParitySupport (matchingCubeXor x y)).card =
      (matchingParitySupport x).card + (matchingParitySupport y).card -
        2 * (matchingParitySupport x ∩ matchingParitySupport y).card := by
  rw [matchingCubeXor_support_eq]
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_sdiff, Finset.card_sdiff]
    rw [Finset.inter_comm (matchingParitySupport y)
      (matchingParitySupport x)]
    have hA : (matchingParitySupport x ∩ matchingParitySupport y).card ≤
        (matchingParitySupport x).card :=
      Finset.card_le_card Finset.inter_subset_left
    have hB : (matchingParitySupport x ∩ matchingParitySupport y).card ≤
        (matchingParitySupport y).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  · apply Finset.disjoint_left.2
    intro i hiAB hiBA
    exact (Finset.mem_sdiff.mp hiAB).2
      (Finset.mem_sdiff.mp hiBA).1

theorem matchingCubeXor_mem_evenParity
    {N : ℕ} {x y : BooleanCube N}
    (hx : Even (matchingParitySupport x).card)
    (hy : Even (matchingParitySupport y).card) :
    Even (matchingParitySupport (matchingCubeXor x y)).card := by
  rw [matchingCubeXor_support_card]
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  refine ⟨a + b - (matchingParitySupport x ∩ matchingParitySupport y).card, ?_⟩
  rw [ha, hb]
  omega

instance matchingEvenParityCube_finite (n : ℕ) :
    Finite (matchingEvenParityCube n) :=
  Finite.of_injective (fun x : matchingEvenParityCube n => x.1)
    Subtype.val_injective

noncomputable instance matchingEvenParityCube_fintype (n : ℕ) :
    Fintype (matchingEvenParityCube n) :=
  Fintype.ofFinite _

/-- XOR as the group operation of the even-parity cube. -/
noncomputable def matchingEvenParityXor {n : ℕ}
    (x y : matchingEvenParityCube n) : matchingEvenParityCube n :=
  ⟨matchingCubeXor x.1 y.1, matchingCubeXor_mem_evenParity x.2 y.2⟩

/-- The even-parity points `x` such that `S ∆ x` is again a point of the balanced slice. It is
in bijection with the slice (`matchingEvenParitySliceFiber_equiv`). Through it the matching
kernel becomes the Cayley graph of the even-parity cube with generator `S ∆ T`, restricted to
the slice; this is the reindexing used in the ABSS25 low-degree Cayley argument. -/

noncomputable def matchingEvenParitySliceFiber {n : ℕ}
    (S : Slice (2 * n) n) :=
  {x : matchingEvenParityCube n //
    (matchingParitySupport
      (matchingCubeXor (matchingSliceIndicator S) x.1)).card = n}

noncomputable instance matchingEvenParitySliceFiber_finite {n : ℕ}
    (S : Slice (2 * n) n) : Finite (matchingEvenParitySliceFiber S) :=
  Finite.of_injective (fun x : matchingEvenParitySliceFiber S => x.1)
    Subtype.val_injective

noncomputable instance matchingEvenParitySliceFiber_fintype {n : ℕ}
    (S : Slice (2 * n) n) : Fintype (matchingEvenParitySliceFiber S) :=
  Fintype.ofFinite _

theorem matchingSliceIndicator_support {n : ℕ} (S : Slice (2 * n) n) :
    matchingParitySupport (matchingSliceIndicator S) = S.1 := by
  ext i
  simp [matchingParitySupport, matchingSliceIndicator]

theorem matchingCubeXor_cancel_left {N : ℕ}
    (a b : BooleanCube N) :
    matchingCubeXor a (matchingCubeXor a b) = b := by
  funext i
  cases h : a i <;> cases h' : b i <;>
    simp [matchingCubeXor, h, h', Bool.xor]

theorem matchingSliceXor_support_toCube {n : ℕ}
    (S : Slice (2 * n) n) (x : BooleanCube (2 * n))
    (hx : (matchingParitySupport x).card = n) :
    matchingSliceXor S
        ⟨matchingParitySupport x, hx⟩ =
      matchingCubeXor (matchingSliceIndicator S) x := by
  funext i
  cases h : x i <;>
    simp [matchingSliceXor, matchingSliceIndicator, matchingParitySupport,
      matchingCubeXor, h]

theorem matchingCubeXor_sliceXor_slice_support {n : ℕ}
    (S T : Slice (2 * n) n) :
    matchingParitySupport
        (matchingCubeXor (matchingSliceIndicator S)
          (matchingSliceXor S T)) = T.1 := by
  rw [matchingCubeXor_support_eq, matchingSliceXor_support_eq,
    matchingSliceIndicator_support]
  ext i
  simp only [Finset.mem_symmDiff]
  tauto

/-- `x ↦ S ∆ x` identifies `matchingEvenParitySliceFiber S` with the balanced slice. -/
noncomputable def matchingEvenParitySliceFiber_equiv {n : ℕ}
    (S : Slice (2 * n) n) :
    matchingEvenParitySliceFiber S ≃ Slice (2 * n) n where
  toFun := fun x =>
    ⟨matchingParitySupport
      (matchingCubeXor (matchingSliceIndicator S) x.1.1), x.2⟩
  invFun := fun T =>
    ⟨⟨matchingSliceXor S T, matchingSliceXor_mem_evenParity S T⟩, by
      rw [matchingCubeXor_sliceXor_slice_support]
      exact T.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change matchingSliceXor S
        ⟨matchingParitySupport
          (matchingCubeXor (matchingSliceIndicator S) x.1.1), x.2⟩ =
      x.1.1
    rw [matchingSliceXor_support_toCube]
    exact matchingCubeXor_cancel_left _ _
  right_inv := by
    intro T
    apply Subtype.ext
    change matchingParitySupport
        (matchingCubeXor (matchingSliceIndicator S)
          (matchingSliceXor S T)) = T.1
    exact matchingCubeXor_sliceXor_slice_support S T

theorem matchingEvenParitySliceFiber_action {n : ℕ}
    (S : Slice (2 * n) n) (x : matchingEvenParitySliceFiber S) :
    matchingSliceXor S (matchingEvenParitySliceFiber_equiv S x) = x.1.1 := by
  change matchingSliceXor S
      ⟨matchingParitySupport
        (matchingCubeXor (matchingSliceIndicator S) x.1.1), x.2⟩ =
    x.1.1
  rw [matchingSliceXor_support_toCube]
  exact matchingCubeXor_cancel_left _ _

theorem matchingKernelWeight_eq_evenParityCayleyWeight_on_fiber
    {n : ℕ} (hn : 0 < n) (S : Slice (2 * n) n)
    (x : matchingEvenParitySliceFiber S) :
    matchingKernelWeight S (matchingEvenParitySliceFiber_equiv S x) =
      matchingEvenParityCayleyWeight x.1 := by
  rw [matchingKernelWeight_eq_evenParityCayleyWeight hn S
    (matchingEvenParitySliceFiber_equiv S x)]
  apply congrArg matchingEvenParityCayleyWeight
  apply Subtype.ext
  exact matchingEvenParitySliceFiber_action S x

theorem matchingKernel_sum_eq_evenParitySliceFiber_sum
    {n : ℕ} (hn : 0 < n) (S : Slice (2 * n) n)
    (g : Slice (2 * n) n → ℝ) :
    (∑ T : Slice (2 * n) n, matchingKernelWeight S T * g T) =
      ∑ x : matchingEvenParitySliceFiber S,
        matchingEvenParityCayleyWeight x.1 *
          g (matchingEvenParitySliceFiber_equiv S x) := by
  let e := matchingEvenParitySliceFiber_equiv S
  let f : matchingEvenParitySliceFiber S → ℝ :=
    fun x => matchingKernelWeight S (e x) * g (e x)
  have hsum :
      (∑ x : matchingEvenParitySliceFiber S, f x) =
        ∑ T : Slice (2 * n) n, matchingKernelWeight S T * g T := by
    exact Fintype.sum_equiv e f
      (fun T => matchingKernelWeight S T * g T)
      (by intro x; rfl)
  calc
    _ = ∑ x : matchingEvenParitySliceFiber S, f x := by
      rw [← hsum]
    _ = ∑ x : matchingEvenParitySliceFiber S,
        matchingEvenParityCayleyWeight x.1 * g (e x) := by
      apply Fintype.sum_congr
      intro x
      dsimp [f, e]
      rw [matchingKernelWeight_eq_evenParityCayleyWeight_on_fiber hn S x]
    _ = _ := by rfl

theorem matchingCubeXor_signOf_xor {a b : Bool} :
    Boolean.CubeFourier.signOf (Bool.xor a b) =
      Boolean.CubeFourier.signOf a *
        Boolean.CubeFourier.signOf b := by
  cases a <;> cases b <;>
    simp [Boolean.CubeFourier.signOf, Bool.xor]

theorem matchingCubeXor_chiB_mul
    {N : ℕ} (A : Finset (Fin N)) (x y : BooleanCube N) :
    Boolean.CubeFourier.chiB A (matchingCubeXor x y) =
      Boolean.CubeFourier.chiB A x *
        Boolean.CubeFourier.chiB A y := by
  rw [Boolean.CubeFourier.chiB_apply,
    Boolean.CubeFourier.chiB_apply,
    Boolean.CubeFourier.chiB_apply]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact matchingCubeXor_signOf_xor

/-- The character `χ_A` of the cube, restricted to the even-parity cube. -/
noncomputable def matchingEvenParityCharacter {n : ℕ}
    (A : Finset (Fin (2 * n))) (x : matchingEvenParityCube n) : ℝ :=
  Boolean.CubeFourier.chiB A x.1

/-- The eigenvalue `Σ_y w(y) χ_A(y)` of the even-parity Cayley operator on the character `χ_A`,
with `w` the Cayley weight. -/
noncomputable def matchingEvenParityCayleyEigenvalue {n : ℕ}
    (A : Finset (Fin (2 * n))) : ℝ :=
  ∑ y : matchingEvenParityCube n,
    matchingEvenParityCayleyWeight y * matchingEvenParityCharacter A y

/-- The Cayley operator `(A f)(x) = Σ_y w(y) f(x ⊕ y)` of the even-parity cube, with `w` the Cayley
weight `matchingEvenParityCayleyWeight`. -/
noncomputable def matchingEvenParityCayleyOperator {n : ℕ}
    (f : matchingEvenParityCube n → ℝ)
    (x : matchingEvenParityCube n) : ℝ :=
  ∑ y : matchingEvenParityCube n,
    matchingEvenParityCayleyWeight y * f (matchingEvenParityXor x y)

theorem matchingEvenParityCayleyOperator_character
    {n : ℕ} (A : Finset (Fin (2 * n)))
    (x : matchingEvenParityCube n) :
    matchingEvenParityCayleyOperator
        (matchingEvenParityCharacter A) x =
      matchingEvenParityCayleyEigenvalue A *
        matchingEvenParityCharacter A x := by
  classical
  unfold matchingEvenParityCayleyOperator
    matchingEvenParityCayleyEigenvalue matchingEvenParityCharacter
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  change matchingEvenParityCayleyWeight y *
      Boolean.CubeFourier.chiB A
        (matchingCubeXor x.1 y.1) =
    matchingEvenParityCayleyWeight y *
        Boolean.CubeFourier.chiB A y.1 *
      Boolean.CubeFourier.chiB A x.1
  rw [matchingCubeXor_chiB_mul]
  ring

theorem matchingEvenParityCayley_bilinear_fourier
    {n : ℕ} (F G : BooleanCube (2 * n) → ℝ) :
    Boolean.CubeFourier.expect (fun x =>
      F x * ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          G (matchingCubeXor x y.1)) =
      ∑ A : Finset (Fin (2 * n)),
        Boolean.CubeFourier.fourierCoeff F A *
          Boolean.CubeFourier.fourierCoeff G A *
          matchingEvenParityCayleyEigenvalue A := by
  have hfixed : ∀ y : matchingEvenParityCube n,
      expect (fun x => F x * G (matchingCubeXor x y.1)) =
        ∑ A : Finset (Fin (2 * n)),
          fourierCoeff F A * fourierCoeff G A * chiB A y.1 := by
    intro y
    calc
      expect (fun x => F x * G (matchingCubeXor x y.1)) =
          expect (fun x =>
            F x * ∑ A : Finset (Fin (2 * n)),
              fourierCoeff G A * chiB A (matchingCubeXor x y.1)) := by
        apply congrArg expect
        funext x
        rw [fourier_inversion G (matchingCubeXor x y.1)]
      _ = expect (fun x =>
          ∑ A : Finset (Fin (2 * n)),
            F x * (fourierCoeff G A * chiB A (matchingCubeXor x y.1))) := by
        apply congrArg expect
        funext x
        rw [Finset.mul_sum]
      _ = ∑ A : Finset (Fin (2 * n)),
          expect (fun x =>
            F x * (fourierCoeff G A * chiB A (matchingCubeXor x y.1))) := by
        simpa using
          (expect_sum (I := Fin (2 * n))
            (Finset.univ : Finset (Finset (Fin (2 * n))))
            (fun A => fun x =>
              F x * (fourierCoeff G A * chiB A (matchingCubeXor x y.1))))
      _ = ∑ A : Finset (Fin (2 * n)),
          fourierCoeff G A *
            expect (fun x => F x * chiB A (matchingCubeXor x y.1)) := by
        apply Finset.sum_congr rfl
        intro A hA
        rw [show (fun x =>
            F x * (fourierCoeff G A * chiB A (matchingCubeXor x y.1))) =
            (fun x =>
              fourierCoeff G A * (F x * chiB A (matchingCubeXor x y.1))) by
          funext x
          ring]
        rw [expect_const_mul]
      _ = ∑ A : Finset (Fin (2 * n)),
          fourierCoeff G A *
            (fourierCoeff F A * chiB A y.1) := by
        apply Finset.sum_congr rfl
        intro A hA
        congr 1
        calc
          expect (fun x => F x * chiB A (matchingCubeXor x y.1)) =
              expect (fun x =>
                chiB A y.1 * (F x * chiB A x)) := by
            apply congrArg expect
            funext x
            rw [matchingCubeXor_chiB_mul]
            ring
          _ = chiB A y.1 *
              expect (fun x => F x * chiB A x) := by
            rw [expect_const_mul]
          _ = chiB A y.1 * fourierCoeff F A := by
            rfl
          _ = fourierCoeff F A * chiB A y.1 := by
            ring
      _ = ∑ A : Finset (Fin (2 * n)),
          fourierCoeff F A * fourierCoeff G A * chiB A y.1 := by
        apply Finset.sum_congr rfl
        intro A hA
        ring
  calc
    expect (fun x =>
      F x * ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          G (matchingCubeXor x y.1)) =
        expect (fun x =>
          ∑ y : matchingEvenParityCube n,
            F x * (matchingEvenParityCayleyWeight y *
              G (matchingCubeXor x y.1))) := by
      apply congrArg expect
      funext x
      rw [Finset.mul_sum]
    _ = ∑ y : matchingEvenParityCube n,
        expect (fun x =>
          F x * (matchingEvenParityCayleyWeight y *
            G (matchingCubeXor x y.1))) := by
      simpa using
        (expect_sum (I := Fin (2 * n))
          (Finset.univ : Finset (matchingEvenParityCube n))
          (fun y => fun x =>
            F x * (matchingEvenParityCayleyWeight y *
              G (matchingCubeXor x y.1))))
    _ = ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          expect (fun x => F x * G (matchingCubeXor x y.1)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [show (fun x =>
          F x * (matchingEvenParityCayleyWeight y *
            G (matchingCubeXor x y.1))) =
          (fun x => matchingEvenParityCayleyWeight y *
            (F x * G (matchingCubeXor x y.1))) by
        funext x
        ring]
      rw [expect_const_mul]
    _ = ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          (∑ A : Finset (Fin (2 * n)),
            fourierCoeff F A * fourierCoeff G A * chiB A y.1) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hfixed y]
    _ = ∑ y : matchingEvenParityCube n,
        ∑ A : Finset (Fin (2 * n)),
          matchingEvenParityCayleyWeight y *
            (fourierCoeff F A * fourierCoeff G A * chiB A y.1) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
    _ = ∑ A : Finset (Fin (2 * n)),
        ∑ y : matchingEvenParityCube n,
          matchingEvenParityCayleyWeight y *
            (fourierCoeff F A * fourierCoeff G A * chiB A y.1) := by
      rw [Finset.sum_comm]
    _ = ∑ A : Finset (Fin (2 * n)),
        fourierCoeff F A * fourierCoeff G A *
          (∑ y : matchingEvenParityCube n,
            matchingEvenParityCayleyWeight y * chiB A y.1) := by
      apply Finset.sum_congr rfl
      intro A hA
      calc
        (∑ y : matchingEvenParityCube n,
            matchingEvenParityCayleyWeight y *
              (fourierCoeff F A * fourierCoeff G A * chiB A y.1)) =
            ∑ y : matchingEvenParityCube n,
              (fourierCoeff F A * fourierCoeff G A) *
                (matchingEvenParityCayleyWeight y * chiB A y.1) := by
          apply Finset.sum_congr rfl
          intro y hy
          ring
        _ = (fourierCoeff F A * fourierCoeff G A) *
            (∑ y : matchingEvenParityCube n,
              matchingEvenParityCayleyWeight y * chiB A y.1) := by
          rw [Finset.mul_sum]
    _ = ∑ A : Finset (Fin (2 * n)),
        fourierCoeff F A * fourierCoeff G A *
          matchingEvenParityCayleyEigenvalue A := by
      apply Finset.sum_congr rfl
      intro A hA
      unfold matchingEvenParityCayleyEigenvalue matchingEvenParityCharacter
      ring

/-- The extension of `g` from the balanced slice to the cube `{0,1}^(2n)` by zero: `g` at the
support of `x` if `x` has weight `n`, and `0` otherwise. The balanced slice is a coset of the
even-parity cube under XOR, and through this lift the matching kernel is the induced subgraph
of the even-parity Cayley graph used in ABSS25 Lemma 3.5. -/

noncomputable def matchingBalancedSliceLift {n : ℕ}
    (g : Slice (2 * n) n → ℝ) (x : BooleanCube (2 * n)) : ℝ :=
  if h : (matchingParitySupport x).card = n then
    g ⟨matchingParitySupport x, h⟩
  else 0

theorem matchingBalancedSliceLift_cayley_at
    {n : ℕ} (hn : 0 < n) (g : Slice (2 * n) n → ℝ)
    (S : Slice (2 * n) n) :
    ∑ y : matchingEvenParityCube n,
      matchingEvenParityCayleyWeight y *
        matchingBalancedSliceLift g
          (matchingCubeXor (matchingSliceIndicator S) y.1) =
      ∑ T : Slice (2 * n) n,
        matchingKernelWeight S T * g T := by
  classical
  let p : matchingEvenParityCube n → Prop := fun y =>
    (matchingParitySupport
      (matchingCubeXor (matchingSliceIndicator S) y.1)).card = n
  let s : Finset (matchingEvenParityCube n) := Finset.univ.filter p
  let f : matchingEvenParityCube n → ℝ := fun y =>
    matchingEvenParityCayleyWeight y *
      matchingBalancedSliceLift g
        (matchingCubeXor (matchingSliceIndicator S) y.1)
  have hfilter :
      (∑ y : matchingEvenParityCube n, f y) =
        ∑ y ∈ s, f y := by
    symm
    apply Finset.sum_subset
    · simp [s]
    · intro y hy hys
      have hpy : ¬ p y := by
        intro hpy
        apply hys
        simp [s, hpy]
      simp [f, matchingBalancedSliceLift, p, hpy]
  have hsubtype :
      (∑ y ∈ s, f y) =
        ∑ y : matchingEvenParitySliceFiber S, f y.1 := by
    exact Finset.sum_subtype s
      (fun y => by simp [s, p]) f
  calc
    _ = ∑ y ∈ s, f y := hfilter
    _ = ∑ y : matchingEvenParitySliceFiber S, f y.1 := hsubtype
    _ = ∑ y : matchingEvenParitySliceFiber S,
        matchingEvenParityCayleyWeight y.1 *
          g (matchingEvenParitySliceFiber_equiv S y) := by
      apply Fintype.sum_congr
      intro y
      dsimp [f]
      have hycard :
          (matchingParitySupport
            (matchingCubeXor (matchingSliceIndicator S) y.1.1)).card = n := by
        exact y.2
      have hlift :
          matchingBalancedSliceLift g
              (matchingCubeXor (matchingSliceIndicator S) y.1.1) =
            g (matchingEvenParitySliceFiber_equiv S y) := by
        unfold matchingBalancedSliceLift
        rw [dite_eq_left hycard]
        apply congrArg g
        apply Subtype.ext
        rfl
      rw [hlift]
    _ = ∑ T : Slice (2 * n) n,
        matchingKernelWeight S T * g T :=
      (matchingKernel_sum_eq_evenParitySliceFiber_sum hn S g).symm

theorem matchingBalancedSliceLift_avg
    {n : ℕ} (g : Slice (2 * n) n → ℝ) :
    Boolean.CubeFourier.expect
        (matchingBalancedSliceLift g) =
      ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) * Probability.avg g := by
  classical
  let p : BooleanCube (2 * n) → Prop := fun x =>
    (matchingParitySupport x).card = n
  let s : Finset (BooleanCube (2 * n)) := Finset.univ.filter p
  let e : {x : BooleanCube (2 * n) // p x} ≃ Slice (2 * n) n :=
    { toFun := fun x => ⟨matchingParitySupport x.1, x.2⟩
      invFun := fun S =>
        ⟨matchingCubePoint S.1, by
          dsimp [p]
          rw [matchingCubePoint_support_eq]
          exact S.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact matchingCubePoint_matchingParitySupport x.1
      right_inv := by
        intro S
        apply Subtype.ext
        exact matchingCubePoint_support_eq S.1 }
  have hsum :
      (∑ x : BooleanCube (2 * n), matchingBalancedSliceLift g x) =
        ∑ S : Slice (2 * n) n, g S := by
    have hfilter :
        (∑ x : BooleanCube (2 * n), matchingBalancedSliceLift g x) =
          ∑ x ∈ s, matchingBalancedSliceLift g x := by
      symm
      apply Finset.sum_subset
      · simp [s]
      · intro x hx hxs
        have hpx : ¬ p x := by
          intro hpx
          apply hxs
          simp [s, hpx]
        simp [matchingBalancedSliceLift, p, hpx]
    have hsubtype :
        (∑ x ∈ s, matchingBalancedSliceLift g x) =
          ∑ x : {x : BooleanCube (2 * n) // p x},
            matchingBalancedSliceLift g x.1 := by
      exact Finset.sum_subtype s (fun x => by simp [s])
        (matchingBalancedSliceLift g)
    calc
      _ = ∑ x ∈ s, matchingBalancedSliceLift g x := hfilter
      _ = ∑ x : {x : BooleanCube (2 * n) // p x},
          matchingBalancedSliceLift g x.1 := hsubtype
      _ = ∑ x : {x : BooleanCube (2 * n) // p x},
          g ⟨matchingParitySupport x.1, x.2⟩ := by
        apply Fintype.sum_congr
        intro x
        simp [matchingBalancedSliceLift, p, x.2]
      _ = ∑ S : Slice (2 * n) n, g S := by
        exact Fintype.sum_equiv e
          (fun x => g ⟨matchingParitySupport x.1, x.2⟩)
          (fun S => g S) (by intro x; rfl)
  have hcube :
      (Fintype.card (BooleanCube (2 * n)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp [BooleanCube, Fintype.card_bool]
  have hslice :
      (Fintype.card (Slice (2 * n) n) : ℝ) = Nat.choose (2 * n) n := by
    exact_mod_cast (slice_card_eq_choose (n := 2 * n) (r := n))
  unfold Boolean.CubeFourier.expect Probability.avg
  rw [hsum, hcube, hslice]
  have hchoose : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n)))
  field_simp [hchoose]

theorem matchingBalancedSliceLift_cayley_bilinear
    {n : ℕ} (hn : 0 < n)
    (g h : Slice (2 * n) n → ℝ) :
    Boolean.CubeFourier.expect (fun x =>
        matchingBalancedSliceLift g x *
          ∑ y : matchingEvenParityCube n,
            matchingEvenParityCayleyWeight y *
              matchingBalancedSliceLift h (matchingCubeXor x y.1)) =
      ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
        Probability.avg (fun S : Slice (2 * n) n =>
          g S * ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * h T) := by
  classical
  let p : BooleanCube (2 * n) → Prop := fun x =>
    (matchingParitySupport x).card = n
  let s : Finset (BooleanCube (2 * n)) := Finset.univ.filter p
  let e : {x : BooleanCube (2 * n) // p x} ≃ Slice (2 * n) n :=
    { toFun := fun x => ⟨matchingParitySupport x.1, x.2⟩
      invFun := fun S =>
        ⟨matchingCubePoint S.1, by
          dsimp [p]
          rw [matchingCubePoint_support_eq]
          exact S.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact matchingCubePoint_matchingParitySupport x.1
      right_inv := by
        intro S
        apply Subtype.ext
        exact matchingCubePoint_support_eq S.1 }
  let f : BooleanCube (2 * n) → ℝ := fun x =>
    matchingBalancedSliceLift g x *
      ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          matchingBalancedSliceLift h (matchingCubeXor x y.1)
  have hsum :
      (∑ x : BooleanCube (2 * n),
        f x) =
        ∑ S : Slice (2 * n) n,
          g S * ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * h T := by
    have hfilter :
        (∑ x : BooleanCube (2 * n), f x) =
          ∑ x ∈ s, f x := by
      symm
      apply Finset.sum_subset
      · simp [s]
      · intro x hx hxs
        have hpx : ¬ p x := by
          intro hpx
          apply hxs
          simp [s, hpx]
        simp [f, matchingBalancedSliceLift, p, hpx]
    have hsubtype :
        (∑ x ∈ s, f x) =
          ∑ x : {x : BooleanCube (2 * n) // p x},
            f x.1 := by
      exact Finset.sum_subtype s (fun x => by simp [s]) f
    calc
      _ = ∑ x ∈ s, f x := hfilter
      _ = ∑ x : {x : BooleanCube (2 * n) // p x},
          f x.1 := hsubtype
      _ = ∑ x : {x : BooleanCube (2 * n) // p x},
          g (e x) * ∑ T : Slice (2 * n) n,
            matchingKernelWeight (e x) T * h T := by
        apply Fintype.sum_congr
        intro x
        let Sx : Slice (2 * n) n :=
          ⟨matchingParitySupport x.1, x.2⟩
        have hxS : matchingSliceIndicator Sx = x.1 := by
          change matchingCubePoint (matchingParitySupport x.1) = x.1
          exact matchingCubePoint_matchingParitySupport x.1
        have hleft : matchingBalancedSliceLift g x.1 = g Sx := by
          have hxcard : (matchingParitySupport x.1).card = n := by
            simpa [p] using x.2
          unfold matchingBalancedSliceLift
          rw [dite_eq_left hxcard]
        have hright := matchingBalancedSliceLift_cayley_at hn h Sx
        rw [hxS] at hright
        change matchingBalancedSliceLift g x.1 *
          ∑ y : matchingEvenParityCube n,
            matchingEvenParityCayleyWeight y *
              matchingBalancedSliceLift h (matchingCubeXor x.1 y.1) =
          g Sx * ∑ T : Slice (2 * n) n,
            matchingKernelWeight Sx T * h T
        rw [hleft, hright]
      _ = ∑ S : Slice (2 * n) n,
          g S * ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * h T := by
        exact Fintype.sum_equiv e
          (fun x => g (e x) * ∑ T : Slice (2 * n) n,
            matchingKernelWeight (e x) T * h T)
          (fun S => g S * ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * h T) (by intro x; rfl)
  have hcube :
      (Fintype.card (BooleanCube (2 * n)) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    simp [BooleanCube, Fintype.card_bool]
  have hslice :
      (Fintype.card (Slice (2 * n) n) : ℝ) = Nat.choose (2 * n) n := by
    exact_mod_cast (slice_card_eq_choose (n := 2 * n) (r := n))
  unfold Boolean.CubeFourier.expect Probability.avg
  rw [hsum, hcube, hslice]
  have hchoose : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : n ≤ 2 * n)))
  field_simp [hchoose]

theorem matchingCubeCharacter_eq_neg_one_pow_intersection
    {N : ℕ} (A : Finset (Fin N)) (x : BooleanCube N) :
    Boolean.CubeFourier.chiB A x =
      (-1 : ℝ) ^ (A ∩ matchingParitySupport x).card := by
  rw [Boolean.CubeFourier.chiB_apply]
  have hterm (i : Fin N) (hi : i ∈ A) :
      Boolean.CubeFourier.signOf (x i) =
        if i ∈ matchingParitySupport x then (-1 : ℝ) else 1 := by
    by_cases hmem : i ∈ matchingParitySupport x
    · have htrue : x i = true := by
        simpa [matchingParitySupport] using hmem
      simp [hmem, htrue, Boolean.CubeFourier.signOf]
    · have hfalse : x i = false := by
        cases hxi : x i with
        | false => rfl
        | true =>
            exfalso
            apply hmem
            simp [matchingParitySupport, hxi]
      simp [hmem, hfalse, Boolean.CubeFourier.signOf]
  calc
    (∏ i ∈ A, Boolean.CubeFourier.signOf (x i)) =
        ∏ i ∈ A, (if i ∈ matchingParitySupport x then (-1 : ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hterm i hi
    _ = ∏ i ∈ A ∩ matchingParitySupport x, (-1 : ℝ) := by
      rw [← Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp
    _ = (-1 : ℝ) ^ (A ∩ matchingParitySupport x).card := by
      simp

theorem matchingCubeCharacter_complement
    {N : ℕ} (A : Finset (Fin N)) (x : BooleanCube N) :
    Boolean.CubeFourier.chiB (Finset.univ \ A) x =
      (-1 : ℝ) ^ (matchingParitySupport x).card *
        Boolean.CubeFourier.chiB A x := by
  have hinter :
      (Finset.univ \ A) ∩ matchingParitySupport x =
        matchingParitySupport x \ A := by
    ext i
    simp [and_comm]
  have hle : (matchingParitySupport x ∩ A).card ≤
      (matchingParitySupport x).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hpow :
      (-1 : ℝ) ^ ((matchingParitySupport x).card -
        (matchingParitySupport x ∩ A).card) =
        (-1 : ℝ) ^ (matchingParitySupport x).card *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card := by
    have hsum :
        (-1 : ℝ) ^ ((matchingParitySupport x).card -
            (matchingParitySupport x ∩ A).card) *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card =
        (-1 : ℝ) ^ (matchingParitySupport x).card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hsq :
        (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card = 1 := by
      rw [← pow_add]
      norm_num
    calc
      (-1 : ℝ) ^ ((matchingParitySupport x).card -
          (matchingParitySupport x ∩ A).card) =
          (-1 : ℝ) ^ ((matchingParitySupport x).card -
            (matchingParitySupport x ∩ A).card) * 1 := by ring
      _ = (-1 : ℝ) ^ ((matchingParitySupport x).card -
            (matchingParitySupport x ∩ A).card) *
          ((-1 : ℝ) ^ (matchingParitySupport x ∩ A).card *
            (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card) := by
        rw [hsq]
      _ = ((-1 : ℝ) ^ ((matchingParitySupport x).card -
            (matchingParitySupport x ∩ A).card) *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card) *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card := by ring
      _ = (-1 : ℝ) ^ (matchingParitySupport x).card *
          (-1 : ℝ) ^ (matchingParitySupport x ∩ A).card := by rw [hsum]
  rw [matchingCubeCharacter_eq_neg_one_pow_intersection,
    matchingCubeCharacter_eq_neg_one_pow_intersection, hinter,
    Finset.card_sdiff]
  rw [Finset.inter_comm A (matchingParitySupport x)]
  exact hpow

theorem matchingEvenParityCharacter_complement
    {n : ℕ} (A : Finset (Fin (2 * n)))
    (y : matchingEvenParityCube n) :
    matchingEvenParityCharacter (Finset.univ \ A) y =
      matchingEvenParityCharacter A y := by
  change Boolean.CubeFourier.chiB (Finset.univ \ A) y.1 =
    Boolean.CubeFourier.chiB A y.1
  rw [matchingCubeCharacter_complement]
  rw [y.2.neg_one_pow]
  simp

theorem matchingEvenParityCayleyEigenvalue_complement
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    matchingEvenParityCayleyEigenvalue (Finset.univ \ A) =
      matchingEvenParityCayleyEigenvalue A := by
  unfold matchingEvenParityCayleyEigenvalue
  apply Finset.sum_congr rfl
  intro y hy
  rw [matchingEvenParityCharacter_complement]

theorem matchingBalancedSliceLift_fourierCoeff_complement
    {n : ℕ} (g : Slice (2 * n) n → ℝ) (A : Finset (Fin (2 * n))) :
    Boolean.CubeFourier.fourierCoeff
        (matchingBalancedSliceLift g) (Finset.univ \ A) =
      (-1 : ℝ) ^ n *
        Boolean.CubeFourier.fourierCoeff
          (matchingBalancedSliceLift g) A := by
  classical
  unfold Boolean.CubeFourier.fourierCoeff
  have hpoint : ∀ x : BooleanCube (2 * n),
      matchingBalancedSliceLift g x *
          Boolean.CubeFourier.chiB (Finset.univ \ A) x =
        (-1 : ℝ) ^ n *
          (matchingBalancedSliceLift g x *
            Boolean.CubeFourier.chiB A x) := by
    intro x
    by_cases hx : (matchingParitySupport x).card = n
    · have hchar := matchingCubeCharacter_complement A x
      rw [hchar, hx]
      simp only [matchingBalancedSliceLift, dite_eq_left hx]
      ring
    · simp only [matchingBalancedSliceLift, dite_eq_right hx, zero_mul, mul_zero]
  unfold Boolean.CubeFourier.expect
  rw [show (∑ x : BooleanCube (2 * n),
      matchingBalancedSliceLift g x *
        Boolean.CubeFourier.chiB (Finset.univ \ A) x) =
      ∑ x : BooleanCube (2 * n),
        (-1 : ℝ) ^ n *
          (matchingBalancedSliceLift g x *
            Boolean.CubeFourier.chiB A x) by
        apply Finset.sum_congr rfl
        intro x hx
        exact hpoint x]
  rw [← Finset.mul_sum]
  rw [mul_div_assoc]

/-- The complement `i ↦ !x i` of a cube point. -/
def matchingCubeComplement {N : ℕ} (x : BooleanCube N) : BooleanCube N :=
  fun i => !x i

/-- For odd `t` the cube average of the product of the `t` factors vanishes, by symmetry under
complementing the cube point. So the odd Johnson coefficients of the matching kernel are
zero. -/

theorem matchingKernelSpectralCoeff_zero_of_odd
    {n t : ℕ} (ht : t ≤ n) (htOdd : Odd t)
    (p r : Equiv.Perm (Fin n)) :
    Probability.avg (fun b : BooleanCube n =>
      ∏ i : Fin t, matchingKernelSpectralFactor ht p r b i) = 0 := by
  classical
  let σ : BooleanCube n → BooleanCube n := matchingCubeComplement
  let F : BooleanCube n → ℝ := fun b =>
    ∏ i : Fin t, matchingKernelSpectralFactor ht p r b i
  have hσ : Function.Involutive σ := by
    intro b
    funext i
    simp [σ, matchingCubeComplement]
  have hfactor : ∀ b : BooleanCube n, ∀ i : Fin t,
      matchingKernelSpectralFactor ht p r (σ b) i =
        -matchingKernelSpectralFactor ht p r b i := by
    intro b i
    by_cases hleft : b (p.symm (matchingKernelSpectralIndex ht i))
    <;> by_cases hright : b (r.symm (matchingKernelSpectralIndex ht i))
    <;> simp [matchingKernelSpectralFactor, σ, matchingCubeComplement,
        hleft, hright]
  have hterm (b : BooleanCube n) : F (σ b) = -F b := by
    dsimp [F]
    calc
      (∏ i : Fin t, matchingKernelSpectralFactor ht p r (σ b) i) =
          ∏ i : Fin t, (-matchingKernelSpectralFactor ht p r b i) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact hfactor b i
      _ = (∏ i : Fin t, (-1 : ℝ)) *
          (∏ i : Fin t, matchingKernelSpectralFactor ht p r b i) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        ring
      _ = -(∏ i : Fin t, matchingKernelSpectralFactor ht p r b i) := by
        rw [Finset.prod_const]
        simp [htOdd.neg_one_pow]
  have hsum :
      (∑ b : BooleanCube n, (F b + F (σ b))) = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [hterm]
    ring
  change
    (∑ b : BooleanCube n, F b) /
        (Fintype.card (BooleanCube n) : ℝ) = 0
  rw [Boolean.Cube.sum_symm_by_involution σ hσ]
  rw [hsum]
  ring

theorem matchingCubeComplement_support_eq {N : ℕ} (x : BooleanCube N) :
    matchingParitySupport (matchingCubeComplement x) =
      Finset.univ \ matchingParitySupport x := by
  ext i
  simp only [matchingParitySupport, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff]
  cases hxi : x i <;> simp [matchingCubeComplement, hxi]

theorem matchingCubeComplement_support_card {N : ℕ} (x : BooleanCube N) :
    (matchingParitySupport (matchingCubeComplement x)).card =
      N - (matchingParitySupport x).card := by
  rw [matchingCubeComplement_support_eq]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem matchingCubeComplement_mem_evenParity {n : ℕ}
    {x : BooleanCube (2 * n)}
    (hx : Even (matchingParitySupport x).card) :
    Even (matchingParitySupport (matchingCubeComplement x)).card := by
  rcases hx with ⟨a, ha⟩
  have hle' := Finset.card_le_card (Finset.subset_univ (matchingParitySupport x))
  have hle : (matchingParitySupport x).card ≤ 2 * n := by
    simpa [Fintype.card_fin] using hle'
  rw [matchingCubeComplement_support_card]
  refine ⟨n - a, ?_⟩
  omega

theorem matchingCubeComplement_chiB {N : ℕ} (A : Finset (Fin N))
    (x : BooleanCube N) :
    Boolean.CubeFourier.chiB A (matchingCubeComplement x) =
      (-1 : ℝ)^A.card * Boolean.CubeFourier.chiB A x := by
  rw [Boolean.CubeFourier.chiB_apply,
    Boolean.CubeFourier.chiB_apply]
  calc
    (∏ i ∈ A, Boolean.CubeFourier.signOf
        (matchingCubeComplement x i)) =
        ∏ i ∈ A, ((-1 : ℝ) *
          Boolean.CubeFourier.signOf (x i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      cases hxi : x i <;>
        simp [matchingCubeComplement, hxi,
          Boolean.CubeFourier.signOf]
    _ = (∏ i ∈ A, (-1 : ℝ)) *
        ∏ i ∈ A, Boolean.CubeFourier.signOf (x i) := by
      rw [Finset.prod_mul_distrib]
    _ = (-1 : ℝ)^A.card *
        ∏ i ∈ A, Boolean.CubeFourier.signOf (x i) := by simp

theorem matchingEvenParityCayleyWeight_complement
    {n : ℕ} (x : matchingEvenParityCube n) :
    matchingEvenParityCayleyWeight
        ⟨matchingCubeComplement x.val,
          matchingCubeComplement_mem_evenParity x.property⟩ =
      matchingEvenParityCayleyWeight x := by
  rcases x.property with ⟨a, ha⟩
  have hle' := Finset.card_le_card (Finset.subset_univ (matchingParitySupport x.val))
  have hle : (matchingParitySupport x.val).card ≤ 2 * n := by
    simpa [Fintype.card_fin] using hle'
  have ha_le : a ≤ n := by omega
  change 1 / ((2^n : ℕ) * Nat.choose n
    ((matchingParitySupport (matchingCubeComplement x.val)).card / 2) : ℝ) =
    1 / ((2^n : ℕ) * Nat.choose n
    ((matchingParitySupport x.val).card / 2) : ℝ)
  rw [matchingCubeComplement_support_card]
  have hcard : (2*n - (matchingParitySupport x.val).card) / 2 =
      n - (matchingParitySupport x.val).card / 2 := by
    rw [ha]
    omega
  rw [hcard, ha]
  have hhalf : (a + a) / 2 = a := by omega
  rw [hhalf]
  rw [Nat.choose_symm ha_le]

/-- Complementation on the even-parity cube of `{0,1}^(2n)`, which preserves even parity. -/
noncomputable def matchingEvenParityComplement {n : ℕ}
    (x : matchingEvenParityCube n) : matchingEvenParityCube n :=
  ⟨matchingCubeComplement x.val, matchingCubeComplement_mem_evenParity x.property⟩

/-- Complementation as an involutive bijection of the even-parity cube. -/
noncomputable def matchingEvenParityComplementEquiv (n : ℕ) :
    matchingEvenParityCube n ≃ matchingEvenParityCube n where
  toFun := matchingEvenParityComplement
  invFun := matchingEvenParityComplement
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp [matchingEvenParityComplement, matchingCubeComplement]
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp [matchingEvenParityComplement, matchingCubeComplement]

theorem matchingEvenParityCayleyEigenvalue_eq_zero_of_odd {n : ℕ}
    {A : Finset (Fin (2 * n))} (hA : Odd A.card) :
    matchingEvenParityCayleyEigenvalue A = 0 := by
  classical
  let e := matchingEvenParityComplementEquiv n
  let f : matchingEvenParityCube n → ℝ :=
    fun y => matchingEvenParityCayleyWeight y *
      matchingEvenParityCharacter A y
  have hsum :
      matchingEvenParityCayleyEigenvalue A = ∑ y, f (e y) := by
    unfold matchingEvenParityCayleyEigenvalue
    exact (Fintype.sum_equiv e (fun y => f (e y)) f
      (fun y => rfl)).symm
  have hterm (y : matchingEvenParityCube n) : f (e y) = -f y := by
    change matchingEvenParityCayleyWeight
        ⟨matchingCubeComplement y.val,
          matchingCubeComplement_mem_evenParity y.property⟩ *
      matchingEvenParityCharacter A
        ⟨matchingCubeComplement y.val,
          matchingCubeComplement_mem_evenParity y.property⟩ =
      -(matchingEvenParityCayleyWeight y *
        matchingEvenParityCharacter A y)
    rw [matchingEvenParityCayleyWeight_complement]
    unfold matchingEvenParityCharacter
    rw [matchingCubeComplement_chiB]
    have hpow : (-1 : ℝ)^A.card = -1 := by
      rcases hA with ⟨k, hk⟩
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  have hsum_neg :
      matchingEvenParityCayleyEigenvalue A =
        -matchingEvenParityCayleyEigenvalue A := by
    calc
      matchingEvenParityCayleyEigenvalue A = ∑ y, f (e y) := hsum
      _ = ∑ y, -f y := by
        apply Finset.sum_congr rfl
        intro y hy
        exact hterm y
      _ = -∑ y, f y := by simp
      _ = -matchingEvenParityCayleyEigenvalue A := by rfl
  linarith

theorem matchingEvenParityCayleyEigenvalue_eq_layer_sum
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    matchingEvenParityCayleyEigenvalue A =
      ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ∑ y ∈ (Finset.univ.filter
            (fun y : matchingEvenParityCube n =>
              (matchingParitySupport y.val).card = 2 * d)),
            matchingEvenParityCharacter A y := by
  classical
  unfold matchingEvenParityCayleyEigenvalue
  have hpoint (y : matchingEvenParityCube n) :
      matchingEvenParityCayleyWeight y *
          matchingEvenParityCharacter A y =
        ∑ d ∈ Finset.range (n + 1),
          if (matchingParitySupport y.val).card = 2 * d then
            matchingEvenParityCayleyWeight y *
              matchingEvenParityCharacter A y
          else 0 := by
    rcases y.property with ⟨a, ha⟩
    have hle' := Finset.card_le_card
      (Finset.subset_univ (matchingParitySupport y.val))
    have hle : (matchingParitySupport y.val).card ≤ 2 * n := by
      simpa [Fintype.card_fin] using hle'
    have ha_le : a ≤ n := by
      rw [ha] at hle
      omega
    have haa : a + a = 2 * a := by omega
    rw [Finset.sum_eq_single a
      (f := fun d : ℕ =>
        if (matchingParitySupport y.val).card = 2 * d then
          matchingEvenParityCayleyWeight y *
            matchingEvenParityCharacter A y
        else 0)
      (s := Finset.range (n + 1))]
    · simp [ha, haa]
    · intro b hb hba
      have hne : (matchingParitySupport y.val).card ≠ 2 * b := by
        intro hab
        apply hba
        rw [ha] at hab
        omega
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_range.2 (Nat.lt_succ_of_le ha_le))).elim
  calc
    (∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y *
          matchingEvenParityCharacter A y) =
      ∑ y : matchingEvenParityCube n,
        ∑ d ∈ Finset.range (n + 1),
          if (matchingParitySupport y.val).card = 2 * d then
            matchingEvenParityCayleyWeight y *
              matchingEvenParityCharacter A y
          else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact hpoint y
    _ = ∑ d ∈ Finset.range (n + 1),
        ∑ y : matchingEvenParityCube n,
          if (matchingParitySupport y.val).card = 2 * d then
            matchingEvenParityCayleyWeight y *
              matchingEvenParityCharacter A y
          else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ∑ y ∈ (Finset.univ.filter
            (fun y : matchingEvenParityCube n =>
              (matchingParitySupport y.val).card = 2 * d)),
            matchingEvenParityCharacter A y := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : (matchingParitySupport y.val).card = 2 * d
      · have hweight :
            matchingEvenParityCayleyWeight y =
              1 / ((2^n : ℕ) * Nat.choose n d : ℝ) := by
          change 1 / ((2^n : ℕ) * Nat.choose n
            ((matchingParitySupport y.val).card / 2) : ℝ) =
            1 / ((2^n : ℕ) * Nat.choose n d : ℝ)
          rw [h]
          simp
        rw [hweight]
      · exact (h (Finset.mem_filter.mp hy).2).elim

theorem matchingEvenParityCharacter_eq_neg_one_pow_intersection
    {n : ℕ} (A : Finset (Fin (2 * n)))
    (x : matchingEvenParityCube n) :
    matchingEvenParityCharacter A x =
      (-1 : ℝ) ^ (A ∩ matchingParitySupport x.1).card := by
  unfold matchingEvenParityCharacter
  rw [Boolean.CubeFourier.chiB_apply]
  have hterm (i : Fin (2 * n)) (hi : i ∈ A) :
      Boolean.CubeFourier.signOf (x.1 i) =
        if i ∈ matchingParitySupport x.1 then (-1 : ℝ) else 1 := by
    by_cases hmem : i ∈ matchingParitySupport x.1
    · have htrue : x.1 i = true := by
        simpa [matchingParitySupport] using hmem
      simp [hmem, htrue, Boolean.CubeFourier.signOf]
    · have hfalse : x.1 i = false := by
        cases hxi : x.1 i with
        | false => rfl
        | true =>
            exfalso
            apply hmem
            simp [matchingParitySupport, hxi]
      simp [hmem, hfalse, Boolean.CubeFourier.signOf]
  calc
    (∏ i ∈ A, Boolean.CubeFourier.signOf (x.1 i)) =
        ∏ i ∈ A, if i ∈ matchingParitySupport x.1 then
          (-1 : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hterm i hi
    _ = ∏ i ∈ A.filter (fun i => i ∈ matchingParitySupport x.1),
        (-1 : ℝ) := by
      rw [← Finset.prod_filter]
    _ = (-1 : ℝ) ^ (A ∩ matchingParitySupport x.1).card := by
      have hfilter :
          A.filter (fun i => i ∈ matchingParitySupport x.1) =
            A ∩ matchingParitySupport x.1 := by
        ext i
        simp
      rw [hfilter]
      simp
/-- The points of `{0,1}^n` of weight `d` number `C(n, d)`. This is the fiber count used when a
layer sum over the Boolean cube is compared with a binomial tail. -/

theorem matchingBooleanCube_support_card_fiber_card
    {n d : ℕ} :
    Fintype.card {x : BooleanCube n // (matchingParitySupport x).card = d} =
      Nat.choose n d := by
  let e :
      {x : BooleanCube n // (matchingParitySupport x).card = d} ≃
        Slice n d :=
    { toFun := fun x => ⟨matchingParitySupport x.1, x.2⟩
      invFun := fun S =>
        ⟨matchingCubePoint S.1, by
          rw [matchingCubePoint_support_eq]
          exact S.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        exact matchingCubePoint_matchingParitySupport x.1
      right_inv := by
        intro S
        apply Subtype.ext
        exact matchingCubePoint_support_eq S.1 }
  rw [Fintype.card_congr e]
  exact _root_.Slice.card

theorem matchingBooleanCube_tail_eq_binomialMass_sum
    {n : ℕ} (t : ℝ) :
    Probability.eventProb (fun x : BooleanCube n =>
      t < |((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)|) =
      ∑ d ∈ Finset.range (n + 1),
        (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
        else 0) := by
  let h : BooleanCube n → ℝ := fun x =>
    if t < |((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)| then 1 else 0
  have hsum :
      ∑ x : BooleanCube n, h x =
        ∑ d ∈ Finset.range (n + 1),
          ∑ x : BooleanCube n,
            (if (matchingParitySupport x).card = d then h x else 0) := by
    calc
      ∑ x : BooleanCube n, h x =
          ∑ x : BooleanCube n,
            ∑ d ∈ Finset.range (n + 1),
              (if (matchingParitySupport x).card = d then h x else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hcard :
            (matchingParitySupport x).card ≤ n := by
          simpa using (Finset.card_le_univ (matchingParitySupport x))
        have hdmem :
            (matchingParitySupport x).card ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]
          omega
        rw [Finset.sum_eq_single (matchingParitySupport x).card]
        · simp
        · intro b hb hne
          rw [ite_eq_right (Ne.symm hne)]
        · intro hnot
          exact (hnot hdmem).elim
      _ = ∑ d ∈ Finset.range (n + 1),
            ∑ x : BooleanCube n,
              (if (matchingParitySupport x).card = d then h x else 0) := by
        rw [Finset.sum_comm]
  have hlayer (d : ℕ) :
      ∑ x : BooleanCube n,
          (if (matchingParitySupport x).card = d then h x else 0) =
        (if d ≤ n then
          ((Nat.choose n d : ℕ) : ℝ) *
            (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then 1 else 0)
        else 0) := by
    by_cases hd : d ≤ n
    · rw [ite_eq_left hd]
      have hfilter :
          ∑ x : BooleanCube n,
              (if (matchingParitySupport x).card = d then h x else 0) =
            ∑ x ∈ (Finset.univ.filter
              (fun x : BooleanCube n => (matchingParitySupport x).card = d)), h x := by
          rw [← Finset.sum_filter]
      rw [hfilter]
      have hsubtype :
          (Finset.univ.filter
              (fun x : BooleanCube n => (matchingParitySupport x).card = d)).sum h =
            ∑ x : {x : BooleanCube n // (matchingParitySupport x).card = d}, h x := by
        exact Finset.sum_subtype _ (fun x => by simp) (fun x => h x)
      rw [hsubtype]
      have hconst : ∀ x : {x : BooleanCube n // (matchingParitySupport x).card = d},
          h x = if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then 1 else 0 := by
        intro x
        simp [h, x.property]
      calc
        (∑ x : {x : BooleanCube n // (matchingParitySupport x).card = d}, h x) =
            ∑ _x : {x : BooleanCube n // (matchingParitySupport x).card = d},
              (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro x hx
                exact hconst x
        _ = (Fintype.card {x : BooleanCube n // (matchingParitySupport x).card = d} : ℝ) *
            (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then 1 else 0) := by
              simp [nsmul_eq_mul]
        _ = ((Nat.choose n d : ℕ) : ℝ) *
            (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then 1 else 0) := by
              simp only [matchingBooleanCube_support_card_fiber_card]
    · rw [ite_eq_right hd]
      have hzero : ∀ x : BooleanCube n,
          (matchingParitySupport x).card ≠ d := by
        intro x hxd
        exact hd (by
          rw [← hxd]
          simpa using (Finset.card_le_univ (matchingParitySupport x)))
      simp [hzero]
  unfold Probability.eventProb Probability.avg
  rw [hsum]
  have hcardcube : Fintype.card (BooleanCube n) = 2 ^ n := by
    simp [BooleanCube, Fintype.card_fin, Fintype.card_bool]
  rw [hcardcube, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hlayer]
  have hdn : d ≤ n := by
    simp only [Finset.mem_range] at hd
    omega
  have hcast :
      |((2 * d : ℕ) : ℝ) - (n : ℝ)| = |(2 : ℝ) * (d : ℝ) - (n : ℝ)| := by
    norm_num [Nat.cast_mul]
  by_cases he : t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| <;>
    rw [hcast] at he ⊢ <;> simp [hdn, he]

/-- The real value `1` or `0` of a bit. -/
def matchingBooleanBitValue : Bool → ℝ := fun b => if b then 1 else 0

theorem matchingBooleanBit_centered_mgf (lam : ℝ) :
    Probability.avg (fun b : Bool =>
      Real.exp (lam * (matchingBooleanBitValue b - (1 / 2 : ℝ)))) ≤
      Real.exp (lam ^ (2 : ℕ) / 8) := by
  have havg :
      Probability.avg (fun b : Bool =>
        Real.exp (lam * (matchingBooleanBitValue b - (1 / 2 : ℝ)))) =
        (Real.exp (lam / 2) + Real.exp (-(lam / 2))) / 2 := by
    simp [matchingBooleanBitValue, Probability.avg, Fintype.card_bool]
    ring_nf
  rw [havg]
  have hcosh := Real.cosh_le_exp_half_sq (lam / 2)
  rw [Real.cosh_eq] at hcosh
  convert hcosh using 1; ring_nf

theorem matchingBooleanCube_centered_mgf {n : ℕ} (lam : ℝ) :
    Probability.avg (fun ω : Fin n → Bool =>
      Real.exp (lam * ∑ i : Fin n,
        (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)))) ≤
      Real.exp (lam ^ (2 : ℕ) * (n : ℝ) / 8) := by
  rw [Probability.Chernoff.avg_exp_mul_sum_eq_prod
    (g := fun b : Bool => matchingBooleanBitValue b - (1 / 2 : ℝ)) (lam := lam)]
  calc
    ∏ _i : Fin n,
        Probability.avg (fun b : Bool =>
          Real.exp (lam * (matchingBooleanBitValue b - (1 / 2 : ℝ)))) ≤
        ∏ _i : Fin n, Real.exp (lam ^ (2 : ℕ) / 8) := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
      · exact Probability.avg_nonneg fun b => Real.exp_nonneg _
      · exact matchingBooleanBit_centered_mgf lam
    _ = Real.exp (lam ^ (2 : ℕ) * (n : ℝ) / 8) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      congr 1
      ring_nf

theorem matchingBooleanCube_centered_upper_tail {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun ω : Fin n → Bool =>
      a * (n : ℝ) <
        ∑ i : Fin n, (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ))) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * (n : ℝ))) := by
  refine Probability.HadLintest.eventProb_centeredSum_gt_le_exp_neg_two_mul_sq
    (S := fun ω : Fin n → Bool =>
      ∑ i : Fin n, (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)))
    ha ?_
  simpa only [mul_assoc] using matchingBooleanCube_centered_mgf (n := n) (4 * a)

theorem matchingBooleanCube_centered_lower_tail {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Probability.eventProb (fun ω : Fin n → Bool =>
      ∑ i : Fin n, (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)) <
        -(a * (n : ℝ))) ≤
      Real.exp (-(2 * a ^ (2 : ℕ) * (n : ℝ))) := by
  let Sneg : (Fin n → Bool) → ℝ := fun ω =>
    ∑ i : Fin n, ((1 / 2 : ℝ) - matchingBooleanBitValue (ω i))
  have hsum (ω : Fin n → Bool) :
      (∑ i : Fin n, ((1 / 2 : ℝ) - matchingBooleanBitValue (ω i))) =
        -∑ i : Fin n, (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)) := by
    calc
      (∑ i : Fin n, ((1 / 2 : ℝ) - matchingBooleanBitValue (ω i))) =
          ∑ i : Fin n, -(matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = -∑ i : Fin n, (matchingBooleanBitValue (ω i) - (1 / 2 : ℝ)) := by
        rw [Finset.sum_neg_distrib]
  have hmgf : Probability.avg (fun ω : Fin n → Bool =>
      Real.exp ((4 * a) * Sneg ω)) ≤
      Real.exp ((4 * a) ^ (2 : ℕ) * (n : ℝ) / 8) := by
    have h := matchingBooleanCube_centered_mgf (n := n) (-(4 * a))
    convert h using 1
    · apply Probability.avg_eq_of_const
      intro ω
      congr 1
      dsimp [Sneg]
      rw [hsum]
      ring
    · ring_nf
  have hupper := Probability.HadLintest.eventProb_centeredSum_gt_le_exp_neg_two_mul_sq
    (S := Sneg) ha hmgf
  apply le_trans ?_ hupper
  apply Probability.eventProb_mono
  intro ω hω
  dsimp [Sneg] at hω ⊢
  rw [hsum]
  linarith

theorem matchingBooleanCube_support_card_eq_sum {n : ℕ} (x : BooleanCube n) :
    ((matchingParitySupport x).card : ℝ) =
      ∑ i : Fin n, matchingBooleanBitValue (x i) := by
  unfold matchingParitySupport
  rw [Finset.card_filter]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [matchingBooleanBitValue]

theorem matchingBooleanCube_twoSidedSupportTail_le
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    Probability.eventProb (fun x : BooleanCube n =>
      t < |((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)|) ≤
      2 * Real.exp (-(t ^ (2 : ℕ) / (2 * (n : ℝ)))) := by
  let a : ℝ := t / (2 * (n : ℝ))
  have han : 0 < a := by
    dsimp [a]
    positivity
  have hupper := matchingBooleanCube_centered_upper_tail (n := n) (a := a) han
  have hlower := matchingBooleanCube_centered_lower_tail (n := n) (a := a) han
  let E : BooleanCube n → Prop := fun x =>
    t < |((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)|
  let U : BooleanCube n → Prop := fun x =>
    t < ((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)
  let L : BooleanCube n → Prop := fun x =>
    ((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ) < -t
  have hsub : ∀ x, E x → U x ∨ L x := by
    intro x hx
    dsimp [E, U, L] at hx ⊢
    by_cases hpos : 0 ≤ ((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ)
    · left
      rw [abs_of_nonneg hpos] at hx
      norm_num [Nat.cast_mul] at hx ⊢
      exact hx
    · right
      have hneg : ((2 * (matchingParitySupport x).card : ℕ) : ℝ) - (n : ℝ) < 0 :=
        lt_of_not_ge hpos
      rw [abs_of_neg hneg] at hx
      norm_num [Nat.cast_mul] at hx ⊢
      linarith
  have hU : Probability.eventProb U ≤
      Probability.eventProb (fun x : BooleanCube n =>
        a * (n : ℝ) < ∑ i : Fin n, (matchingBooleanBitValue (x i) - 1 / 2)) := by
    apply Probability.eventProb_mono
    intro x hx
    dsimp [U, a] at hx ⊢
    have hcard := matchingBooleanCube_support_card_eq_sum x
    have hcenter :
        (∑ i : Fin n, (matchingBooleanBitValue (x i) - 1 / 2)) =
          (∑ i : Fin n, matchingBooleanBitValue (x i)) - (n : ℝ) / 2 := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, Fintype.card_fin]
      ring
    norm_num [Nat.cast_mul] at hx
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hscale : t / (2 * (n : ℝ)) * (n : ℝ) = t / 2 := by
      field_simp
    rw [hscale]
    nlinarith [hcard, hcenter]
  have hL : Probability.eventProb L ≤
      Probability.eventProb (fun x : BooleanCube n =>
        ∑ i : Fin n, (matchingBooleanBitValue (x i) - 1 / 2) <
          -(a * (n : ℝ))) := by
    apply Probability.eventProb_mono
    intro x hx
    dsimp [L, a] at hx ⊢
    have hcard := matchingBooleanCube_support_card_eq_sum x
    have hcenter :
        (∑ i : Fin n, (matchingBooleanBitValue (x i) - 1 / 2)) =
          (∑ i : Fin n, matchingBooleanBitValue (x i)) - (n : ℝ) / 2 := by
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, Fintype.card_fin]
      ring
    norm_num [Nat.cast_mul] at hx
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hscale : t / (2 * (n : ℝ)) * (n : ℝ) = t / 2 := by
      field_simp
    rw [hscale]
    nlinarith [hcard, hcenter]
  calc
    Probability.eventProb E ≤ Probability.eventProb (fun x => U x ∨ L x) :=
      Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb U + Probability.eventProb L := Probability.eventProb_or_le U L
    _ ≤ Real.exp (-(2 * a ^ (2 : ℕ) * (n : ℝ))) +
        Real.exp (-(2 * a ^ (2 : ℕ) * (n : ℝ))) := by
      exact add_le_add (hU.trans hupper) (hL.trans hlower)
    _ = 2 * Real.exp (-(t ^ (2 : ℕ) / (2 * (n : ℝ)))) := by
      dsimp [a]
      field_simp
      ring

/-- The even-parity points of weight `2d` are in bijection with `Slice (2 * n) (2 * d)`, through
their support. -/
noncomputable def matchingEvenParityLayerSliceEquiv {n d : ℕ} :
    {y : matchingEvenParityCube n //
        (matchingParitySupport y.1).card = 2 * d} ≃
      Slice (2 * n) (2 * d) where
  toFun := fun y => ⟨matchingParitySupport y.1.1, y.2⟩
  invFun := fun T =>
    ⟨⟨matchingCubePoint T.1, by
        rw [matchingCubePoint_support_eq, T.2]
        exact even_two_mul d⟩, by
      rw [matchingCubePoint_support_eq]
      exact T.2⟩
  left_inv := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact matchingCubePoint_matchingParitySupport y.1.1
  right_inv := by
    intro T
    apply Subtype.ext
    exact matchingCubePoint_support_eq T.1

theorem matchingEvenParityLayer_character_sum_eq_krawtchouk
    {n d : ℕ} (A : Finset (Fin (2 * n))) :
    (Finset.univ.filter
        (fun y : matchingEvenParityCube n =>
          (matchingParitySupport y.1).card = 2 * d)).sum
        (matchingEvenParityCharacter A) =
      ∑ j : Fin (min A.card (2 * d) + 1),
        (-1 : ℝ)^j.1 *
          ((Nat.choose A.card j.1 *
            Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ) := by
  classical
  let p : matchingEvenParityCube n → Prop := fun y =>
    (matchingParitySupport y.1).card = 2 * d
  let s : Finset (matchingEvenParityCube n) := Finset.univ.filter p
  have hsubtype :
      s.sum (matchingEvenParityCharacter A) =
        ∑ y : {y : matchingEvenParityCube n // p y},
          matchingEvenParityCharacter A y.1 := by
    exact Finset.sum_subtype s (fun y => by simp [s, p])
      (fun y => matchingEvenParityCharacter A y)
  have hslice :
      (∑ y : {y : matchingEvenParityCube n // p y},
          matchingEvenParityCharacter A y.1) =
        ∑ T : Slice (2 * n) (2 * d),
          (-1 : ℝ) ^ (A ∩ T.1).card := by
    let e := matchingEvenParityLayerSliceEquiv (n := n) (d := d)
    exact Fintype.sum_equiv e
      (fun y => matchingEvenParityCharacter A y.1)
      (fun T => (-1 : ℝ) ^ (A ∩ T.1).card)
      (by
        intro y
        rw [matchingEvenParityCharacter_eq_neg_one_pow_intersection]
        rfl)
  have hinter :
      ∑ T : Slice (2 * n) (2 * d),
          (-1 : ℝ) ^ (A ∩ T.1).card =
        ∑ j : Fin (min A.card (2 * d) + 1),
          (-1 : ℝ)^j.1 *
            ((Nat.choose A.card j.1 *
              Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ) := by
    let q := min A.card (2 * d)
    let g : Slice (2 * n) (2 * d) → Fin (q + 1) := fun T =>
      ⟨(T.1 ∩ A).card, by
        have hA : (T.1 ∩ A).card ≤ A.card :=
          Finset.card_le_card Finset.inter_subset_right
        have hT' : (T.1 ∩ A).card ≤ T.1.card :=
          Finset.card_le_card Finset.inter_subset_left
        have hT : (T.1 ∩ A).card ≤ 2 * d := by
          rw [T.2] at hT'
          exact hT'
        dsimp [q]
        omega⟩
    rw [← Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Slice (2 * n) (2 * d))))
      (g := g)
      (f := fun T => (-1 : ℝ) ^ (A ∩ T.1).card)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjA : j.1 ≤ A.card := by
      have := j.2
      dsimp [g, q] at this
      omega
    have hjT : j.1 ≤ 2 * d := by
      have := j.2
      dsimp [g, q] at this
      omega
    have hfilter :
        (Finset.univ : Finset (Slice (2 * n) (2 * d))).filter (fun T => g T = j) =
          (Finset.univ : Finset (Slice (2 * n) (2 * d))).filter
            (fun T => (T.1 ∩ A).card = j.1) := by
      ext T
      simp [g, Fin.ext_iff]
    rw [hfilter]
    have hconst :
        ∀ T ∈ (Finset.univ : Finset (Slice (2 * n) (2 * d))).filter
            (fun T => (T.1 ∩ A).card = j.1),
          (-1 : ℝ) ^ (A ∩ T.1).card = (-1 : ℝ)^j.1 := by
      intro T hT
      have hTcard := (Finset.mem_filter.mp hT).2
      rw [Finset.inter_comm] at hTcard
      rw [hTcard]
    rw [Finset.sum_congr rfl hconst]
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [_root_.Slice.card_filter_slice_inter_eq_choose_mul_choose A hjT]
    dsimp [q] at *
    norm_num [Nat.cast_mul]
    ring
  simpa [s, p] using hsubtype.trans (hslice.trans hinter)

theorem matchingEvenParityLayer_normalized_krawtchouk_eq_slice_avg
    {n d : ℕ} (A : Finset (Fin (2 * n))) :
    (∑ j : Fin (min A.card (2 * d) + 1),
        (-1 : ℝ)^j.1 *
          ((Nat.choose A.card j.1 *
            Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ)) /
        ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) =
      Probability.avg (fun T : Slice (2 * n) (2 * d) =>
        (-1 : ℝ) ^ (A ∩ T.1).card) := by
  have hslice : Fintype.card (Slice (2 * n) (2 * d)) =
      Nat.choose (2 * n) (2 * d) := by
    exact slice_card_eq_choose
  have hsum :
      (Finset.univ.filter
        (fun y : matchingEvenParityCube n =>
          (matchingParitySupport y.1).card = 2 * d)).sum
        (matchingEvenParityCharacter A) =
      ∑ T : Slice (2 * n) (2 * d),
        (-1 : ℝ) ^ (A ∩ T.1).card := by
    let p : matchingEvenParityCube n → Prop := fun y =>
      (matchingParitySupport y.1).card = 2 * d
    let s : Finset (matchingEvenParityCube n) := Finset.univ.filter p
    have hsubtype :
        s.sum (matchingEvenParityCharacter A) =
          ∑ y : {y : matchingEvenParityCube n // p y},
            matchingEvenParityCharacter A y.1 := by
      exact Finset.sum_subtype s (fun y => by simp [s, p])
        (fun y => matchingEvenParityCharacter A y)
    have hslice' :
        (∑ y : {y : matchingEvenParityCube n // p y},
            matchingEvenParityCharacter A y.1) =
          ∑ T : Slice (2 * n) (2 * d),
            (-1 : ℝ) ^ (A ∩ T.1).card := by
      let e := matchingEvenParityLayerSliceEquiv (n := n) (d := d)
      exact Fintype.sum_equiv e
        (fun y => matchingEvenParityCharacter A y.1)
        (fun T => (-1 : ℝ) ^ (A ∩ T.1).card)
        (by
          intro y
          rw [matchingEvenParityCharacter_eq_neg_one_pow_intersection]
          rfl)
    simpa [s, p] using hsubtype.trans hslice'
  rw [matchingEvenParityLayer_character_sum_eq_krawtchouk] at hsum
  unfold Probability.avg
  rw [hslice]
  rw [hsum]

theorem matchingEvenParityCayleyEigenvalue_eq_weighted_krawtchouk
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    matchingEvenParityCayleyEigenvalue A =
      ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ∑ j : Fin (min A.card (2 * d) + 1),
            (-1 : ℝ)^j.1 *
              ((Nat.choose A.card j.1 *
                Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ) := by
  rw [matchingEvenParityCayleyEigenvalue_eq_layer_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [matchingEvenParityLayer_character_sum_eq_krawtchouk]

theorem matchingEvenParityCayleyEigenvalue_eq_weighted_slice_avg
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    matchingEvenParityCayleyEigenvalue A =
      ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ T.1).card) := by
  rw [matchingEvenParityCayleyEigenvalue_eq_weighted_krawtchouk]
  apply Finset.sum_congr rfl
  intro d hd
  have hdle : d ≤ n := by
    have h := Finset.mem_range.mp hd
    omega
  have hchoose : 0 < Nat.choose n d := Nat.choose_pos hdle
  have hchoose2 : 0 < Nat.choose (2 * n) (2 * d) := by
    apply Nat.choose_pos
    omega
  have hden : ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hchoose2.ne'
  have hnorm :=
    matchingEvenParityLayer_normalized_krawtchouk_eq_slice_avg
      (n := n) (d := d) A
  rw [← hnorm]
  field_simp [hchoose, hden]

theorem matchingEvenParityCayleyEigenvalue_empty_eq_degree
    {n : ℕ} :
    matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) =
      ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
  rw [matchingEvenParityCayleyEigenvalue_eq_weighted_krawtchouk]
  apply Finset.sum_congr rfl
  intro d _
  have hdim : min (∅ : Finset (Fin (2 * n))).card (2 * d) = 0 := by simp
  let j0 : Fin (min (∅ : Finset (Fin (2 * n))).card (2 * d) + 1) :=
    ⟨0, by simp⟩
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro b hb hbj
    have hbzero : b.1 = 0 := by
      have hblt : b.1 < 0 + 1 := by
        simpa [hdim] using b.2
      omega
    exact (hbj (Fin.ext hbzero)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ j0)).elim

theorem matchingEvenParityCayleyEigenvalue_empty_pos
    {n : ℕ} :
    0 < matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) := by
  rw [matchingEvenParityCayleyEigenvalue_empty_eq_degree]
  apply Finset.sum_pos'
  · intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hchoose : 0 < Nat.choose n d := Nat.choose_pos hdle
    have hden : 0 < ((2^n : ℕ) * Nat.choose n d : ℝ) := by
      exact_mod_cast Nat.mul_pos
        (Nat.pow_pos (by norm_num : 0 < (2 : ℕ))) hchoose
    exact mul_nonneg (one_div_nonneg.mpr hden.le) (by positivity)
  · refine ⟨0, by simp, ?_⟩
    norm_num

theorem matchingEvenParityCayleyEigenvalue_div_degree_eq_krawtchouk_ratio
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    matchingEvenParityCayleyEigenvalue A /
        matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) =
      (∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ∑ j : Fin (min A.card (2 * d) + 1),
            (-1 : ℝ)^j.1 *
              ((Nat.choose A.card j.1 *
                Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ)) /
      (∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) := by
  rw [matchingEvenParityCayleyEigenvalue_eq_weighted_krawtchouk,
    matchingEvenParityCayleyEigenvalue_empty_eq_degree]

theorem matchingEvenParityDegreeLayerWeight_succ_ratio
    {n d : ℕ} (hd : d < n) :
    (1 / ((2^n : ℕ) * Nat.choose n (d + 1) : ℝ)) *
        ((Nat.choose (2 * n) (2 * (d + 1)) : ℕ) : ℝ) =
      (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
        (((2 * (n - d) - 1 : ℕ) : ℝ) / ((2 * d + 1 : ℕ) : ℝ)) := by
  have hdn : d + 1 ≤ n := Nat.succ_le_iff.mpr hd
  have hdle : d ≤ n := by omega
  have h2d : 2 * d ≤ 2 * n := Nat.mul_le_mul_left 2 hdle
  have h2d1 : 2 * d + 1 ≤ 2 * n := by omega
  have hsubpow : 1 ≤ 2 * (n - d) := by omega
  have hchoose_d : 0 < Nat.choose n d := Nat.choose_pos hdle
  have hchoose_succ : 0 < Nat.choose n (d + 1) := Nat.choose_pos hdn
  have hchoose_2d : 0 < Nat.choose (2 * n) (2 * d) :=
    Nat.choose_pos h2d
  have hchoose_2d1 : 0 < Nat.choose (2 * n) (2 * d + 1) :=
    Nat.choose_pos h2d1
  have hchoose_2succ : 0 < Nat.choose (2 * n) (2 * (d + 1)) := by
    apply Nat.choose_pos
    omega
  have hpow : 0 < ((2^n : ℕ) : ℝ) := by positivity
  have hden : 0 < ((2^n : ℕ) * Nat.choose n d : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < (2 : ℕ))) hchoose_d
  have hden1 : 0 < ((2^n : ℕ) * Nat.choose n (d + 1) : ℝ) := by
    exact_mod_cast
      Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < (2 : ℕ))) hchoose_succ
  have hcd : 0 < ((Nat.choose n d : ℕ) : ℝ) := by positivity
  have hcd1 : 0 < ((Nat.choose n (d + 1) : ℕ) : ℝ) := by positivity
  have hchoose2a :
      Nat.choose (2 * n) (2 * (d + 1)) * (2 * d + 2) =
        Nat.choose (2 * n) (2 * d + 1) * (2 * n - (2 * d + 1)) := by
    have hi : 2 * (d + 1) = 2 * d + 1 + 1 := by omega
    have hp : 2 * d + 2 = 2 * d + 1 + 1 := by omega
    rw [hi, hp]
    exact Nat.choose_succ_right_eq (2 * n) (2 * d + 1)
  have hchoose2b :
      Nat.choose (2 * n) (2 * d + 1) * (2 * d + 1) =
        Nat.choose (2 * n) (2 * d) * (2 * n - 2 * d) := by
    simpa [Nat.add_comm] using
      (Nat.choose_succ_right_eq (2 * n) (2 * d))
  have hchooseN :
      Nat.choose n (d + 1) * (d + 1) =
        Nat.choose n d * (n - d) := by
    simpa [Nat.add_comm] using (Nat.choose_succ_right_eq n d)
  have hchoose2aR :
      ((Nat.choose (2 * n) (2 * (d + 1)) : ℕ) : ℝ) *
          (2 * (d : ℝ) + 2) =
        ((Nat.choose (2 * n) (2 * d + 1) : ℕ) : ℝ) *
          (2 * (n : ℝ) - (2 * (d : ℝ) + 1)) := by
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hchoose2a
    norm_num [Nat.cast_mul, Nat.cast_sub h2d1] at hcast ⊢
    convert hcast using 1
  have hchoose2bR :
      ((Nat.choose (2 * n) (2 * d + 1) : ℕ) : ℝ) *
          (2 * (d : ℝ) + 1) =
        ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
          (2 * (n : ℝ) - 2 * (d : ℝ)) := by
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hchoose2b
    norm_num [Nat.cast_mul, Nat.cast_sub h2d] at hcast ⊢
    convert hcast using 1
  have hchooseNR :
      ((Nat.choose n (d + 1) : ℕ) : ℝ) * ((d : ℝ) + 1) =
        ((Nat.choose n d : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ)) := by
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hchooseN
    norm_num [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ n)] at hcast ⊢
    convert hcast using 1
  have hchooseN2R :
      ((Nat.choose n (d + 1) : ℕ) : ℝ) *
          (2 * (d : ℝ) + 2) =
        ((Nat.choose n d : ℕ) : ℝ) * (2 * (n : ℝ) - 2 * (d : ℝ)) := by
    linear_combination 2 * hchooseNR
  let A : ℝ := ((Nat.choose (2 * n) (2 * (d + 1)) : ℕ) : ℝ)
  let B : ℝ := ((Nat.choose (2 * n) (2 * d + 1) : ℕ) : ℝ)
  let C : ℝ := ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
  let D : ℝ := ((Nat.choose n (d + 1) : ℕ) : ℝ)
  let E : ℝ := ((Nat.choose n d : ℕ) : ℝ)
  have hfactor :
      (2 * ((d : ℝ) + 1)) *
        (A * E * (2 * (d : ℝ) + 1) -
          C * D * (2 * (n : ℝ) - 2 * (d : ℝ) - 1)) = 0 := by
    dsimp [A, B, C, D, E] at *
    linear_combination
      (E * (2 * (d : ℝ) + 1)) * hchoose2aR
        + (E * (2 * (n : ℝ) - 2 * (d : ℝ) - 1)) * hchoose2bR
        - (C * (2 * (n : ℝ) - 2 * (d : ℝ) - 1)) * hchooseN2R
  have hpos : 0 < 2 * ((d : ℝ) + 1) := by positivity
  have htarget :
      A * E * (2 * (d : ℝ) + 1) =
        C * D * (2 * (n : ℝ) - 2 * (d : ℝ) - 1) := by
    have hzero := (mul_eq_zero.mp hfactor).resolve_left (ne_of_gt hpos)
    linarith
  have hsubpowR :
      ((2 * (n - d) - 1 : ℕ) : ℝ) =
        2 * (n : ℝ) - 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub hsubpow]
    norm_num [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ n)]
    ring
  rw [hsubpowR]
  field_simp [hpow, hcd, hcd1, h2d, h2d1]
  dsimp [A, C, D, E] at htarget
  norm_num [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at htarget ⊢
  nlinarith [htarget]

/-- The normalized central binomial coefficient `C(2n, n) / 4^n`, used in ABSS25 Appendix A.1 to
control the correction ratio. -/

def matchingCentralBinomNormalized (n : ℕ) : ℝ :=
  (Nat.centralBinom n : ℝ) / ((4 ^ n : ℕ) : ℝ)

theorem matchingCentralBinomNormalized_succ (n : ℕ) :
    matchingCentralBinomNormalized (n + 1) =
      (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) *
        matchingCentralBinomNormalized n := by
  have hrecNat := Nat.succ_mul_centralBinom_succ n
  have hrec :
      ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        (2 : ℝ) * ((2 * n + 1 : ℕ) : ℝ) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast hrecNat
  have h4n : 0 < ((4 ^ n : ℕ) : ℝ) := by positivity
  have hsucc : ((4 ^ (n + 1) : ℕ) : ℝ) = 4 * ((4 ^ n : ℕ) : ℝ) := by
    norm_num [pow_succ, Nat.cast_mul]
    ring
  unfold matchingCentralBinomNormalized
  rw [hsucc]
  field_simp [h4n]
  nlinarith [hrec]

theorem matchingCentralBinomNormalized_sq_le (n : ℕ) :
    matchingCentralBinomNormalized n ^ 2 ≤
      1 / ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero =>
      norm_num [matchingCentralBinomNormalized, Nat.centralBinom]
  | succ n ih =>
      rw [matchingCentralBinomNormalized_succ]
      have hn : 0 < (n + 1 : ℝ) := by positivity
      have hn2 : 0 < (n + 2 : ℝ) := by positivity
      have hratio :
          (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 *
              (1 / ((n + 1 : ℕ) : ℝ)) ≤
            1 / ((n + 2 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add, Nat.cast_mul]
        field_simp [hn.ne', hn2.ne']
        nlinarith
      calc
        (↑(2 * n + 1) / (2 * ↑(n + 1)) *
            matchingCentralBinomNormalized n) ^ 2 =
            (↑(2 * n + 1) / (2 * ↑(n + 1))) ^ 2 *
              matchingCentralBinomNormalized n ^ 2 := by ring
        _ ≤ (↑(2 * n + 1) / (2 * ↑(n + 1))) ^ 2 *
              (1 / ((n + 1 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ ≤ 1 / ((n + 2 : ℕ) : ℝ) := hratio

theorem matchingCentralBinomNormalized_sq_ge {n : ℕ} (hn : 0 < n) :
    1 / (4 * (n : ℝ)) ≤ matchingCentralBinomNormalized n ^ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num [matchingCentralBinomNormalized, Nat.centralBinom]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [matchingCentralBinomNormalized_succ]
        have hratio :
            1 / (4 * (n + 1 : ℝ)) ≤
              (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 *
                (1 / (4 * (n : ℝ))) := by
          have hnR : 0 < (n : ℝ) := by positivity
          norm_num [Nat.cast_add, Nat.cast_mul]
          field_simp [hnR.ne']
          nlinarith
        have hratio' :
            1 / (4 * ((n + 1 : ℕ) : ℝ)) ≤
              (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 *
                (1 / (4 * (n : ℝ))) := by
          simpa [Nat.cast_add] using hratio
        calc
          1 / (4 * ((n + 1 : ℕ) : ℝ)) ≤
              (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 *
                (1 / (4 * (n : ℝ))) := hratio'
          _ ≤ (((2 * n + 1 : ℕ) : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 *
                matchingCentralBinomNormalized n ^ 2 := by
            exact mul_le_mul_of_nonneg_left (ih hnpos) (sq_nonneg _)
          _ = (↑(2 * n + 1) / (2 * ↑(n + 1)) *
                matchingCentralBinomNormalized n) ^ 2 := by ring

/-- The factorial identity `C(2n, 2d) C(2d, d) C(2(n - d), n - d) = C(2n, n) C(n, d)²` of
ABSS25 Claim 3.7, which expresses the correction ratio through three central binomial
coefficients. -/

theorem matchingChooseCentralFactorialIdentity
    {n d : ℕ} (hd : d ≤ n) :
    ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
        ((Nat.choose (2 * d) d : ℕ) : ℝ) *
        ((Nat.choose (2 * (n - d)) (n - d) : ℕ) : ℝ) =
      ((Nat.choose (2 * n) n : ℕ) : ℝ) *
        ((Nat.choose n d : ℕ) : ℝ)^2 := by
  let A : ℝ := ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
  let B : ℝ := ((Nat.choose (2 * d) d : ℕ) : ℝ)
  let C : ℝ := ((Nat.choose (2 * (n - d)) (n - d) : ℕ) : ℝ)
  let D : ℝ := ((Nat.choose n d : ℕ) : ℝ)
  let E : ℝ := ((Nat.choose (2 * n) n : ℕ) : ℝ)
  change A * B * C = E * D ^ 2
  have centralCast :
      ∀ k : ℕ,
        ((Nat.choose (2 * k) k : ℕ) : ℝ) *
            (Nat.factorial k : ℝ)^2 =
          (Nat.factorial (2 * k) : ℝ) := by
    intro k
    have hnat := Nat.choose_mul_factorial_mul_factorial
      (n := 2 * k) (k := k) (by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hnat
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hnat
    norm_num [Nat.cast_mul] at hcast ⊢
    convert hcast using 1
    ring
  have h2dNat :
      Nat.choose (2 * n) (2 * d) * (2 * d).factorial *
          (2 * n - 2 * d).factorial = (2 * n).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2dsub : 2 * n - 2 * d = 2 * (n - d) := by omega
  rw [h2dsub] at h2dNat
  have hDNat :
      Nat.choose n d * d.factorial * (n - d).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hd
  have h2dR :
      A * (Nat.factorial (2 * d) : ℝ) *
          (Nat.factorial (2 * (n - d)) : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by
    dsimp [A]
    exact_mod_cast h2dNat
  have hDR :
      D * (Nat.factorial d : ℝ) * (Nat.factorial (n - d) : ℝ) =
        (Nat.factorial n : ℝ) := by
    dsimp [D]
    exact_mod_cast hDNat
  have hleft :
      (A * B * C) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) =
        (Nat.factorial (2 * n) : ℝ) := by
    calc
      (A * B * C) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) =
          A * (B * (Nat.factorial d : ℝ)^2) *
            (C * (Nat.factorial (n - d) : ℝ)^2) := by ring
      _ = A * (Nat.factorial (2 * d) : ℝ) *
            (Nat.factorial (2 * (n - d)) : ℝ) := by
            rw [show B * (Nat.factorial d : ℝ)^2 =
              (Nat.factorial (2 * d) : ℝ) by
                dsimp [B]
                exact centralCast d]
            rw [show C * (Nat.factorial (n - d) : ℝ)^2 =
              (Nat.factorial (2 * (n - d)) : ℝ) by
                dsimp [C]
                exact centralCast (n - d)]
      _ = (Nat.factorial (2 * n) : ℝ) := h2dR
  have hright :
      D^2 * ((Nat.factorial d : ℝ)^2 *
          (Nat.factorial (n - d) : ℝ)^2) =
        (Nat.factorial n : ℝ)^2 := by
    calc
      D^2 * ((Nat.factorial d : ℝ)^2 *
          (Nat.factorial (n - d) : ℝ)^2) =
          (D * (Nat.factorial d : ℝ) *
            (Nat.factorial (n - d) : ℝ))^2 := by ring
      _ = (Nat.factorial n : ℝ)^2 := by rw [hDR]
  have hER : E * (Nat.factorial n : ℝ)^2 =
      (Nat.factorial (2 * n) : ℝ) := by
    dsimp [E]
    exact centralCast n
  have hscaled :
      (A * B * C) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) =
        (E * D^2) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) := by
    calc
      (A * B * C) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) =
          (Nat.factorial (2 * n) : ℝ) := hleft
      _ = E * (Nat.factorial n : ℝ)^2 := hER.symm
      _ = E * (D^2 *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2)) := by
            rw [hright]
      _ = (E * D^2) *
          ((Nat.factorial d : ℝ)^2 *
            (Nat.factorial (n - d) : ℝ)^2) := by ring
  have hfactd : (Nat.factorial d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos d).ne'
  have hfacte : (Nat.factorial (n - d) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n - d)).ne'
  exact mul_right_cancel₀
    (mul_ne_zero (pow_ne_zero 2 hfactd) (pow_ne_zero 2 hfacte)) hscaled

theorem matchingCorrectionRatio_eq_normalizedCentralRatio
    {n d : ℕ} (hd : d ≤ n) :
    ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2 =
      matchingCentralBinomNormalized n /
        (matchingCentralBinomNormalized d *
          matchingCentralBinomNormalized (n - d)) := by
  have hchooseD : 0 < ((Nat.choose n d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hd
  have hchoose2D : 0 < ((Nat.choose (2 * d) d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hchoose2E :
      0 < ((Nat.choose (2 * (n - d)) (n - d) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hcentralD : 0 < (Nat.centralBinom d : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos d
  have hcentralE : 0 < (Nat.centralBinom (n - d) : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos (n - d)
  have hpowD : 0 < ((4 ^ d : ℕ) : ℝ) := by positivity
  have hpowE : 0 < ((4 ^ (n - d) : ℕ) : ℝ) := by positivity
  have hpowNat : 4 ^ n = 4 ^ d * 4 ^ (n - d) := by
    rw [← pow_add]
    congr 1
    omega
  have hpowEq :
      ((4 ^ n : ℕ) : ℝ) =
        ((4 ^ d : ℕ) : ℝ) * ((4 ^ (n - d) : ℕ) : ℝ) := by
    exact_mod_cast hpowNat
  unfold matchingCentralBinomNormalized
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose]
  rw [hpowEq]
  field_simp [hchooseD.ne', hchoose2D.ne', hchoose2E.ne',
    hcentralD.ne', hcentralE.ne', hpowD.ne', hpowE.ne']
  nlinarith [matchingChooseCentralFactorialIdentity hd]

theorem matchingCorrectionRatio_sq_le
    {n d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2) ^ 2 ≤
      16 * (d : ℝ) * ((n - d : ℕ) : ℝ) /
        ((n + 1 : ℕ) : ℝ) := by
  have hdle : d ≤ n := hdn.le
  have hdn0 : 0 < n - d := by omega
  have hY : 0 < matchingCentralBinomNormalized d := by
    unfold matchingCentralBinomNormalized
    exact div_pos (by exact_mod_cast Nat.centralBinom_pos d) (by positivity)
  have hZ : 0 < matchingCentralBinomNormalized (n - d) := by
    unfold matchingCentralBinomNormalized
    exact div_pos (by exact_mod_cast Nat.centralBinom_pos (n - d)) (by positivity)
  have hprod :
      (1 / (4 * (d : ℝ))) *
          (1 / (4 * ((n - d : ℕ) : ℝ))) ≤
        matchingCentralBinomNormalized d ^ 2 *
          matchingCentralBinomNormalized (n - d) ^ 2 := by
    exact mul_le_mul
      (matchingCentralBinomNormalized_sq_ge (by omega))
      (matchingCentralBinomNormalized_sq_ge hdn0)
      (by positivity) (sq_nonneg _)
  have hden : 0 <
      matchingCentralBinomNormalized d ^ 2 *
        matchingCentralBinomNormalized (n - d) ^ 2 := by positivity
  have hlower :
      0 < (1 / (4 * (d : ℝ))) *
          (1 / (4 * ((n - d : ℕ) : ℝ))) := by positivity
  have hquot :
      matchingCentralBinomNormalized n ^ 2 /
          (matchingCentralBinomNormalized d ^ 2 *
            matchingCentralBinomNormalized (n - d) ^ 2) ≤
        (1 / ((n + 1 : ℕ) : ℝ)) /
          ((1 / (4 * (d : ℝ))) *
            (1 / (4 * ((n - d : ℕ) : ℝ)))) := by
    exact div_le_div₀ (by positivity)
      (matchingCentralBinomNormalized_sq_le n) hlower hprod
  have hnorm := matchingCorrectionRatio_eq_normalizedCentralRatio hdle
  rw [hnorm]
  calc
    (matchingCentralBinomNormalized n /
        (matchingCentralBinomNormalized d *
          matchingCentralBinomNormalized (n - d))) ^ 2 =
        matchingCentralBinomNormalized n ^ 2 /
          (matchingCentralBinomNormalized d ^ 2 *
            matchingCentralBinomNormalized (n - d) ^ 2) := by ring
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) /
          ((1 / (4 * (d : ℝ))) *
            (1 / (4 * ((n - d : ℕ) : ℝ)))) := hquot
    _ = 16 * (d : ℝ) * ((n - d : ℕ) : ℝ) /
          ((n + 1 : ℕ) : ℝ) := by
      field_simp
      ring

theorem matchingCorrectionRatio_central_lower
    {n d : ℕ} (hn : 24 ≤ n) (hdle : d ≤ n)
    (hcentral : |2 * (d : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2) :
    Real.sqrt (n : ℝ) / 8 ≤
      ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2 := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  let Bd : ℝ := matchingCentralBinomNormalized d
  let Be : ℝ := matchingCentralBinomNormalized (n - d)
  let Bn : ℝ := matchingCentralBinomNormalized n
  have hBd : Bd ^ 2 ≤ 1 / ((d + 1 : ℕ) : ℝ) := by
    exact matchingCentralBinomNormalized_sq_le d
  have hBe : Be ^ 2 ≤ 1 / ((n - d + 1 : ℕ) : ℝ) := by
    simpa [Be] using matchingCentralBinomNormalized_sq_le (n - d)
  have hBn : 1 / (4 * (n : ℝ)) ≤ Bn ^ 2 := by
    exact matchingCentralBinomNormalized_sq_ge hn0
  have hden : 0 < Bd ^ 2 * Be ^ 2 := by
    dsimp [Bd, Be]
    have hBdpos : 0 < matchingCentralBinomNormalized d := by
      unfold matchingCentralBinomNormalized
      exact div_pos (by exact_mod_cast Nat.centralBinom_pos d) (by positivity)
    have hBepos : 0 < matchingCentralBinomNormalized (n - d) := by
      unfold matchingCentralBinomNormalized
      exact div_pos (by exact_mod_cast Nat.centralBinom_pos (n - d)) (by positivity)
    have hBd2 : 0 < matchingCentralBinomNormalized d ^ 2 := by
      simpa [pow_two] using (mul_pos hBdpos hBdpos)
    have hBe2 : 0 < matchingCentralBinomNormalized (n - d) ^ 2 := by
      simpa [pow_two] using (mul_pos hBepos hBepos)
    exact mul_pos hBd2 hBe2
  have hprod : Bd ^ 2 * Be ^ 2 ≤
      (1 / ((d + 1 : ℕ) : ℝ)) *
        (1 / ((n - d + 1 : ℕ) : ℝ)) := by
    exact mul_le_mul hBd hBe (by positivity) (by positivity)
  have hquot :
      (1 / (4 * (n : ℝ))) /
          ((1 / ((d + 1 : ℕ) : ℝ)) *
            (1 / ((n - d + 1 : ℕ) : ℝ))) ≤
        Bn ^ 2 / (Bd ^ 2 * Be ^ 2) := by
    exact div_le_div₀ (sq_nonneg Bn) hBn hden hprod
  have hdlower : (n : ℝ) / 4 ≤ (d : ℝ) := by
    rcases abs_le.mp hcentral with ⟨hlo, hhi⟩
    linarith
  have hdupper : (d : ℝ) ≤ 3 * (n : ℝ) / 4 := by
    rcases abs_le.mp hcentral with ⟨hlo, hhi⟩
    linarith
  have hprod_real :
      (n : ℝ)^2 / 16 ≤
        ((d : ℝ) + 1) * (((n - d : ℕ) : ℝ) + 1) := by
    have hdiff : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub hdle]
    have hmul : 0 ≤ ((d : ℝ) - (n : ℝ) / 4) *
        (3 * (n : ℝ) / 4 - (d : ℝ)) := by
      exact mul_nonneg (by linarith) (by linarith)
    rw [hdiff]
    nlinarith
  have hlower :
      (n : ℝ) / 64 ≤
        (1 / (4 * (n : ℝ))) /
          ((1 / ((d + 1 : ℕ) : ℝ)) *
            (1 / ((n - d + 1 : ℕ) : ℝ))) := by
    have hdncast : ((n - d + 1 : ℕ) : ℝ) =
        (n : ℝ) - (d : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hdle]
      norm_num
    rw [hdncast]
    have heq :
        (1 / (4 * (n : ℝ))) /
            ((1 / ((d + 1 : ℕ) : ℝ)) *
              (1 / ((n : ℝ) - (d : ℝ) + 1))) =
          (((d : ℝ) + 1) * ((n : ℝ) - (d : ℝ) + 1)) /
            (4 * (n : ℝ)) := by
      field_simp [hnR.ne']
      norm_num [Nat.cast_add]
      ring
    rw [heq]
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    have hprod_real' :
        (n : ℝ)^2 / 16 ≤ ((d : ℝ) + 1) * ((n : ℝ) - (d : ℝ) + 1) := by
      simpa [Nat.cast_sub hdle] using hprod_real
    nlinarith [hprod_real']
  have hratio_sq :
      (n : ℝ) / 64 ≤
        (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
          ((Nat.choose n d : ℕ) : ℝ)^2) ^ 2 := by
    rw [matchingCorrectionRatio_eq_normalizedCentralRatio hdle]
    dsimp [Bd, Be, Bn] at hquot ⊢
    calc
      (n : ℝ) / 64 ≤
          (1 / (4 * (n : ℝ))) /
            ((1 / ((d + 1 : ℕ) : ℝ)) *
              (1 / ((n - d + 1 : ℕ) : ℝ))) := hlower
      _ ≤ matchingCentralBinomNormalized n ^ 2 /
          (matchingCentralBinomNormalized d ^ 2 *
            matchingCentralBinomNormalized (n - d) ^ 2) := hquot
      _ = (matchingCentralBinomNormalized n /
          (matchingCentralBinomNormalized d *
            matchingCentralBinomNormalized (n - d))) ^ 2 := by ring
  have hsq :
      (Real.sqrt (n : ℝ) / 8)^2 ≤
        (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
          ((Nat.choose n d : ℕ) : ℝ)^2) ^ 2 := by
    calc
      (Real.sqrt (n : ℝ) / 8)^2 = (n : ℝ) / 64 := by
        rw [div_pow, Real.sq_sqrt hnR.le]
        norm_num
      _ ≤ (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
          ((Nat.choose n d : ℕ) : ℝ)^2) ^ 2 := hratio_sq
  have hratio_pos : 0 <
      ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2 := by
    have hchoose : 0 < Nat.choose n d := Nat.choose_pos hdle
    have hchoose2 : 0 < Nat.choose (2 * n) (2 * d) :=
      Nat.choose_pos (Nat.mul_le_mul_left 2 hdle)
    positivity
  exact (sq_le_sq₀ (by positivity) hratio_pos.le).mp hsq

theorem matchingCorrectionRatio_le_two_mul_sqrt
    {n d : ℕ} (hn : 0 < n) (hdle : d ≤ n) :
    ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2 ≤
      2 * Real.sqrt (n : ℝ) := by
  have hchoose : 0 < Nat.choose n d := Nat.choose_pos hdle
  have hchoose2 : 0 < Nat.choose (2 * n) (2 * d) :=
    Nat.choose_pos (Nat.mul_le_mul_left 2 hdle)
  have hRnonneg :
      0 ≤ ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
        ((Nat.choose n d : ℕ) : ℝ)^2 := by
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hsqrt_sq : (Real.sqrt (n : ℝ))^2 = (n : ℝ) :=
    Real.sq_sqrt (le_of_lt hnR)
  by_cases hd0 : d = 0
  · subst d
    norm_num [Nat.choose_zero_right]
    nlinarith
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    by_cases hdn : d < n
    · have hsq := matchingCorrectionRatio_sq_le hdpos hdn
      have hdle' : d ≤ n := hdn.le
      have hsubR : ((n - d : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) := by
        rw [Nat.cast_sub hdle']
      have hquad :
          4 * (d : ℝ) * ((n - d : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
        rw [hsubR]
        calc
          4 * (d : ℝ) * ((n : ℝ) - (d : ℝ)) =
              (n : ℝ)^2 - ((n : ℝ) - 2 * (d : ℝ))^2 := by ring
          _ ≤ (n : ℝ)^2 := by
            nlinarith [sq_nonneg ((n : ℝ) - 2 * (d : ℝ))]
      have hnquad :
          (n : ℝ)^2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        norm_num [Nat.cast_add]
        nlinarith
      have hcross :
          16 * (d : ℝ) * ((n - d : ℕ) : ℝ) ≤
            4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        nlinarith [hquad, hnquad]
      have hfour :
          16 * (d : ℝ) * ((n - d : ℕ) : ℝ) /
              ((n + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
        exact (div_le_iff₀ (by positivity)).2 hcross
      have hR2 :
          (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
              ((Nat.choose n d : ℕ) : ℝ)^2)^2 ≤ 4 * (n : ℝ) := by
        calc
          (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
              ((Nat.choose n d : ℕ) : ℝ)^2)^2 ≤
              16 * (d : ℝ) * ((n - d : ℕ) : ℝ) /
                ((n + 1 : ℕ) : ℝ) := hsq
          _ ≤ 4 * (n : ℝ) := hfour
      nlinarith
    · have hdeq : d = n := by omega
      subst d
      norm_num [Nat.choose_self]
      nlinarith

theorem matchingBinomialMass_sum_eq_one
    {n : ℕ} :
    ∑ d ∈ Finset.range (n + 1),
      ((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) = 1 := by
  have hpow : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    ∑ d ∈ Finset.range (n + 1),
        ((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) =
        (∑ d ∈ Finset.range (n + 1),
          ((Nat.choose n d : ℕ) : ℝ)) / ((2^n : ℕ) : ℝ) := by
      rw [Finset.sum_div]
    _ = ((∑ d ∈ Finset.range (n + 1), Nat.choose n d : ℕ) : ℝ) /
        ((2^n : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
    _ = ((2^n : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) := by
      rw [Nat.sum_range_choose]
    _ = 1 := by field_simp

theorem matchingBinomialMass_central_ge_half
    {n : ℕ} (hn : 24 ≤ n) :
    (1 : ℝ) / 2 ≤
      ∑ d ∈ Finset.range (n + 1),
        (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
          ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
        else 0) := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have htail := matchingBooleanCube_twoSidedSupportTail_le
    (n := n) (by omega) (t := (n : ℝ) / 2) (by positivity)
  rw [matchingBooleanCube_tail_eq_binomialMass_sum] at htail
  have hnR24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp3 : (4 : ℝ) ≤ Real.exp 3 := by
    have h := Real.add_one_le_exp (3 : ℝ)
    norm_num at h ⊢
    exact h
  have hexpneg3 : Real.exp (-3 : ℝ) ≤ (1 : ℝ) / 4 := by
    rw [Real.exp_neg]
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hexp3)
  have harg :
      -(((n : ℝ) / 2) ^ (2 : ℕ) / (2 * (n : ℝ))) ≤ -(3 : ℝ) := by
    field_simp [hnR.ne']
    nlinarith [hnR24]
  have hexp : Real.exp (-(((n : ℝ) / 2) ^ (2 : ℕ) / (2 * (n : ℝ)))) ≤
      Real.exp (-3 : ℝ) := by
    exact Real.exp_le_exp.mpr harg
  have htail_half :
      (∑ d ∈ Finset.range (n + 1),
        (if (n : ℝ) / 2 < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
        else 0)) ≤ (1 : ℝ) / 2 := by
    exact htail.trans (by nlinarith [hexp, hexpneg3])
  have hpartition :
      (∑ d ∈ Finset.range (n + 1),
          (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
            ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
          else 0)) +
        (∑ d ∈ Finset.range (n + 1),
          (if (n : ℝ) / 2 < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
            ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
          else 0)) =
      ∑ d ∈ Finset.range (n + 1),
        ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hc : |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2
    · rw [ite_eq_left hc, ite_eq_right (not_lt_of_ge hc)]
      ring
    · rw [ite_eq_right hc, ite_eq_left (lt_of_not_ge hc)]
      ring
  have htotal := matchingBinomialMass_sum_eq_one (n := n)
  linarith [hpartition, htail_half, htotal]

theorem matchingEvenParityDegreeLayerWeight_eq_binomialMass_mul_correction
    {n d : ℕ} (hd : d ≤ n) :
    (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
        ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) =
      ((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) *
        (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
          ((Nat.choose n d : ℕ) : ℝ)^2) := by
  have hpow : 0 < ((2^n : ℕ) : ℝ) := by positivity
  have hchoose : 0 < ((Nat.choose n d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hd
  field_simp [hpow, hchoose]

theorem matchingEvenParityCayleyEigenvalue_empty_ge_sqrt_div_sixteen
    {n : ℕ} (hn : 24 ≤ n) :
    Real.sqrt (n : ℝ) / 16 ≤
      matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) := by
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hmass := matchingBinomialMass_central_ge_half hn
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hcentral_lower :
      (Real.sqrt (n : ℝ) / 8) *
          (∑ d ∈ Finset.range (n + 1),
            (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
              ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
            else 0)) ≤
        ∑ d ∈ Finset.range (n + 1),
          (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
          else 0) := by
    calc
      (Real.sqrt (n : ℝ) / 8) *
          (∑ d ∈ Finset.range (n + 1),
            (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
              ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
            else 0)) =
          ∑ d ∈ Finset.range (n + 1),
            (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
              (Real.sqrt (n : ℝ) / 8) *
                (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ))
            else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hc : |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2
        · simp
        · simp
      _ ≤ ∑ d ∈ Finset.range (n + 1),
          (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
          else 0) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdle : d ≤ n := by
          have h := Finset.mem_range.mp hd
          omega
        by_cases hc : |2 * (d : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2
        · have hratio := matchingCorrectionRatio_central_lower
            (n := n) (d := d) hn hdle hc
          have hbinom :
              0 ≤ ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
            positivity
          have hstep :
              (Real.sqrt (n : ℝ) / 8) *
                  (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≤
                (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
                  ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
            calc
              (Real.sqrt (n : ℝ) / 8) *
                  (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
                  (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
                    (Real.sqrt (n : ℝ) / 8) := by ring
              _ ≤ (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) *
                  (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
                    ((Nat.choose n d : ℕ) : ℝ)^2) :=
                mul_le_mul_of_nonneg_left hratio hbinom
              _ = (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
                  ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
                rw [matchingEvenParityDegreeLayerWeight_eq_binomialMass_mul_correction hdle]
          simpa [hc, Nat.cast_mul] using hstep
        · simp [hc, Nat.cast_mul]
  have hcentral_le_full :
      (∑ d ∈ Finset.range (n + 1),
          (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
          else 0)) ≤
        ∑ d ∈ Finset.range (n + 1),
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hnonneg :
        0 ≤ (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
      positivity
    by_cases hc : |2 * (d : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2
    · simp [hc, Nat.cast_mul]
    · simpa [hc, Nat.cast_mul] using hnonneg
  rw [matchingEvenParityCayleyEigenvalue_empty_eq_degree]
  calc
    Real.sqrt (n : ℝ) / 16 =
        (Real.sqrt (n : ℝ) / 8) * ((1 : ℝ) / 2) := by ring
    _ ≤ (Real.sqrt (n : ℝ) / 8) *
        (∑ d ∈ Finset.range (n + 1),
          (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
            ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
          else 0)) := by
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        (if |((2 * d : ℕ) : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 then
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
        else 0) := hcentral_lower
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := hcentral_le_full

theorem matchingEvenParityCayleyEigenvalue_abs_le_empty
    {n : ℕ} (A : Finset (Fin (2 * n))) :
    |matchingEvenParityCayleyEigenvalue A| ≤
      matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) := by
  have havg_abs_le_one : ∀ d : ℕ, d ≤ n →
      |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤ 1 := by
    intro d hd
    have hTnonempty : Nonempty (Slice (2 * n) (2 * d)) :=
      Fintype.card_pos_iff.mp (card_slice_pos (by omega))
    calc
      |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            |(-1 : ℝ) ^ (A ∩ T.1).card|) :=
        @Probability.abs_avg_le_avg_abs _ inferInstance hTnonempty _
      _ = 1 := by
        rw [show (fun T : Slice (2 * n) (2 * d) =>
            |(-1 : ℝ) ^ (A ∩ T.1).card|) =
            (fun _ => (1 : ℝ)) by
          funext T
          simp]
        exact @Probability.avg_const _ inferInstance hTnonempty 1
  have hpoint : ∀ d ∈ Finset.range (n + 1),
      |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
        Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤
      (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
        ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
    intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hmass : 0 ≤
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
      positivity
    rw [abs_mul, abs_mul]
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left (havg_abs_le_one d hdle) hmass)
  calc
    |matchingEvenParityCayleyEigenvalue A| =
        |∑ d ∈ Finset.range (n + 1),
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
            Probability.avg (fun T : Slice (2 * n) (2 * d) =>
              (-1 : ℝ) ^ (A ∩ T.1).card)| := by
      rw [matchingEvenParityCayleyEigenvalue_eq_weighted_slice_avg]
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ T.1).card)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
      exact Finset.sum_le_sum (fun d hd => hpoint d hd)
    _ = matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) := by
      rw [matchingEvenParityCayleyEigenvalue_empty_eq_degree]

theorem matchingEvenParityDegreeLayerTail_le
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∑ d ∈ Finset.range (n + 1),
        (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
        else 0) ≤
      4 * Real.sqrt (n : ℝ) *
        Real.exp (-(t ^ (2 : ℕ) / (2 * (n : ℝ)))) := by
  have htail := matchingBooleanCube_twoSidedSupportTail_le hn ht
  rw [matchingBooleanCube_tail_eq_binomialMass_sum] at htail
  have hsum :
      (∑ d ∈ Finset.range (n + 1),
        (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
        else 0)) ≤
        ∑ d ∈ Finset.range (n + 1),
          (2 * Real.sqrt (n : ℝ)) *
            (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
              ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
            else 0) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hcast :
        |((2 * d : ℕ) : ℝ) - (n : ℝ)| =
          |(2 : ℝ) * (d : ℝ) - (n : ℝ)| := by
      norm_num [Nat.cast_mul]
    by_cases he : t < |((2 * d : ℕ) : ℝ) - (n : ℝ)|
    · rw [hcast] at he ⊢
      rw [ite_eq_left he, ite_eq_left he]
      rw [matchingEvenParityDegreeLayerWeight_eq_binomialMass_mul_correction hdle]
      have hratio := matchingCorrectionRatio_le_two_mul_sqrt hn hdle
      have hmass :
          0 ≤ ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
        positivity
      calc
        ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) *
              (((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) /
                ((Nat.choose n d : ℕ) : ℝ)^2) ≤
            ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) *
              (2 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio hmass
        _ = (2 * Real.sqrt (n : ℝ)) *
              (((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by ring
    · rw [hcast] at he ⊢
      simp [he]
  calc
    (∑ d ∈ Finset.range (n + 1),
        (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
        else 0)) ≤
        ∑ d ∈ Finset.range (n + 1),
          (2 * Real.sqrt (n : ℝ)) *
            (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
              ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
            else 0) := hsum
    _ = (2 * Real.sqrt (n : ℝ)) *
        ∑ d ∈ Finset.range (n + 1),
          (if t < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
            ((Nat.choose n d : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)
          else 0) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * Real.sqrt (n : ℝ)) *
        (2 * Real.exp (-(t ^ (2 : ℕ) / (2 * (n : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 4 * Real.sqrt (n : ℝ) *
        Real.exp (-(t ^ (2 : ℕ) / (2 * (n : ℝ)))) := by ring

theorem matchingEvenParityDegreeLayerTail_paper_le
    {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ Finset.range (n + 1),
        (if Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ)) <
            |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
        else 0) ≤
      4 / (n : ℝ) ^ 2 := by
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hinside : 0 < 50 * (n : ℝ) * Real.log (n : ℝ) := by positivity
  let τ : ℝ := Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ))
  have ht : 0 < τ := by
    dsimp [τ]
    exact Real.sqrt_pos.2 hinside
  have htail := matchingEvenParityDegreeLayerTail_le (n := n) (t := τ) (by omega) ht
  have hsquare :
      (Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ))) ^ (2 : ℕ) =
        50 * (n : ℝ) * Real.log (n : ℝ) :=
    Real.sq_sqrt hinside.le
  have harg :
      τ ^ (2 : ℕ) /
          (2 * (n : ℝ)) =
        25 * Real.log (n : ℝ) := by
    dsimp [τ]
    rw [hsquare]
    field_simp
    ring
  have hpowexp : Real.exp (25 * Real.log (n : ℝ)) = (n : ℝ) ^ 25 := by
    have hcast : (25 : ℝ) = (25 : ℕ) := by norm_num
    rw [hcast, Real.exp_nat_mul, Real.exp_log hnpos]
  have hexp : Real.exp (-(25 * Real.log (n : ℝ))) =
      ((n : ℝ) ^ 25)⁻¹ := by
    rw [Real.exp_neg, hpowexp]
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    have hmul : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) :=
      mul_nonneg (le_of_lt hnpos) (by linarith)
    nlinarith
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ 23 := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) by linarith)
      (show 1 ≤ (23 : ℕ) by norm_num)
    simpa using h
  have hrootpow : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 23 :=
    hsqrt.trans hpow
  have hpow25 : 0 < (n : ℝ) ^ 25 := by positivity
  have hpow2 : 0 < (n : ℝ) ^ 2 := by positivity
  let rhs : ℝ :=
    4 * Real.sqrt (n : ℝ) * Real.exp (-(τ ^ (2 : ℕ) / (2 * (n : ℝ))))
  calc
    _ ≤ rhs := by
      simpa [rhs, τ] using htail
    _ = 4 * Real.sqrt (n : ℝ) * ((n : ℝ) ^ 25)⁻¹ := by
      dsimp [rhs]
      rw [harg, hexp]
    _ = (4 * Real.sqrt (n : ℝ)) / (n : ℝ) ^ 25 := by
      rw [div_eq_mul_inv]
    _ ≤ 4 / (n : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ hpow25 hpow2).2
      calc
        (4 * Real.sqrt (n : ℝ)) * (n : ℝ) ^ 2 ≤
            (4 * (n : ℝ) ^ 23) * (n : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrootpow (by norm_num))
            (by positivity)
        _ = 4 * (n : ℝ) ^ 25 := by ring

/-- Pairs `(B, (a, b))` with `B ∈ Slice N k` and `a ≠ b` both in `B`. -/
abbrev matchingFixedLayerPairSource (N k : ℕ) :=
  {q : Slice N k × (Fin N × Fin N) //
    q.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.1 ∧ q.2.1 ≠ q.2.2}

/-- Pairs `(C, (a, b))` with `C ∈ Slice N (k - 2)` and `a ≠ b` both outside `C`. -/
abbrev matchingFixedLayerPairTarget (N k : ℕ) :=
  {q : Slice N (k - 2) × (Fin N × Fin N) //
    q.2.1 ∈ ((Finset.univ : Finset (Fin N)) \ q.1.1) ∧
    q.2.2 ∈ ((Finset.univ : Finset (Fin N)) \ q.1.1) ∧
    q.2.1 ≠ q.2.2}

noncomputable instance matchingFixedLayerPairSource_fintype (N k : ℕ) :
    Fintype (matchingFixedLayerPairSource N k) := Fintype.ofFinite _

noncomputable instance matchingFixedLayerPairTarget_fintype (N k : ℕ) :
    Fintype (matchingFixedLayerPairTarget N k) := Fintype.ofFinite _

/-- Remove `a` and `b` from `B`: the forward map of `matchingFixedLayerPairPrefixEquiv`. -/
noncomputable def matchingFixedLayerPairPrefixMap
    {N k : ℕ} (hk : 2 ≤ k) (q : matchingFixedLayerPairSource N k) :
    matchingFixedLayerPairTarget N k := by
  let B := q.1.1
  let p := q.1.2
  let Cval := (B.1.erase p.1).erase p.2
  have hp1B : p.1 ∈ B.1 := q.2.1
  have hp2B : p.2 ∈ B.1 := q.2.2.1
  have hp12 : p.1 ≠ p.2 := q.2.2.2
  have hp2erase : p.2 ∈ B.1.erase p.1 := by
    simp [Finset.mem_erase, hp2B, hp12.symm]
  have hCcard : Cval.card = k - 2 := by
    dsimp [Cval]
    rw [Finset.card_erase_of_mem hp2erase,
      Finset.card_erase_of_mem hp1B]
    omega
  let C : Slice N (k - 2) := ⟨Cval, hCcard⟩
  have hp1C : p.1 ∉ Cval := by simp [Cval]
  have hp2C : p.2 ∉ Cval := by simp [Cval]
  have hp1comp : p.1 ∈ ((Finset.univ : Finset (Fin N)) \ Cval) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp1C⟩
  have hp2comp : p.2 ∈ ((Finset.univ : Finset (Fin N)) \ Cval) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp2C⟩
  exact ⟨(C, p), ⟨hp1comp, hp2comp, hp12⟩⟩

/-- Insert `a` and `b` into `C`: the inverse map of `matchingFixedLayerPairPrefixEquiv`. -/
noncomputable def matchingFixedLayerPairPrefixInv
    {N k : ℕ} (hk : 2 ≤ k) (q : matchingFixedLayerPairTarget N k) :
    matchingFixedLayerPairSource N k := by
  let C : Slice N (k - 2) := q.1.1
  let p : Fin N × Fin N := q.1.2
  let Cval : Finset (Fin N) := C.1
  let Bval : Finset (Fin N) := insert p.1 (insert p.2 Cval)
  have hp1C : p.1 ∉ Cval := by
    intro h
    exact (Finset.mem_sdiff.mp q.2.1).2 h
  have hp2C : p.2 ∉ Cval := by
    intro h
    exact (Finset.mem_sdiff.mp q.2.2.1).2 h
  have hp12 : p.1 ≠ p.2 := q.2.2.2
  have hp1inner : p.1 ∉ insert p.2 Cval := by
    simp [hp1C, hp12]
  have hBcard : Bval.card = k := by
    dsimp [Bval]
    rw [Finset.card_insert_of_notMem hp1inner,
      Finset.card_insert_of_notMem hp2C]
    have hCcard : Cval.card = k - 2 := C.property
    omega
  let B : Slice N k := ⟨Bval, hBcard⟩
  have hp1B : p.1 ∈ Bval := by
    dsimp [Bval]
    simp
  have hp2B : p.2 ∈ Bval := by
    dsimp [Bval]
    simp
  exact ⟨(B, p), ⟨hp1B, hp2B, hp12⟩⟩

/-- For `k ≥ 2`, removing an ordered pair of distinct elements is a bijection from
`matchingFixedLayerPairSource N k` to `matchingFixedLayerPairTarget N k`. -/
noncomputable def matchingFixedLayerPairPrefixEquiv
    {N k : ℕ} (hk : 2 ≤ k) :
    matchingFixedLayerPairSource N k ≃ matchingFixedLayerPairTarget N k where
  toFun := matchingFixedLayerPairPrefixMap hk
  invFun := matchingFixedLayerPairPrefixInv hk
  left_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hp2erase :
          q.1.2.2 ∈ q.1.1.1.erase q.1.2.1 := by
        simp [Finset.mem_erase, q.2.2.1, q.2.2.2.symm]
      dsimp [matchingFixedLayerPairPrefixInv,
        matchingFixedLayerPairPrefixMap]
      rw [Finset.insert_erase hp2erase, Finset.insert_erase q.2.1]
    · rfl
  right_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hp1C : q.1.2.1 ∉ q.1.1.1 :=
        (Finset.mem_sdiff.mp q.2.1).2
      have hp2C : q.1.2.2 ∉ q.1.1.1 :=
        (Finset.mem_sdiff.mp q.2.2.1).2
      have hp1inner : q.1.2.1 ∉ insert q.1.2.2 q.1.1.1 := by
        simp [hp1C, q.2.2.2]
      dsimp [matchingFixedLayerPairPrefixMap,
        matchingFixedLayerPairPrefixInv]
      rw [Finset.erase_insert hp1inner, Finset.erase_insert hp2C]
    · rfl

theorem matchingOrderedDistinctPair_card
    {β : Type} [Fintype β] [DecidableEq β] :
    Fintype.card {p : β × β // p.1 ≠ p.2} =
      Fintype.card β * (Fintype.card β - 1) := by
  classical
  have hfilter : ∀ x : β,
      (Finset.univ.filter (fun a : β => x ≠ a)).card =
        Fintype.card β - 1 := by
    intro x
    simpa [eq_comm] using
      (Set.card_ne_eq (α := β) x)
  rw [Fintype.card_subtype]
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_filter]
  simp_rw [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfilter]
  simp

theorem matchingBooleanCube_fixedLayer_source_avg_eq_slice_avg
    {N k : ℕ} (hk : 2 ≤ k) (c : BooleanCube N) :
    Probability.avg (fun q : matchingFixedLayerPairSource N k =>
        ∏ i ∈ q.1.1.1,
          Boolean.CubeFourier.signOf (c i)) =
      Probability.avg (fun B : Slice N k =>
        ∏ i ∈ B.1,
          Boolean.CubeFourier.signOf (c i)) := by
  classical
  let map : matchingFixedLayerPairSource N k → Slice N k :=
    fun q => q.1.1
  let d : ℕ := k * (k - 1)
  have hd : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos (by omega) (by omega)
  have hreg :
      ∀ B : Slice N k,
        Fintype.card {q : matchingFixedLayerPairSource N k // map q = B} = d := by
    intro B
    let pairCarrier :=
      {p : ({i : Fin N // i ∈ B.1} × {i : Fin N // i ∈ B.1}) //
        p.1 ≠ p.2}
    let e :
        {q : matchingFixedLayerPairSource N k // map q = B} ≃ pairCarrier :=
      { toFun := fun q =>
          have hB : q.1.1.1 = B := by simpa [map] using q.2
          have hp1B : q.1.1.2.1 ∈ B.1 := by
            simpa [hB] using q.1.2.1
          have hp2B : q.1.1.2.2 ∈ B.1 := by
            simpa [hB] using q.1.2.2.1
          ⟨(⟨q.1.1.2.1, hp1B⟩, ⟨q.1.1.2.2, hp2B⟩),
            by simpa using q.1.2.2.2⟩
        invFun := fun p =>
          let q₀ : Slice N k × (Fin N × Fin N) :=
            (B, (p.1.1.1, p.1.2.1))
          have hp : q₀.2.1 ≠ q₀.2.2 := by
            intro h
            apply p.2
            apply Subtype.ext
            exact h
          let q₁ : matchingFixedLayerPairSource N k :=
            ⟨q₀, ⟨p.1.1.2, p.1.2.2, hp⟩⟩
          ⟨q₁, by rfl⟩
        left_inv := by
          intro q
          apply Subtype.ext
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            have hB : q.1.1.1 = B := by simpa [map] using q.2
            exact congrArg Subtype.val hB.symm
          · rfl
        right_inv := by
          intro p
          apply Subtype.ext
          apply Prod.ext <;> rfl }
    calc
      Fintype.card {q : matchingFixedLayerPairSource N k // map q = B} =
          Fintype.card pairCarrier := Fintype.card_congr e
      _ = Fintype.card
          {p : {i : Fin N // i ∈ B.1} × {i : Fin N // i ∈ B.1} //
            p.1 ≠ p.2} := by rfl
      _ = Fintype.card {i : Fin N // i ∈ B.1} *
          (Fintype.card {i : Fin N // i ∈ B.1} - 1) :=
        matchingOrderedDistinctPair_card
      _ = d := by
        simp [Fintype.card_coe, d, B.2]
  have hdecomp := avg_eq_avg_fiber_avg_of_fiber_card_const_pos map
    (fun q : matchingFixedLayerPairSource N k =>
      ∏ i ∈ q.1.1.1,
        Boolean.CubeFourier.signOf (c i))
    hd hreg
  calc
    Probability.avg (fun q : matchingFixedLayerPairSource N k =>
        ∏ i ∈ q.1.1.1,
          Boolean.CubeFourier.signOf (c i)) =
        Probability.avg (fun B : Slice N k =>
          Probability.avg (fun q : {q : matchingFixedLayerPairSource N k // map q = B} =>
            ∏ i ∈ q.1.1.1,
              Boolean.CubeFourier.signOf (c i))) := hdecomp
    _ = Probability.avg (fun B : Slice N k =>
          ∏ i ∈ B.1,
            Boolean.CubeFourier.signOf (c i)) := by
      apply Probability.avg_eq_of_const
      intro B
      have hconst :
          (fun q : {q : matchingFixedLayerPairSource N k // map q = B} =>
            ∏ i ∈ q.1.1.1,
              Boolean.CubeFourier.signOf (c i)) =
          (fun _ =>
            ∏ i ∈ B.1,
              Boolean.CubeFourier.signOf (c i)) := by
        funext q
        have hB : q.1.1.1 = B := by simpa [map] using q.2
        simp [hB]
      calc
        Probability.avg (fun q : {q : matchingFixedLayerPairSource N k // map q = B} =>
            ∏ i ∈ q.1.1.1,
              Boolean.CubeFourier.signOf (c i)) =
            Probability.avg (fun _ =>
              ∏ i ∈ B.1,
                Boolean.CubeFourier.signOf (c i)) := by
          rw [hconst]
        _ = ∏ i ∈ B.1,
              Boolean.CubeFourier.signOf (c i) := by
          unfold Probability.avg
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hreg B]
          have hdR : (d : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.ne_of_gt hd)
          field_simp

/-- Ordered pairs of distinct elements of the complement of `C`. -/
abbrev matchingFixedLayerComplementPair (N k : ℕ) (C : Slice N (k - 2)) :=
  {p : ({i : Fin N // i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)} ×
      {i : Fin N // i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)}) //
    p.1 ≠ p.2}

/-- The fiber of `matchingFixedLayerPairTarget N k` over `C` is the set of ordered pairs of distinct
elements of the complement of `C`. -/
noncomputable def matchingFixedLayerTargetFiberEquiv
    {N k : ℕ} (C : Slice N (k - 2)) :
    {q : matchingFixedLayerPairTarget N k // q.1.1 = C} ≃
      matchingFixedLayerComplementPair N k C := by
  let e :
      {q : matchingFixedLayerPairTarget N k // q.1.1 = C} ≃
        matchingFixedLayerComplementPair N k C :=
    { toFun := fun q =>
        have hp1C : q.1.1.2.1 ∈
            ((Finset.univ : Finset (Fin N)) \ C.val) := by
          simpa [q.2] using q.1.2.1
        have hp2C : q.1.1.2.2 ∈
            ((Finset.univ : Finset (Fin N)) \ C.val) := by
          simpa [q.2] using q.1.2.2.1
        ⟨(⟨q.1.1.2.1, hp1C⟩, ⟨q.1.1.2.2, hp2C⟩),
          by simpa using q.1.2.2.2⟩
      invFun := fun p =>
        let q₀ : Slice N (k - 2) × (Fin N × Fin N) :=
          (C, (p.1.1.1, p.1.2.1))
        have hp : q₀.2.1 ≠ q₀.2.2 := by
          intro h
          apply p.2
          apply Subtype.ext
          exact h
        let q₁ : matchingFixedLayerPairTarget N k :=
          ⟨q₀, ⟨p.1.1.2, p.1.2.2, hp⟩⟩
        ⟨q₁, by rfl⟩
      left_inv := by
        intro q
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          exact congrArg Subtype.val q.2.symm
        · rfl
      right_inv := by
        intro p
        apply Subtype.ext
        apply Prod.ext <;> rfl }
  exact e

theorem matchingBooleanCube_fixedLayer_target_avg_eq_prefix_pair_avg
    {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (c : BooleanCube N) :
    Probability.avg (fun q : matchingFixedLayerPairTarget N k =>
        Boolean.CubeFourier.signOf (c q.1.2.1) *
          Boolean.CubeFourier.signOf (c q.1.2.2) *
          ∏ i ∈ q.1.1.1,
            Boolean.CubeFourier.signOf (c i)) =
      Probability.avg (fun C : Slice N (k - 2) =>
        (∏ i ∈ C.val,
          Boolean.CubeFourier.signOf (c i)) *
          Probability.avg (fun p : matchingFixedLayerComplementPair N k C =>
            Boolean.CubeFourier.signOf (c p.1.1.1) *
              Boolean.CubeFourier.signOf (c p.1.2.1))) := by
  classical
  let d : ℕ := (N - (k - 2)) * (N - (k - 2) - 1)
  have hcomp : 2 ≤ N - (k - 2) := by omega
  have hd : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos (by omega) (by omega)
  have hreg :
      ∀ C : Slice N (k - 2),
        Fintype.card {q : matchingFixedLayerPairTarget N k // q.1.1 = C} = d := by
    intro C
    calc
      Fintype.card {q : matchingFixedLayerPairTarget N k // q.1.1 = C} =
          Fintype.card (matchingFixedLayerComplementPair N k C) :=
        Fintype.card_congr (matchingFixedLayerTargetFiberEquiv C)
      _ = Fintype.card
          {p : ({i : Fin N // i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)} ×
            {i : Fin N // i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)}) //
            p.1 ≠ p.2} := by rfl
      _ = Fintype.card {i : Fin N //
          i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)} *
          (Fintype.card {i : Fin N //
            i ∈ ((Finset.univ : Finset (Fin N)) \ C.val)} - 1) :=
        matchingOrderedDistinctPair_card
      _ = d := by
        simp [Fintype.card_coe, d, C.2]
  have hdecomp := avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    (fun q : matchingFixedLayerPairTarget N k => q.1.1)
    (fun q : matchingFixedLayerPairTarget N k =>
      Boolean.CubeFourier.signOf (c q.1.2.1) *
        Boolean.CubeFourier.signOf (c q.1.2.2) *
        ∏ i ∈ q.1.1.1,
          Boolean.CubeFourier.signOf (c i))
    hd hreg
  calc
    Probability.avg (fun q : matchingFixedLayerPairTarget N k =>
        Boolean.CubeFourier.signOf (c q.1.2.1) *
          Boolean.CubeFourier.signOf (c q.1.2.2) *
          ∏ i ∈ q.1.1.1,
            Boolean.CubeFourier.signOf (c i)) =
        Probability.avg (fun C : Slice N (k - 2) =>
          Probability.avg (fun q :
              {q : matchingFixedLayerPairTarget N k // q.1.1 = C} =>
            Boolean.CubeFourier.signOf (c q.1.1.2.1) *
              Boolean.CubeFourier.signOf (c q.1.1.2.2) *
              ∏ i ∈ q.1.1.1,
                Boolean.CubeFourier.signOf (c i))) := hdecomp
    _ = Probability.avg (fun C : Slice N (k - 2) =>
        (∏ i ∈ C.val,
          Boolean.CubeFourier.signOf (c i)) *
          Probability.avg (fun p : matchingFixedLayerComplementPair N k C =>
            Boolean.CubeFourier.signOf (c p.1.1.1) *
              Boolean.CubeFourier.signOf (c p.1.2.1))) := by
      apply Probability.avg_eq_of_const
      intro C
      let e := matchingFixedLayerTargetFiberEquiv C
      let a : ℝ := ∏ i ∈ C.val,
        Boolean.CubeFourier.signOf (c i)
      let f : matchingFixedLayerComplementPair N k C → ℝ := fun p =>
        Boolean.CubeFourier.signOf (c p.1.1.1) *
          Boolean.CubeFourier.signOf (c p.1.2.1)
      have htransport :
          Probability.avg (fun q :
              {q : matchingFixedLayerPairTarget N k // q.1.1 = C} =>
            Boolean.CubeFourier.signOf (c q.1.1.2.1) *
              Boolean.CubeFourier.signOf (c q.1.1.2.2) *
              ∏ i ∈ q.1.1.1,
                Boolean.CubeFourier.signOf (c i)) =
            Probability.avg (fun q => f (e q) * a) := by
        apply Probability.avg_eq_of_const
        intro q
        have hC : q.1.1.1 = C := q.2
        have hprod :
            (∏ i ∈ q.1.1.1,
              Boolean.CubeFourier.signOf (c i)) = a := by
          simp [a, hC]
        change
          Boolean.CubeFourier.signOf (c q.1.1.2.1) *
              Boolean.CubeFourier.signOf (c q.1.1.2.2) *
              ∏ i ∈ q.1.1.1,
                Boolean.CubeFourier.signOf (c i) =
            f (e q) * a
        simp only [f]
        rw [hprod]
        rfl
      calc
        Probability.avg (fun q :
            {q : matchingFixedLayerPairTarget N k // q.1.1 = C} =>
          Boolean.CubeFourier.signOf (c q.1.1.2.1) *
            Boolean.CubeFourier.signOf (c q.1.1.2.2) *
            ∏ i ∈ q.1.1.1,
              Boolean.CubeFourier.signOf (c i)) =
            Probability.avg (fun q => f (e q) * a) := htransport
        _ = Probability.avg (fun q => f (e q)) * a := by
          unfold Probability.avg
          rw [← Finset.sum_mul]
          ring
        _ = Probability.avg f * a := by
          exact congrArg (fun x : ℝ => x * a) (Probability.avg_equiv e f)
        _ = a * Probability.avg f := by ring

/-- The complement of `C` in `Fin N`. -/
abbrev matchingFixedLayerComplementSet (N k : ℕ) (C : Slice N (k - 2)) :=
  (Finset.univ : Finset (Fin N)) \ C.val

theorem matchingBooleanCube_fixedLayer_prefixPair_reindex
    {N k : ℕ} (hk : 2 ≤ k) (c : BooleanCube N) :
    Probability.avg (fun q : matchingFixedLayerPairSource N k =>
        ∏ i ∈ q.1.1.1,
          Boolean.CubeFourier.signOf (c i)) =
      Probability.avg (fun q : matchingFixedLayerPairTarget N k =>
        Boolean.CubeFourier.signOf (c q.1.2.1) *
          Boolean.CubeFourier.signOf (c q.1.2.2) *
          ∏ i ∈ q.1.1.1,
            Boolean.CubeFourier.signOf (c i)) := by
  let e := matchingFixedLayerPairPrefixEquiv (N := N) hk
  have hsum := Fintype.sum_equiv e
    (fun q : matchingFixedLayerPairSource N k =>
      ∏ i ∈ q.1.1.1,
        Boolean.CubeFourier.signOf (c i))
    (fun q : matchingFixedLayerPairTarget N k =>
      Boolean.CubeFourier.signOf (c q.1.2.1) *
        Boolean.CubeFourier.signOf (c q.1.2.2) *
        ∏ i ∈ q.1.1.1,
          Boolean.CubeFourier.signOf (c i))
    (by
      intro q
      have hp1C : q.1.2.1 ∉ (e q).1.1.1 :=
        (Finset.mem_sdiff.mp (e q).2.1).2
      have hp2C : q.1.2.2 ∉ (e q).1.1.1 :=
        (Finset.mem_sdiff.mp (e q).2.2.1).2
      have hp1inner :
          q.1.2.1 ∉ insert q.1.2.2 (e q).1.1.1 := by
        simp [hp1C, q.2.2.2]
      have hBset :
          q.1.1.1 = insert q.1.2.1
            (insert q.1.2.2 (e q).1.1.1) := by
        have h := congrArg
          (fun r : matchingFixedLayerPairSource N k => r.1.1.1)
          ((matchingFixedLayerPairPrefixEquiv (N := N) hk).left_inv q)
        dsimp [matchingFixedLayerPairPrefixEquiv,
          matchingFixedLayerPairPrefixInv,
          matchingFixedLayerPairPrefixMap] at h
        exact h.symm
      have hp : (e q).1.2 = q.1.2 := by rfl
      rw [hBset, Finset.prod_insert hp1inner,
        Finset.prod_insert hp2C, hp]
      ring)
  have hcard := Fintype.card_congr e
  unfold Probability.avg
  rw [hsum, hcard]

theorem matchingBooleanCube_orderedPairCorrelation
    {N : ℕ} (S : Finset (Fin N)) (c : BooleanCube N)
    (hS : 2 ≤ S.card) :
    Probability.avg (fun p :
        {p : ({i : Fin N // i ∈ S} × {i : Fin N // i ∈ S}) //
          p.1 ≠ p.2} =>
      Boolean.CubeFourier.signOf (c p.1.1) *
        Boolean.CubeFourier.signOf (c p.1.2)) =
      (((S.card : ℝ) -
        2 * ((S ∩ matchingParitySupport c).card : ℝ)) ^ 2 -
        (S.card : ℝ)) /
      ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  classical
  let f : {i : Fin N // i ∈ S} → ℝ :=
    fun i => Boolean.CubeFourier.signOf (c i.1)
  have hpair {β : Type} [Fintype β] [DecidableEq β] (g : β → ℝ) :
      (∑ p : {p : β × β // p.1 ≠ p.2},
        g p.1.1 * g p.1.2) =
        (∑ i : β, g i) ^ 2 - ∑ i : β, g i * g i := by
    let q : β × β → ℝ := fun p => g p.1 * g p.2
    have hsub :
        (∑ p : {p : β × β // p.1 ≠ p.2}, q p.1) =
          ∑ p ∈ (Finset.univ : Finset (β × β)),
            if p.1 ≠ p.2 then q p else 0 := by
      calc
        (∑ p : {p : β × β // p.1 ≠ p.2}, q p.1) =
            ∑ p ∈ ((Finset.univ : Finset (β × β)).filter
              (fun p => p.1 ≠ p.2)), q p := by
          exact (Finset.sum_subtype
            (s := (Finset.univ : Finset (β × β)).filter
              (fun p => p.1 ≠ p.2))
            (p := fun p : β × β => p.1 ≠ p.2)
            (fun p => by simp) q).symm
        _ = ∑ p ∈ (Finset.univ : Finset (β × β)),
            if p.1 ≠ p.2 then q p else 0 := by
          rw [Finset.sum_filter]
    have htotal :
        (∑ p : β × β, q p) = (∑ i : β, g i) ^ 2 := by
      dsimp [q]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    have hdiag :
        (∑ p : β × β, if p.1 = p.2 then q p else 0) =
          ∑ i : β, g i * g i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp [q]
      · intro b hb hne
        simp [q, Ne.symm hne]
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    rw [hsub]
    have hpoint : ∀ p : β × β,
        (if p.1 ≠ p.2 then q p else 0) =
          q p - (if p.1 = p.2 then q p else 0) := by
      intro p
      by_cases hp : p.1 = p.2 <;> simp [hp]
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib]
    have hall :
        (∑ p ∈ (Finset.univ : Finset (β × β)), q p) =
          ∑ p : β × β, q p := by simp
    rw [hall, htotal, hdiag]
  have hsign :
      (∑ i : {i : Fin N // i ∈ S}, f i) =
        (S.card : ℝ) - 2 * ((S ∩ matchingParitySupport c).card : ℝ) := by
    change
      (∑ i : {i : Fin N // i ∈ S},
        Boolean.CubeFourier.signOf (c i.1)) =
        (S.card : ℝ) - 2 * ((S ∩ matchingParitySupport c).card : ℝ)
    have hsum :
        (∑ i : {i // i ∈ S},
          Boolean.CubeFourier.signOf (c i.1)) =
          ∑ i ∈ S, Boolean.CubeFourier.signOf (c i) := by
      exact (Finset.sum_subtype S (fun i => by simp)
        (fun i => Boolean.CubeFourier.signOf (c i))).symm
    rw [hsum]
    have hpoint :
        ∀ i : Fin N,
          Boolean.CubeFourier.signOf (c i) =
            1 - 2 * (if c i = true then (1 : ℝ) else 0) := by
      intro i
      cases c i <;> norm_num [Boolean.CubeFourier.signOf]
    have hcount :
        (∑ i ∈ S, (if c i = true then (1 : ℝ) else 0)) =
          ((S ∩ matchingParitySupport c).card : ℝ) := by
      have hinter :
          S ∩ matchingParitySupport c = S.filter (fun i => c i = true) := by
        ext i
        simp [matchingParitySupport]
      rw [hinter]
      rw [← Finset.sum_filter]
      simp
    calc
      (∑ i ∈ S, Boolean.CubeFourier.signOf (c i)) =
          ∑ i ∈ S, (1 - 2 * (if c i = true then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpoint]
      _ = ∑ i ∈ S, (1 : ℝ) -
          2 * (∑ i ∈ S, (if c i = true then (1 : ℝ) else 0)) := by
        rw [Finset.sum_sub_distrib]
        rw [← Finset.mul_sum]
      _ = (S.card : ℝ) - 2 * ((S ∩ matchingParitySupport c).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcount]
        ring
  have hdiag_sign :
      (∑ i : {i : Fin N // i ∈ S}, f i * f i) = (S.card : ℝ) := by
    change
      (∑ i : {i : Fin N // i ∈ S},
        Boolean.CubeFourier.signOf (c i.1) *
          Boolean.CubeFourier.signOf (c i.1)) = (S.card : ℝ)
    simp_rw [Boolean.CubeFourier.signOf_sq]
    simp
  have hpair_f := hpair (β := {i : Fin N // i ∈ S}) f
  have hnum_f :
      (∑ p : {p : ({i : Fin N // i ∈ S} × {i : Fin N // i ∈ S}) //
          p.1 ≠ p.2}, f p.1.1 * f p.1.2) =
        (((S.card : ℝ) -
          2 * ((S ∩ matchingParitySupport c).card : ℝ)) ^ 2 -
          (S.card : ℝ)) := by
    rw [hpair_f, hsign, hdiag_sign]
  have hnum :
      (∑ p : {p : ({i : Fin N // i ∈ S} × {i : Fin N // i ∈ S}) //
          p.1 ≠ p.2},
        Boolean.CubeFourier.signOf (c p.1.1) *
          Boolean.CubeFourier.signOf (c p.1.2)) =
        (((S.card : ℝ) -
          2 * ((S ∩ matchingParitySupport c).card : ℝ)) ^ 2 -
          (S.card : ℝ)) := by
    exact hnum_f
  have hfilter : ∀ x : {i : Fin N // i ∈ S},
      (Finset.univ.filter
        (fun a : {i : Fin N // i ∈ S} => x ≠ a)).card =
        Fintype.card {i : Fin N // i ∈ S} - 1 := by
    intro x
    rw [← Fintype.card_subtype]
    simp
  have hcard :
      Fintype.card
          {p : ({i : Fin N // i ∈ S} × {i : Fin N // i ∈ S}) //
            p.1 ≠ p.2} = S.card * (S.card - 1) := by
    rw [Fintype.card_subtype]
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_filter]
    simp_rw [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hfilter]
    simp [Fintype.card_coe]
  change Probability.avg (fun p :
      {p : ({i : Fin N // i ∈ S} × {i : Fin N // i ∈ S}) //
        p.1 ≠ p.2} =>
      Boolean.CubeFourier.signOf (c p.1.1) *
        Boolean.CubeFourier.signOf (c p.1.2)) = _
  unfold Probability.avg
  rw [hnum, hcard, Nat.cast_mul]
  have hS1 : 1 ≤ S.card := by omega
  rw [Nat.cast_sub hS1]
  norm_num

/-- Two finite sets of the same cardinality are related by a permutation of the ambient type.
This transitivity is the input to the role-symmetry argument below. -/

theorem matchingFinset_perm_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) (hcard : s.card = t.card) :
    ∃ σ : Equiv.Perm α, s.image σ = t := by
  classical
  let p : α → Prop := fun x => x ∈ s
  let q : α → Prop := fun x => x ∈ t
  have hcard' : Fintype.card { x // p x } = Fintype.card { x // q x } := by
    have hs : Fintype.card { x // p x } = s.card := by
      change Fintype.card (↥s) = s.card
      exact Fintype.card_coe s
    have ht : Fintype.card { x // q x } = t.card := by
      change Fintype.card (↥t) = t.card
      exact Fintype.card_coe t
    simpa [hs, ht] using hcard
  let e₁ : { x // p x } ≃ { x // q x } := Fintype.equivOfCardEq hcard'
  have hcardc : Fintype.card { x // ¬p x } = Fintype.card { x // ¬q x } := by
    simpa using (Fintype.card_compl_eq_card_compl p q hcard')
  let e₀ : { x // ¬p x } ≃ { x // ¬q x } := Fintype.equivOfCardEq hcardc
  let σ : Equiv.Perm α :=
    ((Equiv.sumCompl p).symm.trans (Equiv.sumCongr e₁ e₀)).trans
      (Equiv.sumCompl q)
  refine ⟨σ, ?_⟩
  have hsubset : s.image σ ⊆ t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hx' : p x := hx
    have : q (σ x) := by
      dsimp [σ]
      simp [p, q, Equiv.sumCompl_symm_apply_of_pos hx',
        Equiv.sumCompl_apply_inl]
    exact this
  have hsuperset : t ⊆ s.image σ := by
    intro y hy
    refine Finset.mem_image.mpr ?_
    refine ⟨σ⁻¹ y, ?_, by simp⟩
    have hy' : q y := hy
    have : p (σ⁻¹ y) := by
      dsimp [σ]
      simp [p, q, Equiv.sumCompl_symm_apply_of_pos hy',
        Equiv.sumCompl_apply_inl]
    exact this
  exact Finset.Subset.antisymm hsubset hsuperset

theorem matchingFinset_card_inter_perm
    {N : ℕ} (A S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    (A ∩ S.image σ.symm).card = (A.image σ ∩ S).card := by
  have himage :
      (A ∩ S.image σ.symm).image σ = (A.image σ) ∩ S := by
    classical
    ext x
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨y, ⟨hyA, hyS⟩, rfl⟩
      exact ⟨⟨y, hyA, rfl⟩, by
        rcases hyS with ⟨z, hzS, hz⟩
        rw [← hz]
        simp [hzS]⟩
    · rintro ⟨⟨y, hyA, hyx⟩, hxS⟩
      refine ⟨y, ⟨hyA, ?_⟩, hyx⟩
      refine ⟨x, hxS, ?_⟩
      rw [← hyx]
      simp
  have hcard := congrArg Finset.card himage
  simpa only [Finset.card_image_of_injective _ σ.injective] using hcard

theorem matchingEvenParityLayer_role_swap_avg
    {n d : ℕ} (A : Finset (Fin (2 * n))) (T : Slice (2 * n) (2 * d))
    (hA : A.card ≤ 2 * n) :
    Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
        (-1 : ℝ) ^ (A ∩ Y.1).card) =
      Probability.avg (fun B : Slice (2 * n) A.card =>
        matchingEvenParityCharacter B.1
          ⟨matchingCubePoint T.1, by
            rw [matchingCubePoint_support_eq, T.2]
            exact even_two_mul d⟩) := by
  classical
  let cT : matchingEvenParityCube n :=
    ⟨matchingCubePoint T.1, by
      rw [matchingCubePoint_support_eq, T.2]
      exact even_two_mul d⟩
  have hTle : 2 * d ≤ 2 * n := by
    have h := Finset.card_le_card (Finset.subset_univ T.1)
    rw [T.2] at h
    simpa using h
  have hApos : 0 < Fintype.card (Slice (2 * n) A.card) :=
    card_slice_pos hA
  have hTpos : 0 < Fintype.card (Slice (2 * n) (2 * d)) :=
    card_slice_pos hTle
  let A₀ : Slice (2 * n) A.card :=
    Classical.choice (Fintype.card_pos_iff.mp hApos)
  let T₀ : Slice (2 * n) (2 * d) :=
    Classical.choice (Fintype.card_pos_iff.mp hTpos)
  have hAnonempty : Nonempty (Slice (2 * n) A.card) := ⟨A₀⟩
  have hTnonempty : Nonempty (Slice (2 * n) (2 * d)) := ⟨T₀⟩
  let F : Slice (2 * n) A.card → Slice (2 * n) (2 * d) → ℝ :=
    fun B Y => (-1 : ℝ) ^ (B.1 ∩ Y.1).card
  have hfinset_avg : ∀ (r : ℕ) (p q : Finset (Fin (2 * n))),
      p.card = q.card →
      Probability.avg (fun S : Slice (2 * n) r =>
          (-1 : ℝ) ^ (p ∩ S.1).card) =
        Probability.avg (fun S : Slice (2 * n) r =>
          (-1 : ℝ) ^ (q ∩ S.1).card) := by
    intro r p q hpq
    rcases matchingFinset_perm_of_card_eq p q hpq with ⟨σ, hσ⟩
    let e : Slice (2 * n) r ≃ Slice (2 * n) r :=
      { toFun := _root_.Slice.permOnSlice σ.symm
        invFun := _root_.Slice.permOnSlice σ
        left_inv := by
          intro S
          exact _root_.Slice.permOnSlice_inv' σ S
        right_inv := by
          intro S
          exact _root_.Slice.permOnSlice_inv σ S }
    have hpoint :
        ∀ S : Slice (2 * n) r,
          (-1 : ℝ) ^ (p ∩ (_root_.Slice.permOnSlice σ.symm S).1).card =
            (-1 : ℝ) ^ (q ∩ S.1).card := by
      intro S
      have hcard :
          (p ∩ (_root_.Slice.permOnSlice σ.symm S).1).card =
            (q ∩ S.1).card := by
        rw [← hσ]
        simpa [_root_.Slice.permOnSlice] using
          matchingFinset_card_inter_perm p S.1 σ
      rw [hcard]
    calc
      Probability.avg (fun S : Slice (2 * n) r =>
          (-1 : ℝ) ^ (p ∩ S.1).card) =
          Probability.avg (fun S : Slice (2 * n) r =>
            (-1 : ℝ) ^ (p ∩ (e S).1).card) :=
        (Probability.avg_equiv e
          (fun S : Slice (2 * n) r => (-1 : ℝ) ^ (p ∩ S.1).card)).symm
      _ = Probability.avg (fun S : Slice (2 * n) r =>
          (-1 : ℝ) ^ (q ∩ S.1).card) := by
        apply Probability.avg_eq_of_const
        intro S
        exact hpoint S
  have hrow (B B' : Slice (2 * n) A.card) :
      Probability.avg (fun Y : Slice (2 * n) (2 * d) => F B Y) =
        Probability.avg (fun Y : Slice (2 * n) (2 * d) => F B' Y) := by
    dsimp [F]
    exact hfinset_avg (2 * d) B.1 B'.1 (by simp [B.2, B'.2])
  have hcol (Y Y' : Slice (2 * n) (2 * d)) :
      Probability.avg (fun B : Slice (2 * n) A.card => F B Y) =
        Probability.avg (fun B : Slice (2 * n) A.card => F B Y') := by
    dsimp [F]
    calc
      Probability.avg (fun B : Slice (2 * n) A.card =>
          (-1 : ℝ) ^ (B.1 ∩ Y.1).card) =
          Probability.avg (fun B : Slice (2 * n) A.card =>
            (-1 : ℝ) ^ (Y.1 ∩ B.1).card) := by
        apply Probability.avg_eq_of_const
        intro B
        rw [Finset.inter_comm]
      _ = Probability.avg (fun B : Slice (2 * n) A.card =>
          (-1 : ℝ) ^ (Y'.1 ∩ B.1).card) :=
        hfinset_avg A.card Y.1 Y'.1 (by simp [Y.2, Y'.2])
      _ = Probability.avg (fun B : Slice (2 * n) A.card =>
          (-1 : ℝ) ^ (B.1 ∩ Y'.1).card) := by
        apply Probability.avg_eq_of_const
        intro B
        rw [Finset.inter_comm]
  have hleft :
      Probability.avg (fun Y : Slice (2 * n) (2 * d) => F A₀ Y) =
        Probability.avg (fun B : Slice (2 * n) A.card =>
          Probability.avg (fun Y : Slice (2 * n) (2 * d) => F B Y)) := by
    symm
    calc
      Probability.avg (fun B : Slice (2 * n) A.card =>
          Probability.avg (fun Y : Slice (2 * n) (2 * d) => F B Y)) =
          Probability.avg (fun B : Slice (2 * n) A.card =>
            Probability.avg (fun Y : Slice (2 * n) (2 * d) => F A₀ Y)) := by
        apply Probability.avg_eq_of_const
        intro B
        exact hrow B A₀
      _ = Probability.avg (fun Y : Slice (2 * n) (2 * d) => F A₀ Y) :=
        @Probability.avg_const _ inferInstance hAnonempty _
  have hswap :
      Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ Y.1).card) =
        Probability.avg (fun B : Slice (2 * n) A.card =>
          (-1 : ℝ) ^ (B.1 ∩ T.1).card) := by
    calc
      Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ Y.1).card) =
          Probability.avg (fun Y : Slice (2 * n) (2 * d) => F A₀ Y) := by
        dsimp [F]
        exact hfinset_avg (2 * d) A A₀.1 (by simp [A₀.2])
      _ = Probability.avg (fun B : Slice (2 * n) A.card =>
          Probability.avg (fun Y : Slice (2 * n) (2 * d) => F B Y)) := hleft
      _ = Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          Probability.avg (fun B : Slice (2 * n) A.card => F B Y)) :=
        Probability.avg_avg_comm F
      _ = Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          Probability.avg (fun B : Slice (2 * n) A.card => F B T)) := by
        apply Probability.avg_eq_of_const
        intro Y
        exact hcol Y T
      _ = Probability.avg (fun B : Slice (2 * n) A.card => F B T) :=
        @Probability.avg_const _ inferInstance hTnonempty _
  calc
    Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
        (-1 : ℝ) ^ (A ∩ Y.1).card) =
        Probability.avg (fun B : Slice (2 * n) A.card =>
          (-1 : ℝ) ^ (B.1 ∩ T.1).card) := hswap
    _ = Probability.avg (fun B : Slice (2 * n) A.card =>
        matchingEvenParityCharacter B.1 cT) := by
      apply Probability.avg_eq_of_const
      intro B
      rw [matchingEvenParityCharacter_eq_neg_one_pow_intersection]
      simp [cT, matchingCubePoint_support_eq]
theorem matchingBooleanCube_fixedLayer_prefixPair_correlation
    {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N) (c : BooleanCube N) :
    Probability.avg (fun q : matchingFixedLayerPairTarget N k =>
        Boolean.CubeFourier.signOf (c q.1.2.1) *
          Boolean.CubeFourier.signOf (c q.1.2.2) *
          ∏ i ∈ q.1.1.1,
            Boolean.CubeFourier.signOf (c i)) =
      Probability.avg (fun C : Slice N (k - 2) =>
        (∏ i ∈ C.val,
          Boolean.CubeFourier.signOf (c i)) *
          (((((matchingFixedLayerComplementSet N k C).card : ℝ) -
              2 * (((matchingFixedLayerComplementSet N k C ∩
                matchingParitySupport c).card : ℝ))) ^ 2 -
            ((matchingFixedLayerComplementSet N k C).card : ℝ)) /
            (((matchingFixedLayerComplementSet N k C).card : ℝ) *
              (((matchingFixedLayerComplementSet N k C).card : ℝ) - 1)))) := by
  rw [matchingBooleanCube_fixedLayer_target_avg_eq_prefix_pair_avg hk hkN c]
  apply Probability.avg_eq_of_const
  intro C
  have hS : 2 ≤ (matchingFixedLayerComplementSet N k C).card := by
    simp [matchingFixedLayerComplementSet, Finset.card_sdiff, C.2]
    omega
  rw [matchingBooleanCube_orderedPairCorrelation
    (S := matchingFixedLayerComplementSet N k C) c hS]

theorem matchingEvenParityLayer_prefixPair_avg
    {n d k : ℕ} (A : Finset (Fin (2 * n)))
    (T : Slice (2 * n) (2 * d)) (hA : A.card ≤ 2 * n)
    (hk : 2 ≤ k) (hkN : k ≤ 2 * n) (hAk : A.card = k) :
    Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
        (-1 : ℝ) ^ (A ∩ Y.1).card) =
      Probability.avg (fun C : Slice (2 * n) (k - 2) =>
        (∏ i ∈ C.1,
          Boolean.CubeFourier.signOf
            ((matchingCubePoint T.1) i)) *
          (((((matchingFixedLayerComplementSet (2 * n) k C).card : ℝ) -
              2 * (((matchingFixedLayerComplementSet (2 * n) k C ∩
                matchingParitySupport
                  (⟨matchingCubePoint T.1, by
                    rw [matchingCubePoint_support_eq, T.2]
                    exact even_two_mul d⟩ : matchingEvenParityCube n)).card : ℝ))) ^ 2 -
            ((matchingFixedLayerComplementSet (2 * n) k C).card : ℝ)) /
            (((matchingFixedLayerComplementSet (2 * n) k C).card : ℝ) *
              (((matchingFixedLayerComplementSet (2 * n) k C).card : ℝ) - 1)))) := by
  let cT : matchingEvenParityCube n :=
    ⟨matchingCubePoint T.1, by
      rw [matchingCubePoint_support_eq, T.2]
      exact even_two_mul d⟩
  rw [matchingEvenParityLayer_role_swap_avg A T hA]
  have hchar : ∀ B : Slice (2 * n) A.card,
      matchingEvenParityCharacter B.1 cT =
        ∏ i ∈ B.1, Boolean.CubeFourier.signOf (cT.1 i) := by
    intro B
    simp [matchingEvenParityCharacter, Boolean.CubeFourier.chiB_apply]
  have hswap :
      Probability.avg (fun B : Slice (2 * n) A.card =>
        matchingEvenParityCharacter B.1 cT) =
      Probability.avg (fun B : Slice (2 * n) A.card =>
        ∏ i ∈ B.1, Boolean.CubeFourier.signOf (cT.1 i)) := by
    apply Probability.avg_eq_of_const
    intro B
    exact hchar B
  rw [hswap]
  rw [hAk]
  rw [← matchingBooleanCube_fixedLayer_source_avg_eq_slice_avg hk cT.1]
  rw [matchingBooleanCube_fixedLayer_prefixPair_reindex hk cT.1]
  rw [matchingBooleanCube_fixedLayer_prefixPair_correlation hk hkN cT.1]

theorem matchingEvenParityFixedLayer_pairFactor_abs_le_one
    {N k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ N)
    (c : _root_.Slice.LowDegreeTest.BooleanCube N) (C : Slice N (k - 2)) :
    |(((matchingFixedLayerComplementSet N k C).card : ℝ) -
        2 * ((matchingFixedLayerComplementSet N k C ∩
          matchingParitySupport c).card : ℝ)) ^ 2 -
      ((matchingFixedLayerComplementSet N k C).card : ℝ)| /
      (((matchingFixedLayerComplementSet N k C).card : ℝ) *
        (((matchingFixedLayerComplementSet N k C).card : ℝ) - 1)) ≤ 1 := by
  let S := matchingFixedLayerComplementSet N k C
  let q := (S ∩ matchingParitySupport c).card
  have hS : 2 ≤ S.card := by
    simp [S, matchingFixedLayerComplementSet, Finset.card_sdiff, C.2]
    omega
  have hS0 : 0 < (S.card : ℝ) := by positivity
  have hS2real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
  have hS1 : 0 < (S.card : ℝ) - 1 := by linarith
  have hq0 : 0 ≤ (q : ℝ) := by positivity
  have hqS : q ≤ S.card := by
    dsimp [q]
    exact Finset.card_le_card Finset.inter_subset_left
  have hqSreal : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hqS
  have hxabs : |(S.card : ℝ) - 2 * (q : ℝ)| ≤ (S.card : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  have hsq : ((S.card : ℝ) - 2 * (q : ℝ)) ^ 2 ≤
      (S.card : ℝ) ^ 2 := by
    have hsabs : |(S.card : ℝ) - 2 * (q : ℝ)| ≤ |(S.card : ℝ)| := by
      simpa [abs_of_nonneg hS0.le] using hxabs
    exact (sq_le_sq).2 hsabs
  have hden : 0 < (S.card : ℝ) * ((S.card : ℝ) - 1) := mul_pos hS0 hS1
  have hden_ge_s : (S.card : ℝ) ≤
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have haux : 1 ≤ (S.card : ℝ) - 1 := by linarith
    have hprod := mul_le_mul_of_nonneg_left haux hS0.le
    simpa using hprod
  have hnum : |((S.card : ℝ) - 2 * (q : ℝ)) ^ 2 - (S.card : ℝ)| ≤
      (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rw [abs_le]
    constructor <;>
      nlinarith [hsq, sq_nonneg ((S.card : ℝ) - 2 * (q : ℝ)), hden_ge_s]
  dsimp [S, q] at *
  apply (div_le_iff₀ hden).2
  simpa only [one_mul] using hnum

theorem matchingEvenParityFixedLayer_goodPairFactor_bound
    {n s t z δ : ℝ} (hn : 2 ≤ n) (hs : n + 2 ≤ s)
    (hcentral : |δ| ≤ Real.sqrt (50 * n * Real.log n))
    (hgood : |z| ≤ Real.sqrt (2000 * n * Real.log n))
    (hrel : s - 2 * t = -(z + 2 * δ)) :
    |((s - 2 * t) ^ 2 - s) / (s * (s - 1))| ≤
      10000 * Real.log n / n := by
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log n := by
    have hn2 : (2 : ℝ) ≤ n := hn
    have hlog2 : Real.log (2 : ℝ) ≤ Real.log n := by
      by_cases h : (2 : ℝ) = n
      · simp [h]
      · have hlt : (2 : ℝ) < n := lt_of_le_of_ne hn2 h
        have htwo : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
        have hnmem : n ∈ Set.Ioi (0 : ℝ) := hn0
        exact (Real.strictMonoOn_log htwo hnmem hlt).le
    have hbase : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hxabs : |s - 2 * t| ≤
      Real.sqrt (2000 * n * Real.log n) +
        2 * Real.sqrt (50 * n * Real.log n) := by
    calc
      |s - 2 * t| = |z + 2 * δ| := by rw [hrel, abs_neg]
      _ ≤ |z| + |2 * δ| := abs_add_le _ _
      _ = |z| + 2 * |δ| := by simp [abs_mul]
      _ ≤ Real.sqrt (2000 * n * Real.log n) +
          2 * Real.sqrt (50 * n * Real.log n) := by
        gcongr
  have hspos : 0 < s := by linarith
  have hs1pos : 0 < s - 1 := by linarith
  have hsq : (s - 2 * t) ^ 2 ≤ 5000 * n * Real.log n := by
    have hA : 0 ≤ 2000 * n * Real.log n := by positivity
    have hB : 0 ≤ 50 * n * Real.log n := by positivity
    have hAroot := Real.sq_sqrt hA
    have hBroot := Real.sq_sqrt hB
    have hrootA : 0 ≤ Real.sqrt (2000 * n * Real.log n) := Real.sqrt_nonneg _
    have hrootB : 0 ≤ Real.sqrt (50 * n * Real.log n) := Real.sqrt_nonneg _
    have hsumbound : 0 ≤ Real.sqrt (2000 * n * Real.log n) +
        2 * Real.sqrt (50 * n * Real.log n) := by positivity
    have hsqabs : |s - 2 * t| ^ 2 ≤
        (Real.sqrt (2000 * n * Real.log n) +
          2 * Real.sqrt (50 * n * Real.log n)) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) hsumbound).2 hxabs
    have hsq' : (s - 2 * t) ^ 2 ≤
        (Real.sqrt (2000 * n * Real.log n) +
          2 * Real.sqrt (50 * n * Real.log n)) ^ 2 := by
      simpa only [sq_abs] using hsqabs
    nlinarith [hsq', sq_nonneg (Real.sqrt (2000 * n * Real.log n) -
      2 * Real.sqrt (50 * n * Real.log n))]
  have hnum : |(s - 2 * t) ^ 2 - s| ≤ 5000 * n * Real.log n + s := by
    calc
      |(s - 2 * t) ^ 2 - s| ≤ |(s - 2 * t) ^ 2| + |s| := abs_sub _ _
      _ = (s - 2 * t) ^ 2 + s := by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by linarith)]
      _ ≤ 5000 * n * Real.log n + s := by linarith
  have hden : 0 < s * (s - 1) := mul_pos hspos hs1pos
  have hns : n ^ 2 ≤ n * s := by
    have := mul_le_mul_of_nonneg_left (show n ≤ s by linarith) (le_of_lt hn0)
    nlinarith
  have hss : n * s ≤ s * (s - 1) := by
    have haux : 0 ≤ s * (s - 1 - n) :=
      mul_nonneg (le_of_lt hspos) (by linarith)
    nlinarith
  have hfirst0 :=
    mul_le_mul_of_nonneg_right hns (show (0 : ℝ) ≤ 5000 by norm_num)
  have hfirst := mul_le_mul_of_nonneg_right hfirst0 (le_of_lt hlog)
  have hsecond : n * s ≤ 5000 * Real.log n * n * s := by
    have hprod : 0 ≤ n * s := mul_nonneg (le_of_lt hn0) (le_of_lt hspos)
    nlinarith
  have hthird : 10000 * Real.log n * (n * s) ≤
      10000 * Real.log n * (s * (s - 1)) := by
    exact mul_le_mul_of_nonneg_left hss (by positivity)
  have hbig : (5000 * n * Real.log n + s) * n ≤
      10000 * Real.log n * (s * (s - 1)) := by
    nlinarith
  rw [abs_div, abs_of_pos hden]
  calc
    |(s - 2 * t) ^ 2 - s| / (s * (s - 1)) ≤
        (5000 * n * Real.log n + s) / (s * (s - 1)) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ ≤ 10000 * Real.log n / n := by
      rw [div_le_div_iff₀ hden hn0]
      exact hbig

/-- For a fixed `T` of size `t` and a uniform `C` of size `r`, the probability that
`|r - 2 |C ∩ T|| > a` is the hypergeometric tail
`Σ_j [|r - 2j| > a] C(t, j) C(N - t, r - j) / C(N, r)`. -/

theorem matchingFixedLayer_badPrefix_mass_eq_hypergeometric
    {N r t : ℕ} (T : Slice N t) (a : ℝ) :
    Probability.avg (fun C : Slice N r =>
      if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a then
        (1 : ℝ) else 0) =
      (∑ j : Fin (min r t + 1),
        if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then
          ((Nat.choose t j.1 * Nat.choose (N - t) (r - j.1) : ℕ) : ℝ)
        else 0) / ((Nat.choose N r : ℕ) : ℝ) := by
  classical
  let q := min r t
  let g : Slice N r → Fin (q + 1) := fun C =>
    ⟨(C.1 ∩ T.1).card, by
      have hC : (C.1 ∩ T.1).card ≤ C.1.card :=
        Finset.card_le_card Finset.inter_subset_left
      have hT : (C.1 ∩ T.1).card ≤ T.1.card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [C.2] at hC
      rw [T.2] at hT
      dsimp [q]
      omega⟩
  have hcard :
      ((Finset.univ : Finset (Slice N r)).filter
        (fun C => |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a)).card =
      ∑ j : Fin (q + 1),
        if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then
          Nat.choose t j.1 * Nat.choose (N - t) (r - j.1)
        else 0 := by
    rw [Finset.card_filter]
    change (∑ C : Slice N r, if
        |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a then
        (1 : ℕ) else 0) = _
    rw [← Finset.sum_fiberwise
      (s := (Finset.univ : Finset (Slice N r)))
      (g := g)
      (f := fun C => if
        |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a then
          (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjr : j.1 ≤ r := by
      have := j.2
      dsimp [g, q] at this
      omega
    have hfilter :
        (Finset.univ : Finset (Slice N r)).filter (fun C => g C = j) =
          (Finset.univ : Finset (Slice N r)).filter
            (fun C => (C.1 ∩ T.1).card = j.1) := by
      ext C
      simp [g, Fin.ext_iff]
    rw [hfilter]
    have hconst :
        ∀ C ∈ (Finset.univ : Finset (Slice N r)).filter
            (fun C => (C.1 ∩ T.1).card = j.1),
          (if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a then
            (1 : ℕ) else 0) =
          if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then (1 : ℕ) else 0 := by
      intro C hC
      have hCcard := C.2
      have hinter := (Finset.mem_filter.mp hC).2
      rw [hCcard, hinter]
    calc
      (∑ C ∈ (Finset.univ : Finset (Slice N r)).filter
          (fun C => (C.1 ∩ T.1).card = j.1),
          if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| > a then
            (1 : ℕ) else 0) =
          ∑ C ∈ (Finset.univ : Finset (Slice N r)).filter
            (fun C => (C.1 ∩ T.1).card = j.1),
            if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then (1 : ℕ) else 0 := by
              apply Finset.sum_congr rfl
              intro C hC
              exact hconst C hC
      _ = (if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then (1 : ℕ) else 0) *
          ((Finset.univ : Finset (Slice N r)).filter
            (fun C => (C.1 ∩ T.1).card = j.1)).card := by
              simp [Finset.sum_const, mul_comm]
      _ = (if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then (1 : ℕ) else 0) *
          (Nat.choose t j.1 * Nat.choose (N - t) (r - j.1)) := by
              have hcount :=
                _root_.Slice.card_filter_slice_inter_eq_choose_mul_choose
                  (n := N) (r := r) (t := j.1) T.1 hjr
              rw [hcount]
              rw [T.2]
      _ = if |((r : ℝ) - 2 * (j.1 : ℝ))| > a then
          Nat.choose t j.1 * Nat.choose (N - t) (r - j.1) else 0 := by
              split_ifs <;> simp [*]
  rw [Probability.avg_dite_indicator, hcard, slice_card_eq_choose]
  norm_num [Nat.cast_sum]
  ring

theorem matchingEvenParityFixedLayer_badPrefix_mass
    {n d k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (T : Slice (2 * n) (2 * d))
    (hcentral : |(2 * (d : ℝ) - (n : ℝ))| ≤
      Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ))) :
    Probability.avg (fun C : Slice (2 * n) (k - 2) =>
      if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| >
          Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) then
        (1 : ℝ) else 0) ≤
      1 / (n : ℝ)^2 := by
  by_cases hrzero : k - 2 = 0
  · have hpoint : ∀ C : Slice (2 * n) (k - 2),
        (if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| >
            Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) then
          (1 : ℝ) else 0) = 0 := by
      intro C
      have hC : C.1.card = 0 := by
        simp [hrzero]
      have hI : (C.1 ∩ T.1).card = 0 := by
        have hle : (C.1 ∩ T.1).card ≤ C.1.card :=
          Finset.card_le_card Finset.inter_subset_left
        omega
      have hsqrt : 0 ≤ Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) :=
        Real.sqrt_nonneg _
      rw [hC, hI]
      have hnot : ¬ (0 : ℝ) >
          Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) := by
        linarith
      norm_num only [Nat.cast_zero, mul_zero, sub_self, abs_zero]
      rw [ite_eq_right hnot]
    rw [Probability.avg_eq_of_const hpoint]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2 : 0 ≤ (n : ℝ)^2 := sq_nonneg _
    have hzavg : Probability.avg (fun _ : Slice (2 * n) (k - 2) => (0 : ℝ)) = 0 := by
      simp [Probability.avg]
    rw [hzavg]
    exact div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hn2
  · have hr : 0 < k - 2 := Nat.pos_of_ne_zero hrzero
    have hrN : k - 2 ≤ 2 * n := by omega
    let Q : ℝ := (n : ℝ) * Real.log (n : ℝ)
    let a : ℝ := Real.sqrt (2000 * Q)
    let b : ℝ := Real.sqrt (50 * Q)
    let s : ℝ := (a - b) / 2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hQ : 0 ≤ Q := by
      dsimp [Q]
      positivity
    have hab : b ≤ a := by
      have hroot : 50 * Q ≤ 2000 * Q := by nlinarith
      exact Real.sqrt_le_sqrt hroot
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have hsa : b + 2 * s ≤ a := by
      dsimp [s]
      linarith
    have hshift_formula :
        ((k - 2 : ℕ) : ℝ) -
            2 * (((k - 2 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (T.1.card : ℝ)) =
          ((k - 2 : ℕ) : ℝ) / (n : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) := by
      rw [T.2]
      push_cast
      field_simp [hnpos.ne']
    have hdev : |(n : ℝ) - 2 * (d : ℝ)| ≤ b := by
      have hdev' : |(n : ℝ) - 2 * (d : ℝ)| ≤
          Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ)) := by
        rw [show (n : ℝ) - 2 * (d : ℝ) =
            -(2 * (d : ℝ) - (n : ℝ)) by ring, abs_neg]
        exact hcentral
      change |(n : ℝ) - 2 * (d : ℝ)| ≤ Real.sqrt (50 * Q)
      rw [show 50 * Q = 50 * (n : ℝ) * Real.log (n : ℝ) by
        dsimp [Q]
        ring]
      exact hdev'
    have hratio_nonneg : 0 ≤ ((k - 2 : ℕ) : ℝ) / (n : ℝ) := by
      positivity
    have hratio_le : ((k - 2 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      apply (div_le_iff₀ hnpos).2
      have hrle : ((k - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show k - 2 ≤ n by omega)
      nlinarith
    have hshift :
        |((k - 2 : ℕ) : ℝ) -
            2 * (((k - 2 : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ) * (T.1.card : ℝ))| ≤ b := by
      rw [hshift_formula, abs_mul]
      have hratio_abs :
          |((k - 2 : ℕ) : ℝ) / (n : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg hratio_nonneg]
        exact hratio_le
      calc
        |((k - 2 : ℕ) : ℝ) / (n : ℝ)| *
            |(n : ℝ) - 2 * (d : ℝ)| ≤
            1 * |(n : ℝ) - 2 * (d : ℝ)| :=
          mul_le_mul_of_nonneg_right hratio_abs (abs_nonneg _)
        _ ≤ 1 * b := mul_le_mul_of_nonneg_left hdev (by norm_num)
        _ = b := by ring
    have htail := matchingUniformSlice_twoSidedTail hr hrN T.1 a b s hshift hs hsa
    have hu : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
    have ha : 40 * Real.sqrt Q ≤ a := by
      have ha2 : (Real.sqrt (2000 * Q)) ^ 2 = 2000 * Q :=
        Real.sq_sqrt (by nlinarith : 0 ≤ 2000 * Q)
      have hu2 : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
      have hva : 0 ≤ Real.sqrt (2000 * Q) := Real.sqrt_nonneg _
      dsimp [a]
      nlinarith
    have hb : b ≤ 8 * Real.sqrt Q := by
      have hb2 : (Real.sqrt (50 * Q)) ^ 2 = 50 * Q :=
        Real.sq_sqrt (by nlinarith : 0 ≤ 50 * Q)
      have hu2 : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
      have hvb : 0 ≤ Real.sqrt (50 * Q) := Real.sqrt_nonneg _
      dsimp [b]
      nlinarith
    have hs_lower : 16 * Real.sqrt Q ≤ s := by
      dsimp [s]
      linarith
    have hs2 : 256 * Q ≤ s ^ 2 := by
      have hprod : 0 ≤ (s - 16 * Real.sqrt Q) *
          (s + 16 * Real.sqrt Q) := by
        apply mul_nonneg
        · linarith
        · positivity
      have hu2 : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
      nlinarith
    have hexp_le : -s ^ 2 / (8 * ((2 * n : ℕ) : ℝ)) ≤
        -16 * Real.log (n : ℝ) := by
      have hden : 0 < (16 : ℝ) * (n : ℝ) := by positivity
      have heq : 8 * ((2 * n : ℕ) : ℝ) = 16 * (n : ℝ) := by
        norm_num [Nat.cast_mul]
        ring
      rw [heq]
      apply (div_le_iff₀ hden).2
      dsimp [Q] at hs2
      nlinarith
    have hexp16 : Real.exp (-16 * Real.log (n : ℝ)) =
        1 / (n : ℝ)^16 := by
      rw [show -16 * Real.log (n : ℝ) = -(16 * Real.log (n : ℝ)) by ring,
        Real.exp_neg]
      have hpow : Real.exp (16 * Real.log (n : ℝ)) =
          (n : ℝ)^16 := by
        rw [show 16 * Real.log (n : ℝ) = (16 : ℕ) * Real.log (n : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hnpos]
      rw [hpow]
      ring
    have hpow14 : (2 : ℝ) ≤ (n : ℝ)^14 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow' : (2 : ℝ)^14 ≤ (n : ℝ)^14 :=
        pow_le_pow_left₀ (by norm_num) hnR 14
      have htwo : (2 : ℝ) ≤ (2 : ℝ)^14 := by norm_num
      exact htwo.trans hpow'
    have hend : 2 * Real.exp (-s ^ 2 / (8 * ((2 * n : ℕ) : ℝ))) ≤
        1 / (n : ℝ)^2 := by
      calc
        2 * Real.exp (-s ^ 2 / (8 * ((2 * n : ℕ) : ℝ))) ≤
            2 * Real.exp (-16 * Real.log (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left
          exact Real.exp_le_exp.mpr hexp_le
          norm_num
        _ = 2 / (n : ℝ)^16 := by rw [hexp16]; ring
        _ ≤ 1 / (n : ℝ)^2 := by
          field_simp [hnpos.ne']
          nlinarith [hpow14]
    calc
      Probability.avg (fun C : Slice (2 * n) (k - 2) =>
          if |((C.1.card : ℝ) - 2 * ((C.1 ∩ T.1).card : ℝ))| >
              Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) then
            (1 : ℝ) else 0) =
          Probability.avg (fun C : Slice (2 * n) (k - 2) =>
            if |(((k - 2 : ℕ) : ℝ) -
                2 * ((C.1 ∩ T.1).card : ℝ))| > a then
              (1 : ℝ) else 0) := by
        apply Probability.avg_eq_of_const
        intro C
        have hC : (C.1.card : ℝ) = ((k - 2 : ℕ) : ℝ) := by
          exact_mod_cast C.2
        simp only [a, Q, hC]
        congr 2
        ring_nf
      _ ≤ 1 / (n : ℝ)^2 := htail.trans hend

theorem matchingEvenParityFixedLayerCharacter_conditional_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n d : ℕ), 2 ≤ n → d ≤ n →
        ∀ A : Finset (Fin (2 * n)), 2 ≤ A.card → A.card ≤ n →
          |(2 * (d : ℝ) - (n : ℝ))| ≤
              Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ)) →
          |(
            (∑ j : Fin (min A.card (2 * d) + 1),
              (-1 : ℝ)^j.1 *
                ((Nat.choose A.card j.1 : ℕ) : ℝ) *
                ((Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ)) /
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ))| ≤
            C * Real.log (n : ℝ) / (n : ℝ) := by
  refine ⟨20001, by norm_num, ?_⟩
  intro n d hn hd A hA2 hAn hcentral
  have hTle : 2 * d ≤ 2 * n := by omega
  let T0 : Slice (2 * n) (2 * d) :=
    Classical.choice (Fintype.card_pos_iff.mp (card_slice_pos hTle))
  have hCpos : 0 < Fintype.card (Slice (2 * n) (A.card - 2)) :=
    card_slice_pos (by omega)
  let C0 : Slice (2 * n) (A.card - 2) :=
    Classical.choice (Fintype.card_pos_iff.mp hCpos)
  have hCnonempty : Nonempty (Slice (2 * n) (A.card - 2)) := ⟨C0⟩
  let cT : matchingEvenParityCube n :=
    ⟨matchingCubePoint T0.1, by
      rw [matchingCubePoint_support_eq, T0.2]
      exact even_two_mul d⟩
  let prefixSign : Slice (2 * n) (A.card - 2) → ℝ := fun C =>
    ∏ i ∈ C.1, Boolean.CubeFourier.signOf (cT.1 i)
  let pairFactor : Slice (2 * n) (A.card - 2) → ℝ := fun C =>
    let S := matchingFixedLayerComplementSet (2 * n) A.card C
    (((S.card : ℝ) - 2 * ((S ∩ matchingParitySupport cT.1).card : ℝ)) ^ 2 -
      (S.card : ℝ)) / ((S.card : ℝ) * ((S.card : ℝ) - 1))
  let bad : Slice (2 * n) (A.card - 2) → Prop := fun C =>
    |((C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ))| >
      Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ))
  have hnorm :
      (∑ j : Fin (min A.card (2 * d) + 1),
          (-1 : ℝ)^j.1 *
            ((Nat.choose A.card j.1 : ℕ) : ℝ) *
            ((Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ)) /
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) =
        Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ Y.1).card) := by
    simpa [Nat.cast_mul, mul_assoc] using
      (matchingEvenParityLayer_normalized_krawtchouk_eq_slice_avg
        (n := n) (d := d) A)
  have hA2n : A.card ≤ 2 * n := by
    simpa using (Finset.card_le_card (Finset.subset_univ A))
  have hagg := matchingEvenParityLayer_prefixPair_avg A T0 hA2n hA2
    (by omega : A.card ≤ 2 * n) rfl
  have hagg' :
      Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ Y.1).card) =
        Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
          prefixSign C * pairFactor C) := by
    simpa [prefixSign, pairFactor, cT] using hagg
  have hprefix_abs (C : Slice (2 * n) (A.card - 2)) :
      |prefixSign C| = 1 := by
    let x : ℝ := prefixSign C
    have hsq : x * x = 1 := by
      dsimp [x, prefixSign]
      simpa [Boolean.CubeFourier.chi,
        Boolean.CubeFourier.cubePoint] using
        (Boolean.CubeFourier.chi_cubePoint_sq C.1 cT.1)
    have hsqabs : |x| ^ 2 = 1 := by
      rw [sq_abs]
      nlinarith [hsq]
    have hxone : |x| = 1 := by
      nlinarith [abs_nonneg x]
    simpa [x] using hxone
  have hpoint :
      ∀ C : Slice (2 * n) (A.card - 2),
        |prefixSign C * pairFactor C| ≤
          if bad C then (1 : ℝ) else 10000 * Real.log (n : ℝ) / n := by
    intro C
    by_cases hbad : bad C
    · rw [ite_eq_left hbad]
      have hpair := matchingEvenParityFixedLayer_pairFactor_abs_le_one
        (N := 2 * n) (k := A.card) hA2 hA2n cT.1 C
      have hS_card :
          (matchingFixedLayerComplementSet (2 * n) A.card C).card =
            2 * n - (A.card - 2) := by
        simp [matchingFixedLayerComplementSet, Finset.card_sdiff, C.2]
      have hS : 2 ≤ (matchingFixedLayerComplementSet (2 * n) A.card C).card := by
        rw [hS_card]
        omega
      have hden :
          0 < ((matchingFixedLayerComplementSet (2 * n) A.card C).card : ℝ) *
            (((matchingFixedLayerComplementSet (2 * n) A.card C).card : ℝ) - 1) := by
        have hs0 : 0 < ((matchingFixedLayerComplementSet
            (2 * n) A.card C).card : ℝ) := by positivity
        have hs1 : 0 < ((matchingFixedLayerComplementSet
            (2 * n) A.card C).card : ℝ) - 1 := by
          have hs2 : (2 : ℝ) ≤
              (matchingFixedLayerComplementSet (2 * n) A.card C).card := by
            exact_mod_cast hS
          linarith
        exact mul_pos hs0 hs1
      rw [abs_mul, hprefix_abs C, one_mul, abs_div, abs_of_pos hden]
      exact hpair
    · rw [ite_eq_right hbad]
      have hS_card :
          (matchingFixedLayerComplementSet (2 * n) A.card C).card =
            2 * n - (A.card - 2) := by
        simp [matchingFixedLayerComplementSet, Finset.card_sdiff, C.2]
      have hs : (n : ℝ) + 2 ≤
          (matchingFixedLayerComplementSet (2 * n) A.card C).card := by
        rw [hS_card]
        have hs_nat : n + 2 ≤ 2 * n - (A.card - 2) := by omega
        exact_mod_cast hs_nat
      have hSC :
          matchingFixedLayerComplementSet (2 * n) A.card C ∩ T0.1 =
            T0.1 \ C.1 := by
        ext i
        simp [matchingFixedLayerComplementSet, and_comm]
      have hinter :
          (matchingFixedLayerComplementSet (2 * n) A.card C ∩ T0.1).card +
              (C.1 ∩ T0.1).card = 2 * d := by
        have hsplit := Finset.card_sdiff_add_card_inter T0.1 C.1
        rw [← hSC, Finset.inter_comm, T0.2] at hsplit
        simpa [Finset.inter_comm] using hsplit
      have hSreal :
          ((matchingFixedLayerComplementSet (2 * n) A.card C).card : ℝ) =
            (2 * n : ℝ) - ((A.card - 2 : ℕ) : ℝ) := by
        rw [hS_card, Nat.cast_sub (by omega : A.card - 2 ≤ 2 * n)]
        norm_num
      have hCreal : (C.1.card : ℝ) = (A.card - 2 : ℕ) := by
        exact_mod_cast C.2
      have hinterreal :
          ((matchingFixedLayerComplementSet (2 * n) A.card C ∩ T0.1).card : ℝ) +
              (C.1 ∩ T0.1).card = (2 * d : ℕ) := by
        exact_mod_cast hinter
      have hAc : ((A.card - 2 : ℕ) : ℝ) = (A.card : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      have hSrel :
          ((matchingFixedLayerComplementSet (2 * n) A.card C).card : ℝ) -
              2 * ((matchingFixedLayerComplementSet (2 * n) A.card C ∩
                matchingParitySupport cT.1).card : ℝ) =
            -((C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ)) -
              2 * (2 * (d : ℝ) - (n : ℝ)) := by
        have hsupport : matchingParitySupport cT.1 = T0.1 := by
          dsimp [cT]
          exact matchingCubePoint_support_eq T0.1
        rw [hsupport]
        norm_num [Nat.cast_mul, hAc] at hSreal hCreal hinterreal ⊢
        nlinarith [hSreal, hCreal, hinterreal]
      have hgood :
          |((C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ))| ≤
            Real.sqrt (2000 * (n : ℝ) * Real.log (n : ℝ)) :=
        le_of_not_gt hbad
      have hrel :
          ((matchingFixedLayerComplementSet (2 * n) A.card C).card : ℝ) -
              2 * ((matchingFixedLayerComplementSet (2 * n) A.card C ∩
                matchingParitySupport cT.1).card : ℝ) =
            -(((C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ)) +
              2 * (2 * (d : ℝ) - (n : ℝ))) := by
        calc
          _ = -((C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ)) -
              2 * (2 * (d : ℝ) - (n : ℝ)) := hSrel
          _ = _ := by ring
      have hpair := matchingEvenParityFixedLayer_goodPairFactor_bound
        (n := (n : ℝ))
        (s := (matchingFixedLayerComplementSet (2 * n) A.card C).card)
        (t := (matchingFixedLayerComplementSet (2 * n) A.card C ∩
          matchingParitySupport cT.1).card)
        (z := (C.1.card : ℝ) - 2 * ((C.1 ∩ T0.1).card : ℝ))
        (δ := 2 * (d : ℝ) - (n : ℝ)) (by exact_mod_cast hn) hs
        hcentral hgood hrel
      rw [abs_mul, hprefix_abs C, one_mul]
      exact hpair
  calc
    |(
        (∑ j : Fin (min A.card (2 * d) + 1),
          (-1 : ℝ)^j.1 *
            ((Nat.choose A.card j.1 : ℕ) : ℝ) *
            ((Nat.choose (2 * n - A.card) (2 * d - j.1) : ℕ) : ℝ)) /
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ))| =
        |Probability.avg (fun Y : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ Y.1).card)| := by rw [hnorm]
    _ = |Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
          prefixSign C * pairFactor C)| := by rw [hagg']
    _ ≤ Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
        |prefixSign C * pairFactor C|) :=
      Probability.abs_avg_le_avg_abs _
    _ ≤ Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
        if bad C then (1 : ℝ) else 10000 * Real.log (n : ℝ) / n) :=
      Probability.avg_le_avg (fun C => hpoint C)
    _ ≤ Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
        (if bad C then (1 : ℝ) else 0) +
          10000 * Real.log (n : ℝ) / n) := by
      apply Probability.avg_le_avg
      intro C
      by_cases hbad : bad C
      · simp [hbad]
        have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlog : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        have hK : 0 ≤ 10000 * Real.log (n : ℝ) / n := by positivity
        linarith
      · simp [hbad]
    _ = Probability.avg (fun C : Slice (2 * n) (A.card - 2) =>
        if bad C then (1 : ℝ) else 0) +
          10000 * Real.log (n : ℝ) / n := by
      rw [Probability.avg_add,
        @Probability.avg_const (Slice (2 * n) (A.card - 2)) inferInstance hCnonempty
          (10000 * Real.log (n : ℝ) / n)]
    _ ≤ 1 / (n : ℝ)^2 + 10000 * Real.log (n : ℝ) / n := by
      have hbadmass := matchingEvenParityFixedLayer_badPrefix_mass
        (n := n) (d := d) (k := A.card)
        hn hA2 (by omega : A.card ≤ n) T0 hcentral
      nlinarith
    _ ≤ 20001 * Real.log (n : ℝ) / n := by
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hlog : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast hn)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hloghalf : (1 / 2 : ℝ) ≤ Real.log n := by
        have hlog2 : Real.log (2 : ℝ) ≤ Real.log n := by
          by_cases h : (2 : ℝ) = n
          · simp [h]
          · have hlt : (2 : ℝ) < n := lt_of_le_of_ne hn2 h
            have htwo : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
            have hnmem : (n : ℝ) ∈ Set.Ioi (0 : ℝ) := hn0
            exact (Real.strictMonoOn_log htwo hnmem hlt).le
        have hbase : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.log_two_gt_d9
          norm_num at h ⊢
          linarith
        linarith
      have hprod : (1 : ℝ) ≤ n * Real.log n := by
        have hmul := mul_le_mul hn2 hloghalf
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ n)
        norm_num at hmul ⊢
        nlinarith
      have hsquare : (1 : ℝ) / n ^ 2 ≤ Real.log n / n := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hn0) hn0).2
        have hmul := mul_le_mul_of_nonneg_right hprod hn0.le
        nlinarith [hmul]
      have hlogovern : 0 ≤ Real.log n / n := div_nonneg hlog.le hn0.le
      calc
        1 / (n : ℝ)^2 + 10000 * Real.log n / n =
            1 / (n : ℝ)^2 + 10000 * (Real.log n / n) := by ring
        _ = 10000 * (Real.log n / n) + 1 / (n : ℝ)^2 := by ring
        _ ≤ 10000 * (Real.log n / n) + Real.log n / n :=
          by
            simpa [add_comm, add_left_comm, add_assoc] using
              (add_le_add_left hsquare (10000 * (Real.log n / n)))
        _ = 10001 * (Real.log n / n) := by ring
        _ ≤ 20001 * (Real.log n / n) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) hlogovern
        _ = 20001 * Real.log n / n := by ring

theorem matchingEvenParityCayleyEigenvalue_empty_le_two_mul_sqrt
    {n : ℕ} (hn : 0 < n) :
    matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) ≤
      2 * Real.sqrt (n : ℝ) := by
  rw [matchingEvenParityCayleyEigenvalue_empty_eq_degree]
  calc
    (∑ d ∈ Finset.range (n + 1),
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) ≤
        ∑ d ∈ Finset.range (n + 1),
          (((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ)) *
            (2 * Real.sqrt (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdle : d ≤ n := by
        have h := Finset.mem_range.mp hd
        omega
      have hweight :
          0 ≤ ((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ) := by
        positivity
      have hratio := matchingCorrectionRatio_le_two_mul_sqrt hn hdle
      rw [matchingEvenParityDegreeLayerWeight_eq_binomialMass_mul_correction hdle]
      exact mul_le_mul_of_nonneg_left hratio hweight
    _ = (2 * Real.sqrt (n : ℝ)) *
        (∑ d ∈ Finset.range (n + 1),
          ((Nat.choose n d : ℕ) : ℝ) / ((2^n : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = 2 * Real.sqrt (n : ℝ) := by
      rw [matchingBinomialMass_sum_eq_one]
      ring

theorem matchingEvenParityCayleyEigenvalue_abs_le_central_tail :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
      ∀ A : Finset (Fin (2 * n)), 2 ≤ A.card → A.card ≤ n →
        |matchingEvenParityCayleyEigenvalue A| ≤
          C * Real.log (n : ℝ) / (n : ℝ) * (2 * Real.sqrt (n : ℝ)) +
            4 / (n : ℝ)^2 := by
  obtain ⟨C, hC, hfixed⟩ :=
    matchingEvenParityFixedLayerCharacter_conditional_bound
  refine ⟨C, hC, ?_⟩
  intro n hn A hA2 hAn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hlog : 0 ≤ Real.log (n : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n by omega)
  let τ : ℝ := Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ))
  let K : ℝ := C * Real.log (n : ℝ) / (n : ℝ)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have havg_abs_le_one : ∀ d : ℕ, d ≤ n →
      |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤ 1 := by
    intro d hd
    have hTnonempty : Nonempty (Slice (2 * n) (2 * d)) :=
      Fintype.card_pos_iff.mp (card_slice_pos (by omega))
    calc
      |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            |(-1 : ℝ) ^ (A ∩ T.1).card|) :=
        @Probability.abs_avg_le_avg_abs _ inferInstance hTnonempty _
      _ = 1 := by
        rw [show (fun T : Slice (2 * n) (2 * d) =>
            |(-1 : ℝ) ^ (A ∩ T.1).card|) =
            (fun _ => (1 : ℝ)) by
          funext T
          simp]
        exact @Probability.avg_const _ inferInstance hTnonempty 1
  have hpoint : ∀ d ∈ Finset.range (n + 1),
      |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
        Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤
      if τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
      else
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) * K := by
    intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hmass : 0 ≤
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
      positivity
    by_cases hbad : τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)|
    · rw [ite_eq_left hbad, abs_mul, abs_of_nonneg hmass]
      simpa using (mul_le_mul_of_nonneg_left (havg_abs_le_one d hdle) hmass)
    · rw [ite_eq_right hbad]
      have hcentral : |2 * (d : ℝ) - (n : ℝ)| ≤
          Real.sqrt (50 * (n : ℝ) * Real.log (n : ℝ)) := by
        dsimp [τ] at hbad ⊢
        simpa [Nat.cast_mul] using le_of_not_gt hbad
      have hbound :
          |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ T.1).card)| ≤ K := by
        rw [← matchingEvenParityLayer_normalized_krawtchouk_eq_slice_avg]
        simpa [K, Nat.cast_mul, mul_assoc] using
          hfixed n d hn hdle A hA2 hAn hcentral
      calc
        |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ T.1).card)| =
            ((1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) *
              |Probability.avg (fun T : Slice (2 * n) (2 * d) =>
                (-1 : ℝ) ^ (A ∩ T.1).card)| := by
          rw [abs_mul, abs_of_nonneg hmass]
        _ ≤ ((1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) * K :=
          mul_le_mul_of_nonneg_left hbound hmass
        _ = (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) * K := by ring
  have hpoint' : ∀ d ∈ Finset.range (n + 1),
      |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
        Probability.avg (fun T : Slice (2 * n) (2 * d) =>
          (-1 : ℝ) ^ (A ∩ T.1).card)| ≤
      (if τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
       else 0) +
        K * ((1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) := by
    intro d hd
    have hdle : d ≤ n := by
      have h := Finset.mem_range.mp hd
      omega
    have hmass : 0 ≤
        (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
          ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) := by
      positivity
    by_cases hbad : τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)|
    · rw [ite_eq_left hbad]
      have hp := hpoint d hd
      rw [ite_eq_left hbad] at hp
      have hnonneg : 0 ≤ K *
          ((1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) :=
        mul_nonneg hK hmass
      exact hp.trans (le_add_of_nonneg_right hnonneg)
    · rw [ite_eq_right hbad]
      have hp := hpoint d hd
      rw [ite_eq_right hbad] at hp
      simpa [mul_comm] using hp
  calc
    |matchingEvenParityCayleyEigenvalue A| =
        |∑ d ∈ Finset.range (n + 1),
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
            Probability.avg (fun T : Slice (2 * n) (2 * d) =>
              (-1 : ℝ) ^ (A ∩ T.1).card)| := by
      rw [matchingEvenParityCayleyEigenvalue_eq_weighted_slice_avg]
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        |(1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ) *
          Probability.avg (fun T : Slice (2 * n) (2 * d) =>
            (-1 : ℝ) ^ (A ∩ T.1).card)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.range (n + 1),
        ((if τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
          else 0) +
          K * ((1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ))) := by
      exact Finset.sum_le_sum (fun d hd => hpoint' d hd)
    _ = (∑ d ∈ Finset.range (n + 1),
          if τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
          else 0) +
        K * (∑ d ∈ Finset.range (n + 1),
          (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
            ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 / (n : ℝ)^2 + K * (2 * Real.sqrt (n : ℝ)) := by
      have htail := matchingEvenParityDegreeLayerTail_paper_le hn
      have htail' :
          (∑ d ∈ Finset.range (n + 1),
            if τ < |((2 * d : ℕ) : ℝ) - (n : ℝ)| then
              (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
                ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)
            else 0) ≤ 4 / (n : ℝ)^2 := by
        simpa [τ] using htail
      have hmass :
          (∑ d ∈ Finset.range (n + 1),
            (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
              ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) ≤
            2 * Real.sqrt (n : ℝ) := by
        calc
          (∑ d ∈ Finset.range (n + 1),
              (1 / ((2^n : ℕ) * Nat.choose n d : ℝ)) *
                ((Nat.choose (2 * n) (2 * d) : ℕ) : ℝ)) =
              matchingEvenParityCayleyEigenvalue
                (∅ : Finset (Fin (2 * n))) := by
            rw [matchingEvenParityCayleyEigenvalue_empty_eq_degree]
          _ ≤ 2 * Real.sqrt (n : ℝ) :=
            matchingEvenParityCayleyEigenvalue_empty_le_two_mul_sqrt hn0
      exact add_le_add htail'
        (mul_le_mul_of_nonneg_left hmass hK)
    _ = C * Real.log (n : ℝ) / (n : ℝ) *
          (2 * Real.sqrt (n : ℝ)) + 4 / (n : ℝ)^2 := by
      dsimp [K]
      ring

theorem matchingEvenParityCayleyEigenvalue_normalized_abs_le_large
    : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 24 ≤ n →
      ∀ A : Finset (Fin (2 * n)), 2 ≤ A.card → A.card ≤ n →
        |matchingEvenParityCayleyEigenvalue A /
            matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n)))| ≤
          C * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C, hC, hraw⟩ := matchingEvenParityCayleyEigenvalue_abs_le_central_tail
  refine ⟨32 * C + 64, by positivity, ?_⟩
  intro n hn A hA2 hAn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hnR24 : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hloghalf : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
      have htwo : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
      have hnmem : (n : ℝ) ∈ Set.Ioi (0 : ℝ) := hnR
      exact (Real.strictMonoOn_log htwo hnmem
        (by exact_mod_cast (show 2 < n by omega))).le
    have hbase : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    linarith
  have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hnRone : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hsqrtone : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact hnRone
  have hsmall : 1 / (n : ℝ)^2 ≤ Real.log (n : ℝ) / (n : ℝ) := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hnR) hnR).2
    have hprod := mul_le_mul_of_nonneg_right hloghalf hnR.le
    have hprod2 := mul_le_mul_of_nonneg_right hprod hnR.le
    nlinarith [hnR24]
  have hdenlower : 0 < Real.sqrt (n : ℝ) / 16 := by positivity
  have hrawA := hraw n (by omega) A hA2 hAn
  have hlower := matchingEvenParityCayleyEigenvalue_empty_ge_sqrt_div_sixteen hn
  have hden : 0 < matchingEvenParityCayleyEigenvalue
      (∅ : Finset (Fin (2 * n))) :=
    lt_of_lt_of_le hdenlower hlower
  have hraw_nonneg :
      0 ≤ C * Real.log (n : ℝ) / (n : ℝ) * (2 * Real.sqrt (n : ℝ)) +
        4 / (n : ℝ)^2 := by positivity
  have hquot :
      |matchingEvenParityCayleyEigenvalue A| /
          matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) ≤
        (C * Real.log (n : ℝ) / (n : ℝ) * (2 * Real.sqrt (n : ℝ)) +
          4 / (n : ℝ)^2) / (Real.sqrt (n : ℝ) / 16) := by
    exact div_le_div₀ hraw_nonneg hrawA hdenlower hlower
  have hdencomp :
      (n : ℝ)^2 ≤ (n : ℝ)^2 * Real.sqrt (n : ℝ) := by
    have hn2 : 0 ≤ (n : ℝ)^2 := sq_nonneg _
    simpa using (mul_le_mul_of_nonneg_left hsqrtone hn2)
  have hinv :
      1 / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) ≤ 1 / (n : ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hdencomp
  have hsmall' :
      1 / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) ≤
        Real.log (n : ℝ) / (n : ℝ) :=
    hinv.trans hsmall
  have htail :
      64 / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) ≤
        64 * (Real.log (n : ℝ) / (n : ℝ)) := by
    calc
      64 / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) =
          64 * (1 / ((n : ℝ)^2 * Real.sqrt (n : ℝ))) := by ring
      _ ≤ 64 * (Real.log (n : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsmall' (by norm_num)
  calc
    |matchingEvenParityCayleyEigenvalue A /
        matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n)))| =
        |matchingEvenParityCayleyEigenvalue A| /
          matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) := by
      rw [abs_div, abs_of_pos hden]
    _ ≤
        (C * Real.log (n : ℝ) / (n : ℝ) * (2 * Real.sqrt (n : ℝ)) +
          4 / (n : ℝ)^2) / (Real.sqrt (n : ℝ) / 16) := hquot
    _ = 32 * C * Real.log (n : ℝ) / (n : ℝ) +
        64 / ((n : ℝ)^2 * Real.sqrt (n : ℝ)) := by
      field_simp [hnR.ne', hsqrtpos.ne']
      ring
    _ ≤ 64 * (Real.log (n : ℝ) / (n : ℝ)) +
        32 * C * Real.log (n : ℝ) / (n : ℝ) := by
      nlinarith [htail]
    _ = (32 * C + 64) * Real.log (n : ℝ) / (n : ℝ) := by ring

theorem matchingEvenParityCayleyEigenvalue_normalized_abs_le
    : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
      ∀ A : Finset (Fin (2 * n)), 1 ≤ A.card → A.card ≤ n →
        |matchingEvenParityCayleyEigenvalue A /
            matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n)))| ≤
          C * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C, hC, hlarge⟩ := matchingEvenParityCayleyEigenvalue_normalized_abs_le_large
  refine ⟨C + 46, by positivity, ?_⟩
  intro n hn A hA1 hAn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  by_cases hAone : A.card = 1
  · have hodd : Odd A.card := by
      rw [hAone]
      norm_num
    rw [matchingEvenParityCayleyEigenvalue_eq_zero_of_odd hodd]
    simp
    positivity
  have hA2 : 2 ≤ A.card := by omega
  by_cases hnlarge : 24 ≤ n
  · have hbound := hlarge n hnlarge A hA2 hAn
    have hq : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
      div_nonneg hlog.le hnR.le
    calc
      |matchingEvenParityCayleyEigenvalue A /
          matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n)))| ≤
          C * Real.log (n : ℝ) / (n : ℝ) := hbound
      _ ≤ (C + 46) * Real.log (n : ℝ) / (n : ℝ) := by
        calc
          C * Real.log (n : ℝ) / (n : ℝ) =
              C * (Real.log (n : ℝ) / (n : ℝ)) := by ring
          _ ≤ (C + 46) * (Real.log (n : ℝ) / (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hq
          _ = (C + 46) * Real.log (n : ℝ) / (n : ℝ) := by ring
  · have hnsmall : n ≤ 23 := by omega
    have hden : 0 < matchingEvenParityCayleyEigenvalue
        (∅ : Finset (Fin (2 * n))) :=
      matchingEvenParityCayleyEigenvalue_empty_pos
    have hratio :
        |matchingEvenParityCayleyEigenvalue A /
            matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n)))| ≤ 1 := by
      rw [abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      simpa using matchingEvenParityCayleyEigenvalue_abs_le_empty A
    have hloghalf : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
      have hlog2 : Real.log (2 : ℝ) ≤ Real.log (n : ℝ) := by
        have htwo : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
        have hnmem : (n : ℝ) ∈ Set.Ioi (0 : ℝ) := hnR
        exact (Real.strictMonoOn_log.monotoneOn htwo hnmem
          (by exact_mod_cast hn))
      have hbase : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_two_gt_d9
        norm_num at h ⊢
        linarith
      linarith
    have hlogdiv :
        (1 : ℝ) / 46 ≤ Real.log (n : ℝ) / (n : ℝ) := by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 46) hnR).2
      have hnsmallR : (n : ℝ) ≤ 23 := by exact_mod_cast hnsmall
      nlinarith [hloghalf]
    have hcoeff : (46 : ℝ) ≤ C + 46 := by linarith
    have hright :
        (1 : ℝ) ≤ (C + 46) * Real.log (n : ℝ) / (n : ℝ) := by
      have hprod := mul_le_mul hcoeff hlogdiv
        (by norm_num : (0 : ℝ) ≤ (1 / 46 : ℝ))
        (by positivity : (0 : ℝ) ≤ C + 46)
      norm_num at hprod
      simpa [div_eq_mul_inv, mul_assoc] using hprod
    exact hratio.trans hright

theorem matchingBalancedSliceLift_cayley_mean_zero_fourier_bound
    : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
      ∀ h : Slice (2 * n) n → ℝ, Probability.avg h = 0 →
        |Boolean.CubeFourier.expect (fun x =>
          matchingBalancedSliceLift h x *
            ∑ y : matchingEvenParityCube n,
              matchingEvenParityCayleyWeight y *
                matchingBalancedSliceLift h (matchingCubeXor x y.1))| ≤
          C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) *
            Boolean.CubeFourier.expect (fun x =>
              matchingBalancedSliceLift h x ^ 2) := by
  obtain ⟨C, hC, hnormalized⟩ :=
    matchingEvenParityCayleyEigenvalue_normalized_abs_le
  refine ⟨2 * C, by positivity, ?_⟩
  intro n hn h havg
  let F : BooleanCube (2 * n) → ℝ := matchingBalancedSliceLift h
  change |Boolean.CubeFourier.expect (fun x =>
      F x * ∑ y : matchingEvenParityCube n,
        matchingEvenParityCayleyWeight y * F (matchingCubeXor x y.1))| ≤
    2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) *
      Boolean.CubeFourier.expect (fun x => F x ^ 2)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hlog : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n by omega)
  have hden : 0 < matchingEvenParityCayleyEigenvalue
      (∅ : Finset (Fin (2 * n))) :=
        matchingEvenParityCayleyEigenvalue_empty_pos
  have hcoeff_empty :
      Boolean.CubeFourier.fourierCoeff F
        (∅ : Finset (Fin (2 * n))) = 0 := by
    unfold Boolean.CubeFourier.fourierCoeff
    simp only [Boolean.CubeFourier.chiB_empty, mul_one]
    dsimp [F]
    rw [matchingBalancedSliceLift_avg]
    simp [havg]
  have hcoeff_univ :
      Boolean.CubeFourier.fourierCoeff F
        (Finset.univ : Finset (Fin (2 * n))) = 0 := by
    simpa [F, hcoeff_empty] using
      (matchingBalancedSliceLift_fourierCoeff_complement h
        (∅ : Finset (Fin (2 * n))))
  have hsmall :
      ∀ A : Finset (Fin (2 * n)), 1 ≤ A.card → A.card ≤ n →
        |matchingEvenParityCayleyEigenvalue A| ≤
          2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    intro A hA1 hAn
    have hratio := hnormalized n hn A hA1 hAn
    have hratio' :
        |matchingEvenParityCayleyEigenvalue A| /
            matchingEvenParityCayleyEigenvalue (∅ : Finset (Fin (2 * n))) ≤
          C * Real.log (n : ℝ) / (n : ℝ) := by
      simpa [abs_div, abs_of_pos hden] using hratio
    have hmul :
        |matchingEvenParityCayleyEigenvalue A| ≤
          (C * Real.log (n : ℝ) / (n : ℝ)) *
            matchingEvenParityCayleyEigenvalue
              (∅ : Finset (Fin (2 * n))) :=
      (div_le_iff₀ hden).mp hratio'
    have hq : 0 ≤ C * Real.log (n : ℝ) / (n : ℝ) := by
      positivity
    have hmul' := mul_le_mul_of_nonneg_left
      (matchingEvenParityCayleyEigenvalue_empty_le_two_mul_sqrt hn0) hq
    have hbound :
        |matchingEvenParityCayleyEigenvalue A| ≤
          (C * Real.log (n : ℝ) / (n : ℝ)) *
            (2 * Real.sqrt (n : ℝ)) :=
      hmul.trans hmul'
    calc
      |matchingEvenParityCayleyEigenvalue A| ≤
          (C * Real.log (n : ℝ) / (n : ℝ)) *
            (2 * Real.sqrt (n : ℝ)) := hbound
      _ = 2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
        have hsqrtsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
          Real.sq_sqrt hnR.le
        field_simp
        rw [hsqrtsq]
  have hall :
      ∀ A : Finset (Fin (2 * n)), A ≠ ∅ →
        A ≠ (Finset.univ : Finset (Fin (2 * n))) →
        |matchingEvenParityCayleyEigenvalue A| ≤
          2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    intro A hA0 hAuniv
    by_cases hAn : A.card ≤ n
    · have hA1 : 1 ≤ A.card := by
        have hcard : 0 < A.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hA0)
        omega
      exact hsmall A hA1 hAn
    · let B : Finset (Fin (2 * n)) := Finset.univ \ A
      have hB1 : 1 ≤ B.card := by
        dsimp [B]
        have hnonempty : (Finset.univ \ A).Nonempty := by
          by_contra h
          have hempty : Finset.univ \ A = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp h
          apply hAuniv
          apply Finset.eq_univ_of_forall
          intro i
          by_contra hi
          have hi' : i ∈ (Finset.univ \ A) := by simp [hi]
          rw [hempty] at hi'
          simp at hi'
        have hcard : 0 < (Finset.univ \ A).card :=
          Finset.card_pos.mpr hnonempty
        omega
      have hBn : B.card ≤ n := by
        dsimp [B]
        rw [Finset.card_sdiff]
        simp only [Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
        omega
      have hcomp : Finset.univ \ B = A := by
        dsimp [B]
        ext i
        simp
      rw [← hcomp]
      rw [matchingEvenParityCayleyEigenvalue_complement]
      exact hsmall B hB1 hBn
  have hterm :
      ∀ A : Finset (Fin (2 * n)),
        |Boolean.CubeFourier.fourierCoeff F A *
            Boolean.CubeFourier.fourierCoeff F A *
              matchingEvenParityCayleyEigenvalue A| ≤
          (2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            (Boolean.CubeFourier.fourierCoeff F A) ^ 2 := by
    intro A
    by_cases hA0 : A = ∅
    · subst A
      simp [hcoeff_empty]
    by_cases hAuniv : A = (Finset.univ : Finset (Fin (2 * n)))
    · subst A
      simp [hcoeff_univ]
    have hmu := hall A hA0 hAuniv
    calc
      |Boolean.CubeFourier.fourierCoeff F A *
          Boolean.CubeFourier.fourierCoeff F A *
            matchingEvenParityCayleyEigenvalue A| =
          |(Boolean.CubeFourier.fourierCoeff F A) ^ 2 *
            matchingEvenParityCayleyEigenvalue A| := by
              congr 1
              ring
      _ = (Boolean.CubeFourier.fourierCoeff F A) ^ 2 *
          |matchingEvenParityCayleyEigenvalue A| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          (Boolean.CubeFourier.fourierCoeff F A) ^ 2 := by
            calc
              (Boolean.CubeFourier.fourierCoeff F A) ^ 2 *
                  |matchingEvenParityCayleyEigenvalue A| =
                  |matchingEvenParityCayleyEigenvalue A| *
                    (Boolean.CubeFourier.fourierCoeff F A) ^ 2 := by ring
              _ ≤ (2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
                  (Boolean.CubeFourier.fourierCoeff F A) ^ 2 := by
                exact mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
  calc
    |Boolean.CubeFourier.expect (fun x =>
        F x * ∑ y : matchingEvenParityCube n,
          matchingEvenParityCayleyWeight y * F (matchingCubeXor x y.1))| =
        |∑ A : Finset (Fin (2 * n)),
          Boolean.CubeFourier.fourierCoeff F A *
            Boolean.CubeFourier.fourierCoeff F A *
              matchingEvenParityCayleyEigenvalue A| := by
      rw [matchingEvenParityCayley_bilinear_fourier]
    _ ≤ ∑ A : Finset (Fin (2 * n)),
        |Boolean.CubeFourier.fourierCoeff F A *
          Boolean.CubeFourier.fourierCoeff F A *
            matchingEvenParityCayleyEigenvalue A| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A : Finset (Fin (2 * n)),
        (2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          (Boolean.CubeFourier.fourierCoeff F A) ^ 2 := by
      exact Finset.sum_le_sum (fun A _ => hterm A)
    _ = (2 * C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
        Boolean.CubeFourier.expect (fun x => F x ^ 2) := by
      rw [← Finset.mul_sum, Boolean.CubeFourier.parseval]

/-- For `g` with values in `[0, 1]` and `p ≥ 1`, `(E g^p)^(1/p) ≤ (E g)^(1/p)`, because `g^p ≤ g`.
This is the `L^p` estimate in the proof of Lemma 5.1 (TR26-152 Appendix B). -/

theorem avg_rpow_norm_le_mean_rpow_of_unit_interval
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p : ℝ) (hp : 1 ≤ p) (g : Ω → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1) :
    (Probability.avg (fun z => g z ^ p)) ^ (1 / p) ≤
      (Probability.avg g) ^ (1 / p) := by
  have hmoment : Probability.avg (fun z => g z ^ p) ≤ Probability.avg g := by
    apply Probability.avg_le_avg
    intro z
    by_cases hz : g z = 0
    · have hp0 : p ≠ 0 := by linarith
      simp [hz, hp0]
    · have hzpos : 0 < g z := lt_of_le_of_ne (hg z).1 (Ne.symm hz)
      have hpow := Real.rpow_le_rpow_of_exponent_ge hzpos (hg z).2 hp
      simpa using hpow
  have hleft : 0 ≤ Probability.avg (fun z => g z ^ p) :=
    Probability.avg_nonneg (fun z => Real.rpow_nonneg (hg z).1 p)
  have hinv : 0 ≤ (1 / p : ℝ) := by positivity
  exact Real.rpow_le_rpow hleft hmoment hinv

/-- The matching sampling moment equals the matching kernel moment, by Fubini over the completion
map. -/
theorem matchingSamplingMoment_eq_matchingKernelMoment
    {n : ℕ} (g : Slice (2 * n) n → ℝ) :
    matchingSamplingMoment g = matchingKernelMoment g := by
  classical
  let Ω := (PerfectMatching n × BooleanCube n) × BooleanCube n
  let β := Slice (2 * n) n
  let map : Ω → β := fun q =>
    matchingCompletion q.1.1 q.1.2
  let h : Ω → ℝ := fun q =>
    g (map q) * g (matchingCompletion q.1.1 q.2)
  obtain ⟨M₀⟩ := perfectMatching_nonempty n
  let x₀ : BooleanCube n := fun _ => false
  let S₀ : Slice (2 * n) n := matchingCompletion M₀ x₀
  let d : ℕ :=
    Fintype.card (matchingCompletionFiber S₀) * Fintype.card (BooleanCube n)
  let fiberEquiv (S : β) :
      {q : Ω // map q = S} ≃ matchingCompletionFiber S × BooleanCube n :=
    { toFun := fun q =>
        (⟨(q.val.1.1, q.val.1.2), by simpa [map] using q.property⟩, q.val.2)
      invFun := fun q =>
        ⟨((q.1.val.1, q.1.val.2), q.2), by simpa [map] using q.1.property⟩
      left_inv := by
        intro q
        rfl
      right_inv := by
        intro q
        rfl }
  have hfiber_pos :
      0 < Fintype.card (matchingCompletionFiber S₀) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨(M₀, x₀), rfl⟩⟩
  have hcube_pos : 0 < Fintype.card (BooleanCube n) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ => false⟩
  have hd : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos hfiber_pos hcube_pos
  have hreg :
      ∀ S : β, Fintype.card {q : Ω // map q = S} = d := by
    intro S
    calc
      Fintype.card {q : Ω // map q = S} =
          Fintype.card (matchingCompletionFiber S × BooleanCube n) :=
        Fintype.card_congr (fiberEquiv S)
      _ = Fintype.card (matchingCompletionFiber S) *
          Fintype.card (BooleanCube n) := Fintype.card_prod _ _
      _ = d := by
        dsimp [d]
        rw [matchingCompletionFiber_card_eq S S₀]
  have hdecomp := avg_eq_avg_fiber_avg_of_fiber_card_const_pos map h hd hreg
  have hleft : Probability.avg h = matchingSamplingMoment g := by
    let e := Equiv.prodAssoc (PerfectMatching n) (BooleanCube n) (BooleanCube n)
    let f : PerfectMatching n × (BooleanCube n × BooleanCube n) → ℝ :=
      fun q => g (matchingCompletion q.1 q.2.1) *
        g (matchingCompletion q.1 q.2.2)
    calc
      Probability.avg h = Probability.avg (fun q : Ω => f (e q)) := by
        apply Probability.avg_eq_of_const
        intro q
        rfl
      _ = Probability.avg f := Probability.avg_equiv e f
      _ = matchingSamplingMoment g := by rfl
  have hfiberavg (S : β) :
      Probability.avg (fun q : {q : Ω // map q = S} => h q.1) =
        Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
          g S * g (matchingCompletion q.1.val.1 q.2)) := by
    let f : matchingCompletionFiber S × BooleanCube n → ℝ :=
      fun q => g S * g (matchingCompletion q.1.val.1 q.2)
    calc
      Probability.avg (fun q : {q : Ω // map q = S} => h q.1) =
          Probability.avg (fun q : {q : Ω // map q = S} => f (fiberEquiv S q)) := by
        apply Probability.avg_eq_of_const
        intro q
        change g (map q.val) * g (matchingCompletion q.val.1.1 q.val.2) =
          g S * g (matchingCompletion (fiberEquiv S q).1.val.1
            (fiberEquiv S q).2)
        rw [q.property]
        rfl
      _ = Probability.avg f := Probability.avg_equiv (fiberEquiv S) f
  calc
    matchingSamplingMoment g = Probability.avg h := hleft.symm
    _ = Probability.avg (fun S : β =>
      Probability.avg (fun q : {q : Ω // map q = S} => h q.1)) := hdecomp
    _ = Probability.avg (fun S : β =>
      Probability.avg (fun q : matchingCompletionFiber S × BooleanCube n =>
        g S * g (matchingCompletion q.1.val.1 q.2))) := by
      apply Probability.avg_eq_of_const
      intro S
      exact hfiberavg S
    _ = matchingKernelMoment g := by rfl

/-- The noise operator of ABSS25 Definition 3.10 on the balanced slice: it multiplies the
degree-`t` component of `f` by `ρ^(t (1 - (t - 1)/(2n)))`. The ambient dimension is `2 * n`, so
the exponent has `2 * n` in its denominator. -/

noncomputable def matchingAbssSliceNoise
    {n : ℕ} (ρ : ℝ) (f : Slice (2 * n) n → ℝ) : Slice (2 * n) n → ℝ :=
    fun S =>
    ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
      ρ ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))) *
        degreeProj t f S

/-- The exponent of the ABSS25 noise operator in degree `t` is `(n/2) (1 - λ_t)`, where `λ_t` is
the Johnson-walk eigenvalue `lambdaDeg (2 * n) n t`. This identifies the noise operator with a
heat semigroup of the Johnson walk, as in the proof of ABSS25 Lemma 3.11. -/

theorem matchingAbssSliceNoise_exponent_eq_balanced_generator
    {n t : ℕ} (hn : 0 < n) :
    (t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)) =
      ((n : ℝ) / 2) * (1 - lambdaDeg (2 * n) n t) := by
  unfold lambdaDeg
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have h2nR : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by norm_num
  rw [h2nR]
  norm_num [Nat.cast_mul]
  field_simp [hnR]
  ring

/-- Semigroup law for the ABSS25 noise operator: `T_η ∘ T_ρ = T_{ηρ}` for `η, ρ ≥ 0`. -/

theorem matchingAbssSliceNoise_comp
    {n : ℕ} (hn : 2 ≤ n) {η ρ : ℝ}
    (hη0 : 0 ≤ η) (hρ0 : 0 ≤ ρ)
    (f : Slice (2 * n) n → ℝ) :
    matchingAbssSliceNoise η (matchingAbssSliceNoise ρ f) =
      matchingAbssSliceNoise (η * ρ) f := by
  have hn0 : 0 < n := by omega
  have hslice : n < 2 * n := by omega
  let D := Finset.range (maxDeg (2 * n) n + 1)
  have hproj : ∀ t ∈ D,
      degreeProj t (matchingAbssSliceNoise ρ f) =
        fun S =>
          (ρ ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) *
            degreeProj t f S := by
    intro t ht
    have ht_le : t ≤ maxDeg (2 * n) n := by
      have := Finset.mem_range.mp ht
      omega
    change degreeProj t (harmonicHeat (n := 2 * n) (r := n) ρ f) = _
    exact _root_.Slice.harmonicHeat_degreeProj hn0 hslice ρ t ht_le f
  apply funext
  intro S
  change
    (∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
      η ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))) *
        degreeProj t (matchingAbssSliceNoise ρ f) S) =
    ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
      (η * ρ) ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))) *
        degreeProj t f S
  apply Finset.sum_congr rfl
  intro t ht
  rw [hproj t ht]
  let e : ℝ := (t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))
  change η ^ e * (ρ ^ e * degreeProj t f S) =
    (η * ρ) ^ e * degreeProj t f S
  calc
    η ^ e * (ρ ^ e * degreeProj t f S) =
        (η ^ e * ρ ^ e) * degreeProj t f S := by ring
    _ = (η * ρ) ^ e * degreeProj t f S := by
      rw [Real.mul_rpow hη0 hρ0]

/-- The Poisson heat operator of the Johnson walk:
`H_τ f = Σ_k e^(-τ) τ^k / k! · P^k f = e^(τ (P - I)) f`, with `P = markovOpLinear`. -/

noncomputable def matchingPoissonHeat
    {n : ℕ} (τ : ℝ) (f : Slice (2 * n) n → ℝ) : Slice (2 * n) n → ℝ :=
  fun S => ∑' k : ℕ,
    Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
      ((markovOpLinear ^ k) f S)

theorem matchingPoissonHeat_nonneg
    {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Slice (2 * n) n → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ matchingPoissonHeat τ f S := by
  intro S
  unfold matchingPoissonHeat
  apply tsum_nonneg
  intro k
  apply mul_nonneg
  · apply mul_nonneg
    · exact Real.exp_nonneg _
    · exact div_nonneg (pow_nonneg hτ _) (by positivity)
  · exact _root_.Slice.markovOpLinear_pow_preserves_nonneg (by omega) (by omega)
      k f hf S

theorem matchingPoissonHeat_markovPow_degreeProj
    {n : ℕ} (hn : 2 ≤ n) (k t : ℕ)
    (ht : t ≤ maxDeg (2 * n) n)
    (f : Slice (2 * n) n → ℝ) :
    (markovOpLinear ^ k) (degreeProj t f) =
      fun S => (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ']
      change markovOpLinear ((markovOpLinear ^ k) (degreeProj t f)) = _
      rw [ih]
      rw [show (fun S : Slice (2 * n) n =>
          (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S) =
          (lambdaDeg (2 * n) n t) ^ k • degreeProj t f by
        ext S
        simp [smul_eq_mul]]
      rw [map_smul]
      have hmark : markovOpLinear (degreeProj t f) =
          fun S => lambdaDeg (2 * n) n t * degreeProj t f S := by
        exact _root_.Slice.Fourier.markovOp_degreeProj hn0 h2n t ht f
      rw [hmark]
      ext S
      simp [pow_succ, smul_eq_mul]
      ring

theorem matchingPoissonHeat_poissonScalar (τ a : ℝ) :
    (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) * a ^ k) =
      Real.exp (τ * (a - 1)) := by
  have hterm : ∀ k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) * a ^ k =
        Real.exp (-τ) * ((τ * a) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [mul_pow]
    ring
  rw [show (∑' k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) * a ^ k) =
        ∑' k : ℕ, Real.exp (-τ) * ((τ * a) ^ k / (k.factorial : ℝ)) by
      apply tsum_congr
      intro k
      exact hterm k]
  rw [tsum_mul_left]
  rw [(NormedSpace.expSeries_div_hasSum_exp (τ * a)).tsum_eq]
  rw [← Real.exp_eq_exp_ℝ]
  rw [← Real.exp_add]
  congr 1
  ring

theorem matchingPoissonHeat_markovPow_decompose
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (f : Slice (2 * n) n → ℝ) :
    (markovOpLinear ^ k) f =
      fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  have hf := _root_.Slice.Fourier.degreeProj_complete hn0 h2n f
  have hsum :
      (fun S : Slice (2 * n) n =>
        ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1), degreeProj t f S) =
        ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1), degreeProj t f := by
    ext S
    simp [Finset.sum_apply]
  calc
    (markovOpLinear ^ k) f =
        (markovOpLinear ^ k)
          (fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
            degreeProj t f S) := congrArg (fun g => (markovOpLinear ^ k) g) hf
    _ = (markovOpLinear ^ k)
          (∑ t ∈ Finset.range (maxDeg (2 * n) n + 1), degreeProj t f) := by
      exact congrArg (fun g => (markovOpLinear ^ k) g) hsum
    _ = ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
          (markovOpLinear ^ k) (degreeProj t f) := by
      rw [map_sum]
    _ = fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
          (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S := by
      ext S
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro t ht
      have ht_le : t ≤ maxDeg (2 * n) n := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact congrFun (matchingPoissonHeat_markovPow_degreeProj hn k t ht_le f) S

theorem matchingPoissonHeat_eq_matchingAbssSliceNoise
    {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (f : Slice (2 * n) n → ℝ) :
    matchingPoissonHeat ((n : ℝ) / 2 * Real.log (1 / ρ)) f =
      matchingAbssSliceNoise ρ f := by
  classical
  let τ : ℝ := (n : ℝ) / 2 * Real.log (1 / ρ)
  let D := Finset.range (maxDeg (2 * n) n + 1)
  apply funext
  intro S
  unfold matchingPoissonHeat matchingAbssSliceNoise
  change (∑' k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((markovOpLinear ^ k) f S)) = _
  have hdecomp : ∀ k : ℕ,
      (markovOpLinear ^ k) f =
        fun S => ∑ t ∈ D,
          (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S := by
    intro k
    exact matchingPoissonHeat_markovPow_decompose hn k f
  rw [show (∑' k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((markovOpLinear ^ k) f S)) =
        ∑' k : ℕ, ∑ t ∈ D,
          Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
            ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S) by
      apply tsum_congr
      intro k
      rw [hdecomp k]
      rw [Finset.mul_sum]
      ]
  have hsum_summable : ∀ t ∈ D, Summable (fun k : ℕ =>
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S)) := by
    intro t ht
    have hbase : Summable (fun k : ℕ =>
        Real.exp (-τ) * ((τ * lambdaDeg (2 * n) n t) ^ k /
          (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial
        (τ * lambdaDeg (2 * n) n t)).mul_left (Real.exp (-τ))
    have hb := hbase.mul_right (degreeProj t f S)
    refine hb.congr ?_
    intro k
    rw [mul_pow]
    ring
  rw [Summable.tsum_finsetSum hsum_summable]
  apply Finset.sum_congr rfl
  intro t ht
  calc
    (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S)) =
        ∑' k : ℕ, (Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          (lambdaDeg (2 * n) n t) ^ k) * degreeProj t f S := by
      apply tsum_congr
      intro k
      ring
    _ = (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          (lambdaDeg (2 * n) n t) ^ k) * degreeProj t f S := tsum_mul_right
    _ = Real.exp (τ * (lambdaDeg (2 * n) n t - 1)) * degreeProj t f S := by
      rw [matchingPoissonHeat_poissonScalar]
    _ = ρ ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) /
          ((2 * n : ℕ) : ℝ))) * degreeProj t f S := by
      congr 1
      rw [Real.rpow_def_of_pos hρ0]
      rw [matchingAbssSliceNoise_exponent_eq_balanced_generator (by omega : 0 < n)]
      dsimp [τ]
      rw [one_div, Real.log_inv]
      ring_nf

/-! ABSS25 uses the heat semigroup of the all-transposition walk on the slice. The following
declarations define that walk and relate it to the Johnson walk `markovOp`, which exchanges one
element of `S` with one element outside `S`; the identities make the change of normalization
explicit. -/

open Slice.YoungBasis

/-- The sum `Σ_{a ≠ b} f (S^{(a b)})` of `f` over all ordered transpositions applied to `S`. -/
noncomputable def matchingAllTranspositionSum
    {N r : ℕ} (f : Slice N r → ℝ) (S : Slice N r) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
    f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)

/-- The all-transposition walk on `Slice N r`: average of `f (S^{(a b)})` over the `N (N - 1)`
ordered pairs `a ≠ b`. -/
noncomputable def matchingAllTranspositionOp
    {N r : ℕ} (f : Slice N r → ℝ) (S : Slice N r) : ℝ :=
  ((N : ℝ) * (N - 1 : ℕ))⁻¹ * matchingAllTranspositionSum f S

lemma matchingAllTransposition_sum_split_mem
    {N r : ℕ} (f : Slice N r → ℝ) (S : Slice N r) (a : Fin N) :
    (∑ b : Fin N, if a = b then 0 else
        f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) =
      S.1.sum (fun b => if a = b then 0 else
        f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) +
      (Finset.univ \ S.1).sum (fun b => if a = b then 0 else
        f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun b : Fin N => b ∈ S.1)]
  have hmem : (Finset.univ.filter (fun b : Fin N => b ∈ S.1)) = S.1 := by
    ext b
    simp
  have hnot : (Finset.univ.filter (fun b : Fin N => ¬ b ∈ S.1)) =
      Finset.univ \ S.1 := by
    ext b
    simp
  rw [hmem, hnot]

lemma matchingAllTransposition_swapSlice_eq_swap
    {N r : ℕ} [DecidableEq (Fin N)] (S : Slice N r)
    (a b : Fin N) (ha : a ∈ (S : Finset (Fin N)))
    (hb : b ∉ (S : Finset (Fin N))) :
    _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S = Slice.swap S a ha b hb := by
  ext x
  change x ∈ _root_.Slice.YoungBasis.swapFinset (n := N) a b S.1 ↔
    x ∈ insert b (S.1.erase a)
  rw [_root_.Slice.YoungBasis.mem_swapFinset_iff]
  have hab : a ≠ b := by
    intro h
    apply hb
    simpa [h] using ha
  by_cases hxa : x = a
  · subst x
    simp [hab, ha, hb]
  · by_cases hxb : x = b
    · subst x
      simp [ha, hb]
    · simp [Equiv.swap_apply_def, hxa, hxb]

lemma matchingAllTransposition_swapSlice_eq_self_of_mem_mem
    {N r : ℕ} [DecidableEq (Fin N)] (S : Slice N r)
    (a b : Fin N) (ha : a ∈ (S : Finset (Fin N)))
    (hb : b ∈ (S : Finset (Fin N))) :
    _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S = S := by
  ext x
  change x ∈ _root_.Slice.YoungBasis.swapFinset (n := N) a b S.1 ↔ x ∈ S.1
  rw [_root_.Slice.YoungBasis.mem_swapFinset_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp [Equiv.swap_apply_def, hxa, hxb, ha, hb]

lemma matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem
    {N r : ℕ} [DecidableEq (Fin N)] (S : Slice N r)
    (a b : Fin N) (ha : a ∉ (S : Finset (Fin N)))
    (hb : b ∉ (S : Finset (Fin N))) :
    _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S = S := by
  ext x
  change x ∈ _root_.Slice.YoungBasis.swapFinset (n := N) a b S.1 ↔ x ∈ S.1
  rw [_root_.Slice.YoungBasis.mem_swapFinset_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp [Equiv.swap_apply_def, hxa, hxb, ha, hb]

theorem matchingAllTranspositionOp_balanced
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    (S : Slice (2 * n) n) :
    matchingAllTranspositionOp f S =
      ((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) * f S +
        (n : ℝ) / (2 * n - 1 : ℕ) * markovOp f S := by
  classical
  have hSS :
      S.1.sum (fun a => S.1.sum (fun b => if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
        ((n : ℝ) * (n - 1 : ℕ)) * f S := by
    have hinner : ∀ a ∈ S.1,
        S.1.sum (fun b => if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S)) =
          ((n - 1 : ℕ) : ℝ) * f S := by
      intro a ha
      have hpoint : ∀ b ∈ S.1,
          (if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S)) =
            (if a = b then 0 else f S) := by
        intro b hb
        by_cases hab : a = b
        · simp [hab]
        · rw [ite_eq_right hab]
          rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S a b ha hb]
          simp [hab]
      calc
        S.1.sum (fun b => if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S)) =
            S.1.sum (fun b => if a = b then 0 else f S) := by
              apply Finset.sum_congr rfl
              exact hpoint
        _ = S.1.sum (fun b => f S - if a = b then f S else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              by_cases hab : a = b <;> simp [hab]
        _ = S.1.sum (fun _ => f S) -
              S.1.sum (fun b => if a = b then f S else 0) := by
              rw [Finset.sum_sub_distrib]
        _ = ((n - 1 : ℕ) : ℝ) * f S := by
              have hdiag : S.1.sum (fun b => if a = b then f S else 0) = f S := by
                rw [show S.1.sum (fun b => if a = b then f S else 0) =
                    S.1.sum (fun b => if b = a then f S else 0) by
                      apply Finset.sum_congr rfl
                      intro b hb
                      by_cases hab : a = b <;> simp [hab, eq_comm]]
                rw [Finset.sum_ite_eq' S.1 a]
                simp [ha]
              rw [Finset.sum_const, hdiag]
              simp [Slice.card_coe]
              rw [Nat.cast_sub (by omega : 1 ≤ n)]
              ring
    rw [show S.1.sum (fun a => S.1.sum (fun b => if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
        S.1.sum (fun _ => ((n - 1 : ℕ) : ℝ) * f S) by
          apply Finset.sum_congr rfl
          intro a ha
          exact hinner a ha]
    simp [Slice.card_coe]
    ring
  have hswap_comm : ∀ a b : Fin (2 * n),
      swapSlice (n := 2 * n) (r := n) a b S =
        swapSlice (n := 2 * n) (r := n) b a S := by
    intro a b
    ext x
    simp [swapSlice, swapFinset, Finset.mem_image, Equiv.swap_comm]
  have hcross :
      S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
      (transitions S).attach.sum (fun ab =>
        f (step S ab.1.1 ab.1.2 ab.2)) := by
    have hprod := Finset.sum_product S.1 (Finset.univ \ S.1)
      (fun ab : Fin (2 * n) × Fin (2 * n) =>
        f (swapSlice (n := 2 * n) (r := n) ab.1 ab.2 S))
    rw [← hprod]
    let g : (Fin (2 * n) × Fin (2 * n)) → ℝ := fun ab =>
      if h : ab ∈ transitions S then f (step S ab.1 ab.2 h) else 0
    have hattach :
        (transitions S).attach.sum (fun ab =>
          f (step S ab.1.1 ab.1.2 ab.2)) =
          (transitions S).sum g := by
      rw [← Finset.sum_attach (s := transitions S) (f := g)]
      apply Finset.sum_congr rfl
      intro ab hab
      simp [g]
    rw [hattach]
    apply Finset.sum_congr rfl
    intro ab hab
    have hab' : ab ∈ transitions S := by
      simpa [transitions] using hab
    have ha : ab.1 ∈ S.1 := (mem_transitions.mp hab').1
    have hb : ab.2 ∉ S.1 := (mem_transitions.mp hab').2
    simp [g, hab', step,
      matchingAllTransposition_swapSlice_eq_swap S ab.1 ab.2 ha hb]
  have hcrossRev :
      (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
      S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
        f (swapSlice (n := 2 * n) (r := n) a b S))) := by
    calc
      (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
          f (swapSlice (n := 2 * n) (r := n) a b S))) =
          S.1.sum (fun b => (Finset.univ \ S.1).sum (fun a =>
            f (swapSlice (n := 2 * n) (r := n) a b S))) := by
              rw [Finset.sum_comm]
      _ = S.1.sum (fun b => (Finset.univ \ S.1).sum (fun a =>
            f (swapSlice (n := 2 * n) (r := n) b a S))) := by
              apply Finset.sum_congr rfl
              intro b hb
              apply Finset.sum_congr rfl
              intro a ha
              rw [hswap_comm]
      _ = S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
          f (swapSlice (n := 2 * n) (r := n) a b S))) := by rfl
  let T : Finset (Fin (2 * n)) := Finset.univ \ S.1
  have hTcard : T.card = n := by
    dsimp [T]
    have hsub : S.1 ⊆ (Finset.univ : Finset (Fin (2 * n))) :=
      Finset.subset_univ _
    have hcard := Finset.card_sdiff_of_subset hsub
    calc
      (Finset.univ \ S.1).card = 2 * n - n := by
        simpa [Finset.card_univ, Slice.card_coe] using hcard
      _ = n := by omega
  have hCC :
      T.sum (fun a => T.sum (fun b => if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
        ((n : ℝ) * (n - 1 : ℕ)) * f S := by
    have hinner : ∀ a ∈ T,
        T.sum (fun b => if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S)) =
          ((n - 1 : ℕ) : ℝ) * f S := by
      intro a ha
      have haS : a ∉ S.1 := by simpa [T] using ha
      have hpoint : ∀ b ∈ T,
          (if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S)) =
            (if a = b then 0 else f S) := by
        intro b hb
        have hbS : b ∉ S.1 := by simpa [T] using hb
        by_cases hab : a = b
        · simp [hab]
        · rw [ite_eq_right hab]
          rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S a b haS hbS]
          simp [hab]
      calc
        T.sum (fun b => if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S)) =
            T.sum (fun b => if a = b then 0 else f S) := by
              apply Finset.sum_congr rfl
              exact hpoint
        _ = T.sum (fun b => f S - if a = b then f S else 0) := by
              apply Finset.sum_congr rfl
              intro b hb
              by_cases hab : a = b <;> simp [hab]
        _ = T.sum (fun _ => f S) -
              T.sum (fun b => if a = b then f S else 0) := by
              rw [Finset.sum_sub_distrib]
        _ = ((n - 1 : ℕ) : ℝ) * f S := by
              have hdiag : T.sum (fun b => if a = b then f S else 0) = f S := by
                rw [show T.sum (fun b => if a = b then f S else 0) =
                    T.sum (fun b => if b = a then f S else 0) by
                      apply Finset.sum_congr rfl
                      intro b hb
                      by_cases hab : a = b <;> simp [hab, eq_comm]]
                rw [Finset.sum_ite_eq' T a]
                simp [ha]
              rw [Finset.sum_const, hdiag, hTcard]
              simp
              rw [Nat.cast_sub (by omega : 1 ≤ n)]
              ring
    rw [show T.sum (fun a => T.sum (fun b => if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S))) =
        T.sum (fun _ => ((n - 1 : ℕ) : ℝ) * f S) by
          apply Finset.sum_congr rfl
          intro a ha
          exact hinner a ha]
    rw [Finset.sum_const, hTcard]
    simp
    ring
  have hcrossIf :
      S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
        if a = b then 0 else f (swapSlice (n := 2 * n) (r := n) a b S))) =
      S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
        f (swapSlice (n := 2 * n) (r := n) a b S))) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have hbS : b ∉ S.1 := (Finset.mem_sdiff.mp hb).2
    have hab : a ≠ b := by
      intro h
      apply hbS
      simpa [h] using ha
    simp [hab]
  have hcrossRevIf :
      (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
        if a = b then 0 else f (swapSlice (n := 2 * n) (r := n) a b S))) =
      (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
        f (swapSlice (n := 2 * n) (r := n) a b S))) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have haS : a ∉ S.1 := (Finset.mem_sdiff.mp ha).2
    have hab : a ≠ b := by
      intro h
      apply haS
      simpa [h] using hb
    simp [hab]
  have houter :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S)) =
      S.1.sum (fun a => S.1.sum (fun b => if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S))) +
        S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
          f (swapSlice (n := 2 * n) (r := n) a b S))) +
        (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
          f (swapSlice (n := 2 * n) (r := n) a b S))) +
        T.sum (fun a => T.sum (fun b => if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S))) := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n))))
      (p := fun a : Fin (2 * n) => a ∈ S.1)]
    have hmem : (Finset.univ.filter (fun a : Fin (2 * n) => a ∈ S.1)) = S.1 := by
      ext a
      simp
    have hnot : (Finset.univ.filter (fun a : Fin (2 * n) => ¬ a ∈ S.1)) =
        Finset.univ \ S.1 := by
      ext a
      simp
    rw [hmem, hnot]
    simp_rw [matchingAllTransposition_sum_split_mem f S]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hSS, hcrossIf, hcrossRevIf, hCC]
    ring
  have hsum :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        f (swapSlice (n := 2 * n) (r := n) a b S)) =
      2 * ((n : ℝ) * (n - 1 : ℕ)) * f S +
        2 * (transitions S).attach.sum (fun ab =>
          f (step S ab.1.1 ab.1.2 ab.2)) := by
    calc
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S)) =
          S.1.sum (fun a => S.1.sum (fun b => if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S))) +
            S.1.sum (fun a => (Finset.univ \ S.1).sum (fun b =>
              f (swapSlice (n := 2 * n) (r := n) a b S))) +
            (Finset.univ \ S.1).sum (fun a => S.1.sum (fun b =>
              f (swapSlice (n := 2 * n) (r := n) a b S))) +
            T.sum (fun a => T.sum (fun b => if a = b then 0 else
              f (swapSlice (n := 2 * n) (r := n) a b S))) := houter
      _ = ((n : ℝ) * (n - 1 : ℕ)) * f S +
            (transitions S).attach.sum (fun ab =>
              f (step S ab.1.1 ab.1.2 ab.2)) +
            (transitions S).attach.sum (fun ab =>
              f (step S ab.1.1 ab.1.2 ab.2)) +
            ((n : ℝ) * (n - 1 : ℕ)) * f S := by
              rw [hSS, hCC, hcrossRev, hcross]
      _ = 2 * ((n : ℝ) * (n - 1 : ℕ)) * f S +
            2 * (transitions S).attach.sum (fun ab =>
              f (step S ab.1.1 ab.1.2 ab.2)) := by ring
  unfold matchingAllTranspositionOp matchingAllTranspositionSum
  rw [hsum]
  rw [markovOp_def]
  have hn_nat : 0 < n := by omega
  have hn_real : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_nat)
  have hden_nat : 0 < 2 * n - 1 := by omega
  have hden_real : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hden_nat)
  have hbal : ((2 * n : ℕ) : ℝ) - (n : ℝ) = (n : ℝ) := by
    rw [Nat.cast_mul]
    norm_num
    ring
  rw [hbal]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hn_real, hden_real]

/-- The Dirichlet form `⟨f, f - P f⟩` of the all-transposition walk `P =
matchingAllTranspositionOp`. The Lee–Yau log-Sobolev inequality is stated for this form; the
lemmas below express it through squared differences along transpositions and through the
Johnson walk. -/

noncomputable def matchingAllTranspositionDirichlet
    {N r : ℕ} (f : Slice N r → ℝ) : ℝ :=
  l2Inner f (fun S => f S - matchingAllTranspositionOp f S)

/-- The Dirichlet form `⟨f, f - P f⟩` of the Johnson walk `P = markovOp` on the balanced slice. -/
noncomputable def matchingMarkovDirichlet
    {n : ℕ} (f : Slice (2 * n) n → ℝ) : ℝ :=
  l2Inner f (fun S => f S - markovOp f S)

theorem matchingAllTranspositionDirichlet_balanced
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionDirichlet f =
      (n : ℝ) / (2 * n - 1 : ℕ) * matchingMarkovDirichlet f := by
  have hpoint :
      (fun S : Slice (2 * n) n => f S - matchingAllTranspositionOp f S) =
        (fun S => (n : ℝ) / (2 * n - 1 : ℕ) *
          (f S - markovOp f S)) := by
    funext S
    rw [matchingAllTranspositionOp_balanced hn]
    have hden : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (show 0 < 2 * n - 1 by omega))
    norm_num [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_mul]
    field_simp [hden]
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]
      norm_num
    rw [hcast]
    ring
  unfold matchingAllTranspositionDirichlet matchingMarkovDirichlet
  rw [hpoint]
  change Probability.avg (fun S : Slice (2 * n) n =>
      f S * ((n : ℝ) / (2 * n - 1 : ℕ) * (f S - markovOp f S))) =
    (n : ℝ) / (2 * n - 1 : ℕ) * Probability.avg (fun S : Slice (2 * n) n =>
      f S * (f S - markovOp f S))
  rw [show (fun S : Slice (2 * n) n =>
      f S * ((n : ℝ) / (2 * n - 1 : ℕ) * (f S - markovOp f S))) =
      (fun S => (n : ℝ) / (2 * n - 1 : ℕ) *
        (f S * (f S - markovOp f S))) by
    funext S
    ring]
  rw [Probability.avg_mul_left]

theorem matchingAllTransposition_pairDirichlet_eq_half_swapSq
    {N r : ℕ} (f : Slice N r → ℝ) (a b : Fin N) :
    (if a = b then 0 else
      Probability.avg (fun S : Slice N r =>
        f S * (f S - f (swapSlice (n := N) (r := r) a b S)))) =
      (if a = b then 0 else
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
          (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)) := by
  classical
  by_cases hab : a = b
  · simp [hab]
  · have havg_swap (g : Slice N r → ℝ) :
        Probability.avg (fun S : Slice N r =>
          g (swapSlice (n := N) (r := r) a b S)) = Probability.avg g := by
      let e : Equiv.Perm (Slice N r) :=
        Equiv.ofBijective (swapSlice (n := N) (r := r) a b)
          (swapSlice_bijective (n := N) (r := r) a b)
      simpa [e] using _root_.Slice.avg_perm_invariant e g
    have hsq :
        Probability.avg (fun S : Slice N r =>
            (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2) =
          2 * Probability.avg (fun S : Slice N r =>
            f S * (f S - f (swapSlice (n := N) (r := r) a b S))) := by
      have hinv : Probability.avg (fun S : Slice N r =>
          (f (swapSlice (n := N) (r := r) a b S)) ^ 2) =
          Probability.avg (fun S : Slice N r => (f S) ^ 2) := by
        simpa using havg_swap (fun S : Slice N r => (f S) ^ 2)
      calc
        Probability.avg (fun S : Slice N r =>
            (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2) =
            Probability.avg (fun S : Slice N r =>
              (f S) ^ 2 - 2 * (f S *
                f (swapSlice (n := N) (r := r) a b S)) +
                (f (swapSlice (n := N) (r := r) a b S)) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro S
          ring
        _ = Probability.avg (fun S : Slice N r => (f S) ^ 2) -
              Probability.avg (fun S : Slice N r =>
                2 * (f S * f (swapSlice (n := N) (r := r) a b S))) +
              Probability.avg (fun S : Slice N r =>
                (f (swapSlice (n := N) (r := r) a b S)) ^ 2) := by
          rw [Probability.avg_add, Probability.avg_sub]
        _ = 2 * Probability.avg (fun S : Slice N r =>
              (f S) ^ 2 - f S *
                f (swapSlice (n := N) (r := r) a b S)) := by
          rw [hinv, Probability.avg_mul_left, Probability.avg_sub]
          ring
        _ = 2 * Probability.avg (fun S : Slice N r =>
              f S * (f S - f (swapSlice (n := N) (r := r) a b S))) := by
          congr 1
          apply Probability.avg_eq_of_const
          intro S
          ring
    simp only [hab, ↓reduceIte]
    linarith [hsq]

theorem matchingAllTranspositionDirichlet_eq_orderedSwapSq_balanced
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionDirichlet f =
      (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2) := by
  classical
  have hN : 1 ≤ 2 * n := by omega
  have hden : ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (by omega) (by omega))
  have hinner (a : Fin (2 * n)) (c : ℝ) :
      (∑ b : Fin (2 * n), if a = b then 0 else c) =
        ((2 * n - 1 : ℕ) : ℝ) * c := by
    have hdiag : (∑ b : Fin (2 * n), if a = b then c else 0) = c := by
      rw [show (fun b : Fin (2 * n) => if a = b then c else 0) =
          (fun b => if b = a then c else 0) by
            funext b
            by_cases hab : a = b <;> simp [hab, eq_comm]]
      rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin (2 * n))) a]
      simp
    rw [show (fun b : Fin (2 * n) => if a = b then 0 else c) =
        (fun b => c - if a = b then c else 0) by
          funext b
          by_cases hab : a = b <;> simp [hab]]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hdiag]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub hN]
    norm_num [Nat.cast_mul]
    ring
  have hpoint (S : Slice (2 * n) n) :
      f S * (f S - matchingAllTranspositionOp f S) =
        ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹ *
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) := by
    let d : ℝ := ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by
      simpa [d] using hden
    have hop : matchingAllTranspositionOp f S =
        d⁻¹ * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          f (swapSlice (n := 2 * n) (r := n) a b S) := by
      simp [d, matchingAllTranspositionOp, matchingAllTranspositionSum]
    have hcount (c : ℝ) :
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else c) =
          ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ) * c := by
      rw [show (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else c) =
          ∑ a : Fin (2 * n), ((2 * n - 1 : ℕ) : ℝ) * c by
            apply Finset.sum_congr rfl
            intro a ha
            exact hinner a c]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_fin]
      rw [Nat.cast_mul]
      ring
    have hcount_sq := hcount ((f S) ^ 2)
    have hsum :
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S))) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (f S) ^ 2 - f S * f (swapSlice (n := 2 * n) (r := n) a b S) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b <;> simp [hab]
      ring
    have hsplit :
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (f S) ^ 2 - f S * f (swapSlice (n := 2 * n) (r := n) a b S)) =
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else (f S) ^ 2) -
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              f S * f (swapSlice (n := 2 * n) (r := n) a b S) := by
      have hguard (a b : Fin (2 * n)) :
          (if a = b then 0 else (f S) ^ 2 - f S *
            f (swapSlice (n := 2 * n) (r := n) a b S)) =
            (if a = b then 0 else (f S) ^ 2) -
              (if a = b then 0 else f S *
                f (swapSlice (n := 2 * n) (r := n) a b S)) := by
        by_cases hab : a = b <;> simp [hab]
      simp_rw [hguard]
      simp_rw [Finset.sum_sub_distrib]
    have hcount_sq_d :
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else (f S) ^ 2) =
          d * (f S) ^ 2 := by
      simpa [d] using hcount_sq
    have hmul :
        (∑ a : Fin (2 * n), f S *
          (∑ b : Fin (2 * n), if a = b then 0 else
            f (swapSlice (n := 2 * n) (r := n) a b S))) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            f S * f (swapSlice (n := 2 * n) (r := n) a b S) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b <;> simp [hab]
    rw [hop]
    calc
      f S * (f S - (d⁻¹ * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else f (swapSlice (n := 2 * n) (r := n) a b S))) =
          d⁻¹ * (d * (f S) ^ 2 - f S *
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              f (swapSlice (n := 2 * n) (r := n) a b S)) := by
            field_simp [hd]
      _ = d⁻¹ * ((∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else (f S) ^ 2) -
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              f S * f (swapSlice (n := 2 * n) (r := n) a b S)) := by
            rw [← hcount_sq_d, Finset.mul_sum, hmul]
      _ = d⁻¹ * (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S))) := by
            rw [hsum, hsplit]
  unfold matchingAllTranspositionDirichlet
  change Probability.avg (fun S : Slice (2 * n) n =>
      f S * (f S - matchingAllTranspositionOp f S)) = _
  rw [show (fun S : Slice (2 * n) n =>
      f S * (f S - matchingAllTranspositionOp f S)) =
      (fun S => ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹ *
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S))) by
    funext S
    exact hpoint S]
  rw [Probability.avg_mul_left, Probability.avg_sum_comm]
  have hfold :
      (∑ a : Fin (2 * n), Probability.avg (fun S : Slice (2 * n) n =>
        ∑ b : Fin (2 * n), if a = b then 0 else
          f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S)))) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        Probability.avg (fun S : Slice (2 * n) n =>
          f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S))) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : a = b
    · simp [hab, Probability.avg]
    · simp [hab]
  rw [hfold]
  have hpair :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        Probability.avg (fun S : Slice (2 * n) n =>
          f S * (f S - f (swapSlice (n := 2 * n) (r := n) a b S)))) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
          (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact matchingAllTransposition_pairDirichlet_eq_half_swapSq f a b
  rw [hpair]

theorem matchingAllTranspositionDirichlet_eq_orderedSwapSq
    {N r : ℕ} (hN : 2 ≤ N) (f : Slice N r → ℝ) :
    matchingAllTranspositionDirichlet f =
      (((N : ℕ) * (N - 1 : ℕ) : ℝ)⁻¹) *
        ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
            (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2) := by
  classical
  have hNpos : 0 < N := by omega
  have hden : ((N : ℕ) * (N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.ne_of_gt hNpos)
      (Nat.ne_of_gt (show 0 < N - 1 by omega)))
  have hinner (a : Fin N) (c : ℝ) :
      (∑ b : Fin N, if a = b then 0 else c) =
        ((N - 1 : ℕ) : ℝ) * c := by
    have hdiag : (∑ b : Fin N, if a = b then c else 0) = c := by
      rw [show (fun b : Fin N => if a = b then c else 0) =
          (fun b => if b = a then c else 0) by
            funext b
            by_cases hab : a = b <;> simp [hab, eq_comm]]
      rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin N)) a]
      simp
    rw [show (fun b : Fin N => if a = b then 0 else c) =
        (fun b => c - if a = b then c else 0) by
          funext b
          by_cases hab : a = b <;> simp [hab]]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hdiag]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    ring
  have hpoint (S : Slice N r) :
      f S * (f S - matchingAllTranspositionOp f S) =
        ((N : ℕ) * (N - 1 : ℕ) : ℝ)⁻¹ *
          ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            f S * (f S - f (swapSlice (n := N) (r := r) a b S)) := by
    let d : ℝ := ((N : ℕ) * (N - 1 : ℕ) : ℝ)
    have hd : d ≠ 0 := by simpa [d] using hden
    have hop : matchingAllTranspositionOp f S =
        d⁻¹ * ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          f (swapSlice (n := N) (r := r) a b S) := by
      simp [d, matchingAllTranspositionOp, matchingAllTranspositionSum]
    have hcount (c : ℝ) :
        (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else c) = d * c := by
      rw [show (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else c) =
          ∑ a : Fin N, ((N - 1 : ℕ) : ℝ) * c by
            apply Finset.sum_congr rfl
            intro a ha
            exact hinner a c]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_fin]
      simp [d]
      ring
    have hcount_sq :
        (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else (f S) ^ 2) =
          d * (f S) ^ 2 := hcount ((f S) ^ 2)
    have hmul :
        (∑ a : Fin N, f S *
          (∑ b : Fin N, if a = b then 0 else
            f (swapSlice (n := N) (r := r) a b S))) =
          ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            f S * f (swapSlice (n := N) (r := r) a b S) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b <;> simp [hab]
    rw [hop]
    calc
      f S * (f S - (d⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else f (swapSlice (n := N) (r := r) a b S))) =
          d⁻¹ * (d * (f S) ^ 2 - f S *
            ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
              f (swapSlice (n := N) (r := r) a b S)) := by
            field_simp [hd]
      _ = d⁻¹ * ((∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else (f S) ^ 2) -
            ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
              f S * f (swapSlice (n := N) (r := r) a b S)) := by
            rw [← hcount_sq, Finset.mul_sum, hmul]
      _ = d⁻¹ * (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            f S * (f S - f (swapSlice (n := N) (r := r) a b S))) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
            ring
  unfold matchingAllTranspositionDirichlet
  change Probability.avg (fun S : Slice N r =>
      f S * (f S - matchingAllTranspositionOp f S)) = _
  rw [show (fun S : Slice N r =>
      f S * (f S - matchingAllTranspositionOp f S)) =
      (fun S => ((N : ℕ) * (N - 1 : ℕ) : ℝ)⁻¹ *
        ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          f S * (f S - f (swapSlice (n := N) (r := r) a b S))) by
    funext S
    exact hpoint S]
  rw [Probability.avg_mul_left, Probability.avg_sum_comm]
  have hfold :
      (∑ a : Fin N, Probability.avg (fun S : Slice N r =>
        ∑ b : Fin N, if a = b then 0 else
          f S * (f S - f (swapSlice (n := N) (r := r) a b S)))) =
      ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
        Probability.avg (fun S : Slice N r =>
          f S * (f S - f (swapSlice (n := N) (r := r) a b S))) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : a = b
    · simp [hab, Probability.avg]
    · simp [hab]
  rw [hfold]
  have hpair :
      (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
        Probability.avg (fun S : Slice N r =>
          f S * (f S - f (swapSlice (n := N) (r := r) a b S)))) =
      ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
          (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact matchingAllTransposition_pairDirichlet_eq_half_swapSq f a b
  rw [hpair]

theorem matchingAllTransposition_unorderedSwapSq_eq_dirichlet
    {N r : ℕ} (hN : 2 ≤ N) (f : Slice N r → ℝ) :
    (1 / (2 * (N : ℝ))) *
      (∑ a : Fin N, ∑ b : Fin N,
        if a < b then
          Probability.avg (fun S : Slice N r =>
            (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
        else 0) =
      (((N - 1 : ℕ) : ℝ) / 2) *
        matchingAllTranspositionDirichlet f := by
  classical
  let A : Fin N → Fin N → ℝ := fun a b =>
    Probability.avg (fun S : Slice N r =>
      (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
  let L : ℝ :=
    ∑ a : Fin N, ∑ b : Fin N, if a < b then A a b else 0
  let G : ℝ :=
    ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else (1 / 2 : ℝ) * A a b
  have hswap (a b : Fin N) :
      swapSlice (n := N) (r := r) a b =
        swapSlice (n := N) (r := r) b a := by
    funext S
    ext x
    simp [swapSlice, swapFinset, Finset.mem_image, Equiv.swap_comm]
  have hsym (a b : Fin N) : A a b = A b a := by
    dsimp [A]
    rw [hswap]
  have horient :
      (∑ a : Fin N, ∑ b : Fin N, if b < a then A a b else 0) = L := by
    dsimp [L]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h : a < b <;> simp [h, hsym]
  have hsplit :
      G =
        (1 / 2 : ℝ) * L +
          (1 / 2 : ℝ) *
            (∑ a : Fin N, ∑ b : Fin N, if b < a then A a b else 0) := by
    let X : Fin N → Fin N → ℝ := fun a b => if a < b then A a b else 0
    let Y : Fin N → Fin N → ℝ := fun a b => if b < a then A a b else 0
    have hpoint (a b : Fin N) :
        (if a = b then 0 else (1 / 2 : ℝ) * A a b) =
          (1 / 2 : ℝ) * X a b + (1 / 2 : ℝ) * Y a b := by
      by_cases hlt : a < b
      · have hgt : ¬ b < a := not_lt_of_ge (le_of_lt hlt)
        have hne : a ≠ b := ne_of_lt hlt
        simp [X, Y, hlt, hgt, hne]
      · by_cases hgt : b < a
        · have hne : a ≠ b := ne_of_gt hgt
          simp [X, Y, hlt, hgt, hne]
        · have hab : a = b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          simp [X, Y, hab]
    calc
      G =
          ∑ a : Fin N, ∑ b : Fin N,
            ((1 / 2 : ℝ) * X a b + (1 / 2 : ℝ) * Y a b) := by
              dsimp [G]
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              exact hpoint a b
      _ = ∑ a : Fin N,
          ((∑ b : Fin N, (1 / 2 : ℝ) * X a b) +
            ∑ b : Fin N, (1 / 2 : ℝ) * Y a b) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_add_distrib]
      _ = ∑ a : Fin N,
          ((1 / 2 : ℝ) * (∑ b : Fin N, X a b) +
            (1 / 2 : ℝ) * (∑ b : Fin N, Y a b)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum, Finset.mul_sum]
      _ = (∑ a : Fin N, (1 / 2 : ℝ) * (∑ b : Fin N, X a b)) +
            (∑ a : Fin N, (1 / 2 : ℝ) * (∑ b : Fin N, Y a b)) := by
        rw [Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * (∑ a : Fin N, ∑ b : Fin N, X a b) +
            (1 / 2 : ℝ) * (∑ a : Fin N, ∑ b : Fin N, Y a b) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / 2 : ℝ) * L +
            (1 / 2 : ℝ) *
              (∑ a : Fin N, ∑ b : Fin N, if b < a then A a b else 0) := by
        rfl
  have hG : G = L := by
    rw [hsplit, horient]
    ring
  have hNpos : 0 < N := by omega
  have hNmone : 0 < N - 1 := by omega
  have hden : ((N : ℕ) * (N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.ne_of_gt hNpos) (Nat.ne_of_gt hNmone))
  calc
    (1 / (2 * (N : ℝ))) *
        (∑ a : Fin N, ∑ b : Fin N,
          if a < b then
            Probability.avg (fun S : Slice N r =>
              (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
          else 0) =
        (1 / (2 * (N : ℝ))) * L := by
      rfl
    _ = (((N - 1 : ℕ) : ℝ) / 2) *
        (((N : ℕ) * (N - 1 : ℕ) : ℝ)⁻¹ * G) := by
      rw [hG]
      field_simp [hden]
    _ = (((N - 1 : ℕ) : ℝ) / 2) *
        matchingAllTranspositionDirichlet f := by
      rw [matchingAllTranspositionDirichlet_eq_orderedSwapSq hN f]

theorem matchingBalancedSlice_orderedSquareSum_eq_twoCrossFiberRaw
    {n : ℕ} (f : Slice (2 * n) n → ℝ) :
    let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
      fun a b S =>
        (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
    let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
    let Rcross := ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a ∈ S.1 then
        if b ∉ S.1 then g a b S else 0
      else 0
    totalRaw = 2 * Rcross := by
  classical
  let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
    fun a b S =>
      (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
  let totalRaw : ℝ :=
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
  let Rcross : ℝ :=
    ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a ∈ S.1 then
        if b ∉ S.1 then g a b S else 0
      else 0
  change totalRaw = 2 * Rcross
  have hgsym (S : Slice (2 * n) n) (a b : Fin (2 * n)) :
      g a b S = g b a S := by
    dsimp [g]
    have hswap :
        swapSlice (n := 2 * n) (r := n) a b S =
          swapSlice (n := 2 * n) (r := n) b a S := by
      ext x
      simp [swapSlice, swapFinset, Finset.mem_image, Equiv.swap_comm]
    rw [hswap]
  have hzero_mem (S : Slice (2 * n) n) (a b : Fin (2 * n))
      (ha : a ∈ S.1) (hb : b ∈ S.1) : g a b S = 0 := by
    dsimp [g]
    rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S a b ha hb]
    ring
  have hzero_nmem (S : Slice (2 * n) n) (a b : Fin (2 * n))
      (ha : a ∉ S.1) (hb : b ∉ S.1) : g a b S = 0 := by
    dsimp [g]
    rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S a b ha hb]
    ring
  have hsplitPoint (S : Slice (2 * n) n) (a b : Fin (2 * n)) :
      (if a = b then 0 else g a b S) =
        (if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
          (if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) := by
    by_cases hab : a = b
    · subst b
      by_cases ha : a ∈ S.1 <;> simp [ha]
    · by_cases ha : a ∈ S.1
      · by_cases hb : b ∈ S.1
        · rw [hzero_mem S a b ha hb]
          simp [ha, hb]
        · simp [ha, hb, hab]
      · by_cases hb : b ∈ S.1
        · simp [ha, hb, hab]
        · rw [hzero_nmem S a b ha hb]
          simp [ha, hb]
  have hsplit (S : Slice (2 * n) n) :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a = b then 0 else g a b S) =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) := by
    calc
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else g a b S) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            ((if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
              (if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hsplitPoint S a b
      _ = ∑ a : Fin (2 * n),
          ((∑ b : Fin (2 * n),
            if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
           (∑ b : Fin (2 * n),
            if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_add_distrib]
      _ = _ := by
        rw [Finset.sum_add_distrib]
  have hreverse (S : Slice (2 * n) n) :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases haS : a ∈ S.1 <;> by_cases hbS : b ∈ S.1
    · simp [haS, hbS]
    · simp [haS, hbS, hgsym S b a]
    · simp [haS, hbS]
    · simp [haS, hbS]
  have hpairState (S : Slice (2 * n) n) :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a = b then 0 else g a b S) =
        2 * (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) := by
    rw [hsplit S, hreverse S]
    ring
  have hrawPull :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) =
      ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        if a = b then 0 else g a b S := by
    calc
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) =
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), ∑ S : Slice (2 * n) n,
            if a = b then 0 else g a b S := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin (2 * n), ∑ S : Slice (2 * n) n, ∑ b : Fin (2 * n),
          if a = b then 0 else g a b S := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else g a b S := by
        rw [Finset.sum_comm]
  calc
    totalRaw =
        ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else g a b S := by
      dsimp [totalRaw]
      exact hrawPull
    _ = ∑ S : Slice (2 * n) n, 2 *
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact hpairState S
    _ = 2 * Rcross := by
      dsimp [Rcross]
      rw [Finset.mul_sum]

/-- The sum over all ordered transpositions of the squared differences of `f` is twice the sum
over crossing pairs (one coordinate in `S`, the other outside), for every slice `Slice N r`. This
reindexing is used in the two-urn induction. -/

theorem matchingSlice_orderedSquareSum_eq_twoCrossFiberRaw
    {N r : ℕ} (f : Slice N r → ℝ) :
    let g : Fin N → Fin N → Slice N r → ℝ :=
      fun a b S =>
        (f S - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) ^ 2
    let totalRaw := ∑ a : Fin N, ∑ b : Fin N,
      if a = b then 0 else ∑ S : Slice N r, g a b S
    let Rcross := ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
      if a ∈ S.1 then
        if b ∉ S.1 then g a b S else 0
      else 0
    totalRaw = 2 * Rcross := by
  classical
  let g : Fin N → Fin N → Slice N r → ℝ :=
    fun a b S =>
      (f S - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) ^ 2
  let totalRaw : ℝ :=
    ∑ a : Fin N, ∑ b : Fin N,
      if a = b then 0 else ∑ S : Slice N r, g a b S
  let Rcross : ℝ :=
    ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
      if a ∈ S.1 then
        if b ∉ S.1 then g a b S else 0
      else 0
  change totalRaw = 2 * Rcross
  have hgsym (S : Slice N r) (a b : Fin N) :
      g a b S = g b a S := by
    dsimp [g]
    have hswap :
        _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S =
          _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) b a S := by
      ext x
      simp [_root_.Slice.YoungBasis.swapSlice, _root_.Slice.YoungBasis.swapFinset,
        Finset.mem_image, Equiv.swap_comm]
    rw [hswap]
  have hzero_mem (S : Slice N r) (a b : Fin N)
      (ha : a ∈ S.1) (hb : b ∈ S.1) : g a b S = 0 := by
    dsimp [g]
    rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S a b ha hb]
    ring
  have hzero_nmem (S : Slice N r) (a b : Fin N)
      (ha : a ∉ S.1) (hb : b ∉ S.1) : g a b S = 0 := by
    dsimp [g]
    rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S a b ha hb]
    ring
  have hsplitPoint (S : Slice N r) (a b : Fin N) :
      (if a = b then 0 else g a b S) =
        (if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
          (if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) := by
    by_cases hab : a = b
    · subst b
      by_cases ha : a ∈ S.1 <;> simp [ha]
    · by_cases ha : a ∈ S.1
      · by_cases hb : b ∈ S.1
        · rw [hzero_mem S a b ha hb]
          simp [ha, hb]
        · simp [ha, hb, hab]
      · by_cases hb : b ∈ S.1
        · simp [ha, hb, hab]
        · rw [hzero_nmem S a b ha hb]
          simp [ha, hb]
  have hsplit (S : Slice N r) :
      (∑ a : Fin N, ∑ b : Fin N,
        if a = b then 0 else g a b S) =
        (∑ a : Fin N, ∑ b : Fin N,
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
          (∑ a : Fin N, ∑ b : Fin N,
            if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) := by
    calc
      (∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else g a b S) =
          ∑ a : Fin N, ∑ b : Fin N,
            ((if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
              (if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        exact hsplitPoint S a b
      _ = ∑ a : Fin N,
          ((∑ b : Fin N,
            if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) +
           (∑ b : Fin N,
            if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_add_distrib]
      _ = _ := by
        rw [Finset.sum_add_distrib]
  have hreverse (S : Slice N r) :
      (∑ a : Fin N, ∑ b : Fin N,
        if a ∉ S.1 then if b ∈ S.1 then g a b S else 0 else 0) =
      ∑ a : Fin N, ∑ b : Fin N,
        if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    by_cases haS : a ∈ S.1 <;> by_cases hbS : b ∈ S.1
    · simp [haS, hbS]
    · simp [haS, hbS, hgsym S b a]
    · simp [haS, hbS]
    · simp [haS, hbS]
  have hpairState (S : Slice N r) :
      (∑ a : Fin N, ∑ b : Fin N,
        if a = b then 0 else g a b S) =
        2 * (∑ a : Fin N, ∑ b : Fin N,
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) := by
    rw [hsplit S, hreverse S]
    ring
  have hrawPull :
      (∑ a : Fin N, ∑ b : Fin N,
        if a = b then 0 else ∑ S : Slice N r, g a b S) =
      ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
        if a = b then 0 else g a b S := by
    calc
      (∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else ∑ S : Slice N r, g a b S) =
          ∑ a : Fin N, ∑ b : Fin N, ∑ S : Slice N r,
            if a = b then 0 else g a b S := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin N, ∑ S : Slice N r, ∑ b : Fin N,
          if a = b then 0 else g a b S := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.sum_comm]
      _ = ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else g a b S := by
        rw [Finset.sum_comm]
  calc
    totalRaw =
        ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else g a b S := by
      dsimp [totalRaw]
      exact hrawPull
    _ = ∑ S : Slice N r, 2 *
        (∑ a : Fin N, ∑ b : Fin N,
          if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact hpairState S
    _ = 2 * Rcross := by
      dsimp [Rcross]
      rw [Finset.mul_sum]

/-- For one transposition `(i a)`, the total squared difference `Σ_S (f S - f (S^{(i a)}))²` is
twice its part over `S` with `i ∈ S` and `a ∉ S`, by the involution `S ↦ S^{(i a)}`. -/

theorem matchingSlice_pairCross_eq_twoPresentAbsent
    {N r : ℕ} (i a : Fin N) (f : Slice N r → ℝ) :
    (∑ S : Slice N r,
      (f S - f (_root_.Slice.YoungBasis.swapSlice i a S)) ^ 2) =
      2 * (∑ S : Slice N r, if i ∈ S.1 then
        if a ∉ S.1 then
          (f S - f (_root_.Slice.YoungBasis.swapSlice i a S)) ^ 2 else 0
        else 0) := by
  classical
  let Q : Slice N r → ℝ := fun S =>
    (f S - f (_root_.Slice.YoungBasis.swapSlice i a S)) ^ 2
  have hstate :
      (∑ S : Slice N r, if i ∉ S.1 then Q S else 0) =
      ∑ S : Slice N r, if i ∈ S.1 then Q S else 0 := by
    let e : Slice N r ≃ Slice N r :=
      Function.Involutive.toPerm (_root_.Slice.YoungBasis.swapSlice i a)
        (_root_.Slice.YoungBasis.swapSlice_involutive i a)
    have hQ (S : Slice N r) :
        Q (_root_.Slice.YoungBasis.swapSlice i a S) = Q S := by
      dsimp [Q]
      rw [_root_.Slice.YoungBasis.swapSlice_involutive i a S]
      have hswap :
          _root_.Slice.YoungBasis.swapSlice i a S =
            _root_.Slice.YoungBasis.swapSlice a i S := by
        ext x
        simp [_root_.Slice.YoungBasis.swapSlice, _root_.Slice.YoungBasis.swapFinset,
          Finset.mem_image, Equiv.swap_comm]
      rw [hswap]
      ring
    apply Fintype.sum_equiv e
    intro S
    change (if i ∉ S.1 then Q S else 0) =
      if i ∈ (_root_.Slice.YoungBasis.swapSlice i a S).1 then
        Q (_root_.Slice.YoungBasis.swapSlice i a S) else 0
    by_cases hi : i ∈ S.1
    · by_cases ha : a ∈ S.1
      · have hiaS : i ∈ (_root_.Slice.YoungBasis.swapSlice i a S).1 := by
          rw [_root_.Slice.YoungBasis.swapSlice_val]
          exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i a S.1).mpr ha
        have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S i a hi ha]
          ring
        simp [hi, ha, hQ, hz]
      · have hiaS : i ∉ (_root_.Slice.YoungBasis.swapSlice i a S).1 := by
          intro h
          apply ha
          rw [_root_.Slice.YoungBasis.swapSlice_val] at h
          exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i a S.1).mp h
        simp [hi, ha]
    · by_cases ha : a ∈ S.1
      · have hiaS : i ∈ (_root_.Slice.YoungBasis.swapSlice i a S).1 := by
          rw [_root_.Slice.YoungBasis.swapSlice_val]
          exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i a S.1).mpr ha
        simp [hi, ha, hQ]
      · have hiaS : i ∉ (_root_.Slice.YoungBasis.swapSlice i a S).1 := by
          intro h
          apply ha
          rw [_root_.Slice.YoungBasis.swapSlice_val] at h
          exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i a S.1).mp h
        have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S i a hi ha]
          ring
        simp [hi, ha, hz]
  have hsplitPoint (S : Slice N r) :
      Q S =
        (if i ∈ S.1 then if a ∉ S.1 then Q S else 0 else 0) +
          (if i ∉ S.1 then if a ∈ S.1 then Q S else 0 else 0) := by
    by_cases hi : i ∈ S.1
    · by_cases ha : a ∈ S.1
      · have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S i a hi ha]
          ring
        simp [hi, ha, hz]
      · simp [hi, ha]
    · by_cases ha : a ∈ S.1
      · simp [hi, ha]
      · have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S i a hi ha]
          ring
        simp [hi, ha, hz]
  have hsplit :
      (∑ S : Slice N r, Q S) =
        (∑ S : Slice N r, if i ∈ S.1 then
          if a ∉ S.1 then Q S else 0 else 0) +
        (∑ S : Slice N r, if i ∉ S.1 then
          if a ∈ S.1 then Q S else 0 else 0) := by
    calc
      _ = ∑ S : Slice N r,
          ((if i ∈ S.1 then if a ∉ S.1 then Q S else 0 else 0) +
            (if i ∉ S.1 then if a ∈ S.1 then Q S else 0 else 0)) := by
        apply Finset.sum_congr rfl
        intro S hS
        exact hsplitPoint S
      _ = _ := by rw [← Finset.sum_add_distrib]
  have hzero_absent :
      (∑ S : Slice N r, if i ∉ S.1 then Q S else 0) =
        ∑ S : Slice N r, if i ∉ S.1 then
          if a ∈ S.1 then Q S else 0 else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hi : i ∈ S.1
    · simp [hi]
    · by_cases ha : a ∈ S.1
      · simp [hi, ha]
      · have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S i a hi ha]
          ring
        simp [hi, ha, hz]
  have hzero_present :
      (∑ S : Slice N r, if i ∈ S.1 then Q S else 0) =
        ∑ S : Slice N r, if i ∈ S.1 then
          if a ∉ S.1 then Q S else 0 else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    by_cases hi : i ∈ S.1
    · by_cases ha : a ∈ S.1
      · have hz : Q S = 0 := by
          dsimp [Q]
          rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S i a hi ha]
          ring
        simp [hi, ha, hz]
      · simp [hi, ha]
    · simp [hi]
  have hreverse :
      (∑ S : Slice N r, if i ∉ S.1 then
        if a ∈ S.1 then Q S else 0 else 0) =
      ∑ S : Slice N r, if i ∈ S.1 then
        if a ∉ S.1 then Q S else 0 else 0 := by
    rw [← hzero_absent, hstate, hzero_present]
  rw [hsplit, hreverse]
  ring

/-- At a fixed coordinate `i`, the full sum of squared differences over ordered transpositions
splits into the pairs avoiding `i` and the crossing fiber at `i`, which carries the weight
`4 r (N - r) / N`. -/

theorem matchingSlice_fixedCoordinate_touchSplit
    {N r : ℕ} (hr : 0 < r) (hrN : r < N)
    (i : Fin N) (f : Slice N r → ℝ) :
    let pType : Type := {S : Slice N r // i ∈ S.1}
    let sigmaType : Type := Σ S : pType, {j : Fin N // j ∉ S.1.1}
    let H : ℝ := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
      (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice i z.2.1 z.1.1)) ^ 2)
    let G : Fin N → Fin N → ℝ := fun a b =>
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
        (f S - f (_root_.Slice.YoungBasis.swapSlice a b S)) ^ 2)
    let Ravoid : ℝ := ∑ a : Fin N, ∑ b : Fin N,
      if a = i ∨ b = i then 0 else if a = b then 0 else G a b
    let Rfull : ℝ := ∑ a : Fin N, ∑ b : Fin N,
      if a = b then 0 else G a b
    Rfull = Ravoid +
      (4 * (r : ℝ) * ((N - r : ℕ) : ℝ) / (N : ℝ)) * H := by
  classical
  let pType : Type := {S : Slice N r // i ∈ S.1}
  let sigmaType : Type := Σ S : pType, {j : Fin N // j ∉ S.1.1}
  let H : ℝ := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
    (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice i z.2.1 z.1.1)) ^ 2)
  let G : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      (f S - f (_root_.Slice.YoungBasis.swapSlice a b S)) ^ 2)
  let Ravoid : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = i ∨ b = i then 0 else if a = b then 0 else G a b
  let Rfull : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = b then 0 else G a b
  change Rfull = Ravoid +
    (4 * (r : ℝ) * ((N - r : ℕ) : ℝ) / (N : ℝ)) * H
  have hLpos : 0 < (Fintype.card (Slice N r) : ℝ) := by
    exact_mod_cast _root_.Slice.card_slice_pos (le_of_lt hrN)
  have hL0 : (Fintype.card (Slice N r) : ℝ) ≠ 0 := ne_of_gt hLpos
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N by omega))
  have hPcard : (Fintype.card pType : ℝ) =
      ((r : ℝ) / (N : ℝ)) * (Fintype.card (Slice N r) : ℝ) := by
    dsimp [pType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total hr
      (le_of_lt hrN) i
  have hPpos : 0 < Fintype.card pType := by
    have h : (0 : ℝ) < Fintype.card pType := by
      rw [hPcard]
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    exact_mod_cast h
  have hnr0 : ((N - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N - r by omega))
  have hcardj (S : pType) :
      Fintype.card {j : Fin N // j ∉ S.1.1} = N - r := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin N => j ∉ S.1.1)) =
          (Finset.univ : Finset (Fin N)) \ S.1.1 := by
      ext j
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Slice.card_coe]
  have hpTypeNonempty : Nonempty pType := Fintype.card_pos_iff.mp hPpos
  let Q : Fin N → Fin N → Slice N r → ℝ := fun a b S =>
    (f S - f (_root_.Slice.YoungBasis.swapSlice a b S)) ^ 2
  have hSigma :
      Probability.avg (fun z : sigmaType => Q i z.2.1 z.1.1) =
        (∑ S : pType, (∑ j : {j : Fin N // j ∉ S.1.1},
          Q i j.1 S.1) / ((N - r : ℕ) : ℝ)) /
            (Fintype.card pType : ℝ) := by
    have h := (@Probability.avg_sigma_eq_avg_avg_of_card_eq pType inferInstance
      hpTypeNonempty)
      (fiberCard := N - r) (hcard := hcardj) (hcardPos := by omega)
      (f := fun S j => Q i j.1 S.1)
    rw [h]
    unfold Probability.avg
    simp_rw [hcardj]
  have hSigma' :
      Probability.avg (fun z : sigmaType => Q i z.2.1 z.1.1) =
        (∑ S : pType, ∑ j : {j : Fin N // j ∉ S.1.1},
          Q i j.1 S.1) /
          (((N - r : ℕ) : ℝ) * (Fintype.card pType : ℝ)) := by
    rw [hSigma]
    simp only [Finset.sum_div]
    field_simp [hL0, hnr0]
  have hC :
      (∑ S : pType, ∑ j : {j : Fin N // j ∉ S.1.1},
        Q i j.1 S.1) =
      (2 : ℝ) * (Fintype.card pType : ℝ) * ((N - r : ℕ) : ℝ) * H := by
    calc
      _ = (Fintype.card pType : ℝ) * ((N - r : ℕ) : ℝ) *
          Probability.avg (fun z : sigmaType => Q i z.2.1 z.1.1) := by
            rw [hSigma']
            field_simp [hL0, hnr0]
      _ = _ := by
        dsimp [H]
        ring
  have hpair (a : Fin N) :
      (∑ S : Slice N r, Q i a S) =
        2 * (∑ S : Slice N r, if i ∈ S.1 then
          if a ∉ S.1 then Q i a S else 0 else 0) := by
    simpa [Q] using matchingSlice_pairCross_eq_twoPresentAbsent i a f
  have hcross_full :
      (∑ S : Slice N r, if i ∈ S.1 then
          ∑ a : Fin N, if a ∉ S.1 then Q i a S else 0 else 0) =
        ∑ S : pType, ∑ a : Fin N,
          if a ∉ S.1.1 then Q i a S.1 else 0 := by
    dsimp [pType]
    simpa using
      (_root_.Slice.sum_subtype_eq_sum_dite
        (Q := fun S : Slice N r => i ∈ S.1)
        (f := fun S : {S : Slice N r // i ∈ S.1} =>
          ∑ a : Fin N, if a ∉ S.1.1 then Q i a S.1 else 0)).symm
  have hcross_inner :
      (∑ S : pType, ∑ a : Fin N,
          if a ∉ S.1.1 then Q i a S.1 else 0) =
        ∑ S : pType, ∑ a : {a : Fin N // a ∉ S.1.1}, Q i a.1 S.1 := by
    apply Finset.sum_congr rfl
    intro S hS
    symm
    simpa using
      (_root_.Slice.sum_subtype_eq_sum_dite
        (Q := fun a : Fin N => a ∉ S.1.1)
        (f := fun a : {a : Fin N // a ∉ S.1.1} => Q i a.1 S.1))
  have hcross :
      (∑ S : Slice N r, if i ∈ S.1 then
          ∑ a : Fin N, if a ∉ S.1 then Q i a S else 0 else 0) =
        ∑ S : pType, ∑ a : {a : Fin N // a ∉ S.1.1}, Q i a.1 S.1 :=
    hcross_full.trans hcross_inner
  have hsum_cross :
      (∑ a : Fin N, if a = i then 0 else ∑ S : Slice N r, Q i a S) =
        2 * (∑ S : pType, ∑ a : {a : Fin N // a ∉ S.1.1},
          Q i a.1 S.1) := by
    have hpair_sum :
        (∑ a : Fin N, if a = i then 0 else
          2 * (∑ S : Slice N r, if i ∈ S.1 then
            if a ∉ S.1 then Q i a S else 0 else 0)) =
          2 * (∑ a : Fin N, if a = i then 0 else
            ∑ S : Slice N r, if i ∈ S.1 then
              if a ∉ S.1 then Q i a S else 0 else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i <;> simp [hai]
    have hclean (S : Slice N r) (a : Fin N) :
        (if a = i then 0 else if i ∈ S.1 then
          if a ∉ S.1 then Q i a S else 0 else 0) =
          if i ∈ S.1 then if a ∉ S.1 then Q i a S else 0 else 0 := by
      by_cases hiS : i ∈ S.1
      · by_cases hai : a = i <;> simp [hiS, hai]
      · simp [hiS]
    have hdistribute :
        (∑ a : Fin N, if a = i then 0 else
          ∑ S : Slice N r, if i ∈ S.1 then
            if a ∉ S.1 then Q i a S else 0 else 0) =
          ∑ a : Fin N, ∑ S : Slice N r, if a = i then 0 else
            if i ∈ S.1 then if a ∉ S.1 then Q i a S else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i <;> simp [hai]
    have hreorder :
        (∑ a : Fin N, ∑ S : Slice N r, if a = i then 0 else
            if i ∈ S.1 then if a ∉ S.1 then Q i a S else 0 else 0) =
          ∑ S : Slice N r, if i ∈ S.1 then
            ∑ a : Fin N, if a ∉ S.1 then Q i a S else 0 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hiS : i ∈ S.1
      · simp only [hiS, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hai : a = i
        · simp [hai, hiS]
        · simp [hai]
      · simp [hiS]
    calc
      _ = ∑ a : Fin N, if a = i then 0 else
          2 * (∑ S : Slice N r, if i ∈ S.1 then
            if a ∉ S.1 then Q i a S else 0 else 0) := by
              apply Finset.sum_congr rfl
              intro a ha
              by_cases hai : a = i
              · simp [hai]
              · simp only [hai, ↓reduceIte]
                rw [hpair a]
      _ = 2 * (∑ a : Fin N, if a = i then 0 else
          ∑ S : Slice N r, if i ∈ S.1 then
            if a ∉ S.1 then Q i a S else 0 else 0) := hpair_sum
      _ = 2 * (∑ a : Fin N, ∑ S : Slice N r, if a = i then 0 else
          if i ∈ S.1 then if a ∉ S.1 then Q i a S else 0 else 0) := by
            rw [hdistribute]
      _ = 2 * (∑ S : Slice N r, if i ∈ S.1 then
          ∑ a : Fin N, if a ∉ S.1 then Q i a S else 0 else 0) := by
            rw [hreorder]
      _ = 2 * (∑ S : pType, ∑ a : {a : Fin N // a ∉ S.1.1},
          Q i a.1 S.1) := by
            rw [hcross]
  have hforward :
      (∑ a : Fin N, if a = i then 0 else G i a) =
        (∑ S : pType, ∑ j : {j : Fin N // j ∉ S.1.1},
          Q i j.1 S.1) / (Fintype.card (Slice N r) : ℝ) := by
    dsimp [G]
    unfold Probability.avg
    calc
      _ = (1 / (2 * (Fintype.card (Slice N r) : ℝ))) *
            (∑ a : Fin N, if a = i then 0 else
              ∑ S : Slice N r, Q i a S) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            by_cases hai : a = i <;> simp [hai]
            field_simp [hL0]
            ring
      _ = (1 / (Fintype.card (Slice N r) : ℝ)) *
            (∑ S : pType, ∑ j : {j : Fin N // j ∉ S.1.1},
              Q i j.1 S.1) := by
            rw [hsum_cross]
            ring
      _ = _ := by ring
  have hGsym (a b : Fin N) : G a b = G b a := by
    dsimp [G]
    apply congrArg
      (fun h : Slice N r → ℝ => (1 / 2 : ℝ) * Probability.avg h)
    funext S
    have hswap :
        _root_.Slice.YoungBasis.swapSlice a b S =
          _root_.Slice.YoungBasis.swapSlice b a S := by
      ext x
      simp [_root_.Slice.YoungBasis.swapSlice, _root_.Slice.YoungBasis.swapFinset,
        Finset.mem_image, Equiv.swap_comm]
    rw [hswap]
  have htouch :
      (∑ a : Fin N, ∑ b : Fin N,
        if a = i ∨ b = i then if a = b then 0 else G a b else 0) =
        2 * (∑ a : Fin N, if a = i then 0 else G i a) := by
    have hrow :
        (∑ a : Fin N, ∑ b : Fin N,
          if a = i then if a = b then 0 else G a b else 0) =
          ∑ b : Fin N, if i = b then 0 else G i b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_ite_eq']
      simp
    have hcol :
        (∑ a : Fin N, ∑ b : Fin N,
          if b = i then if a = b then 0 else G a b else 0) =
          ∑ a : Fin N, if a = i then 0 else G a i := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_ite_eq']
      simp [eq_comm]
    have hpoint (a b : Fin N) :
        (if a = i ∨ b = i then if a = b then 0 else G a b else 0) =
          (if a = i then if a = b then 0 else G a b else 0) +
            (if b = i then if a = b then 0 else G a b else 0) := by
      by_cases hai : a = i <;> by_cases hbi : b = i <;>
        simp [hai, hbi]
    have hreverse :
        (∑ a : Fin N, if a = i then 0 else G a i) =
          ∑ a : Fin N, if a = i then 0 else G i a := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i <;> simp [hai, hGsym]
    have hdiag :
        (∑ b : Fin N, if i = b then 0 else G i b) =
          ∑ a : Fin N, if a = i then 0 else G i a := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i
      · simp [hai]
      · have hia : i ≠ a := by
          intro h
          exact hai h.symm
        simp [hai, hia]
    calc
      _ = (∑ a : Fin N, ∑ b : Fin N,
          ((if a = i then if a = b then 0 else G a b else 0) +
            (if b = i then if a = b then 0 else G a b else 0))) := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          exact hpoint a b
      _ = (∑ a : Fin N, ∑ b : Fin N,
          if a = i then if a = b then 0 else G a b else 0) +
          (∑ a : Fin N, ∑ b : Fin N,
            if b = i then if a = b then 0 else G a b else 0) := by
          calc
            _ = ∑ a : Fin N,
                ((∑ b : Fin N, if a = i then if a = b then 0 else G a b else 0) +
                  (∑ b : Fin N, if b = i then if a = b then 0 else G a b else 0)) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [Finset.sum_add_distrib]
            _ = _ := by rw [Finset.sum_add_distrib]
      _ = (∑ b : Fin N, if i = b then 0 else G i b) +
          (∑ a : Fin N, if a = i then 0 else G a i) := by
          rw [hrow, hcol]
      _ = 2 * (∑ a : Fin N, if a = i then 0 else G i a) := by
          rw [hdiag, hreverse]
          ring
  have hsplit :
      Rfull = Ravoid +
        (∑ a : Fin N, ∑ b : Fin N,
          if a = i ∨ b = i then if a = b then 0 else G a b else 0) := by
    dsimp [Rfull, Ravoid]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha'
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb'
    by_cases htouch' : a = i ∨ b = i
    · by_cases hab : a = b <;> simp [htouch', hab]
    · simp [htouch']
  rw [hsplit, htouch, hforward, hC, hPcard]
  field_simp [hL0, hN0, hnr0]
  ring

/-- The crossing squared differences at `i`, averaged over a uniform coordinate `i`, equal
`N (N - 1) / (2 r (N - r))` times the all-transposition Dirichlet form. This is the
coordinate-fiber step of the two-urn induction, before the child entropies are estimated. -/

theorem matchingSlice_crossFiber_avg_diff_sq_avg_coord_eq_dirichlet
    {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) :
    let pType : Fin N → Type := fun i =>
      {S : Slice N r // i ∈ S.1}
    let sigmaType : (i : Fin N) → Type := fun i =>
      Σ S : pType i, {j : Fin N // j ∉ S.1.1}
    let H : Fin N → ℝ := fun i =>
      (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType i =>
        (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
          i z.2.1 z.1.1)) ^ 2)
    (1 / (N : ℝ)) * ∑ i : Fin N, H i =
      (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
        (2 * (r : ℝ) * ((N - r : ℕ) : ℝ))) *
        matchingAllTranspositionDirichlet f := by
  classical
  let pType : Fin N → Type := fun i =>
    {S : Slice N r // i ∈ S.1}
  let sigmaType : (i : Fin N) → Type := fun i =>
    Σ S : pType i, {j : Fin N // j ∉ S.1.1}
  let H : Fin N → ℝ := fun i =>
    (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType i =>
      (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
        i z.2.1 z.1.1)) ^ 2)
  let R : Fin N → ℝ := fun i =>
    ∑ S : pType i, ∑ b : Fin N,
      if b ∉ S.1.1 then
        (f S.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
          i b S.1)) ^ 2 else 0
  let g : Fin N → Fin N → Slice N r → ℝ := fun a b S =>
    (f S - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S)) ^ 2
  change (1 / (N : ℝ)) * ∑ i : Fin N, H i =
      (((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
        (2 * (r : ℝ) * ((N - r : ℕ) : ℝ))) *
        matchingAllTranspositionDirichlet f
  have hcardj (i : Fin N) (S : pType i) :
      Fintype.card {j : Fin N // j ∉ S.1.1} = N - r := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin N => j ∉ S.1.1)) =
          (Finset.univ : Finset (Fin N)) \ S.1.1 := by
      ext j
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Slice.card_coe]
  have hcardP (i : Fin N) :
      (Fintype.card (pType i) : ℝ) =
        ((r : ℝ) / (N : ℝ)) *
          (Fintype.card (Slice N r) : ℝ) := by
    dsimp [pType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total
      hr (le_of_lt hrN) i
  have hPpos (i : Fin N) : 0 < Fintype.card (pType i) := by
    have h : (0 : ℝ) < Fintype.card (pType i) := by
      rw [hcardP i]
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hcard' : (0 : ℝ) < Fintype.card (Slice N r) := by
        exact_mod_cast _root_.Slice.card_slice_pos (le_of_lt hrN)
      positivity
    exact_mod_cast h
  have hHi (i : Fin N) :
      H i = R i /
        (((N - r : ℕ) : ℝ) * 2 * (Fintype.card (pType i) : ℝ)) := by
    let x : sigmaType i → ℝ := fun z =>
      (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
        i z.2.1 z.1.1)) ^ 2
    have hPnonempty : Nonempty (pType i) :=
      Fintype.card_pos_iff.mp (hPpos i)
    have hSigma :
        Probability.avg x =
          (∑ S : pType i,
            (∑ j : {j : Fin N // j ∉ S.1.1}, x ⟨S, j⟩) /
              ((N - r : ℕ) : ℝ)) /
            (Fintype.card (pType i) : ℝ) := by
      have h := (@Probability.avg_sigma_eq_avg_avg_of_card_eq (pType i) inferInstance
        hPnonempty)
        (fiberCard := N - r) (hcard := hcardj i) (hcardPos := by omega)
        (f := fun S j => x ⟨S, j⟩)
      rw [h]
      unfold Probability.avg
      simp_rw [hcardj i]
    have hSubtype :
        (∑ S : pType i,
          ∑ j : {j : Fin N // j ∉ S.1.1}, x ⟨S, j⟩) = R i := by
      apply Finset.sum_congr rfl
      intro S hS
      convert _root_.Slice.sum_subtype_eq_sum_dite
        (Q := fun j : Fin N => j ∉ S.1.1)
        (f := fun j =>
          (f S.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
            i j S.1)) ^ 2) using 1
      simp
    have houter :
        (∑ S : pType i,
          (∑ j : {j : Fin N // j ∉ S.1.1}, x ⟨S, j⟩) /
            ((N - r : ℕ) : ℝ)) =
        (∑ S : pType i,
          ∑ j : {j : Fin N // j ∉ S.1.1}, x ⟨S, j⟩) /
          ((N - r : ℕ) : ℝ) := by
      rw [Finset.sum_div]
    rw [show H i = (1 / 2 : ℝ) * Probability.avg x by
      rfl, hSigma, houter, hSubtype]
    have hNr0 : ((N - r : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (show 0 < N - r by omega))
    have hP0 : (Fintype.card (pType i) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hPpos i))
    field_simp [hNr0, hP0]
  have hL0 : (Fintype.card (Slice N r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (_root_.Slice.card_slice_pos (le_of_lt hrN)))
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNr0 : ((N - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N - r by omega))
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hsumH :
      (∑ i : Fin N, H i) =
        (N : ℝ) / (2 * (r : ℝ) * ((N - r : ℕ) : ℝ)) *
          ((∑ i : Fin N, R i) /
            (Fintype.card (Slice N r) : ℝ)) := by
    calc
      (∑ i : Fin N, H i) =
          ∑ i : Fin N,
            R i /
              (((N - r : ℕ) : ℝ) * 2 *
                (Fintype.card (pType i) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hHi i
      _ = ∑ i : Fin N,
          R i /
            (((N - r : ℕ) : ℝ) * 2 *
              (((r : ℝ) / (N : ℝ)) *
                (Fintype.card (Slice N r) : ℝ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcardP i]
      _ = (N : ℝ) / (2 * (r : ℝ) * ((N - r : ℕ) : ℝ)) *
          ((∑ i : Fin N, R i) /
            (Fintype.card (Slice N r) : ℝ)) := by
        rw [Finset.sum_div]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        field_simp [hN0, hr0, hNr0, hL0]
  have hRexpand (i : Fin N) :
      R i = ∑ S : Slice N r,
        if i ∈ S.1 then
          ∑ b : Fin N, if b ∉ S.1 then g i b S else 0
        else 0 := by
    dsimp [R, pType]
    convert _root_.Slice.sum_subtype_eq_sum_dite
      (Q := fun S : Slice N r => i ∈ S.1)
      (f := fun S : {S : Slice N r // i ∈ S.1} =>
        ∑ b : Fin N, if b ∉ S.1.1 then
          (f S.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
            i b S.1)) ^ 2 else 0) using 1
    simp [g]
  let Rcross : ℝ :=
    ∑ S : Slice N r, ∑ a : Fin N, ∑ b : Fin N,
      if a ∈ S.1 then if b ∉ S.1 then g a b S else 0 else 0
  have hsumR : (∑ i : Fin N, R i) = Rcross := by
    calc
      (∑ i : Fin N, R i) =
          ∑ i : Fin N, ∑ S : Slice N r,
            if i ∈ S.1 then
              ∑ b : Fin N, if b ∉ S.1 then g i b S else 0
            else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hRexpand]
      _ = ∑ S : Slice N r, ∑ i : Fin N,
            if i ∈ S.1 then
              ∑ b : Fin N, if b ∉ S.1 then g i b S else 0
            else 0 := by
        rw [Finset.sum_comm]
      _ = Rcross := by
        dsimp [Rcross]
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hmem : a ∈ S.1
        · simp [hmem]
        · simp [hmem]
  let totalRaw : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = b then 0 else ∑ S : Slice N r, g a b S
  have hraw : totalRaw = 2 * Rcross := by
    simpa [totalRaw, Rcross, g] using
      (matchingSlice_orderedSquareSum_eq_twoCrossFiberRaw f)
  let E : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r => g a b S)
  have hE : E = totalRaw /
      ((2 : ℝ) * (Fintype.card (Slice N r) : ℝ)) := by
    dsimp [E, totalRaw]
    simp only [Probability.avg]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_div]
    simp only [div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
      ring
  have hD :
      matchingAllTranspositionDirichlet f =
        (((N : ℕ) * (N - 1 : ℕ) : ℝ)⁻¹) * E := by
    simpa [E, g] using
      (matchingAllTranspositionDirichlet_eq_orderedSwapSq hN f)
  have hNm10 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N - 1 by omega))
  have hRcrossD :
      Rcross / (Fintype.card (Slice N r) : ℝ) =
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
    have hEcross : E = Rcross /
        (Fintype.card (Slice N r) : ℝ) := by
      rw [hE, hraw]
      field_simp [hL0]
    calc
      Rcross / (Fintype.card (Slice N r) : ℝ) = E := hEcross.symm
      _ = ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
        rw [hD]
        field_simp [hL0, hN0, hNm10]
  rw [hsumH, hsumR, hRcrossD]
  field_simp [hL0, hN0, hNr0, hr0]

set_option maxHeartbeats 800000 in
theorem matchingSlice_crossFiber_sqrt_diff_sq_le
    {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hrN : r < N)
    (i : Fin N) (f : Slice N r → ℝ) :
    let pType := {S : Slice N r // i ∈ S.1}
    let qType := {T : Slice N r // i ∉ T.1}
    let sigmaType := Σ S : pType, {j : Fin N // j ∉ S.1.1}
    let A := Probability.avg (fun S : pType => f S.1 ^ 2)
    let B := Probability.avg (fun T : qType => f T.1 ^ 2)
    (Real.sqrt A - Real.sqrt B) ^ 2 / 2 ≤
      (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
        (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
          i z.2.1 z.1.1)) ^ 2) := by
  classical
  dsimp
  let pType := {S : Slice N r // i ∈ S.1}
  let qType := {T : Slice N r // i ∉ T.1}
  let sigmaType := Σ S : pType, {j : Fin N // j ∉ S.1.1}
  let x : sigmaType → ℝ := fun z => f z.1.1
  let y : sigmaType → ℝ := fun z =>
    f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i z.2.1 z.1.1)
  change (Real.sqrt (Probability.avg (fun S : pType => f S.1 ^ 2)) -
      Real.sqrt (Probability.avg (fun T : qType => f T.1 ^ 2))) ^ 2 / 2 ≤
    (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
      (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
        i z.2.1 z.1.1)) ^ 2)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hNr0 : ((N - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N - r by omega))
  have hL0 : (Fintype.card (Slice N r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (_root_.Slice.card_slice_pos (le_of_lt hrN)))
  have hPcard :
      (Fintype.card pType : ℝ) =
        ((r : ℝ) / (N : ℝ)) * (Fintype.card (Slice N r) : ℝ) := by
    dsimp [pType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total hr
      (le_of_lt hrN) i
  have hQcard :
      (Fintype.card qType : ℝ) =
        (((N - r : ℕ) : ℝ) / (N : ℝ)) *
          (Fintype.card (Slice N r) : ℝ) := by
    dsimp [qType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_without_coord_eq_prob_times_total hr
      (le_of_lt hrN) i
  have hPpos : 0 < Fintype.card pType := by
    have h : (0 : ℝ) < Fintype.card pType := by
      rw [hPcard]
      have hrr : (0 : ℝ) < r := by exact_mod_cast hr
      positivity
    exact_mod_cast h
  have hQpos : 0 < Fintype.card qType := by
    have h : (0 : ℝ) < Fintype.card qType := by
      rw [hQcard]
      have hnr : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < N - r by omega)
      positivity
    exact_mod_cast h
  have hcardj (S : pType) :
      Fintype.card {j : Fin N // j ∉ S.1.1} = N - r := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin N => j ∉ S.1.1)) =
          (Finset.univ : Finset (Fin N)) \ S.1.1 := by
      ext j
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Slice.card_coe]
  have hcardjmem (T : qType) :
      Fintype.card {j : Fin N // j ∈ T.1.1} = r := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin N => j ∈ T.1.1)) = T.1.1 := by
      ext j
      simp
    rw [hfilter]
    simp [Slice.card_coe]
  have hPnonempty : Nonempty pType := Fintype.card_pos_iff.mp hPpos
  have hQnonempty : Nonempty qType := Fintype.card_pos_iff.mp hQpos
  have hforward_absent (S : pType) (j : Fin N) (hj : j ∉ S.1.1) :
      i ∉ (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i j S.1).1 := by
    intro hi
    apply hj
    rw [_root_.Slice.YoungBasis.swapSlice_val] at hi
    exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i j S.1.1).mp hi
  have hforward_present (S : pType) (j : Fin N) (hj : j ∉ S.1.1) :
      j ∈ (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i j S.1).1 := by
    rw [_root_.Slice.YoungBasis.swapSlice_val]
    exact (_root_.Slice.YoungBasis.mem_swapFinset_right_iff i j S.1.1).mpr S.2
  have hback_present (T : qType) (j : Fin N) (hj : j ∈ T.1.1) :
      i ∈ (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i j T.1).1 := by
    rw [_root_.Slice.YoungBasis.swapSlice_val]
    exact (_root_.Slice.YoungBasis.mem_swapFinset_left_iff i j T.1.1).mpr hj
  have hback_absent (T : qType) (j : Fin N) (hj : j ∈ T.1.1) :
      j ∉ (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i j T.1).1 := by
    intro hj'
    apply T.2
    rw [_root_.Slice.YoungBasis.swapSlice_val] at hj'
    exact (_root_.Slice.YoungBasis.mem_swapFinset_right_iff i j T.1.1).mp hj'
  let aType := {z : pType × Fin N // z.2 ∉ z.1.1.1}
  let bType := {z : qType × Fin N // z.2 ∈ z.1.1.1}
  let forward : aType → bType := fun z =>
    ⟨(⟨_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i z.1.2 z.1.1.1,
      hforward_absent z.1.1 z.1.2 z.2⟩, z.1.2),
      hforward_present z.1.1 z.1.2 z.2⟩
  let backward : bType → aType := fun z =>
    ⟨(⟨_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i z.1.2 z.1.1.1,
      hback_present z.1.1 z.1.2 z.2⟩, z.1.2),
      hback_absent z.1.1 z.1.2 z.2⟩
  have hleft : Function.LeftInverse backward forward := by
    rintro ⟨⟨S, j⟩, hj⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact _root_.Slice.YoungBasis.swapSlice_involutive (n := N) (r := r) i j S.1
    · rfl
  have hright : Function.RightInverse backward forward := by
    rintro ⟨⟨T, j⟩, hj⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact _root_.Slice.YoungBasis.swapSlice_involutive (n := N) (r := r) i j T.1
    · rfl
  let e : aType ≃ bType := ⟨forward, backward, hleft, hright⟩
  have hsumPair :
      (∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
          i z.1.2 z.1.1.1) ^ 2) =
        ∑ z : bType, f z.1.1.1 ^ 2 := by
    apply Fintype.sum_equiv e
    intro z
    rfl
  have hA :
      (∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
          i z.1.2 z.1.1.1) ^ 2) =
        ∑ S : pType, ∑ j : Fin N,
          if j ∉ S.1.1 then
            f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) i j S.1) ^ 2 else 0 := by
    rw [_root_.Slice.sum_subtype_eq_sum_dite]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hSj : j ∉ S.1.1 <;> simp [hSj]
  have hB :
      (∑ z : bType, f z.1.1.1 ^ 2) =
        (r : ℝ) * ∑ T : qType, f T.1 ^ 2 := by
    have hrightSubtype :
        (∑ T : qType, ∑ j : {j : Fin N // j ∈ T.1.1}, f T.1 ^ 2) =
      ∑ T : qType, ∑ j : Fin N,
        if j ∈ T.1.1 then f T.1 ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro T hT
      simp
    have hrightInner :
        (∑ T : qType, ∑ j : {j : Fin N // j ∈ T.1.1}, f T.1 ^ 2) =
      (r : ℝ) * ∑ T : qType, f T.1 ^ 2 := by
      calc
        _ = ∑ T : qType, (r : ℝ) * f T.1 ^ 2 := by
          apply Finset.sum_congr rfl
          intro T hT
          calc
            (∑ j : {j : Fin N // j ∈ T.1.1}, f T.1 ^ 2) =
                (Fintype.card {j : Fin N // j ∈ T.1.1} : ℝ) * f T.1 ^ 2 := by
              simp
            _ = (r : ℝ) * f T.1 ^ 2 := by rw [hcardjmem]
        _ = _ := by rw [Finset.mul_sum]
    calc
      (∑ z : bType, f z.1.1.1 ^ 2) =
          ∑ T : qType, ∑ j : {j : Fin N // j ∈ T.1.1}, f T.1 ^ 2 := by
        rw [_root_.Slice.sum_subtype_eq_sum_dite]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro T hT
        simp
      _ = _ := hrightInner
  have hcardSigma :
      (Fintype.card sigmaType : ℝ) =
        (Fintype.card pType : ℝ) * ((N - r : ℕ) : ℝ) := by
    dsimp [sigmaType]
    rw [Fintype.card_sigma]
    simp_rw [hcardj]
    simp
  have hSigmaPos : 0 < Fintype.card sigmaType := by
    have h : (0 : ℝ) < Fintype.card sigmaType := by
      rw [hcardSigma]
      have hPposR : (0 : ℝ) < Fintype.card pType := by
        exact_mod_cast hPpos
      have hnrR : (0 : ℝ) < (N - r : ℕ) := by
        exact_mod_cast (show 0 < N - r by omega)
      positivity
    exact_mod_cast h
  have hSigmaNonempty : Nonempty sigmaType :=
    Fintype.card_pos_iff.mp hSigmaPos
  have hcardCross :
      (Fintype.card sigmaType : ℝ) =
        (Fintype.card qType : ℝ) * (r : ℝ) := by
    rw [hcardSigma, hPcard, hQcard]
    field_simp [hN0, hr0, hNr0, hL0]
  have hX :
      Probability.avg (fun z : sigmaType => (x z) ^ 2) =
        Probability.avg (fun S : pType => f S.1 ^ 2) := by
    calc
      _ = Probability.avg (fun S : pType =>
          Probability.avg (fun j : {j : Fin N // j ∉ S.1.1} => f S.1 ^ 2)) := by
        exact (@Probability.avg_sigma_eq_avg_avg_of_card_eq pType inferInstance
          hPnonempty)
          (fiberCard := N - r) (hcard := hcardj) (hcardPos := by omega)
          (f := fun S _ => f S.1 ^ 2)
      _ = _ := by
        apply congrArg Probability.avg
        funext S
        unfold Probability.avg
        rw [hcardj]
        simp
        field_simp [hNr0]
  have hY :
      Probability.avg (fun z : sigmaType => (y z) ^ 2) =
        Probability.avg (fun T : qType => f T.1 ^ 2) := by
    have hsumA :
        (∑ z : sigmaType, (y z) ^ 2) =
          ∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
            i z.1.2 z.1.1.1) ^ 2 := by
      calc
        (∑ z : sigmaType, (y z) ^ 2) =
            ∑ S : pType, ∑ j : {j : Fin N // j ∉ S.1.1},
              f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                i j.1 S.1) ^ 2 := by
          rw [Fintype.sum_sigma]
        _ = ∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
              i z.1.2 z.1.1.1) ^ 2 := by
          symm
          calc
            (∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                i z.1.2 z.1.1.1) ^ 2) =
                ∑ z : pType × Fin N,
                  if h : z.2 ∉ z.1.1.1 then
                    f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                      i z.2 z.1.1) ^ 2 else 0 := by
              exact _root_.Slice.sum_subtype_eq_sum_dite
                (Q := fun z : pType × Fin N => z.2 ∉ z.1.1.1)
                (f := fun z =>
                  f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                    i z.1.2 z.1.1.1) ^ 2)
            _ = ∑ S : pType, ∑ j : Fin N,
                if h : j ∉ S.1.1 then
                  f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                    i j S.1) ^ 2 else 0 := by
              rw [Fintype.sum_prod_type]
            _ = ∑ S : pType,
                ∑ j : {j : Fin N // j ∉ S.1.1},
                  f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                    i j.1 S.1) ^ 2 := by
              apply Finset.sum_congr rfl
              intro S hS
              symm
              exact _root_.Slice.sum_subtype_eq_sum_dite
                (Q := fun j : Fin N => j ∉ S.1.1)
                (f := fun j =>
                  f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
                    i j S.1) ^ 2)
    calc
      Probability.avg (fun z : sigmaType => (y z) ^ 2) =
          (∑ z : sigmaType, (y z) ^ 2) /
            (Fintype.card sigmaType : ℝ) := by rfl
      _ = (∑ z : aType, f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
            i z.1.2 z.1.1.1) ^ 2) /
            (Fintype.card sigmaType : ℝ) := by rw [hsumA]
      _ = ((r : ℝ) * ∑ T : qType, f T.1 ^ 2) /
            (Fintype.card sigmaType : ℝ) := by rw [hsumPair, hB]
      _ = Probability.avg (fun T : qType => f T.1 ^ 2) := by
        rw [hcardCross]
        unfold Probability.avg
        field_simp [hr0, hQpos]
  let AP : ℝ := Probability.avg (fun S : pType => f S.1 ^ 2)
  let AQ : ℝ := Probability.avg (fun T : qType => f T.1 ^ 2)
  have hAP : 0 ≤ AP := by
    dsimp [AP]
    exact @Probability.avg_nonneg pType inferInstance hPnonempty
      (fun S => f S.1 ^ 2) (fun S => sq_nonneg (f S.1))
  have hAQ : 0 ≤ AQ := by
    dsimp [AQ]
    exact @Probability.avg_nonneg qType inferInstance hQnonempty
      (fun T => f T.1 ^ 2) (fun T => sq_nonneg (f T.1))
  have hrootP : (Real.sqrt AP) ^ 2 = AP := Real.sq_sqrt hAP
  have hrootQ : (Real.sqrt AQ) ^ 2 = AQ := Real.sq_sqrt hAQ
  have hXX : Probability.avg (fun z : sigmaType => (x z) ^ 2) ≤
      (Real.sqrt AP) ^ 2 := by
    rw [hX]
    dsimp [AP]
    exact hrootP.ge
  have hYY : Probability.avg (fun z : sigmaType => (y z) ^ 2) ≤
      (Real.sqrt AQ) ^ 2 := by
    rw [hY]
    dsimp [AQ]
    exact hrootQ.ge
  have hcross := @Probability.avg_mul_le_mul_of_avg_sq_le sigmaType inferInstance
    hSigmaNonempty x y
    (Real.sqrt AP) (Real.sqrt AQ)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hXX hYY
  have hsq :
      Probability.avg (fun z : sigmaType => (x z - y z) ^ 2) =
        Probability.avg (fun z : sigmaType => (x z) ^ 2) -
          2 * Probability.avg (fun z : sigmaType => x z * y z) +
          Probability.avg (fun z : sigmaType => (y z) ^ 2) := by
    have hsub :
        Probability.avg (fun z : sigmaType => (x z) ^ 2 -
            2 * (x z * y z)) =
          Probability.avg (fun z : sigmaType => (x z) ^ 2) -
            Probability.avg (fun z : sigmaType => 2 * (x z * y z)) := by
      exact Probability.avg_sub _ _
    calc
      _ = Probability.avg (fun z : sigmaType =>
          (x z) ^ 2 - 2 * (x z * y z) + (y z) ^ 2) := by
        apply congrArg Probability.avg
        funext z
        ring
      _ = Probability.avg (fun z : sigmaType => (x z) ^ 2 -
            2 * (x z * y z)) +
          Probability.avg (fun z : sigmaType => (y z) ^ 2) := by
        rw [Probability.avg_add]
      _ = _ := by
        rw [hsub, Probability.avg_mul_left]
  change (Real.sqrt AP - Real.sqrt AQ) ^ 2 / 2 ≤
    (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType => (x z - y z) ^ 2)
  rw [hsq, hX, hY]
  change (Real.sqrt AP - Real.sqrt AQ) ^ 2 / 2 ≤
    (1 / 2 : ℝ) * (AP - 2 * Probability.avg (fun z : sigmaType => x z * y z) + AQ)
  nlinarith only [hrootP, hrootQ, hcross]



/-! Conditional internal energy for the two urns. Conditioning on a coordinate `i` splits
`Slice N r` into the fibers `i ∈ S` and `i ∉ S`, identified with `Slice (N - 1) (r - 1)` and
`Slice (N - 1) r` through the restriction equivalences. The factor `N / (N - 2)` is the change
of normalization from the all-transposition walks on the smaller slices to the walk on the
parent slice. -/

lemma matchingEmbedSkip_swap_extractSkip
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) (a b : Fin (N - 1))
    (x : Fin N) (hx : x ≠ i) :
    embedSkip hN i ((Equiv.swap a b) (extractSkip hN i x hx)) =
      Equiv.swap (embedSkip hN i a) (embedSkip hN i b) x := by
  by_cases hxa : x = embedSkip hN i a
  · subst x
    have hxa_extract :
        extractSkip hN i (embedSkip hN i a) hx = a := by
      convert extractSkip_embedSkip hN i a using 1
    simp [hxa_extract]
  · by_cases hxb : x = embedSkip hN i b
    · subst x
      have hxb_extract :
          extractSkip hN i (embedSkip hN i b) hx = b := by
        convert extractSkip_embedSkip hN i b using 1
      simp [hxb_extract]
    · have hxa' :
          extractSkip hN i x hx ≠ a := by
        intro heq
        apply hxa
        rw [← heq]
        exact (embedSkip_extractSkip hN i x hx).symm
      have hxb' :
          extractSkip hN i x hx ≠ b := by
        intro heq
        apply hxb
        rw [← heq]
        exact (embedSkip_extractSkip hN i x hx).symm
      rw [show Equiv.swap a b (extractSkip hN i x hx) =
          extractSkip hN i x hx by
            simp [Equiv.swap_apply_def, hxa', hxb']]
      rw [embedSkip_extractSkip hN i x hx]
      simp [Equiv.swap_apply_def, hxa, hxb]

lemma matchingFiberMember_swap
    {N r : ℕ} (hN : 1 ≤ N) (hr : 0 < r)
    (i : Fin N) (F : Slice.FiberAvoid N r i) (a b : Fin (N - 1)) :
    let e := Slice.FiberAvoid_equiv_Slice hN i
    fiberMember hr ((e.symm
      (swapSlice (n := N - 1) (r := r - 1) a b (e F))).val) i
      ((e.symm (swapSlice (n := N - 1) (r := r - 1) a b (e F))).property) =
      swapSlice (n := N) (r := r) (embedSkip hN i a) (embedSkip hN i b)
        (fiberMember hr F.val i F.property) := by
  dsimp
  apply Subtype.ext
  ext x
  simp [Slice.FiberAvoid_equiv_Slice, reindexInsert, reindexAvoid, fiberMember,
    swapSlice, swapFinset]
  have hia : i ≠ embedSkip hN i a := (embedSkip_ne hN i a).symm
  have hib : i ≠ embedSkip hN i b := (embedSkip_ne hN i b).symm
  have hfix :
      Equiv.swap (embedSkip hN i a) (embedSkip hN i b) i = i := by
    rw [Equiv.swap_apply_def]
    simp [hia, hib]
  constructor
  · intro hx
    rcases hx with hxi | ⟨y, hy, hxy⟩
    · left
      subst x
      exact hfix.symm
    · right
      refine ⟨y, hy, ?_⟩
      have hyi : y ≠ i := by
        intro h
        apply F.property
        simpa [h] using hy
      simpa [matchingEmbedSkip_swap_extractSkip hN i a b y hyi] using hxy
  · intro hx
    rcases hx with hxi | ⟨y, hy, hxy⟩
    · left
      calc
        x = Equiv.swap (embedSkip hN i a) (embedSkip hN i b) i := hxi
        _ = i := hfix
    · right
      refine ⟨y, hy, ?_⟩
      have hyi : y ≠ i := by
        intro h
        apply F.property
        simpa [h] using hy
      simpa [matchingEmbedSkip_swap_extractSkip hN i a b y hyi] using hxy

lemma matchingSum_embedSkip
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) (g : Fin N → ℝ) :
    (∑ a : Fin (N - 1), g (embedSkip hN i a)) =
      ∑ a : Fin N, if a = i then 0 else g a := by
  have hfilter :
      (Finset.univ.filter (fun a : Fin N => a ≠ i)).sum g =
        ∑ a : Fin N, if a = i then 0 else g a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : a = i <;> simp [h]
  rw [← hfilter]
  apply Finset.sum_bij (fun a _ => embedSkip hN i a)
  · intro a ha
    simp [embedSkip_ne hN i a]
  · intro a₁ ha₁ a₂ ha₂ heq
    exact embedSkip_injective hN i heq
  · intro b hb
    have hb' : b ≠ i := by simpa using hb
    refine ⟨extractSkip hN i b hb', ?_, ?_⟩
    · simp
    · exact embedSkip_extractSkip hN i b hb'
  · intro a ha
    rfl

lemma matchingPairSum_embedSkip
    {N : ℕ} (hN : 1 ≤ N) (i : Fin N) (g : Fin N → Fin N → ℝ) :
    (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      if a = b then 0 else g (embedSkip hN i a) (embedSkip hN i b)) =
      ∑ a : Fin N, ∑ b : Fin N,
        if a = i ∨ b = i then 0 else
          if a = b then 0 else g a b := by
  let H : Fin N → ℝ := fun a =>
    ∑ b : Fin N, if b = i then 0 else if a = b then 0 else g a b
  have hinner (a : Fin (N - 1)) :
      (∑ b : Fin (N - 1),
        if a = b then 0 else g (embedSkip hN i a) (embedSkip hN i b)) =
        H (embedSkip hN i a) := by
    dsimp [H]
    have hsum := matchingSum_embedSkip hN i
      (fun b => if embedSkip hN i a = b then 0 else g (embedSkip hN i a) b)
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases hab : a = b
    · subst b
      simp
    · have hab' : embedSkip hN i a ≠ embedSkip hN i b :=
        fun heq => hab (embedSkip_injective hN i heq)
      simp [hab, hab']
  have houter :
      (∑ a : Fin (N - 1), H (embedSkip hN i a)) =
        ∑ a : Fin N, if a = i then 0 else H a :=
    matchingSum_embedSkip hN i H
  calc
    (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      if a = b then 0 else g (embedSkip hN i a) (embedSkip hN i b)) =
        ∑ a : Fin (N - 1), H (embedSkip hN i a) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hinner a
    _ = ∑ a : Fin N, if a = i then 0 else H a := houter
    _ = ∑ a : Fin N, ∑ b : Fin N,
        if a = i ∨ b = i then 0 else
          if a = b then 0 else g a b := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i
      · simp [hai]
      · simp only [hai, ↓reduceIte, H]
        apply Finset.sum_congr rfl
        intro b hb
        simp

theorem matchingAllTranspositionDirichlet_weightedFiber_eq_avoid
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) (i : Fin N) :
    (r : ℝ) / (N : ℝ) *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) (r - 1) =>
            _root_.Slice.restrictFnAt hr f i
              ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r) (by omega) i).symm T)) +
      (((N - r : ℕ) : ℝ) / (N : ℝ)) *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) r =>
            f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
              (by omega) i).symm T).val) =
      (((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ))⁻¹ *
        ∑ a : Fin N, ∑ b : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
              (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2) := by
  classical
  let hN1 : 1 ≤ N := by omega
  let hNm1 : 2 ≤ N - 1 := by omega
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
  let eIn := _root_.Slice.FiberAvoid_equiv_Slice (r := r) hN1 i
  let eOut := _root_.Slice.FiberAvoid_equiv_Slice (r := r + 1) hN1 i
  let fIn : Slice (N - 1) (r - 1) → ℝ :=
    fun T => _root_.Slice.restrictFnAt hr f i (eIn.symm T)
  let fOut : Slice (N - 1) r → ℝ :=
    fun T => f (eOut.symm T).val
  let dIn : ℝ := ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ)
  let Q : Fin N → Fin N → Slice N r → ℝ := fun a b S =>
    (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2
  let gIn : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      if i ∈ S.1 then Q a b S else 0)
  let gOut : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      if i ∉ S.1 then Q a b S else 0)
  let G : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (Q a b)
  change p * matchingAllTranspositionDirichlet fIn +
      q * matchingAllTranspositionDirichlet fOut =
        dIn⁻¹ * (∑ a : Fin N, ∑ b : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else G a b)
  have hPresentPair (a b : Fin (N - 1)) :
      Probability.avg (fun T : Slice (N - 1) (r - 1) =>
        (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2) =
      Probability.avg (fun S : Slice N r =>
        if i ∈ S.1 then
          Q (embedSkip hN1 i a) (embedSkip hN1 i b) S else 0) / p := by
    dsimp [fIn, eIn]
    let H : Slice N r → ℝ := fun S =>
      Q (embedSkip hN1 i a) (embedSkip hN1 i b) S
    have htransport :
        Probability.avg (fun T : Slice (N - 1) (r - 1) =>
          (_root_.Slice.restrictFnAt hr f i (eIn.symm T) -
            _root_.Slice.restrictFnAt hr f i (eIn.symm
              (swapSlice (n := N - 1) (r := r - 1) a b T))) ^ 2) =
        Probability.avg (fun F : _root_.Slice.FiberAvoid N r i =>
          (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2) := by
      have h :=
        (_root_.Slice.avg_FiberAvoid_eq_avg_Slice hN1 i
          (fun F : _root_.Slice.FiberAvoid N r i =>
            (_root_.Slice.restrictFnAt hr f i F -
              _root_.Slice.restrictFnAt hr f i
                (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2)).symm
      calc
        Probability.avg (fun T : Slice (N - 1) (r - 1) =>
            (_root_.Slice.restrictFnAt hr f i (eIn.symm T) -
              _root_.Slice.restrictFnAt hr f i (eIn.symm
                (swapSlice (n := N - 1) (r := r - 1) a b T))) ^ 2) =
            Probability.avg ((fun F : _root_.Slice.FiberAvoid N r i =>
              (_root_.Slice.restrictFnAt hr f i F -
                _root_.Slice.restrictFnAt hr f i
                  (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2)
              ∘ eIn.symm) := by
                congr 1
                funext T
                simp [Function.comp_apply, eIn]
        _ = _ := h
    have hstate (F : _root_.Slice.FiberAvoid N r i) :
        (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2 =
          H (fiberMember hr F.val i F.property) := by
      simp only [_root_.Slice.restrictFnAt_apply]
      rw [matchingFiberMember_swap hN1 hr i F a b]
    rw [htransport]
    rw [show (fun F : _root_.Slice.FiberAvoid N r i =>
        (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2) =
        (fun F => H (fiberMember hr F.val i F.property)) by
          funext F
          exact hstate F]
    rw [show (fun F : _root_.Slice.FiberAvoid N r i =>
        H (fiberMember hr F.val i F.property)) =
        _root_.Slice.restrictFnAt hr H i by
          funext F
          rfl]
    rw [_root_.Slice.mean_restrictFnAt_eq_conditionalAvg hr (le_of_lt hrN) H i]
  have hAbsentPair (a b : Fin (N - 1)) :
      Probability.avg (fun T : Slice (N - 1) r =>
        (fOut T - fOut (swapSlice (n := N - 1) (r := r) a b T)) ^ 2) =
      Probability.avg (fun S : Slice N r =>
        if i ∉ S.1 then
          Q (embedSkip hN1 i a) (embedSkip hN1 i b) S else 0) / q := by
    dsimp [fOut, eOut]
    let H : Slice N r → ℝ := fun S =>
      Q (embedSkip hN1 i a) (embedSkip hN1 i b) S
    have htransport :
        Probability.avg (fun T : Slice (N - 1) r =>
          (f (eOut.symm T).val -
            f (eOut.symm (swapSlice (n := N - 1) (r := r) a b T)).val) ^ 2) =
        Probability.avg (fun F : _root_.Slice.FiberAvoid N (r + 1) i =>
          (f F.val -
            f (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val) ^ 2) := by
      have h :=
        (_root_.Slice.avg_FiberAvoid_eq_avg_Slice hN1 i
          (fun F : _root_.Slice.FiberAvoid N (r + 1) i =>
            (f F.val -
              f (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val) ^ 2)).symm
      calc
        Probability.avg (fun T : Slice (N - 1) r =>
            (f (eOut.symm T).val -
              f (eOut.symm (swapSlice (n := N - 1) (r := r) a b T)).val) ^ 2) =
            Probability.avg ((fun F : _root_.Slice.FiberAvoid N (r + 1) i =>
              (f F.val -
                f (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val) ^ 2)
              ∘ eOut.symm) := by
                congr 1
                funext T
                simp [Function.comp_apply, eOut]
        _ = _ := h
    have hstate (F : _root_.Slice.FiberAvoid N (r + 1) i) :
        (f F.val -
            f (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val) ^ 2 =
          H F.val := by
      have hswap :
          (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val =
            swapSlice (n := N) (r := r) (embedSkip hN1 i a)
              (embedSkip hN1 i b) F.val := by
        dsimp [eOut]
        apply Subtype.ext
        ext x
        simp [_root_.Slice.FiberAvoid_equiv_Slice, reindexInsert, reindexAvoid,
          swapSlice, swapFinset]
        constructor
        · rintro ⟨y, hy, hxy⟩
          refine ⟨y, hy, ?_⟩
          have hyi : y ≠ i := by
            intro h
            apply F.property
            simpa [h] using hy
          simpa [matchingEmbedSkip_swap_extractSkip hN1 i a b y hyi] using hxy
        · rintro ⟨y, hy, hxy⟩
          have hyi : y ≠ i := by
            intro h
            apply F.property
            simpa [h] using hy
          refine ⟨y, hy, ?_⟩
          simpa [matchingEmbedSkip_swap_extractSkip hN1 i a b y hyi] using hxy
      rw [hswap]
    rw [htransport]
    rw [show (fun F : _root_.Slice.FiberAvoid N (r + 1) i =>
        (f F.val -
            f (eOut.symm (swapSlice (n := N - 1) (r := r) a b (eOut F))).val) ^ 2) =
        (fun F => H F.val) by
          funext F
          exact hstate F]
    rw [show (fun F : _root_.Slice.FiberAvoid N (r + 1) i => H F.val) =
        _root_.Slice.restrictOutFnAt H i by
          funext F
          rfl]
    rw [_root_.Slice.mean_restrictOutFnAt_eq_conditionalAvg_notIn hr hrN H i]
  have hInSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N - 1) (r := r - 1) hNm1 fIn
  have hOutSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N - 1) (r := r) hNm1 fOut
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    have hNr : 0 < N - r := by omega
    positivity
  let EIn : ℝ := ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) (r - 1) =>
        (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)
  let EOut : ℝ := ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) r =>
        (fOut T - fOut (swapSlice (n := N - 1) (r := r) a b T)) ^ 2)
  let RIn : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = i ∨ b = i then 0 else if a = b then 0 else gIn a b
  let ROut : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = i ∨ b = i then 0 else if a = b then 0 else gOut a b
  have hInAggregate : p * EIn = RIn := by
    dsimp [EIn, RIn]
    calc
      p * (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) (r - 1) =>
              (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)) =
          ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
            if a = b then 0 else p * ((1 / 2 : ℝ) *
              Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else gIn (embedSkip hN1 i a) (embedSkip hN1 i b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]
              dsimp [gIn]
              rw [hPresentPair a b]
              field_simp [ne_of_gt hp]
      _ = RIn := matchingPairSum_embedSkip hN1 i gIn
  have hOutAggregate : q * EOut = ROut := by
    dsimp [EOut, ROut]
    calc
      q * (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) r =>
              (fOut T - fOut (swapSlice (n := N - 1) (r := r) a b T)) ^ 2)) =
          ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
            if a = b then 0 else q * ((1 / 2 : ℝ) *
              Probability.avg (fun T : Slice (N - 1) r =>
                (fOut T - fOut (swapSlice (n := N - 1) (r := r) a b T)) ^ 2)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else gOut (embedSkip hN1 i a) (embedSkip hN1 i b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]
              dsimp [gOut]
              rw [hAbsentPair a b]
              field_simp [ne_of_gt hq]
      _ = ROut := matchingPairSum_embedSkip hN1 i gOut
  have hsplit (a b : Fin N) : gIn a b + gOut a b = G a b := by
    dsimp [gIn, gOut, G]
    calc
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
          if i ∈ S.1 then Q a b S else 0) +
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
            if i ∉ S.1 then Q a b S else 0) =
        (1 / 2 : ℝ) *
          (Probability.avg (fun S : Slice N r =>
            if i ∈ S.1 then Q a b S else 0) +
            Probability.avg (fun S : Slice N r =>
              if i ∉ S.1 then Q a b S else 0)) := by ring
      _ = (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
          (if i ∈ S.1 then Q a b S else 0) +
            (if i ∉ S.1 then Q a b S else 0)) := by
              rw [Probability.avg_add]
      _ = (1 / 2 : ℝ) * Probability.avg (Q a b) := by
              apply congrArg (fun x : ℝ => (1 / 2 : ℝ) * x)
              apply Probability.avg_eq_of_const
              intro S
              by_cases hSi : i ∈ S.1 <;> simp [hSi]
  have hRsplit : RIn + ROut =
      ∑ a : Fin N, ∑ b : Fin N,
        if a = i ∨ b = i then 0 else if a = b then 0 else G a b := by
    dsimp [RIn, ROut]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases htouch : a = i ∨ b = i
    · simp [htouch]
    · by_cases hab : a = b
      · simp only [ite_eq_right htouch, ite_eq_left hab, zero_add]
      · simp only [ite_eq_right htouch, ite_eq_right hab]
        exact hsplit a b
  rw [hInSq, hOutSq]
  change p * (dIn⁻¹ * EIn) + q * (dIn⁻¹ * EOut) =
    dIn⁻¹ * (∑ a : Fin N, ∑ b : Fin N,
      if a = i ∨ b = i then 0 else if a = b then 0 else G a b)
  have hdIn : 0 < dIn := by
    dsimp [dIn]
    have hleft : 0 < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 by omega)
    have hright : 0 < ((N - 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 - 1 by omega)
    exact mul_pos hleft hright
  calc
    p * (dIn⁻¹ * EIn) + q * (dIn⁻¹ * EOut) =
        dIn⁻¹ * (p * EIn + q * EOut) := by ring
    _ = dIn⁻¹ * (RIn + ROut) := by rw [hInAggregate, hOutAggregate]
    _ = dIn⁻¹ * (∑ a : Fin N, ∑ b : Fin N,
        if a = i ∨ b = i then 0 else if a = b then 0 else G a b) := by
          rw [hRsplit]

/-- For a coordinate `i`, `r / N` times the Dirichlet form of the restriction of `f` to the fiber
`i ∈ S` equals the normalized sum of squared differences of `f` over transpositions avoiding
`i`, restricted to `i ∈ S`. The fiber `i ∉ S` follows from this and the full fiber identity. -/

theorem matchingAllTranspositionDirichlet_presentFiber_eq_avoid
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) (i : Fin N) :
    (r : ℝ) / (N : ℝ) *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) (r - 1) =>
            _root_.Slice.restrictFnAt hr f i
              ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                (by omega) i).symm T)) =
      (((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ))⁻¹ *
        ∑ a : Fin N, ∑ b : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
              if i ∈ S.1 then
                (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2 else 0) := by
  classical
  let hN1 : 1 ≤ N := by omega
  let hNm1 : 2 ≤ N - 1 := by omega
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let eIn := _root_.Slice.FiberAvoid_equiv_Slice (r := r) hN1 i
  let fIn : Slice (N - 1) (r - 1) → ℝ :=
    fun T => _root_.Slice.restrictFnAt hr f i (eIn.symm T)
  let dIn : ℝ := ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ)
  let Q : Fin N → Fin N → Slice N r → ℝ := fun a b S =>
    (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2
  let gIn : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      if i ∈ S.1 then Q a b S else 0)
  change p * matchingAllTranspositionDirichlet fIn =
    dIn⁻¹ * (∑ a : Fin N, ∑ b : Fin N,
      if a = i ∨ b = i then 0 else if a = b then 0 else gIn a b)
  have hPresentPair (a b : Fin (N - 1)) :
      Probability.avg (fun T : Slice (N - 1) (r - 1) =>
        (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2) =
      Probability.avg (fun S : Slice N r =>
        if i ∈ S.1 then
          Q (embedSkip hN1 i a) (embedSkip hN1 i b) S else 0) / p := by
    dsimp [fIn, eIn]
    let H : Slice N r → ℝ := fun S =>
      Q (embedSkip hN1 i a) (embedSkip hN1 i b) S
    have htransport :
        Probability.avg (fun T : Slice (N - 1) (r - 1) =>
          (_root_.Slice.restrictFnAt hr f i (eIn.symm T) -
            _root_.Slice.restrictFnAt hr f i (eIn.symm
              (swapSlice (n := N - 1) (r := r - 1) a b T))) ^ 2) =
        Probability.avg (fun F : _root_.Slice.FiberAvoid N r i =>
          (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2) := by
      have h :=
        (_root_.Slice.avg_FiberAvoid_eq_avg_Slice hN1 i
          (fun F : _root_.Slice.FiberAvoid N r i =>
            (_root_.Slice.restrictFnAt hr f i F -
              _root_.Slice.restrictFnAt hr f i
                (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2)).symm
      calc
        Probability.avg (fun T : Slice (N - 1) (r - 1) =>
            (_root_.Slice.restrictFnAt hr f i (eIn.symm T) -
              _root_.Slice.restrictFnAt hr f i (eIn.symm
                (swapSlice (n := N - 1) (r := r - 1) a b T))) ^ 2) =
            Probability.avg ((fun F : _root_.Slice.FiberAvoid N r i =>
              (_root_.Slice.restrictFnAt hr f i F -
                _root_.Slice.restrictFnAt hr f i
                  (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2)
              ∘ eIn.symm) := by
                congr 1
                funext T
                simp [Function.comp_apply, eIn]
        _ = _ := h
    have hstate (F : _root_.Slice.FiberAvoid N r i) :
        (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2 =
          H (fiberMember hr F.val i F.property) := by
      simp only [_root_.Slice.restrictFnAt_apply]
      rw [matchingFiberMember_swap hN1 hr i F a b]
    rw [htransport]
    rw [show (fun F : _root_.Slice.FiberAvoid N r i =>
        (_root_.Slice.restrictFnAt hr f i F -
            _root_.Slice.restrictFnAt hr f i
              (eIn.symm (swapSlice (n := N - 1) (r := r - 1) a b (eIn F)))) ^ 2) =
        (fun F => H (fiberMember hr F.val i F.property)) by
          funext F
          exact hstate F]
    rw [show (fun F : _root_.Slice.FiberAvoid N r i =>
        H (fiberMember hr F.val i F.property)) =
        _root_.Slice.restrictFnAt hr H i by
          funext F
          rfl]
    rw [_root_.Slice.mean_restrictFnAt_eq_conditionalAvg hr (le_of_lt hrN) H i]
  have hInSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N - 1) (r := r - 1) hNm1 fIn
  have hp : 0 < p := by
    dsimp [p]
    positivity
  let EIn : ℝ := ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) (r - 1) =>
        (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)
  let RIn : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = i ∨ b = i then 0 else if a = b then 0 else gIn a b
  have hInAggregate : p * EIn = RIn := by
    dsimp [EIn, RIn]
    calc
      p * (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun T : Slice (N - 1) (r - 1) =>
              (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)) =
          ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
            if a = b then 0 else p * ((1 / 2 : ℝ) *
              Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                (fIn T - fIn (swapSlice (n := N - 1) (r := r - 1) a b T)) ^ 2)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
          if a = b then 0 else gIn (embedSkip hN1 i a) (embedSkip hN1 i b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]
              dsimp [gIn]
              rw [hPresentPair a b]
              field_simp [ne_of_gt hp]
      _ = RIn := matchingPairSum_embedSkip hN1 i gIn
  rw [hInSq]
  change p * (dIn⁻¹ * EIn) =
    dIn⁻¹ * RIn
  calc
    p * (dIn⁻¹ * EIn) = dIn⁻¹ * (p * EIn) := by ring
    _ = dIn⁻¹ * RIn := by rw [hInAggregate]

/-- Averaging the fiber `i ∈ S` over the coordinate `i` gives `(r - 1)/(N - 2)` times the parent
Dirichlet form: `r - 1` elements of `S` remain once a transposition avoiding `i` is removed. -/

theorem matchingAllTranspositionDirichlet_presentFiber_avg_eq_parent
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) :
    (1 / (N : ℝ)) *
        ∑ i : Fin N, (
          ((r : ℝ) / (N : ℝ)) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) (r - 1) =>
                  _root_.Slice.restrictFnAt hr f i
                    ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                      (by omega) i).symm T))) =
      ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) *
        matchingAllTranspositionDirichlet f := by
  classical
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let dIn : ℝ := ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ)
  let dParent : ℝ := (N : ℝ) * ((N - 1 : ℕ) : ℝ)
  let Q : Fin N → Fin N → Slice N r → ℝ := fun a b S =>
    (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2
  let GIn : Fin N → Fin N → Fin N → ℝ := fun i a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      if i ∈ S.1 then Q a b S else 0)
  let G : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (Q a b)
  let RIn : Fin N → ℝ := fun i =>
    ∑ a : Fin N, ∑ b : Fin N,
      if a = i ∨ b = i then 0 else if a = b then 0 else GIn i a b
  change (1 / (N : ℝ)) * ∑ i : Fin N, p *
      matchingAllTranspositionDirichlet
        (fun T : Slice (N - 1) (r - 1) =>
          _root_.Slice.restrictFnAt hr f i
            ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
              (by omega) i).symm T)) =
      ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) *
        matchingAllTranspositionDirichlet f
  have hper (i : Fin N) :
      p * matchingAllTranspositionDirichlet
        (fun T : Slice (N - 1) (r - 1) =>
          _root_.Slice.restrictFnAt hr f i
            ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
              (by omega) i).symm T)) =
        dIn⁻¹ * RIn i := by
    simpa [p, dIn, RIn, GIn, Q] using
      (matchingAllTranspositionDirichlet_presentFiber_eq_avoid
        hN hr hrN f i)
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < N by omega))
  have hcountQ (S : Slice N r) (a b : Fin N) (hab : a ≠ b) :
      (∑ i : Fin N, if i = a ∨ i = b then 0 else
        if i ∈ S.1 then Q a b S else 0) =
        ((r : ℝ) -
          (if a ∈ S.1 then (1 : ℝ) else 0) -
          (if b ∈ S.1 then (1 : ℝ) else 0)) * Q a b S := by
    have hpoint (i : Fin N) :
        (if i = a ∨ i = b then (0 : ℝ) else
            if i ∈ S.1 then Q a b S else 0) =
          (if i ∈ S.1 then Q a b S else 0) -
            (if i = a then (if a ∈ S.1 then Q a b S else 0) else 0) -
            (if i = b then (if b ∈ S.1 then Q a b S else 0) else 0) := by
      by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hiS : i ∈ S.1 <;>
        simp [hia, hib, hiS, hab, Ne.symm hab]
    calc
      _ = ∑ i : Fin N,
          ((if i ∈ S.1 then Q a b S else 0) -
            (if i = a then (if a ∈ S.1 then Q a b S else 0) else 0) -
            (if i = b then (if b ∈ S.1 then Q a b S else 0) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hpoint i
      _ = (∑ i : Fin N, (if i ∈ S.1 then Q a b S else 0)) -
            (∑ i : Fin N,
              if i = a then (if a ∈ S.1 then Q a b S else 0) else 0) -
            (∑ i : Fin N,
              if i = b then (if b ∈ S.1 then Q a b S else 0) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = ((r : ℝ) -
            (if a ∈ S.1 then (1 : ℝ) else 0) -
            (if b ∈ S.1 then (1 : ℝ) else 0)) * Q a b S := by
        have hSsum :
            (∑ i : Fin N, if i ∈ S.1 then Q a b S else 0) =
              (r : ℝ) * Q a b S := by
          calc
            _ = ∑ i : Fin N,
                (if i ∈ S.1 then (1 : ℝ) else 0) * Q a b S := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hiS : i ∈ S.1 <;> simp [hiS]
            _ = (∑ i : Fin N, if i ∈ S.1 then (1 : ℝ) else 0) *
                Q a b S := by rw [Finset.sum_mul]
            _ = (r : ℝ) * Q a b S := by
              rw [← Finset.sum_filter]
              simp [Slice.card_coe]
        have haSum :
            (∑ i : Fin N,
              if i = a then (if a ∈ S.1 then Q a b S else 0) else 0) =
              if a ∈ S.1 then Q a b S else 0 := by
          rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin N)) a]
          simp
        have hbSum :
            (∑ i : Fin N,
              if i = b then (if b ∈ S.1 then Q a b S else 0) else 0) =
              if b ∈ S.1 then Q a b S else 0 := by
          rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin N)) b]
          simp
        rw [hSsum, haSum, hbSum]
        by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1 <;>
          simp [ha, hb] <;> ring
  have hcrossCount (S : Slice N r) (a b : Fin N) (hab : a ≠ b) :
      (∑ i : Fin N, if i = a ∨ i = b then 0 else
        if i ∈ S.1 then Q a b S else 0) =
        ((r - 1 : ℕ) : ℝ) * Q a b S := by
    rw [hcountQ S a b hab]
    have hrsub : (r : ℝ) - 1 = ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]
      ring
    by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1
    · have hz : Q a b S = 0 := by
        dsimp [Q]
        rw [matchingAllTransposition_swapSlice_eq_self_of_mem_mem S a b ha hb]
        ring
      simp [ha, hb, hz]
    · simp [ha, hb, hrsub]
    · simp [ha, hb, hrsub]
    · have hz : Q a b S = 0 := by
        dsimp [Q]
        rw [matchingAllTransposition_swapSlice_eq_self_of_nmem_nmem S a b ha hb]
        ring
      simp [ha, hb, hz]
  have hcrossCount' (S : Slice N r) (a b : Fin N) (hab : a ≠ b) :
      (∑ i : Fin N, if a = i ∨ b = i then 0 else
        if i ∈ S.1 then Q a b S else 0) =
        ((r - 1 : ℕ) : ℝ) * Q a b S := by
    simpa only [eq_comm] using hcrossCount S a b hab
  have hinner (a b : Fin N) :
      (∑ i : Fin N, if a = i ∨ b = i then 0 else
        if a = b then 0 else GIn i a b) =
        if a = b then 0 else ((r - 1 : ℕ) : ℝ) * G a b := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      calc
        (∑ i : Fin N, if a = i ∨ b = i then 0 else GIn i a b) =
            ∑ i : Fin N, (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
              if a = i ∨ b = i then 0 else
                if i ∈ S.1 then Q a b S else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [GIn]
          by_cases hia : a = i <;> by_cases hib : b = i <;>
            simp [hia, hib, Probability.avg]
        _ = (1 / 2 : ℝ) * ∑ i : Fin N,
              Probability.avg (fun S : Slice N r =>
                if a = i ∨ b = i then 0 else
                  if i ∈ S.1 then Q a b S else 0) := by
          rw [Finset.mul_sum]
        _ = (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
              ∑ i : Fin N, if a = i ∨ b = i then 0 else
                if i ∈ S.1 then Q a b S else 0) := by
          rw [← Probability.avg_sum_comm]
        _ = ((r - 1 : ℕ) : ℝ) * G a b := by
          have hfun :
              (fun S : Slice N r =>
                ∑ i : Fin N, if a = i ∨ b = i then 0 else
                  if i ∈ S.1 then Q a b S else 0) =
              (fun S : Slice N r => ((r - 1 : ℕ) : ℝ) * Q a b S) := by
            funext S
            exact hcrossCount' S a b hab
          rw [hfun, Probability.avg_mul_left]
          dsimp [G]
          ring
  have hsum :
      (∑ i : Fin N, RIn i) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
          if a = i ∨ b = i then 0 else
            if a = b then 0 else GIn i a b := by
    dsimp [RIn]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have hR :
      (∑ i : Fin N, RIn i) =
        ((r - 1 : ℕ) : ℝ) * ∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else G a b := by
    rw [hsum]
    calc
      (∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else GIn i a b) =
        ∑ a : Fin N, ∑ b : Fin N,
          (if a = b then 0 else ((r - 1 : ℕ) : ℝ) * G a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            exact hinner a b
      _ = ∑ a : Fin N, ∑ b : Fin N,
          ((r - 1 : ℕ) : ℝ) * (if a = b then 0 else G a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin N, ((r - 1 : ℕ) : ℝ) *
          (∑ b : Fin N, if a = b then 0 else G a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
      _ = ((r - 1 : ℕ) : ℝ) * ∑ a : Fin N, ∑ b : Fin N,
          if a = b then 0 else G a b := by
            rw [Finset.mul_sum]
  have hParentSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N) (r := r) (by omega : 2 ≤ N) f
  have hnorm :
      (1 / (N : ℝ)) * dIn⁻¹ * ((r - 1 : ℕ) : ℝ) =
        ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) * dParent⁻¹ := by
    have hsub : N - 1 - 1 = N - 2 := by omega
    have hNm10 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show N - 1 ≠ 0 by omega)
    have hNm20 : ((N - 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show N - 2 ≠ 0 by omega)
    dsimp [dIn, dParent]
    rw [hsub]
    field_simp [hN0, hNm10, hNm20]
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N, p *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) (r - 1) =>
            _root_.Slice.restrictFnAt hr f i
              ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                (by omega) i).symm T)) =
        (1 / (N : ℝ)) * ∑ i : Fin N, dIn⁻¹ * RIn i := by
          apply congrArg (fun x : ℝ => (1 / (N : ℝ)) * x)
          apply Finset.sum_congr rfl
          intro i hi
          exact hper i
    _ = ((1 / (N : ℝ)) * dIn⁻¹) * ∑ i : Fin N, RIn i := by
          calc
            _ = ∑ i : Fin N, (1 / (N : ℝ)) *
                (dIn⁻¹ * RIn i) := by rw [Finset.mul_sum]
            _ = ∑ i : Fin N, ((1 / (N : ℝ)) * dIn⁻¹) * RIn i := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = ((1 / (N : ℝ)) * dIn⁻¹) * ∑ i : Fin N, RIn i := by
              rw [Finset.mul_sum]
    _ = (1 / (N : ℝ)) * dIn⁻¹ * ∑ i : Fin N, RIn i := by ring
    _ = (1 / (N : ℝ)) * dIn⁻¹ *
          (((r - 1 : ℕ) : ℝ) * ∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else G a b) := by
          rw [hR]
    _ = ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) *
          (dParent⁻¹ * ∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else G a b) := by
          calc
            _ = ((1 / (N : ℝ)) * dIn⁻¹ * ((r - 1 : ℕ) : ℝ)) *
                (∑ a : Fin N, ∑ b : Fin N,
                  if a = b then 0 else G a b) := by ring
            _ = _ := by rw [hnorm]; ring
    _ = ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) *
          matchingAllTranspositionDirichlet f := by
          rw [hParentSq]

/-- For each coordinate `i`, the two weighted fiber Dirichlet forms sum to at most
`N / (N - 2)` times the parent Dirichlet form, obtained by discarding the transpositions that
touch `i`. The coordinate average `matchingAllTranspositionDirichlet_weightedFiber_avg_eq_parent`
is exact and must be used before this truncation. -/

theorem matchingAllTranspositionDirichlet_weightedFiber_le
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) (i : Fin N) :
    (r : ℝ) / (N : ℝ) *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) (r - 1) =>
            _root_.Slice.restrictFnAt hr f i
              ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r) (by omega) i).symm T)) +
      (((N - r : ℕ) : ℝ) / (N : ℝ)) *
        matchingAllTranspositionDirichlet
          (fun T : Slice (N - 1) r =>
            f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
              (by omega) i).symm T).val) ≤
      (N : ℝ) / (N - 2 : ℕ) * matchingAllTranspositionDirichlet f := by
  classical
  let dIn : ℝ := ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ)
  let dParent : ℝ := (N : ℝ) * ((N - 1 : ℕ) : ℝ)
  let G : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
  let RAvoid : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = i ∨ b = i then 0 else if a = b then 0 else G a b
  let RFull : ℝ := ∑ a : Fin N, ∑ b : Fin N,
    if a = b then 0 else G a b
  have hEq := matchingAllTranspositionDirichlet_weightedFiber_eq_avoid
    hN hr hrN f i
  have hParentSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N) (r := r) (by omega : 2 ≤ N) f
  have hSliceNonempty : Nonempty (Slice N r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (le_of_lt hrN))
  have hGnonneg (a b : Fin N) : 0 ≤ G a b := by
    dsimp [G]
    exact mul_nonneg (by norm_num)
      (@Probability.avg_nonneg (Slice N r) inferInstance hSliceNonempty _
        (fun S => sq_nonneg _))
  have hRle : RAvoid ≤ RFull := by
    dsimp [RAvoid, RFull]
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    by_cases htouch : a = i ∨ b = i
    · by_cases hab : a = b
      · rw [ite_eq_left htouch, ite_eq_left hab]
      · rw [ite_eq_left htouch, ite_eq_right hab]
        exact hGnonneg a b
    · by_cases hab : a = b
      · rw [ite_eq_right htouch, ite_eq_left hab]
      · rw [ite_eq_right htouch, ite_eq_right hab]
  have hdIn : 0 < dIn := by
    dsimp [dIn]
    have hleft : 0 < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 by omega)
    have hright : 0 < ((N - 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 - 1 by omega)
    exact mul_pos hleft hright
  have hdParent : 0 < dParent := by
    dsimp [dParent]
    have hNpos : 0 < (N : ℝ) := by positivity
    have hNm1pos : 0 < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 by omega)
    exact mul_pos hNpos hNm1pos
  have hnorm :
      (N : ℝ) / (N - 2 : ℕ) * dParent⁻¹ = dIn⁻¹ := by
    have hsub : N - 2 = N - 1 - 1 := by omega
    dsimp [dIn, dParent]
    rw [hsub]
    field_simp
  rw [hEq, hParentSq]
  change dIn⁻¹ * RAvoid ≤
    (N : ℝ) / (N - 2 : ℕ) * (dParent⁻¹ * RFull)
  calc
    dIn⁻¹ * RAvoid ≤ dIn⁻¹ * RFull := by
      exact mul_le_mul_of_nonneg_left hRle (inv_nonneg.mpr (le_of_lt hdIn))
    _ = (N : ℝ) / (N - 2 : ℕ) * (dParent⁻¹ * RFull) := by
      rw [← hnorm]
      ring

/-- For distinct `a, b`, exactly `N - 2` coordinates avoid both. -/

lemma matchingFin_avoidPair_count
    {N : ℕ} (hN : 3 ≤ N) (a b : Fin N) (hab : a ≠ b) :
    (∑ i : Fin N, if i = a ∨ i = b then (0 : ℝ) else 1) =
      ((N - 2 : ℕ) : ℝ) := by
  have hcount (c : Fin N) :
      (∑ i : Fin N, if i = c then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin N)) c]
    simp
  have hpoint (i : Fin N) :
      (if i = a ∨ i = b then (0 : ℝ) else 1) =
        1 - (if i = a then (1 : ℝ) else 0) -
          (if i = b then (1 : ℝ) else 0) := by
    have hba : ¬ b = a := by
      intro h
      exact hab h.symm
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      simp [hia, hib, hab, hba]
  calc
    (∑ i : Fin N, if i = a ∨ i = b then (0 : ℝ) else 1) =
        ∑ i : Fin N, (1 - (if i = a then (1 : ℝ) else 0) -
          (if i = b then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hpoint i
    _ = (∑ i : Fin N, (1 : ℝ)) -
          (∑ i : Fin N, if i = a then (1 : ℝ) else 0) -
          (∑ i : Fin N, if i = b then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = (N : ℝ) - 1 - 1 := by
          rw [Finset.sum_const, hcount a, hcount b]
          simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = ((N - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ N)]
          ring

/-- Summing a fixed pair contribution `g a b` over the coordinates avoiding `a` and `b` gives
`(N - 2) · g a b`. -/

lemma matchingFin_avoidPair_mul
    {N : ℕ} (hN : 3 ≤ N) (a b : Fin N) (hab : a ≠ b)
    (g : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, if i = a ∨ i = b then (0 : ℝ) else g a b) =
      ((N - 2 : ℕ) : ℝ) * g a b := by
  calc
    (∑ i : Fin N, if i = a ∨ i = b then (0 : ℝ) else g a b) =
        ∑ i : Fin N, (if i = a ∨ i = b then (0 : ℝ) else 1) * g a b := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hia : i = a <;> by_cases hib : i = b <;>
            simp [hia, hib]
    _ = (∑ i : Fin N, if i = a ∨ i = b then (0 : ℝ) else 1) * g a b := by
          rw [Finset.sum_mul]
    _ = ((N - 2 : ℕ) : ℝ) * g a b := by
          rw [matchingFin_avoidPair_count hN a b hab]

/-- The coordinate average of the two weighted fiber Dirichlet forms equals the parent Dirichlet
form. The average has to be formed before any per-coordinate bound is applied, otherwise the
normalization is lost. -/

theorem matchingAllTranspositionDirichlet_weightedFiber_avg_eq_parent
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) :
    (1 / (N : ℝ)) *
        ∑ i : Fin N, (
          ((r : ℝ) / (N : ℝ)) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) (r - 1) =>
                  _root_.Slice.restrictFnAt hr f i
                    ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                      (by omega) i).symm T)) +
            (((N - r : ℕ) : ℝ) / (N : ℝ)) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) r =>
                  f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
                    (by omega) i).symm T).val)) =
      matchingAllTranspositionDirichlet f := by
  classical
  let dIn : ℝ := ((N - 1 : ℕ) : ℝ) * ((N - 1 - 1 : ℕ) : ℝ)
  let dParent : ℝ := (N : ℝ) * ((N - 1 : ℕ) : ℝ)
  let G : Fin N → Fin N → ℝ := fun a b =>
    (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
      (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
  have hsum :
      (∑ i : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else G a b) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else G a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
  have hcount :
      (∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else G a b) =
        ((N - 2 : ℕ) : ℝ) *
          (∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else G a b) := by
    calc
      (∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
          if a = i ∨ b = i then 0 else if a = b then 0 else G a b) =
          ∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else ((N - 2 : ℕ) : ℝ) * G a b := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro b hb
              by_cases hab : a = b
              · simp [hab]
              · simp only [hab, ↓reduceIte]
                simpa only [eq_comm] using
                  matchingFin_avoidPair_mul hN a b hab G
      _ = ∑ a : Fin N, ∑ b : Fin N,
          ((N - 2 : ℕ) : ℝ) * (if a = b then 0 else G a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin N,
          ((N - 2 : ℕ) : ℝ) *
            (∑ b : Fin N, if a = b then 0 else G a b) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
      _ = ((N - 2 : ℕ) : ℝ) *
          (∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else G a b) := by
            rw [Finset.mul_sum]
  have hnorm :
      (1 / (N : ℝ)) * dIn⁻¹ * ((N - 2 : ℕ) : ℝ) = dParent⁻¹ := by
    have hsub : N - 1 - 1 = N - 2 := by omega
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hNm10 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show N - 1 ≠ 0 by omega)
    have hNm20 : ((N - 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show N - 2 ≠ 0 by omega)
    dsimp [dIn, dParent]
    rw [hsub]
    field_simp [hN0, hNm10, hNm20]
  have hParentSq := matchingAllTranspositionDirichlet_eq_orderedSwapSq
    (N := N) (r := r) (by omega : 2 ≤ N) f
  calc
    (1 / (N : ℝ)) *
        ∑ i : Fin N, (
          ((r : ℝ) / (N : ℝ)) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) (r - 1) =>
                  _root_.Slice.restrictFnAt hr f i
                    ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                      (by omega) i).symm T)) +
            (((N - r : ℕ) : ℝ) / (N : ℝ)) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) r =>
                  f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
                    (by omega) i).symm T).val)) =
        (1 / (N : ℝ)) *
          ∑ i : Fin N, (dIn⁻¹ *
            (∑ a : Fin N, ∑ b : Fin N,
              if a = i ∨ b = i then 0 else if a = b then 0 else G a b)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            simpa only [dIn, G] using
              (matchingAllTranspositionDirichlet_weightedFiber_eq_avoid
                hN hr hrN f i)
    _ = (1 / (N : ℝ)) * dIn⁻¹ *
          (∑ i : Fin N, ∑ a : Fin N, ∑ b : Fin N,
            if a = i ∨ b = i then 0 else if a = b then 0 else G a b) := by
          calc
            (1 / (N : ℝ)) *
                ∑ i : Fin N, (dIn⁻¹ *
                  (∑ a : Fin N, ∑ b : Fin N,
                    if a = i ∨ b = i then 0 else if a = b then 0 else G a b)) =
                (1 / (N : ℝ)) * (dIn⁻¹ *
                  (∑ i : Fin N, ∑ a : Fin N, ∑ b : Fin N,
                    if a = i ∨ b = i then 0 else if a = b then 0 else G a b)) := by
                    congr 1
                    rw [Finset.mul_sum]
            _ = _ := by ring
    _ = (1 / (N : ℝ)) * dIn⁻¹ *
          (∑ a : Fin N, ∑ b : Fin N, ∑ i : Fin N,
            if a = i ∨ b = i then 0 else if a = b then 0 else G a b) := by
          rw [hsum]
    _ = (1 / (N : ℝ)) * dIn⁻¹ *
          (((N - 2 : ℕ) : ℝ) *
            (∑ a : Fin N, ∑ b : Fin N,
              if a = b then 0 else G a b)) := by
          rw [hcount]
    _ = dParent⁻¹ *
          (∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else G a b) := by
          calc
            _ = ((1 / (N : ℝ)) * dIn⁻¹ * ((N - 2 : ℕ) : ℝ)) *
              (∑ a : Fin N, ∑ b : Fin N,
                if a = b then 0 else G a b) := by ring
            _ = _ := by rw [hnorm]
    _ = matchingAllTranspositionDirichlet f := by
          simpa [dParent, G] using hParentSq.symm

/-- With child coefficients `cIn` and `cOut`, the coordinate average of the weighted fiber
Dirichlet forms equals `((r - 1) cIn + (N - r - 1) cOut) / 2` times the parent Dirichlet form.
The scalar comparison of coefficients is applied afterwards. -/

theorem matchingAllTranspositionDirichlet_childCoeff_avg_eq_parent
    {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r) (hrN : r < N)
    (f : Slice N r → ℝ) (cIn cOut : ℝ) :
    (1 / (N : ℝ)) *
        ∑ i : Fin N, (
          ((r : ℝ) / (N : ℝ)) * cIn * (((N - 2 : ℕ) : ℝ) / 2) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) (r - 1) =>
                  _root_.Slice.restrictFnAt hr f i
                    ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
                      (by omega) i).symm T)) +
          (((N - r : ℕ) : ℝ) / (N : ℝ)) * cOut *
              (((N - 2 : ℕ) : ℝ) / 2) *
              matchingAllTranspositionDirichlet
                (fun T : Slice (N - 1) r =>
                  f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
                    (by omega) i).symm T).val)) =
      (((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut) / 2 *
        matchingAllTranspositionDirichlet f := by
  classical
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
  let k : ℝ := ((N - 2 : ℕ) : ℝ) / 2
  let DIn : Fin N → ℝ := fun i =>
    matchingAllTranspositionDirichlet
      (fun T : Slice (N - 1) (r - 1) =>
        _root_.Slice.restrictFnAt hr f i
          ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
            (by omega) i).symm T))
  let DOut : Fin N → ℝ := fun i =>
    matchingAllTranspositionDirichlet
      (fun T : Slice (N - 1) r =>
        f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
          (by omega) i).symm T).val)
  let DParent : ℝ := matchingAllTranspositionDirichlet f
  change (1 / (N : ℝ)) * ∑ i : Fin N,
      (p * cIn * k * DIn i + q * cOut * k * DOut i) =
    (((r - 1 : ℕ) : ℝ) * cIn +
      ((N - r - 1 : ℕ) : ℝ) * cOut) / 2 * DParent
  have hTotal :
      (1 / (N : ℝ)) * ∑ i : Fin N, (p * DIn i + q * DOut i) =
        DParent := by
    simpa [p, q, DIn, DOut, DParent] using
      (matchingAllTranspositionDirichlet_weightedFiber_avg_eq_parent
        hN hr hrN f)
  have hPresent :
      (1 / (N : ℝ)) * ∑ i : Fin N, p * DIn i =
        ((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) * DParent := by
    simpa [p, DIn, DParent] using
      (matchingAllTranspositionDirichlet_presentFiber_avg_eq_parent
        hN hr hrN f)
  have hN2 : ((N - 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N - 2 ≠ 0 by omega)
  have hscale (c : ℝ) (g : Fin N → ℝ) :
      (1 / (N : ℝ)) * ∑ i : Fin N, c * g i =
        c * ((1 / (N : ℝ)) * ∑ i : Fin N, g i) := by
    rw [← Finset.mul_sum]
    ring
  have hdecomp :
      (1 / (N : ℝ)) * ∑ i : Fin N,
          (cOut * k * (p * DIn i + q * DOut i) +
            (cIn - cOut) * k * (p * DIn i)) =
        (1 / (N : ℝ)) * ∑ i : Fin N,
          cOut * k * (p * DIn i + q * DOut i) +
        (1 / (N : ℝ)) * ∑ i : Fin N,
          (cIn - cOut) * k * (p * DIn i) := by
    rw [Finset.sum_add_distrib]
    ring
  have hsubNat : N - r - 1 = (N - 2) - (r - 1) := by omega
  have hsub :
      ((N - r - 1 : ℕ) : ℝ) =
        ((N - 2 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) := by
    rw [hsubNat, Nat.cast_sub (by omega : r - 1 ≤ N - 2)]
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N,
        (p * cIn * k * DIn i + q * cOut * k * DOut i) =
        (1 / (N : ℝ)) * ∑ i : Fin N,
          (cOut * k * (p * DIn i + q * DOut i) +
            (cIn - cOut) * k * (p * DIn i)) := by
              apply congrArg (fun x : ℝ => (1 / (N : ℝ)) * x)
              apply Finset.sum_congr rfl
              intro i hi
              ring
    _ = (1 / (N : ℝ)) * ∑ i : Fin N,
          cOut * k * (p * DIn i + q * DOut i) +
        (1 / (N : ℝ)) * ∑ i : Fin N,
          (cIn - cOut) * k * (p * DIn i) := hdecomp
    _ = cOut * k * DParent +
          (cIn - cOut) * k *
            (((r - 1 : ℕ) : ℝ) / ((N - 2 : ℕ) : ℝ) * DParent) := by
          rw [hscale, hscale, hTotal, hPresent]
    _ = (((r - 1 : ℕ) : ℝ) * cIn +
          ((N - r - 1 : ℕ) : ℝ) * cOut) / 2 * DParent := by
            dsimp [k]
            rw [hsub]
            field_simp [hN2]
            ring

/-- The entropy `Ent(u) = E[u log u] - E u · log E u` under the uniform distribution on a finite
type, the normalization of the Bernoulli–Laplace log-Sobolev inequality. -/

noncomputable def matchingFiniteEntropy
    {α : Type*} [Fintype α] (u : α → ℝ) : ℝ :=
  Probability.avg (fun x => u x * Real.log (u x)) -
    Probability.avg u * Real.log (Probability.avg u)

/-- The entropy `matchingFiniteEntropy` of a function on the balanced slice. -/
noncomputable def matchingSliceEntropy
    {n : ℕ} (u : Slice (2 * n) n → ℝ) : ℝ :=
  matchingFiniteEntropy u

theorem matchingFiniteEntropy_rpow_eq
    {α : Type*} [Fintype α] {q : ℝ} (u : α → ℝ)
    (hu : ∀ x, 0 < u x) :
    matchingFiniteEntropy (fun x => u x ^ q) =
      q * Probability.avg (fun x => u x ^ q * Real.log (u x)) -
        Probability.avg (fun x => u x ^ q) *
          Real.log (Probability.avg (fun x => u x ^ q)) := by
  unfold matchingFiniteEntropy
  have hfirst :
      Probability.avg (fun x => u x ^ q * Real.log (u x ^ q)) =
        q * Probability.avg (fun x => u x ^ q * Real.log (u x)) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro x
    rw [Real.log_rpow (hu x)]
    ring
  rw [hfirst]

/-- The slice `Slice N 0` has a single point, so every entropy on it vanishes. Together with
`matchingFiniteEntropy_slice_full` this gives the base cases of the urn induction. -/

theorem matchingFiniteEntropy_slice_zero
    (N : ℕ) (u : Slice N 0 → ℝ) :
    matchingFiniteEntropy u = 0 := by
  classical
  let S₀ : Slice N 0 := ⟨∅, by simp⟩
  have hSliceNonempty : Nonempty (Slice N 0) := ⟨S₀⟩
  have hsubsingleton : ∀ S T : Slice N 0, S = T := by
    intro S T
    apply Subtype.ext
    have hS : S.1 = ∅ := Finset.card_eq_zero.mp (by exact S.2)
    have hT : T.1 = ∅ := Finset.card_eq_zero.mp (by exact T.2)
    rw [hS, hT]
  have hconst : ∀ S : Slice N 0, u S = u S₀ := by
    intro S
    rw [hsubsingleton S S₀]
  have hlog :
      Probability.avg (fun S : Slice N 0 => u S * Real.log (u S)) =
        Probability.avg (fun _ : Slice N 0 => u S₀ * Real.log (u S₀)) := by
    apply Probability.avg_eq_of_const
    intro S
    rw [hconst S]
  have hu : Probability.avg u = Probability.avg (fun _ : Slice N 0 => u S₀) := by
    apply Probability.avg_eq_of_const
    intro S
    exact hconst S
  unfold matchingFiniteEntropy
  rw [hlog, hu,
    @Probability.avg_const (Slice N 0) inferInstance hSliceNonempty
      (u S₀ * Real.log (u S₀)),
    @Probability.avg_const (Slice N 0) inferInstance hSliceNonempty (u S₀)]
  ring

theorem matchingFiniteEntropy_slice_full
    (N : ℕ) (u : Slice N N → ℝ) :
    matchingFiniteEntropy u = 0 := by
  classical
  let S₀ : Slice N N := ⟨Finset.univ, by simp⟩
  have hSliceNonempty : Nonempty (Slice N N) := ⟨S₀⟩
  have hsubsingleton : ∀ S T : Slice N N, S = T := by
    intro S T
    apply Subtype.ext
    have hS : S.1 = (Finset.univ : Finset (Fin N)) := by
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      have hproper : S.1 ⊂ (Finset.univ : Finset (Fin N)) := by
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, by
            intro heq
            exact hx (heq ▸ Finset.mem_univ x)⟩
      have hlt := Finset.card_lt_card hproper
      have hcard : S.1.card = N := by exact S.2
      simp [hcard, Fintype.card_fin] at hlt
    have hT : T.1 = (Finset.univ : Finset (Fin N)) := by
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      have hproper : T.1 ⊂ (Finset.univ : Finset (Fin N)) := by
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, by
            intro heq
            exact hx (heq ▸ Finset.mem_univ x)⟩
      have hlt := Finset.card_lt_card hproper
      have hcard : T.1.card = N := by exact T.2
      simp [hcard, Fintype.card_fin] at hlt
    rw [hS, hT]
  have hconst : ∀ S : Slice N N, u S = u S₀ := by
    intro S
    rw [hsubsingleton S S₀]
  have hlog :
      Probability.avg (fun S : Slice N N => u S * Real.log (u S)) =
        Probability.avg (fun _ : Slice N N => u S₀ * Real.log (u S₀)) := by
    apply Probability.avg_eq_of_const
    intro S
    rw [hconst S]
  have hu : Probability.avg u = Probability.avg (fun _ : Slice N N => u S₀) := by
    apply Probability.avg_eq_of_const
    intro S
    exact hconst S
  unfold matchingFiniteEntropy
  rw [hlog, hu,
    @Probability.avg_const (Slice N N) inferInstance hSliceNonempty
      (u S₀ * Real.log (u S₀)),
    @Probability.avg_const (Slice N N) inferInstance hSliceNonempty (u S₀)]
  ring

/-- The chain rule for entropy over a partition with fibers of equal size `d > 0`: the entropy is
the average conditional entropy plus the entropy of the conditional means. This is the
conditioning step of the Lee–Yau martingale proof. -/

theorem matchingFiniteEntropy_chainRule_of_regularFiber
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (map : Ω → β) (u : Ω → ℝ) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ b : β, Fintype.card {ω : Ω // map ω = b} = d) :
    matchingFiniteEntropy u =
      Probability.avg (fun b : β =>
        matchingFiniteEntropy (fun q : {ω : Ω // map ω = b} => u q.1)) +
      matchingFiniteEntropy (fun b : β =>
        Probability.avg (fun q : {ω : Ω // map ω = b} => u q.1)) := by
  classical
  let m : β → ℝ := fun b =>
    Probability.avg (fun q : {ω : Ω // map ω = b} => u q.1)
  let hlog : Ω → ℝ := fun ω => u ω * Real.log (u ω)
  let hlogFiber : β → ℝ := fun b =>
    Probability.avg (fun q : {ω : Ω // map ω = b} => hlog q.1)
  have hmean : Probability.avg u = Probability.avg m := by
    dsimp [m]
    exact Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos map u hd hreg
  have hlogmean : Probability.avg hlog = Probability.avg hlogFiber := by
    dsimp [hlogFiber]
    exact Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos map hlog hd hreg
  have hdecomp :
      Probability.avg hlogFiber =
        Probability.avg (fun b : β => matchingFiniteEntropy
          (fun q : {ω : Ω // map ω = b} => u q.1)) +
          Probability.avg (fun b : β => m b * Real.log (m b)) := by
    have hpoint : ∀ b : β,
        hlogFiber b =
          matchingFiniteEntropy
              (fun q : {ω : Ω // map ω = b} => u q.1) +
            m b * Real.log (m b) := by
      intro b
      dsimp [hlogFiber, m]
      unfold matchingFiniteEntropy
      ring
    calc
      Probability.avg hlogFiber =
          Probability.avg (fun b : β =>
            (matchingFiniteEntropy
                (fun q : {ω : Ω // map ω = b} => u q.1) +
              m b * Real.log (m b))) := by
            apply Probability.avg_eq_of_const
            intro b
            exact hpoint b
      _ = Probability.avg (fun b : β => matchingFiniteEntropy
          (fun q : {ω : Ω // map ω = b} => u q.1)) +
          Probability.avg (fun b : β => m b * Real.log (m b)) := by
            rw [Probability.avg_add]
  dsimp [matchingFiniteEntropy, hlog, m, hlogFiber] at *
  rw [hlogmean, hdecomp, hmean]
  ring

/-- The weighted entropy `Σ_b w b · u b · log (u b) - (Σ_b w b · u b) · log (Σ_b w b · u b)`, which
appears when a finite partition has fibers of unequal size. -/

noncomputable def matchingWeightedFiniteEntropy
    {β : Type*} [Fintype β] (w : β → ℝ) (u : β → ℝ) : ℝ :=
  (∑ b : β, w b * u b * Real.log (u b)) -
    (∑ b : β, w b * u b) * Real.log (∑ b : β, w b * u b)

/-- Fubini over a partition with nonempty fibers: `E h` is the sum over fibers of the fiber
weight `|fiber| / |Ω|` times the fiber average. The weights are the cardinality ratios, so this
holds for every slice, not only the balanced one. -/

theorem matchingFiniteEntropy_avg_weightedFiber
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (map : Ω → β) (h : Ω → ℝ) (hΩ : 0 < Fintype.card Ω)
    (hfiber : ∀ b : β, 0 < Fintype.card {ω : Ω // map ω = b}) :
    Probability.avg h =
      ∑ b : β,
        ((Fintype.card {ω : Ω // map ω = b} : ℝ) /
          (Fintype.card Ω : ℝ)) *
          Probability.avg (fun q : {ω : Ω // map ω = b} => h q.1) := by
  classical
  have hΩR : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hΩ)
  have hsum :
      (∑ ω : Ω, h ω) =
        ∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1 := by
    calc
      (∑ ω : Ω, h ω) =
          ∑ b : β, ∑ x ∈ (Finset.univ.filter
            (fun ω : Ω => map ω = b)), h x := by
            symm
            exact Finset.sum_fiberwise (Finset.univ : Finset Ω) map h
      _ = ∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1 := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_subtype
          (Finset.univ.filter (fun ω : Ω => map ω = b))
          (by intro x; simp)
          h
  unfold Probability.avg
  rw [hsum]
  calc
    (∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1) /
        (Fintype.card Ω : ℝ) =
        (Fintype.card Ω : ℝ)⁻¹ *
          (∑ b : β, ∑ q : {ω : Ω // map ω = b}, h q.1) := by
            rw [div_eq_inv_mul]
    _ = ∑ b : β, (Fintype.card Ω : ℝ)⁻¹ *
          (∑ q : {ω : Ω // map ω = b}, h q.1) := by
            rw [Finset.mul_sum]
    _ = ∑ b : β,
        ((Fintype.card {ω : Ω // map ω = b} : ℝ) /
          (Fintype.card Ω : ℝ)) *
          ((∑ q : {ω : Ω // map ω = b}, h q.1) /
            (Fintype.card {ω : Ω // map ω = b} : ℝ)) := by
      apply Finset.sum_congr rfl
      intro b hb
      have hbr : (Fintype.card {ω : Ω // map ω = b} : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hfiber b))
      field_simp [hbr, hΩR]
    _ = ∑ b : β,
        ((Fintype.card {ω : Ω // map ω = b} : ℝ) /
          (Fintype.card Ω : ℝ)) *
          Probability.avg (fun q : {ω : Ω // map ω = b} => h q.1) := by
      apply Finset.sum_congr rfl
      intro b hb
      unfold Probability.avg
      rfl

theorem matchingFiniteEntropy_chainRule_of_positiveFiber
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (map : Ω → β) (u : Ω → ℝ) (hΩ : 0 < Fintype.card Ω)
    (hfiber : ∀ b : β, 0 < Fintype.card {ω : Ω // map ω = b}) :
    matchingFiniteEntropy u =
      ∑ b : β,
        ((Fintype.card {ω : Ω // map ω = b} : ℝ) /
          (Fintype.card Ω : ℝ)) *
          matchingFiniteEntropy
            (fun q : {ω : Ω // map ω = b} => u q.1) +
      matchingWeightedFiniteEntropy
        (fun b : β =>
          (Fintype.card {ω : Ω // map ω = b} : ℝ) /
            (Fintype.card Ω : ℝ))
        (fun b : β =>
          Probability.avg (fun q : {ω : Ω // map ω = b} => u q.1)) := by
  classical
  let w : β → ℝ := fun b =>
    (Fintype.card {ω : Ω // map ω = b} : ℝ) / (Fintype.card Ω : ℝ)
  let m : β → ℝ := fun b =>
    Probability.avg (fun q : {ω : Ω // map ω = b} => u q.1)
  let hlog : Ω → ℝ := fun ω => u ω * Real.log (u ω)
  let hlogFiber : β → ℝ := fun b =>
    Probability.avg (fun q : {ω : Ω // map ω = b} => hlog q.1)
  have hmean : Probability.avg u = ∑ b : β, w b * m b := by
    dsimp [w, m]
    exact matchingFiniteEntropy_avg_weightedFiber map u hΩ hfiber
  have hlogmean : Probability.avg hlog = ∑ b : β, w b * hlogFiber b := by
    dsimp [w, hlogFiber]
    exact matchingFiniteEntropy_avg_weightedFiber map hlog hΩ hfiber
  have hdecomp :
      (∑ b : β, w b * hlogFiber b) =
        (∑ b : β, w b *
          matchingFiniteEntropy
            (fun q : {ω : Ω // map ω = b} => u q.1)) +
        ∑ b : β, w b * m b * Real.log (m b) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    dsimp [hlogFiber, m]
    unfold matchingFiniteEntropy
    ring
  dsimp [matchingFiniteEntropy, matchingWeightedFiniteEntropy, hlog, w, m,
    hlogFiber] at *
  rw [hlogmean, hmean, hdecomp]
  ring

theorem matchingSlice_entropy_coordinateChainRule
    {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hrN : r < N)
    (i : Fin N) (u : Slice N r → ℝ) :
    let pType := {S : Slice N r // i ∈ S.1}
    let qType := {S : Slice N r // i ∉ S.1}
    let eIn : Slice (N - 1) (r - 1) ≃ pType :=
      (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
        (by omega) i).symm.trans
        (_root_.Slice.noIn_presentIn_equiv (n := N) (r := r)
          (by omega) i)
    let eOut : Slice (N - 1) r ≃ qType :=
      (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
        (by omega) i).symm
    matchingFiniteEntropy u =
      ((r : ℝ) / (N : ℝ)) * matchingFiniteEntropy
          (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) +
        (((N - r : ℕ) : ℝ) / (N : ℝ)) * matchingFiniteEntropy
          (fun T : Slice (N - 1) r => u (eOut T).1) +
        matchingWeightedFiniteEntropy
          (fun b : Bool => if b then (r : ℝ) / (N : ℝ)
            else ((N - r : ℕ) : ℝ) / (N : ℝ))
          (fun b : Bool =>
            if b then
              Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1)
            else
              Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1)) := by
  classical
  let pType := {S : Slice N r // i ∈ S.1}
  let qType := {S : Slice N r // i ∉ S.1}
  let eIn : Slice (N - 1) (r - 1) ≃ pType :=
    (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
      (by omega) i).symm.trans
      (_root_.Slice.noIn_presentIn_equiv (n := N) (r := r)
        (by omega) i)
  let eOut : Slice (N - 1) r ≃ qType :=
    (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
      (by omega) i).symm
  let map : Slice N r → Bool := fun S => if i ∈ S.1 then true else false
  let pMap := {S : Slice N r // map S = true}
  let qMap := {S : Slice N r // map S = false}
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
  have hSlicePos : 0 < Fintype.card (Slice N r) :=
    _root_.Slice.card_slice_pos (by omega)
  have hPcard : Fintype.card pMap = Fintype.card pType := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [map, hS]
  have hQcard : Fintype.card qMap = Fintype.card qType := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [map, hS]
  have hPcardReal :
      (Fintype.card pMap : ℝ) =
        ((r : ℝ) / (N : ℝ)) * (Fintype.card (Slice N r) : ℝ) := by
    rw [hPcard, _root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total
      (n := N) (r := r) hr (by omega) i
  have hQcardReal :
      (Fintype.card qMap : ℝ) =
        (((N - r : ℕ) : ℝ) / (N : ℝ)) *
          (Fintype.card (Slice N r) : ℝ) := by
    rw [hQcard, _root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_without_coord_eq_prob_times_total
      (n := N) (r := r) hr (by omega) i
  have hPpos : 0 < Fintype.card pMap := by
    have h : (0 : ℝ) < Fintype.card pMap := by
      rw [hPcardReal]
      dsimp [p]
      positivity
    exact_mod_cast h
  have hQpos : 0 < Fintype.card qMap := by
    have h : (0 : ℝ) < Fintype.card qMap := by
      rw [hQcardReal]
      dsimp [q]
      have hNr : 0 < N - r := by omega
      positivity
    exact_mod_cast h
  have hfiber : ∀ b : Bool,
      0 < Fintype.card {S : Slice N r // map S = b} := by
    intro b
    cases b with
    | false =>
        have hcard :
            Fintype.card {S : Slice N r // map S = false} =
              Fintype.card qMap := by
          rfl
        rw [hcard]
        exact hQpos
    | true =>
        have hcard :
            Fintype.card {S : Slice N r // map S = true} =
              Fintype.card pMap := by
          rfl
        rw [hcard]
        exact hPpos
  have hEntropyEquiv {α β : Type} [Fintype α] [Fintype β]
      (e : α ≃ β) (v : β → ℝ) :
      matchingFiniteEntropy (fun a : α => v (e a)) =
        matchingFiniteEntropy v := by
    unfold matchingFiniteEntropy
    have hlog := Probability.avg_equiv e (fun b : β => v b * Real.log (v b))
    have hv := Probability.avg_equiv e v
    rw [show Probability.avg (fun a : α =>
        v (e a) * Real.log (v (e a))) = Probability.avg (fun b : β =>
          v b * Real.log (v b)) by simpa using hlog]
    rw [show Probability.avg (fun a : α => v (e a)) = Probability.avg v by exact hv]
  let eP : pType ≃ pMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [map, hS]
  let eQ : qType ≃ qMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [map, hS]
  have hPEntropy :
      matchingFiniteEntropy (fun x : pMap => u x.1) =
        matchingFiniteEntropy
          (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
    have hMap :
        matchingFiniteEntropy (fun x : pMap => u x.1) =
          matchingFiniteEntropy (fun x : pType => u x.1) := by
      calc
        matchingFiniteEntropy (fun x : pMap => u x.1) =
            matchingFiniteEntropy (fun x : pType => u (eP x).1) := by
              exact (hEntropyEquiv eP (fun x : pMap => u x.1)).symm
        _ = matchingFiniteEntropy (fun x : pType => u x.1) := by
          congr 1
    calc
      matchingFiniteEntropy (fun x : pMap => u x.1) =
          matchingFiniteEntropy (fun x : pType => u x.1) := hMap
      _ = matchingFiniteEntropy
          (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
            exact (hEntropyEquiv eIn (fun x : pType => u x.1)).symm
  have hQEntropy :
      matchingFiniteEntropy (fun x : qMap => u x.1) =
        matchingFiniteEntropy
          (fun T : Slice (N - 1) r => u (eOut T).1) := by
    have hMap :
        matchingFiniteEntropy (fun x : qMap => u x.1) =
          matchingFiniteEntropy (fun x : qType => u x.1) := by
      calc
        matchingFiniteEntropy (fun x : qMap => u x.1) =
            matchingFiniteEntropy (fun x : qType => u (eQ x).1) := by
              exact (hEntropyEquiv eQ (fun x : qMap => u x.1)).symm
        _ = matchingFiniteEntropy (fun x : qType => u x.1) := by
          congr 1
    calc
      matchingFiniteEntropy (fun x : qMap => u x.1) =
          matchingFiniteEntropy (fun x : qType => u x.1) := hMap
      _ = matchingFiniteEntropy
          (fun T : Slice (N - 1) r => u (eOut T).1) := by
            exact (hEntropyEquiv eOut (fun x : qType => u x.1)).symm
  have hPMean :
      Probability.avg (fun x : pMap => u x.1) =
        Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
    calc
      Probability.avg (fun x : pMap => u x.1) =
          Probability.avg (fun x : pType => u (eP x).1) := by
            exact (Probability.avg_equiv eP (fun x : pMap => u x.1)).symm
      _ = Probability.avg (fun x : pType => u x.1) := by
            congr 1
      _ = Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
            exact (Probability.avg_equiv eIn (fun x : pType => u x.1)).symm
  have hQMean :
      Probability.avg (fun x : qMap => u x.1) =
        Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1) := by
    calc
      Probability.avg (fun x : qMap => u x.1) =
          Probability.avg (fun x : qType => u (eQ x).1) := by
            exact (Probability.avg_equiv eQ (fun x : qMap => u x.1)).symm
      _ = Probability.avg (fun x : qType => u x.1) := by
            congr 1
      _ = Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1) := by
            exact (Probability.avg_equiv eOut (fun x : qType => u x.1)).symm
  have hPWeight :
      (Fintype.card pMap : ℝ) / (Fintype.card (Slice N r) : ℝ) = p := by
    rw [hPcardReal]
    dsimp [p]
    field_simp
  have hQWeight :
      (Fintype.card qMap : ℝ) / (Fintype.card (Slice N r) : ℝ) = q := by
    rw [hQcardReal]
    dsimp [q]
    field_simp
  have hTrueWeight :
      (Fintype.card {S : Slice N r // map S = true} : ℝ) /
          (Fintype.card (Slice N r) : ℝ) = p := by
    simpa [pMap, p] using hPWeight
  have hFalseWeight :
      (Fintype.card {S : Slice N r // map S = false} : ℝ) /
          (Fintype.card (Slice N r) : ℝ) = q := by
    simpa [qMap, q] using hQWeight
  have hTrueEntropy :
      matchingFiniteEntropy
          (fun x : {S : Slice N r // map S = true} => u x.1) =
        matchingFiniteEntropy
          (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
    simpa [pMap] using hPEntropy
  have hFalseEntropy :
      matchingFiniteEntropy
          (fun x : {S : Slice N r // map S = false} => u x.1) =
        matchingFiniteEntropy
          (fun T : Slice (N - 1) r => u (eOut T).1) := by
    simpa [qMap] using hQEntropy
  have hBoolSum (g : Bool → ℝ) :
      (∑ b : Bool, g b) = g true + g false := by
    simp [add_comm]
  have hFiberSum :
      (∑ b : Bool,
        ((Fintype.card {S : Slice N r // map S = b} : ℝ) /
          (Fintype.card (Slice N r) : ℝ)) *
          matchingFiniteEntropy
            (fun x : {S : Slice N r // map S = b} => u x.1)) =
        p * matchingFiniteEntropy
            (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) +
          q * matchingFiniteEntropy
            (fun T : Slice (N - 1) r => u (eOut T).1) := by
    rw [hBoolSum, hTrueWeight, hFalseWeight,
      hTrueEntropy, hFalseEntropy]
  have hPOuter :
      Probability.avg (fun x : {S : Slice N r // map S = true} => u x.1) =
        Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) := by
    simpa [pMap] using hPMean
  have hQOuter :
      Probability.avg (fun x : {S : Slice N r // map S = false} => u x.1) =
        Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1) := by
    simpa [qMap] using hQMean
  have hWeighted :
      matchingWeightedFiniteEntropy
          (fun b : Bool =>
            (Fintype.card {S : Slice N r // map S = b} : ℝ) /
              (Fintype.card (Slice N r) : ℝ))
          (fun b : Bool =>
            Probability.avg (fun x : {S : Slice N r // map S = b} => u x.1)) =
        matchingWeightedFiniteEntropy
          (fun b : Bool => if b then p else q)
          (fun b : Bool =>
            if b then
              Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1)
            else
              Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1)) := by
    have hw :
        (fun b : Bool =>
          (Fintype.card {S : Slice N r // map S = b} : ℝ) /
            (Fintype.card (Slice N r) : ℝ)) =
          (fun b : Bool => if b then p else q) := by
      funext b
      cases b
      · simpa [qMap, q] using hQWeight
      · simpa [pMap, p] using hPWeight
    have hm :
        (fun b : Bool =>
          Probability.avg (fun x : {S : Slice N r // map S = b} => u x.1)) =
          (fun b : Bool =>
            if b then
              Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1)
            else
              Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1)) := by
      funext b
      cases b
      · simpa using hQOuter
      · simpa using hPOuter
    rw [hw, hm]
  have hChain := matchingFiniteEntropy_chainRule_of_positiveFiber
    map u hSlicePos hfiber
  change matchingFiniteEntropy u =
    p * matchingFiniteEntropy
        (fun T : Slice (N - 1) (r - 1) => u (eIn T).1) +
      q * matchingFiniteEntropy
        (fun T : Slice (N - 1) r => u (eOut T).1) +
      matchingWeightedFiniteEntropy
        (fun b : Bool => if b then p else q)
        (fun b : Bool =>
          if b then
            Probability.avg (fun T : Slice (N - 1) (r - 1) => u (eIn T).1)
          else
            Probability.avg (fun T : Slice (N - 1) r => u (eOut T).1))
  rw [hChain, hFiberSum, hWeighted]

/-- For `n ≥ 2`, the two fibers `i ∈ S` and `i ∉ S` of the balanced slice have the same positive
cardinality. -/

theorem matchingBalancedSlice_coordinateFiber_card
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n)) :
    ∃ d : ℕ, 0 < d ∧
      ∀ b : Bool,
        Fintype.card {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = b} = d := by
  classical
  have hn_pos : 0 < n := by omega
  have hN_pos : 0 < 2 * n := by omega
  have hn_le_N : n ≤ 2 * n := by omega
  have hcardSlice : 0 < Fintype.card (Slice (2 * n) n) :=
    _root_.Slice.card_slice_pos hn_le_N
  have htrueReal :
      (Fintype.card {S : Slice (2 * n) n // i ∈ S.1} : ℝ) =
        ((n : ℝ) / ((2 * n : ℕ) : ℝ)) *
          (Fintype.card (Slice (2 * n) n) : ℝ) := by
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total
      (n := 2 * n) (r := n) (by omega) hn_le_N i
  have hfalseReal :
      (Fintype.card {S : Slice (2 * n) n // i ∉ S.1} : ℝ) =
        (((2 * n - n : ℕ) : ℝ) / ((2 * n : ℕ) : ℝ)) *
          (Fintype.card (Slice (2 * n) n) : ℝ) := by
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_without_coord_eq_prob_times_total
      (n := 2 * n) (r := n) (by omega) hn_le_N i
  have hsub : 2 * n - n = n := by omega
  have hcardEqReal :
      (Fintype.card {S : Slice (2 * n) n // i ∈ S.1} : ℝ) =
        (Fintype.card {S : Slice (2 * n) n // i ∉ S.1} : ℝ) := by
    rw [htrueReal, hfalseReal, hsub]
  have hcardEq :
      Fintype.card {S : Slice (2 * n) n // i ∈ S.1} =
        Fintype.card {S : Slice (2 * n) n // i ∉ S.1} := by
    exact_mod_cast hcardEqReal
  let d : ℕ := Fintype.card {S : Slice (2 * n) n // i ∉ S.1}
  have hd : 0 < d := by
    dsimp [d]
    have hnum : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hden : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast hN_pos
    have hcard : (0 : ℝ) < Fintype.card (Slice (2 * n) n) := by
      exact_mod_cast hcardSlice
    have hpos : (0 : ℝ) <
        (Fintype.card {S : Slice (2 * n) n // i ∉ S.1} : ℝ) := by
      rw [hfalseReal, hsub]
      positivity
    exact_mod_cast hpos
  have hfalseMap :
      Fintype.card {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = false} =
        Fintype.card {S : Slice (2 * n) n // i ∉ S.1} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  have htrueMap :
      Fintype.card {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = true} =
        Fintype.card {S : Slice (2 * n) n // i ∈ S.1} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  refine ⟨d, hd, ?_⟩
  intro b
  cases b with
  | false =>
      simpa only [d] using hfalseMap
  | true =>
      rw [htrueMap, hcardEq]

/-- The entropy chain rule on the balanced slice for the partition by membership of the
coordinate `i`. -/

theorem matchingBalancedSlice_entropy_coordinateChainRule
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (u : Slice (2 * n) n → ℝ) :
    ∃ d : ℕ, 0 < d ∧
      matchingFiniteEntropy u =
        Probability.avg (fun b : Bool =>
          matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
            (if i ∈ S.1 then true else false) = b} => u q.1)) +
        matchingFiniteEntropy (fun b : Bool =>
          Probability.avg (fun q : {S : Slice (2 * n) n //
            (if i ∈ S.1 then true else false) = b} => u q.1)) := by
  rcases matchingBalancedSlice_coordinateFiber_card hn i with ⟨d, hd, hreg⟩
  refine ⟨d, hd, ?_⟩
  exact matchingFiniteEntropy_chainRule_of_regularFiber
    (map := fun S : Slice (2 * n) n =>
      if i ∈ S.1 then true else false) u hd hreg

/-- The two-point inequality `Ent(a², b²) ≤ (a - b)² / 2` for the uniform distribution on
`Bool`, from Boolean analysis. In the Lee–Yau urn induction it is applied to the conditional
means of the two urns; it is not a tensorization argument on the cube. -/

theorem matchingFiniteEntropy_bool_square_le (a b : ℝ) :
    matchingFiniteEntropy (fun x : Bool => if x then a ^ 2 else b ^ 2) ≤
      (a - b) ^ 2 / 2 := by
  simpa [matchingFiniteEntropy, Probability.avg, Boolean.Cube.gap] using
    (Boolean.Cube.gap_sq_le a b)

/-- The two-point log-Sobolev coefficient for weights `p, q`: the logarithmic-mean quotient
`p q (log p - log q) / (p - q)`, with its limit value `1 / 2` when `p = q`. -/

noncomputable def matchingBernoulliLogSobolevCoeff (p q : ℝ) : ℝ :=
  if p = q then 1 / 2 else
    p * q * (Real.log p - Real.log q) / (p - q)

lemma matchingBernoulliLogSobolevCoeff_pos
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 < matchingBernoulliLogSobolevCoeff p q := by
  by_cases hpq : p = q
  · simp [matchingBernoulliLogSobolevCoeff, hpq]
  · simp only [matchingBernoulliLogSobolevCoeff, hpq, ↓reduceIte]
    have hpqpos : 0 < p * q := mul_pos hp hq
    rcases lt_or_gt_of_ne hpq with hpq' | hqp'
    · have hlog : Real.log p < Real.log q :=
        Real.strictMonoOn_log hp hq hpq'
      have hnum : p * q * (Real.log p - Real.log q) < 0 :=
        mul_neg_of_pos_of_neg hpqpos (sub_neg.mpr hlog)
      exact div_pos_of_neg_of_neg hnum (sub_neg.mpr hpq')
    · have hlog : Real.log q < Real.log p :=
        Real.strictMonoOn_log hq hp hqp'
      have hnum : 0 < p * q * (Real.log p - Real.log q) :=
        mul_pos hpqpos (sub_pos.mpr hlog)
      exact div_pos hnum (sub_pos.mpr hqp')

lemma matchingBernoulliLogSobolevCoeff_symm (p q : ℝ) :
    matchingBernoulliLogSobolevCoeff q p =
      matchingBernoulliLogSobolevCoeff p q := by
  by_cases hpq : p = q
  · simp [matchingBernoulliLogSobolevCoeff, hpq]
  · have hqp : q ≠ p := by
      intro h
      exact hpq h.symm
    simp [matchingBernoulliLogSobolevCoeff, hpq, hqp]
    field_simp [hpq, hqp]
    ring

lemma matchingLogRatio_lower_bound {x : ℝ} (hx : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x := by
  let ell : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hell_cont : ContinuousOn ell (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have htplus : t + 1 ≠ 0 := by nlinarith
    have hnum : ContinuousAt (fun z : ℝ => z - 1) t := by
      exact continuous_id.continuousAt.sub continuous_const.continuousAt
    have hden : ContinuousAt (fun z : ℝ => z + 1) t := by
      exact continuous_id.continuousAt.add continuous_const.continuousAt
    have hcont := (Real.continuousAt_log htne).sub
      ((hnum.div hden htplus).const_mul 2)
    have hfun :
        (Real.log - (fun y : ℝ => 2 * ((fun z : ℝ => z - 1) /
          (fun z : ℝ => z + 1)) y)) = ell := by
      funext z
      simp [ell]
      ring
    rw [hfun] at hcont
    exact hcont.continuousWithinAt
  have hell_deriv :
      ∀ t ∈ Set.Ioo (1 : ℝ) x,
        HasDerivWithinAt ell
          (((t - 1) ^ 2) / (t * (t + 1) ^ 2))
          (Set.Ioo (1 : ℝ) x) t := by
    intro t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have htplus : t + 1 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun z : ℝ => Real.log z) (1 / t) t := by
      simpa [one_div] using (Real.hasDerivAt_log htne)
    have hnum : HasDerivAt (fun z : ℝ => z - 1) 1 t := by
      have h := (hasDerivAt_id t).sub (hasDerivAt_const t 1)
      have hfun : id - (fun _ : ℝ => 1) = (fun z : ℝ => z - 1) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hden : HasDerivAt (fun z : ℝ => z + 1) 1 t := by
      have h := (hasDerivAt_id t).add (hasDerivAt_const t 1)
      have hfun : id + (fun _ : ℝ => 1) = (fun z : ℝ => z + 1) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hquot := hnum.div hden htplus
    have h := hlog.sub (hquot.const_mul 2)
    have hderiv :
        (1 / t - 2 * ((1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2)) =
          ((t - 1) ^ 2) / (t * (t + 1) ^ 2) := by
      field_simp [htne, htplus]
      ring
    have h' := h.congr_deriv hderiv
    have hfun :
        ((fun z : ℝ => Real.log z) -
          (fun y : ℝ => 2 * ((fun z : ℝ => z - 1) /
            (fun z : ℝ => z + 1)) y)) = ell := by
      funext z
      simp [ell]
      ring
    rw [hfun] at h'
    exact h'.hasDerivWithinAt
  have hell_strict : StrictMonoOn ell (Set.Icc (1 : ℝ) x) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos
      (convex_Icc (𝕜 := ℝ) (1 : ℝ) x)
    · exact hell_cont
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      simpa [interior_Icc] using (hell_deriv t hmem)
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      have htgt : 1 < t := hmem.1
      have htpos : 0 < t := lt_trans zero_lt_one htgt
      have htplus : 0 < t + 1 := by nlinarith
      exact div_pos (sq_pos_of_pos (sub_pos.mpr htgt))
        (mul_pos htpos (sq_pos_of_pos htplus))
  have hlt := hell_strict
    (show (1 : ℝ) ∈ Set.Icc 1 x from ⟨le_rfl, le_of_lt hx⟩)
    (show x ∈ Set.Icc 1 x from ⟨le_of_lt hx, le_rfl⟩) hx
  simpa [ell] using hlt

lemma matchingBernoulliLogSobolevCoeff_ge_two_mul_of_q_lt_p
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hqp : q < p) :
    2 * p * q ≤ matchingBernoulliLogSobolevCoeff p q := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hratio : 1 < p / q := by
    apply (lt_div_iff₀ hq).2
    nlinarith
  have hlogbound := matchingLogRatio_lower_bound hratio
  have hleft : 2 * (p / q - 1) / (p / q + 1) = 2 * (p - q) := by
    field_simp [hqne]
    nlinarith [hpq]
  have hlogratio : Real.log (p / q) = Real.log p - Real.log q := by
    rw [Real.log_div hpne hqne]
  have hlogdiff : 2 * (p - q) < Real.log p - Real.log q := by
    rw [← hlogratio, ← hleft]
    exact hlogbound
  have hpqne : p ≠ q := by linarith
  have hdiffpos : 0 < p - q := sub_pos.mpr hqp
  have hpqpos : 0 < p * q := mul_pos hp hq
  have hmul : 2 * p * q * (p - q) <
      p * q * (Real.log p - Real.log q) := by
    have hmul' := mul_lt_mul_of_pos_left hlogdiff hpqpos
    nlinarith
  simp only [matchingBernoulliLogSobolevCoeff, hpqne, ↓reduceIte]
  exact (le_div_iff₀ hdiffpos).2 hmul.le

lemma matchingBernoulliLogSobolevCoeff_ge_two_mul
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    2 * p * q ≤ matchingBernoulliLogSobolevCoeff p q := by
  by_cases hpq' : p = q
  · subst q
    have hpval : p = 1 / 2 := by linarith
    simp [matchingBernoulliLogSobolevCoeff, hpval]
  · by_cases hp_gt : q < p
    · exact matchingBernoulliLogSobolevCoeff_ge_two_mul_of_q_lt_p
        p q hp hq hpq hp_gt
    · have hp_lt : p < q := lt_of_le_of_ne (le_of_not_gt hp_gt) hpq'
      have hpq_swapped : q + p = 1 := by linarith [hpq]
      have hswap := matchingBernoulliLogSobolevCoeff_ge_two_mul_of_q_lt_p
        q p hq hp hpq_swapped hp_lt
      rw [matchingBernoulliLogSobolevCoeff_symm] at hswap
      simpa [mul_comm, mul_left_comm, mul_assoc] using hswap

lemma matchingWeightedFiniteEntropy_bool_square_normalize
    (p q x b : ℝ) (hp : 0 < p) (hq : 0 < q) (hb : 0 < b) :
    matchingWeightedFiniteEntropy
        (fun z : Bool => if z then p else q)
        (fun z : Bool => if z then (x * b) ^ 2 else b ^ 2) =
      b ^ 2 * (p * x ^ 2 * Real.log (x ^ 2) -
        (p * x ^ 2 + q) * Real.log (p * x ^ 2 + q)) := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hmean : p * (x * b) ^ 2 + q * b ^ 2 =
      b ^ 2 * (p * x ^ 2 + q) := by ring
  have hpos : 0 < p * x ^ 2 + q := by
    nlinarith [sq_nonneg x]
  by_cases hx : x = 0
  · subst x
    have hlogqb : Real.log (q * b ^ 2) =
        Real.log q + Real.log (b ^ 2) := by
      rw [Real.log_mul (ne_of_gt hq) (pow_ne_zero 2 hbne)]
    simp [matchingWeightedFiniteEntropy, hlogqb]
    ring
  · have hxne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hlogxb : Real.log ((x * b) ^ 2) =
        Real.log (x ^ 2) + Real.log (b ^ 2) := by
      rw [mul_pow, Real.log_mul hxne (pow_ne_zero 2 hbne)]
    have hlogmean :
        Real.log (b ^ 2 * (p * x ^ 2 + q)) =
          Real.log (b ^ 2) + Real.log (p * x ^ 2 + q) := by
      rw [Real.log_mul (pow_ne_zero 2 hbne) (ne_of_gt hpos)]
    simp [matchingWeightedFiniteEntropy, hmean, hlogxb, hlogmean]
    ring

/-- The two-point entropy of `(x², 1)` under weights `(p, q)`:
`p x² log (x²) - (p x² + q) log (p x² + q)`. -/
noncomputable def matchingBernoulliScalarEntropy (p q x : ℝ) : ℝ :=
  p * x ^ 2 * Real.log (x ^ 2) -
    (p * x ^ 2 + q) * Real.log (p * x ^ 2 + q)

lemma matchingBernoulliScalarEntropy_hasDerivAt
    (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) (hx : x ≠ 0) :
    HasDerivAt (matchingBernoulliScalarEntropy p q)
      (2 * p * x * (Real.log (x ^ 2) -
        Real.log (p * x ^ 2 + q))) x := by
  change HasDerivAt
    (fun z : ℝ =>
      p * z ^ 2 * Real.log (z ^ 2) -
        (p * z ^ 2 + q) * Real.log (p * z ^ 2 + q))
    (2 * p * x * (Real.log (x ^ 2) -
      Real.log (p * x ^ 2 + q))) x
  let sq : ℝ → ℝ := fun z => z * z
  have hsq : HasDerivAt sq (2 * x) x := by
    dsimp [sq]
    have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have hfun : id * id = (fun z : ℝ => z * z) := by
      funext z
      rfl
    rw [hfun] at h
    have hderiv : (1 * id x + id x * 1) = 2 * x := by
      simp [id_eq]
      ring
    exact h.congr_deriv hderiv
  have hx2 : sq x ≠ 0 := by
    dsimp [sq]
    exact mul_ne_zero hx hx
  have hfirst0 :
      HasDerivAt (fun z : ℝ => sq z * Real.log (sq z))
        ((Real.log (sq x) + 1) * (2 * x)) x := by
    have hcore := Real.hasDerivAt_mul_log (x := sq x) hx2
    have h := hcore.comp x hsq
    change HasDerivAt ((fun t : ℝ => t * Real.log t) ∘ sq)
      ((Real.log (sq x) + 1) * (2 * x)) x
    exact h
  have hfirst :
      HasDerivAt (fun z : ℝ => p * (sq z * Real.log (sq z)))
        (p * ((Real.log (sq x) + 1) * (2 * x))) x :=
    hfirst0.const_mul p
  let m : ℝ → ℝ := fun z => p * sq z + q
  have hm : HasDerivAt m (p * (2 * x)) x := by
    dsimp [m]
    have h := hsq.const_mul p
    exact h.add_const q
  have hmpos : 0 < m x := by
    dsimp [m, sq]
    nlinarith [sq_nonneg x]
  have hmne : m x ≠ 0 := ne_of_gt hmpos
  have hsecond :
      HasDerivAt (fun z : ℝ => m z * Real.log (m z))
        ((Real.log (m x) + 1) * (p * (2 * x))) x := by
    have hcore := Real.hasDerivAt_mul_log (x := m x) hmne
    have h := hcore.comp x hm
    change HasDerivAt ((fun t : ℝ => t * Real.log t) ∘ m)
      ((Real.log (m x) + 1) * (p * (2 * x))) x
    exact h
  have h := hfirst.sub hsecond
  have h' : HasDerivAt
      (fun z : ℝ => p * (sq z * Real.log (sq z)) -
        m z * Real.log (m z))
      (p * ((Real.log (sq x) + 1) * (2 * x)) -
        (Real.log (m x) + 1) * (p * (2 * x))) x := by
    change HasDerivAt
      ((fun z : ℝ => p * (sq z * Real.log (sq z))) -
        (fun z : ℝ => m z * Real.log (m z)))
      (p * ((Real.log (sq x) + 1) * (2 * x)) -
        (Real.log (m x) + 1) * (p * (2 * x))) x
    exact h
  have hfun :
      (fun z : ℝ => p * (sq z * Real.log (sq z)) -
        m z * Real.log (m z)) =
      (fun z => p * z ^ 2 * Real.log (z ^ 2) -
        (p * z ^ 2 + q) * Real.log (p * z ^ 2 + q)) := by
    funext z
    simp [sq, m, pow_two, mul_assoc]
  rw [hfun] at h'
  have hderiv :
      p * ((Real.log (sq x) + 1) * (2 * x)) -
        ((Real.log (m x) + 1) * (p * (2 * x))) =
      2 * p * x * (Real.log (x ^ 2) -
        Real.log (p * x ^ 2 + q)) := by
    simp [sq, m, pow_two]
    ring
  exact h'.congr_deriv hderiv

lemma matchingBernoulliScalarEntropy_sharpRatio_eq
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    matchingBernoulliScalarEntropy p q (q / p) =
      matchingBernoulliLogSobolevCoeff p q * (q / p - 1) ^ 2 := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hratio : q / p ≠ 0 := div_ne_zero hqne hpne
  have hlogratio : Real.log (q / p) = Real.log q - Real.log p := by
    rw [Real.log_div hqne hpne]
  have hm : p * (q / p) ^ 2 + q = q / p := by
    field_simp [hpne]
    nlinarith [hpq]
  have hlogsquare :
      Real.log ((q / p) ^ 2) = 2 * (Real.log q - Real.log p) := by
    rw [pow_two, Real.log_mul hratio hratio]
    rw [hlogratio]
    ring
  by_cases hpq' : p = q
  · subst q
    have hpnorm : p = 1 / 2 := by linarith
    rw [hpnorm]
    norm_num [matchingBernoulliScalarEntropy, matchingBernoulliLogSobolevCoeff]
  · have hqeq : q = 1 - p := by linarith
    simp only [matchingBernoulliScalarEntropy, matchingBernoulliLogSobolevCoeff,
      hpq', ↓reduceIte]
    rw [hm, hlogsquare, hlogratio]
    field_simp [hpne, hpq']
    rw [hqeq]
    ring

lemma matchingBernoulliScalarGap_sharpRatio_stationary
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    matchingBernoulliLogSobolevCoeff p q * (q / p - 1) =
      p * (q / p) *
        (Real.log ((q / p) ^ 2) -
          Real.log (p * (q / p) ^ 2 + q)) := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hratio : q / p ≠ 0 := div_ne_zero hqne hpne
  have hm : p * (q / p) ^ 2 + q = q / p := by
    field_simp [hpne]
    nlinarith [hpq]
  have hlogsquare :
      Real.log ((q / p) ^ 2) = 2 * (Real.log q - Real.log p) := by
    rw [pow_two, Real.log_mul hratio hratio]
    rw [Real.log_div hqne hpne]
    ring
  by_cases hpq' : p = q
  · subst q
    have hpnorm : p = 1 / 2 := by linarith
    rw [hpnorm]
    norm_num [matchingBernoulliLogSobolevCoeff]
  · simp only [matchingBernoulliLogSobolevCoeff, hpq', ↓reduceIte]
    rw [hm, hlogsquare, Real.log_div hqne hpne]
    have hqeq : q = 1 - p := by linarith
    field_simp [hpne, hpq']
    rw [hqeq]
    ring

/-- `(q + p r) log (p r² + q) - 2 p r log r`. The derivative of
`matchingBernoulliScalarQuotient p q` at `r` is `2 · (this) / (r - 1)³`
(`matchingBernoulliScalarQuotient_hasDerivAt`). -/
noncomputable def matchingBernoulliScalarQuotientNumerator
    (p q r : ℝ) : ℝ :=
  (q + p * r) * Real.log (p * r ^ 2 + q) -
    2 * p * r * Real.log r

lemma matchingBernoulliScalarQuotientNumerator_hasDerivAt
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    HasDerivAt (matchingBernoulliScalarQuotientNumerator p q)
      (p * (Real.log (p * r ^ 2 + q) - Real.log (r ^ 2) +
        (2 * q * (r - 1)) / (p * r ^ 2 + q))) r := by
  change HasDerivAt
    (fun z : ℝ =>
      (q + p * z) * Real.log (p * z ^ 2 + q) -
        2 * p * z * Real.log z)
    (p * (Real.log (p * r ^ 2 + q) - Real.log (r ^ 2) +
      (2 * q * (r - 1)) / (p * r ^ 2 + q))) r
  let sq : ℝ → ℝ := fun z => z * z
  have hsq : HasDerivAt sq (2 * r) r := by
    dsimp [sq]
    have h := (hasDerivAt_id r).mul (hasDerivAt_id r)
    have hfun : id * id = (fun z : ℝ => z * z) := by
      funext z
      rfl
    rw [hfun] at h
    have hderiv : (1 * id r + id r * 1) = 2 * r := by
      simp [id_eq]
      ring
    exact h.congr_deriv hderiv
  have hr2ne : sq r ≠ 0 := by
    dsimp [sq]
    exact mul_ne_zero (ne_of_gt hr) (ne_of_gt hr)
  let m : ℝ → ℝ := fun z => p * sq z + q
  have hm : HasDerivAt m (p * (2 * r)) r := by
    dsimp [m]
    exact (hsq.const_mul p).add_const q
  have hmpos : 0 < m r := by
    dsimp [m, sq]
    nlinarith [sq_nonneg r]
  have hmne : m r ≠ 0 := ne_of_gt hmpos
  have hlogm :
      HasDerivAt (fun z : ℝ => Real.log (m z))
        ((p * (2 * r)) / m r) r := by
    have h := (Real.hasDerivAt_log hmne).comp r hm
    change HasDerivAt (Real.log ∘ m) ((p * (2 * r)) / m r) r
    exact h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hlin : HasDerivAt (fun z : ℝ => q + p * z) p r := by
    have h := (hasDerivAt_const r q).add
      ((hasDerivAt_const r p).mul (hasDerivAt_id r))
    have hfun :
        (fun z : ℝ => q + p * z) =
          (fun z : ℝ => q) + (fun z : ℝ => p * z) := by
      funext z
      rfl
    rw [hfun]
    exact h.congr_deriv (by simp [id_eq, mul_comm])
  have hfirst :
      HasDerivAt (fun z : ℝ => (q + p * z) * Real.log (m z))
        (p * Real.log (m r) +
          (q + p * r) * ((p * (2 * r)) / m r)) r :=
    hlin.mul hlogm
  have hthird :
      HasDerivAt (fun z : ℝ => 2 * p * (z * Real.log z))
        (2 * p * (Real.log r + 1)) r := by
    have hcore := Real.hasDerivAt_mul_log (x := r) (ne_of_gt hr)
    have h := (hcore.comp r (hasDerivAt_id r)).const_mul (2 * p)
    change HasDerivAt (fun z : ℝ => 2 * p * (z * Real.log z))
      (2 * p * (Real.log r + 1)) r
    exact h.congr_deriv (by simp)
  have h := hfirst.sub hthird
  have h' : HasDerivAt
      (fun z : ℝ => (q + p * z) * Real.log (m z) -
        2 * p * (z * Real.log z))
      (p * Real.log (m r) +
          (q + p * r) * ((p * (2 * r)) / m r) -
        2 * p * (Real.log r + 1)) r := by
    change HasDerivAt
      ((fun z : ℝ => (q + p * z) * Real.log (m z)) -
        (fun z : ℝ => 2 * p * (z * Real.log z)))
      _ r
    exact h
  have hfun :
      (fun z : ℝ => (q + p * z) * Real.log (m z) -
        2 * p * (z * Real.log z)) =
      (fun z : ℝ =>
        (q + p * z) * Real.log (p * z ^ 2 + q) -
          2 * p * z * Real.log z) := by
    funext z
    simp [m, sq, pow_two]
    ring
  rw [hfun] at h'
  have hderiv :
      p * Real.log (m r) +
          (q + p * r) * ((p * (2 * r)) / m r) -
        2 * p * (Real.log r + 1) =
      p * (Real.log (p * r ^ 2 + q) - Real.log (r ^ 2) +
        (2 * q * (r - 1)) / (p * r ^ 2 + q)) := by
    rw [show m r = p * r ^ 2 + q by simp [m, sq, pow_two]]
    rw [show Real.log (r ^ 2) = Real.log r + Real.log r by
      rw [pow_two, Real.log_mul (ne_of_gt hr) (ne_of_gt hr)]]
    field_simp [hmne]
    ring
  exact h'.congr_deriv hderiv

lemma matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    HasDerivAt
      (fun z : ℝ =>
        p * (Real.log (p * z ^ 2 + q) - Real.log (z ^ 2) +
          (2 * q * (z - 1)) / (p * z ^ 2 + q)))
      (2 * p * q * (r - 1) * (q - p * r ^ 2) /
        (r * (p * r ^ 2 + q) ^ 2)) r := by
  let sq : ℝ → ℝ := fun z => z * z
  have hsq : HasDerivAt sq (2 * r) r := by
    dsimp [sq]
    have h := (hasDerivAt_id r).mul (hasDerivAt_id r)
    have hfun : id * id = (fun z : ℝ => z * z) := by
      funext z
      rfl
    rw [hfun] at h
    have hderiv : (1 * id r + id r * 1) = 2 * r := by
      simp [id_eq]
      ring
    exact h.congr_deriv hderiv
  have hrne : r ≠ 0 := ne_of_gt hr
  have hrsqne : sq r ≠ 0 := by
    dsimp [sq]
    exact mul_ne_zero hrne hrne
  let m : ℝ → ℝ := fun z => p * sq z + q
  have hm : HasDerivAt m (p * (2 * r)) r := by
    dsimp [m]
    exact (hsq.const_mul p).add_const q
  have hmpos : 0 < m r := by
    dsimp [m, sq]
    nlinarith [sq_nonneg r]
  have hmne : m r ≠ 0 := ne_of_gt hmpos
  have hlogm :
      HasDerivAt (fun z : ℝ => Real.log (m z))
        ((p * (2 * r)) / m r) r := by
    have h := (Real.hasDerivAt_log hmne).comp r hm
    change HasDerivAt (Real.log ∘ m) ((p * (2 * r)) / m r) r
    exact h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hlogsq :
      HasDerivAt (fun z : ℝ => Real.log (sq z))
        ((2 * r) / sq r) r := by
    have h := (Real.hasDerivAt_log hrsqne).comp r hsq
    change HasDerivAt (Real.log ∘ sq) ((2 * r) / sq r) r
    exact h.congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hnum :
      HasDerivAt (fun z : ℝ => 2 * q * (z - 1)) (2 * q) r := by
    have h := (hasDerivAt_const r (2 * q)).mul
      ((hasDerivAt_id r).sub (hasDerivAt_const r 1))
    change HasDerivAt
      ((fun z : ℝ => 2 * q) * (fun z : ℝ => z - 1)) (2 * q) r
    exact h.congr_deriv (by simp [id_eq])
  have hfrac :
      HasDerivAt (fun z : ℝ => (2 * q * (z - 1)) / m z)
        ((2 * q * m r - (2 * q * (r - 1)) * (p * (2 * r))) /
          (m r) ^ 2) r :=
    hnum.div hm hmne
  have hsum :
      HasDerivAt
        (fun z : ℝ =>
          Real.log (m z) - Real.log (sq z) +
            (2 * q * (z - 1)) / m z)
        ((p * (2 * r)) / m r - (2 * r) / sq r +
          (2 * q * m r - (2 * q * (r - 1)) * (p * (2 * r))) /
            (m r) ^ 2) r := by
    exact (hlogm.sub hlogsq).add hfrac
  have hmul := hsum.const_mul p
  have hfun :
      (fun z : ℝ =>
          p * (Real.log (m z) - Real.log (sq z) +
            (2 * q * (z - 1)) / m z)) =
      (fun z : ℝ =>
        p * (Real.log (p * z ^ 2 + q) - Real.log (z ^ 2) +
          (2 * q * (z - 1)) / (p * z ^ 2 + q))) := by
    funext z
    simp [m, sq, pow_two]
  rw [hfun] at hmul
  have hderiv :
      p * ((p * (2 * r)) / m r - (2 * r) / sq r +
          (2 * q * m r - (2 * q * (r - 1)) * (p * (2 * r))) /
            (m r) ^ 2) =
        2 * p * q * (r - 1) * (q - p * r ^ 2) /
          (r * (p * r ^ 2 + q) ^ 2) := by
    rw [show m r = p * r ^ 2 + q by simp [m, sq, pow_two]]
    rw [show sq r = r ^ 2 by simp [sq, pow_two]]
    field_simp [hrne, hmne]
    ring
  exact hmul.congr_deriv hderiv

/-- The derivative in `r` of `matchingBernoulliScalarQuotientNumerator p q`. -/
def matchingBernoulliScalarQuotientNumeratorPrime (p q r : ℝ) : ℝ :=
  p * (Real.log (p * r ^ 2 + q) - Real.log (r ^ 2) +
    (2 * q * (r - 1)) / (p * r ^ 2 + q))

/-- The derivative in `r` of `matchingBernoulliScalarQuotientNumeratorPrime p q`. -/
def matchingBernoulliScalarQuotientNumeratorSecond (p q r : ℝ) : ℝ :=
  2 * p * q * (r - 1) * (q - p * r ^ 2) /
    (r * (p * r ^ 2 + q) ^ 2)

lemma matchingBernoulliScalarQuotientNumeratorPrime_antitone
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0) :
    AntitoneOn (matchingBernoulliScalarQuotientNumeratorPrime p q) (Set.Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumeratorPrime_monotone
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, 0 ≤ matchingBernoulliScalarQuotientNumeratorSecond p q x) :
    MonotoneOn (matchingBernoulliScalarQuotientNumeratorPrime p q) (Set.Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumeratorPrime_strictAnti
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, matchingBernoulliScalarQuotientNumeratorSecond p q x < 0) :
    StrictAntiOn (matchingBernoulliScalarQuotientNumeratorPrime p q) (Set.Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumerator_monotone
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, 0 ≤ matchingBernoulliScalarQuotientNumeratorPrime p q x) :
    MonotoneOn (matchingBernoulliScalarQuotientNumerator p q) (Set.Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumerator_strictAnti
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, matchingBernoulliScalarQuotientNumeratorPrime p q x < 0) :
    StrictAntiOn (matchingBernoulliScalarQuotientNumerator p q) (Set.Icc a b) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumerator_concave
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a)
    (hsgn : ∀ x ∈ Set.Ioo a b, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0) :
    ConcaveOn ℝ (Set.Icc a b) (matchingBernoulliScalarQuotientNumerator p q) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq hxp).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    exact (matchingBernoulliScalarQuotientNumerator_deriv_hasDerivAt
      p q x hp hq (lt_trans ha hxi.1)).hasDerivWithinAt
  · intro x hx
    exact hsgn x (by simpa [interior_Icc] using hx)

lemma matchingBernoulliScalarQuotientNumerator_log_ratio_bound {x : ℝ} (hx : 1 < x) :
    2 * (x - 1) / (x + 1) < Real.log x := by
  let ell : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hell_cont : ContinuousOn ell (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have htplus : t + 1 ≠ 0 := by nlinarith
    have hnum : ContinuousAt (fun z : ℝ => z - 1) t := by
      exact continuous_id.continuousAt.sub continuous_const.continuousAt
    have hden : ContinuousAt (fun z : ℝ => z + 1) t := by
      exact continuous_id.continuousAt.add continuous_const.continuousAt
    have hcont := (Real.continuousAt_log htne).sub
      ((hnum.div hden htplus).const_mul 2)
    have hfun :
        (Real.log - (fun y : ℝ => 2 * ((fun z : ℝ => z - 1) /
          (fun z : ℝ => z + 1)) y)) = ell := by
      funext z
      simp [ell]
      ring
    rw [hfun] at hcont
    exact hcont.continuousWithinAt
  have hell_deriv :
      ∀ t ∈ Set.Ioo (1 : ℝ) x,
        HasDerivWithinAt ell
          (((t - 1) ^ 2) / (t * (t + 1) ^ 2))
          (Set.Ioo (1 : ℝ) x) t := by
    intro t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have htplus : t + 1 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun z : ℝ => Real.log z) (1 / t) t := by
      simpa [one_div] using (Real.hasDerivAt_log htne)
    have hnum : HasDerivAt (fun z : ℝ => z - 1) 1 t := by
      have h := (hasDerivAt_id t).sub (hasDerivAt_const t 1)
      have hfun : id - (fun _ : ℝ => 1) = (fun z : ℝ => z - 1) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hden : HasDerivAt (fun z : ℝ => z + 1) 1 t := by
      have h := (hasDerivAt_id t).add (hasDerivAt_const t 1)
      have hfun : id + (fun _ : ℝ => 1) = (fun z : ℝ => z + 1) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hquot := hnum.div hden htplus
    have h := hlog.sub (hquot.const_mul 2)
    have hderiv :
        (1 / t - 2 * ((1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2)) =
          ((t - 1) ^ 2) / (t * (t + 1) ^ 2) := by
      field_simp [htne, htplus]
      ring
    have h' := h.congr_deriv hderiv
    have hfun :
        ((fun z : ℝ => Real.log z) -
          (fun y : ℝ => 2 * ((fun z : ℝ => z - 1) /
            (fun z : ℝ => z + 1)) y)) = ell := by
      funext z
      simp [ell]
      ring
    rw [hfun] at h'
    exact h'.hasDerivWithinAt
  have hell_strict : StrictMonoOn ell (Set.Icc (1 : ℝ) x) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos
      (convex_Icc (𝕜 := ℝ) (1 : ℝ) x)
    · exact hell_cont
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      simpa [interior_Icc] using (hell_deriv t hmem)
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      have htgt : 1 < t := hmem.1
      have htpos : 0 < t := lt_trans zero_lt_one htgt
      have htplus : 0 < t + 1 := by nlinarith
      exact div_pos (sq_pos_of_pos (sub_pos.mpr htgt))
        (mul_pos htpos (sq_pos_of_pos htplus))
  have hlt := hell_strict
    (show (1 : ℝ) ∈ Set.Icc 1 x from ⟨le_rfl, le_of_lt hx⟩)
    (show x ∈ Set.Icc 1 x from ⟨le_of_lt hx, le_rfl⟩) hx
  simpa [ell] using hlt

lemma matchingBernoulliScalarQuotientNumerator_one (p q : ℝ) (hpq : p + q = 1) : matchingBernoulliScalarQuotientNumerator p q 1 = 0 := by
  simp [matchingBernoulliScalarQuotientNumerator, hpq]

lemma matchingBernoulliScalarQuotientNumerator_sharp
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    matchingBernoulliScalarQuotientNumerator p q (q / p) = 0 := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hm : p * (q / p) ^ 2 + q = q / p := by
    field_simp [hpne]
    nlinarith [hpq]
  rw [matchingBernoulliScalarQuotientNumerator, hm]
  have hlog : Real.log (q / p) = Real.log q - Real.log p := by
    rw [Real.log_div hqne hpne]
  rw [hlog]
  field_simp [hpne, hqne]
  ring

lemma matchingBernoulliScalarQuotientNumerator_lt_one
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hpq_lt : p < q) (hr : 0 < r) (hr1 : r < 1) :
    matchingBernoulliScalarQuotientNumerator p q r ≤ 0 := by
  have hpp_left : ∀ x ∈ Set.Ioo r 1, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := lt_trans hr hx.1
    have hx2lt : x ^ 2 < 1 := by
      have hprod : 0 < (1 - x) * (1 + x) :=
        mul_pos (sub_pos.mpr hx.2) (by nlinarith)
      nlinarith
    have hpx2 : p * x ^ 2 < p := by
      simpa using (mul_lt_mul_of_pos_left hx2lt hp)
    have hqdiff : 0 < q - p * x ^ 2 := by nlinarith
    have hnum : 2 * p * q * (x - 1) * (q - p * x ^ 2) < 0 := by
      have hfirst : 0 < 2 * p * q := by positivity
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hfirst (sub_neg.mpr hx.2)) hqdiff
    have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
    exact (div_neg_of_neg_of_pos hnum hden).le
  have hanti := matchingBernoulliScalarQuotientNumeratorPrime_antitone p q r 1 hp hq hr
    hpp_left
  have hprime_nonneg : ∀ x ∈ Set.Ioo r 1, 0 ≤ matchingBernoulliScalarQuotientNumeratorPrime p q x := by
    intro x hx
    have hxmem : x ∈ Set.Icc r 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc r 1 := ⟨le_of_lt hr1, le_rfl⟩
    have h := hanti hxmem h1mem (le_of_lt hx.2)
    have hzero : matchingBernoulliScalarQuotientNumeratorPrime p q 1 = 0 := by
      simp [matchingBernoulliScalarQuotientNumeratorPrime, hpq]
    rw [hzero] at h
    exact h
  have hmono := matchingBernoulliScalarQuotientNumerator_monotone p q r 1 hp hq hr hprime_nonneg
  have h := hmono
    (show r ∈ Set.Icc r 1 from ⟨le_rfl, le_of_lt hr1⟩)
    (show (1 : ℝ) ∈ Set.Icc r 1 from ⟨le_of_lt hr1, le_rfl⟩)
    (le_of_lt hr1)
  simpa [matchingBernoulliScalarQuotientNumerator_one p q hpq] using h

lemma matchingBernoulliScalarQuotientNumerator_one_sqrt
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hpq_lt : p < q) (hr : 1 < r)
    (hr_s : r ≤ Real.sqrt (q / p)) :
    0 ≤ matchingBernoulliScalarQuotientNumerator p q r := by
  have hpne : p ≠ 0 := ne_of_gt hp
  let c : ℝ := q / p
  let s : ℝ := Real.sqrt c
  have hcgt : 1 < c := by
    dsimp [c]
    apply (lt_div_iff₀ hp).2
    linarith
  have hcpos : 0 < c := lt_trans zero_lt_one hcgt
  have hs_sq : s ^ 2 = c := by
    dsimp [s]
    simpa using Real.sq_sqrt (le_of_lt hcpos)
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hcpos
  have hs_gt1 : 1 < s := by
    nlinarith [hs_sq, hcgt, hspos]
  have hpc : p * c = q := by
    dsimp [c]
    field_simp [hpne]
  have hpp_mid : ∀ x ∈ Set.Ioo 1 r, 0 ≤ matchingBernoulliScalarQuotientNumeratorSecond p q x := by
    intro x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx.1
    have hxs : x < s := lt_of_lt_of_le hx.2 hr_s
    have hsq_lt : x ^ 2 < c := by
      have hprod : 0 < (s - x) * (s + x) :=
        mul_pos (sub_pos.mpr hxs) (by nlinarith)
      nlinarith [hs_sq]
    have hpx2 : p * x ^ 2 < p * c :=
      mul_lt_mul_of_pos_left hsq_lt hp
    have hqdiff : 0 < q - p * x ^ 2 := by nlinarith [hpc]
    have hfirst : 0 < 2 * p * q * (x - 1) := by
      have hpos : 0 < 2 * p * q := by positivity
      exact mul_pos hpos (sub_pos.mpr hx.1)
    have hnum : 0 ≤ 2 * p * q * (x - 1) * (q - p * x ^ 2) :=
      le_of_lt (mul_pos hfirst hqdiff)
    have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
    exact div_nonneg hnum (le_of_lt hden)
  have hprime_mono := matchingBernoulliScalarQuotientNumeratorPrime_monotone p q 1 r hp hq
    zero_lt_one hpp_mid
  have hprime_nonneg : ∀ x ∈ Set.Ioo 1 r, 0 ≤ matchingBernoulliScalarQuotientNumeratorPrime p q x := by
    intro x hx
    have h1mem : (1 : ℝ) ∈ Set.Icc 1 r := ⟨le_rfl, le_of_lt hr⟩
    have hxmem : x ∈ Set.Icc 1 r := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have h := hprime_mono h1mem hxmem (le_of_lt hx.1)
    have hzero : matchingBernoulliScalarQuotientNumeratorPrime p q 1 = 0 := by
      simp [matchingBernoulliScalarQuotientNumeratorPrime, hpq]
    rw [hzero] at h
    exact h
  have hmono := matchingBernoulliScalarQuotientNumerator_monotone p q 1 r hp hq zero_lt_one hprime_nonneg
  have h := hmono
    (show (1 : ℝ) ∈ Set.Icc 1 r from ⟨le_rfl, le_of_lt hr⟩)
    (show r ∈ Set.Icc 1 r from ⟨le_of_lt hr, le_rfl⟩)
    (le_of_lt hr)
  have hzero : matchingBernoulliScalarQuotientNumerator p q 1 = 0 := matchingBernoulliScalarQuotientNumerator_one p q hpq
  rw [hzero] at h
  exact h

lemma matchingBernoulliScalarQuotientNumerator_sqrt_sharp
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hpq_lt : p < q) (hr_s : Real.sqrt (q / p) < r)
    (hr_c : r < q / p) :
    0 ≤ matchingBernoulliScalarQuotientNumerator p q r := by
  have hpne : p ≠ 0 := ne_of_gt hp
  let c : ℝ := q / p
  let s : ℝ := Real.sqrt c
  have hcgt : 1 < c := by
    dsimp [c]
    apply (lt_div_iff₀ hp).2
    linarith
  have hcpos : 0 < c := lt_trans zero_lt_one hcgt
  have hs_sq : s ^ 2 = c := by
    dsimp [s]
    simpa using Real.sq_sqrt (le_of_lt hcpos)
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hcpos
  have hs_gt1 : 1 < s := by
    nlinarith [hs_sq, hcgt, hspos]
  have hs_lt_c : s < c := by
    nlinarith [hs_sq, hcgt, hspos]
  have hpc : p * c = q := by
    dsimp [c]
    field_simp [hpne]
  have hpp_mid : ∀ x ∈ Set.Ioo s c, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := lt_trans hspos hx.1
    have hx2gt : c < x ^ 2 := by
      have hprod : 0 < (x - s) * (x + s) :=
        mul_pos (sub_pos.mpr hx.1) (by nlinarith)
      nlinarith [hs_sq]
    have hpx2 : p * c < p * x ^ 2 :=
      mul_lt_mul_of_pos_left hx2gt hp
    have hqdiff : q - p * x ^ 2 < 0 := by nlinarith [hpc]
    have hfirst : 0 < 2 * p * q * (x - 1) := by
      have hpos : 0 < 2 * p * q := by positivity
      exact mul_pos hpos (sub_pos.mpr (lt_trans hs_gt1 hx.1))
    have hnum : 2 * p * q * (x - 1) * (q - p * x ^ 2) ≤ 0 :=
      le_of_lt (mul_neg_of_pos_of_neg hfirst hqdiff)
    have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
  have hconc := matchingBernoulliScalarQuotientNumerator_concave p q s c hp hq hspos hpp_mid
  have hHs : 0 ≤ matchingBernoulliScalarQuotientNumerator p q s := by
    apply matchingBernoulliScalarQuotientNumerator_one_sqrt p q s hp hq hpq hpq_lt hs_gt1
    exact le_rfl
  have hHc : matchingBernoulliScalarQuotientNumerator p q c = 0 := by
    dsimp [c]
    exact matchingBernoulliScalarQuotientNumerator_sharp p q hp hq hpq
  have hseg : r ∈ segment ℝ s c := by
    exact openSegment_subset_segment ℝ s c
      (Ioo_subset_openSegment ⟨hr_s, hr_c⟩)
  have h := hconc.ge_on_segment
    (show s ∈ Set.Icc s c from ⟨le_rfl, le_of_lt hs_lt_c⟩)
    (show c ∈ Set.Icc s c from ⟨le_of_lt hs_lt_c, le_rfl⟩)
    hseg
  have hmin : min (matchingBernoulliScalarQuotientNumerator p q s) (matchingBernoulliScalarQuotientNumerator p q c) ≥ 0 := by
    simp [hHs, hHc]
  exact le_trans hmin h

lemma matchingBernoulliScalarQuotientNumerator_sharp_right
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hpq_lt : p < q) (hr : q / p < r) :
    matchingBernoulliScalarQuotientNumerator p q r ≤ 0 := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  let c : ℝ := q / p
  have hcgt : 1 < c := by
    dsimp [c]
    apply (lt_div_iff₀ hp).2
    linarith
  have hcpos : 0 < c := lt_trans zero_lt_one hcgt
  have hpc : p * c = q := by
    dsimp [c]
    field_simp [hpne]
  have hlog := matchingBernoulliScalarQuotientNumerator_log_ratio_bound hcgt
  have hqp : 2 * (q - p) = 2 * (c - 1) / (c + 1) := by
    dsimp [c]
    field_simp [hpne]
    nlinarith [hpq]
  have harg : p * c ^ 2 + q = c := by
    dsimp [c]
    field_simp [hpne]
    nlinarith [hpq]
  have hlogsq : Real.log (c ^ 2) = 2 * Real.log c := by
    rw [Real.log_pow]
    norm_num
  have hratio : 2 * q * (c - 1) / c = 2 * (q - p) := by
    field_simp [ne_of_gt hcpos]
    nlinarith [hpc]
  have hprime_c : matchingBernoulliScalarQuotientNumeratorPrime p q c = p * (-Real.log c + 2 * (q - p)) := by
    dsimp [matchingBernoulliScalarQuotientNumeratorPrime]
    rw [harg, hlogsq, hratio]
    ring
  have hinside : -Real.log c + 2 * (q - p) < 0 := by
    nlinarith [hlog, hqp]
  have hprime_c_neg : matchingBernoulliScalarQuotientNumeratorPrime p q c < 0 := by
    rw [hprime_c]
    exact mul_neg_of_pos_of_neg hp hinside
  have hpp_right : ∀ x ∈ Set.Ioo c r, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := lt_trans hcpos hx.1
    have hx2gt : c < x ^ 2 := by
      have hprod : 0 < (x - c) * (x + c) :=
        mul_pos (sub_pos.mpr hx.1) (by nlinarith)
      nlinarith [hcpos]
    have hpx2 : p * c < p * x ^ 2 :=
      mul_lt_mul_of_pos_left hx2gt hp
    have hqdiff : q - p * x ^ 2 < 0 := by nlinarith [hpc]
    have hfirst : 0 < 2 * p * q * (x - 1) := by
      have hpos : 0 < 2 * p * q := by positivity
      exact mul_pos hpos (sub_pos.mpr (lt_trans hcgt hx.1))
    have hnum : 2 * p * q * (x - 1) * (q - p * x ^ 2) ≤ 0 :=
      le_of_lt (mul_neg_of_pos_of_neg hfirst hqdiff)
    have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)
  have hanti := matchingBernoulliScalarQuotientNumeratorPrime_antitone p q c r hp hq hcpos
    hpp_right
  have hprime_neg : ∀ x ∈ Set.Ioo c r, matchingBernoulliScalarQuotientNumeratorPrime p q x < 0 := by
    intro x hx
    have hxmem : x ∈ Set.Icc c r := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hcmem : c ∈ Set.Icc c r := ⟨le_rfl, le_of_lt hr⟩
    have h := hanti hcmem hxmem (le_of_lt hx.1)
    exact lt_of_le_of_lt h hprime_c_neg
  have hstrict := matchingBernoulliScalarQuotientNumerator_strictAnti p q c r hp hq hcpos hprime_neg
  have hcr : c < r := by
    simpa [c] using hr
  have h := hstrict
    (show c ∈ Set.Icc c r from ⟨le_rfl, le_of_lt hcr⟩)
    (show r ∈ Set.Icc c r from ⟨le_of_lt hcr, le_rfl⟩)
    hcr
  have hHc : matchingBernoulliScalarQuotientNumerator p q c = 0 := by
    dsimp [c]
    exact matchingBernoulliScalarQuotientNumerator_sharp p q hp hq hpq
  rw [hHc] at h
  exact le_of_lt h

lemma matchingBernoulliScalarQuotientNumerator_symm
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    matchingBernoulliScalarQuotientNumerator p q r = r * matchingBernoulliScalarQuotientNumerator q p (1 / r) := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hargpos : 0 < p * r ^ 2 + q := by positivity
  have hargne : p * r ^ 2 + q ≠ 0 := ne_of_gt hargpos
  have hrsqpos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hrsqne : r ^ 2 ≠ 0 := ne_of_gt hrsqpos
  have harg : q * (1 / r) ^ 2 + p = (p * r ^ 2 + q) / (r ^ 2) := by
    field_simp [hrne]
    ring
  have hlog : Real.log (q * (1 / r) ^ 2 + p) =
      Real.log (p * r ^ 2 + q) - Real.log (r ^ 2) := by
    rw [harg, Real.log_div hargne hrsqne]
  have hloginv : Real.log (1 / r) = -Real.log r := by
    rw [one_div, Real.log_inv]
  have hlogsq : Real.log (r ^ 2) = 2 * Real.log r := by
    rw [Real.log_pow]
    norm_num
  rw [matchingBernoulliScalarQuotientNumerator,
    matchingBernoulliScalarQuotientNumerator, hlog, hlogsq, hloginv]
  field_simp [hrne]
  ring

lemma matchingBernoulliScalarQuotientNumerator_sign
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hr : 0 < r) :
    ((0 ≤ (r - 1) ^ 3 * (q - p * r)) → 0 ≤ matchingBernoulliScalarQuotientNumerator p q r) ∧
      ((r - 1) ^ 3 * (q - p * r) ≤ 0 → matchingBernoulliScalarQuotientNumerator p q r ≤ 0) := by
  have hlt_case :
      ∀ (a b t : ℝ), 0 < a → 0 < b → a + b = 1 → a < b → 0 < t →
        ((0 ≤ (t - 1) ^ 3 * (b - a * t)) → 0 ≤ matchingBernoulliScalarQuotientNumerator a b t) ∧
          ((t - 1) ^ 3 * (b - a * t) ≤ 0 → matchingBernoulliScalarQuotientNumerator a b t ≤ 0) := by
    intro a b t ha hb hab hab_lt ht
    have hane : a ≠ 0 := ne_of_gt ha
    let c : ℝ := b / a
    let s : ℝ := Real.sqrt c
    have hcgt : 1 < c := by
      dsimp [c]
      apply (lt_div_iff₀ ha).2
      linarith
    have hcpos : 0 < c := lt_trans zero_lt_one hcgt
    have hs_sq : s ^ 2 = c := by
      dsimp [s]
      simpa using Real.sq_sqrt (le_of_lt hcpos)
    have hspos : 0 < s := by
      dsimp [s]
      exact Real.sqrt_pos.2 hcpos
    have hs_gt1 : 1 < s := by
      nlinarith [hs_sq, hcgt, hspos]
    have hs_lt_c : s < c := by
      nlinarith [hs_sq, hcgt, hspos]
    have hac : a * c = b := by
      dsimp [c]
      field_simp [hane]
    by_cases ht_lt : t < 1
    · have hcube : (t - 1) ^ 3 < 0 := by
        rw [pow_three]
        have hsq : 0 < (t - 1) * (t - 1) := by
          simpa [pow_two] using
            (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt ht_lt)))
        exact mul_neg_of_neg_of_pos (sub_neg.mpr ht_lt) hsq
      have hbr : 0 < b - a * t := by
        have hba : 0 < b - a := sub_pos.mpr hab_lt
        have hat : 0 < a * (1 - t) := mul_pos ha (sub_pos.mpr ht_lt)
        nlinarith [hab, hba, hat]
      have hfactor : (t - 1) ^ 3 * (b - a * t) < 0 :=
        mul_neg_of_neg_of_pos hcube hbr
      have hH := matchingBernoulliScalarQuotientNumerator_lt_one a b t ha hb hab hab_lt ht ht_lt
      constructor
      · intro hf
        exact False.elim ((not_lt_of_ge hf) hfactor)
      · intro _
        exact hH
    · have ht_one_le : 1 ≤ t := le_of_not_gt ht_lt
      by_cases ht_eq : t = 1
      · have hH : matchingBernoulliScalarQuotientNumerator a b t = 0 := by
          rw [ht_eq]
          exact matchingBernoulliScalarQuotientNumerator_one a b hab
        constructor <;> intro _
        · linarith
        · simp [hH]
      · have ht_gt : 1 < t := lt_of_le_of_ne ht_one_le (Ne.symm ht_eq)
        by_cases ht_s : t ≤ s
        · have htc : t < c := lt_of_le_of_lt ht_s hs_lt_c
          have hbr : 0 < b - a * t := by
            have hat : 0 < a * (c - t) := mul_pos ha (sub_pos.mpr htc)
            nlinarith [hac, hat]
          have hcube : 0 < (t - 1) ^ 3 := by
            rw [pow_three]
            have hsq : 0 < (t - 1) * (t - 1) := by
              simpa [pow_two] using (sq_pos_of_pos (sub_pos.mpr ht_gt))
            exact mul_pos (sub_pos.mpr ht_gt) hsq
          have hfactor : 0 < (t - 1) ^ 3 * (b - a * t) :=
            mul_pos hcube hbr
          have hH := matchingBernoulliScalarQuotientNumerator_one_sqrt a b t ha hb hab hab_lt ht_gt ht_s
          constructor
          · intro _
            exact hH
          · intro hf
            exact False.elim ((not_le_of_gt hfactor) hf)
        · have hs_t : s < t := lt_of_not_ge ht_s
          by_cases ht_c : t < c
          · have hbr : 0 < b - a * t := by
              have hat : 0 < a * (c - t) := mul_pos ha (sub_pos.mpr ht_c)
              nlinarith [hac, hat]
            have hcube : 0 < (t - 1) ^ 3 := by
              rw [pow_three]
              have hsq : 0 < (t - 1) * (t - 1) := by
                simpa [pow_two] using (sq_pos_of_pos (sub_pos.mpr ht_gt))
              exact mul_pos (sub_pos.mpr ht_gt) hsq
            have hfactor : 0 < (t - 1) ^ 3 * (b - a * t) :=
              mul_pos hcube hbr
            have hH := matchingBernoulliScalarQuotientNumerator_sqrt_sharp a b t ha hb hab hab_lt hs_t ht_c
            constructor
            · intro _
              exact hH
            · intro hf
              exact False.elim ((not_le_of_gt hfactor) hf)
          · have ht_c_le : c ≤ t := le_of_not_gt ht_c
            by_cases ht_eqc : t = c
            · have hH : matchingBernoulliScalarQuotientNumerator a b t = 0 := by
                rw [ht_eqc]
                exact matchingBernoulliScalarQuotientNumerator_sharp a b ha hb hab
              have hfactor : (t - 1) ^ 3 * (b - a * t) = 0 := by
                rw [ht_eqc]
                simp [hac]
              constructor <;> intro _
              · simp [hH]
              · simp [hH]
            · have ht_c_lt : c < t := lt_of_le_of_ne ht_c_le (Ne.symm ht_eqc)
              have hbr : b - a * t < 0 := by
                have hat : a * (t - c) > 0 := mul_pos ha (sub_pos.mpr ht_c_lt)
                nlinarith [hac, hat]
              have hcube : 0 < (t - 1) ^ 3 := by
                rw [pow_three]
                have hsq : 0 < (t - 1) * (t - 1) := by
                  simpa [pow_two] using (sq_pos_of_pos (sub_pos.mpr ht_gt))
                exact mul_pos (sub_pos.mpr ht_gt) hsq
              have hfactor : (t - 1) ^ 3 * (b - a * t) < 0 :=
                mul_neg_of_pos_of_neg hcube hbr
              have hH := matchingBernoulliScalarQuotientNumerator_sharp_right a b t ha hb hab hab_lt
                ht_c_lt
              constructor
              · intro hf
                exact False.elim ((not_lt_of_ge hf) hfactor)
              · intro _
                exact hH
  by_cases hpq_eq : p = q
  · have hnonpos : matchingBernoulliScalarQuotientNumerator p q r ≤ 0 := by
      by_cases hr_lt : r < 1
      · have hpp_left : ∀ x ∈ Set.Ioo r 1, matchingBernoulliScalarQuotientNumeratorSecond p q x ≤ 0 := by
          intro x hx
          have hxpos : 0 < x := lt_trans hr hx.1
          have hx2lt : x ^ 2 < 1 := by
            have hprod : 0 < (1 - x) * (1 + x) :=
              mul_pos (sub_pos.mpr hx.2) (by nlinarith)
            nlinarith
          have hdiff : 0 < q - p * x ^ 2 := by
            rw [hpq_eq]
            nlinarith [mul_lt_mul_of_pos_left hx2lt hp]
          have hnum : 2 * p * q * (x - 1) * (q - p * x ^ 2) < 0 := by
            have hfirst : 0 < 2 * p * q := by positivity
            exact mul_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg hfirst (sub_neg.mpr hx.2)) hdiff
          have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
          exact (div_neg_of_neg_of_pos hnum hden).le
        have hanti := matchingBernoulliScalarQuotientNumeratorPrime_antitone p q r 1 hp hq hr
          hpp_left
        have hprime_nonneg : ∀ x ∈ Set.Ioo r 1, 0 ≤ matchingBernoulliScalarQuotientNumeratorPrime p q x := by
          intro x hx
          have hxmem : x ∈ Set.Icc r 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
          have h1mem : (1 : ℝ) ∈ Set.Icc r 1 := ⟨le_of_lt hr_lt, le_rfl⟩
          have h := hanti hxmem h1mem (le_of_lt hx.2)
          have hzero : matchingBernoulliScalarQuotientNumeratorPrime p q 1 = 0 := by
            simp [matchingBernoulliScalarQuotientNumeratorPrime, hpq]
          rw [hzero] at h
          exact h
        have hmono := matchingBernoulliScalarQuotientNumerator_monotone p q r 1 hp hq hr hprime_nonneg
        have h := hmono
          (show r ∈ Set.Icc r 1 from ⟨le_rfl, le_of_lt hr_lt⟩)
          (show (1 : ℝ) ∈ Set.Icc r 1 from ⟨le_of_lt hr_lt, le_rfl⟩)
          (le_of_lt hr_lt)
        simpa [matchingBernoulliScalarQuotientNumerator_one p q hpq] using h
      · by_cases hr_eq : r = 1
        · rw [hr_eq]
          have hzero : matchingBernoulliScalarQuotientNumerator p q 1 = 0 := matchingBernoulliScalarQuotientNumerator_one p q hpq
          rw [hzero]
        · have hr_gt : 1 < r :=
            lt_of_le_of_ne (le_of_not_gt hr_lt) (Ne.symm hr_eq)
          have hpp_right : ∀ x ∈ Set.Ioo 1 r, matchingBernoulliScalarQuotientNumeratorSecond p q x < 0 := by
            intro x hx
            have hxpos : 0 < x := lt_trans zero_lt_one hx.1
            have hx2gt : 1 < x ^ 2 := by
              have hprod : 0 < (x - 1) * (x + 1) :=
                mul_pos (sub_pos.mpr hx.1) (by nlinarith)
              nlinarith
            have hdiff : q - p * x ^ 2 < 0 := by
              rw [hpq_eq]
              nlinarith [mul_neg_of_pos_of_neg hp (sub_neg.mpr hx2gt)]
            have hnum : 2 * p * q * (x - 1) * (q - p * x ^ 2) < 0 := by
              have hfirst : 0 < 2 * p * q := by positivity
              have hfirst' : 0 < 2 * p * q * (x - 1) :=
                mul_pos hfirst (sub_pos.mpr hx.1)
              exact mul_neg_of_pos_of_neg hfirst' hdiff
            have hden : 0 < x * (p * x ^ 2 + q) ^ 2 := by positivity
            exact div_neg_of_neg_of_pos hnum hden
          have hprime_strict := matchingBernoulliScalarQuotientNumeratorPrime_strictAnti p q 1 r hp hq
            zero_lt_one hpp_right
          have h1mem : (1 : ℝ) ∈ Set.Icc 1 r := ⟨le_rfl, le_of_lt hr_gt⟩
          have hrmem : r ∈ Set.Icc 1 r := ⟨le_of_lt hr_gt, le_rfl⟩
          have hzero : matchingBernoulliScalarQuotientNumeratorPrime p q 1 = 0 := by
            simp [matchingBernoulliScalarQuotientNumeratorPrime, hpq]
          have hprime_neg : ∀ x ∈ Set.Ioo 1 r, matchingBernoulliScalarQuotientNumeratorPrime p q x < 0 := by
            intro x hx
            have hxmem : x ∈ Set.Icc 1 r := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
            have h := hprime_strict h1mem hxmem hx.1
            rw [hzero] at h
            exact h
          have hstrict := matchingBernoulliScalarQuotientNumerator_strictAnti p q 1 r hp hq
            zero_lt_one hprime_neg
          have h := hstrict
            (show (1 : ℝ) ∈ Set.Icc 1 r from ⟨le_rfl, le_of_lt hr_gt⟩)
            (show r ∈ Set.Icc 1 r from ⟨le_of_lt hr_gt, le_rfl⟩)
            hr_gt
          have hzero : matchingBernoulliScalarQuotientNumerator p q 1 = 0 := matchingBernoulliScalarQuotientNumerator_one p q hpq
          rw [hzero] at h
          exact le_of_lt h
    have hfactor_form :
        (r - 1) ^ 3 * (q - p * r) = -p * (r - 1) ^ 4 := by
      rw [hpq_eq]
      ring
    have hfactor_le : (r - 1) ^ 3 * (q - p * r) ≤ 0 := by
      rw [hfactor_form]
      have hnonneg : 0 ≤ p * (r - 1) ^ 4 :=
        mul_nonneg hp.le (by positivity)
      nlinarith
    constructor
    · intro hfactor
      have hfactor_eq : (r - 1) ^ 3 * (q - p * r) = 0 :=
        le_antisymm hfactor_le hfactor
      rw [hfactor_form] at hfactor_eq
      have hpow : (r - 1) ^ 4 = 0 := by
        nlinarith [hfactor_eq]
      have hpow2 : ((r - 1) ^ 2) ^ 2 = 0 := by
        calc
          ((r - 1) ^ 2) ^ 2 = (r - 1) ^ 4 := by ring
          _ = 0 := hpow
      have hsq : (r - 1) ^ 2 = 0 := sq_eq_zero_iff.mp hpow2
      have hbase : r - 1 = 0 := sq_eq_zero_iff.mp hsq
      have hr_one : r = 1 := by
        linarith
      rw [hr_one]
      have hzero : matchingBernoulliScalarQuotientNumerator p q 1 = 0 := matchingBernoulliScalarQuotientNumerator_one p q hpq
      rw [hzero]
    · intro _
      exact hnonpos
  · have hpq_lt : p < q ∨ q < p := lt_or_gt_of_ne hpq_eq
    cases hpq_lt with
    | inl hpq_lt =>
        exact hlt_case p q r hp hq hpq hpq_lt hr
    | inr hq_lt =>
        have hr_inv : 0 < 1 / r := one_div_pos.mpr hr
        have hpq' : q + p = 1 := by linarith
        have hsw := hlt_case q p (1 / r) hq hp hpq' hq_lt hr_inv
        have hfactor_transport :
            ((1 / r - 1) ^ 3 * (p - q * (1 / r))) =
              ((r - 1) ^ 3 * (q - p * r)) / r ^ 4 := by
          field_simp [ne_of_gt hr]
          ring
        have hr4pos : 0 < r ^ 4 := by positivity
        have hsymm := matchingBernoulliScalarQuotientNumerator_symm p q r hp hq hr
        constructor
        · intro hf
          have hfsw : 0 ≤ (1 / r - 1) ^ 3 * (p - q * (1 / r)) := by
            rw [hfactor_transport]
            exact div_nonneg hf (le_of_lt hr4pos)
          have hHsw := hsw.1 hfsw
          rw [hsymm]
          exact mul_nonneg (le_of_lt hr) hHsw
        · intro hf
          have hfsw : (1 / r - 1) ^ 3 * (p - q * (1 / r)) ≤ 0 := by
            rw [hfactor_transport]
            exact div_nonpos_of_nonpos_of_nonneg hf (le_of_lt hr4pos)
          have hHsw := hsw.2 hfsw
          rw [hsymm]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hHsw



/-- The quotient `matchingBernoulliScalarEntropy p q r / (r - 1)²`, which
`matchingBernoulliScalarEntropy_quotient_le` bounds by the two-point log-Sobolev coefficient. -/
noncomputable def matchingBernoulliScalarQuotient (p q r : ℝ) : ℝ :=
  matchingBernoulliScalarEntropy p q r / (r - 1) ^ 2

lemma matchingBernoulliScalarQuotient_hasDerivAt
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hr1 : r ≠ 1) :
    HasDerivAt (matchingBernoulliScalarQuotient p q)
      (2 * matchingBernoulliScalarQuotientNumerator p q r / (r - 1) ^ 3) r := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hden : (r - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hsub
  have hnum := matchingBernoulliScalarEntropy_hasDerivAt p q r hp hq hrne
  have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 r := by
    have h := (hasDerivAt_id r).sub (hasDerivAt_const r 1)
    exact h.congr_deriv (by norm_num)
  have hden' : HasDerivAt (fun z : ℝ => (z - 1) ^ 2)
      (2 * (r - 1)) r := by
    have h := hlin.pow 2
    exact h.congr_deriv (by norm_num)
  have hquot := hnum.div hden' hden
  have hquot_fun :
      (matchingBernoulliScalarEntropy p q) /
          (fun z : ℝ => (z - 1) ^ 2) =
        (fun z : ℝ => matchingBernoulliScalarEntropy p q z / (z - 1) ^ 2) := by
    funext z
    rfl
  rw [hquot_fun] at hquot
  have hfun :
      (fun z : ℝ => matchingBernoulliScalarEntropy p q z / (z - 1) ^ 2) =
        matchingBernoulliScalarQuotient p q := by
    funext z
    rfl
  rw [hfun] at hquot
  have hlogsq : Real.log (r ^ 2) = Real.log r + Real.log r := by
    rw [pow_two, Real.log_mul hrne hrne]
  have hderiv :
      (2 * p * r * (Real.log (r ^ 2) -
          Real.log (p * r ^ 2 + q)) * (r - 1) ^ 2 -
        matchingBernoulliScalarEntropy p q r * (2 * (r - 1))) /
        ((r - 1) ^ 2) ^ 2 =
      2 * matchingBernoulliScalarQuotientNumerator p q r / (r - 1) ^ 3 := by
    rw [matchingBernoulliScalarEntropy, hlogsq,
      matchingBernoulliScalarQuotientNumerator]
    field_simp [hsub]
    ring
  exact hquot.congr_deriv hderiv

open Filter Set
open scoped Filter Topology Pointwise
open Probability

/-- The derivative in `x` of `matchingBernoulliScalarEntropy p q`. -/
noncomputable def matchingBernoulliScalarEntropyDerivative (p q x : ℝ) : ℝ :=
  2 * p * x * (Real.log (x ^ 2) - Real.log (p * x ^ 2 + q))

/-- The derivative in `x` of `matchingBernoulliScalarEntropyDerivative p q`. -/
noncomputable def matchingBernoulliScalarEntropySecondDerivative (p q x : ℝ) : ℝ :=
  2 * p * (Real.log (x ^ 2) - Real.log (p * x ^ 2 + q) +
    (2 * q) / (p * x ^ 2 + q))

lemma matchingBernoulliScalarEntropyDerivative_hasDerivAt
    (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) (hx : x ≠ 0) :
    HasDerivAt (matchingBernoulliScalarEntropyDerivative p q)
      (matchingBernoulliScalarEntropySecondDerivative p q x) x := by
  change HasDerivAt
    (fun z : ℝ => 2 * p * z *
      (Real.log (z ^ 2) - Real.log (p * z ^ 2 + q)))
    (matchingBernoulliScalarEntropySecondDerivative p q x) x
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    have h := (hasDerivAt_id x).pow 2
    exact h.congr_deriv (by norm_num)
  have hx2ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hmpos : 0 < p * x ^ 2 + q := by
    nlinarith [sq_nonneg x]
  have hmne : p * x ^ 2 + q ≠ 0 := ne_of_gt hmpos
  have hlogsq : HasDerivAt (fun z : ℝ => Real.log (z ^ 2))
      ((2 * x) / (x ^ 2)) x := by
    exact hsq.log hx2ne
  have hm : HasDerivAt (fun z : ℝ => p * z ^ 2 + q)
      (p * (2 * x)) x := by
    exact (hsq.const_mul p).add_const q
  have hlogm : HasDerivAt
      (fun z : ℝ => Real.log (p * z ^ 2 + q))
      ((p * (2 * x)) / (p * x ^ 2 + q)) x := by
    exact hm.log hmne
  have hscale : HasDerivAt (fun z : ℝ => 2 * p * z) (2 * p) x := by
    have h := (hasDerivAt_id x).const_mul (2 * p)
    exact h.congr_deriv (by norm_num)
  have hdiff := hlogsq.sub hlogm
  have hprod := hscale.mul hdiff
  have hfun :
      (fun z : ℝ => (2 * p * z) *
        (Real.log (z ^ 2) - Real.log (p * z ^ 2 + q))) =
        matchingBernoulliScalarEntropyDerivative p q := by
    funext z
    rfl
  have hprod_fun :
      (fun z : ℝ => 2 * p * z) *
          ((fun z : ℝ => Real.log (z ^ 2)) -
            (fun z : ℝ => Real.log (p * z ^ 2 + q))) =
        (fun z : ℝ => (2 * p * z) *
          (Real.log (z ^ 2) - Real.log (p * z ^ 2 + q))) := by
    funext z
    rfl
  rw [hprod_fun, hfun] at hprod
  have hderiv :
      (2 * p) * (Real.log (x ^ 2) - Real.log (p * x ^ 2 + q)) +
          (2 * p * x) * ((2 * x) / (x ^ 2) -
            (p * (2 * x)) / (p * x ^ 2 + q)) =
        matchingBernoulliScalarEntropySecondDerivative p q x := by
    dsimp [matchingBernoulliScalarEntropySecondDerivative]
    field_simp [hx, hmne]
    ring
  exact hprod.congr_deriv hderiv

lemma matchingBernoulliScalarEntropySecondDerivative_continuousAt
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ContinuousAt (matchingBernoulliScalarEntropySecondDerivative p q) 1 := by
  have hid : ContinuousAt (id : ℝ → ℝ) 1 := continuousAt_id
  have hsq : ContinuousAt (fun z : ℝ => z ^ 2) 1 := by
    have h := hid.pow 2
    convert h using 1; funext z; rfl
  have hlogsq : ContinuousAt (fun z : ℝ => Real.log (z ^ 2)) 1 := by
    exact hsq.log (by norm_num)
  have hm : ContinuousAt (fun z : ℝ => p * z ^ 2 + q) 1 := by
    exact (hsq.const_mul p).add continuousAt_const
  have hm_ne : p * (1 : ℝ) ^ 2 + q ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) hq)
  have hlogm : ContinuousAt (fun z : ℝ => Real.log (p * z ^ 2 + q)) 1 := by
    exact hm.log hm_ne
  have hfrac : ContinuousAt
      (fun z : ℝ => (2 * q) / (p * z ^ 2 + q)) 1 := by
    exact continuousAt_const.div hm hm_ne
  have hsum := hlogsq.sub hlogm
  have hsum' := hsum.add hfrac
  have hscale := hsum'.const_mul (2 * p)
  change ContinuousAt
    (fun z : ℝ => 2 * p * (Real.log (z ^ 2) -
      Real.log (p * z ^ 2 + q) + (2 * q) / (p * z ^ 2 + q))) 1
  exact hscale

lemma matchingBernoulliScalarQuotient_tendsto_right_one
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    Tendsto (matchingBernoulliScalarQuotient p q) (𝓝[>] 1) (𝓝 (2 * p * q)) := by
  have hsecond_one :
      matchingBernoulliScalarEntropySecondDerivative p q 1 = 4 * p * q := by
    dsimp [matchingBernoulliScalarEntropySecondDerivative]
    norm_num
    rw [hpq]
    norm_num
    ring
  have hsecond_div : Tendsto
      (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2)
      (𝓝[>] 1) (𝓝 (2 * p * q)) := by
    have hcont : ContinuousAt
        (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2) 1 := by
      exact (matchingBernoulliScalarEntropySecondDerivative_continuousAt p q hp hq).div
        continuousAt_const (by norm_num)
    have hlim := hcont.tendsto
    rw [hsecond_one] at hlim
    have hlim' : Tendsto
        (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2)
        (𝓝 1) (𝓝 (2 * p * q)) := by
      convert hlim using 1; ring_nf
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim'
  have hsecond := HasDerivAt.lhopital_zero_right_on_Ico
      (a := 1) (b := 2)
      (f := matchingBernoulliScalarEntropyDerivative p q)
      (f' := matchingBernoulliScalarEntropySecondDerivative p q)
      (g := fun x : ℝ => 2 * (x - 1)) (g' := fun _ : ℝ => 2)
      (by norm_num)
      (by
        intro x hx
        exact matchingBernoulliScalarEntropyDerivative_hasDerivAt p q x hp hq
          (by linarith [hx.1]))
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        have h := hlin.const_mul 2
        exact h.congr_deriv (by norm_num))
      (by
        intro x hx
        exact (matchingBernoulliScalarEntropyDerivative_hasDerivAt p q x hp hq
          (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        exact (hlin.const_mul 2).continuousAt.continuousWithinAt)
      (by intro x hx; norm_num)
      (by
        dsimp [matchingBernoulliScalarEntropyDerivative]
        norm_num
        rw [hpq]
        norm_num)
      (by norm_num)
      hsecond_div
  have hfirst := HasDerivAt.lhopital_zero_right_on_Ico
      (a := 1) (b := 2)
      (f := matchingBernoulliScalarEntropy p q)
      (f' := matchingBernoulliScalarEntropyDerivative p q)
      (g := fun x : ℝ => (x - 1) ^ 2) (g' := fun x : ℝ => 2 * (x - 1))
      (by norm_num)
      (by
        intro x hx
        have h := matchingBernoulliScalarEntropy_hasDerivAt p q x hp hq
          (by linarith [hx.1])
        simpa [matchingBernoulliScalarEntropyDerivative] using h)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        have h := hlin.pow 2
        exact h.congr_deriv (by norm_num))
      (by
        intro x hx
        exact (matchingBernoulliScalarEntropy_hasDerivAt p q x hp hq
          (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        exact (hlin.pow 2).continuousAt.continuousWithinAt)
      (by
        intro x hx
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_gt hx.1)))
      (by
        simp [matchingBernoulliScalarEntropy, hpq])
      (by norm_num)
      hsecond
  change Tendsto
    (fun x : ℝ => matchingBernoulliScalarEntropy p q x / (x - 1) ^ 2)
    (𝓝[>] 1) (𝓝 (2 * p * q))
  exact hfirst

lemma matchingBernoulliScalarQuotient_tendsto_left_one
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    Tendsto (matchingBernoulliScalarQuotient p q) (𝓝[<] 1) (𝓝 (2 * p * q)) := by
  have hsecond_one :
      matchingBernoulliScalarEntropySecondDerivative p q 1 = 4 * p * q := by
    dsimp [matchingBernoulliScalarEntropySecondDerivative]
    norm_num
    rw [hpq]
    norm_num
    ring
  have hsecond_div : Tendsto
      (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2)
      (𝓝[<] 1) (𝓝 (2 * p * q)) := by
    have hcont : ContinuousAt
        (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2) 1 := by
      exact (matchingBernoulliScalarEntropySecondDerivative_continuousAt p q hp hq).div
        continuousAt_const (by norm_num)
    have hlim := hcont.tendsto
    rw [hsecond_one] at hlim
    have hlim' : Tendsto
        (fun x : ℝ => matchingBernoulliScalarEntropySecondDerivative p q x / 2)
        (𝓝 1) (𝓝 (2 * p * q)) := by
      convert hlim using 1; ring_nf
    exact tendsto_nhdsWithin_of_tendsto_nhds hlim'
  have hsecond := HasDerivAt.lhopital_zero_left_on_Ioc
      (a := 0) (b := 1)
      (f := matchingBernoulliScalarEntropyDerivative p q)
      (f' := matchingBernoulliScalarEntropySecondDerivative p q)
      (g := fun x : ℝ => 2 * (x - 1)) (g' := fun _ : ℝ => 2)
      (by norm_num)
      (by
        intro x hx
        exact matchingBernoulliScalarEntropyDerivative_hasDerivAt p q x hp hq
          (ne_of_gt hx.1))
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        have h := hlin.const_mul 2
        exact h.congr_deriv (by norm_num))
      (by
        intro x hx
        exact (matchingBernoulliScalarEntropyDerivative_hasDerivAt p q x hp hq
          (ne_of_gt hx.1)).continuousAt.continuousWithinAt)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        exact (hlin.const_mul 2).continuousAt.continuousWithinAt)
      (by intro x hx; norm_num)
      (by
        dsimp [matchingBernoulliScalarEntropyDerivative]
        norm_num
        rw [hpq]
        norm_num)
      (by norm_num)
      hsecond_div
  have hfirst := HasDerivAt.lhopital_zero_left_on_Ioc
      (a := 0) (b := 1)
      (f := matchingBernoulliScalarEntropy p q)
      (f' := matchingBernoulliScalarEntropyDerivative p q)
      (g := fun x : ℝ => (x - 1) ^ 2) (g' := fun x : ℝ => 2 * (x - 1))
      (by norm_num)
      (by
        intro x hx
        have h := matchingBernoulliScalarEntropy_hasDerivAt p q x hp hq
          (ne_of_gt hx.1)
        simpa [matchingBernoulliScalarEntropyDerivative] using h)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        have h := hlin.pow 2
        exact h.congr_deriv (by norm_num))
      (by
        intro x hx
        exact (matchingBernoulliScalarEntropy_hasDerivAt p q x hp hq
          (ne_of_gt hx.1)).continuousAt.continuousWithinAt)
      (by
        intro x hx
        have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
          have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
          exact h.congr_deriv (by norm_num)
        exact (hlin.pow 2).continuousAt.continuousWithinAt)
      (by
        intro x hx
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_lt hx.2)))
      (by
        simp [matchingBernoulliScalarEntropy, hpq])
      (by norm_num)
      hsecond
  change Tendsto
    (fun x : ℝ => matchingBernoulliScalarEntropy p q x / (x - 1) ^ 2)
    (𝓝[<] 1) (𝓝 (2 * p * q))
  exact hfirst

lemma matchingBernoulliScalarQuotient_deriv_nonneg
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hr : 0 < r) (hr1 : r ≠ 1)
    (hqr : p * r ≤ q) :
    0 ≤ 2 * matchingBernoulliScalarQuotientNumerator p q r / (r - 1) ^ 3 := by
  have hsign := matchingBernoulliScalarQuotientNumerator_sign p q r hp hq hpq hr
  by_cases hr_gt : 1 < r
  · have hcube : 0 < (r - 1) ^ 3 := by positivity
    have hfactor : 0 ≤ (r - 1) ^ 3 * (q - p * r) :=
      mul_nonneg hcube.le (sub_nonneg.mpr (by linarith))
    have hH : 0 ≤ matchingBernoulliScalarQuotientNumerator p q r :=
      hsign.1 hfactor
    exact div_nonneg (mul_nonneg (by norm_num) hH) hcube.le
  · have hr_lt : r < 1 := lt_of_le_of_ne (le_of_not_gt hr_gt) hr1
    have hcube : (r - 1) ^ 3 < 0 := by
      rw [pow_three]
      have hsq : 0 < (r - 1) * (r - 1) := by
        simpa [pow_two] using
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1))
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hr_lt) hsq
    have hfactor : (r - 1) ^ 3 * (q - p * r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcube.le (sub_nonneg.mpr (by linarith))
    have hH : matchingBernoulliScalarQuotientNumerator p q r ≤ 0 :=
      hsign.2 hfactor
    have hnum : 2 * matchingBernoulliScalarQuotientNumerator p q r ≤ 0 := by
      nlinarith
    exact div_nonneg_iff.mpr (Or.inr ⟨hnum, hcube.le⟩)

lemma matchingBernoulliScalarQuotient_deriv_nonpos
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hr : 0 < r) (hr1 : r ≠ 1)
    (hqr : q ≤ p * r) :
    2 * matchingBernoulliScalarQuotientNumerator p q r / (r - 1) ^ 3 ≤ 0 := by
  have hsign := matchingBernoulliScalarQuotientNumerator_sign p q r hp hq hpq hr
  by_cases hr_gt : 1 < r
  · have hcube : 0 < (r - 1) ^ 3 := by positivity
    have hfactor : (r - 1) ^ 3 * (q - p * r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcube.le (sub_nonpos.mpr (by linarith))
    have hH : matchingBernoulliScalarQuotientNumerator p q r ≤ 0 :=
      hsign.2 hfactor
    have hnum : 2 * matchingBernoulliScalarQuotientNumerator p q r ≤ 0 := by
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hcube.le
  · have hr_lt : r < 1 := lt_of_le_of_ne (le_of_not_gt hr_gt) hr1
    have hcube : (r - 1) ^ 3 < 0 := by
      rw [pow_three]
      have hsq : 0 < (r - 1) * (r - 1) := by
        simpa [pow_two] using
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hr1))
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hr_lt) hsq
    have hfactor : 0 ≤ (r - 1) ^ 3 * (q - p * r) :=
      mul_nonneg_of_nonpos_of_nonpos hcube.le (sub_nonpos.mpr (by linarith))
    have hH : 0 ≤ matchingBernoulliScalarQuotientNumerator p q r :=
      hsign.1 hfactor
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hH) hcube.le

lemma matchingBernoulliScalarQuotient_monotoneOn_of_above_one
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha : 1 < a)
    (hqr : ∀ x ∈ Set.Ioo a b, p * x ≤ q) :
    MonotoneOn (matchingBernoulliScalarQuotient p q) (Set.Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_trans zero_lt_one ha) hx.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans (lt_trans zero_lt_one ha) hxi.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_trans ha hxi.1)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans (lt_trans zero_lt_one ha) hxi.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_trans ha hxi.1)
    exact matchingBernoulliScalarQuotient_deriv_nonneg p q x hp hq hpq hxpos hx1 (hqr x hxi)

lemma matchingBernoulliScalarQuotient_antitoneOn_of_below_one
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha : 0 < a) (hb : b < 1)
    (hqr : ∀ x ∈ Set.Ioo a b, q ≤ p * x) :
    AntitoneOn (matchingBernoulliScalarQuotient p q) (Set.Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_of_le_of_lt hx.2 hb)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans ha hxi.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_trans hxi.2 hb)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans ha hxi.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_trans hxi.2 hb)
    exact matchingBernoulliScalarQuotient_deriv_nonpos p q x hp hq hpq hxpos hx1 (hqr x hxi)

lemma matchingBernoulliScalarQuotient_monotoneOn_of_below_one
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha : 0 < a) (hb : b < 1)
    (hqr : ∀ x ∈ Set.Ioo a b, p * x ≤ q) :
    MonotoneOn (matchingBernoulliScalarQuotient p q) (Set.Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_of_le_of_lt hx.2 hb)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans ha hxi.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_trans hxi.2 hb)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans ha hxi.1
    have hx1 : x ≠ 1 := by
      exact ne_of_lt (lt_trans hxi.2 hb)
    exact matchingBernoulliScalarQuotient_deriv_nonneg p q x hp hq hpq hxpos hx1 (hqr x hxi)

lemma matchingBernoulliScalarQuotient_antitoneOn_of_above_one
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (ha : 1 < a)
    (hqr : ∀ x ∈ Set.Ioo a b, q ≤ p * x) :
    AntitoneOn (matchingBernoulliScalarQuotient p q) (Set.Icc a b) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc (𝕜 := ℝ) a b)
  · intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (lt_trans zero_lt_one ha) hx.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).continuousAt.continuousWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans (lt_trans zero_lt_one ha) hxi.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_trans ha hxi.1)
    exact (matchingBernoulliScalarQuotient_hasDerivAt p q x hp hq hxpos hx1).hasDerivWithinAt
  · intro x hx
    have hxi : x ∈ Set.Ioo a b := by
      simpa [interior_Icc] using hx
    have hxpos : 0 < x := lt_trans (lt_trans zero_lt_one ha) hxi.1
    have hx1 : x ≠ 1 := ne_of_gt (lt_trans ha hxi.1)
    exact matchingBernoulliScalarQuotient_deriv_nonpos p q x hp hq hpq hxpos hx1 (hqr x hxi)

lemma matchingBernoulliScalarQuotient_sharpRatio_eq
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hpqne : p ≠ q) :
    matchingBernoulliScalarQuotient p q (q / p) =
      matchingBernoulliLogSobolevCoeff p q := by
  have hratio_ne : q / p ≠ 1 := by
    intro h
    have hqp : q = 1 * p := (div_eq_iff (ne_of_gt hp)).mp h
    apply hpqne
    linarith
  have hdenpos : 0 < (q / p - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hratio_ne)
  rw [matchingBernoulliScalarQuotient]
  apply (div_eq_iff (ne_of_gt hdenpos)).2
  exact matchingBernoulliScalarEntropy_sharpRatio_eq p q hp hq hpq

lemma matchingBernoulliScalarQuotient_pos_le_coeff
    (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hr : 0 < r) (hr1 : r ≠ 1) :
    matchingBernoulliScalarQuotient p q r ≤
      matchingBernoulliLogSobolevCoeff p q := by
  have hcpos : 0 < q / p := div_pos hq hp
  by_cases hpq' : p = q
  · have hpq_le : p ≤ q := by rw [hpq']
    have hqr : ∀ x ∈ Set.Ioo r 1, p * x ≤ q := by
      intro x hx
      have hxp : x < 1 := hx.2
      have hmul : p * x < p * 1 := mul_lt_mul_of_pos_left hxp hp
      nlinarith [hpq_le]
    by_cases hr_lt : r < 1
    · have hlim := matchingBernoulliScalarQuotient_tendsto_left_one p q hp hq hpq
      have hcmp : matchingBernoulliScalarQuotient p q r ≤ 2 * p * q := by
        apply ge_of_tendsto hlim
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr_lt),
          self_mem_nhdsWithin] with y hyr hy
        have hmono := matchingBernoulliScalarQuotient_monotoneOn_of_below_one
          p q r y hp hq hpq hr hy
          (by
            intro z hz
            exact hqr z ⟨hz.1, lt_trans hz.2 hy⟩)
        exact hmono ⟨le_rfl, le_of_lt hyr⟩ ⟨le_of_lt hyr, le_rfl⟩
          (le_of_lt hyr)
      have hcoeff := matchingBernoulliLogSobolevCoeff_ge_two_mul p q hp hq hpq
      exact hcmp.trans hcoeff
    · have hr_gt : 1 < r := lt_of_le_of_ne (le_of_not_gt hr_lt) hr1.symm
      have hqr' : ∀ x ∈ Set.Ioo 1 r, q ≤ p * x := by
        intro x hx
        have hxp : 1 < x := hx.1
        have hmul : p * 1 < p * x := mul_lt_mul_of_pos_left hxp hp
        nlinarith [hpq_le]
      have hlim := matchingBernoulliScalarQuotient_tendsto_right_one p q hp hq hpq
      have hcmp : matchingBernoulliScalarQuotient p q r ≤ 2 * p * q := by
        apply ge_of_tendsto hlim
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr_gt),
          self_mem_nhdsWithin] with y hyl hy
        have hanti := matchingBernoulliScalarQuotient_antitoneOn_of_above_one
          p q y r hp hq hpq hy
          (by
            intro z hz
            exact hqr' z ⟨lt_trans hy hz.1, hz.2⟩)
        exact hanti ⟨le_rfl, hyl.le⟩ ⟨hyl.le, le_rfl⟩ hyl.le
      have hcoeff := matchingBernoulliLogSobolevCoeff_ge_two_mul p q hp hq hpq
      exact hcmp.trans hcoeff
  · by_cases hqp : q < p
    · have hc_lt : q / p < 1 := by
        apply (div_lt_iff₀ hp).2
        linarith
      by_cases hrc : r < q / p
      · have hqr : ∀ x ∈ Set.Ioo r (q / p), p * x ≤ q := by
          intro x hx
          have hmul : p * x < p * (q / p) := mul_lt_mul_of_pos_left hx.2 hp
          have heq : p * (q / p) = q := by
            field_simp
          rw [heq] at hmul
          exact hmul.le
        have hmono := matchingBernoulliScalarQuotient_monotoneOn_of_below_one
          p q r (q / p) hp hq hpq hr hc_lt hqr
        have hR := hmono ⟨le_rfl, le_of_lt hrc⟩
          ⟨le_of_lt hrc, le_rfl⟩ (le_of_lt hrc)
        calc
          matchingBernoulliScalarQuotient p q r ≤
              matchingBernoulliScalarQuotient p q (q / p) := hR
          _ = matchingBernoulliLogSobolevCoeff p q :=
            matchingBernoulliScalarQuotient_sharpRatio_eq
              p q hp hq hpq hpq'
      · by_cases hcr : q / p < r
        · by_cases hr_lt : r < 1
          · have hqr : ∀ x ∈ Set.Ioo (q / p) r, q ≤ p * x := by
              intro x hx
              have hmul : p * (q / p) < p * x := mul_lt_mul_of_pos_left hx.1 hp
              have heq : p * (q / p) = q := by
                field_simp
              rw [heq] at hmul
              exact hmul.le
            have hanti := matchingBernoulliScalarQuotient_antitoneOn_of_below_one
              p q (q / p) r hp hq hpq hcpos hr_lt hqr
            have hR := hanti ⟨le_rfl, le_of_lt hcr⟩
              ⟨le_of_lt hcr, le_rfl⟩ (le_of_lt hcr)
            calc
              matchingBernoulliScalarQuotient p q r ≤
                  matchingBernoulliScalarQuotient p q (q / p) := hR
              _ = matchingBernoulliLogSobolevCoeff p q :=
                matchingBernoulliScalarQuotient_sharpRatio_eq
                  p q hp hq hpq hpq'
          · have hr_gt : 1 < r := lt_of_le_of_ne (le_of_not_gt hr_lt) hr1.symm
            have hqr : ∀ x ∈ Set.Ioo 1 r, q ≤ p * x := by
              intro x hx
              have hmul : p * 1 < p * x := mul_lt_mul_of_pos_left hx.1 hp
              nlinarith [hqp]
            have hlim := matchingBernoulliScalarQuotient_tendsto_right_one
              p q hp hq hpq
            have hcmp : matchingBernoulliScalarQuotient p q r ≤ 2 * p * q := by
              apply ge_of_tendsto hlim
              filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr_gt),
                self_mem_nhdsWithin] with y hyl hy
              have hanti := matchingBernoulliScalarQuotient_antitoneOn_of_above_one
                p q y r hp hq hpq hy
                (by
                  intro z hz
                  exact hqr z ⟨lt_trans hy hz.1, hz.2⟩)
              exact hanti ⟨le_rfl, hyl.le⟩ ⟨hyl.le, le_rfl⟩ hyl.le
            exact hcmp.trans (matchingBernoulliLogSobolevCoeff_ge_two_mul
              p q hp hq hpq)
        · have hrc_eq : r = q / p := le_antisymm
            (le_of_not_gt hcr) (le_of_not_gt hrc)
          subst r
          calc
            matchingBernoulliScalarQuotient p q (q / p) =
                matchingBernoulliLogSobolevCoeff p q :=
              matchingBernoulliScalarQuotient_sharpRatio_eq
                p q hp hq hpq hpq'
            _ ≤ matchingBernoulliLogSobolevCoeff p q := le_rfl
    · have hp_lt : p < q := lt_of_le_of_ne (le_of_not_gt hqp) hpq'
      have hc_gt : 1 < q / p := by
        apply (lt_div_iff₀ hp).2
        linarith
      by_cases hr_lt : r < 1
      · have hqr : ∀ x ∈ Set.Ioo r 1, p * x ≤ q := by
          intro x hx
          have hmul : p * x < p * 1 := mul_lt_mul_of_pos_left hx.2 hp
          nlinarith [hp_lt]
        have hlim := matchingBernoulliScalarQuotient_tendsto_left_one p q hp hq hpq
        have hcmp : matchingBernoulliScalarQuotient p q r ≤ 2 * p * q := by
          apply ge_of_tendsto hlim
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr_lt),
            self_mem_nhdsWithin] with y hyr hy
          have hmono := matchingBernoulliScalarQuotient_monotoneOn_of_below_one
            p q r y hp hq hpq hr hy
            (by
              intro z hz
              exact hqr z ⟨hz.1, lt_trans hz.2 hy⟩)
          exact hmono ⟨le_rfl, le_of_lt hyr⟩ ⟨le_of_lt hyr, le_rfl⟩
            (le_of_lt hyr)
        exact hcmp.trans (matchingBernoulliLogSobolevCoeff_ge_two_mul
          p q hp hq hpq)
      · have hr_gt : 1 < r := lt_of_le_of_ne (le_of_not_gt hr_lt) hr1.symm
        by_cases hrc : r < q / p
        · have hqr : ∀ x ∈ Set.Ioo r (q / p), p * x ≤ q := by
            intro x hx
            have hmul : p * x < p * (q / p) := mul_lt_mul_of_pos_left hx.2 hp
            have heq : p * (q / p) = q := by
              field_simp
            rw [heq] at hmul
            exact hmul.le
          have hmono := matchingBernoulliScalarQuotient_monotoneOn_of_above_one
            p q r (q / p) hp hq hpq hr_gt hqr
          have hR := hmono ⟨le_rfl, le_of_lt hrc⟩
            ⟨le_of_lt hrc, le_rfl⟩ (le_of_lt hrc)
          calc
            matchingBernoulliScalarQuotient p q r ≤
                matchingBernoulliScalarQuotient p q (q / p) := hR
            _ = matchingBernoulliLogSobolevCoeff p q :=
              matchingBernoulliScalarQuotient_sharpRatio_eq
                p q hp hq hpq hpq'
        · by_cases hcr : q / p < r
          · have hqr : ∀ x ∈ Set.Ioo (q / p) r, q ≤ p * x := by
              intro x hx
              have hmul : p * (q / p) < p * x := mul_lt_mul_of_pos_left hx.1 hp
              have heq : p * (q / p) = q := by
                field_simp
              rw [heq] at hmul
              exact hmul.le
            have hanti := matchingBernoulliScalarQuotient_antitoneOn_of_above_one
              p q (q / p) r hp hq hpq hc_gt hqr
            have hR := hanti ⟨le_rfl, le_of_lt hcr⟩
              ⟨le_of_lt hcr, le_rfl⟩ (le_of_lt hcr)
            calc
              matchingBernoulliScalarQuotient p q r ≤
                  matchingBernoulliScalarQuotient p q (q / p) := hR
              _ = matchingBernoulliLogSobolevCoeff p q :=
                matchingBernoulliScalarQuotient_sharpRatio_eq
                  p q hp hq hpq hpq'
          · have hrc_eq : r = q / p := le_antisymm
              (le_of_not_gt hcr) (le_of_not_gt hrc)
            subst r
            calc
              matchingBernoulliScalarQuotient p q (q / p) =
                  matchingBernoulliLogSobolevCoeff p q :=
                matchingBernoulliScalarQuotient_sharpRatio_eq
                  p q hp hq hpq hpq'
              _ ≤ matchingBernoulliLogSobolevCoeff p q := le_rfl

lemma matchingBernoulliScalarQuotient_continuousAt_zero (p q : ℝ) :
    ContinuousAt (matchingBernoulliScalarQuotient p q) 0 := by
  change ContinuousAt
    (fun z : ℝ => matchingBernoulliScalarEntropy p q z / (z - 1) ^ 2) 0
  have hsq : Continuous (fun z : ℝ => z ^ 2) := by fun_prop
  have hlogmul : Continuous (fun z : ℝ => z ^ 2 * Real.log (z ^ 2)) := by
    exact Real.continuous_mul_log.comp hsq
  have hfirst : ContinuousAt
      (fun z : ℝ => p * z ^ 2 * Real.log (z ^ 2)) 0 := by
    have h : ContinuousAt
        ((fun _ : ℝ => p) * (fun z : ℝ => z ^ 2 * Real.log (z ^ 2))) 0 :=
      ((continuous_const : Continuous (fun _ : ℝ => p)).mul hlogmul).continuousAt
    convert h using 1
    funext z
    simp only [Pi.mul_apply]
    ring
  have harg : Continuous (fun z : ℝ => p * z ^ 2 + q) := by fun_prop
  have hsecond : ContinuousAt
      (fun z : ℝ => (p * z ^ 2 + q) * Real.log (p * z ^ 2 + q)) 0 := by
    have h : ContinuousAt
        ((fun z : ℝ => z * Real.log z) ∘ (fun z : ℝ => p * z ^ 2 + q)) 0 :=
      (Real.continuous_mul_log.comp harg).continuousAt
    change ContinuousAt
      (fun z : ℝ => (p * z ^ 2 + q) * Real.log (p * z ^ 2 + q)) 0 at h
    exact h
  have hnum : ContinuousAt (matchingBernoulliScalarEntropy p q) 0 := by
    change ContinuousAt
      (fun z : ℝ =>
        p * z ^ 2 * Real.log (z ^ 2) -
          (p * z ^ 2 + q) * Real.log (p * z ^ 2 + q)) 0
    exact hfirst.sub hsecond
  have hden : ContinuousAt (fun z : ℝ => (z - 1) ^ 2) 0 := by fun_prop
  exact hnum.div hden (by norm_num)

lemma matchingBernoulliScalarQuotient_zero_le_coeff
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    matchingBernoulliScalarQuotient p q 0 ≤
      matchingBernoulliLogSobolevCoeff p q := by
  have hlim : Tendsto (matchingBernoulliScalarQuotient p q) (𝓝[>] 0)
      (𝓝 (matchingBernoulliScalarQuotient p q 0)) :=
    (matchingBernoulliScalarQuotient_continuousAt_zero p q).tendsto.mono_left
      nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with r hr hzr
  exact matchingBernoulliScalarQuotient_pos_le_coeff p q r hp hq hpq hzr
    (ne_of_lt hr)


/-- The sharp scalar step of the two-point Lee–Yau inequality: for `p, q > 0` with `p + q = 1` and
`x ≥ 0`, `matchingBernoulliScalarEntropy p q x ≤ c(p, q) (x - 1)²`, with `c` the logarithmic-mean
coefficient `matchingBernoulliLogSobolevCoeff p q`. -/

theorem matchingBernoulliScalarEntropy_quotient_le
    (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hx : 0 ≤ x) :
    matchingBernoulliScalarEntropy p q x ≤
      matchingBernoulliLogSobolevCoeff p q * (x - 1) ^ 2 := by
  by_cases hx0 : x = 0
  · subst x
    simpa [matchingBernoulliScalarQuotient] using
      matchingBernoulliScalarQuotient_zero_le_coeff p q hp hq hpq
  · by_cases hx1 : x = 1
    · subst x
      simp [matchingBernoulliScalarEntropy, hpq]
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hR := matchingBernoulliScalarQuotient_pos_le_coeff
        p q x hp hq hpq hxpos hx1
      rw [matchingBernoulliScalarQuotient] at hR
      exact (div_le_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hx1))).mp hR

/-- The weighted two-point log-Sobolev inequality: for weights `p, q > 0` with `p + q = 1`, the
weighted entropy of `(a², b²)` is at most `matchingBernoulliLogSobolevCoeff p q · (a - b)²`. This
is the outer step of the Lee–Yau induction for an arbitrary slice. -/

theorem matchingWeightedFiniteEntropy_bool_square_le
    (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    matchingWeightedFiniteEntropy
        (fun x : Bool => if x then p else q)
        (fun x : Bool => if x then a ^ 2 else b ^ 2) ≤
      matchingBernoulliLogSobolevCoeff p q * (a - b) ^ 2 := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      simp [matchingWeightedFiniteEntropy]
    · let A : ℝ := |a|
      have hA : 0 < A := by
        dsimp [A]
        exact abs_pos.mpr ha
      have hswap :
          matchingWeightedFiniteEntropy
              (fun x : Bool => if x then p else q)
              (fun x : Bool => if x then a ^ 2 else (0 : ℝ) ^ 2) =
            matchingWeightedFiniteEntropy
              (fun x : Bool => if x then q else p)
              (fun x : Bool => if x then (0 : ℝ) ^ 2 else A ^ 2) := by
        simp [matchingWeightedFiniteEntropy, A]
      have hnorm := matchingWeightedFiniteEntropy_bool_square_normalize
        q p 0 A hq hp hA
      have hnorm' :
          matchingWeightedFiniteEntropy
              (fun x : Bool => if x then q else p)
              (fun x : Bool => if x then (0 : ℝ) ^ 2 else A ^ 2) =
            A ^ 2 * matchingBernoulliScalarEntropy q p 0 := by
        simpa [matchingBernoulliScalarEntropy] using hnorm
      have hscalar0 := matchingBernoulliScalarEntropy_quotient_le
        q p 0 hq hp (by linarith) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hscalar0 (sq_nonneg A)
      calc
        matchingWeightedFiniteEntropy
              (fun x : Bool => if x then p else q)
              (fun x : Bool => if x then a ^ 2 else (0 : ℝ) ^ 2) =
            matchingWeightedFiniteEntropy
              (fun x : Bool => if x then q else p)
              (fun x : Bool => if x then (0 : ℝ) ^ 2 else A ^ 2) := hswap
        _ = A ^ 2 * matchingBernoulliScalarEntropy q p 0 := hnorm'
        _ ≤ A ^ 2 * (matchingBernoulliLogSobolevCoeff q p *
            (0 - 1) ^ 2) := hmul
        _ = matchingBernoulliLogSobolevCoeff p q * (a - 0) ^ 2 := by
          rw [matchingBernoulliLogSobolevCoeff_symm q p]
          simp [A, sq_abs]
          ring
  · let A : ℝ := |a|
    let B : ℝ := |b|
    have hA : 0 ≤ A := by
      dsimp [A]
      exact abs_nonneg _
    have hB : 0 < B := by
      dsimp [B]
      exact abs_pos.mpr hb
    have hAB : A / B * B = A := by
      field_simp
    have hnorm := matchingWeightedFiniteEntropy_bool_square_normalize
      p q (A / B) B hp hq hB
    have hnorm' :
        matchingWeightedFiniteEntropy
            (fun x : Bool => if x then p else q)
            (fun x : Bool => if x then A ^ 2 else B ^ 2) =
          B ^ 2 * matchingBernoulliScalarEntropy p q (A / B) := by
      simpa [matchingBernoulliScalarEntropy, hAB] using hnorm
    have hE :
        matchingWeightedFiniteEntropy
            (fun x : Bool => if x then p else q)
            (fun x : Bool => if x then a ^ 2 else b ^ 2) =
          B ^ 2 * matchingBernoulliScalarEntropy p q (A / B) := by
      simpa [A, B, sq_abs] using hnorm'
    have hscalar' := matchingBernoulliScalarEntropy_quotient_le
      p q (A / B) hp hq hpq (div_nonneg hA (le_of_lt hB))
    have hmul := mul_le_mul_of_nonneg_left hscalar' (sq_nonneg B)
    have hratio : B ^ 2 * (A / B - 1) ^ 2 = (A - B) ^ 2 := by
      field_simp
    have hcoeff : 0 ≤ matchingBernoulliLogSobolevCoeff p q :=
      le_of_lt (matchingBernoulliLogSobolevCoeff_pos p q hp hq)
    have habs : (A - B) ^ 2 ≤ (a - b) ^ 2 := by
      apply (sq_le_sq).2
      simpa [A, B] using abs_abs_sub_abs_le_abs_sub a b
    calc
      matchingWeightedFiniteEntropy
            (fun x : Bool => if x then p else q)
            (fun x : Bool => if x then a ^ 2 else b ^ 2) =
          B ^ 2 * matchingBernoulliScalarEntropy p q (A / B) := hE
      _ ≤ B ^ 2 * (matchingBernoulliLogSobolevCoeff p q *
          (A / B - 1) ^ 2) := hmul
      _ = matchingBernoulliLogSobolevCoeff p q *
          (B ^ 2 * (A / B - 1) ^ 2) := by ring
      _ = matchingBernoulliLogSobolevCoeff p q * (A - B) ^ 2 := by
        rw [hratio]
      _ ≤ matchingBernoulliLogSobolevCoeff p q * (a - b) ^ 2 :=
        mul_le_mul_of_nonneg_left habs hcoeff

theorem matchingSlice_coordinate_outer_le_cross
    {N r : ℕ} (hN : 2 ≤ N) (hr : 0 < r) (hrN : r < N)
    (i : Fin N) (f : Slice N r → ℝ) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let pType := {S : Slice N r // i ∈ S.1}
    let qType := {T : Slice N r // i ∉ T.1}
    let sigmaType := Σ S : pType, {j : Fin N // j ∉ S.1.1}
    let A := Probability.avg (fun S : pType => f S.1 ^ 2)
    let B := Probability.avg (fun T : qType => f T.1 ^ 2)
    let H := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
      (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
        i z.2.1 z.1.1)) ^ 2)
    matchingWeightedFiniteEntropy
        (fun b : Bool => if b then p else q)
        (fun b : Bool => if b then A else B) ≤
      (2 * matchingBernoulliLogSobolevCoeff p q) * H := by
  classical
  dsimp
  let p : ℝ := (r : ℝ) / (N : ℝ)
  let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
  let pType := {S : Slice N r // i ∈ S.1}
  let qType := {T : Slice N r // i ∉ T.1}
  let sigmaType := Σ S : pType, {j : Fin N // j ∉ S.1.1}
  let A := Probability.avg (fun S : pType => f S.1 ^ 2)
  let B := Probability.avg (fun T : qType => f T.1 ^ 2)
  let H := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
    (f z.1.1 - f (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r)
      i z.2.1 z.1.1)) ^ 2)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    have hnr : 0 < N - r := by omega
    positivity
  have hpq : p + q = 1 := by
    dsimp [p, q]
    field_simp [hN0]
    rw [Nat.cast_sub (le_of_lt hrN)]
    ring
  have hPcard :
      (Fintype.card pType : ℝ) =
        ((r : ℝ) / (N : ℝ)) * (Fintype.card (Slice N r) : ℝ) := by
    dsimp [pType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_with_coord_eq_prob_times_total hr
      (le_of_lt hrN) i
  have hQcard :
      (Fintype.card qType : ℝ) =
        (((N - r : ℕ) : ℝ) / (N : ℝ)) *
          (Fintype.card (Slice N r) : ℝ) := by
    dsimp [qType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    exact _root_.Slice.card_slices_without_coord_eq_prob_times_total hr
      (le_of_lt hrN) i
  have hLpos : (0 : ℝ) < Fintype.card (Slice N r) := by
    exact_mod_cast _root_.Slice.card_slice_pos (le_of_lt hrN)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hPpos : 0 < Fintype.card pType := by
    have h : (0 : ℝ) < Fintype.card pType := by
      rw [hPcard]
      have hrr : (0 : ℝ) < r := by exact_mod_cast hr
      exact mul_pos (div_pos hrr hNpos) hLpos
    exact_mod_cast h
  have hQpos : 0 < Fintype.card qType := by
    have h : (0 : ℝ) < Fintype.card qType := by
      rw [hQcard]
      have hnr : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < N - r by omega)
      exact mul_pos (div_pos hnr hNpos) hLpos
    exact_mod_cast h
  have hPnonempty : Nonempty pType := Fintype.card_pos_iff.mp hPpos
  have hQnonempty : Nonempty qType := Fintype.card_pos_iff.mp hQpos
  have hA : 0 ≤ A := by
    dsimp [A]
    exact @Probability.avg_nonneg pType inferInstance hPnonempty
      (fun S : pType => f S.1 ^ 2) (fun S => sq_nonneg (f S.1))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact @Probability.avg_nonneg qType inferInstance hQnonempty
      (fun T : qType => f T.1 ^ 2) (fun T => sq_nonneg (f T.1))
  have houter := matchingWeightedFiniteEntropy_bool_square_le
    p q (Real.sqrt A) (Real.sqrt B) hp hq hpq
  have houter' :
      matchingWeightedFiniteEntropy
          (fun b : Bool => if b then p else q)
          (fun b : Bool => if b then A else B) ≤
        matchingBernoulliLogSobolevCoeff p q *
          (Real.sqrt A - Real.sqrt B) ^ 2 := by
    simpa [Real.sq_sqrt hA, Real.sq_sqrt hB] using houter
  have hcross := matchingSlice_crossFiber_sqrt_diff_sq_le
    hN hr hrN i f
  have hcross' : (Real.sqrt A - Real.sqrt B) ^ 2 ≤ 2 * H := by
    dsimp [A, B, H, pType, qType, sigmaType] at hcross ⊢
    nlinarith [hcross]
  have hcoeff : 0 ≤ matchingBernoulliLogSobolevCoeff p q :=
    le_of_lt (matchingBernoulliLogSobolevCoeff_pos p q hp hq)
  calc
    matchingWeightedFiniteEntropy
          (fun b : Bool => if b then p else q)
          (fun b : Bool => if b then A else B) ≤
        matchingBernoulliLogSobolevCoeff p q *
          (Real.sqrt A - Real.sqrt B) ^ 2 := houter'
    _ ≤ matchingBernoulliLogSobolevCoeff p q * (2 * H) :=
      mul_le_mul_of_nonneg_left hcross' hcoeff
    _ = (2 * matchingBernoulliLogSobolevCoeff p q) * H := by ring


/-- Reindexing of the crossing fiber on the balanced slice: summing `f(S^{(i j)})²` over `S ∋ i`
and `j ∉ S` is the same as summing `f(T)²` over `T ∌ i` and `j ∈ T`. The sums are written with
guards so that the swap is a subtype equivalence. -/

theorem matchingBalancedSlice_crossFiber_squareSum
    {n : ℕ} (i : Fin (2 * n)) (f : Slice (2 * n) n → ℝ) :
    (∑ S : {S : Slice (2 * n) n // i ∈ S.1},
      ∑ j : Fin (2 * n),
        if j ∉ S.1.1 then
          f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2 else 0) =
      (∑ T : {T : Slice (2 * n) n // i ∉ T.1},
        ∑ j : Fin (2 * n),
          if j ∈ T.1.1 then f T.1 ^ 2 else 0) := by
  classical
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let qType := {T : Slice (2 * n) n // i ∉ T.1}
  let aType := {z : pType × Fin (2 * n) // z.2 ∉ z.1.1.1}
  let bType := {z : qType × Fin (2 * n) // z.2 ∈ z.1.1.1}
  have hforward_absent (S : pType) (j : Fin (2 * n)) (hj : j ∉ S.1.1) :
      i ∉ (swapSlice (n := 2 * n) (r := n) i j S.1).1 := by
    intro hi
    apply hj
    rw [swapSlice_val] at hi
    exact (mem_swapFinset_left_iff i j S.1.1).mp hi
  have hforward_present (S : pType) (j : Fin (2 * n)) (hj : j ∉ S.1.1) :
      j ∈ (swapSlice (n := 2 * n) (r := n) i j S.1).1 := by
    rw [swapSlice_val]
    exact (mem_swapFinset_right_iff i j S.1.1).mpr S.2
  have hback_present (T : qType) (j : Fin (2 * n)) (hj : j ∈ T.1.1) :
      i ∈ (swapSlice (n := 2 * n) (r := n) i j T.1).1 := by
    rw [swapSlice_val]
    exact (mem_swapFinset_left_iff i j T.1.1).mpr hj
  have hback_absent (T : qType) (j : Fin (2 * n)) (hj : j ∈ T.1.1) :
      j ∉ (swapSlice (n := 2 * n) (r := n) i j T.1).1 := by
    intro hj'
    apply T.2
    rw [swapSlice_val] at hj'
    exact (mem_swapFinset_right_iff i j T.1.1).mp hj'
  let forward : aType → bType := fun z =>
    ⟨(⟨swapSlice (n := 2 * n) (r := n) i z.1.2 z.1.1.1,
      hforward_absent z.1.1 z.1.2 z.2⟩, z.1.2),
      hforward_present z.1.1 z.1.2 z.2⟩
  let backward : bType → aType := fun z =>
    ⟨(⟨swapSlice (n := 2 * n) (r := n) i z.1.2 z.1.1.1,
      hback_present z.1.1 z.1.2 z.2⟩, z.1.2),
      hback_absent z.1.1 z.1.2 z.2⟩
  have hleft : Function.LeftInverse backward forward := by
    rintro ⟨⟨S, j⟩, hj⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact swapSlice_involutive (n := 2 * n) (r := n) i j S.1
    · rfl
  have hright : Function.RightInverse backward forward := by
    rintro ⟨⟨T, j⟩, hj⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact swapSlice_involutive (n := 2 * n) (r := n) i j T.1
    · rfl
  let e : aType ≃ bType := ⟨forward, backward, hleft, hright⟩
  have hsum :
      (∑ z : aType, f (swapSlice (n := 2 * n) (r := n) i z.1.2
          z.1.1.1) ^ 2) =
        ∑ z : bType, f z.1.1.1 ^ 2 := by
    apply Fintype.sum_equiv e
    intro z
    rfl
  have hA :
      (∑ z : aType, f (swapSlice (n := 2 * n) (r := n) i z.1.2
          z.1.1.1) ^ 2) =
        ∑ S : pType, ∑ j : Fin (2 * n),
          if j ∉ S.1.1 then
            f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2 else 0 := by
    rw [_root_.Slice.sum_subtype_eq_sum_dite]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hSj : j ∉ S.1.1 <;> simp [hSj]
  have hB :
      (∑ z : bType, f z.1.1.1 ^ 2) =
        ∑ T : qType, ∑ j : Fin (2 * n),
          if j ∈ T.1.1 then f T.1 ^ 2 else 0 := by
    rw [_root_.Slice.sum_subtype_eq_sum_dite]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro T hT
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hTj : j ∈ T.1.1 <;> simp [hTj]
  rw [← hA, hsum, hB]

/-- The normalized form of `matchingBalancedSlice_crossFiber_squareSum`: the average of
`f(S^{(i j)})²` over `S ∋ i` and `j ∉ S` equals the average of `f(T)²` over `T ∌ i`. -/

theorem matchingBalancedSlice_crossFiber_avg_square
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    Probability.avg (fun z :
      (Σ S : {S : Slice (2 * n) n // i ∈ S.1},
        {j : Fin (2 * n) // j ∉ S.1.1}) =>
      f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1) ^ 2) =
    Probability.avg (fun T : {T : Slice (2 * n) n // i ∉ T.1} => f T.1 ^ 2) := by
  classical
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let qType := {T : Slice (2 * n) n // i ∉ T.1}
  have hnpos : 0 < n := by omega
  have hpq :
      ∃ d : ℕ, 0 < d ∧
        Fintype.card pType = d ∧ Fintype.card qType = d := by
    rcases matchingBalancedSlice_coordinateFiber_card hn i with
      ⟨d, hd, hreg⟩
    have hP :
        Fintype.card pType =
          Fintype.card {S : Slice (2 * n) n //
            (if i ∈ S.1 then true else false) = true} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _)
      intro S
      by_cases hS : i ∈ S.1 <;> simp [hS]
    have hQ :
        Fintype.card qType =
          Fintype.card {S : Slice (2 * n) n //
            (if i ∈ S.1 then true else false) = false} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _)
      intro S
      by_cases hS : i ∈ S.1 <;> simp [hS]
    refine ⟨d, hd, hP.trans (hreg true), hQ.trans (hreg false)⟩
  rcases hpq with ⟨d, hd, hPcard, hQcard⟩
  have hcardj (S : pType) :
      Fintype.card {j : Fin (2 * n) // j ∉ S.1.1} = n := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin (2 * n) => j ∉ S.1.1)) =
          (Finset.univ : Finset (Fin (2 * n))) \ S.1.1 := by
      ext j
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Slice.card_coe]
    omega
  have hcardjmem (T : qType) :
      Fintype.card {j : Fin (2 * n) // j ∈ T.1.1} = n := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin (2 * n) => j ∈ T.1.1)) =
          T.1.1 := by
      ext j
      simp
    rw [hfilter]
    simp [Slice.card_coe]
  have hsumPair :
      (∑ S : pType, ∑ j : Fin (2 * n),
          if j ∉ S.1.1 then
            f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2 else 0) =
        (∑ T : qType, ∑ j : Fin (2 * n),
          if j ∈ T.1.1 then f T.1 ^ 2 else 0) := by
    simpa [pType, qType] using
      (matchingBalancedSlice_crossFiber_squareSum i f)
  have hSigma :
      Probability.avg (fun z :
        (Σ S : pType, {j : Fin (2 * n) // j ∉ S.1.1}) =>
          f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1) ^ 2) =
        Probability.avg (fun S : pType =>
          Probability.avg (fun j : {j : Fin (2 * n) // j ∉ S.1.1} =>
            f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2)) := by
    have hPnonempty : Nonempty pType := Fintype.card_pos_iff.mp (by
      rw [hPcard]
      exact hd)
    exact @Probability.avg_sigma_eq_avg_avg_of_card_eq
      pType inferInstance hPnonempty
      (fun S => {j : Fin (2 * n) // j ∉ S.1.1}) inferInstance
      n hcardj hnpos (fun S j =>
        f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2)
  have hleftExpand :
      Probability.avg (fun S : pType =>
        Probability.avg (fun j : {j : Fin (2 * n) // j ∉ S.1.1} =>
          f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2)) =
        (∑ S : pType, (∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
          f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2) / (n : ℝ)) /
          (d : ℝ) := by
    unfold Probability.avg
    rw [hPcard]
    simp_rw [hcardj]
  have hrightExpand :
      Probability.avg (fun T : qType => f T.1 ^ 2) =
        (∑ T : qType, f T.1 ^ 2) / (d : ℝ) := by
    unfold Probability.avg
    rw [hQcard]
  have hleftInner (T : qType) :
      (∑ j : {j : Fin (2 * n) // j ∈ T.1.1}, f T.1 ^ 2) =
        (n : ℝ) * f T.1 ^ 2 := by
    calc
      _ = (Fintype.card {j : Fin (2 * n) // j ∈ T.1.1} : ℝ) *
          f T.1 ^ 2 := by simp
      _ = _ := by rw [hcardjmem]
  have hrightInner :
      (∑ T : qType, ∑ j : {j : Fin (2 * n) // j ∈ T.1.1},
        f T.1 ^ 2) =
      (n : ℝ) * ∑ T : qType, f T.1 ^ 2 := by
    calc
      _ = ∑ T : qType, (n : ℝ) * f T.1 ^ 2 := by
        apply Finset.sum_congr rfl
        intro T hT
        exact hleftInner T
      _ = _ := by rw [Finset.mul_sum]
  have hleftSubtype :
      (∑ S : pType, ∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2) =
      ∑ S : pType, ∑ j : Fin (2 * n),
        if j ∉ S.1.1 then
          f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    convert _root_.Slice.sum_subtype_eq_sum_dite
      (Q := fun j : Fin (2 * n) => j ∉ S.1.1)
      (f := fun j => f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2) using 1;
      simp
  have hrightSubtype :
      (∑ T : qType, ∑ j : {j : Fin (2 * n) // j ∈ T.1.1},
        f T.1 ^ 2) =
      ∑ T : qType, ∑ j : Fin (2 * n),
        if j ∈ T.1.1 then f T.1 ^ 2 else 0 := by
    apply Finset.sum_congr rfl
    intro T hT
    simp
  have hleftSubDiv :
      (∑ S : pType, (∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2) / (n : ℝ)) =
      (∑ S : pType, ∑ j : Fin (2 * n),
        if j ∉ S.1.1 then
          f (swapSlice (n := 2 * n) (r := n) i j S.1) ^ 2 else 0) / (n : ℝ) := by
    calc
      _ = (∑ S : pType, ∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        f (swapSlice (n := 2 * n) (r := n) i j.1 S.1) ^ 2) / (n : ℝ) := by
          rw [Finset.sum_div]
      _ = _ := by rw [hleftSubtype]
  rw [hSigma, hleftExpand, hleftSubDiv, hsumPair, ← hrightSubtype,
    hrightInner, hrightExpand]
  field_simp

/-- The square roots of the conditional square means `A` (over `S ∋ i`) and `B` (over `S ∌ i`)
satisfy `(√A - √B)² / 2 ≤` half the average squared difference along crossing transpositions,
by Cauchy–Schwarz. -/

theorem matchingBalancedSlice_crossFiber_sqrt_diff_sq_le
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    let A := Probability.avg (fun S : {S : Slice (2 * n) n // i ∈ S.1} =>
      f S.1 ^ 2)
    let B := Probability.avg (fun T : {T : Slice (2 * n) n // i ∉ T.1} =>
      f T.1 ^ 2)
    (Real.sqrt A - Real.sqrt B) ^ 2 / 2 ≤
      (1 / 2 : ℝ) * Probability.avg (fun z :
        (Σ S : {S : Slice (2 * n) n // i ∈ S.1},
          {j : Fin (2 * n) // j ∉ S.1.1}) =>
        (f z.1.1 -
          f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2) := by
  exact matchingSlice_crossFiber_sqrt_diff_sq_le (N := 2 * n) (r := n)
    (by omega) (by omega) (by omega) i f

theorem matchingBalancedSlice_entropy_le_coordinate_crossFiber
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    matchingSliceEntropy (fun S => f S ^ 2) ≤
      Probability.avg (fun b : Bool =>
        matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) +
      (1 / 2 : ℝ) * Probability.avg (fun z :
        (Σ S : {S : Slice (2 * n) n // i ∈ S.1},
          {j : Fin (2 * n) // j ∉ S.1.1}) =>
        (f z.1.1 -
          f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2) := by
  classical
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let qType := {S : Slice (2 * n) n // i ∉ S.1}
  let pMap := {S : Slice (2 * n) n //
    (if i ∈ S.1 then true else false) = true}
  let qMap := {S : Slice (2 * n) n //
    (if i ∈ S.1 then true else false) = false}
  rcases matchingBalancedSlice_coordinateFiber_card hn i with
    ⟨d, hd, hreg⟩
  have hPcard : Fintype.card pMap = d := by
    simpa [pMap] using hreg true
  have hQcard : Fintype.card qMap = d := by
    simpa [qMap] using hreg false
  have hPMapNonempty : Nonempty pMap := Fintype.card_pos_iff.mp (by
    rw [hPcard]
    exact hd)
  have hQMapNonempty : Nonempty qMap := Fintype.card_pos_iff.mp (by
    rw [hQcard]
    exact hd)
  let A : ℝ := Probability.avg (fun q : pMap => f q.1 ^ 2)
  let B : ℝ := Probability.avg (fun q : qMap => f q.1 ^ 2)
  let eP : pType ≃ pMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1
    · simp [hS]
    · simp [hS]
  let eQ : qType ≃ qMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1
    · simp [hS]
    · simp [hS]
  have hAeq :
      A = Probability.avg (fun q : pType => f q.1 ^ 2) := by
    calc
      A = Probability.avg (fun q : pMap => f q.1 ^ 2) := rfl
      _ = Probability.avg (fun q : pType => f (eP q).1 ^ 2) := by
        exact (Probability.avg_equiv eP (fun q : pMap => f q.1 ^ 2)).symm
      _ = Probability.avg (fun q : pType => f q.1 ^ 2) := by
        apply congrArg Probability.avg
        funext q
        rfl
  have hBeq :
      B = Probability.avg (fun q : qType => f q.1 ^ 2) := by
    calc
      B = Probability.avg (fun q : qMap => f q.1 ^ 2) := rfl
      _ = Probability.avg (fun q : qType => f (eQ q).1 ^ 2) := by
        exact (Probability.avg_equiv eQ (fun q : qMap => f q.1 ^ 2)).symm
      _ = Probability.avg (fun q : qType => f q.1 ^ 2) := by
        apply congrArg Probability.avg
        funext q
        rfl
  have hAnonneg : 0 ≤ A := by
    dsimp [A]
    exact @Probability.avg_nonneg pMap inferInstance hPMapNonempty
      (fun q : pMap => f q.1 ^ 2) (fun q => sq_nonneg (f q.1))
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact @Probability.avg_nonneg qMap inferInstance hQMapNonempty
      (fun q : qMap => f q.1 ^ 2) (fun q => sq_nonneg (f q.1))
  have houter0 := matchingFiniteEntropy_bool_square_le
    (Real.sqrt A) (Real.sqrt B)
  have houter :
      matchingFiniteEntropy (fun b : Bool => if b then A else B) ≤
        (Real.sqrt A - Real.sqrt B) ^ 2 / 2 := by
    simpa [Real.sq_sqrt hAnonneg, Real.sq_sqrt hBnonneg] using houter0
  have hmeans :
      matchingFiniteEntropy (fun b : Bool =>
        Probability.avg (fun q : {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) =
      matchingFiniteEntropy (fun b : Bool => if b then A else B) := by
    congr 1
    funext b
    cases b <;> rfl
  rcases matchingBalancedSlice_entropy_coordinateChainRule hn i
      (fun S => f S ^ 2) with ⟨d', hd', hchain⟩
  have hcross :
      (Real.sqrt A - Real.sqrt B) ^ 2 / 2 ≤
        (1 / 2 : ℝ) * Probability.avg (fun z :
          (Σ S : {S : Slice (2 * n) n // i ∈ S.1},
            {j : Fin (2 * n) // j ∉ S.1.1}) =>
          (f z.1.1 -
            f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2) := by
    rw [hAeq, hBeq]
    simpa [pType, qType] using
      (matchingBalancedSlice_crossFiber_sqrt_diff_sq_le hn i f)
  rw [show matchingSliceEntropy (fun S => f S ^ 2) =
      matchingFiniteEntropy (fun S => f S ^ 2) by rfl]
  rw [hchain, hmeans]
  exact add_le_add_right (le_trans houter hcross) _

/-- Half the average squared crossing difference at `i` is the row of the ordered transposition
square sum at `i`, divided by `2n · |{S : i ∈ S}|`. -/

theorem matchingBalancedSlice_crossFiber_avg_diff_sq_eq_row
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    let pType := {S : Slice (2 * n) n // i ∈ S.1}
    let sigmaType := Σ S : pType, {j : Fin (2 * n) // j ∉ S.1.1}
    let R := ∑ S : pType, ∑ j : Fin (2 * n),
      if j ∉ S.1.1 then
        (f S.1 - f (swapSlice (n := 2 * n) (r := n) i j S.1)) ^ 2 else 0
    (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
      (f z.1.1 -
        f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2) =
      R / ((n : ℝ) * 2 * (Fintype.card pType : ℝ)) := by
  classical
  dsimp
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let sigmaType := Σ S : pType, {j : Fin (2 * n) // j ∉ S.1.1}
  let x : sigmaType → ℝ := fun z =>
    (f z.1.1 -
      f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2
  let R := ∑ S : pType, ∑ j : Fin (2 * n),
      if j ∉ S.1.1 then
        (f S.1 - f (swapSlice (n := 2 * n) (r := n) i j S.1)) ^ 2 else 0
  have hnpos : 0 < n := by omega
  rcases matchingBalancedSlice_coordinateFiber_card hn i with
    ⟨d, hd, hreg⟩
  have hPcard : Fintype.card pType = d := by
    have hP :
        Fintype.card pType =
          Fintype.card {S : Slice (2 * n) n //
            (if i ∈ S.1 then true else false) = true} := by
      apply Fintype.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _)
      intro S
      by_cases hS : i ∈ S.1 <;> simp [hS]
    exact hP.trans (hreg true)
  have hcardj (S : pType) :
      Fintype.card {j : Fin (2 * n) // j ∉ S.1.1} = n := by
    rw [Fintype.card_subtype]
    have hfilter :
        (Finset.univ.filter (fun j : Fin (2 * n) => j ∉ S.1.1)) =
          (Finset.univ : Finset (Fin (2 * n))) \ S.1.1 := by
      ext j
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Slice.card_coe]
    omega
  have hPpos : 0 < Fintype.card pType := by
    rw [hPcard]
    exact hd
  have hPnonempty : Nonempty pType := Fintype.card_pos_iff.mp hPpos
  have hSigma :
      Probability.avg (fun z : sigmaType => x z) =
        (∑ S : pType, (∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
          x ⟨S, j⟩) / (n : ℝ)) / (d : ℝ) := by
    have h :=
      @Probability.avg_sigma_eq_avg_avg_of_card_eq
        pType inferInstance hPnonempty
        (fun S => {j : Fin (2 * n) // j ∉ S.1.1}) inferInstance
        n hcardj hnpos (fun S j => x ⟨S, j⟩)
    rw [h]
    unfold Probability.avg
    rw [hPcard]
    simp_rw [hcardj]
  have hSubtype :
      (∑ S : pType, ∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        x ⟨S, j⟩) = R := by
    apply Finset.sum_congr rfl
    intro S hS
    convert _root_.Slice.sum_subtype_eq_sum_dite
      (Q := fun j : Fin (2 * n) => j ∉ S.1.1)
      (f := fun j =>
        (f S.1 - f (swapSlice (n := 2 * n) (r := n) i j S.1)) ^ 2) using 1;
      simp
  have houter :
      (∑ S : pType, (∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        x ⟨S, j⟩) / (n : ℝ)) =
      (∑ S : pType, ∑ j : {j : Fin (2 * n) // j ∉ S.1.1},
        x ⟨S, j⟩) / (n : ℝ) := by
    rw [Finset.sum_div]
  rw [hSigma, houter, hSubtype, hPcard]
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hnn : (n : ℝ) ≠ 0 := by positivity
  field_simp [hdn, hnn]
  ring

/-- The row of the ordered transposition square sum at `i` is at most the full sum, all terms
being nonnegative. -/

theorem matchingBalancedSlice_crossFiber_row_le_orderedSquareSum
    {n : ℕ} (i : Fin (2 * n)) (f : Slice (2 * n) n → ℝ) :
    let pType := {S : Slice (2 * n) n // i ∈ S.1}
    let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
      fun a b S =>
        (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
    let R := ∑ S : pType, ∑ b : Fin (2 * n),
      if b ∉ S.1.1 then g i b S.1 else 0
    let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
    R ≤ totalRaw := by
  classical
  dsimp
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
    fun a b S =>
      (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
  let R := ∑ S : pType, ∑ b : Fin (2 * n),
      if b ∉ S.1.1 then g i b S.1 else 0
  let rowRaw := ∑ b : Fin (2 * n),
      if i = b then 0 else ∑ S : Slice (2 * n) n, g i b S
  let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
  have hRreorder :
      R = ∑ b : Fin (2 * n), ∑ S : pType,
        if b ∉ S.1.1 then g i b S.1 else 0 := by
    dsimp [R]
    rw [Finset.sum_comm]
  have hfixed (b : Fin (2 * n)) :
      (∑ S : pType, if b ∉ S.1.1 then g i b S.1 else 0) ≤
        ∑ S : Slice (2 * n) n,
          if i = b then 0 else g i b S := by
    have hsub :
        (∑ S : pType, if b ∉ S.1.1 then g i b S.1 else 0) =
          ∑ S : Slice (2 * n) n,
            if h : i ∈ S.1 then
              if b ∉ S.1 then g i b S else 0
            else 0 := by
      convert _root_.Slice.sum_subtype_eq_sum_dite
        (Q := fun S : Slice (2 * n) n => i ∈ S.1)
        (f := fun S : {S : Slice (2 * n) n // i ∈ S.1} =>
          if b ∉ S.1.1 then g i b S.1 else 0) using 1
    rw [hsub]
    apply Finset.sum_le_sum
    intro S hS
    by_cases hi : i ∈ S.1
    · by_cases hb : b ∉ S.1
      · have hib : i ≠ b := by
          intro h
          subst b
          exact hb hi
        simp [hi, hb, hib]
      · by_cases hib : i = b
        · simp [hb, hib]
        · simp [hi, hb, hib]
          positivity
    · by_cases hib : i = b
      · subst b
        simp [hi]
      · simp [hi, hib]
        positivity
  have hRrow : R ≤ rowRaw := by
    rw [hRreorder]
    apply Finset.sum_le_sum
    intro b hb
    have hb' := hfixed b
    by_cases hib : i = b
    · simpa [hib] using hb'
    · simpa [hib] using hb'
  have hrowtotal : rowRaw ≤ totalRaw := by
    dsimp [rowRaw, totalRaw]
    have hEmbed :
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            if a = i then
              (if i = b then 0 else ∑ S : Slice (2 * n) n, g i b S)
            else 0) =
          ∑ a : Fin (2 * n), if a = i then
            ∑ b : Fin (2 * n),
              if i = b then 0 else ∑ S : Slice (2 * n) n, g i b S
            else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hai : a = i <;> simp [hai]
    calc
      (∑ b : Fin (2 * n), if i = b then 0 else
          ∑ S : Slice (2 * n) n, g i b S) =
          ∑ a : Fin (2 * n), if a = i then
            ∑ b : Fin (2 * n),
              if i = b then 0 else ∑ S : Slice (2 * n) n, g i b S
            else 0 := by
              rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin (2 * n))) i]
              simp
      _ = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
            if a = i then
              (if i = b then 0 else ∑ S : Slice (2 * n) n, g i b S)
            else 0 := by
              rw [hEmbed]
      _ ≤ ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases hai : a = i
        · subst a
          simp
        · simp [hai]
          by_cases hab : a = b
          · simp [hab]
          · positivity
  exact le_trans hRrow hrowtotal

/-- The average of the ordered transposition square sum is the raw sum divided by twice the
cardinality of the slice. -/

theorem matchingBalancedSlice_orderedSwapSq_avg_eq_raw
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
      fun a b S =>
        (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
    let E := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n => g a b S)
    let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
    E = totalRaw / ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
  classical
  let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
    fun a b S =>
      (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
  let E := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n => g a b S)
  let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
  change E = totalRaw / ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))
  have hLpos : 0 < Fintype.card (Slice (2 * n) n) :=
    _root_.Slice.card_slice_pos (by omega)
  have hLne : (Fintype.card (Slice (2 * n) n) : ℝ) ≠ 0 := by
    positivity
  have hterm (a b : Fin (2 * n)) :
      (if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n => g a b S)) =
        ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))⁻¹ *
          (if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) := by
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_right hab]
      unfold Probability.avg
      simp only [ite_eq_right hab]
      field_simp [hLne]
  let c : ℝ := ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))⁻¹
  dsimp only [E, totalRaw]
  simp_rw [hterm]
  change (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      c * (if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S)) =
    (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) /
      ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))
  calc
    (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        c * (if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S)) =
        ∑ a : Fin (2 * n), c * (∑ b : Fin (2 * n),
          if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = c * (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S) := by
      rw [Finset.mul_sum]
    _ = _ := by
      dsimp [c]
      ring

theorem matchingBalancedSlice_crossFiber_avg_diff_sq_avg_coord_eq_dirichlet
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    let H : Fin (2 * n) → ℝ := fun i =>
      (1 / 2 : ℝ) * Probability.avg
        (fun z : Σ S : {S : Slice (2 * n) n // i ∈ S.1},
          {j : Fin (2 * n) // j ∉ S.1.1} =>
          (f z.1.1 - f (swapSlice (n := 2 * n) (r := n)
            i z.2.1 z.1.1)) ^ 2)
    (1 / ((2 * n : ℕ) : ℝ)) * ∑ i : Fin (2 * n), H i =
      (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
        matchingAllTranspositionDirichlet f := by
  classical
  let pType : Fin (2 * n) → Type := fun i =>
    {S : Slice (2 * n) n // i ∈ S.1}
  let sigmaType : (i : Fin (2 * n)) → Type := fun i =>
    Σ S : pType i, {j : Fin (2 * n) // j ∉ S.1.1}
  let H : Fin (2 * n) → ℝ := fun i =>
    (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType i =>
      (f z.1.1 - f (swapSlice (n := 2 * n) (r := n)
        i z.2.1 z.1.1)) ^ 2)
  let R : Fin (2 * n) → ℝ := fun i =>
    ∑ S : pType i, ∑ b : Fin (2 * n),
      if b ∉ S.1.1 then
        (f S.1 - f (swapSlice (n := 2 * n) (r := n) i b S.1)) ^ 2 else 0
  let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
    fun a b S =>
      (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
  change (1 / ((2 * n : ℕ) : ℝ)) * ∑ i : Fin (2 * n), H i =
    (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
      matchingAllTranspositionDirichlet f
  have hHi (i : Fin (2 * n)) :
      H i = R i / ((n : ℝ) * 2 * (Fintype.card (pType i) : ℝ)) := by
    simpa [H, R, pType, sigmaType] using
      (matchingBalancedSlice_crossFiber_avg_diff_sq_eq_row hn i f)
  have hcard (i : Fin (2 * n)) :
      (Fintype.card (pType i) : ℝ) =
        (Fintype.card (Slice (2 * n) n) : ℝ) / 2 := by
    dsimp [pType]
    rw [_root_.Slice.card_subtype_eq_card_filter]
    have h := _root_.Slice.card_slices_with_coord_eq_prob_times_total
      (n := 2 * n) (r := n) (by omega) (by omega) i
    rw [h]
    have hnreal : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (show 0 < n by omega))
    field_simp [hnreal]
    norm_num [Nat.cast_mul]
    ring
  have hsumH :
      (∑ i : Fin (2 * n), H i) =
        (∑ i : Fin (2 * n), R i) /
          ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
    calc
      (∑ i : Fin (2 * n), H i) =
          ∑ i : Fin (2 * n),
            R i / ((n : ℝ) * 2 * (Fintype.card (pType i) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hHi i
      _ = ∑ i : Fin (2 * n),
          R i / ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcard]
        congr 1
        ring
      _ = (∑ i : Fin (2 * n), R i) /
          ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
        rw [Finset.sum_div]
  have hRexpand (i : Fin (2 * n)) :
      R i =
        ∑ S : Slice (2 * n) n,
          if i ∈ S.1 then
            ∑ b : Fin (2 * n), if b ∉ S.1 then g i b S else 0
          else 0 := by
    dsimp [R, pType]
    convert _root_.Slice.sum_subtype_eq_sum_dite
      (Q := fun S : Slice (2 * n) n => i ∈ S.1)
      (f := fun S : {S : Slice (2 * n) n // i ∈ S.1} =>
        ∑ b : Fin (2 * n), if b ∉ S.1.1 then
          (f S.1 - f (swapSlice (n := 2 * n) (r := n)
        i b S.1)) ^ 2 else 0) using 1;
      simp [g]
  let Rcross : ℝ :=
    ∑ S : Slice (2 * n) n, ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a ∈ S.1 then
        if b ∉ S.1 then g a b S else 0
      else 0
  have hsumR : (∑ i : Fin (2 * n), R i) = Rcross := by
    calc
      (∑ i : Fin (2 * n), R i) =
          ∑ i : Fin (2 * n), ∑ S : Slice (2 * n) n,
            if i ∈ S.1 then
              ∑ b : Fin (2 * n), if b ∉ S.1 then g i b S else 0
            else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hRexpand]
      _ = ∑ S : Slice (2 * n) n, ∑ i : Fin (2 * n),
            if i ∈ S.1 then
              ∑ b : Fin (2 * n), if b ∉ S.1 then g i b S else 0
            else 0 := by
        rw [Finset.sum_comm]
      _ = Rcross := by
        dsimp [Rcross]
        apply Finset.sum_congr rfl
        intro S hS
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hmem : a ∈ S.1
        · simp [hmem]
        · simp [hmem]
  let totalRaw : ℝ :=
    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
  have hraw : totalRaw = 2 * Rcross := by
    simpa [totalRaw, Rcross, g] using
      (matchingBalancedSlice_orderedSquareSum_eq_twoCrossFiberRaw f)
  let E : ℝ := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n => g a b S)
  have hE : E = totalRaw /
      ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
    simpa [E, totalRaw, g] using
      (matchingBalancedSlice_orderedSwapSq_avg_eq_raw hn f)
  have h2n : 2 ≤ 2 * n := by omega
  have hD :
      matchingAllTranspositionDirichlet f =
        (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) * E := by
    simpa [E, g] using
      (matchingAllTranspositionDirichlet_eq_orderedSwapSq h2n f)
  have hLreal : (Fintype.card (Slice (2 * n) n) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (_root_.Slice.card_slice_pos (by omega)))
  have hDexpr :
      matchingAllTranspositionDirichlet f =
        (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
          (Rcross / (Fintype.card (Slice (2 * n) n) : ℝ)) := by
    calc
      matchingAllTranspositionDirichlet f =
          (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) * E := hD
      _ = (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
          (totalRaw /
            ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))) := by
        rw [hE]
      _ = (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
          (Rcross / (Fintype.card (Slice (2 * n) n) : ℝ)) := by
        rw [hraw]
        field_simp [hLreal]
  have hnreal : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < n by omega))
  have hNreal : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (show 0 < 2 * n - 1 by omega))
  calc
    (1 / ((2 * n : ℕ) : ℝ)) * ∑ i : Fin (2 * n), H i =
        (1 / ((2 * n : ℕ) : ℝ)) *
          ((∑ i : Fin (2 * n), R i) /
            ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))) := by
      rw [hsumH]
    _ = (1 / ((2 * n : ℕ) : ℝ)) *
          (Rcross /
            ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ))) := by
      rw [hsumR]
    _ = (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
      rw [hDexpr]
      norm_num [Nat.cast_mul]
      field_simp [hnreal, hNreal, hLreal]

theorem matchingBalancedSlice_entropy_le_coordinate_average_crossFiber
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    matchingSliceEntropy (fun S => f S ^ 2) ≤
      (1 / ((2 * n : ℕ) : ℝ)) *
          ∑ i : Fin (2 * n), Probability.avg (fun b : Bool =>
            matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
              (if i ∈ S.1 then true else false) = b} =>
              f q.1 ^ 2)) +
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
  classical
  let Fent : Fin (2 * n) → ℝ := fun i =>
    Probability.avg (fun b : Bool =>
      matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
        (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2))
  let H : Fin (2 * n) → ℝ := fun i =>
    (1 / 2 : ℝ) * Probability.avg (fun z :
      (Σ S : {S : Slice (2 * n) n // i ∈ S.1},
        {j : Fin (2 * n) // j ∉ S.1.1}) =>
      (f z.1.1 -
        f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2)
  let E : ℝ := matchingSliceEntropy (fun S => f S ^ 2)
  let Nreal : ℝ := (2 * n : ℕ)
  have hpoint (i : Fin (2 * n)) : E ≤ Fent i + H i := by
    simpa [E, Fent, H] using
      (matchingBalancedSlice_entropy_le_coordinate_crossFiber hn i f)
  have hsum :
      ∑ i : Fin (2 * n), E ≤ ∑ i : Fin (2 * n), (Fent i + H i) := by
    exact Finset.sum_le_sum (fun i hi => hpoint i)
  have hleft :
      (∑ i : Fin (2 * n), E) = Nreal * E := by
    simp [Nreal]
  have hNpos : 0 < Nreal := by
    dsimp [Nreal]
    positivity
  have hNne : Nreal ≠ 0 := ne_of_gt hNpos
  have hAgg :
      (1 / Nreal) * ∑ i : Fin (2 * n), H i =
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
    simpa [Nreal, H] using
      (matchingBalancedSlice_crossFiber_avg_diff_sq_avg_coord_eq_dirichlet hn f)
  change E ≤
      (1 / Nreal) * ∑ i : Fin (2 * n), Fent i +
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f
  calc
    E = (1 / Nreal) * (∑ i : Fin (2 * n), E) := by
      rw [hleft]
      field_simp [hNne]
    _ ≤ (1 / Nreal) * (∑ i : Fin (2 * n), (Fent i + H i)) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / Nreal) * ∑ i : Fin (2 * n), Fent i +
        (1 / Nreal) * ∑ i : Fin (2 * n), H i := by
      rw [Finset.sum_add_distrib]
      ring
    _ = (1 / Nreal) * ∑ i : Fin (2 * n), Fent i +
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
      rw [hAgg]

theorem matchingBalancedSlice_coordinateFiberEntropy_eq_lower
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    let pType := {S : Slice (2 * n) n // i ∈ S.1}
    let qType := {S : Slice (2 * n) n // i ∉ S.1}
    let eIn : Slice (2 * n - 1) (n - 1) ≃ pType :=
      (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n)
        (by omega) i).symm.trans
        (_root_.Slice.noIn_presentIn_equiv (n := 2 * n) (r := n)
          (by omega) i)
    let eOut : Slice (2 * n - 1) n ≃ qType :=
      (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n + 1)
        (by omega) i).symm
    Probability.avg (fun b : Bool =>
      matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
        (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) =
      (1 / 2 : ℝ) * matchingFiniteEntropy
        (fun T : Slice (2 * n - 1) (n - 1) => f (eIn T).1 ^ 2) +
      (1 / 2 : ℝ) * matchingFiniteEntropy
        (fun T : Slice (2 * n - 1) n => f (eOut T).1 ^ 2) := by
  classical
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let qType := {S : Slice (2 * n) n // i ∉ S.1}
  let eIn : Slice (2 * n - 1) (n - 1) ≃ pType :=
    (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n)
      (by omega) i).symm.trans
      (_root_.Slice.noIn_presentIn_equiv (n := 2 * n) (r := n)
        (by omega) i)
  let eOut : Slice (2 * n - 1) n ≃ qType :=
    (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n + 1)
      (by omega) i).symm
  let pMap := {S : Slice (2 * n) n //
    (if i ∈ S.1 then true else false) = true}
  let qMap := {S : Slice (2 * n) n //
    (if i ∈ S.1 then true else false) = false}
  rcases matchingBalancedSlice_coordinateFiber_card hn i with
    ⟨d, hd, hreg⟩
  have hPcard : Fintype.card pMap = d := by
    simpa [pMap] using hreg true
  have hQcard : Fintype.card qMap = d := by
    simpa [qMap] using hreg false
  have hEntropyEquiv {α β : Type} [Fintype α] [Fintype β]
      (e : α ≃ β) (u : β → ℝ) :
      matchingFiniteEntropy (fun a : α => u (e a)) =
        matchingFiniteEntropy u := by
    unfold matchingFiniteEntropy
    have hlog := Probability.avg_equiv e (fun b : β => u b * Real.log (u b))
    have hu := Probability.avg_equiv e u
    rw [show Probability.avg (fun a : α =>
        u (e a) * Real.log (u (e a))) = Probability.avg (fun b : β =>
          u b * Real.log (u b)) by
      simpa using hlog]
    rw [show Probability.avg (fun a : α => u (e a)) = Probability.avg u by
      exact hu]
  let eP : pType ≃ pMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  let eQ : qType ≃ qMap := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  have hP :
      matchingFiniteEntropy (fun q : pMap => f q.1 ^ 2) =
        matchingFiniteEntropy (fun q : pType => f q.1 ^ 2) := by
    calc
      matchingFiniteEntropy (fun q : pMap => f q.1 ^ 2) =
          matchingFiniteEntropy (fun q : pType => f (eP q).1 ^ 2) := by
            exact (hEntropyEquiv (α := pType) (β := pMap) eP
              (fun q : pMap => f q.1 ^ 2)).symm
      _ = matchingFiniteEntropy (fun q : pType => f q.1 ^ 2) := by
        congr 1
  have hQ :
      matchingFiniteEntropy (fun q : qMap => f q.1 ^ 2) =
        matchingFiniteEntropy (fun q : qType => f q.1 ^ 2) := by
    calc
      matchingFiniteEntropy (fun q : qMap => f q.1 ^ 2) =
          matchingFiniteEntropy (fun q : qType => f (eQ q).1 ^ 2) := by
            exact (hEntropyEquiv (α := qType) (β := qMap) eQ
              (fun q : qMap => f q.1 ^ 2)).symm
      _ = matchingFiniteEntropy (fun q : qType => f q.1 ^ 2) := by
        congr 1
  have hFent :
      Probability.avg (fun b : Bool =>
        matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) =
        (1 / 2 : ℝ) * matchingFiniteEntropy
            (fun q : pMap => f q.1 ^ 2) +
          (1 / 2 : ℝ) * matchingFiniteEntropy
            (fun q : qMap => f q.1 ^ 2) := by
    unfold Probability.avg
    norm_num [Fintype.card_bool]
    ring
  have hIn :
      matchingFiniteEntropy (fun q : pType => f q.1 ^ 2) =
        matchingFiniteEntropy
          (fun T : Slice (2 * n - 1) (n - 1) => f (eIn T).1 ^ 2) := by
    exact (hEntropyEquiv (α := Slice (2 * n - 1) (n - 1))
      (β := pType) eIn (fun q : pType => f q.1 ^ 2)).symm
  have hOut :
      matchingFiniteEntropy (fun q : qType => f q.1 ^ 2) =
        matchingFiniteEntropy
          (fun T : Slice (2 * n - 1) n => f (eOut T).1 ^ 2) := by
    exact (hEntropyEquiv (α := Slice (2 * n - 1) n)
      (β := qType) eOut (fun q : qType => f q.1 ^ 2)).symm
  change Probability.avg (fun b : Bool =>
      matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
        (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) =
      (1 / 2 : ℝ) * matchingFiniteEntropy
        (fun T : Slice (2 * n - 1) (n - 1) => f (eIn T).1 ^ 2) +
      (1 / 2 : ℝ) * matchingFiniteEntropy
        (fun T : Slice (2 * n - 1) n => f (eOut T).1 ^ 2)
  rw [hFent, hP, hQ, hIn, hOut]

theorem matchingBalancedSlice_entropy_le_lowerSlice_average_crossFiber
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    let eIn : (i : Fin (2 * n)) →
        Slice (2 * n - 1) (n - 1) ≃
          {S : Slice (2 * n) n // i ∈ S.1} :=
      fun i =>
        (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n)
          (by omega) i).symm.trans
          (_root_.Slice.noIn_presentIn_equiv (n := 2 * n) (r := n)
            (by omega) i)
    let eOut : (i : Fin (2 * n)) →
        Slice (2 * n - 1) n ≃
          {S : Slice (2 * n) n // i ∉ S.1} :=
      fun i =>
        (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n + 1)
          (by omega) i).symm
    matchingSliceEntropy (fun S => f S ^ 2) ≤
      (1 / ((2 * n : ℕ) : ℝ)) *
        ∑ i : Fin (2 * n),
          ((1 / 2 : ℝ) * matchingFiniteEntropy
              (fun T : Slice (2 * n - 1) (n - 1) =>
                f ((eIn i T).1) ^ 2) +
            (1 / 2 : ℝ) * matchingFiniteEntropy
              (fun T : Slice (2 * n - 1) n =>
                f ((eOut i T).1) ^ 2)) +
      (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
        matchingAllTranspositionDirichlet f := by
  classical
  let eIn : (i : Fin (2 * n)) →
      Slice (2 * n - 1) (n - 1) ≃
        {S : Slice (2 * n) n // i ∈ S.1} :=
    fun i =>
      (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n)
        (by omega) i).symm.trans
        (_root_.Slice.noIn_presentIn_equiv (n := 2 * n) (r := n)
          (by omega) i)
  let eOut : (i : Fin (2 * n)) →
      Slice (2 * n - 1) n ≃
        {S : Slice (2 * n) n // i ∉ S.1} :=
    fun i =>
      (_root_.Slice.FiberAvoid_equiv_Slice (n := 2 * n) (r := n + 1)
        (by omega) i).symm
  have htransport (i : Fin (2 * n)) :
      Probability.avg (fun b : Bool =>
        matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
          (if i ∈ S.1 then true else false) = b} => f q.1 ^ 2)) =
        (1 / 2 : ℝ) * matchingFiniteEntropy
            (fun T : Slice (2 * n - 1) (n - 1) =>
              f ((eIn i T).1) ^ 2) +
          (1 / 2 : ℝ) * matchingFiniteEntropy
            (fun T : Slice (2 * n - 1) n =>
              f ((eOut i T).1) ^ 2) := by
    simpa [eIn, eOut] using
      (matchingBalancedSlice_coordinateFiberEntropy_eq_lower hn i f)
  have hcoord := matchingBalancedSlice_entropy_le_coordinate_average_crossFiber hn f
  change matchingSliceEntropy (fun S => f S ^ 2) ≤
      (1 / ((2 * n : ℕ) : ℝ)) *
        ∑ i : Fin (2 * n),
          ((1 / 2 : ℝ) * matchingFiniteEntropy
              (fun T : Slice (2 * n - 1) (n - 1) =>
                f ((eIn i T).1) ^ 2) +
            (1 / 2 : ℝ) * matchingFiniteEntropy
              (fun T : Slice (2 * n - 1) n =>
                f ((eOut i T).1) ^ 2)) +
      (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
        matchingAllTranspositionDirichlet f
  calc
    matchingSliceEntropy (fun S => f S ^ 2) ≤
        (1 / ((2 * n : ℕ) : ℝ)) *
            ∑ i : Fin (2 * n), Probability.avg (fun b : Bool =>
              matchingFiniteEntropy (fun q : {S : Slice (2 * n) n //
                (if i ∈ S.1 then true else false) = b} =>
                f q.1 ^ 2)) +
          (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
            matchingAllTranspositionDirichlet f := hcoord
    _ = (1 / ((2 * n : ℕ) : ℝ)) *
          ∑ i : Fin (2 * n),
            ((1 / 2 : ℝ) * matchingFiniteEntropy
                (fun T : Slice (2 * n - 1) (n - 1) =>
                  f ((eIn i T).1) ^ 2) +
              (1 / 2 : ℝ) * matchingFiniteEntropy
                (fun T : Slice (2 * n - 1) n =>
                  f ((eOut i T).1) ^ 2)) +
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f := by
      apply congrArg (fun x : ℝ => x +
        (2 * (((2 * n - 1 : ℕ) : ℝ)) / ((2 * n : ℕ) : ℝ)) *
          matchingAllTranspositionDirichlet f)
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact htransport i

lemma matchingSlice_compl_swapSlice
    {N r : ℕ} (S : Slice N r) (a b : Fin N) :
    (_root_.Slice.YoungBasis.swapSlice (n := N) (r := r) a b S).compl =
      _root_.Slice.YoungBasis.swapSlice (n := N) (r := N - r) b a S.compl := by
  ext x
  simp only [_root_.Slice.compl, _root_.Slice.YoungBasis.swapSlice_val,
    Finset.mem_compl]
  rw [_root_.Slice.YoungBasis.mem_swapFinset_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    simp [Equiv.swap_apply_def, hxa, hxb]

theorem matchingFiniteEntropy_compl_sq
    {N r : ℕ} (hr : r ≤ N) (h : Slice N r → ℝ) :
    matchingFiniteEntropy
        (fun T : Slice N (N - r) =>
          (_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2) =
      matchingFiniteEntropy (fun S : Slice N r => h S ^ 2) := by
  let e := _root_.Slice.complEquiv (n := N) (m := r) hr
  have hsq :
      Probability.avg (fun T : Slice N (N - r) =>
          (_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2) =
        Probability.avg (fun S : Slice N r => h S ^ 2) := by
    have htransport := Probability.avg_equiv e
      (fun T : Slice N (N - r) =>
        (_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2)
    calc
      _ = Probability.avg (fun S : Slice N r =>
          (_root_.Slice.complFun (n := N) (hmn := hr) h (e S)) ^ 2) :=
        htransport.symm
      _ = _ := by
        apply Probability.avg_eq_of_const
        intro S
        dsimp [e, _root_.Slice.complFun, _root_.Slice.complEquiv]
        rw [_root_.Slice.complInv_compl]
  have hlog :
      Probability.avg (fun T : Slice N (N - r) =>
          (_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2 *
            Real.log ((_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2)) =
        Probability.avg (fun S : Slice N r =>
          h S ^ 2 * Real.log (h S ^ 2)) := by
    have htransport := Probability.avg_equiv e
      (fun T : Slice N (N - r) =>
        (_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2 *
          Real.log ((_root_.Slice.complFun (n := N) (hmn := hr) h T) ^ 2))
    calc
      _ = Probability.avg (fun S : Slice N r =>
          (_root_.Slice.complFun (n := N) (hmn := hr) h (e S)) ^ 2 *
            Real.log ((_root_.Slice.complFun (n := N) (hmn := hr) h (e S)) ^ 2)) :=
        htransport.symm
      _ = _ := by
        apply Probability.avg_eq_of_const
        intro S
        dsimp [e, _root_.Slice.complFun, _root_.Slice.complEquiv]
        rw [_root_.Slice.complInv_compl]
  unfold matchingFiniteEntropy
  rw [hlog, hsq]

theorem matchingAllTranspositionDirichlet_compl_eq
    {N r : ℕ} (hN : 2 ≤ N) (hr : r ≤ N) (h : Slice N r → ℝ) :
    matchingAllTranspositionDirichlet
        (_root_.Slice.complFun (n := N) (hmn := hr) h) =
      matchingAllTranspositionDirichlet h := by
  classical
  let e := _root_.Slice.complEquiv (n := N) (m := r) hr
  let g := _root_.Slice.complFun (n := N) (hmn := hr) h
  have hcomp (a b : Fin N) (S : Slice N r) :
      _root_.Slice.complInv hr
          (_root_.Slice.YoungBasis.swapSlice (n := N) (r := N - r) a b
            (_root_.Slice.compl S)) =
        _root_.Slice.YoungBasis.swapSlice (n := N) (r := r) b a S := by
    rw [← matchingSlice_compl_swapSlice (S := S) (a := b) (b := a)]
    exact _root_.Slice.complInv_compl hr _
  have havg (a b : Fin N) :
      Probability.avg (fun T : Slice N (N - r) =>
          (g T - g (_root_.Slice.YoungBasis.swapSlice
            (n := N) (r := N - r) a b T)) ^ 2) =
        Probability.avg (fun S : Slice N r =>
          (h S - h (_root_.Slice.YoungBasis.swapSlice
            (n := N) (r := r) b a S)) ^ 2) := by
    have htransport := Probability.avg_equiv e
      (fun T : Slice N (N - r) =>
        (g T - g (_root_.Slice.YoungBasis.swapSlice
          (n := N) (r := N - r) a b T)) ^ 2)
    calc
      _ = Probability.avg (fun S : Slice N r =>
          (g (e S) - g (_root_.Slice.YoungBasis.swapSlice
            (n := N) (r := N - r) a b (e S))) ^ 2) :=
        htransport.symm
      _ = _ := by
        apply Probability.avg_eq_of_const
        intro S
        dsimp [g, e, _root_.Slice.complFun, _root_.Slice.complEquiv]
        rw [_root_.Slice.complInv_compl, hcomp]
  rw [matchingAllTranspositionDirichlet_eq_orderedSwapSq hN g,
    matchingAllTranspositionDirichlet_eq_orderedSwapSq hN h]
  have hsum :
      (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun T : Slice N (N - r) =>
            (g T - g (_root_.Slice.YoungBasis.swapSlice
              (n := N) (r := N - r) a b T)) ^ 2)) =
        ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
            (h S - h (_root_.Slice.YoungBasis.swapSlice
              (n := N) (r := r) a b S)) ^ 2) := by
    calc
      _ = ∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice N r =>
            (h S - h (_root_.Slice.YoungBasis.swapSlice
              (n := N) (r := r) b a S)) ^ 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ↓reduceIte]
          rw [havg a b]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        by_cases hab : a = b <;> simp [hab, eq_comm]
  rw [hsum]

/-- Half the average squared crossing difference at `i` is at most `4 (2n - 1)` times the
all-transposition Dirichlet form. The row inclusion gives a loose constant. -/

theorem matchingBalancedSlice_crossFiber_avg_diff_sq_le_dirichlet
    {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n))
    (f : Slice (2 * n) n → ℝ) :
    let pType := {S : Slice (2 * n) n // i ∈ S.1}
    let sigmaType := Σ S : pType, {j : Fin (2 * n) // j ∉ S.1.1}
    let H := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
      (f z.1.1 -
        f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2)
    H ≤ 4 * (((2 * n - 1 : ℕ) : ℝ)) *
      matchingAllTranspositionDirichlet f := by
  classical
  let pType := {S : Slice (2 * n) n // i ∈ S.1}
  let sigmaType := Σ S : pType, {j : Fin (2 * n) // j ∉ S.1.1}
  let H := (1 / 2 : ℝ) * Probability.avg (fun z : sigmaType =>
    (f z.1.1 -
      f (swapSlice (n := 2 * n) (r := n) i z.2.1 z.1.1)) ^ 2)
  let g : Fin (2 * n) → Fin (2 * n) → Slice (2 * n) n → ℝ :=
    fun a b S =>
      (f S - f (swapSlice (n := 2 * n) (r := n) a b S)) ^ 2
  let R := ∑ S : pType, ∑ b : Fin (2 * n),
    if b ∉ S.1.1 then g i b S.1 else 0
  let totalRaw := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    if a = b then 0 else ∑ S : Slice (2 * n) n, g a b S
  let E := ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    if a = b then 0 else
      (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n => g a b S)
  have hnorm :
      H = R / ((n : ℝ) * 2 * (Fintype.card pType : ℝ)) := by
    simpa [H, sigmaType, pType, R, g] using
      (matchingBalancedSlice_crossFiber_avg_diff_sq_eq_row hn i f)
  have hrow : R ≤ totalRaw := by
    simpa [R, totalRaw, g] using
      (matchingBalancedSlice_crossFiber_row_le_orderedSquareSum i f)
  have hEraw : E = totalRaw /
        ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
    simpa [E, g] using
      (matchingBalancedSlice_orderedSwapSq_avg_eq_raw hn f)
  have hD :
      matchingAllTranspositionDirichlet f =
        (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) * E := by
    simpa [E, g] using
      (matchingAllTranspositionDirichlet_eq_orderedSwapSq_balanced hn f)
  have hPcard : Fintype.card pType =
      Fintype.card {S : Slice (2 * n) n //
        (if i ∈ S.1 then true else false) = true} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  have hQcard : Fintype.card {S : Slice (2 * n) n // i ∉ S.1} =
      Fintype.card {S : Slice (2 * n) n //
        (if i ∈ S.1 then true else false) = false} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro S
    by_cases hS : i ∈ S.1 <;> simp [hS]
  rcases matchingBalancedSlice_coordinateFiber_card hn i with
    ⟨d, hd, hreg⟩
  have hPcard' : Fintype.card pType = d :=
    hPcard.trans (hreg true)
  have hQcard' : Fintype.card {S : Slice (2 * n) n // i ∉ S.1} = d :=
    hQcard.trans (hreg false)
  have hpart :
      Fintype.card (Slice (2 * n) n) =
        Fintype.card pType +
          Fintype.card {S : Slice (2 * n) n // i ∉ S.1} := by
    have hp := Fintype.card_subtype (p := fun S : Slice (2 * n) n => i ∈ S.1)
    have hq := Fintype.card_subtype (p := fun S : Slice (2 * n) n => i ∉ S.1)
    rw [hp, hq]
    have h :=
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Slice (2 * n) n)))
        (p := fun S : Slice (2 * n) n => i ∈ S.1)
    simpa using h.symm
  have hfull : Fintype.card (Slice (2 * n) n) = 2 * Fintype.card pType := by
    rw [hPcard', hQcard'] at hpart
    omega
  have hLpos : 0 < Fintype.card (Slice (2 * n) n) :=
    _root_.Slice.card_slice_pos (by omega)
  have hLne : (Fintype.card (Slice (2 * n) n) : ℝ) ≠ 0 := by
    positivity
  have hden : ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (by omega) (by omega))
  have hNmreal : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < 2 * n - 1))
  have hnreal : (n : ℝ) ≠ 0 := by positivity
  have hpne : (Fintype.card pType : ℝ) ≠ 0 := by
    rw [hPcard']
    exact_mod_cast (Nat.ne_of_gt hd)
  have hrawE : totalRaw =
        ((2 : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) * E := by
    rw [hEraw]
    field_simp [hLne]
  have hEdir :
      E = (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)) *
        matchingAllTranspositionDirichlet f := by
    rw [hD]
    field_simp [hNmreal]
  have hdenrow :
      (n : ℝ) * 2 * (Fintype.card pType : ℝ) =
        (n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ) := by
    rw [hfull, Nat.cast_mul]
    ring
  calc
    H = R / ((n : ℝ) * 2 * (Fintype.card pType : ℝ)) := hnorm
    _ = R / ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
      rw [hdenrow]
    _ ≤ totalRaw / ((n : ℝ) * (Fintype.card (Slice (2 * n) n) : ℝ)) := by
      apply div_le_div_of_nonneg_right hrow
      positivity
    _ = 4 * (((2 * n - 1 : ℕ) : ℝ)) *
        matchingAllTranspositionDirichlet f := by
      rw [hrawE, hEdir]
      rw [hfull]
      field_simp [hnreal, hden, hpne]
      norm_num [Nat.cast_mul]
      ring

/-- The scalar inequality
`(n - 2) (2 / log 2) log(4 (1 + 1/(n (n - 2)))) + 4 (n - 1)/n ≤ 4 (n - 1)` for `n ≥ 4`, used in the
balanced case of the final coefficient comparison. -/

theorem matchingSlice_logSobolev_balanced_scalarCoeff_le
    {n : ℝ} (hn : 4 ≤ n) :
    (n - 2) * (2 / Real.log 2) *
        Real.log (4 * (1 + 1 / (n * (n - 2)))) +
      4 * (n - 1) / n ≤ 4 * (n - 1) := by
  have hlog2lower : 2 * ((2 : ℝ) - 1) / ((2 : ℝ) + 1) < Real.log 2 :=
    matchingLogRatio_lower_bound (by norm_num)
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKpos : 0 < 2 / Real.log 2 := by positivity
  have hK : 2 / Real.log 2 ≤ 4 := by
    apply (div_le_iff₀ hlog2pos).2
    nlinarith
  have hnpos : 0 < n := by linarith
  have hnminuspos : 0 < n - 2 := by linarith
  have hdenpos : 0 < n * (n - 2) := mul_pos hnpos hnminuspos
  let x : ℝ := 1 / (n * (n - 2))
  have hxnonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hlogx : Real.log (1 + x) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
    linarith
  have hlogprod :
      Real.log (4 * (1 + x)) =
        2 * Real.log 2 + Real.log (1 + x) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
  have hident : (n - 2) * x = 1 / n := by
    dsimp [x]
    field_simp [ne_of_gt hnpos, ne_of_gt hnminuspos]
  have hterm :
      (n - 2) * (2 / Real.log 2) * Real.log (1 + x) ≤ 4 / n := by
    have hmul1 := mul_le_mul_of_nonneg_left hlogx (le_of_lt hKpos)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (le_of_lt hnminuspos)
    calc
      (n - 2) * (2 / Real.log 2) * Real.log (1 + x) =
          (2 / Real.log 2) * ((n - 2) * Real.log (1 + x)) := by ring
      _ ≤ (2 / Real.log 2) * ((n - 2) * x) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul2
      _ = (2 / Real.log 2) / n := by
        rw [hident]
        ring
      _ ≤ 4 / n := by
        exact div_le_div_of_nonneg_right hK (le_of_lt hnpos)
  rw [show 1 / (n * (n - 2)) = x by rfl, hlogprod]
  have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
  calc
    (n - 2) * (2 / Real.log 2) *
          (2 * Real.log 2 + Real.log (1 + x)) +
        4 * (n - 1) / n =
        4 * (n - 2) +
          (n - 2) * (2 / Real.log 2) * Real.log (1 + x) +
          4 * (n - 1) / n := by
            field_simp [hlog2ne, ne_of_gt hnpos]
            ring
    _ ≤ 4 * (n - 2) + 4 / n + 4 * (n - 1) / n := by linarith
    _ = 4 * (n - 1) := by
      field_simp [ne_of_gt hnpos]
      ring

/-- `log x ≤ (x - x⁻¹) / 2` for `x ≥ 1`, used in the unbalanced case. -/

theorem matchingSlice_logSobolev_log_ratio_upper {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 := by
  let G : ℝ → ℝ := fun z => (z - z⁻¹) / 2 - Real.log z
  have hcont : ContinuousOn G (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have hinv : ContinuousAt (fun z : ℝ => z⁻¹) t :=
      ContinuousAt.inv₀ continuousAt_id htne
    have hlog : ContinuousAt (fun z : ℝ => Real.log z) t :=
      Real.continuousAt_log htne
    have hsub : ContinuousAt (fun z : ℝ => z - z⁻¹) t :=
      continuousAt_id.sub hinv
    have hscaled : ContinuousAt (fun z : ℝ => (z - z⁻¹) / 2) t := by
      have h := hsub.const_mul (1 / 2 : ℝ)
      have hfun :
          (fun z : ℝ => (1 / 2 : ℝ) * (z - z⁻¹)) =
            (fun z : ℝ => (z - z⁻¹) / 2) := by
        funext z
        simp [div_eq_mul_inv, mul_comm]
      rw [hfun] at h
      exact h
    have hfun :
        ((fun z : ℝ => (z - z⁻¹) / 2) -
          (fun z : ℝ => Real.log z)) = G := by
      funext z
      rfl
    rw [← hfun]
    exact (hscaled.sub hlog).continuousWithinAt
  have hderiv :
      ∀ t ∈ Set.Ioo (1 : ℝ) x,
        HasDerivWithinAt G
          (((t - 1) ^ 2) / (2 * t ^ 2))
          (Set.Ioo (1 : ℝ) x) t := by
    intro t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    have hsub : HasDerivAt (fun z : ℝ => z - z⁻¹)
        (1 - (-(t ^ 2)⁻¹)) t := by
      have h := (hasDerivAt_id t).sub (hasDerivAt_inv htne)
      have hfun : id - (fun z : ℝ => z⁻¹) =
          (fun z : ℝ => z - z⁻¹) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hscaled : HasDerivAt (fun z : ℝ => (z - z⁻¹) / 2)
        ((1 / 2) * (1 - (-(t ^ 2)⁻¹))) t := by
      have h := hsub.const_mul (1 / 2 : ℝ)
      have hfun :
          (fun z : ℝ => (1 / 2 : ℝ) * (z - z⁻¹)) =
            (fun z : ℝ => (z - z⁻¹) / 2) := by
        funext z
        simp [div_eq_mul_inv, mul_comm]
      rw [hfun] at h
      exact h
    have hlog : HasDerivAt (fun z : ℝ => Real.log z) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log htne
    have h := hscaled.sub hlog
    have hderiv' :
        (1 / 2) * (1 - (-(t ^ 2)⁻¹)) - 1 / t =
          ((t - 1) ^ 2) / (2 * t ^ 2) := by
      field_simp [htne]; ring
    have h' := h.congr_deriv hderiv'
    have hfun :
        ((fun z : ℝ => (z - z⁻¹) / 2) -
          (fun z : ℝ => Real.log z)) = G := by
      funext z
      rfl
    rw [hfun] at h'
    exact h'.hasDerivWithinAt
  have hmono : MonotoneOn G (Set.Icc (1 : ℝ) x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc (𝕜 := ℝ) (1 : ℝ) x)
    · exact hcont
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      simpa [interior_Icc] using (hderiv t hmem)
    · intro t ht
      have hmem : t ∈ Set.Ioo (1 : ℝ) x := by
        simpa [interior_Icc] using ht
      have htpos : 0 < t := lt_trans zero_lt_one hmem.1
      exact div_nonneg (sq_nonneg (t - 1)) (by positivity)
  have hGx : G 1 ≤ G x := by
    exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  have hG1 : G 1 = 0 := by
    dsimp [G]
    norm_num
  have hG : 0 ≤ G x := by
    rw [hG1] at hGx
    exact hGx
  dsimp [G] at hG
  linarith

/-- `t log t - (t - 1) log (t - 1) ≤ log t + 1 - 1/(2t)` for `t ≥ 1`, the bound on the child
logarithm terms in the unbalanced case. -/

theorem matchingSlice_logSobolev_childLogTerm_le {t : ℝ} (ht : 1 ≤ t) :
    t * Real.log t - (t - 1) * Real.log (t - 1) ≤
      Real.log t + 1 - 1 / (2 * t) := by
  by_cases ht1 : t = 1
  · subst t
    norm_num
  have htgt : 1 < t := lt_of_le_of_ne ht (Ne.symm ht1)
  have htpos : 0 < t := lt_trans zero_lt_one htgt
  have htne : t ≠ 0 := ne_of_gt htpos
  have htminuspos : 0 < t - 1 := sub_pos.mpr htgt
  have htminusne : t - 1 ≠ 0 := ne_of_gt htminuspos
  let y : ℝ := t / (t - 1)
  have hygt : 1 < y := by
    dsimp [y]
    apply (lt_div_iff₀ htminuspos).2
    linarith
  have hlogupper := matchingSlice_logSobolev_log_ratio_upper
    (show 1 ≤ y from le_of_lt hygt)
  have hlogratio :
      Real.log y = Real.log t - Real.log (t - 1) := by
    dsimp [y]
    rw [Real.log_div htne htminusne]
  have hFid :
      t * Real.log t - (t - 1) * Real.log (t - 1) =
        Real.log t + (t - 1) * Real.log y := by
    rw [hlogratio]
    ring
  have hratioid :
      (t - 1) * ((y - y⁻¹) / 2) = 1 - 1 / (2 * t) := by
    dsimp [y]
    field_simp [htne, htminusne]; ring
  have hbound :
      (t - 1) * Real.log y ≤ 1 - 1 / (2 * t) := by
    calc
      (t - 1) * Real.log y ≤ (t - 1) * ((y - y⁻¹) / 2) := by
        exact mul_le_mul_of_nonneg_left hlogupper (le_of_lt htminuspos)
      _ = 1 - 1 / (2 * t) := hratioid
  calc
    t * Real.log t - (t - 1) * Real.log (t - 1) =
        Real.log t + (t - 1) * Real.log y := hFid
    _ ≤ Real.log t + (1 - 1 / (2 * t)) := by linarith
    _ = Real.log t + 1 - 1 / (2 * t) := by ring

/-- `((t + 1)/(t - 1)) · log 2 · log t ≤ log ((t + 1)² / t)` for `t > 1`, the logarithmic-mean bound
of the unbalanced scalar comparison, with `t = a / b`. It keeps the logarithmic mean instead of
replacing it by a pointwise coefficient. -/

theorem matchingSlice_logSobolev_logMean_product_le {t : ℝ} (ht : 1 < t) :
    ((t + 1) / (t - 1)) * Real.log 2 * Real.log t ≤
      Real.log ((t + 1) ^ 2 / t) := by
  let H : ℝ → ℝ := fun z =>
    (z - 1) * (1 + Real.log ((z + 1) / 2)) - z * Real.log z
  have hcont : ContinuousOn H (Set.Icc (1 : ℝ) t) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hxargpos : 0 < (x + 1) / 2 := by positivity
    have hxargne : (x + 1) / 2 ≠ 0 := ne_of_gt hxargpos
    have harg : ContinuousAt (fun z : ℝ => (z + 1) / 2) x := by
      fun_prop
    have hlogarg :
        ContinuousAt (fun z : ℝ => Real.log ((z + 1) / 2)) x := by
      change ContinuousAt (Real.log ∘ (fun z : ℝ => (z + 1) / 2)) x
      exact ContinuousAt.comp (f := fun z : ℝ => (z + 1) / 2)
        (Real.continuousAt_log hxargne) harg
    have hlogx : ContinuousAt (fun z : ℝ => Real.log z) x :=
      Real.continuousAt_log hxne
    have hprod :
        ContinuousAt
          ((fun z : ℝ => z - 1) *
            (fun z : ℝ => 1 + Real.log ((z + 1) / 2))) x := by
      exact (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.add hlogarg)
    have hmul : ContinuousAt (fun z : ℝ => z * Real.log z) x := by
      exact continuousAt_id.mul hlogx
    have hfun :
        ((fun z : ℝ => z - 1) *
            (fun z : ℝ => 1 + Real.log ((z + 1) / 2)) -
          (fun z : ℝ => z * Real.log z)) = H := by
      funext z
      rfl
    rw [← hfun]
    exact (hprod.sub hmul).continuousWithinAt
  have hderiv :
      ∀ x ∈ Set.Ioo (1 : ℝ) t,
        HasDerivWithinAt H
          (Real.log ((x + 1) / (2 * x)) + (x - 1) / (x + 1))
          (Set.Ioo (1 : ℝ) t) x := by
    intro x hx
    have hxpos : 0 < x := lt_trans zero_lt_one hx.1
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hxpluspos : 0 < x + 1 := by nlinarith
    have hxplusne : x + 1 ≠ 0 := ne_of_gt hxpluspos
    have hxargpos : 0 < (x + 1) / 2 := by positivity
    have hxargne : (x + 1) / 2 ≠ 0 := ne_of_gt hxargpos
    have hlin : HasDerivAt (fun z : ℝ => z - 1) 1 x := by
      have h := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
      have hfun : id - (fun _ : ℝ => 1) = (fun z : ℝ => z - 1) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have harg : HasDerivAt (fun z : ℝ => (z + 1) / 2) (1 / 2) x := by
      have h := ((hasDerivAt_id x).add (hasDerivAt_const x 1)).const_mul (1 / 2)
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hlogarg0 :=
      (Real.hasDerivAt_log hxargne).comp x harg
    have hlogarg :
        HasDerivAt (fun z : ℝ => Real.log ((z + 1) / 2))
          ((1 / 2) / ((x + 1) / 2)) x := by
      change HasDerivAt (Real.log ∘ (fun z : ℝ => (z + 1) / 2))
        ((1 / 2) / ((x + 1) / 2)) x
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hlogarg0
    have hlogx : HasDerivAt (fun z : ℝ => Real.log z) (1 / x) x := by
      simpa [one_div] using (Real.hasDerivAt_log hxne)
    have hsum :
        HasDerivAt (fun z : ℝ => 1 + Real.log ((z + 1) / 2))
          ((1 / 2) / ((x + 1) / 2)) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).add hlogarg
      have hfun :
          (fun _ : ℝ => (1 : ℝ)) + (fun z : ℝ => Real.log ((z + 1) / 2)) =
            (fun z : ℝ => 1 + Real.log ((z + 1) / 2)) := by
        funext z
        rfl
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    have hprod :
        HasDerivAt
          ((fun z : ℝ => z - 1) *
            (fun z : ℝ => 1 + Real.log ((z + 1) / 2)))
          (1 * (1 + Real.log ((x + 1) / 2)) +
            (x - 1) * ((1 / 2) / ((x + 1) / 2))) x :=
      hlin.mul hsum
    have hmul :
        HasDerivAt (fun z : ℝ => z * Real.log z)
          (Real.log x + 1) x := by
      exact Real.hasDerivAt_mul_log hxne
    have h := hprod.sub hmul
    have hlogratio :
        Real.log ((x + 1) / 2) - Real.log x =
          Real.log ((x + 1) / (2 * x)) := by
      calc
        Real.log ((x + 1) / 2) - Real.log x =
            (Real.log (x + 1) - Real.log 2) - Real.log x := by
              rw [Real.log_div hxplusne (by norm_num : (2 : ℝ) ≠ 0)]
        _ = Real.log ((x + 1) / (2 * x)) := by
          rw [Real.log_div hxplusne
              (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hxne),
            Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hxne]
          ring
    have hderiv' :
        (1 * (1 + Real.log ((x + 1) / 2)) +
            (x - 1) * ((1 / 2) / ((x + 1) / 2))) -
          (Real.log x + 1) =
          Real.log ((x + 1) / (2 * x)) + (x - 1) / (x + 1) := by
      rw [← hlogratio]
      field_simp [hxne, hxplusne, hxargne]; ring
    have h' := h.congr_deriv hderiv'
    have hfun :
        ((fun z : ℝ => z - 1) *
            (fun z : ℝ => 1 + Real.log ((z + 1) / 2)) -
          (fun z : ℝ => z * Real.log z)) = H := by
      funext z
      rfl
    rw [hfun] at h'
    exact h'.hasDerivWithinAt
  have hmono : MonotoneOn H (Set.Icc (1 : ℝ) t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc (𝕜 := ℝ) (1 : ℝ) t)
    · exact hcont
    · intro x hx
      have hmem : x ∈ Set.Ioo (1 : ℝ) t := by
        simpa [interior_Icc] using hx
      simpa [interior_Icc] using (hderiv x hmem)
    · intro x hx
      have hmem : x ∈ Set.Ioo (1 : ℝ) t := by
        simpa [interior_Icc] using hx
      have hxgt : 1 < x := hmem.1
      have hxpos : 0 < x := lt_trans zero_lt_one hxgt
      have hxpluspos : 0 < x + 1 := by nlinarith
      have harg : 0 < 2 * x / (x + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hrewrite :
          2 * x / (x + 1) - 1 = (x - 1) / (x + 1) := by
        have hden : x + 1 ≠ 0 := ne_of_gt hxpluspos
        field_simp [hden]; ring
      have hlogratio :
          Real.log (2 * x / (x + 1)) =
            -Real.log ((x + 1) / (2 * x)) := by
        have hrecip :
            (2 * x / (x + 1))⁻¹ = (x + 1) / (2 * x) := by
          have hxne' : 2 * x ≠ 0 := by positivity
          have hden : x + 1 ≠ 0 := by positivity
          field_simp [hxne', hden]
        rw [← hrecip]
        have h := Real.log_inv (2 * x / (x + 1))
        linarith
      rw [hlogratio] at hlog
      rw [hrewrite] at hlog
      linarith
  have hHt : H 1 ≤ H t := by
    exact hmono ⟨le_rfl, le_of_lt ht⟩ ⟨le_of_lt ht, le_rfl⟩ (le_of_lt ht)
  have hH1 : H 1 = 0 := by
    dsimp [H]
    norm_num
  have hH : 0 ≤ H t := by
    rw [hH1] at hHt
    exact hHt
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have htminuspos : 0 < t - 1 := sub_pos.mpr ht
  have htminusne : t - 1 ≠ 0 := ne_of_gt htminuspos
  have htpluspos : 0 < t + 1 := by nlinarith
  have htplusne : t + 1 ≠ 0 := ne_of_gt htpluspos
  have hlogplus :
      Real.log (t + 1) =
        Real.log ((t + 1) / 2) + Real.log 2 := by
    calc
      Real.log (t + 1) =
          Real.log (((t + 1) / 2) * 2) := by
            congr 1
            field_simp
      _ = Real.log ((t + 1) / 2) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by norm_num)]
  have hlogprod :
      Real.log ((t + 1) ^ 2 / t) =
        2 * Real.log (t + 1) - Real.log t := by
    rw [show (t + 1) ^ 2 = (t + 1) * (t + 1) by ring,
      Real.log_div (mul_ne_zero htplusne htplusne) htne,
      Real.log_mul htplusne htplusne]
    ring
  have hidentity :
      Real.log ((t + 1) ^ 2 / t) -
          ((t + 1) / (t - 1)) * Real.log t -
          (2 * Real.log 2 - 2) =
        2 * H t / (t - 1) := by
    rw [hlogprod, hlogplus]
    dsimp [H]
    field_simp [htminusne]; ring
  have hA :
      0 ≤ Real.log ((t + 1) ^ 2 / t) -
          ((t + 1) / (t - 1)) * Real.log t -
          (2 * Real.log 2 - 2) := by
    rw [hidentity]
    exact div_nonneg (mul_nonneg (by norm_num) hH) (le_of_lt htminuspos)
  have hmean := matchingLogRatio_lower_bound ht
  have hmean' : 2 * (t - 1) / (t + 1) ≤ Real.log t := hmean.le
  have hmean_mult :
      2 ≤ (Real.log t) * ((t + 1) / (t - 1)) := by
    calc
      2 = (2 * (t - 1) / (t + 1)) * ((t + 1) / (t - 1)) := by
        field_simp [htminusne, htplusne]
      _ ≤ (Real.log t) * ((t + 1) / (t - 1)) := by
        exact mul_le_mul_of_nonneg_right hmean'
          (le_of_lt (div_pos htpluspos htminuspos))
  have hR :
      2 ≤ ((t + 1) / (t - 1)) * Real.log t := by
    nlinarith [hmean_mult]
  have hlog2le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hdecomp :
      Real.log ((t + 1) ^ 2 / t) -
          Real.log 2 * (((t + 1) / (t - 1)) * Real.log t) =
        (Real.log ((t + 1) ^ 2 / t) -
            ((t + 1) / (t - 1)) * Real.log t -
            (2 * Real.log 2 - 2)) +
          (1 - Real.log 2) *
            (((t + 1) / (t - 1)) * Real.log t - 2) := by
    ring
  have hB :
      0 ≤ (1 - Real.log 2) *
        (((t + 1) / (t - 1)) * Real.log t - 2) :=
    mul_nonneg (sub_nonneg.mpr hlog2le) (sub_nonneg.mpr hR)
  have hfinal :
      0 ≤ Real.log ((t + 1) ^ 2 / t) -
          Real.log 2 * (((t + 1) / (t - 1)) * Real.log t) := by
    rw [hdecomp]
    linarith
  calc
    ((t + 1) / (t - 1)) * Real.log 2 * Real.log t =
        Real.log 2 * (((t + 1) / (t - 1)) * Real.log t) := by ring
    _ ≤ Real.log ((t + 1) ^ 2 / t) := by linarith

/-- Away from the balanced slice (`r ≠ N - r`) the outer coefficient has the closed form
`2 (N - 1) log (r / (N - r)) / (r - (N - r))`. -/

theorem matchingSlice_logSobolev_outerCoeff_unbalanced_eq
    {N r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hneq : r ≠ N - r) :
    2 * matchingBernoulliLogSobolevCoeff
        ((r : ℝ) / (N : ℝ)) (((N - r : ℕ) : ℝ) / (N : ℝ)) *
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
          ((r : ℝ) * ((N - r : ℕ) : ℝ)) =
      2 * ((N - 1 : ℕ) : ℝ) *
        Real.log ((r : ℝ) / ((N - r : ℕ) : ℝ)) /
          ((r : ℝ) - ((N - r : ℕ) : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by
    exact_mod_cast (show r ≠ 0 by omega)
  have hNr : 0 < N - r := by omega
  have hNr0 : ((N - r : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N - r ≠ 0 by omega)
  have hdiff : (r : ℝ) - ((N - r : ℕ) : ℝ) ≠ 0 := by
    intro hz
    apply hneq
    have hcast : (r : ℝ) = ((N - r : ℕ) : ℝ) := sub_eq_zero.mp hz
    exact_mod_cast hcast
  have hpq : (r : ℝ) / (N : ℝ) ≠
      ((N - r : ℕ) : ℝ) / (N : ℝ) := by
    intro h
    apply hdiff
    field_simp [hN0] at h
    linarith
  simp only [matchingBernoulliLogSobolevCoeff, hpq, ↓reduceIte]
  have hlog :
      Real.log ((r : ℝ) / (N : ℝ)) -
          Real.log (((N - r : ℕ) : ℝ) / (N : ℝ)) =
        Real.log ((r : ℝ) / ((N - r : ℕ) : ℝ)) := by
    rw [Real.log_div hr0 hN0, Real.log_div hNr0 hN0,
      Real.log_div hr0 hNr0]
    ring
  rw [hlog]
  field_simp [hN0, hr0, hNr0, hdiff]

/-- On the balanced slice (`r = N - r`) the outer coefficient equals `4 (N - 1) / N`, the
limit value, so the scalar comparison does not divide by `r - (N - r) = 0`. -/

theorem matchingSlice_logSobolev_outerCoeff_balanced_eq
    {N r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (heq : r = N - r) :
    2 * matchingBernoulliLogSobolevCoeff
        ((r : ℝ) / (N : ℝ)) (((N - r : ℕ) : ℝ) / (N : ℝ)) *
        ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
          ((r : ℝ) * ((N - r : ℕ) : ℝ)) =
      4 * ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by
    exact_mod_cast (show r ≠ 0 by omega)
  have hNr_eq : N - r = r := heq.symm
  have hN_eq : N = 2 * r := by omega
  have hNreal : (N : ℝ) = 2 * (r : ℝ) := by
    exact_mod_cast hN_eq
  have hNrreal : ((N - r : ℕ) : ℝ) = (r : ℝ) := by
    exact_mod_cast hNr_eq
  rw [hNrreal]
  simp only [matchingBernoulliLogSobolevCoeff]
  have hp : (r : ℝ) / (N : ℝ) = 1 / 2 := by
    rw [hNreal]
    field_simp [hr0]
  rw [hp]
  norm_num
  field_simp [hN0, hr0]
  rw [hNreal]
  ring

/-- The final coefficient comparison in the balanced case `r = N - r`. -/

theorem matchingSlice_logSobolev_finalCoeff_balanced_le
    {N r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (heq : r = N - r) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    ((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut +
        2 * matchingBernoulliLogSobolevCoeff p q *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)) ≤
      cParent * ((N - 1 : ℕ) : ℝ) := by
  dsimp
  by_cases hr1 : r = 1
  · subst r
    have hN2 : N = 2 := by omega
    subst N
    have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    simp [matchingBernoulliLogSobolevCoeff]
    field_simp [hlog2ne]
    norm_num
  · have hr2 : 2 ≤ r := by omega
    have hNr_eq : N - r = r := heq.symm
    have hN_eq : N = 2 * r := by omega
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hNreal : (N : ℝ) = 2 * (r : ℝ) := by
      exact_mod_cast hN_eq
    have hNrreal : ((N - r : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast hNr_eq
    have hNr1_eq : N - r - 1 = r - 1 := by omega
    have hNr1real : ((N - r - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast hNr1_eq
    have hRm1real : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hNm1real : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hrminuspos : 0 < (r : ℝ) - 1 := by
      rw [← hRm1real]
      exact_mod_cast (show 0 < r - 1 by omega)
    have hrminus0 : (r : ℝ) - 1 ≠ 0 := ne_of_gt hrminuspos
    have hParentArg :
        ((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)) = 4 := by
      rw [hNrreal, hNreal]
      field_simp [hr0]
      ring
    have hChildArg :
        (((N - 1 : ℕ) : ℝ) ^ 2) /
            (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)) =
          4 * (1 + 1 / ((N : ℝ) * (N - 2))) := by
      rw [hNrreal, hNm1real, hNreal, hRm1real]
      field_simp [hr0, hrminus0]
      ring
    have hChildOutArg :
        (((N - 1 : ℕ) : ℝ) ^ 2) /
            ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)) =
          4 * (1 + 1 / ((N : ℝ) * (N - 2))) := by
      rw [hNr1real, hNm1real, hNreal, hRm1real]
      field_simp [hr0, hrminus0]
      ring
    have houter :=
      matchingSlice_logSobolev_outerCoeff_balanced_eq hN hr hrN heq
    rw [hParentArg, hChildArg, hChildOutArg, hNr1real, houter]
    have hnreal_ge : 4 ≤ (N : ℝ) := by
      exact_mod_cast (show 4 ≤ N by omega)
    have hbalanced :=
      matchingSlice_logSobolev_balanced_scalarCoeff_le hnreal_ge
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4]
    have hparentRhs :
        (2 / Real.log 2) * (2 * Real.log 2) * ((N - 1 : ℕ) : ℝ) =
          4 * ((N - 1 : ℕ) : ℝ) := by
      have hlog2ne : Real.log (2 : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog2ne]
      ring
    rw [hparentRhs, hNm1real]
    have hcoef : 2 * ((r - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [hRm1real, hNreal]
      ring
    calc
      ((r - 1 : ℕ) : ℝ) *
            ((2 / Real.log 2) *
              Real.log (4 * (1 + 1 / ((N : ℝ) * (N - 2))))) +
          ((r - 1 : ℕ) : ℝ) *
            ((2 / Real.log 2) *
              Real.log (4 * (1 + 1 / ((N : ℝ) * (N - 2))))) +
          4 * ((N : ℝ) - 1) / (N : ℝ) =
          (2 * ((r - 1 : ℕ) : ℝ)) *
              ((2 / Real.log 2) *
                Real.log (4 * (1 + 1 / ((N : ℝ) * (N - 2))))) +
          4 * ((N : ℝ) - 1) / (N : ℝ) := by ring
      _ = ((N : ℝ) - 2) * ((2 / Real.log 2) *
              Real.log (4 * (1 + 1 / ((N : ℝ) * (N - 2))))) +
          4 * ((N : ℝ) - 1) / (N : ℝ) := by rw [hcoef]
      _ ≤ 4 * ((N : ℝ) - 1) := by
        convert hbalanced using 1; ring_nf

set_option maxHeartbeats 800000 in
/-- The scalar inequality of the unbalanced case for `1 ≤ b < a` and `n = a + b ≥ 5`, obtained by
substituting `matchingSlice_logSobolev_logMean_product_le` and
`matchingSlice_logSobolev_childLogTerm_le`. -/
theorem matchingSlice_logSobolev_unbalanced_scalar_large_le
    {a b n : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b < a)
    (hsum : n = a + b) (hn : 5 ≤ n) :
    (n - 1) * Real.log 2 * Real.log (a / b) / (a - b) ≤
      2 * ((n - 1) * Real.log n - (n - 2) * Real.log (n - 1)) -
        (a * Real.log a - (a - 1) * Real.log (a - 1)) -
        (b * Real.log b - (b - 1) * Real.log (b - 1)) := by
  have hnpos : 0 < n := by linarith
  have hnm1pos : 0 < n - 1 := by linarith
  have hnm2nonneg : 0 ≤ n - 2 := by linarith
  have hnne : n ≠ 0 := ne_of_gt hnpos
  have hnm1ne : n - 1 ≠ 0 := ne_of_gt hnm1pos
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hane : a ≠ 0 := ne_of_gt ha_pos
  have hbne : b ≠ 0 := ne_of_gt hb_pos
  have hdiffpos : 0 < a - b := sub_pos.mpr hba
  have hdiffne : a - b ≠ 0 := ne_of_gt hdiffpos
  have htwoNpos : 0 < 2 * n - 1 := by linarith
  have htwoNne : 2 * n - 1 ≠ 0 := ne_of_gt htwoNpos
  let aval : ℝ :=
    2 * ((n - 1) * Real.log n - (n - 2) * Real.log (n - 1))
  have hratioN : 1 < n / (n - 1) := by
    apply (lt_div_iff₀ hnm1pos).2
    linarith
  have hmeanN := matchingLogRatio_lower_bound hratioN
  have hratioN' :
      2 * ((n / (n - 1)) - 1) / ((n / (n - 1)) + 1) =
        2 / (2 * n - 1) := by
    field_simp [hnm1ne, htwoNne]; ring
  have hlogratioN :
      Real.log (n / (n - 1)) = Real.log n - Real.log (n - 1) := by
    rw [Real.log_div hnne hnm1ne]
  rw [hratioN', hlogratioN] at hmeanN
  have hAinc : 2 / (2 * n - 1) ≤ Real.log n - Real.log (n - 1) :=
    hmeanN.le
  have hmul := mul_le_mul_of_nonneg_left hAinc
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hnm2nonneg)
  have haval :
      2 * Real.log n + 4 * (n - 2) / (2 * n - 1) ≤ aval := by
    dsimp [aval]
    calc
      2 * Real.log n + 4 * (n - 2) / (2 * n - 1) =
          2 * Real.log n + (2 * (n - 2)) * (2 / (2 * n - 1)) := by ring
      _ ≤ 2 * Real.log n +
          (2 * (n - 2)) * (Real.log n - Real.log (n - 1)) := by
        simpa [add_comm] using
          (add_le_add_right hmul (2 * Real.log n))
      _ = 2 * ((n - 1) * Real.log n - (n - 2) * Real.log (n - 1)) := by
        ring
  have hFa := matchingSlice_logSobolev_childLogTerm_le ha
  have hFb := matchingSlice_logSobolev_childLogTerm_le hb
  let pval : ℝ := Real.log ((n ^ 2) / (a * b))
  let cval : ℝ := -6 / (2 * n - 1) + 1 / (2 * a) + 1 / (2 * b)
  have hlogP : pval = 2 * Real.log n - Real.log a - Real.log b := by
    dsimp [pval]
    rw [Real.log_div (pow_ne_zero 2 hnne) (mul_ne_zero hane hbne),
      Real.log_pow, Real.log_mul hane hbne]
    ring
  have hDbase :
      pval + cval ≤ aval -
        (a * Real.log a - (a - 1) * Real.log (a - 1)) -
        (b * Real.log b - (b - 1) * Real.log (b - 1)) := by
    have halgebra :
        (2 * Real.log n - Real.log a - Real.log b) + cval =
          (2 * Real.log n + 4 * (n - 2) / (2 * n - 1)) -
            (Real.log a + 1 - 1 / (2 * a)) -
            (Real.log b + 1 - 1 / (2 * b)) := by
      dsimp [cval]
      field_simp [htwoNne]; ring
    rw [hlogP, halgebra]
    calc
      (2 * Real.log n + 4 * (n - 2) / (2 * n - 1)) -
            (Real.log a + 1 - 1 / (2 * a)) -
            (Real.log b + 1 - 1 / (2 * b)) ≤
          aval - (Real.log a + 1 - 1 / (2 * a)) -
            (Real.log b + 1 - 1 / (2 * b)) := by
        linarith [haval]
      _ ≤ aval -
          (a * Real.log a - (a - 1) * Real.log (a - 1)) -
          (b * Real.log b - (b - 1) * Real.log (b - 1)) := by
        linarith [hFa, hFb]
  let t : ℝ := a / b
  have ht : 1 < t := by
    dsimp [t]
    apply (lt_div_iff₀ hb_pos).2
    linarith
  have hprod := matchingSlice_logSobolev_logMean_product_le ht
  have hratio_t : ((t + 1) / (t - 1)) = n / (a - b) := by
    dsimp [t]
    rw [hsum]
    field_simp [hane, hbne, hdiffne]
  have harg_t : (t + 1) ^ 2 / t = n ^ 2 / (a * b) := by
    dsimp [t]
    rw [hsum]
    field_simp [hane, hbne]
  rw [hratio_t, harg_t] at hprod
  have hpval :
      n / (a - b) * Real.log 2 * Real.log (a / b) ≤ pval := by
    simpa [pval, t] using hprod
  have hmeanT := matchingLogRatio_lower_bound ht
  have hratioT :
      2 * ((a / b) - 1) / ((a / b) + 1) = 2 * (a - b) / n := by
    rw [hsum]
    field_simp [hane, hbne]
  rw [hratioT] at hmeanT
  have hmeanT' : 2 * (a - b) / n ≤ Real.log (a / b) := hmeanT.le
  have hlog2lower : 2 / 3 < Real.log (2 : ℝ) := by
    have h := matchingLogRatio_lower_bound (show (1 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hK :
      4 * (a - b) / (3 * n) ≤ Real.log 2 * Real.log (a / b) := by
    have hmulT := mul_le_mul_of_nonneg_left hmeanT'
      (le_of_lt hlog2pos)
    have hmul2 := mul_le_mul_of_nonneg_right hlog2lower.le
      (show 0 ≤ 2 * (a - b) / n by positivity)
    calc
      4 * (a - b) / (3 * n) =
          (2 / 3) * (2 * (a - b) / n) := by ring
      _ ≤ Real.log 2 * (2 * (a - b) / n) := hmul2
      _ ≤ Real.log 2 * Real.log (a / b) := hmulT
  have hKdiv :
      4 / (3 * n) ≤
        (Real.log 2 * Real.log (a / b)) / (a - b) := by
    apply (le_div_iff₀ hdiffpos).2
    calc
      (4 / (3 * n)) * (a - b) = 4 * (a - b) / (3 * n) := by ring
      _ ≤ Real.log 2 * Real.log (a / b) := hK
  have hgain :
      (n - 1) * Real.log 2 * Real.log (a / b) / (a - b) +
          4 / (3 * n) ≤ pval := by
    calc
      (n - 1) * Real.log 2 * Real.log (a / b) / (a - b) +
          4 / (3 * n) =
          n / (a - b) * (Real.log 2 * Real.log (a / b)) -
            (Real.log 2 * Real.log (a / b)) / (a - b) +
            4 / (3 * n) := by ring
      _ ≤ n / (a - b) * (Real.log 2 * Real.log (a / b)) := by
        linarith
      _ ≤ pval := by
        simpa [mul_assoc] using hpval
  have hAM : 4 * a * b ≤ n ^ 2 := by
    rw [hsum]
    nlinarith [sq_nonneg (a - b)]
  have habpos : 0 < 2 * a * b := by positivity
  have hAMdiv : 4 * a * b / n ≤ n := by
    apply (div_le_iff₀ hnpos).2
    nlinarith [hAM]
  have hfrac : 2 / n ≤ n / (2 * a * b) := by
    apply (le_div_iff₀ habpos).2
    calc
      (2 / n) * (2 * a * b) = 4 * a * b / n := by ring
      _ ≤ n := hAMdiv
  have hcidentity :
      cval = -6 / (2 * n - 1) + n / (2 * a * b) := by
    dsimp [cval]
    rw [hsum]
    field_simp [hane, hbne, htwoNne]; ring
  have hnonneg :
      0 ≤ -6 / (2 * n - 1) + 2 / n + 4 / (3 * n) := by
    field_simp [hnne, htwoNne]
    nlinarith
  have hccoef :
      -4 / (3 * n) ≤ -6 / (2 * n - 1) + 2 / n := by
    have hnonneg' :
        0 ≤ (-6 / (2 * n - 1) + 2 / n) - (-4 / (3 * n)) := by
      calc
        0 ≤ -6 / (2 * n - 1) + 2 / n + 4 / (3 * n) := hnonneg
        _ = (-6 / (2 * n - 1) + 2 / n) - (-4 / (3 * n)) := by ring
    exact sub_nonneg.mp hnonneg'
  have hfrac' :
      -6 / (2 * n - 1) + 2 / n ≤
        -6 / (2 * n - 1) + n / (2 * a * b) := by
    simpa [add_assoc, add_left_comm, add_comm] using
      (add_le_add_left hfrac (-6 / (2 * n - 1)))
  have hc : -4 / (3 * n) ≤ cval := by
    rw [hcidentity]
    exact hccoef.trans hfrac'
  have hpc : pval - 4 / (3 * n) ≤ pval + cval := by
    calc
      pval - 4 / (3 * n) = pval + (-4 / (3 * n)) := by ring
      _ ≤ pval + cval := add_le_add_right hc pval
  have htarget :
      (n - 1) * Real.log 2 * Real.log (a / b) / (a - b) ≤
        pval - 4 / (3 * n) := by
    apply (le_sub_iff_add_le).2
    simpa [add_comm] using hgain
  exact htarget.trans (hpc.trans hDbase)

/-- The coefficient subtraction identity of the unbalanced case for child weights `a, b ≥ 2`,
which keeps both logarithm arguments of the children positive. The case `b = 1` is
`matchingSlice_logSobolev_unbalanced_coeff_sub_eq_scalar_one`. -/

theorem matchingSlice_logSobolev_unbalanced_coeff_sub_eq_scalar
    {a b n : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : n = a + b) :
    (2 / Real.log 2) * Real.log (n ^ 2 / (a * b)) * (n - 1) -
        ((a - 1) * ((2 / Real.log 2) *
          Real.log ((n - 1) ^ 2 / ((a - 1) * b))) +
          (b - 1) * ((2 / Real.log 2) *
          Real.log ((n - 1) ^ 2 / (a * (b - 1))))) =
      (2 / Real.log 2) *
        (2 * ((n - 1) * Real.log n - (n - 2) * Real.log (n - 1)) -
          (a * Real.log a - (a - 1) * Real.log (a - 1)) -
          (b * Real.log b - (b - 1) * Real.log (b - 1))) := by
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have ham1pos : 0 < a - 1 := by linarith
  have hbm1pos : 0 < b - 1 := by linarith
  have ham1 : a - 1 ≠ 0 := ne_of_gt ham1pos
  have hbm1 : b - 1 ≠ 0 := ne_of_gt hbm1pos
  have hnpos : 0 < n := by rw [hsum]; linarith
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hnm1pos : 0 < n - 1 := by linarith
  have hnm1 : n - 1 ≠ 0 := ne_of_gt hnm1pos
  have hparent :
      Real.log (n ^ 2 / (a * b)) =
        2 * Real.log n - Real.log a - Real.log b := by
    rw [Real.log_div (pow_ne_zero 2 hn0) (mul_ne_zero ha0 hb0),
      Real.log_pow, Real.log_mul ha0 hb0]
    ring
  have hin :
      Real.log ((n - 1) ^ 2 / ((a - 1) * b)) =
        2 * Real.log (n - 1) - Real.log (a - 1) - Real.log b := by
    rw [Real.log_div (pow_ne_zero 2 hnm1) (mul_ne_zero ham1 hb0),
      Real.log_pow, Real.log_mul ham1 hb0]
    ring
  have hout :
      Real.log ((n - 1) ^ 2 / (a * (b - 1))) =
        2 * Real.log (n - 1) - Real.log a - Real.log (b - 1) := by
    rw [Real.log_div (pow_ne_zero 2 hnm1) (mul_ne_zero ha0 hbm1),
      Real.log_pow, Real.log_mul ha0 hbm1]
    ring
  rw [hparent, hin, hout, hsum]
  ring

/-- The coefficient subtraction identity when the smaller child has weight one. The
corresponding outer child coefficient is multiplied by zero, so no `log 0` term is expanded. -/

theorem matchingSlice_logSobolev_unbalanced_coeff_sub_eq_scalar_one
    {a n : ℝ} (ha : 2 ≤ a) (hsum : n = a + 1) :
    (2 / Real.log 2) * Real.log (n ^ 2 / a) * (n - 1) -
        (a - 1) * ((2 / Real.log 2) *
          Real.log ((n - 1) ^ 2 / (a - 1))) =
      (2 / Real.log 2) *
        (2 * ((n - 1) * Real.log n - (n - 2) * Real.log (n - 1)) -
          (a * Real.log a - (a - 1) * Real.log (a - 1)) -
          (1 * Real.log 1 - (1 - 1) * Real.log (1 - 1))) := by
  have ha0 : a ≠ 0 := by linarith
  have ham1pos : 0 < a - 1 := by linarith
  have ham1 : a - 1 ≠ 0 := ne_of_gt ham1pos
  have hnpos : 0 < n := by rw [hsum]; linarith
  have hn0 : n ≠ 0 := ne_of_gt hnpos
  have hnm1pos : 0 < n - 1 := by rw [hsum]; linarith
  have hnm1 : n - 1 ≠ 0 := ne_of_gt hnm1pos
  have hparent :
      Real.log (n ^ 2 / a) = 2 * Real.log n - Real.log a := by
    rw [Real.log_div (pow_ne_zero 2 hn0) ha0, Real.log_pow]
    ring
  have hin :
      Real.log ((n - 1) ^ 2 / (a - 1)) =
        2 * Real.log (n - 1) - Real.log (a - 1) := by
    rw [Real.log_div (pow_ne_zero 2 hnm1) ham1, Real.log_pow]
    ring
  rw [hparent, hin, hsum]
  norm_num
  ring

/-- The final coefficient expression is invariant under `r ↦ N - r` (complementing the slice), so
the unbalanced case may assume the first child is the larger one. -/

theorem matchingSlice_logSobolev_finalCoeff_symmetric
    {N r : ℕ} (hr : 1 ≤ r) (hrN : r < N) :
    let E : ℕ → ℝ := fun s =>
      ((s - 1 : ℕ) : ℝ) *
          ((2 / Real.log 2) * Real.log
            ((((N - 1 : ℕ) : ℝ) ^ 2) /
              (((s - 1 : ℕ) : ℝ) * ((N - s : ℕ) : ℝ)))) +
        ((N - s - 1 : ℕ) : ℝ) *
          ((2 / Real.log 2) * Real.log
            ((((N - 1 : ℕ) : ℝ) ^ 2) /
              ((s : ℝ) * ((N - s - 1 : ℕ) : ℝ)))) +
        2 * matchingBernoulliLogSobolevCoeff
            ((s : ℝ) / (N : ℝ)) (((N - s : ℕ) : ℝ) / (N : ℝ)) *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((s : ℝ) * ((N - s : ℕ) : ℝ))
    E r = E (N - r) := by
  dsimp
  have hcomp : N - (N - r) = r := by omega
  simp [hcomp, matchingBernoulliLogSobolevCoeff_symm, add_comm, mul_comm,
    mul_left_comm]

/-- The final coefficient comparison in the unbalanced case with `N ≥ 5`, `N - r < r` and
`N - r ≥ 2`: the scalar inequality `matchingSlice_logSobolev_unbalanced_scalar_large_le`, converted
back to the parent-minus-children form. -/

theorem matchingSlice_logSobolev_finalCoeff_unbalanced_large_le
    {N r : ℕ} (hN : 5 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hord : N - r < r) (hb2 : 2 ≤ N - r) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    ((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut +
        2 * matchingBernoulliLogSobolevCoeff p q *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)) ≤
      cParent * ((N - 1 : ℕ) : ℝ) := by
  dsimp
  have hN2 : 2 ≤ N := by omega
  have hneq : r ≠ N - r := by omega
  have hsum : (N : ℝ) = (r : ℝ) + ((N - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hrN)]
    ring
  have hr2 : 2 ≤ r := by omega
  have houter := matchingSlice_logSobolev_outerCoeff_unbalanced_eq
    hN2 hr hrN hneq
  rw [houter]
  have hrminus : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hbrminus :
      ((N - r - 1 : ℕ) : ℝ) = ((N - r : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hNm1real : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hrminus, hbrminus, hNm1real]
  have hscalar :=
    matchingSlice_logSobolev_unbalanced_scalar_large_le
      (a := (r : ℝ)) (b := ((N - r : ℕ) : ℝ)) (n := (N : ℝ))
      (by exact_mod_cast hr) (by exact_mod_cast (show 1 ≤ N - r by omega))
      (by exact_mod_cast hord) hsum (by exact_mod_cast hN)
  have hident :=
    matchingSlice_logSobolev_unbalanced_coeff_sub_eq_scalar
      (a := (r : ℝ)) (b := ((N - r : ℕ) : ℝ)) (n := (N : ℝ))
      (by exact_mod_cast hr2) (by exact_mod_cast hb2) hsum
  have hKpos : 0 < (2 / Real.log (2 : ℝ)) := by positivity
  have hbound :
      2 * ((N : ℝ) - 1) *
          Real.log ((r : ℝ) / ((N - r : ℕ) : ℝ)) /
            ((r : ℝ) - ((N - r : ℕ) : ℝ)) ≤
        (2 / Real.log 2) *
          (2 * (((N : ℝ) - 1) * Real.log (N : ℝ) -
            ((N : ℝ) - 2) * Real.log ((N : ℝ) - 1)) -
            ((r : ℝ) * Real.log (r : ℝ) -
              ((r : ℝ) - 1) * Real.log ((r : ℝ) - 1)) -
            (((N - r : ℕ) : ℝ) * Real.log ((N - r : ℕ) : ℝ) -
              (((N - r : ℕ) : ℝ) - 1) *
                Real.log (((N - r : ℕ) : ℝ) - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hscalar (le_of_lt hKpos)
    calc
      _ = (2 / Real.log 2) *
          (((N : ℝ) - 1) * Real.log 2 *
            Real.log ((r : ℝ) / ((N - r : ℕ) : ℝ)) /
              ((r : ℝ) - ((N - r : ℕ) : ℝ))) := by
        have hlog2ne : Real.log (2 : ℝ) ≠ 0 := by positivity
        field_simp [hlog2ne]
      _ ≤ _ := hmul
  have hdiffbound :
      2 * ((N : ℝ) - 1) *
          Real.log ((r : ℝ) / ((N - r : ℕ) : ℝ)) /
            ((r : ℝ) - ((N - r : ℕ) : ℝ)) ≤
        (2 / Real.log 2) * Real.log
          (((N : ℝ) ^ 2) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ))) * ((N : ℝ) - 1) -
          (((r : ℝ) - 1) *
            ((2 / Real.log 2) * Real.log
              ((((N : ℝ) - 1) ^ 2) /
                (((r : ℝ) - 1) * ((N - r : ℕ) : ℝ)))) +
            (((N - r : ℕ) : ℝ) - 1) *
            ((2 / Real.log 2) * Real.log
              ((((N : ℝ) - 1) ^ 2) /
                ((r : ℝ) * (((N - r : ℕ) : ℝ) - 1))))) := by
    calc
      _ ≤ (2 / Real.log 2) *
          (2 * (((N : ℝ) - 1) * Real.log (N : ℝ) -
            ((N : ℝ) - 2) * Real.log ((N : ℝ) - 1)) -
            ((r : ℝ) * Real.log (r : ℝ) -
              ((r : ℝ) - 1) * Real.log ((r : ℝ) - 1)) -
            (((N - r : ℕ) : ℝ) * Real.log ((N - r : ℕ) : ℝ) -
              (((N - r : ℕ) : ℝ) - 1) *
                Real.log (((N - r : ℕ) : ℝ) - 1))) := hbound
      _ = _ := hident.symm
  have hsumchildren := (le_sub_iff_add_le).mp hdiffbound
  simpa [add_comm] using hsumchildren

/-- The final coefficient comparison in the unbalanced case with `N ≥ 5` and `N - r = 1`. The
vanishing outer-child coefficient is simplified first, so no value of `log 0` is needed. -/

theorem matchingSlice_logSobolev_finalCoeff_unbalanced_large_one_le
    {N r : ℕ} (hN : 5 ≤ N) (hr : 1 ≤ r) (hrN : r < N)
    (hord : N - r < r) (hb1 : N - r = 1) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    ((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut +
        2 * matchingBernoulliLogSobolevCoeff p q *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)) ≤
      cParent * ((N - 1 : ℕ) : ℝ) := by
  dsimp
  have hN2 : 2 ≤ N := by omega
  have hneq : r ≠ N - r := by omega
  have hN_eq : N = r + 1 := by omega
  have hsum : (N : ℝ) = (r : ℝ) + 1 := by
    exact_mod_cast hN_eq
  have hr2 : 2 ≤ r := by omega
  have hord1 : 1 < r := by omega
  have houter := matchingSlice_logSobolev_outerCoeff_unbalanced_eq
    hN2 hr hrN hneq
  rw [houter, hb1]
  simp [Nat.cast_one]
  have hNm1real : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hNm1real]
  have hscalar :=
    matchingSlice_logSobolev_unbalanced_scalar_large_le
      (a := (r : ℝ)) (b := (1 : ℝ)) (n := (N : ℝ))
      (by exact_mod_cast hr) (by norm_num)
      (by exact_mod_cast hord1) hsum (by exact_mod_cast hN)
  have hident :=
    matchingSlice_logSobolev_unbalanced_coeff_sub_eq_scalar_one
      (a := (r : ℝ)) (n := (N : ℝ))
      (by exact_mod_cast hr2) hsum
  have hrminus : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hrminus]
  have hKpos : 0 < (2 / Real.log (2 : ℝ)) := by positivity
  have hbound :
      2 * ((N : ℝ) - 1) *
          Real.log ((r : ℝ) / (1 : ℝ)) / ((r : ℝ) - 1) ≤
        (2 / Real.log 2) *
          (2 * (((N : ℝ) - 1) * Real.log (N : ℝ) -
            ((N : ℝ) - 2) * Real.log ((N : ℝ) - 1)) -
            ((r : ℝ) * Real.log (r : ℝ) -
              ((r : ℝ) - 1) * Real.log ((r : ℝ) - 1)) -
            ((1 : ℝ) * Real.log (1 : ℝ) -
              ((1 : ℝ) - 1) * Real.log ((1 : ℝ) - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hscalar (le_of_lt hKpos)
    calc
      _ = (2 / Real.log 2) *
          (((N : ℝ) - 1) * Real.log 2 *
            Real.log ((r : ℝ) / (1 : ℝ)) / ((r : ℝ) - 1)) := by
        have hlog2ne : Real.log (2 : ℝ) ≠ 0 := by positivity
        field_simp [hlog2ne]
      _ ≤ _ := hmul
  have hdiffbound :
      2 * ((N : ℝ) - 1) *
          Real.log ((r : ℝ) / (1 : ℝ)) / ((r : ℝ) - 1) ≤
        (2 / Real.log 2) * Real.log
          (((N : ℝ) ^ 2) / (r : ℝ)) * ((N : ℝ) - 1) -
          ((r : ℝ) - 1) *
            ((2 / Real.log 2) * Real.log
              (((N : ℝ) - 1) ^ 2 / ((r : ℝ) - 1))) := by
    calc
      _ ≤ (2 / Real.log 2) *
          (2 * (((N : ℝ) - 1) * Real.log (N : ℝ) -
            ((N : ℝ) - 2) * Real.log ((N : ℝ) - 1)) -
            ((r : ℝ) * Real.log (r : ℝ) -
              ((r : ℝ) - 1) * Real.log ((r : ℝ) - 1)) -
            ((1 : ℝ) * Real.log (1 : ℝ) -
              ((1 : ℝ) - 1) * Real.log ((1 : ℝ) - 1))) := hbound
      _ = _ := hident.symm
  have hsumchildren := (le_sub_iff_add_le).mp hdiffbound
  simpa [add_comm, mul_one] using hsumchildren

/-- The final coefficient comparison for `N < 5` with `N - r < r`, i.e. `(N, r) = (3, 2)` or
`(4, 3)`, checked directly with the two-point term. -/

theorem matchingSlice_logSobolev_finalCoeff_unbalanced_small_le
    {N r : ℕ} (hN : 2 ≤ N) (hNlt5 : N < 5) (hr : 1 ≤ r)
    (hrN : r < N) (hord : N - r < r) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    ((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut +
        2 * matchingBernoulliLogSobolevCoeff p q *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)) ≤
      cParent * ((N - 1 : ℕ) : ℝ) := by
  have hcases : (N = 3 ∧ r = 2) ∨ (N = 4 ∧ r = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp
    norm_num [matchingBernoulliLogSobolevCoeff]
    have hlogratio :
        Real.log (2 / 3 : ℝ) - Real.log (1 / 3 : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by norm_num : (2 / 3 : ℝ) ≠ 0)
        (by norm_num : (1 / 3 : ℝ) ≠ 0)]
      congr 1; norm_num
    rw [hlogratio]
    have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    have hlog2upper : Real.log (2 : ℝ) ≤ 3 / 4 := by
      have h := matchingSlice_logSobolev_log_ratio_upper
        (show (1 : ℝ) ≤ 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog32lower : 2 / 5 < Real.log (3 / 2 : ℝ) := by
      have h := matchingLogRatio_lower_bound
        (show (1 : ℝ) < 3 / 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlog92 : Real.log (9 / 2 : ℝ) =
        2 * Real.log (3 / 2 : ℝ) + Real.log 2 := by
      calc
        Real.log (9 / 2 : ℝ) =
            Real.log ((3 / 2 : ℝ) ^ 2 * 2) := by congr 1; norm_num
        _ = 2 * Real.log (3 / 2 : ℝ) + Real.log 2 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
          norm_num
    rw [hlog4, hlog92]
    field_simp [hlog2ne]
    nlinarith
  · dsimp
    norm_num [matchingBernoulliLogSobolevCoeff]
    have hlogratio :
        Real.log (3 / 4 : ℝ) - Real.log (1 / 4 : ℝ) = Real.log 3 := by
      rw [← Real.log_div (by norm_num : (3 / 4 : ℝ) ≠ 0)
        (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      congr 1; norm_num
    rw [hlogratio]
    have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    have hlog2upper : Real.log (2 : ℝ) ≤ 3 / 4 := by
      have h := matchingSlice_logSobolev_log_ratio_upper
        (show (1 : ℝ) ≤ 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog32lower : 2 / 5 < Real.log (3 / 2 : ℝ) := by
      have h := matchingLogRatio_lower_bound
        (show (1 : ℝ) < 3 / 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog32upper : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      have h := matchingSlice_logSobolev_log_ratio_upper
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
      norm_num at h
      linarith
    have hlog43lower : 2 / 7 < Real.log (4 / 3 : ℝ) := by
      have h := matchingLogRatio_lower_bound
        (show (1 : ℝ) < 4 / 3 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog3 : Real.log (3 : ℝ) =
        Real.log (3 / 2 : ℝ) + Real.log 2 := by
      calc
        Real.log (3 : ℝ) =
            Real.log ((3 / 2 : ℝ) * 2) := by congr 1; norm_num
        _ = Real.log (3 / 2 : ℝ) + Real.log 2 := by
          rw [Real.log_mul (by positivity) (by norm_num)]
    have hlog3upper : Real.log (3 : ℝ) ≤ 5 / 4 := by
      rw [hlog3]
      linarith
    have hprod : Real.log 2 * Real.log 3 ≤
        (3 / 4 : ℝ) * (5 / 4 : ℝ) := by
      exact mul_le_mul hlog2upper hlog3upper (by positivity) (by positivity)
    have hsimple : 3 * Real.log 2 * Real.log 3 ≤ 4 := by
      nlinarith [hprod]
    have hlower : 4 ≤ 14 * Real.log (4 / 3 : ℝ) := by
      nlinarith [hlog43lower]
    have hdesired : 3 * Real.log 2 * Real.log 3 ≤
        14 * Real.log (4 / 3 : ℝ) := hsimple.trans hlower
    have hlogdiff : Real.log 2 - Real.log (3 / 2 : ℝ) =
        Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0)
        (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      congr 1; norm_num
    have hlog16div3 : Real.log (16 / 3 : ℝ) =
        Real.log 4 + Real.log (4 / 3 : ℝ) := by
      calc
        Real.log (16 / 3 : ℝ) =
            Real.log ((4 : ℝ) * (4 / 3 : ℝ)) := by congr 1; norm_num
        _ = Real.log 4 + Real.log (4 / 3 : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog92 : Real.log (9 / 2 : ℝ) =
        2 * Real.log (3 / 2 : ℝ) + Real.log 2 := by
      calc
        Real.log (9 / 2 : ℝ) =
            Real.log ((3 / 2 : ℝ) ^ 2 * 2) := by congr 1; norm_num
        _ = 2 * Real.log (3 / 2 : ℝ) + Real.log 2 := by
          rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
          norm_num
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog16div3, hlog92, hlog4, hlog3]
    field_simp [hlog2ne]
    nlinarith [hdesired, hlogdiff]

/-- The final coefficient comparison in the Salez/Lee–Yau induction: the parent coefficient
dominates the combination of the child coefficients and the outer logarithmic-mean
coefficient. -/

theorem matchingSlice_logSobolev_finalCoeff_le
    {N r : ℕ} (hN : 2 ≤ N) (hr : 1 ≤ r) (hrN : r < N) :
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    ((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut +
        2 * matchingBernoulliLogSobolevCoeff p q *
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)) ≤
      cParent * ((N - 1 : ℕ) : ℝ) := by
  dsimp
  by_cases heq : r = N - r
  · simpa using matchingSlice_logSobolev_finalCoeff_balanced_le hN hr hrN heq
  have hneq : r ≠ N - r := heq
  by_cases hN5 : 5 ≤ N
  · by_cases hord : N - r < r
    · by_cases hb2 : 2 ≤ N - r
      · simpa using
          matchingSlice_logSobolev_finalCoeff_unbalanced_large_le
            hN5 hr hrN hord hb2
      · have hb1 : N - r = 1 := by omega
        simpa using
          matchingSlice_logSobolev_finalCoeff_unbalanced_large_one_le
            hN5 hr hrN hord hb1
    · have hrevord : r < N - r := by omega
      by_cases hb2 : 2 ≤ r
      · have horient :=
          matchingSlice_logSobolev_finalCoeff_unbalanced_large_le
            (N := N) (r := N - r) hN5 (by omega) (by omega)
              (by omega) (by omega)
        have hsym := matchingSlice_logSobolev_finalCoeff_symmetric
          (N := N) (r := r) hr hrN
        dsimp at hsym horient
        have hcomp : N - (N - r) = r := by omega
        rw [hsym]
        simpa [hcomp, mul_comm] using horient
      · have hb1 : r = 1 := by omega
        have horient :=
          matchingSlice_logSobolev_finalCoeff_unbalanced_large_one_le
            (N := N) (r := N - r) hN5 (by omega) (by omega)
              (by omega) (by omega)
        have hsym := matchingSlice_logSobolev_finalCoeff_symmetric
          (N := N) (r := r) hr hrN
        dsimp at hsym horient
        have hcomp : N - (N - r) = r := by omega
        rw [hsym]
        simpa [hcomp, mul_comm] using horient
  · have hNlt5 : N < 5 := by omega
    by_cases hord : N - r < r
    · simpa using matchingSlice_logSobolev_finalCoeff_unbalanced_small_le
        hN hNlt5 hr hrN hord
    · have hrevord : r < N - r := by omega
      have horient :=
        matchingSlice_logSobolev_finalCoeff_unbalanced_small_le
          (N := N) (r := N - r) hN hNlt5 (by omega) (by omega)
            (by omega)
      have hsym := matchingSlice_logSobolev_finalCoeff_symmetric
        (N := N) (r := r) hr hrN
      dsimp at hsym horient
      have hcomp : N - (N - r) = r := by omega
      rw [hsym]
      simpa [hcomp, mul_comm] using horient

/-- The log-Sobolev inequality for the slice `Slice N r` (Lee–Yau; in this form Salez's two-urn
inequality) in the unordered-transposition normalization: for `1 ≤ r < N` and `u ≥ 0`,
`Ent(u) ≤ (2 / log 2) log (N² / (r (N - r))) · (1 / (2N)) · Σ_{a < b} E (√u(S) - √u(S^{(a b)}))²`.
It is proved by the urn induction above. -/

theorem matchingSlice_logSobolev
    : ∀ N r : ℕ, 1 ≤ r → r < N →
      ∀ u : Slice N r → ℝ, (∀ S, 0 ≤ u S) →
        matchingFiniteEntropy u ≤
          ((2 / Real.log 2) * Real.log
            (((N : ℝ) ^ 2) /
              ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
            (1 / (2 * (N : ℝ))) *
            ∑ a : Fin N, ∑ b : Fin N,
              if a < b then
                Probability.avg (fun S : Slice N r =>
                  (Real.sqrt (u S) -
                    Real.sqrt (u (swapSlice (n := N) (r := r) a b S))) ^ 2)
              else 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro r hr hrN u hu
    have hsq (M k : ℕ) (hMl : M < N) (hM : 2 ≤ M) (hk : 1 ≤ k)
        (hkM : k < M) (g : Slice M k → ℝ) :
        matchingFiniteEntropy (fun T : Slice M k => g T ^ 2) ≤
          ((2 / Real.log 2) * Real.log
            (((M : ℝ) ^ 2) /
              ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
            (((M - 1 : ℕ) : ℝ) / 2) *
              matchingAllTranspositionDirichlet g := by
      have hgeneric := ih M hMl k hk hkM
        (fun T : Slice M k => g T ^ 2)
        (fun T => sq_nonneg (g T))
      have hMkpos : 0 < M - k := by omega
      have hDenpos :
          0 < (k : ℝ) * ((M - k : ℕ) : ℝ) := by
        positivity
      have hprod_le :
          (k : ℝ) * ((M - k : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by
        have hk_le : (k : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.le_of_lt hkM)
        have hMk_le : ((M - k : ℕ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.sub_le M k)
        have hmul := mul_le_mul hk_le hMk_le
          (by positivity : 0 ≤ ((M - k : ℕ) : ℝ))
          (by positivity : 0 ≤ (M : ℝ))
        simpa [pow_two] using hmul
      have harg_ge :
          1 ≤ ((M : ℝ) ^ 2) /
            ((k : ℝ) * ((M - k : ℕ) : ℝ)) := by
        apply (le_div_iff₀ hDenpos).2
        simpa using hprod_le
      have hlog_nonneg :
          0 ≤ Real.log (((M : ℝ) ^ 2) /
            ((k : ℝ) * ((M - k : ℕ) : ℝ))) :=
        Real.log_nonneg harg_ge
      have hlog2 : 0 < Real.log (2 : ℝ) :=
        Real.log_pos (by norm_num)
      have hcoef :
          0 ≤ ((2 / Real.log 2) * Real.log
            (((M : ℝ) ^ 2) /
              ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
            (1 / (2 * (M : ℝ))) := by
        positivity
      have hsum :
          (∑ a : Fin M, ∑ b : Fin M,
            if a < b then
              Probability.avg (fun T : Slice M k =>
                (Real.sqrt (g T ^ 2) -
                  Real.sqrt (g (swapSlice (n := M) (r := k) a b T) ^ 2)) ^ 2)
            else 0) ≤
          ∑ a : Fin M, ∑ b : Fin M,
            if a < b then
              Probability.avg (fun T : Slice M k =>
                (g T - g (swapSlice (n := M) (r := k) a b T)) ^ 2)
            else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte]
          apply Probability.avg_le_avg
          intro T
          rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
          have h1 : |g T| -
              |g (swapSlice (n := M) (r := k) a b T)| ≤
              |g T - g (swapSlice (n := M) (r := k) a b T)| :=
            abs_sub_abs_le_abs_sub _ _
          have h2 :
              |g (swapSlice (n := M) (r := k) a b T)| - |g T| ≤
                |g T - g (swapSlice (n := M) (r := k) a b T)| := by
            simpa [abs_sub_comm] using
              (abs_sub_abs_le_abs_sub
                (g (swapSlice (n := M) (r := k) a b T)) (g T))
          have h : abs (|g T| -
              |g (swapSlice (n := M) (r := k) a b T)|) ≤
              |g T - g (swapSlice (n := M) (r := k) a b T)| := by
            rw [abs_le]
            constructor <;> linarith
          have hs : abs (|g T| -
              |g (swapSlice (n := M) (r := k) a b T)|) ^ 2 ≤
              |g T - g (swapSlice (n := M) (r := k) a b T)| ^ 2 := by
            exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
          simpa only [sq_abs] using hs
        · simp [hab]
      have hdir :=
        matchingAllTransposition_unorderedSwapSq_eq_dirichlet hM g
      calc
        matchingFiniteEntropy (fun T : Slice M k => g T ^ 2) ≤
            ((2 / Real.log 2) * Real.log
              (((M : ℝ) ^ 2) /
                ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
              (1 / (2 * (M : ℝ))) *
                (∑ a : Fin M, ∑ b : Fin M,
                  if a < b then
                    Probability.avg (fun T : Slice M k =>
                      (Real.sqrt (g T ^ 2) -
                        Real.sqrt
                          (g (swapSlice (n := M) (r := k) a b T) ^ 2)) ^ 2)
                  else 0) := hgeneric
        _ ≤ ((2 / Real.log 2) * Real.log
              (((M : ℝ) ^ 2) /
                ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
              (1 / (2 * (M : ℝ))) *
                (∑ a : Fin M, ∑ b : Fin M,
                  if a < b then
                    Probability.avg (fun T : Slice M k =>
                      (g T - g (swapSlice (n := M) (r := k) a b T)) ^ 2)
                  else 0) := by
            exact mul_le_mul_of_nonneg_left hsum hcoef
        _ = ((2 / Real.log 2) * Real.log
              (((M : ℝ) ^ 2) /
                ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
              (((M - 1 : ℕ) : ℝ) / 2) *
                matchingAllTranspositionDirichlet g := by
          calc
            _ = ((2 / Real.log 2) * Real.log
                (((M : ℝ) ^ 2) /
                  ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
                ((1 / (2 * (M : ℝ))) *
                  (∑ a : Fin M, ∑ b : Fin M,
                    if a < b then
                      Probability.avg (fun T : Slice M k =>
                        (g T - g (swapSlice (n := M) (r := k) a b T)) ^ 2)
                    else 0)) := by ring
            _ = ((2 / Real.log 2) * Real.log
                (((M : ℝ) ^ 2) /
                  ((k : ℝ) * ((M - k : ℕ) : ℝ)))) *
                (((M - 1 : ℕ) : ℝ) / 2) *
                  matchingAllTranspositionDirichlet g := by
              rw [hdir]
              ring
    let p : ℝ := (r : ℝ) / (N : ℝ)
    let q : ℝ := ((N - r : ℕ) : ℝ) / (N : ℝ)
    let cParent : ℝ :=
      (2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) / ((r : ℝ) * ((N - r : ℕ) : ℝ)))
    let cIn : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))
    let cOut : ℝ :=
      (2 / Real.log 2) * Real.log
        ((((N - 1 : ℕ) : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))
    let k : ℝ := ((N - 2 : ℕ) : ℝ) / 2
    let f : Slice N r → ℝ := fun S => Real.sqrt (u S)
    let uSq : Slice N r → ℝ := fun S => f S ^ 2
    let pType : Fin N → Type := fun i =>
      {S : Slice N r // i ∈ S.1}
    let qType : Fin N → Type := fun i =>
      {S : Slice N r // i ∉ S.1}
    let eIn : (i : Fin N) → Slice (N - 1) (r - 1) ≃ pType i := fun i =>
      (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
        (by omega) i).symm.trans
        (_root_.Slice.noIn_presentIn_equiv (n := N) (r := r)
          (by omega) i)
    let eOut : (i : Fin N) → Slice (N - 1) r ≃ qType i := fun i =>
      (_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
        (by omega) i).symm
    let A : Fin N → ℝ := fun i =>
      Probability.avg (fun S : pType i => f S.1 ^ 2)
    let B : Fin N → ℝ := fun i =>
      Probability.avg (fun T : qType i => f T.1 ^ 2)
    let H : Fin N → ℝ := fun i =>
      (1 / 2 : ℝ) * Probability.avg (fun z : Σ S : pType i, {j : Fin N // j ∉ S.1.1} =>
        (f z.1.1 - f (swapSlice (n := N) (r := r)
          i z.2.1 z.1.1)) ^ 2)
    let EIn : Fin N → ℝ := fun i =>
      matchingFiniteEntropy (fun T : Slice (N - 1) (r - 1) =>
        uSq (eIn i T).1)
    let EOut : Fin N → ℝ := fun i =>
      matchingFiniteEntropy (fun T : Slice (N - 1) r =>
        uSq (eOut i T).1)
    let gIn : (i : Fin N) → Slice (N - 1) (r - 1) → ℝ := fun i T =>
      _root_.Slice.restrictFnAt hr f i
        ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r)
          (by omega) i).symm T)
    let gOut : (i : Fin N) → Slice (N - 1) r → ℝ := fun i T =>
      f ((_root_.Slice.FiberAvoid_equiv_Slice (n := N) (r := r + 1)
        (by omega) i).symm T).val
    let DIn : Fin N → ℝ := fun i =>
      matchingAllTranspositionDirichlet (gIn i)
    let DOut : Fin N → ℝ := fun i =>
      matchingAllTranspositionDirichlet (gOut i)
    let DParent : ℝ := matchingAllTranspositionDirichlet f
    let Acoef : ℝ :=
      (((r - 1 : ℕ) : ℝ) * cIn +
        ((N - r - 1 : ℕ) : ℝ) * cOut) / 2
    let C : Fin N → ℝ := fun i =>
      p * cIn * k * DIn i + q * cOut * k * DOut i
    have hN : 2 ≤ N := by omega
    have hNpos : 0 < N := by omega
    have hrpos : 0 < r := by omega
    have hNrpos : 0 < N - r := by omega
    have huSq : matchingFiniteEntropy u = matchingFiniteEntropy uSq := by
      have huSqFun : uSq = u := by
        funext S
        dsimp [uSq, f]
        rw [Real.sq_sqrt (hu S)]
      rw [huSqFun]
    have hmeanIn (i : Fin N) :
        Probability.avg (fun T : Slice (N - 1) (r - 1) =>
          uSq (eIn i T).1) = A i := by
      dsimp [uSq, A, f]
      simpa [pType, eIn] using
        (Probability.avg_equiv (eIn i)
          (fun S : pType i => (f S.1) ^ 2))
    have hmeanOut (i : Fin N) :
        Probability.avg (fun T : Slice (N - 1) r => uSq (eOut i T).1) = B i := by
      dsimp [uSq, B, f]
      simpa [qType, eOut] using
        (Probability.avg_equiv (eOut i)
          (fun S : qType i => (f S.1) ^ 2))
    have hchain (i : Fin N) :
        matchingFiniteEntropy uSq =
          p * EIn i + q * EOut i +
      matchingWeightedFiniteEntropy
              (fun b : Bool => if b then p else q)
              (fun b => if b then
                Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                  uSq (eIn i T).1)
                else
                Probability.avg (fun T : Slice (N - 1) r =>
                  uSq (eOut i T).1)) := by
      simpa [p, q, EIn, EOut, uSq, eIn, eOut] using
        (matchingSlice_entropy_coordinateChainRule hN hrpos hrN i uSq)
    have houter (i : Fin N) :
        matchingWeightedFiniteEntropy
            (fun b : Bool => if b then p else q)
            (fun b => if b then
              Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                uSq (eIn i T).1)
              else
              Probability.avg (fun T : Slice (N - 1) r =>
                uSq (eOut i T).1)) ≤
          (2 * matchingBernoulliLogSobolevCoeff p q) * H i := by
      have h := matchingSlice_coordinate_outer_le_cross hN hrpos hrN i f
      rw [hmeanIn i, hmeanOut i]
      simpa [p, q, A, B, H, pType, f] using h
    have hIn (i : Fin N) :
        EIn i ≤ cIn * k * DIn i := by
      by_cases hr1 : r = 1
      · have hzero : EIn i = 0 := by
          subst r
          dsimp [EIn, uSq, f]
          exact matchingFiniteEntropy_slice_zero (N - 1) _
        rw [hzero]
        simp [cIn, hr1]
      · have hr2 : 2 ≤ r := by omega
        have h := hsq (N - 1) (r - 1) (by omega) (by omega) (by omega)
          (by omega) (gIn i)
        have hMminus : (N - 1) - 1 = N - 2 := by omega
        have hden : (N - 1) - (r - 1) = N - r := by omega
        change matchingFiniteEntropy (fun T : Slice (N - 1) (r - 1) =>
          uSq (eIn i T).1) ≤ cIn * k * DIn i
        have hfun :
            (fun T : Slice (N - 1) (r - 1) => uSq (eIn i T).1) =
              (fun T => (gIn i T) ^ 2) := by
          funext T
          dsimp [uSq, gIn, f, eIn]
          rfl
        rw [hfun]
        simpa [DIn, cIn, k, hMminus, hden] using h
    have hOut (i : Fin N) :
        EOut i ≤ cOut * k * DOut i := by
      by_cases hNr1 : N - r = 1
      · have hfull : EOut i = 0 := by
          have hrEq : r = N - 1 := by omega
          subst r
          dsimp [EOut, uSq, f]
          exact matchingFiniteEntropy_slice_full (N - 1) _
        rw [hfull]
        simp [cOut, hNr1]
      · have hNr2 : 2 ≤ N - r := by omega
        have h := hsq (N - 1) r (by omega) (by omega) (by omega)
          (by omega) (gOut i)
        have hden : (N - 1) - r = N - r - 1 := by omega
        have hMminus : (N - 1) - 1 = N - 2 := by omega
        simpa [EOut, gOut, uSq, f, DOut, cOut, k, hden, hMminus] using h
    have hpoint (i : Fin N) :
        matchingFiniteEntropy u ≤ C i +
          (2 * matchingBernoulliLogSobolevCoeff p q) * H i := by
      have hp : 0 ≤ p := by positivity
      have hq : 0 ≤ q := by positivity
      have hchild :
          p * EIn i + q * EOut i ≤
            p * cIn * k * DIn i + q * cOut * k * DOut i := by
        have hi := mul_le_mul_of_nonneg_left (hIn i) hp
        have ho := mul_le_mul_of_nonneg_left (hOut i) hq
        calc
          p * EIn i + q * EOut i ≤
              p * (cIn * k * DIn i) + q * EOut i :=
            add_le_add hi (le_refl _)
          _ ≤ p * (cIn * k * DIn i) +
              q * (cOut * k * DOut i) :=
            add_le_add (le_refl _) ho
          _ = p * cIn * k * DIn i + q * cOut * k * DOut i := by
            ring
      rw [huSq]
      calc
        matchingFiniteEntropy uSq =
            p * EIn i + q * EOut i +
              matchingWeightedFiniteEntropy
                (fun b : Bool => if b then p else q)
                (fun b => if b then
                  Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                    uSq (eIn i T).1)
                  else
                  Probability.avg (fun T : Slice (N - 1) r =>
                    uSq (eOut i T).1)) := hchain i
        _ ≤ p * cIn * k * DIn i + q * cOut * k * DOut i +
              matchingWeightedFiniteEntropy
                (fun b : Bool => if b then p else q)
                (fun b => if b then
                  Probability.avg (fun T : Slice (N - 1) (r - 1) =>
                    uSq (eIn i T).1)
                  else
                  Probability.avg (fun T : Slice (N - 1) r =>
                    uSq (eOut i T).1)) :=
            add_le_add hchild (le_refl _)
        _ ≤ C i + (2 * matchingBernoulliLogSobolevCoeff p q) * H i := by
          simpa [C] using
            (add_le_add_left (houter i)
              (p * cIn * k * DIn i + q * cOut * k * DOut i))
    have hChild :
        (1 / (N : ℝ)) * ∑ i : Fin N, C i = Acoef * DParent := by
      by_cases hN3 : 3 ≤ N
      · simpa [C, Acoef, p, q, cIn, cOut, k, DIn, DOut, gIn, gOut,
          eIn, eOut, DParent] using
          (matchingAllTranspositionDirichlet_childCoeff_avg_eq_parent
            hN3 hrpos hrN f cIn cOut)
      · have hN2 : N = 2 := by omega
        have hr1 : r = 1 := by omega
        have hcIn : cIn = 0 := by simp [cIn, hN2, hr1]
        have hcOut : cOut = 0 := by simp [cOut, hN2, hr1]
        simp [C, Acoef, hcIn, hcOut]
    have hcross :
        (1 / (N : ℝ)) * ∑ i : Fin N, H i =
          ((N : ℝ) * ((N - 1 : ℕ) : ℝ) /
            (2 * (r : ℝ) * ((N - r : ℕ) : ℝ))) * DParent := by
      simpa [H, pType, DParent] using
        (matchingSlice_crossFiber_avg_diff_sq_avg_coord_eq_dirichlet
          hN hrpos hrN f)
    have hDParent : 0 ≤ DParent := by
      dsimp [DParent]
      rw [matchingAllTranspositionDirichlet_eq_orderedSwapSq hN f]
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro a ha
        apply Finset.sum_nonneg
        intro b hb
        split_ifs with hab
        · exact le_rfl
        · apply mul_nonneg
          · positivity
          · unfold Probability.avg
            apply div_nonneg
            · exact Finset.sum_nonneg (by
                intro S hS
                positivity)
            · exact Nat.cast_nonneg _
    have hCoeff :
        Acoef +
            (2 * matchingBernoulliLogSobolevCoeff p q) *
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ) /
                (2 * (r : ℝ) * ((N - r : ℕ) : ℝ))) ≤
          cParent * (((N - 1 : ℕ) : ℝ) / 2) := by
      have hFinal := matchingSlice_logSobolev_finalCoeff_le hN hr hrN
      dsimp at hFinal
      dsimp [Acoef, p, q, cParent, cIn, cOut]
      have hden : (r : ℝ) * ((N - r : ℕ) : ℝ) ≠ 0 := by
        apply ne_of_gt
        exact mul_pos (by positivity) (by positivity)
      calc
        (((r - 1 : ℕ) : ℝ) *
              ((2 / Real.log 2) * Real.log
                ((((N - 1 : ℕ) : ℝ) ^ 2) /
                  (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))) +
            ((N - r - 1 : ℕ) : ℝ) *
              ((2 / Real.log 2) * Real.log
                ((((N - 1 : ℕ) : ℝ) ^ 2) /
                  ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ))))) / 2 +
            (2 * matchingBernoulliLogSobolevCoeff
                ((r : ℝ) / (N : ℝ))
                (((N - r : ℕ) : ℝ) / (N : ℝ))) *
              ((N : ℝ) * ((N - 1 : ℕ) : ℝ) /
                (2 * (r : ℝ) * ((N - r : ℕ) : ℝ))) =
          (((r - 1 : ℕ) : ℝ) *
              ((2 / Real.log 2) * Real.log
                ((((N - 1 : ℕ) : ℝ) ^ 2) /
                  (((r - 1 : ℕ) : ℝ) * ((N - r : ℕ) : ℝ)))) +
            ((N - r - 1 : ℕ) : ℝ) *
              ((2 / Real.log 2) * Real.log
                ((((N - 1 : ℕ) : ℝ) ^ 2) /
                  ((r : ℝ) * ((N - r - 1 : ℕ) : ℝ)))) +
            2 * matchingBernoulliLogSobolevCoeff
                ((r : ℝ) / (N : ℝ))
                (((N - r : ℕ) : ℝ) / (N : ℝ)) *
                ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) /
                ((r : ℝ) * ((N - r : ℕ) : ℝ))) / 2 := by
                  field_simp [hden]
        _ ≤ ((2 / Real.log 2) * Real.log
              (((N : ℝ) ^ 2) /
                ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
              (((N - 1 : ℕ) : ℝ) / 2) := by
          apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
          calc
            _ ≤ (2 / Real.log 2) * Real.log
                (((N : ℝ) ^ 2) /
                  ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
                ((N - 1 : ℕ) : ℝ) := by
              simpa using hFinal
            _ = _ := by ring
    have hsum :
        (∑ i : Fin N, matchingFiniteEntropy u) ≤
          ∑ i : Fin N,
            (C i +
              (2 * matchingBernoulliLogSobolevCoeff p q) * H i) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    have havg0 :
        matchingFiniteEntropy u ≤
          (1 / (N : ℝ)) * ∑ i : Fin N,
            (C i +
              (2 * matchingBernoulliLogSobolevCoeff p q) * H i) := by
      calc
        matchingFiniteEntropy u =
            (1 / (N : ℝ)) * ∑ i : Fin N, matchingFiniteEntropy u := by
          simp
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have hsplitSum :
        (1 / (N : ℝ)) * ∑ i : Fin N,
            (C i +
              (2 * matchingBernoulliLogSobolevCoeff p q) * H i) =
          (1 / (N : ℝ)) * ∑ i : Fin N, C i +
            (1 / (N : ℝ)) * ∑ i : Fin N,
              (2 * matchingBernoulliLogSobolevCoeff p q) * H i := by
      rw [Finset.sum_add_distrib]
      ring
    have hsplitH :
        (1 / (N : ℝ)) * ∑ i : Fin N,
            (2 * matchingBernoulliLogSobolevCoeff p q) * H i =
          (2 * matchingBernoulliLogSobolevCoeff p q) *
            ((1 / (N : ℝ)) * ∑ i : Fin N, H i) := by
      rw [← Finset.mul_sum]
      ring
    calc
      matchingFiniteEntropy u ≤
          (1 / (N : ℝ)) * ∑ i : Fin N,
            (C i +
              (2 * matchingBernoulliLogSobolevCoeff p q) * H i) := havg0
      _ = Acoef * DParent +
          (2 * matchingBernoulliLogSobolevCoeff p q) *
            ((N : ℝ) * ((N - 1 : ℕ) : ℝ) /
              (2 * (r : ℝ) * ((N - r : ℕ) : ℝ)) * DParent) := by
        rw [hsplitSum, hChild, hsplitH, hcross]
      _ = (Acoef +
          (2 * matchingBernoulliLogSobolevCoeff p q) *
            ((N : ℝ) * ((N - 1 : ℕ) : ℝ) /
              (2 * (r : ℝ) * ((N - r : ℕ) : ℝ)))) * DParent := by
        ring
      _ ≤ cParent * (((N - 1 : ℕ) : ℝ) / 2) * DParent :=
        mul_le_mul_of_nonneg_right hCoeff hDParent
      _ = cParent *
          (1 / (2 * (N : ℝ))) *
            (∑ a : Fin N, ∑ b : Fin N,
              if a < b then
                Probability.avg (fun S : Slice N r =>
                  (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
              else 0) := by
        have hdir := matchingAllTransposition_unorderedSwapSq_eq_dirichlet
          hN f
        calc
          cParent * (((N - 1 : ℕ) : ℝ) / 2) * DParent =
              cParent * ((((N - 1 : ℕ) : ℝ) / 2) * DParent) := by ring
          _ = cParent *
              ((1 / (2 * (N : ℝ))) *
                (∑ a : Fin N, ∑ b : Fin N,
                  if a < b then
                    Probability.avg (fun S : Slice N r =>
                      (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
                  else 0)) := by rw [hdir]
          _ = _ := by ring
      _ = ((2 / Real.log 2) * Real.log
            (((N : ℝ) ^ 2) /
              ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
          (1 / (2 * (N : ℝ))) *
            (∑ a : Fin N, ∑ b : Fin N,
              if a < b then
                Probability.avg (fun S : Slice N r =>
                  (Real.sqrt (u S) -
                    Real.sqrt (u (swapSlice (n := N) (r := r) a b S))) ^ 2)
              else 0) := by
        dsimp [f, cParent]


/-- The log-Sobolev inequality applied to `f²`:
`Ent(f²) ≤ (2 / log 2) log (N² / (r (N - r))) · ((N - 1)/2) · E(f)`, with `E` the
all-transposition Dirichlet form. The sum of squared differences of `√(f²) = |f|` is bounded by
that of `f` before it is identified with `E(f)`. -/

theorem matchingSlice_logSobolev_sq
    : ∀ N r : ℕ, 1 ≤ r → r < N →
      ∀ f : Slice N r → ℝ,
        matchingFiniteEntropy (fun S => f S ^ 2) ≤
          ((2 / Real.log 2) * Real.log
            (((N : ℝ) ^ 2) /
              ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
            (((N - 1 : ℕ) : ℝ) / 2) *
              matchingAllTranspositionDirichlet f := by
  intro N r hr hrN f
  have hN : 2 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hrpos : 0 < r := hr
  have hNrpos : 0 < N - r := by omega
  have hDenpos :
      0 < (r : ℝ) * ((N - r : ℕ) : ℝ) := by
    positivity
  have hNumpos : 0 < (N : ℝ) ^ 2 := by positivity
  have hr_le : (r : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.le_of_lt hrN)
  have hNr_le : ((N - r : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.sub_le N r)
  have hprod_le :
      (r : ℝ) * ((N - r : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hmul := mul_le_mul hr_le hNr_le
      (by positivity : 0 ≤ ((N - r : ℕ) : ℝ))
      (by positivity : 0 ≤ (N : ℝ))
    simpa [pow_two] using hmul
  have harg_ge :
      1 ≤ ((N : ℝ) ^ 2) /
        ((r : ℝ) * ((N - r : ℕ) : ℝ)) := by
    apply (le_div_iff₀ hDenpos).2
    simpa using hprod_le
  have hlog_nonneg :
      0 ≤ Real.log (((N : ℝ) ^ 2) /
        ((r : ℝ) * ((N - r : ℕ) : ℝ))) :=
    Real.log_nonneg harg_ge
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcoef :
      0 ≤ ((2 / Real.log 2) * Real.log
        (((N : ℝ) ^ 2) /
          ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
        (1 / (2 * (N : ℝ))) := by
    positivity
  have hgeneric := matchingSlice_logSobolev N r hr hrN
    (fun S : Slice N r => f S ^ 2) (fun S => sq_nonneg (f S))
  have hsum :
      (∑ a : Fin N, ∑ b : Fin N,
        if a < b then
          Probability.avg (fun S : Slice N r =>
            (Real.sqrt (f S ^ 2) -
              Real.sqrt (f (swapSlice (n := N) (r := r) a b S) ^ 2)) ^ 2)
        else 0) ≤
      ∑ a : Fin N, ∑ b : Fin N,
        if a < b then
          Probability.avg (fun S : Slice N r =>
            (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
        else 0 := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    by_cases hab : a < b
    · simp only [hab, ↓reduceIte]
      apply Probability.avg_le_avg
      intro S
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
      have h1 : |f S| -
          |f (swapSlice (n := N) (r := r) a b S)| ≤
          |f S - f (swapSlice (n := N) (r := r) a b S)| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 :
          |f (swapSlice (n := N) (r := r) a b S)| - |f S| ≤
            |f S - f (swapSlice (n := N) (r := r) a b S)| := by
        simpa [abs_sub_comm] using
          (abs_sub_abs_le_abs_sub
            (f (swapSlice (n := N) (r := r) a b S)) (f S))
      have h : abs (|f S| -
          |f (swapSlice (n := N) (r := r) a b S)|) ≤
          |f S - f (swapSlice (n := N) (r := r) a b S)| := by
        rw [abs_le]
        constructor <;> linarith
      have hs : abs (|f S| -
          |f (swapSlice (n := N) (r := r) a b S)|) ^ 2 ≤
          |f S - f (swapSlice (n := N) (r := r) a b S)| ^ 2 := by
        exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr h
      simpa only [sq_abs] using hs
    · simp [hab]
  have hdir := matchingAllTransposition_unorderedSwapSq_eq_dirichlet hN f
  calc
    matchingFiniteEntropy (fun S : Slice N r => f S ^ 2) ≤
        ((2 / Real.log 2) * Real.log
          (((N : ℝ) ^ 2) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
          (1 / (2 * (N : ℝ))) *
            (∑ a : Fin N, ∑ b : Fin N,
              if a < b then
                Probability.avg (fun S : Slice N r =>
                  (Real.sqrt (f S ^ 2) -
                    Real.sqrt (f (swapSlice (n := N) (r := r) a b S) ^ 2)) ^ 2)
              else 0) := hgeneric
    _ ≤ ((2 / Real.log 2) * Real.log
          (((N : ℝ) ^ 2) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
          (1 / (2 * (N : ℝ))) *
            (∑ a : Fin N, ∑ b : Fin N,
              if a < b then
                Probability.avg (fun S : Slice N r =>
                  (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
              else 0) := by
        exact mul_le_mul_of_nonneg_left hsum hcoef
    _ = ((2 / Real.log 2) * Real.log
          (((N : ℝ) ^ 2) /
            ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
          (((N - 1 : ℕ) : ℝ) / 2) *
            matchingAllTranspositionDirichlet f := by
      calc
        _ = ((2 / Real.log 2) * Real.log
            (((N : ℝ) ^ 2) /
              ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
            ((1 / (2 * (N : ℝ))) *
              (∑ a : Fin N, ∑ b : Fin N,
                if a < b then
                  Probability.avg (fun S : Slice N r =>
                    (f S - f (swapSlice (n := N) (r := r) a b S)) ^ 2)
                else 0)) := by ring
        _ = ((2 / Real.log 2) * Real.log
            (((N : ℝ) ^ 2) /
              ((r : ℝ) * ((N - r : ℕ) : ℝ)))) *
            (((N - 1 : ℕ) : ℝ) / 2) *
              matchingAllTranspositionDirichlet f := by
          rw [hdir]
          ring

/-- The Lee–Yau log-Sobolev inequality on the balanced slice in the all-transposition
normalization: there is `c > 0` with `Ent(f²) ≤ c ((2n - 1)/2) E(f)` for all `n ≥ 2` and all `f`
on `Slice (2 * n) n`. -/

theorem matchingAllTransposition_logSobolev
    : ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 2 ≤ n →
      ∀ f : Slice (2 * n) n → ℝ,
        matchingSliceEntropy (fun S => f S ^ 2) ≤
          c * (((2 * n - 1 : ℕ) : ℝ) / 2) *
            matchingAllTranspositionDirichlet f := by
  refine ⟨4, by norm_num, ?_⟩
  intro n hn f
  have h := matchingSlice_logSobolev_sq (2 * n) n (by omega) (by omega) f
  have hratio :
      (((2 * n : ℕ) : ℝ) ^ 2) /
          ((n : ℝ) * (((2 * n - n : ℕ) : ℝ))) = (4 : ℝ) := by
    norm_num [Nat.cast_sub (by omega : n ≤ 2 * n)]
    field_simp
    ring
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbalancedCoeff :
      (2 / Real.log 2) * Real.log (4 : ℝ) = (4 : ℝ) := by
    have hlog4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hpow : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    rw [hlog4eq]
    field_simp [ne_of_gt hlog2]
    ring
  rw [show matchingSliceEntropy (fun S => f S ^ 2) =
      matchingFiniteEntropy (fun S : Slice (2 * n) n => f S ^ 2) by rfl]
  rw [hratio, hbalancedCoeff] at h
  simpa using h

theorem matchingAllTransposition_logSobolev_four
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    matchingSliceEntropy (fun S => f S ^ 2) ≤
      4 * (((2 * n - 1 : ℕ) : ℝ) / 2) *
        matchingAllTranspositionDirichlet f := by
  have h := matchingSlice_logSobolev_sq (2 * n) n (by omega) (by omega) f
  have hratio :
      (((2 * n : ℕ) : ℝ) ^ 2) /
          ((n : ℝ) * (((2 * n - n : ℕ) : ℝ))) = (4 : ℝ) := by
    norm_num [Nat.cast_sub (by omega : n ≤ 2 * n)]
    field_simp
    ring
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hbalancedCoeff :
      (2 / Real.log 2) * Real.log (4 : ℝ) = (4 : ℝ) := by
    have hlog4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hpow : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    rw [hlog4eq]
    field_simp [ne_of_gt hlog2]
    ring
  rw [show matchingSliceEntropy (fun S => f S ^ 2) =
      matchingFiniteEntropy (fun S : Slice (2 * n) n => f S ^ 2) by rfl]
  rw [hratio, hbalancedCoeff] at h
  simpa using h

/-- The polarized Dirichlet form of the all-transposition walk:
`(2n (2n - 1))⁻¹ Σ_{a ≠ b} ½ E[(u S - u S^{(a b)}) (v S - v S^{(a b)})] = E[v (u - P u)]`, by
reversibility. This two-point symmetrization is used in Gross's argument. -/

theorem matchingAllTransposition_crossForm_swap
    {n : ℕ} (hn : 2 ≤ n)
    (u v : Slice (2 * n) n → ℝ) :
    (((((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
              (v S - v (swapSlice (n := 2 * n) (r := n) a b S))))) =
      Probability.avg (fun S : Slice (2 * n) n =>
        v S * (u S - matchingAllTranspositionOp u S)) := by
  classical
  let d : ℝ := ((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)
  have hd : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Nat.mul_ne_zero (by omega) (by omega))
  have havg_swap (a b : Fin (2 * n)) (g : Slice (2 * n) n → ℝ) :
      Probability.avg (fun S : Slice (2 * n) n =>
        g (swapSlice (n := 2 * n) (r := n) a b S)) = Probability.avg g := by
    let e : Equiv.Perm (Slice (2 * n) n) :=
      Equiv.ofBijective (swapSlice (n := 2 * n) (r := n) a b)
        (swapSlice_bijective (n := 2 * n) (r := n) a b)
    simpa [e] using _root_.Slice.avg_perm_invariant e g
  have hpair (a b : Fin (2 * n)) :
      (if a = b then 0 else
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
          (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
            (v S - v (swapSlice (n := 2 * n) (r := n) a b S)))) =
      (if a = b then 0 else
        Probability.avg (fun S : Slice (2 * n) n =>
          v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S)))) := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have huv :
          Probability.avg (fun S : Slice (2 * n) n =>
            (u (swapSlice (n := 2 * n) (r := n) a b S)) *
              (v (swapSlice (n := 2 * n) (r := n) a b S))) =
            Probability.avg (fun S : Slice (2 * n) n => u S * v S) := by
        simpa using havg_swap a b (fun S : Slice (2 * n) n => u S * v S)
      have huv' :
          Probability.avg (fun S : Slice (2 * n) n =>
            u (swapSlice (n := 2 * n) (r := n) a b S) * v S) =
            Probability.avg (fun S : Slice (2 * n) n =>
              u S * v (swapSlice (n := 2 * n) (r := n) a b S)) := by
        have h := havg_swap a b
          (fun S : Slice (2 * n) n =>
            u S * v (swapSlice (n := 2 * n) (r := n) a b S))
        have hfun :
            (fun S : Slice (2 * n) n =>
              u (swapSlice (n := 2 * n) (r := n) a b S) *
                v (swapSlice (n := 2 * n) (r := n) a b
                  (swapSlice (n := 2 * n) (r := n) a b S))) =
              (fun S : Slice (2 * n) n =>
                u (swapSlice (n := 2 * n) (r := n) a b S) * v S) := by
          funext S
          rw [_root_.Slice.YoungBasis.swapSlice_involutive]
        rw [hfun] at h
        exact h
      calc
        (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
              (v S - v (swapSlice (n := 2 * n) (r := n) a b S))) =
            (1 / 2 : ℝ) * (Probability.avg (fun S : Slice (2 * n) n => u S * v S) -
              Probability.avg (fun S : Slice (2 * n) n =>
                u S * v (swapSlice (n := 2 * n) (r := n) a b S)) -
              Probability.avg (fun S : Slice (2 * n) n =>
                u (swapSlice (n := 2 * n) (r := n) a b S) * v S) +
              Probability.avg (fun S : Slice (2 * n) n =>
                u (swapSlice (n := 2 * n) (r := n) a b S) *
                  v (swapSlice (n := 2 * n) (r := n) a b S))) := by
          have hexpand :
              (fun S : Slice (2 * n) n =>
              (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                (v S - v (swapSlice (n := 2 * n) (r := n) a b S))) =
              (fun S => u S * v S -
                u S * v (swapSlice (n := 2 * n) (r := n) a b S) -
                u (swapSlice (n := 2 * n) (r := n) a b S) * v S +
                u (swapSlice (n := 2 * n) (r := n) a b S) *
                  v (swapSlice (n := 2 * n) (r := n) a b S)) := by
            funext S
            ring
          rw [hexpand, Probability.avg_add, Probability.avg_sub, Probability.avg_sub]
      _ = Probability.avg (fun S : Slice (2 * n) n =>
            v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S))) := by
          rw [huv, huv']
          have hvu0 :
              Probability.avg (fun S : Slice (2 * n) n => v S * u S) =
                Probability.avg (fun S : Slice (2 * n) n => u S * v S) := by
            apply Probability.avg_eq_of_const
            intro S
            ring
          have hvu1 :
              Probability.avg (fun S : Slice (2 * n) n =>
                v S * u (swapSlice (n := 2 * n) (r := n) a b S)) =
                Probability.avg (fun S : Slice (2 * n) n =>
                  u S * v (swapSlice (n := 2 * n) (r := n) a b S)) := by
            calc
              Probability.avg (fun S : Slice (2 * n) n =>
                  v S * u (swapSlice (n := 2 * n) (r := n) a b S)) =
                  Probability.avg (fun S : Slice (2 * n) n =>
                    u (swapSlice (n := 2 * n) (r := n) a b S) * v S) := by
                      apply Probability.avg_eq_of_const
                      intro S
                      ring
              _ = Probability.avg (fun S : Slice (2 * n) n =>
                    u S * v (swapSlice (n := 2 * n) (r := n) a b S)) := huv'
          have hrhsfun :
              (fun S : Slice (2 * n) n =>
              v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S))) =
              (fun S => v S * u S -
                v S * u (swapSlice (n := 2 * n) (r := n) a b S)) := by
            funext S
            ring
          rw [hrhsfun, Probability.avg_sub, hvu0, hvu1]
          ring
  have hsum :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
              (v S - v (swapSlice (n := 2 * n) (r := n) a b S))) ) =
        (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n =>
            v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S)))) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    exact hpair a b
  have hinner (a : Fin (2 * n)) (c : ℝ) :
      (∑ b : Fin (2 * n), if a = b then 0 else c) =
        ((2 * n - 1 : ℕ) : ℝ) * c := by
    have hdiag :
        (∑ b : Fin (2 * n), if a = b then c else 0) = c := by
      rw [show (fun b : Fin (2 * n) => if a = b then c else 0) =
          (fun b => if b = a then c else 0) by
            funext b
            by_cases hab : a = b <;> simp [hab, eq_comm]]
      rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin (2 * n))) a]
      simp
    rw [show (∑ b : Fin (2 * n), if a = b then 0 else c) =
        ∑ b : Fin (2 * n), (c - if a = b then c else 0) by
          apply Finset.sum_congr rfl
          intro b hb
          by_cases hab : a = b <;> simp [hab]]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hdiag]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    norm_num [Nat.cast_mul]
    ring
  have hcount (g : Slice (2 * n) n → ℝ) :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        Probability.avg g) = d * Probability.avg g := by
    rw [show (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        Probability.avg g) =
        ∑ a : Fin (2 * n), ((2 * n - 1 : ℕ) : ℝ) * Probability.avg g by
          apply Finset.sum_congr rfl
          intro a ha
          exact hinner a (Probability.avg g)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [d, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    ring
  have hsum_v :
      Probability.avg (fun S : Slice (2 * n) n =>
        v S * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          u (swapSlice (n := 2 * n) (r := n) a b S)) =
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n =>
            v S * u (swapSlice (n := 2 * n) (r := n) a b S)) := by
    calc
          Probability.avg (fun S : Slice (2 * n) n =>
            v S * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              u (swapSlice (n := 2 * n) (r := n) a b S)) =
          Probability.avg (fun S : Slice (2 * n) n =>
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              v S * u (swapSlice (n := 2 * n) (r := n) a b S)) := by
            apply Probability.avg_eq_of_const
            intro S
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b <;> simp [hab]
      _ = ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            Probability.avg (fun S : Slice (2 * n) n =>
              v S * u (swapSlice (n := 2 * n) (r := n) a b S)) := by
            rw [Probability.avg_sum_comm]
            apply Finset.sum_congr rfl
            intro a ha
            rw [Probability.avg_sum_comm]
            apply Finset.sum_congr rfl
            intro b hb
            by_cases hab : a = b
            · subst b
              simp [Probability.avg]
            · simp [hab]
  have hsum_expand :
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
        Probability.avg (fun S : Slice (2 * n) n =>
          v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S)))) =
        d * Probability.avg (fun S : Slice (2 * n) n => v S * u S) -
          ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            Probability.avg (fun S : Slice (2 * n) n =>
              v S * u (swapSlice (n := 2 * n) (r := n) a b S)) := by
    have hpair' (a b : Fin (2 * n)) :
        (if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n =>
            v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S)))) =
        (if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n => v S * u S) -
            Probability.avg (fun S : Slice (2 * n) n =>
              v S * u (swapSlice (n := 2 * n) (r := n) a b S))) := by
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        rw [show (fun S : Slice (2 * n) n =>
            v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S))) =
            (fun S => v S * u S -
              v S * u (swapSlice (n := 2 * n) (r := n) a b S)) by
              funext S
              ring]
        rw [Probability.avg_sub]
    have hguard (a b : Fin (2 * n)) :
        (if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n => v S * u S) -
            Probability.avg (fun S : Slice (2 * n) n =>
              v S * u (swapSlice (n := 2 * n) (r := n) a b S))) =
        (if a = b then 0 else
          Probability.avg (fun S : Slice (2 * n) n => v S * u S)) -
          (if a = b then 0 else
            Probability.avg (fun S : Slice (2 * n) n =>
              v S * u (swapSlice (n := 2 * n) (r := n) a b S))) := by
      by_cases hab : a = b <;> simp [hab]
    simp_rw [hpair', hguard]
    simp_rw [Finset.sum_sub_distrib]
    rw [hcount]
  have hfinal :
      d⁻¹ *
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
              (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                (v S - v (swapSlice (n := 2 * n) (r := n) a b S)))) =
        Probability.avg (fun S : Slice (2 * n) n =>
          v S * (u S - d⁻¹ *
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              u (swapSlice (n := 2 * n) (r := n) a b S))) := by
    calc
      d⁻¹ *
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
              (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                (v S - v (swapSlice (n := 2 * n) (r := n) a b S)))) =
      d⁻¹ *
            (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              Probability.avg (fun S : Slice (2 * n) n =>
                v S * (u S - u (swapSlice (n := 2 * n) (r := n) a b S)))) := by
            rw [hsum]
      _ = d⁻¹ *
            (d * Probability.avg (fun S : Slice (2 * n) n => v S * u S) -
              ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                Probability.avg (fun S : Slice (2 * n) n =>
                  v S * u (swapSlice (n := 2 * n) (r := n) a b S))) := by
            rw [hsum_expand]
      _ = Probability.avg (fun S : Slice (2 * n) n =>
          v S * (u S - d⁻¹ *
            ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
              u (swapSlice (n := 2 * n) (r := n) a b S))) := by
            have hfun :
                (fun S : Slice (2 * n) n =>
                  v S * (u S - d⁻¹ *
                    ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                      u (swapSlice (n := 2 * n) (r := n) a b S))) =
                (fun S => v S * u S - d⁻¹ *
                  (v S * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                    u (swapSlice (n := 2 * n) (r := n) a b S))) := by
              funext S
              ring
            rw [hfun, Probability.avg_sub]
            rw [Probability.avg_mul_left, hsum_v]
            field_simp [hd]
  unfold matchingAllTranspositionOp matchingAllTranspositionSum
  simpa [d] using hfinal

/-- The Stroock–Varopoulos inequality for the all-transposition walk: for `q > 1` and `u > 0`,
`E(u^(q/2)) ≤ q² / (4 (q - 1)) · E[u^(q - 1) (u - P u)]`. This is the first step of Gross's
argument on the balanced slice. -/

theorem matchingAllTranspositionDirichlet_rpow_le
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q)
    (u : Slice (2 * n) n → ℝ) (hu : ∀ S, 0 < u S) :
    matchingAllTranspositionDirichlet (fun S => u S ^ (q / 2)) ≤
      (q ^ 2 / (4 * (q - 1))) *
        Probability.avg (fun S : Slice (2 * n) n =>
          u S ^ (q - 1) * (u S - matchingAllTranspositionOp u S)) := by
  classical
  have hN : 2 ≤ 2 * n := by omega
  have hcross := matchingAllTransposition_crossForm_swap hn
    u
    (fun S : Slice (2 * n) n => u S ^ (q - 1))
  rw [matchingAllTranspositionDirichlet_eq_orderedSwapSq hN]
  calc
    (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
              ((u S ^ (q / 2)) -
                (u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q / 2))) ^ 2)) ≤
        (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) *
          (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
            (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
              (q ^ 2 / (4 * (q - 1))) *
                (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                (u S ^ (q - 1) -
                  u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1)))) := by
          have hdpos : 0 ≤ (((2 * n : ℕ) * (2 * n - 1 : ℕ) : ℝ)⁻¹) := by
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hdpos
          apply Finset.sum_le_sum
          intro a ha
          apply Finset.sum_le_sum
          intro b hb
          by_cases hab : a = b
          · simp [hab]
          · simp only [hab, ↓reduceIte]
            apply mul_le_mul_of_nonneg_left
            · apply Probability.avg_le_avg
              intro S
              exact Boolean.Cube.twoPoint_pow_sq_le hq (hu S)
                (hu (swapSlice (n := 2 * n) (r := n) a b S))
            · norm_num
    _ = (q ^ 2 / (4 * (q - 1))) *
          Probability.avg (fun S : Slice (2 * n) n =>
            u S ^ (q - 1) * (u S - matchingAllTranspositionOp u S)) := by
          have hCavg (a b : Fin (2 * n)) :
              Probability.avg (fun S : Slice (2 * n) n =>
                (q ^ 2 / (4 * (q - 1))) *
                  (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                  (u S ^ (q - 1) -
                    u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1))) =
                (q ^ 2 / (4 * (q - 1))) *
                  Probability.avg (fun S : Slice (2 * n) n =>
                    (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                      (u S ^ (q - 1) -
                        u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1))) := by
            calc
              Probability.avg (fun S : Slice (2 * n) n =>
                  (q ^ 2 / (4 * (q - 1))) *
                    (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                    (u S ^ (q - 1) -
                      u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1))) =
                  Probability.avg (fun S : Slice (2 * n) n =>
                    (q ^ 2 / (4 * (q - 1))) *
                      ((u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                        (u S ^ (q - 1) -
                          u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1)))) := by
                apply Probability.avg_eq_of_const
                intro S
                ring
              _ = (q ^ 2 / (4 * (q - 1))) *
                  Probability.avg (fun S : Slice (2 * n) n =>
                    (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                      (u S ^ (q - 1) -
                        u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1))) := by
                rw [Probability.avg_mul_left]
          simp_rw [hCavg]
          let C : ℝ := q ^ 2 / (4 * (q - 1))
          let k : Fin (2 * n) → Fin (2 * n) → ℝ := fun a b =>
            Probability.avg (fun S : Slice (2 * n) n =>
              (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                (u S ^ (q - 1) -
                  u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1)))
          have hsum_C :
              (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                (1 / 2 : ℝ) * (C * k a b)) =
                C * (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                  (1 / 2 : ℝ) * k a b) := by
            calc
              (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                  (1 / 2 : ℝ) * (C * k a b)) =
                  ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
                    C * (if a = b then 0 else (1 / 2 : ℝ) * k a b) := by
                    apply Finset.sum_congr rfl
                    intro a ha
                    apply Finset.sum_congr rfl
                    intro b hb
                    by_cases hab : a = b <;> simp [hab]; ring
              _ = C * (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                  (1 / 2 : ℝ) * k a b) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro a ha
                    rw [Finset.mul_sum]
          have hsum_inline :
              (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                (1 / 2 : ℝ) *
                  ((q ^ 2 / (4 * (q - 1))) *
                    Probability.avg (fun S : Slice (2 * n) n =>
                      (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                        (u S ^ (q - 1) -
                          u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1))))) =
                (q ^ 2 / (4 * (q - 1))) *
                  (∑ a : Fin (2 * n), ∑ b : Fin (2 * n), if a = b then 0 else
                    (1 / 2 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
                      (u S - u (swapSlice (n := 2 * n) (r := n) a b S)) *
                        (u S ^ (q - 1) -
                          u (swapSlice (n := 2 * n) (r := n) a b S) ^ (q - 1)))) := by
            simpa [C, k] using hsum_C
          rw [hsum_inline]
          have hcrossC := congrArg
            (fun z : ℝ => (q ^ 2 / (4 * (q - 1))) * z) hcross
          simpa [Probability.avg_mul_left, mul_assoc, mul_left_comm, mul_comm] using hcrossC

theorem matchingAllTranspositionEntropy_rpow_le
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 < q)
    (u : Slice (2 * n) n → ℝ) (hu : ∀ S, 0 < u S) :
    matchingFiniteEntropy (fun S => u S ^ q) ≤
      (4 * (((2 * n - 1 : ℕ) : ℝ) / 2)) *
        (q ^ 2 / (4 * (q - 1))) *
          Probability.avg (fun S =>
            u S ^ (q - 1) * (u S - matchingAllTranspositionOp u S)) := by
  have hLS :
      matchingFiniteEntropy (fun S : Slice (2 * n) n => u S ^ q) ≤
        4 * (((2 * n - 1 : ℕ) : ℝ) / 2) *
          matchingAllTranspositionDirichlet
            (fun S : Slice (2 * n) n => u S ^ (q / 2)) := by
    have hLS' := matchingAllTransposition_logSobolev_four hn
      (fun S : Slice (2 * n) n => u S ^ (q / 2))
    have hpow :
        (fun S : Slice (2 * n) n => (u S ^ (q / 2)) ^ 2) =
          (fun S => u S ^ q) := by
      funext S
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (le_of_lt (hu S))]
      congr 1
      ring
    rw [show matchingSliceEntropy
        (fun S : Slice (2 * n) n => (u S ^ (q / 2)) ^ 2) =
          matchingFiniteEntropy
            (fun S : Slice (2 * n) n => (u S ^ (q / 2)) ^ 2) by rfl] at hLS'
    rw [hpow] at hLS'
    simpa using hLS'
  have hSV :=
    matchingAllTranspositionDirichlet_rpow_le hn hq u hu
  have hC : 0 ≤ 4 * (((2 * n - 1 : ℕ) : ℝ) / 2) := by
    positivity
  simpa [mul_assoc] using (le_trans hLS
    (mul_le_mul_of_nonneg_left hSV hC))

/-- The all-transposition walk `matchingAllTranspositionOp` as a linear map. -/
noncomputable def matchingAllTranspositionLinear
    {N r : ℕ} : (Slice N r → ℝ) →ₗ[ℝ] (Slice N r → ℝ) where
  toFun f S := matchingAllTranspositionOp f S
  map_add' := by
    intro f g
    ext S
    change ((N : ℝ) * (N - 1 : ℕ))⁻¹ *
        (∑ a : Fin N, ∑ b : Fin N, (if a = b then 0 else
          f (_root_.Slice.YoungBasis.swapSlice a b S) +
            g (_root_.Slice.YoungBasis.swapSlice a b S))) =
      ((N : ℝ) * (N - 1 : ℕ))⁻¹ *
          (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            f (_root_.Slice.YoungBasis.swapSlice a b S)) +
        ((N : ℝ) * (N - 1 : ℕ))⁻¹ *
          (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            g (_root_.Slice.YoungBasis.swapSlice a b S))
    have hsum :
        (∑ a : Fin N, ∑ b : Fin N, (if a = b then 0 else
            f (_root_.Slice.YoungBasis.swapSlice a b S) +
              g (_root_.Slice.YoungBasis.swapSlice a b S))) =
          (∑ a : Fin N, ∑ b : Fin N, (
            (if a = b then 0 else f (_root_.Slice.YoungBasis.swapSlice a b S)) +
              (if a = b then 0 else g (_root_.Slice.YoungBasis.swapSlice a b S)))) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b <;> simp [hab]
    rw [hsum]
    simp_rw [Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c f
    ext S
    change ((N : ℝ) * (N - 1 : ℕ))⁻¹ *
        (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          c * f (_root_.Slice.YoungBasis.swapSlice a b S)) =
      c * (((N : ℝ) * (N - 1 : ℕ))⁻¹ *
        (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
          f (_root_.Slice.YoungBasis.swapSlice a b S)))
    have hsum :
        (∑ a : Fin N, ∑ b : Fin N, if a = b then 0 else
            c * f (_root_.Slice.YoungBasis.swapSlice a b S)) =
          c * (∑ a : Fin N, ∑ b : Fin N,
            if a = b then 0 else f (_root_.Slice.YoungBasis.swapSlice a b S)) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hab : a = b <;> simp [hab]
    rw [hsum]
    ring

theorem matchingAllTranspositionLinear_balanced
    {n : ℕ} (hn : 2 ≤ n) :
    matchingAllTranspositionLinear (N := 2 * n) (r := n) =
      (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) • LinearMap.id +
        ((n : ℝ) / (2 * n - 1 : ℕ)) • markovOpLinear := by
  apply LinearMap.ext
  intro f
  funext S
  change matchingAllTranspositionOp f S = _
  rw [matchingAllTranspositionOp_balanced hn]
  simp [smul_eq_mul]

theorem matchingAllTranspositionLinear_degreeProj
    {n : ℕ} (hn : 2 ≤ n) (t : ℕ)
    (ht : t ≤ maxDeg (2 * n) n)
    (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionLinear (N := 2 * n) (r := n)
        (degreeProj t f) =
      fun S =>
        ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
          ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) *
          degreeProj t f S := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  have hmark : markovOpLinear (degreeProj t f) =
      fun S => lambdaDeg (2 * n) n t * degreeProj t f S := by
    exact _root_.Slice.Fourier.markovOp_degreeProj hn0 h2n t ht f
  ext S
  change matchingAllTranspositionOp (degreeProj t f) S = _
  rw [matchingAllTranspositionOp_balanced hn]
  have hmarkS : markovOp (degreeProj t f) S =
      lambdaDeg (2 * n) n t * degreeProj t f S := by
    change markovOpLinear (degreeProj t f) S = _
    exact congrFun hmark S
  rw [hmarkS]
  ring

theorem matchingAllTranspositionLinear_pow_degreeProj
    {n : ℕ} (hn : 2 ≤ n) (k t : ℕ)
    (ht : t ≤ maxDeg (2 * n) n)
    (f : Slice (2 * n) n → ℝ) :
    (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k)
        (degreeProj t f) =
      fun S =>
        ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
          ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
          degreeProj t f S := by
  let c : ℝ :=
    (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
      ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
  have hc : matchingAllTranspositionLinear (N := 2 * n) (r := n)
      (degreeProj t f) = fun S => c * degreeProj t f S := by
    exact matchingAllTranspositionLinear_degreeProj hn t ht f
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ']
      change matchingAllTranspositionLinear (N := 2 * n) (r := n)
          ((matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k)
            (degreeProj t f)) = _
      rw [ih]
      rw [show (fun S : Slice (2 * n) n => c ^ k * degreeProj t f S) =
          c ^ k • degreeProj t f by
        ext S
        simp [smul_eq_mul]]
      rw [map_smul, hc]
      ext S
      simp [c, pow_succ, smul_eq_mul]
      ring

theorem matchingAllTranspositionLinear_pow_decompose
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (f : Slice (2 * n) n → ℝ) :
    (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k) f =
      fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) +
          ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
          degreeProj t f S := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  let D := Finset.range (maxDeg (2 * n) n + 1)
  have hf := _root_.Slice.Fourier.degreeProj_complete hn0 h2n f
  have hsum :
      (fun S : Slice (2 * n) n =>
        ∑ t ∈ D, degreeProj t f S) =
        ∑ t ∈ D, degreeProj t f := by
    ext S
    simp [Finset.sum_apply]
  calc
    (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k) f =
        (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k)
          (fun S => ∑ t ∈ D, degreeProj t f S) := congrArg _ hf
    _ = (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k)
          (∑ t ∈ D, degreeProj t f) := by
      exact congrArg _ hsum
    _ = ∑ t ∈ D,
          (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k)
            (degreeProj t f) := by
      rw [map_sum]
    _ = fun S => ∑ t ∈ D,
          (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) +
            ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
            degreeProj t f S := by
      ext S
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro t ht
      have ht_le : t ≤ maxDeg (2 * n) n := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      exact congrFun
        (matchingAllTranspositionLinear_pow_degreeProj hn k t ht_le f) S

/-- The heat semigroup `e^(τ (P - I)) f = Σ_k e^(-τ) τ^k / k! · P^k f` of the all-transposition walk
`P` on the balanced slice. -/
noncomputable def matchingAllTranspositionHeat {n : ℕ} (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) : Slice (2 * n) n → ℝ :=
  fun S => ∑' k : ℕ,
    Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
      ((matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k) f S)

theorem matchingAllTranspositionHeat_degreeExpansion
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionHeat τ f =
      fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        Real.exp (τ * (
          ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
            ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) - 1)) *
          degreeProj t f S := by
  classical
  let D := Finset.range (maxDeg (2 * n) n + 1)
  apply funext
  intro S
  unfold matchingAllTranspositionHeat
  have hdecomp : ∀ k : ℕ,
      (matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k) f =
        fun S => ∑ t ∈ D,
          ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
            ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
            degreeProj t f S := by
    intro k
    exact matchingAllTranspositionLinear_pow_decompose hn k f
  rw [show (∑' k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((matchingAllTranspositionLinear (N := 2 * n) (r := n) ^ k) f S)) =
      ∑' k : ℕ, ∑ t ∈ D,
        Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          (((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
            ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
            degreeProj t f S) by
      apply tsum_congr
      intro k
      rw [hdecomp k]
      simp only
      rw [Finset.mul_sum]
      ]
  have hsum_summable : ∀ t ∈ D, Summable (fun k : ℕ =>
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        (((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
          ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) ^ k *
          degreeProj t f S)) := by
    intro t ht
    let c : ℝ :=
      (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
        ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
    have hbase : Summable (fun k : ℕ =>
        Real.exp (-τ) * ((τ * c) ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (τ * c)).mul_left (Real.exp (-τ))
    have hb := hbase.mul_right (degreeProj t f S)
    refine hb.congr ?_
    intro k
    dsimp [c]
    rw [mul_pow]
    ring
  rw [Summable.tsum_finsetSum hsum_summable]
  apply Finset.sum_congr rfl
  intro t ht
  let c : ℝ :=
    (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
      ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
  calc
    (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        (c ^ k * degreeProj t f S)) =
        ∑' k : ℕ, (Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) * c ^ k) *
          degreeProj t f S := by
      apply tsum_congr
      intro k
      ring
    _ = (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) * c ^ k) *
          degreeProj t f S := tsum_mul_right
    _ = Real.exp (τ * (c - 1)) * degreeProj t f S := by
      rw [matchingPoissonHeat_poissonScalar]
    _ = Real.exp (τ * (
          ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
            ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t) - 1)) *
          degreeProj t f S := by
      rfl

theorem matchingAllTranspositionHeat_zero
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionHeat 0 f = f := by
  rw [matchingAllTranspositionHeat_degreeExpansion hn 0 f]
  have hcomplete := _root_.Slice.Fourier.degreeProj_complete
    (n := 2 * n) (m := n) (by omega) (by omega) f
  funext S
  simp only [zero_mul, Real.exp_zero, one_mul]
  rw [← congrFun hcomplete S]

theorem hasDerivAt_matchingAllTranspositionHeat_degreeExpansion
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) (S : Slice (2 * n) n) :
    HasDerivAt (fun s => matchingAllTranspositionHeat s f S)
      (∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) +
          (n : ℝ) / (2 * n - 1 : ℕ) * lambdaDeg (2 * n) n t - 1) *
          Real.exp (τ * (
            (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) +
              (n : ℝ) / (2 * n - 1 : ℕ) * lambdaDeg (2 * n) n t) - 1)) *
          degreeProj t f S) τ := by
  let D := Finset.range (maxDeg (2 * n) n + 1)
  let c : ℕ → ℝ := fun t =>
    (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
      ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
  have hfun :
      (fun s => matchingAllTranspositionHeat s f S) =
        (fun s => ∑ t ∈ D, Real.exp (s * (c t - 1)) * degreeProj t f S) := by
    funext s
    rw [matchingAllTranspositionHeat_degreeExpansion hn s f]
  have hsum : HasDerivAt
      (fun s : ℝ => ∑ t ∈ D, Real.exp (s * (c t - 1)) * degreeProj t f S)
      (∑ t ∈ D, (c t - 1) * Real.exp (τ * (c t - 1)) * degreeProj t f S) τ := by
    classical
    simpa using
      (HasDerivAt.fun_sum (u := D)
        (A := fun t : ℕ => fun s : ℝ =>
          Real.exp (s * (c t - 1)) * degreeProj t f S)
        (A' := fun t : ℕ =>
          (c t - 1) * Real.exp (τ * (c t - 1)) * degreeProj t f S)
        (x := τ) (by
          intro t ht
          have hlin : HasDerivAt (fun s : ℝ => s * (c t - 1)) (c t - 1) τ := by
            simpa using (hasDerivAt_id τ).mul_const (c t - 1)
          have hmul (a b e : ℝ) : (a * b) * e = b * a * e := by ring
          rw [← hmul]
          exact hlin.exp.mul_const (degreeProj t f S)))
  rw [hfun]
  exact hsum

theorem matchingAllTranspositionHeat_op_degreeExpansion
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionOp (matchingAllTranspositionHeat τ f) =
      fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        ((((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
          (n : ℝ) / (2 * n - 1 : ℕ) * lambdaDeg (2 * n) n t) *
          Real.exp (τ * (
            (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ) +
              (n : ℝ) / (2 * n - 1 : ℕ) * lambdaDeg (2 * n) n t) - 1)) *
          degreeProj t f S := by
  classical
  let D := Finset.range (maxDeg (2 * n) n + 1)
  let c : ℕ → ℝ := fun t =>
    (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
      ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
  have hheat :
      matchingAllTranspositionHeat τ f =
        fun S => ∑ t ∈ D, Real.exp (τ * (c t - 1)) * degreeProj t f S := by
    simpa [D, c] using matchingAllTranspositionHeat_degreeExpansion hn τ f
  rw [hheat]
  change matchingAllTranspositionLinear (N := 2 * n) (r := n)
      (fun S => ∑ t ∈ D, Real.exp (τ * (c t - 1)) * degreeProj t f S) =
      _
  rw [show (fun S : Slice (2 * n) n =>
      ∑ t ∈ D, Real.exp (τ * (c t - 1)) * degreeProj t f S) =
        ∑ t ∈ D, (fun S => Real.exp (τ * (c t - 1)) * degreeProj t f S) by
    ext S
    simp [Finset.sum_apply]]
  rw [map_sum]
  funext S
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t ht
  have ht_le : t ≤ maxDeg (2 * n) n := by
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hscalar :
      (fun S : Slice (2 * n) n => Real.exp (τ * (c t - 1)) * degreeProj t f S) =
        Real.exp (τ * (c t - 1)) • degreeProj t f := by
    ext S
    simp [smul_eq_mul]
  rw [hscalar, map_smul, matchingAllTranspositionLinear_degreeProj hn t ht_le f]
  simp only [Pi.smul_apply, smul_eq_mul]
  dsimp [c]
  ring

theorem hasDerivAt_matchingAllTranspositionHeat_generator
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) (S : Slice (2 * n) n) :
    HasDerivAt (fun s => matchingAllTranspositionHeat s f S)
      (matchingAllTranspositionOp (matchingAllTranspositionHeat τ f) S -
        matchingAllTranspositionHeat τ f S) τ := by
  classical
  let D := Finset.range (maxDeg (2 * n) n + 1)
  let c : ℕ → ℝ := fun t =>
    (((n - 1 : ℕ) : ℝ) / (2 * n - 1 : ℕ)) +
      ((n : ℝ) / (2 * n - 1 : ℕ)) * lambdaDeg (2 * n) n t
  have hderiv := hasDerivAt_matchingAllTranspositionHeat_degreeExpansion hn τ f S
  have hderiv' : HasDerivAt (fun s => matchingAllTranspositionHeat s f S)
      (∑ t ∈ D, (c t - 1) * Real.exp (τ * (c t - 1)) * degreeProj t f S) τ := by
    simpa [D, c] using hderiv
  have hop := matchingAllTranspositionHeat_op_degreeExpansion hn τ f
  have hheat := matchingAllTranspositionHeat_degreeExpansion hn τ f
  have hcoef :
      (∑ t ∈ D, (c t - 1) * Real.exp (τ * (c t - 1)) * degreeProj t f S) =
        (∑ t ∈ D, c t * Real.exp (τ * (c t - 1)) * degreeProj t f S) -
          ∑ t ∈ D, Real.exp (τ * (c t - 1)) * degreeProj t f S := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    ring
  rw [congrFun hop S, congrFun hheat S]
  convert hderiv' using 1
  rw [hcoef]

theorem matchingPoissonHeat_degreeExpansion
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) :
    matchingPoissonHeat τ f =
      fun S => ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        Real.exp (τ * (lambdaDeg (2 * n) n t - 1)) *
          degreeProj t f S := by
  classical
  let D := Finset.range (maxDeg (2 * n) n + 1)
  apply funext
  intro S
  unfold matchingPoissonHeat
  have hdecomp : ∀ k : ℕ,
      (markovOpLinear ^ k) f =
        fun S => ∑ t ∈ D,
          (lambdaDeg (2 * n) n t) ^ k * degreeProj t f S := by
    intro k
    exact matchingPoissonHeat_markovPow_decompose hn k f
  rw [show (∑' k : ℕ,
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((markovOpLinear ^ k) f S)) =
      ∑' k : ℕ, ∑ t ∈ D,
        Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S) by
      apply tsum_congr
      intro k
      rw [hdecomp k]
      simp only
      rw [Finset.mul_sum]
      ]
  have hsum_summable : ∀ t ∈ D, Summable (fun k : ℕ =>
      Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S)) := by
    intro t ht
    have hbase : Summable (fun k : ℕ =>
        Real.exp (-τ) * ((τ * lambdaDeg (2 * n) n t) ^ k /
          (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial
        (τ * lambdaDeg (2 * n) n t)).mul_left (Real.exp (-τ))
    have hb := hbase.mul_right (degreeProj t f S)
    refine hb.congr ?_
    intro k
    rw [mul_pow]
    ring
  rw [Summable.tsum_finsetSum hsum_summable]
  apply Finset.sum_congr rfl
  intro t ht
  calc
    (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
        ((lambdaDeg (2 * n) n t) ^ k * degreeProj t f S)) =
        ∑' k : ℕ, (Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          (lambdaDeg (2 * n) n t) ^ k) * degreeProj t f S := by
      apply tsum_congr
      intro k
      ring
    _ = (∑' k : ℕ, Real.exp (-τ) * (τ ^ k / (k.factorial : ℝ)) *
          (lambdaDeg (2 * n) n t) ^ k) * degreeProj t f S := tsum_mul_right
    _ = Real.exp (τ * (lambdaDeg (2 * n) n t - 1)) * degreeProj t f S := by
      rw [matchingPoissonHeat_poissonScalar]

theorem matchingAllTranspositionHeat_eq_matchingPoissonHeat
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (f : Slice (2 * n) n → ℝ) :
    matchingAllTranspositionHeat τ f =
      matchingPoissonHeat ((n : ℝ) / (2 * n - 1 : ℕ) * τ) f := by
  rw [matchingAllTranspositionHeat_degreeExpansion hn τ f]
  rw [matchingPoissonHeat_degreeExpansion hn
    ((n : ℝ) / (2 * n - 1 : ℕ) * τ) f]
  funext S
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  have hn1 : 1 ≤ n := by omega
  have h2n1 : 1 ≤ 2 * n := by omega
  have hden_nat : 2 * n - 1 ≠ 0 := by omega
  have hden : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hden_nat
  rw [Nat.cast_sub h2n1] at hden
  rw [Nat.cast_sub hn1, Nat.cast_sub h2n1]
  congr 1
  field_simp [hden]
  norm_num [Nat.cast_mul]; ring

theorem matchingPoissonHeat_add
    {n : ℕ} (hn : 2 ≤ n) (τ : ℝ)
    (u v : Slice (2 * n) n → ℝ) :
    matchingPoissonHeat τ (u + v) =
      matchingPoissonHeat τ u + matchingPoissonHeat τ v := by
  rw [matchingPoissonHeat_degreeExpansion hn τ (u + v),
    matchingPoissonHeat_degreeExpansion hn τ u,
    matchingPoissonHeat_degreeExpansion hn τ v]
  funext S
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  rw [degreeProj_map_add]
  simp only [Pi.add_apply]
  ring

theorem matchingPoissonHeat_abs_le
    {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Slice (2 * n) n → ℝ) :
    ∀ S, |matchingPoissonHeat τ f S| ≤
      matchingPoissonHeat τ (fun T => |f T|) S := by
  intro S
  have hu_nonneg : ∀ T, 0 ≤ |f T| - f T := by
    intro T
    linarith [le_abs_self (f T)]
  have hv_nonneg : ∀ T, 0 ≤ f T + |f T| := by
    intro T
    linarith [neg_abs_le (f T)]
  have hupper_heat := matchingPoissonHeat_nonneg hn hτ
    (fun T => |f T| - f T) hu_nonneg S
  have hupper_eq :
      matchingPoissonHeat τ (fun T => |f T|) S =
        matchingPoissonHeat τ f S +
          matchingPoissonHeat τ (fun T => |f T| - f T) S := by
    calc
      matchingPoissonHeat τ (fun T => |f T|) S =
          matchingPoissonHeat τ (f + (fun T => |f T| - f T)) S := by
            congr 1
            funext T
            dsimp
            ring
      _ = (matchingPoissonHeat τ f +
            matchingPoissonHeat τ (fun T => |f T| - f T)) S := by
            exact congrFun (matchingPoissonHeat_add hn τ f
              (fun T => |f T| - f T)) S
      _ = matchingPoissonHeat τ f S +
            matchingPoissonHeat τ (fun T => |f T| - f T) S := by
            rfl
  have hupper : matchingPoissonHeat τ f S ≤
      matchingPoissonHeat τ (fun T => |f T|) S := by
    nlinarith [hupper_heat, hupper_eq]
  have hlower_heat := matchingPoissonHeat_nonneg hn hτ
    (fun T => f T + |f T|) hv_nonneg S
  have hlower_eq :
      matchingPoissonHeat τ (fun T => f T + |f T|) S =
        matchingPoissonHeat τ f S +
          matchingPoissonHeat τ (fun T => |f T|) S := by
    calc
      matchingPoissonHeat τ (fun T => f T + |f T|) S =
          matchingPoissonHeat τ (f + (fun T => |f T|)) S := by
            congr 1
      _ = (matchingPoissonHeat τ f +
            matchingPoissonHeat τ (fun T => |f T|)) S := by
            exact congrFun (matchingPoissonHeat_add hn τ f
              (fun T => |f T|)) S
      _ = matchingPoissonHeat τ f S +
            matchingPoissonHeat τ (fun T => |f T|) S := by
            rfl
  have hlower : -matchingPoissonHeat τ (fun T => |f T|) S ≤
      matchingPoissonHeat τ f S := by
    nlinarith [hlower_heat, hlower_eq]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- The exponent `q(τ) = 1 + e^(2τ/(2n - 1))` in Gross's argument, with `q(0) = 2`. -/
noncomputable def matchingAllTranspositionGrossQ
    {n : ℕ} (τ : ℝ) : ℝ :=
  1 + Real.exp (τ * (2 / (2 * n - 1 : ℕ)))

/-- The regularized heat flow `H_τ f + ε`. -/
noncomputable def matchingAllTranspositionUε
    {n : ℕ} (τ ε : ℝ) (f : Slice (2 * n) n → ℝ) :
    Slice (2 * n) n → ℝ :=
  fun S => matchingAllTranspositionHeat τ f S + ε

/-- `A(τ) = E[(H_τ f + ε)^q(τ)]`, with `q(τ) = matchingAllTranspositionGrossQ τ`. -/
noncomputable def matchingAllTranspositionAε
    {n : ℕ} (τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε τ ε f S ^
      matchingAllTranspositionGrossQ (n := n) τ)

/-- `Φ(τ) = log A(τ) / q(τ)`, the logarithm of the `q(τ)`-norm of `H_τ f + ε`. -/
noncomputable def matchingAllTranspositionΦε
    {n : ℕ} (τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Real.log (matchingAllTranspositionAε τ ε f) /
    matchingAllTranspositionGrossQ (n := n) τ

/-- The exponent `q_p(τ) = 1 + (p - 1) e^(2τ/(2n - 1))` in Gross's argument started at `p`. -/
noncomputable def matchingAllTranspositionGrossQp
    {n : ℕ} (p τ : ℝ) : ℝ :=
  1 + (p - 1) * Real.exp (τ * (2 / (2 * n - 1 : ℕ)))

/-- `A_p(τ) = E[(H_τ f + ε)^q_p(τ)]`, with `q_p(τ) = matchingAllTranspositionGrossQp p τ`. -/
noncomputable def matchingAllTranspositionAεp
    {n : ℕ} (p τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε τ ε f S ^
      matchingAllTranspositionGrossQp (n := n) p τ)

/-- `Φ_p(τ) = log A_p(τ) / q_p(τ)`, the logarithm of the `q_p(τ)`-norm of `H_τ f + ε`. -/
noncomputable def matchingAllTranspositionΦεp
    {n : ℕ} (p τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Real.log (matchingAllTranspositionAεp p τ ε f) /
    matchingAllTranspositionGrossQp (n := n) p τ

theorem hasDerivAt_matchingAllTranspositionGrossQp
    {n : ℕ} (p τ : ℝ) :
    HasDerivAt (matchingAllTranspositionGrossQp (n := n) p)
      ((2 / (2 * n - 1 : ℕ)) *
        (matchingAllTranspositionGrossQp (n := n) p τ - 1)) τ := by
  let c : ℝ := 2 / (2 * n - 1 : ℕ)
  have hfun :
      matchingAllTranspositionGrossQp (n := n) p =
        fun s : ℝ => 1 + (p - 1) * Real.exp (s * c) := by
    funext s
    simp [matchingAllTranspositionGrossQp, c]
  rw [hfun]
  have hcoef :
      (2 / (2 * n - 1 : ℕ)) *
          ((fun s : ℝ => 1 + (p - 1) * Real.exp (s * c)) τ - 1) =
        (p - 1) * (Real.exp (τ * c) * c) := by
    simp [c]
    ring
  rw [hcoef]
  have hlin : HasDerivAt (fun s : ℝ => s * c) c τ := by
    simpa using (hasDerivAt_id τ).mul_const c
  have hexp :
      HasDerivAt (fun s : ℝ => Real.exp (s * c))
        (Real.exp (τ * c) * c) τ := by
    exact (Real.hasDerivAt_exp (τ * c)).comp τ hlin
  have hmul :
      HasDerivAt (fun s : ℝ => (p - 1) * Real.exp (s * c))
        ((p - 1) * (Real.exp (τ * c) * c)) τ := by
    exact hexp.const_mul (p - 1)
  simpa using hmul.const_add 1

theorem hasDerivAt_matchingAllTranspositionGrossQ
    {n : ℕ} (τ : ℝ) :
    HasDerivAt (matchingAllTranspositionGrossQ (n := n))
      ((2 / (2 * n - 1 : ℕ)) *
        (matchingAllTranspositionGrossQ (n := n) τ - 1)) τ := by
  let c : ℝ := 2 / (2 * n - 1 : ℕ)
  have hfun :
      matchingAllTranspositionGrossQ (n := n) =
        fun s : ℝ => 1 + Real.exp (s * c) := by
    funext s
    simp [matchingAllTranspositionGrossQ, c]
  rw [hfun]
  have hcoef :
      (2 / (2 * n - 1 : ℕ)) *
          ((fun s : ℝ => 1 + Real.exp (s * c)) τ - 1) =
        c * Real.exp (τ * c) := by
    simp [c]
  rw [hcoef]
  have hlin : HasDerivAt (fun s : ℝ => s * c) c τ := by
    simpa using (hasDerivAt_id τ).mul_const c
  have hexp :
      HasDerivAt (fun s : ℝ => Real.exp (s * c))
        (Real.exp (τ * c) * c) τ := by
    exact (Real.hasDerivAt_exp (τ * c)).comp τ hlin
  simpa [mul_comm] using hexp.const_add 1

theorem matchingAllTranspositionHeat_regularized_pos
    {n : ℕ} (hn : 2 ≤ n) {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε)
    (f : Slice (2 * n) n → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 < matchingAllTranspositionUε τ ε f S := by
  have hscale : 0 ≤ (n : ℝ) / (2 * n - 1 : ℕ) * τ := by
    positivity
  have hpoisson :
      ∀ S, 0 ≤ matchingPoissonHeat ((n : ℝ) / (2 * n - 1 : ℕ) * τ) f S :=
    matchingPoissonHeat_nonneg hn hscale f hf
  have hheat := matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ f
  intro S
  rw [matchingAllTranspositionUε]
  rw [congrFun hheat S]
  exact add_pos_of_nonneg_of_pos (hpoisson S) hε

theorem matchingAllTranspositionAε_pos
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    0 < matchingAllTranspositionAε t ε f := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hUpos := matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  let S₀ : Slice (2 * n) n := Classical.choice hSliceNonempty
  have hS₀ : S₀ ∈ (Finset.univ : Finset (Slice (2 * n) n)) := by simp
  have hterm_pos :
      matchingAllTranspositionUε t ε f S₀ ^
          matchingAllTranspositionGrossQ (n := n) t > 0 :=
    Real.rpow_pos_of_pos (hUpos S₀) _
  have hterm_nonneg :
      ∀ S : Slice (2 * n) n,
        0 ≤ matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQ (n := n) t := by
    intro S
    exact le_of_lt (Real.rpow_pos_of_pos (hUpos S) _)
  have hle :
      matchingAllTranspositionUε t ε f S₀ ^
            matchingAllTranspositionGrossQ (n := n) t ≤
        (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t) := by
    simpa using (Finset.single_le_sum
      (s := (Finset.univ : Finset (Slice (2 * n) n)))
      (f := fun S : Slice (2 * n) n =>
        matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQ (n := n) t)
      (by intro S _hS; exact hterm_nonneg S) hS₀)
  have hsum_pos :
      0 < (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
        matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQ (n := n) t) :=
    lt_of_lt_of_le hterm_pos hle
  have hcard_pos : 0 < (Fintype.card (Slice (2 * n) n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold matchingAllTranspositionAε Probability.avg
  exact div_pos hsum_pos hcard_pos

theorem matchingAllTranspositionAεp_pos
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    0 < matchingAllTranspositionAεp p t ε f := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hUpos := matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  let S₀ : Slice (2 * n) n := Classical.choice hSliceNonempty
  have hS₀ : S₀ ∈ (Finset.univ : Finset (Slice (2 * n) n)) := by simp
  have hterm_pos :
      matchingAllTranspositionUε t ε f S₀ ^
          matchingAllTranspositionGrossQp (n := n) p t > 0 :=
    Real.rpow_pos_of_pos (hUpos S₀) _
  have hterm_nonneg :
      ∀ S : Slice (2 * n) n,
        0 ≤ matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQp (n := n) p t := by
    intro S
    exact le_of_lt (Real.rpow_pos_of_pos (hUpos S) _)
  have hle :
      matchingAllTranspositionUε t ε f S₀ ^
            matchingAllTranspositionGrossQp (n := n) p t ≤
        (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQp (n := n) p t) := by
    simpa using (Finset.single_le_sum
      (s := (Finset.univ : Finset (Slice (2 * n) n)))
      (f := fun S : Slice (2 * n) n =>
        matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQp (n := n) p t)
      (by intro S _hS; exact hterm_nonneg S) hS₀)
  have hsum_pos :
      0 < (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
        matchingAllTranspositionUε t ε f S ^
          matchingAllTranspositionGrossQp (n := n) p t) :=
    lt_of_lt_of_le hterm_pos hle
  have hcard_pos : 0 < (Fintype.card (Slice (2 * n) n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold matchingAllTranspositionAεp Probability.avg
  exact div_pos hsum_pos hcard_pos

theorem hasDerivAt_matchingAllTranspositionAε
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    HasDerivAt (fun s => matchingAllTranspositionAε s ε f)
      (Probability.avg (fun S : Slice (2 * n) n =>
        (matchingAllTranspositionOp
            (matchingAllTranspositionUε t ε f) S -
          matchingAllTranspositionUε t ε f S) *
            matchingAllTranspositionGrossQ (n := n) t *
            matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQ (n := n) t - 1)
          + (2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQ (n := n) t - 1) *
            matchingAllTranspositionUε t ε f S ^
              matchingAllTranspositionGrossQ (n := n) t *
            Real.log (matchingAllTranspositionUε t ε f S))) t := by
  classical
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hq :
      HasDerivAt (matchingAllTranspositionGrossQ (n := n))
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) t :=
    hasDerivAt_matchingAllTranspositionGrossQ t
  have hconst :
      matchingAllTranspositionOp (N := 2 * n) (r := n)
          (fun _ : Slice (2 * n) n => ε) =
        fun _ => ε := by
    funext S
    rw [matchingAllTranspositionOp_balanced hn (fun _ => ε) S]
    have hmark := _root_.Slice.markovOp_preserves_constants (n := 2 * n) (r := n)
      (by omega) (by omega) ε
    rw [congrFun hmark S]
    have hn1 : 1 ≤ n := by omega
    have hden_nat : 2 * n - 1 ≠ 0 := by omega
    have hden : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast hden_nat
    rw [Nat.cast_sub hn1]
    field_simp [hden]
    have hsub :
        ((2 * n - 1 : ℕ) : ℝ) = (n : ℝ) * 2 - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      norm_num [Nat.cast_mul]
      ring
    rw [hsub]
    ring
  have hgenfun :
      matchingAllTranspositionOp (N := 2 * n) (r := n)
          (matchingAllTranspositionUε t ε f) =
        fun S => matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S + ε := by
    funext S
    change matchingAllTranspositionLinear (N := 2 * n) (r := n)
        (matchingAllTranspositionUε t ε f) S = _
    have hfun :
        matchingAllTranspositionUε t ε f =
          (matchingAllTranspositionHeat t f) + (fun _ => ε) := by
      funext S
      rfl
    rw [hfun, map_add]
    change matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S +
        matchingAllTranspositionOp (fun _ : Slice (2 * n) n => ε) S = _
    rw [congrFun hconst S]
  have hpoint :
      ∀ S : Slice (2 * n) n,
        HasDerivAt
          (fun s => matchingAllTranspositionUε s ε f S ^
            matchingAllTranspositionGrossQ (n := n) s)
          ((matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) *
              matchingAllTranspositionGrossQ (n := n) t *
              matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQ (n := n) t - 1)
            + (2 / (2 * n - 1 : ℕ)) *
              (matchingAllTranspositionGrossQ (n := n) t - 1) *
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQ (n := n) t *
              Real.log (matchingAllTranspositionUε t ε f S)) t := by
    intro S
    have hsem :
        HasDerivAt (fun s => matchingAllTranspositionHeat s f S)
          (matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S) t :=
      hasDerivAt_matchingAllTranspositionHeat_generator hn t f S
    have hadd :
        HasDerivAt (fun s => matchingAllTranspositionHeat s f S + ε)
          (matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S) t :=
      hsem.add_const ε
    have hgenx :
        matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S =
          matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S := by
      rw [congrFun hgenfun S]
      simp [matchingAllTranspositionUε]
    have hu' :
        HasDerivAt (fun s => matchingAllTranspositionUε s ε f S)
          (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) t := by
      simpa [matchingAllTranspositionUε, hgenx] using hadd
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
      (hu'.rpow hq (hu S))
  unfold matchingAllTranspositionAε
  unfold Probability.avg
  have hsum :
      HasDerivAt
          (fun s => (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            matchingAllTranspositionUε s ε f S ^
              matchingAllTranspositionGrossQ (n := n) s))
          ((Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
              matchingAllTranspositionUε t ε f S) *
                matchingAllTranspositionGrossQ (n := n) t *
                matchingAllTranspositionUε t ε f S ^
                  (matchingAllTranspositionGrossQ (n := n) t - 1)
              + (2 / (2 * n - 1 : ℕ)) *
                (matchingAllTranspositionGrossQ (n := n) t - 1) *
                matchingAllTranspositionUε t ε f S ^
                  matchingAllTranspositionGrossQ (n := n) t *
                Real.log (matchingAllTranspositionUε t ε f S))) t := by
    simpa using
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Slice (2 * n) n)))
        (A := fun S : Slice (2 * n) n => fun s =>
          matchingAllTranspositionUε s ε f S ^
            matchingAllTranspositionGrossQ (n := n) s)
        (A' := fun S : Slice (2 * n) n =>
          (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) *
              matchingAllTranspositionGrossQ (n := n) t *
              matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQ (n := n) t - 1)
            + (2 / (2 * n - 1 : ℕ)) *
              (matchingAllTranspositionGrossQ (n := n) t - 1) *
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQ (n := n) t *
              Real.log (matchingAllTranspositionUε t ε f S))
        (x := t) (by intro S _hS; simpa using hpoint S))
  simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hsum.const_mul ((1 : ℝ) / (Fintype.card (Slice (2 * n) n)))

theorem hasDerivAt_matchingAllTranspositionAεp
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    HasDerivAt (fun s => matchingAllTranspositionAεp p s ε f)
      (Probability.avg (fun S : Slice (2 * n) n =>
        (matchingAllTranspositionOp
            (matchingAllTranspositionUε t ε f) S -
          matchingAllTranspositionUε t ε f S) *
            matchingAllTranspositionGrossQp (n := n) p t *
            matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQp (n := n) p t - 1)
          + (2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQp (n := n) p t - 1) *
            matchingAllTranspositionUε t ε f S ^
              matchingAllTranspositionGrossQp (n := n) p t *
            Real.log (matchingAllTranspositionUε t ε f S))) t := by
  classical
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hq :
      HasDerivAt (matchingAllTranspositionGrossQp (n := n) p)
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) t :=
    hasDerivAt_matchingAllTranspositionGrossQp p t
  have hconst :
      matchingAllTranspositionOp (N := 2 * n) (r := n)
          (fun _ : Slice (2 * n) n => ε) =
        fun _ => ε := by
    funext S
    rw [matchingAllTranspositionOp_balanced hn (fun _ => ε) S]
    have hmark := _root_.Slice.markovOp_preserves_constants (n := 2 * n) (r := n)
      (by omega) (by omega) ε
    rw [congrFun hmark S]
    have hn1 : 1 ≤ n := by omega
    have hden_nat : 2 * n - 1 ≠ 0 := by omega
    have hden : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast hden_nat
    rw [Nat.cast_sub hn1]
    field_simp [hden]
    have hsub :
        ((2 * n - 1 : ℕ) : ℝ) = (n : ℝ) * 2 - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      norm_num [Nat.cast_mul]
      ring
    rw [hsub]
    ring
  have hgenfun :
      matchingAllTranspositionOp (N := 2 * n) (r := n)
          (matchingAllTranspositionUε t ε f) =
        fun S => matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S + ε := by
    funext S
    change matchingAllTranspositionLinear (N := 2 * n) (r := n)
        (matchingAllTranspositionUε t ε f) S = _
    have hfun :
        matchingAllTranspositionUε t ε f =
          (matchingAllTranspositionHeat t f) + (fun _ => ε) := by
      funext S
      rfl
    rw [hfun, map_add]
    change matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S +
        matchingAllTranspositionOp (fun _ : Slice (2 * n) n => ε) S = _
    rw [congrFun hconst S]
  have hpoint :
      ∀ S : Slice (2 * n) n,
        HasDerivAt
          (fun s => matchingAllTranspositionUε s ε f S ^
            matchingAllTranspositionGrossQp (n := n) p s)
          ((matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) *
              matchingAllTranspositionGrossQp (n := n) p t *
              matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQp (n := n) p t - 1)
            + (2 / (2 * n - 1 : ℕ)) *
              (matchingAllTranspositionGrossQp (n := n) p t - 1) *
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQp (n := n) p t *
              Real.log (matchingAllTranspositionUε t ε f S)) t := by
    intro S
    have hsem :
        HasDerivAt (fun s => matchingAllTranspositionHeat s f S)
          (matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S) t :=
      hasDerivAt_matchingAllTranspositionHeat_generator hn t f S
    have hadd :
        HasDerivAt (fun s => matchingAllTranspositionHeat s f S + ε)
          (matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S) t :=
      hsem.add_const ε
    have hgenx :
        matchingAllTranspositionOp (matchingAllTranspositionHeat t f) S -
            matchingAllTranspositionHeat t f S =
          matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S := by
      rw [congrFun hgenfun S]
      simp [matchingAllTranspositionUε]
    have hu' :
        HasDerivAt (fun s => matchingAllTranspositionUε s ε f S)
          (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) t := by
      simpa [matchingAllTranspositionUε, hgenx] using hadd
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using
      (hu'.rpow hq (hu S))
  unfold matchingAllTranspositionAεp
  unfold Probability.avg
  have hsum :
      HasDerivAt
          (fun s => (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            matchingAllTranspositionUε s ε f S ^
              matchingAllTranspositionGrossQp (n := n) p s))
          ((Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
              matchingAllTranspositionUε t ε f S) *
                matchingAllTranspositionGrossQp (n := n) p t *
                matchingAllTranspositionUε t ε f S ^
                  (matchingAllTranspositionGrossQp (n := n) p t - 1)
              + (2 / (2 * n - 1 : ℕ)) *
                (matchingAllTranspositionGrossQp (n := n) p t - 1) *
                matchingAllTranspositionUε t ε f S ^
                  matchingAllTranspositionGrossQp (n := n) p t *
                Real.log (matchingAllTranspositionUε t ε f S))) t := by
    simpa using
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Slice (2 * n) n)))
        (A := fun S : Slice (2 * n) n => fun s =>
          matchingAllTranspositionUε s ε f S ^
            matchingAllTranspositionGrossQp (n := n) p s)
        (A' := fun S : Slice (2 * n) n =>
          (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
            matchingAllTranspositionUε t ε f S) *
              matchingAllTranspositionGrossQp (n := n) p t *
              matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQp (n := n) p t - 1)
            + (2 / (2 * n - 1 : ℕ)) *
              (matchingAllTranspositionGrossQp (n := n) p t - 1) *
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQp (n := n) p t *
              Real.log (matchingAllTranspositionUε t ε f S))
        (x := t) (by intro S _hS; simpa using hpoint S))
  simpa [Probability.avg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hsum.const_mul ((1 : ℝ) / (Fintype.card (Slice (2 * n) n)))

/-- The derivative of `A_p` at `τ` (`hasDerivAt_matchingAllTranspositionAεp`). -/
noncomputable def matchingAllTranspositionAεpDeriv
    {n : ℕ} (p τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun S : Slice (2 * n) n =>
    (matchingAllTranspositionOp (matchingAllTranspositionUε τ ε f) S -
      matchingAllTranspositionUε τ ε f S) *
        matchingAllTranspositionGrossQp (n := n) p τ *
        matchingAllTranspositionUε τ ε f S ^
          (matchingAllTranspositionGrossQp (n := n) p τ - 1)
      + (2 / (2 * n - 1 : ℕ)) *
        (matchingAllTranspositionGrossQp (n := n) p τ - 1) *
        matchingAllTranspositionUε τ ε f S ^
          matchingAllTranspositionGrossQp (n := n) p τ *
        Real.log (matchingAllTranspositionUε τ ε f S))

/-- The derivative of `Φ_p` at `τ` (`hasDerivAt_matchingAllTranspositionΦεp`). -/
noncomputable def matchingAllTranspositionΦεpDeriv
    {n : ℕ} (p τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  ((matchingAllTranspositionAεpDeriv p τ ε f /
      matchingAllTranspositionAεp p τ ε f) *
      matchingAllTranspositionGrossQp (n := n) p τ -
      Real.log (matchingAllTranspositionAεp p τ ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p τ - 1))) /
    (matchingAllTranspositionGrossQp (n := n) p τ) ^ 2

theorem matchingAllTranspositionAεpDeriv_num_eq
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionAεpDeriv p t ε f *
        matchingAllTranspositionGrossQp (n := n) p t -
      matchingAllTranspositionAεp p t ε f *
        Real.log (matchingAllTranspositionAεp p t ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) =
      (matchingAllTranspositionGrossQp (n := n) p t) ^ 2 *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQp (n := n) p t - 1) *
              (matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S -
                matchingAllTranspositionUε t ε f S)) +
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) *
          matchingFiniteEntropy
            (fun S : Slice (2 * n) n =>
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQp (n := n) p t) := by
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hEnt := matchingFiniteEntropy_rpow_eq
    (u := matchingAllTranspositionUε t ε f)
    (q := matchingAllTranspositionGrossQp (n := n) p t) hu
  rw [hEnt]
  have hgen :
      Probability.avg (fun S : Slice (2 * n) n =>
        (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
          matchingAllTranspositionUε t ε f S) *
          matchingAllTranspositionGrossQp (n := n) p t *
          matchingAllTranspositionUε t ε f S ^
            (matchingAllTranspositionGrossQp (n := n) p t - 1)) =
        matchingAllTranspositionGrossQp (n := n) p t *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQp (n := n) p t - 1) *
              (matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S -
                matchingAllTranspositionUε t ε f S)) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  have hlog :
      Probability.avg (fun S : Slice (2 * n) n =>
        (2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1) *
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQp (n := n) p t *
          Real.log (matchingAllTranspositionUε t ε f S)) =
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQp (n := n) p t *
              Real.log (matchingAllTranspositionUε t ε f S)) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  unfold matchingAllTranspositionAεpDeriv matchingAllTranspositionAεp
  simp only [Probability.avg_add]
  rw [hgen, hlog]
  ring

theorem hasDerivAt_matchingAllTranspositionΦεp
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) (hf : ∀ S, 0 ≤ f S) :
    HasDerivAt (fun s => matchingAllTranspositionΦεp p s ε f)
      (matchingAllTranspositionΦεpDeriv p t ε f) t := by
  have hApos : 0 < matchingAllTranspositionAεp p t ε f :=
    matchingAllTranspositionAεp_pos hn p f hε t ht hf
  have hA :
      HasDerivAt (fun s => matchingAllTranspositionAεp p s ε f)
        (matchingAllTranspositionAεpDeriv p t ε f) t := by
    simpa [matchingAllTranspositionAεpDeriv] using
      hasDerivAt_matchingAllTranspositionAεp hn p f hε t ht hf
  have hlogA :
      HasDerivAt (fun s => Real.log (matchingAllTranspositionAεp p s ε f))
        (matchingAllTranspositionAεpDeriv p t ε f /
          matchingAllTranspositionAεp p t ε f) t := by
    simpa using hA.log (ne_of_gt hApos)
  have hq1 : 1 < matchingAllTranspositionGrossQp (n := n) p t := by
    dsimp [matchingAllTranspositionGrossQp]
    have hexp : 0 < Real.exp (t * (2 / (2 * n - 1 : ℕ))) := Real.exp_pos _
    nlinarith [mul_pos (sub_pos.mpr hp) hexp]
  have hqne : matchingAllTranspositionGrossQp (n := n) p t ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one hq1)
  have hq :
      HasDerivAt (matchingAllTranspositionGrossQp (n := n) p)
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) t :=
    hasDerivAt_matchingAllTranspositionGrossQp p t
  have hquot := hlogA.div hq hqne
  change HasDerivAt
    ((fun s : ℝ => Real.log (matchingAllTranspositionAεp p s ε f)) /
      matchingAllTranspositionGrossQp (n := n) p)
    (matchingAllTranspositionΦεpDeriv p t ε f) t
  simpa [matchingAllTranspositionΦεpDeriv, matchingAllTranspositionΦεp,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using hquot

theorem matchingAllTranspositionΦεpDeriv_num_le_zero
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionAεpDeriv p t ε f *
        matchingAllTranspositionGrossQp (n := n) p t -
      matchingAllTranspositionAεp p t ε f *
        Real.log (matchingAllTranspositionAεp p t ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQp (n := n) p t - 1)) ≤ 0 := by
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hq1 : 1 < matchingAllTranspositionGrossQp (n := n) p t := by
    dsimp [matchingAllTranspositionGrossQp]
    have hexp : 0 < Real.exp (t * (2 / (2 * n - 1 : ℕ))) := Real.exp_pos _
    nlinarith [mul_pos (sub_pos.mpr hp) hexp]
  have hqsub :
      0 < matchingAllTranspositionGrossQp (n := n) p t - 1 :=
    sub_pos.mpr hq1
  have hden : 0 < ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n - 1 by omega)
  have hEntBound :=
    matchingAllTranspositionEntropy_rpow_le hn hq1
      (matchingAllTranspositionUε t ε f) hu
  have hD :
      Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQp (n := n) p t - 1) *
            (matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S -
              matchingAllTranspositionUε t ε f S)) =
        -Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQp (n := n) p t - 1) *
            (matchingAllTranspositionUε t ε f S -
              matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S)) := by
    have hneg :
        -Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQp (n := n) p t - 1) *
            (matchingAllTranspositionUε t ε f S -
              matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S)) =
          (-1 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQp (n := n) p t - 1) *
              (matchingAllTranspositionUε t ε f S -
                matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S)) := by
      ring
    rw [hneg, ← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  have hnum := matchingAllTranspositionAεpDeriv_num_eq
    hn p f hε t ht hf
  rw [hnum, hD]
  let pAvg : ℝ := Probability.avg (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε t ε f S ^
        (matchingAllTranspositionGrossQp (n := n) p t - 1) *
      (matchingAllTranspositionUε t ε f S -
        matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S))
  let E : ℝ := matchingFiniteEntropy (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε t ε f S ^
      matchingAllTranspositionGrossQp (n := n) p t)
  let Q : ℝ := matchingAllTranspositionGrossQp (n := n) p t
  let c : ℝ := (2 / (2 * n - 1 : ℕ)) * (Q - 1)
  let C : ℝ := 4 * (((2 * n - 1 : ℕ) : ℝ) / 2)
  let B : ℝ := Q ^ 2 / (4 * (Q - 1))
  have hEnt : E ≤ C * B * pAvg := by
    simpa [pAvg, E, Q, C, B, mul_assoc] using hEntBound
  have hc : 0 ≤ c := by
    have hcoef : 0 ≤ (2 / (2 * n - 1 : ℕ) : ℝ) := by positivity
    dsimp [c]
    exact mul_nonneg hcoef (le_of_lt hqsub)
  have hineq : Q ^ 2 * (-pAvg) + c * E ≤
      Q ^ 2 * (-pAvg) + c * (C * B * pAvg) := by
    calc
      Q ^ 2 * (-pAvg) + c * E = c * E + Q ^ 2 * (-pAvg) := by ring
      _ ≤ c * (C * B * pAvg) + Q ^ 2 * (-pAvg) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hEnt hc) _
      _ = Q ^ 2 * (-pAvg) + c * (C * B * pAvg) := by ring
  change Q ^ 2 * (-pAvg) + c * E ≤ 0
  calc
    _ ≤ _ := hineq
    _ = 0 := by
      have hcancel : c * (C * B) = Q ^ 2 := by
        dsimp [c, C, B, Q]
        field_simp [ne_of_gt hden, ne_of_gt hqsub]
      calc
        _ = -(Q ^ 2) * pAvg + (c * (C * B)) * pAvg := by ring
        _ = 0 := by rw [hcancel]; ring

theorem matchingAllTranspositionΦεpDeriv_le_zero
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (ht : 0 ≤ t) (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionΦεpDeriv p t ε f ≤ 0 := by
  have hApos : 0 < matchingAllTranspositionAεp p t ε f :=
    matchingAllTranspositionAεp_pos hn p f hε t ht hf
  have hnum := matchingAllTranspositionΦεpDeriv_num_le_zero
    hn p hp f hε t ht hf
  have hscaled :
      (matchingAllTranspositionAεpDeriv p t ε f *
          matchingAllTranspositionGrossQp (n := n) p t -
        matchingAllTranspositionAεp p t ε f *
          Real.log (matchingAllTranspositionAεp p t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQp (n := n) p t - 1))) /
        matchingAllTranspositionAεp p t ε f ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hApos)
  have hrewrite :
      (matchingAllTranspositionAεpDeriv p t ε f *
          matchingAllTranspositionGrossQp (n := n) p t -
        matchingAllTranspositionAεp p t ε f *
          Real.log (matchingAllTranspositionAεp p t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQp (n := n) p t - 1))) /
        matchingAllTranspositionAεp p t ε f =
      (matchingAllTranspositionAεpDeriv p t ε f /
          matchingAllTranspositionAεp p t ε f) *
          matchingAllTranspositionGrossQp (n := n) p t -
        Real.log (matchingAllTranspositionAεp p t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQp (n := n) p t - 1)) := by
    field_simp [ne_of_gt hApos]
  have hinner :
      (matchingAllTranspositionAεpDeriv p t ε f /
          matchingAllTranspositionAεp p t ε f) *
          matchingAllTranspositionGrossQp (n := n) p t -
        Real.log (matchingAllTranspositionAεp p t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQp (n := n) p t - 1)) ≤ 0 := by
    rw [← hrewrite]
    exact hscaled
  have hqpos : 0 < matchingAllTranspositionGrossQp (n := n) p t := by
    have hq1 : 1 < matchingAllTranspositionGrossQp (n := n) p t := by
      dsimp [matchingAllTranspositionGrossQp]
      have hexp : 0 < Real.exp (t * (2 / (2 * n - 1 : ℕ))) := Real.exp_pos _
      nlinarith [mul_pos (sub_pos.mpr hp) hexp]
    exact lt_trans zero_lt_one hq1
  have hq2 :
      0 ≤ (matchingAllTranspositionGrossQp (n := n) p t) ^ 2 :=
    le_of_lt (sq_pos_of_pos hqpos)
  simpa [matchingAllTranspositionΦεpDeriv] using
    (div_nonpos_of_nonpos_of_nonneg hinner hq2)

theorem matchingAllTranspositionΦεp_antitoneOn
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ S, 0 ≤ f S) :
    AntitoneOn (fun t => matchingAllTranspositionΦεp p t ε f) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun t => matchingAllTranspositionΦεp p t ε f
  have hcont : ContinuousOn g (Set.Ici 0) := by
    intro x hx
    have hderiv := hasDerivAt_matchingAllTranspositionΦεp
      hn p hp f hε x hx hf
    exact hderiv.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    intro x hx
    have hx' : 0 ≤ x := by
      have hx'' : x ∈ Set.Ioi (0 : ℝ) := by
        simpa only [interior_Ici] using hx
      exact le_of_lt hx''
    have hderiv := hasDerivAt_matchingAllTranspositionΦεp
      hn p hp f hε x hx' hf
    exact hderiv.differentiableAt.differentiableWithinAt
  have hnonpos :
      ∀ x ∈ interior (Set.Ici (0 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    have hx' : 0 ≤ x := by
      have hx'' : x ∈ Set.Ioi (0 : ℝ) := by
        simpa only [interior_Ici] using hx
      exact le_of_lt hx''
    have hderiv := hasDerivAt_matchingAllTranspositionΦεp
      hn p hp f hε x hx' hf
    rw [hderiv.deriv]
    exact matchingAllTranspositionΦεpDeriv_le_zero
      hn p hp f hε x hx' hf
  have hant := antitoneOn_of_deriv_nonpos
    (convex_Ici (0 : ℝ)) hcont hdiff hnonpos
  intro a ha b hb hab
  exact hant ha hb hab

theorem matchingAllTranspositionΦεp_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (τ : ℝ) (hτ : 0 ≤ τ) (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionΦεp p τ ε f ≤
      matchingAllTranspositionΦεp p 0 ε f := by
  have hant := matchingAllTranspositionΦεp_antitoneOn hn p hp f hε hf
  exact hant (by simp) (by exact hτ) hτ

theorem matchingAllTranspositionAεp_rpow_endpoint
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (τ : ℝ) (hτ : 0 ≤ τ) (hf : ∀ S, 0 ≤ f S) :
    (matchingAllTranspositionAεp p τ ε f) ^
        (1 / matchingAllTranspositionGrossQp (n := n) p τ) ≤
      (matchingAllTranspositionAεp p 0 ε f) ^ ((1 : ℝ) / p) := by
  have hlog := matchingAllTranspositionΦεp_endpoint hn p hp f hε τ hτ hf
  have hAτ : 0 < matchingAllTranspositionAεp p τ ε f :=
    matchingAllTranspositionAεp_pos hn p f hε τ hτ hf
  have hA0 : 0 < matchingAllTranspositionAεp p 0 ε f :=
    matchingAllTranspositionAεp_pos hn p f hε 0 (by norm_num) hf
  have hpow : Real.exp (Real.log (matchingAllTranspositionAεp p τ ε f) *
      (1 / matchingAllTranspositionGrossQp (n := n) p τ)) ≤
      Real.exp (Real.log (matchingAllTranspositionAεp p 0 ε f) *
        ((1 : ℝ) / p)) := by
    apply Real.exp_le_exp.mpr
    calc
      Real.log (matchingAllTranspositionAεp p τ ε f) *
          (1 / matchingAllTranspositionGrossQp (n := n) p τ) =
          matchingAllTranspositionΦεp p τ ε f := by
            rw [matchingAllTranspositionΦεp]
            ring
      _ ≤ matchingAllTranspositionΦεp p 0 ε f := hlog
      _ = Real.log (matchingAllTranspositionAεp p 0 ε f) *
          ((1 : ℝ) / p) := by
            rw [matchingAllTranspositionΦεp]
            simp [matchingAllTranspositionGrossQp]
            ring
  rw [Real.rpow_def_of_pos hAτ, Real.rpow_def_of_pos hA0]
  exact hpow

/-- The derivative of `A` at `τ` (`hasDerivAt_matchingAllTranspositionAε`). -/
noncomputable def matchingAllTranspositionAεDeriv
    {n : ℕ} (τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  Probability.avg (fun S : Slice (2 * n) n =>
    (matchingAllTranspositionOp (matchingAllTranspositionUε τ ε f) S -
      matchingAllTranspositionUε τ ε f S) *
        matchingAllTranspositionGrossQ (n := n) τ *
        matchingAllTranspositionUε τ ε f S ^
          (matchingAllTranspositionGrossQ (n := n) τ - 1)
      + (2 / (2 * n - 1 : ℕ)) *
        (matchingAllTranspositionGrossQ (n := n) τ - 1) *
        matchingAllTranspositionUε τ ε f S ^
          matchingAllTranspositionGrossQ (n := n) τ *
        Real.log (matchingAllTranspositionUε τ ε f S))

/-- The derivative of `Φ` at `τ` (`hasDerivAt_matchingAllTranspositionΦε`). -/
noncomputable def matchingAllTranspositionΦεDeriv
    {n : ℕ} (τ ε : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  ((matchingAllTranspositionAεDeriv τ ε f /
      matchingAllTranspositionAε τ ε f) *
      matchingAllTranspositionGrossQ (n := n) τ -
      Real.log (matchingAllTranspositionAε τ ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) τ - 1))) /
    (matchingAllTranspositionGrossQ (n := n) τ) ^ 2

theorem hasDerivAt_matchingAllTranspositionΦε
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    HasDerivAt (fun s => matchingAllTranspositionΦε s ε f)
      (matchingAllTranspositionΦεDeriv t ε f) t := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hUpos := matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hApos : 0 < matchingAllTranspositionAε t ε f := by
    let S₀ : Slice (2 * n) n := Classical.choice hSliceNonempty
    have hS₀ : S₀ ∈ (Finset.univ : Finset (Slice (2 * n) n)) := by simp
    have hterm_pos :
        matchingAllTranspositionUε t ε f S₀ ^
            matchingAllTranspositionGrossQ (n := n) t > 0 :=
      Real.rpow_pos_of_pos (hUpos S₀) _
    have hterm_nonneg :
        ∀ S : Slice (2 * n) n,
          0 ≤ matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t := by
      intro S
      exact le_of_lt (Real.rpow_pos_of_pos (hUpos S) _)
    have hle :
        matchingAllTranspositionUε t ε f S₀ ^
              matchingAllTranspositionGrossQ (n := n) t ≤
          (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            matchingAllTranspositionUε t ε f S ^
              matchingAllTranspositionGrossQ (n := n) t) := by
      simpa using (Finset.single_le_sum
        (s := (Finset.univ : Finset (Slice (2 * n) n)))
        (f := fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t)
        (by intro S _hS; exact hterm_nonneg S) hS₀)
    have hsum_pos :
        0 < (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t) :=
      lt_of_lt_of_le hterm_pos hle
    have hcard_pos : 0 < (Fintype.card (Slice (2 * n) n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    unfold matchingAllTranspositionAε Probability.avg
    exact div_pos hsum_pos hcard_pos
  have hA :
      HasDerivAt (fun s => matchingAllTranspositionAε s ε f)
        (matchingAllTranspositionAεDeriv t ε f) t := by
    simpa [matchingAllTranspositionAεDeriv] using
      hasDerivAt_matchingAllTranspositionAε hn f hε t ht hf
  have hlogA :
      HasDerivAt (fun s => Real.log (matchingAllTranspositionAε s ε f))
        (matchingAllTranspositionAεDeriv t ε f /
          matchingAllTranspositionAε t ε f) t := by
    simpa using hA.log (ne_of_gt hApos)
  have hq1 : 1 < matchingAllTranspositionGrossQ (n := n) t := by
    dsimp [matchingAllTranspositionGrossQ]
    linarith [Real.exp_pos (t * (2 / (2 * n - 1 : ℕ)))]
  have hqne : matchingAllTranspositionGrossQ (n := n) t ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one hq1)
  have hq :
      HasDerivAt (matchingAllTranspositionGrossQ (n := n))
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) t :=
    hasDerivAt_matchingAllTranspositionGrossQ t
  have hquot := hlogA.div hq hqne
  change HasDerivAt
    ((fun s : ℝ => Real.log (matchingAllTranspositionAε s ε f)) /
      matchingAllTranspositionGrossQ (n := n))
    (matchingAllTranspositionΦεDeriv t ε f) t
  simpa [matchingAllTranspositionΦεDeriv, matchingAllTranspositionΦε,
    div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg,
    add_assoc, add_left_comm, add_comm] using hquot

theorem matchingAllTranspositionAεDeriv_num_eq
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionAεDeriv t ε f *
        matchingAllTranspositionGrossQ (n := n) t -
      matchingAllTranspositionAε t ε f *
        Real.log (matchingAllTranspositionAε t ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) =
      (matchingAllTranspositionGrossQ (n := n) t) ^ 2 *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQ (n := n) t - 1) *
              (matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S -
                matchingAllTranspositionUε t ε f S)) +
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) *
          matchingFiniteEntropy
            (fun S : Slice (2 * n) n =>
              matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQ (n := n) t) := by
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hEnt := matchingFiniteEntropy_rpow_eq
    (u := matchingAllTranspositionUε t ε f)
    (q := matchingAllTranspositionGrossQ (n := n) t) hu
  rw [hEnt]
  have hgen :
      Probability.avg (fun S : Slice (2 * n) n =>
        (matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S -
          matchingAllTranspositionUε t ε f S) *
          matchingAllTranspositionGrossQ (n := n) t *
          matchingAllTranspositionUε t ε f S ^
            (matchingAllTranspositionGrossQ (n := n) t - 1)) =
        matchingAllTranspositionGrossQ (n := n) t *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQ (n := n) t - 1) *
              (matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S -
                matchingAllTranspositionUε t ε f S)) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  have hlog :
      Probability.avg (fun S : Slice (2 * n) n =>
        (2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1) *
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t *
          Real.log (matchingAllTranspositionUε t ε f S)) =
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) *
          Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                matchingAllTranspositionGrossQ (n := n) t *
              Real.log (matchingAllTranspositionUε t ε f S)) := by
    rw [← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  unfold matchingAllTranspositionAεDeriv matchingAllTranspositionAε
  simp only [Probability.avg_add]
  rw [hgen, hlog]
  ring

theorem matchingAllTranspositionΦεDeriv_num_le_zero
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionAεDeriv t ε f *
        matchingAllTranspositionGrossQ (n := n) t -
      matchingAllTranspositionAε t ε f *
        Real.log (matchingAllTranspositionAε t ε f) *
        ((2 / (2 * n - 1 : ℕ)) *
          (matchingAllTranspositionGrossQ (n := n) t - 1)) ≤ 0 := by
  have hu : ∀ S, 0 < matchingAllTranspositionUε t ε f S :=
    matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hq1 : 1 < matchingAllTranspositionGrossQ (n := n) t := by
    dsimp [matchingAllTranspositionGrossQ]
    linarith [Real.exp_pos (t * (2 / (2 * n - 1 : ℕ)))]
  have hqsub :
      0 < matchingAllTranspositionGrossQ (n := n) t - 1 :=
    sub_pos.mpr hq1
  have hden :
      0 < ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * n - 1 by omega)
  have hq' :
      0 < (2 / (2 * n - 1 : ℕ)) *
        (matchingAllTranspositionGrossQ (n := n) t - 1) := by
    positivity
  have hEntBound :=
    matchingAllTranspositionEntropy_rpow_le hn hq1
      (matchingAllTranspositionUε t ε f) hu
  have hD :
      Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQ (n := n) t - 1) *
            (matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S -
              matchingAllTranspositionUε t ε f S)) =
        -Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQ (n := n) t - 1) *
            (matchingAllTranspositionUε t ε f S -
              matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S)) := by
    have hneg :
        -Probability.avg (fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
              (matchingAllTranspositionGrossQ (n := n) t - 1) *
            (matchingAllTranspositionUε t ε f S -
              matchingAllTranspositionOp
                (matchingAllTranspositionUε t ε f) S)) =
          (-1 : ℝ) * Probability.avg (fun S : Slice (2 * n) n =>
            matchingAllTranspositionUε t ε f S ^
                (matchingAllTranspositionGrossQ (n := n) t - 1) *
              (matchingAllTranspositionUε t ε f S -
                matchingAllTranspositionOp
                  (matchingAllTranspositionUε t ε f) S)) := by
      ring
    rw [hneg, ← Probability.avg_mul_left]
    apply Probability.avg_eq_of_const
    intro S
    ring
  have hnum := matchingAllTranspositionAεDeriv_num_eq hn f hε t ht hf
  rw [hnum, hD]
  let pAvg : ℝ := Probability.avg (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε t ε f S ^
        (matchingAllTranspositionGrossQ (n := n) t - 1) *
      (matchingAllTranspositionUε t ε f S -
        matchingAllTranspositionOp (matchingAllTranspositionUε t ε f) S))
  let E : ℝ := matchingFiniteEntropy (fun S : Slice (2 * n) n =>
    matchingAllTranspositionUε t ε f S ^
      matchingAllTranspositionGrossQ (n := n) t)
  let Q : ℝ := matchingAllTranspositionGrossQ (n := n) t
  let c : ℝ := (2 / (2 * n - 1 : ℕ)) * (Q - 1)
  let C : ℝ := 4 * (((2 * n - 1 : ℕ) : ℝ) / 2)
  let B : ℝ := Q ^ 2 / (4 * (Q - 1))
  have hEnt : E ≤ C * B * pAvg := by
    simpa [pAvg, E, Q, C, B, mul_assoc] using hEntBound
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hineq : Q ^ 2 * (-pAvg) + c * E ≤
      Q ^ 2 * (-pAvg) + c * (C * B * pAvg) := by
    calc
      Q ^ 2 * (-pAvg) + c * E = c * E + Q ^ 2 * (-pAvg) := by ring
      _ ≤ c * (C * B * pAvg) + Q ^ 2 * (-pAvg) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hEnt hc) _
      _ = Q ^ 2 * (-pAvg) + c * (C * B * pAvg) := by ring
  change Q ^ 2 * (-pAvg) + c * E ≤ 0
  calc
    _ ≤ _ := hineq
    _ = 0 := by
      have hcancel : c * (C * B) = Q ^ 2 := by
        dsimp [c, C, B, Q]
        field_simp [ne_of_gt hden, ne_of_gt hqsub]
      calc
        _ = -(Q ^ 2) * pAvg + (c * (C * B)) * pAvg := by ring
        _ = 0 := by rw [hcancel]; ring

theorem matchingAllTranspositionΦεDeriv_le_zero
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionΦεDeriv t ε f ≤ 0 := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hUpos := matchingAllTranspositionHeat_regularized_pos hn ht hε f hf
  have hApos : 0 < matchingAllTranspositionAε t ε f := by
    let S₀ : Slice (2 * n) n := Classical.choice hSliceNonempty
    have hS₀ : S₀ ∈ (Finset.univ : Finset (Slice (2 * n) n)) := by simp
    have hterm_pos :
        matchingAllTranspositionUε t ε f S₀ ^
            matchingAllTranspositionGrossQ (n := n) t > 0 :=
      Real.rpow_pos_of_pos (hUpos S₀) _
    have hterm_nonneg :
        ∀ S : Slice (2 * n) n,
          0 ≤ matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t := by
      intro S
      exact le_of_lt (Real.rpow_pos_of_pos (hUpos S) _)
    have hle :
        matchingAllTranspositionUε t ε f S₀ ^
              matchingAllTranspositionGrossQ (n := n) t ≤
          (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
            matchingAllTranspositionUε t ε f S ^
              matchingAllTranspositionGrossQ (n := n) t) := by
      simpa using (Finset.single_le_sum
        (s := (Finset.univ : Finset (Slice (2 * n) n)))
        (f := fun S : Slice (2 * n) n =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t)
        (by intro S _hS; exact hterm_nonneg S) hS₀)
    have hsum_pos :
        0 < (Finset.univ : Finset (Slice (2 * n) n)).sum (fun S =>
          matchingAllTranspositionUε t ε f S ^
            matchingAllTranspositionGrossQ (n := n) t) :=
      lt_of_lt_of_le hterm_pos hle
    have hcard_pos : 0 < (Fintype.card (Slice (2 * n) n) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    unfold matchingAllTranspositionAε Probability.avg
    exact div_pos hsum_pos hcard_pos
  have hnum := matchingAllTranspositionΦεDeriv_num_le_zero hn f hε t ht hf
  have hscaled :
      (matchingAllTranspositionAεDeriv t ε f *
          matchingAllTranspositionGrossQ (n := n) t -
        matchingAllTranspositionAε t ε f *
          Real.log (matchingAllTranspositionAε t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQ (n := n) t - 1))) /
        matchingAllTranspositionAε t ε f ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hApos)
  have hrewrite :
      (matchingAllTranspositionAεDeriv t ε f *
          matchingAllTranspositionGrossQ (n := n) t -
        matchingAllTranspositionAε t ε f *
          Real.log (matchingAllTranspositionAε t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQ (n := n) t - 1))) /
        matchingAllTranspositionAε t ε f =
      (matchingAllTranspositionAεDeriv t ε f /
          matchingAllTranspositionAε t ε f) *
          matchingAllTranspositionGrossQ (n := n) t -
        Real.log (matchingAllTranspositionAε t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQ (n := n) t - 1)) := by
    field_simp [ne_of_gt hApos]
  have hinner :
      (matchingAllTranspositionAεDeriv t ε f /
          matchingAllTranspositionAε t ε f) *
          matchingAllTranspositionGrossQ (n := n) t -
        Real.log (matchingAllTranspositionAε t ε f) *
          ((2 / (2 * n - 1 : ℕ)) *
            (matchingAllTranspositionGrossQ (n := n) t - 1)) ≤ 0 := by
    rw [← hrewrite]
    exact hscaled
  have hqpos : 0 < matchingAllTranspositionGrossQ (n := n) t := by
    exact lt_trans zero_lt_one (by
      dsimp [matchingAllTranspositionGrossQ]
      linarith [Real.exp_pos (t * (2 / (2 * n - 1 : ℕ)))])
  have hq2 : 0 ≤ (matchingAllTranspositionGrossQ (n := n) t) ^ 2 :=
    le_of_lt (sq_pos_of_pos hqpos)
  simpa [matchingAllTranspositionΦεDeriv] using
    (div_nonpos_of_nonpos_of_nonneg hinner hq2)

theorem matchingAllTranspositionΦε_antitoneOn
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hf : ∀ S, 0 ≤ f S) :
    AntitoneOn (fun t => matchingAllTranspositionΦε t ε f) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun t => matchingAllTranspositionΦε t ε f
  have hcont : ContinuousOn g (Set.Ici 0) := by
    intro x hx
    have hderiv := hasDerivAt_matchingAllTranspositionΦε hn f hε x hx hf
    exact hderiv.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici (0 : ℝ))) := by
    intro x hx
    have hx' : 0 ≤ x := by
      have hx'' : x ∈ Set.Ioi (0 : ℝ) := by
        simpa only [interior_Ici] using hx
      exact le_of_lt hx''
    have hderiv := hasDerivAt_matchingAllTranspositionΦε hn f hε x hx' hf
    exact hderiv.differentiableAt.differentiableWithinAt
  have hnonpos :
      ∀ x ∈ interior (Set.Ici (0 : ℝ)), deriv g x ≤ 0 := by
    intro x hx
    have hx' : 0 ≤ x := by
      have hx'' : x ∈ Set.Ioi (0 : ℝ) := by
        simpa only [interior_Ici] using hx
      exact le_of_lt hx''
    have hderiv := hasDerivAt_matchingAllTranspositionΦε hn f hε x hx' hf
    rw [hderiv.deriv]
    exact matchingAllTranspositionΦεDeriv_le_zero hn f hε x hx' hf
  have hant := antitoneOn_of_deriv_nonpos
    (convex_Ici (0 : ℝ)) hcont hdiff hnonpos
  intro a ha b hb hab
  exact hant ha hb hab

theorem matchingAllTranspositionΦε_endpoint
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) (hτ : 0 ≤ τ)
    (hf : ∀ S, 0 ≤ f S) :
    matchingAllTranspositionΦε τ ε f ≤
      matchingAllTranspositionΦε 0 ε f := by
  have hant := matchingAllTranspositionΦε_antitoneOn hn f hε hf
  exact hant (by simp) (by exact hτ) hτ

theorem matchingAllTranspositionAε_rpow_endpoint
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) (hτ : 0 ≤ τ)
    (hf : ∀ S, 0 ≤ f S) :
    (matchingAllTranspositionAε τ ε f) ^
        (1 / matchingAllTranspositionGrossQ (n := n) τ) ≤
      (matchingAllTranspositionAε 0 ε f) ^ ((1 : ℝ) / 2) := by
  have hlog := matchingAllTranspositionΦε_endpoint hn f hε τ hτ hf
  have hAτ := matchingAllTranspositionAε_pos hn f hε τ hτ hf
  have hA0 := matchingAllTranspositionAε_pos hn f hε 0 (by norm_num) hf
  have hpow : Real.exp (Real.log (matchingAllTranspositionAε τ ε f) *
      (1 / matchingAllTranspositionGrossQ (n := n) τ)) ≤
      Real.exp (Real.log (matchingAllTranspositionAε 0 ε f) *
        ((1 : ℝ) / 2)) := by
    apply Real.exp_le_exp.mpr
    calc
      Real.log (matchingAllTranspositionAε τ ε f) *
          (1 / matchingAllTranspositionGrossQ (n := n) τ) =
          matchingAllTranspositionΦε τ ε f := by
            rw [matchingAllTranspositionΦε]
            ring
      _ ≤ matchingAllTranspositionΦε 0 ε f := hlog
      _ = Real.log (matchingAllTranspositionAε 0 ε f) *
          ((1 : ℝ) / 2) := by
            rw [matchingAllTranspositionΦε]
            simp [matchingAllTranspositionGrossQ]
            ring
  rw [Real.rpow_def_of_pos hAτ, Real.rpow_def_of_pos hA0]
  exact hpow

lemma matchingContinuousAt_avg_add_rpow_rpow
    {α : Type*} [Fintype α] (g : α → ℝ) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ContinuousAt (fun ε : ℝ =>
      (Probability.avg (fun x => (g x + ε) ^ p)) ^ r) 0 := by
  classical
  let H : ℝ → ℝ := fun ε => Probability.avg (fun x => (g x + ε) ^ p)
  have hsum : Continuous (fun ε => ∑ x : α, (g x + ε) ^ p) := by
    refine continuous_finsetSum (Finset.univ : Finset α) (fun x _hx => ?_)
    have hadd : Continuous (fun ε : ℝ => g x + ε) :=
      continuous_const.add continuous_id
    have hrpow : Continuous (fun u : ℝ => u ^ p) :=
      Real.continuous_rpow_const hp
    change Continuous ((fun u : ℝ => u ^ p) ∘ fun ε : ℝ => g x + ε)
    exact hrpow.comp hadd
  have hH : ContinuousAt H 0 := by
    dsimp only [H]
    change ContinuousAt
      (fun ε : ℝ => (∑ x : α, (g x + ε) ^ p) /
        (Fintype.card α : ℝ)) 0
    exact (hsum.div_const (Fintype.card α : ℝ)).continuousAt
  have houter : ContinuousAt (fun x : ℝ => x ^ r) (H 0) :=
    Real.continuousAt_rpow_const _ _ (Or.inr hr)
  have hcomp : ContinuousAt ((fun x : ℝ => x ^ r) ∘ H) 0 :=
    ContinuousAt.comp houter hH
  change ContinuousAt ((fun x : ℝ => x ^ r) ∘ H) 0
  exact hcomp

theorem matchingAllTranspositionHeat_hypercontractive_nonneg
    {n : ℕ} (hn : 2 ≤ n) (f : Slice (2 * n) n → ℝ)
    (hf : ∀ S, 0 ≤ f S) (τ : ℝ) (hτ : 0 ≤ τ) :
    (Probability.avg (fun S : Slice (2 * n) n =>
      (matchingAllTranspositionHeat τ f S) ^
        matchingAllTranspositionGrossQ (n := n) τ)) ^
      (1 / matchingAllTranspositionGrossQ (n := n) τ) ≤
    (Probability.avg (fun S : Slice (2 * n) n => f S ^ (2 : ℝ))) ^
      ((1 : ℝ) / 2) := by
  let epsSeq : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hepsSeq_pos : ∀ k, 0 < epsSeq k := by
    intro k
    dsimp only [epsSeq]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    simpa [one_div] using inv_pos.mpr hk
  have htendsto : Tendsto epsSeq atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F : ℝ → ℝ :=
    fun ε => (Probability.avg (fun S : Slice (2 * n) n =>
      (matchingAllTranspositionHeat τ f S + ε) ^
        matchingAllTranspositionGrossQ (n := n) τ)) ^
      (1 / matchingAllTranspositionGrossQ (n := n) τ)
  let G : ℝ → ℝ :=
    fun ε => (Probability.avg (fun S : Slice (2 * n) n =>
      (f S + ε) ^ (2 : ℝ))) ^ ((1 : ℝ) / 2)
  have hineq : ∀ k, F (epsSeq k) ≤ G (epsSeq k) := by
    intro k
    simpa [F, G, epsSeq, matchingAllTranspositionAε,
      matchingAllTranspositionUε, matchingAllTranspositionHeat_zero hn f,
      matchingAllTranspositionGrossQ, one_add_one_eq_two] using
      (matchingAllTranspositionAε_rpow_endpoint hn f
        (ε := epsSeq k) (hepsSeq_pos k) τ hτ hf)
  have hq_nonneg :
      0 ≤ matchingAllTranspositionGrossQ (n := n) τ := by
    dsimp [matchingAllTranspositionGrossQ]
    positivity
  have hqinv_nonneg :
      0 ≤ (1 / matchingAllTranspositionGrossQ (n := n) τ) := by
    have hqpos :
        0 < matchingAllTranspositionGrossQ (n := n) τ := by
      dsimp [matchingAllTranspositionGrossQ]
      positivity
    exact one_div_nonneg.mpr (le_of_lt hqpos)
  have hFcont : ContinuousAt F 0 := by
    simpa [F] using
      (matchingContinuousAt_avg_add_rpow_rpow
        (g := fun S : Slice (2 * n) n =>
          matchingAllTranspositionHeat τ f S)
        (p := matchingAllTranspositionGrossQ (n := n) τ)
        (r := 1 / matchingAllTranspositionGrossQ (n := n) τ)
        hq_nonneg hqinv_nonneg)
  have hGcont : ContinuousAt G 0 := by
    simpa [G] using
      (matchingContinuousAt_avg_add_rpow_rpow
        (g := f) (p := (2 : ℝ)) (r := ((1 : ℝ) / 2))
        (by norm_num) (by norm_num))
  have hF_tendsto : Tendsto (fun k => F (epsSeq k)) atTop (𝓝 (F 0)) :=
    hFcont.tendsto.comp htendsto
  have hG_tendsto : Tendsto (fun k => G (epsSeq k)) atTop (𝓝 (G 0)) :=
    hGcont.tendsto.comp htendsto
  have hlim : F 0 ≤ G 0 :=
    tendsto_le_of_eventuallyLE hF_tendsto hG_tendsto
      (Filter.Eventually.of_forall hineq)
  simpa [F, G] using hlim

theorem matchingAllTranspositionHeat_hypercontractive_nonneg_p
    {n : ℕ} (hn : 2 ≤ n) (p : ℝ) (hp : 1 < p)
    (f : Slice (2 * n) n → ℝ) (hf : ∀ S, 0 ≤ f S)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (Probability.avg (fun S : Slice (2 * n) n =>
      (matchingAllTranspositionHeat τ f S) ^
        matchingAllTranspositionGrossQp (n := n) p τ)) ^
      (1 / matchingAllTranspositionGrossQp (n := n) p τ) ≤
    (Probability.avg (fun S : Slice (2 * n) n => f S ^ p)) ^
      ((1 : ℝ) / p) := by
  let epsSeq : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hepsSeq_pos : ∀ k, 0 < epsSeq k := by
    intro k
    dsimp only [epsSeq]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    simpa [one_div] using inv_pos.mpr hk
  have htendsto : Tendsto epsSeq atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ))
    simpa [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let F : ℝ → ℝ :=
    fun ε => (Probability.avg (fun S : Slice (2 * n) n =>
      (matchingAllTranspositionHeat τ f S + ε) ^
        matchingAllTranspositionGrossQp (n := n) p τ)) ^
      (1 / matchingAllTranspositionGrossQp (n := n) p τ)
  let G : ℝ → ℝ :=
    fun ε => (Probability.avg (fun S : Slice (2 * n) n =>
      (f S + ε) ^ p)) ^ ((1 : ℝ) / p)
  have hineq : ∀ k, F (epsSeq k) ≤ G (epsSeq k) := by
    intro k
    simpa [F, G, epsSeq, matchingAllTranspositionAεp,
      matchingAllTranspositionUε, matchingAllTranspositionHeat_zero hn f,
      matchingAllTranspositionGrossQp] using
      (matchingAllTranspositionAεp_rpow_endpoint hn p hp f
        (ε := epsSeq k) (hepsSeq_pos k) τ hτ hf)
  have hq_nonneg :
      0 ≤ matchingAllTranspositionGrossQp (n := n) p τ := by
    dsimp [matchingAllTranspositionGrossQp]
    have hexp : 0 < Real.exp (τ * (2 / (2 * n - 1 : ℕ))) := Real.exp_pos _
    nlinarith [mul_pos (sub_pos.mpr hp) hexp]
  have hqinv_nonneg :
      0 ≤ (1 / matchingAllTranspositionGrossQp (n := n) p τ) := by
    have hqpos :
        0 < matchingAllTranspositionGrossQp (n := n) p τ := by
      dsimp [matchingAllTranspositionGrossQp]
      have hexp : 0 < Real.exp (τ * (2 / (2 * n - 1 : ℕ))) := Real.exp_pos _
      nlinarith [mul_pos (sub_pos.mpr hp) hexp]
    exact one_div_nonneg.mpr (le_of_lt hqpos)
  have hFcont : ContinuousAt F 0 := by
    simpa [F] using
      (matchingContinuousAt_avg_add_rpow_rpow
        (g := fun S : Slice (2 * n) n =>
          matchingAllTranspositionHeat τ f S)
        (p := matchingAllTranspositionGrossQp (n := n) p τ)
        (r := 1 / matchingAllTranspositionGrossQp (n := n) p τ)
        hq_nonneg hqinv_nonneg)
  have hGcont : ContinuousAt G 0 := by
    simpa [G] using
      (matchingContinuousAt_avg_add_rpow_rpow
        (g := f) (p := p) (r := ((1 : ℝ) / p))
        (le_of_lt (lt_trans zero_lt_one hp))
        (one_div_nonneg.mpr (le_of_lt (lt_trans zero_lt_one hp))))
  have hF_tendsto : Tendsto (fun k => F (epsSeq k)) atTop (𝓝 (F 0)) :=
    hFcont.tendsto.comp htendsto
  have hG_tendsto : Tendsto (fun k => G (epsSeq k)) atTop (𝓝 (G 0)) :=
    hGcont.tendsto.comp htendsto
  have hlim : F 0 ≤ G 0 :=
    tendsto_le_of_eventuallyLE hF_tendsto hG_tendsto
      (Filter.Eventually.of_forall hineq)
  simpa [F, G] using hlim

theorem matchingAbssSliceNoise_nonneg
    {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (f : Slice (2 * n) n → ℝ) (hf : ∀ S, 0 ≤ f S) :
    ∀ S, 0 ≤ matchingAbssSliceNoise ρ f S := by
  have hdiv : 1 ≤ 1 / ρ := by
    apply (le_div_iff₀ hρ0).2
    simpa using hρ1
  have hlog : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg hdiv
  have hτ : 0 ≤ (n : ℝ) / 2 * Real.log (1 / ρ) := by
    apply mul_nonneg
    · positivity
    · exact hlog
  have hheat := matchingPoissonHeat_nonneg hn hτ f hf
  have heq := matchingPoissonHeat_eq_matchingAbssSliceNoise hn hρ0 f
  intro S
  rw [← congrFun heq S]
  exact hheat S

theorem matchingAbssSliceNoise_l2NormSq
    {n : ℕ} (hn : 0 < n) (ρ : ℝ) (f : Slice (2 * n) n → ℝ) :
    l2NormSq (matchingAbssSliceNoise ρ f) =
      ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1),
        (ρ ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
          l2NormSq (degreeProj t f) := by
  let D := Finset.range (maxDeg (2 * n) n + 1)
  have hNpos : 0 < 2 * n := by omega
  have hslice : n < 2 * n := by omega
  have hproj : ∀ t ∈ D,
      degreeProj t (matchingAbssSliceNoise ρ f) =
        fun S =>
          (ρ ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) *
            degreeProj t f S := by
    intro t ht
    have ht_le : t ≤ maxDeg (2 * n) n := by
      have := Finset.mem_range.mp ht
      omega
    unfold matchingAbssSliceNoise
    have hsum :
        (fun S : Slice (2 * n) n =>
          ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            (ρ ^ ((s : ℝ) * (1 - ((s : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) *
              degreeProj s f S) =
        ∑ s ∈ Finset.range (maxDeg (2 * n) n + 1),
            (ρ ^ ((s : ℝ) * (1 - ((s : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) •
              degreeProj s f := by
      ext S
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum, degreeProj_map_sum]
    apply funext
    intro S
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem t ht]
    · rw [degreeProj_map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h_idem := _root_.Slice.Fourier.degreeProj_idempotent
        hn hslice t ht_le f
      rw [congrFun h_idem]
    · intro s hs hst
      rw [degreeProj_map_smul]
      have hs_le : s ≤ maxDeg (2 * n) n := by
        have := Finset.mem_range.mp hs
        omega
      have hne : t ≠ s := by
        exact Ne.symm hst
      have hzero := _root_.Slice.Fourier.degreeProj_orthog
        hn hslice t s hne ht_le hs_le f
      rw [hzero]
      simp
  rw [_root_.Slice.Fourier.parseval_slice hn hslice (matchingAbssSliceNoise ρ f)]
  apply Finset.sum_congr rfl
  intro t ht
  have hproj_t := hproj t ht
  rw [hproj_t]
  simp only [l2NormSq]
  rw [_root_.Slice.Fourier.l2Inner_smul_left]
  rw [_root_.Slice.Fourier.l2Inner_smul_right]
  ring

/-- `‖T_η g‖² = ρ² + ‖T_η (g - ρ)‖²` when `g` has mean `ρ`: the noise operator fixes the constant
component and acts on the centered remainder. -/

theorem matchingAbssSliceNoise_centered_transport
    {n : ℕ} (hn : 2 ≤ n) (ρ η : ℝ)
    (g : Slice (2 * n) n → ℝ) (havg : Probability.avg g = ρ) :
    l2NormSq (matchingAbssSliceNoise η g) =
      ρ ^ 2 +
        l2NormSq (matchingAbssSliceNoise η
          (fun S : Slice (2 * n) n => g S - ρ)) := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  let h : Slice (2 * n) n → ℝ := fun S => g S - ρ
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  have hmean : Probability.avg h = 0 := by
    dsimp [h]
    rw [Probability.avg_sub,
      @Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty ρ,
      havg]
    ring
  have hdeg0g :
      degreeProj 0 g = (fun _ : Slice (2 * n) n => ρ) := by
    rw [_root_.Slice.proj_onto_constant hn0 h2n g]
    funext S
    simpa [Probability.avg] using havg
  have hdeg0h :
      degreeProj 0 h = (fun _ : Slice (2 * n) n => (0 : ℝ)) := by
    rw [_root_.Slice.proj_onto_constant hn0 h2n h]
    funext S
    simpa [Probability.avg] using hmean
  let D : Finset ℕ := Finset.range (maxDeg (2 * n) n + 1)
  have hterm :
      ∀ t ∈ D,
        (η ^ ((t : ℝ) *
          (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t g) =
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t h) +
            (if t = 0 then ρ ^ 2 else 0) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      rw [hdeg0g, hdeg0h]
      simp only [l2NormSq, l2Inner, Probability.avg, mul_zero, ite_eq_left]
      simp only [Finset.sum_const, Finset.card_univ]
      rw [_root_.Slice.card_slice]
      simp only [nsmul_eq_mul]
      norm_num
      have hcard : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
      have hcardR : (Nat.choose (2 * n) n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hcard)
      field_simp [hcardR]
    · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
      have htle : t ≤ maxDeg (2 * n) n := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hdegt :
          degreeProj t g = degreeProj t h := by
        have hconst := _root_.Slice.degreeProj_const_of_pos t ρ htpos hn0 h2n htle
        have hrepr :
            g = h + (fun _ : Slice (2 * n) n => ρ) := by
          funext S
          dsimp [h]
          ring
        rw [hrepr, degreeProj_map_add, hconst]
        funext S
        simp
      rw [hdegt]
      simp [ht0]
  have hsum :
      ∑ t ∈ D,
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t g) =
        (∑ t ∈ D,
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t h)) + ρ ^ 2 := by
    calc
      (∑ t ∈ D,
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t g)) =
          ∑ t ∈ D,
            ((η ^ ((t : ℝ) *
              (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
              l2NormSq (degreeProj t h) +
              (if t = 0 then ρ ^ 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact hterm t ht
      _ = (∑ t ∈ D,
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t h)) +
          ∑ t ∈ D, (if t = 0 then ρ ^ 2 else 0) := by
        rw [Finset.sum_add_distrib]
      _ = (∑ t ∈ D,
          (η ^ ((t : ℝ) *
            (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj t h)) + ρ ^ 2 := by
        rw [Finset.sum_ite_eq']
        simp [D]
  rw [matchingAbssSliceNoise_l2NormSq hn0 η g,
    matchingAbssSliceNoise_l2NormSq hn0 η h]
  simpa [D, add_comm] using hsum

/-- The coefficientwise spectral split: if `K = Σ_s c_s P_s`, the low coefficients satisfy
`c_s ≤ (η^(s (1 - (s - 1)/(2n))))²` and the high ones `c_s ≤ tail`, then
`⟨f, K f⟩ ≤ ‖T_η f‖² + tail · ‖f‖²`. -/

theorem matchingKernel_degreeSquares_le_noise_of_coeff_bounds
    {n : ℕ} (hn : 2 ≤ n)
    (η tail : ℝ) (htail : 0 ≤ tail)
    (c : Fin (maxDeg (2 * n) n + 1) → ℝ)
    (hdecomp :
      matchingKernelOperator (n := n) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (c s) • _root_.Slice.SnCommutant.degreeProjOp
            (n := 2 * n) (r := n) s.1)
    (f : Slice (2 * n) n → ℝ)
    (hlow : Fin (maxDeg (2 * n) n + 1) → Prop)
    [DecidablePred hlow]
    (hcoefLow : ∀ s, hlow s →
      c s ≤
        (η ^ ((s.1 : ℝ) *
          (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2)
    (hcoefHigh : ∀ s, ¬ hlow s → c s ≤ tail) :
    l2Inner f (matchingKernelOperator f) ≤
      l2NormSq (matchingAbssSliceNoise η f) + tail * l2NormSq f := by
  have hn0 : 0 < n := by omega
  have hnoise :
      l2NormSq (matchingAbssSliceNoise η f) =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          (η ^ ((s.1 : ℝ) *
            (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj s.1 f) := by
    rw [matchingAbssSliceNoise_l2NormSq hn0]
    rw [← Fin.sum_univ_eq_sum_range]
  have hparseval :
      l2NormSq f =
        ∑ s : Fin (maxDeg (2 * n) n + 1),
          l2NormSq (degreeProj s.1 f) := by
    rw [_root_.Slice.Fourier.parseval_slice hn0 (by omega) f]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [matchingKernelOperator_degreeSquareExpansion_fin
      (by omega) c hdecomp f, hnoise, hparseval]
  calc
    ∑ s : Fin (maxDeg (2 * n) n + 1),
        c s * l2NormSq (degreeProj s.1 f) ≤
      ∑ s : Fin (maxDeg (2 * n) n + 1),
        ((η ^ ((s.1 : ℝ) *
          (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
            l2NormSq (degreeProj s.1 f) +
          tail * l2NormSq (degreeProj s.1 f)) := by
      apply Finset.sum_le_sum
      intro s hs
      have hnorm : 0 ≤ l2NormSq (degreeProj s.1 f) := by
        unfold l2NormSq l2Inner Probability.avg
        apply div_nonneg
        · apply Finset.sum_nonneg
          intro S hS
          exact mul_self_nonneg _
        · exact Nat.cast_nonneg _
      by_cases hls : hlow s
      · have hbound := mul_le_mul_of_nonneg_right (hcoefLow s hls) hnorm
        exact hbound.trans (le_add_of_nonneg_right
          (mul_nonneg htail hnorm))
      · have hbound := mul_le_mul_of_nonneg_right (hcoefHigh s hls) hnorm
        have hnoise_nonneg : 0 ≤
            (η ^ ((s.1 : ℝ) *
              (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 :=
          sq_nonneg _
        exact hbound.trans (le_add_of_nonneg_left
          (mul_nonneg hnoise_nonneg hnorm))
    _ = (∑ s : Fin (maxDeg (2 * n) n + 1),
          (η ^ ((s.1 : ℝ) *
            (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 *
              l2NormSq (degreeProj s.1 f)) +
        tail * (∑ s : Fin (maxDeg (2 * n) n + 1),
          l2NormSq (degreeProj s.1 f)) := by
      rw [Finset.sum_add_distrib]
      rw [Finset.mul_sum]

theorem matchingAbssSliceNoise_l2_contract
    {n : ℕ} (hn : 2 ≤ n) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (f : Slice (2 * n) n → ℝ) :
    l2NormSq (matchingAbssSliceNoise η f) ≤ l2NormSq f := by
  have hn0 : 0 < n := by omega
  have h2n : n < 2 * n := by omega
  rw [matchingAbssSliceNoise_l2NormSq hn0]
  rw [show l2NormSq f =
      ∑ t ∈ Finset.range (maxDeg (2 * n) n + 1), l2NormSq (degreeProj t f) by
    exact _root_.Slice.Fourier.parseval_slice hn0 h2n f]
  apply Finset.sum_le_sum
  intro t ht
  have ht_le : t ≤ maxDeg (2 * n) n := by
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have ht_le_n : t ≤ n := by
    have h := (show t ≤ min n (2 * n - n) by simpa [maxDeg] using ht_le)
    exact (Nat.le_min.mp h).1
  have hden : 0 < ((2 * n : ℕ) : ℝ) := by
    positivity
  have hnum : (t : ℝ) - 1 ≤ ((2 * n : ℕ) : ℝ) := by
    norm_num [Nat.cast_mul]
    nlinarith [show (t : ℝ) ≤ (n : ℝ) by exact_mod_cast ht_le_n]
  have hdiv : ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).mpr hnum
  have hfac :
      0 ≤ 1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ) :=
    sub_nonneg.mpr hdiv
  have hexp :
      0 ≤ (t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)) :=
    mul_nonneg (by positivity) hfac
  have hpow0 :
      0 ≤ η ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))) :=
    Real.rpow_nonneg hη0 _
  have hpow1 :
      η ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ))) ≤ 1 :=
    Real.rpow_le_one hη0 hη1 hexp
  have hcoef :
      (η ^ ((t : ℝ) * (1 - ((t : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 ≤ 1 := by
    simpa using ((sq_le_sq₀ hpow0 (by norm_num)).mpr hpow1)
  have hnonneg : 0 ≤ l2NormSq (degreeProj t f) := by
    unfold l2NormSq l2Inner avg
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro S _
      exact mul_self_nonneg _
    · exact Nat.cast_nonneg _
  simpa using mul_le_mul_of_nonneg_right hcoef hnonneg

/-- The normalized `L^p` norm `(E |f|^p)^(1/p)` on the balanced slice, in which ABSS25 states
hypercontractivity. -/

noncomputable def matchingSliceLpNorm
    {n : ℕ} (p : ℝ) (f : Slice (2 * n) n → ℝ) : ℝ :=
  (Probability.avg (fun S : Slice (2 * n) n => |f S| ^ p)) ^ (1 / p)

lemma matchingAvg_rpow_le_rpow_avg
    {α : Type*} [Fintype α] [Nonempty α]
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    Probability.avg (fun a => g a ^ r) ≤ (Probability.avg g) ^ r := by
  unfold Probability.avg
  set N := Fintype.card α
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  let w : α → ℝ := fun _ => (1 : ℝ) / N
  have hw_nonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ w a := by
    intro a ha
    exact div_nonneg zero_le_one (le_of_lt hN_pos)
  have hw_sum : ∑ a ∈ (Finset.univ : Finset α), w a = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hN_ne]
  have hmem : ∀ a ∈ (Finset.univ : Finset α), g a ∈ Set.Ici (0 : ℝ) := by
    intro a ha
    exact hg a
  have hjensen := ConcaveOn.le_map_sum
    (Real.concaveOn_rpow (le_of_lt hr0) hr1)
    hw_nonneg hw_sum hmem
  have lhs_eq :
      1 / N * ∑ a, (g a) ^ r =
        ∑ a ∈ (Finset.univ : Finset α), w a • (g a) ^ r := by
    simp only [w, smul_eq_mul]
    rw [Finset.mul_sum]
  have rhs_eq :
      (1 / N * ∑ a, g a) ^ r =
        (∑ a ∈ (Finset.univ : Finset α), w a • g a) ^ r := by
    congr 1
    simp only [w, smul_eq_mul]
    rw [Finset.mul_sum]
  calc
    (∑ a, g a ^ r) / N = 1 / N * ∑ a, g a ^ r := by
      field_simp [hN_ne]
    _ ≤ (1 / N * ∑ a, g a) ^ r := by
      rw [lhs_eq, rhs_eq]
      exact hjensen
    _ = ((∑ a, g a) / N) ^ r := by
      congr 1
      field_simp [hN_ne]

theorem matchingSliceLpNorm_mono
    {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (f : Slice (2 * n) n → ℝ) :
    matchingSliceLpNorm p f ≤ matchingSliceLpNorm q f := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let r : ℝ := p / q
  have hr0 : 0 < r := div_pos hp hq
  have hr1 : r ≤ 1 := (div_le_one hq).mpr hpq
  have hJ := @matchingAvg_rpow_le_rpow_avg
    (Slice (2 * n) n) inferInstance hSliceNonempty r hr0 hr1
    (fun S => |f S| ^ q) (fun S => Real.rpow_nonneg (abs_nonneg (f S)) q)
  have hpow :
      Probability.avg (fun S => |f S| ^ p) ≤
        (Probability.avg (fun S => |f S| ^ q)) ^ r := by
    convert hJ using 1
    · apply Probability.avg_eq_of_const
      intro S
      rw [← Real.rpow_mul (abs_nonneg (f S))]
      congr 1
      dsimp [r]
      field_simp [ne_of_gt hq]
  have hqavg : 0 ≤ Probability.avg (fun S => |f S| ^ q) :=
    @Probability.avg_nonneg (Slice (2 * n) n) inferInstance hSliceNonempty
      (fun S => |f S| ^ q)
      (fun S => Real.rpow_nonneg (abs_nonneg (f S)) q)
  have hp_inv : 0 ≤ 1 / p := le_of_lt (one_div_pos.mpr hp)
  calc
    matchingSliceLpNorm p f ≤
        ((Probability.avg (fun S => |f S| ^ q)) ^ r) ^ (1 / p) := by
      unfold matchingSliceLpNorm
      exact Real.rpow_le_rpow
        (@Probability.avg_nonneg (Slice (2 * n) n) inferInstance hSliceNonempty
          (fun S => |f S| ^ p)
          (fun S => Real.rpow_nonneg (abs_nonneg (f S)) p)) hpow hp_inv
    _ = matchingSliceLpNorm q f := by
      unfold matchingSliceLpNorm
      rw [← Real.rpow_mul hqavg]
      congr 1
      dsimp [r]
      field_simp [ne_of_gt hp, ne_of_gt hq]

/-- ABSS25 Lemma 3.11: hypercontractivity of the noise operator. For `n ≥ 2`, `0 < η ≤ 1` and
`1 < p ≤ q ≤ 8` with `(q - 1)/(p - 1) ≤ 1/η`, `‖T_η f‖_q ≤ ‖f‖_p`. The noise parameter follows the
convention of Definition 3.10. This is the hypercontractive input to the high-degree part of
`matchingKernelWeight_pairBound`. -/

theorem matchingAbssSliceNoise_hypercontractive
    : ∀ n : ℕ, 2 ≤ n →
      ∀ η p q : ℝ, 0 < η → η ≤ 1 → 1 < p → p ≤ q → q ≤ 8 →
        (q - 1) / (p - 1) ≤ Real.exp (Real.log (1 / η)) →
        ∀ f : Slice (2 * n) n → ℝ,
          matchingSliceLpNorm q (matchingAbssSliceNoise η f) ≤
            matchingSliceLpNorm p f := by
  intro n hn η p q hη0 hη1 hp hpq hq8 hratio f
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq : 0 < q := lt_of_lt_of_le hp0 hpq
  let τ : ℝ := ((2 * n - 1 : ℕ) : ℝ) / 2 * Real.log (1 / η)
  have hden_nat : 0 < 2 * n - 1 := by omega
  have hden : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hden_nat
  have hηinv : 1 ≤ 1 / η := by
    apply (le_div_iff₀ hη0).2
    nlinarith
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg hηinv
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have htime :
      (n : ℝ) / (2 * n - 1 : ℕ) * τ =
        (n : ℝ) / 2 * Real.log (1 / η) := by
    dsimp [τ]
    field_simp [ne_of_gt hden]
  have harg :
      τ * (2 / (2 * n - 1 : ℕ)) = Real.log (1 / η) := by
    dsimp [τ]
    field_simp [ne_of_gt hden]
  have hexpη : Real.exp (Real.log (1 / η)) = 1 / η :=
    Real.exp_log (by positivity)
  have hratio' : (q - 1) / (p - 1) ≤ 1 / η := by
    calc
      (q - 1) / (p - 1) ≤ Real.exp (Real.log (1 / η)) := by
        simpa only [one_mul] using hratio
      _ = 1 / η := hexpη
  have hpminus : 0 < p - 1 := sub_pos.mpr hp
  have hqminus : q - 1 ≤ (1 / η) * (p - 1) :=
    (div_le_iff₀ hpminus).mp hratio'
  have hQeq :
      matchingAllTranspositionGrossQp (n := n) p τ =
        1 + (p - 1) * (1 / η) := by
    dsimp [matchingAllTranspositionGrossQp]
    rw [harg, hexpη]
  have hqQ : q ≤ matchingAllTranspositionGrossQp (n := n) p τ := by
    rw [hQeq]
    nlinarith
  have hsigned :
      matchingSliceLpNorm q (matchingAllTranspositionHeat τ f) ≤
        matchingSliceLpNorm q
          (matchingAllTranspositionHeat τ (fun T => |f T|)) := by
    have hpoint :
        ∀ S : Slice (2 * n) n,
          |matchingAllTranspositionHeat τ f S| ≤
            matchingAllTranspositionHeat τ (fun T => |f T|) S := by
      intro S
      rw [matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ f,
        matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ
          (fun T => |f T|)]
      exact matchingPoissonHeat_abs_le hn (by positivity) f S
    have hright_nonneg :
        ∀ S : Slice (2 * n) n,
          0 ≤ matchingAllTranspositionHeat τ (fun T => |f T|) S := by
      intro S
      rw [matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ
        (fun T => |f T|)]
      exact matchingPoissonHeat_nonneg hn (by positivity) (fun T => |f T|)
        (fun T => abs_nonneg (f T)) S
    have hpow :
        ∀ S : Slice (2 * n) n,
          |matchingAllTranspositionHeat τ f S| ^ q ≤
            matchingAllTranspositionHeat τ (fun T => |f T|) S ^ q := by
      intro S
      exact Real.rpow_le_rpow (abs_nonneg _)
        (hpoint S) (le_of_lt hq)
    have havg :
        Probability.avg (fun S => |matchingAllTranspositionHeat τ f S| ^ q) ≤
          Probability.avg (fun S =>
            matchingAllTranspositionHeat τ (fun T => |f T|) S ^ q) :=
      Probability.avg_le_avg hpow
    have hleft_nonneg :
        0 ≤ Probability.avg (fun S =>
          |matchingAllTranspositionHeat τ f S| ^ q) :=
      @Probability.avg_nonneg (Slice (2 * n) n) inferInstance hSliceNonempty
        (fun S => |matchingAllTranspositionHeat τ f S| ^ q)
        (fun S => Real.rpow_nonneg (abs_nonneg _) q)
    have hq_inv : 0 ≤ 1 / q := le_of_lt (one_div_pos.mpr hq)
    unfold matchingSliceLpNorm
    apply Real.rpow_le_rpow hleft_nonneg ?_ hq_inv
    simpa [abs_of_nonneg (hright_nonneg _)] using havg
  have hmono :=
    matchingSliceLpNorm_mono (f := matchingAllTranspositionHeat τ
      (fun T => |f T|)) (p := q)
      (q := matchingAllTranspositionGrossQp (n := n) p τ)
      hq hqQ
  have hheat_nonneg :
      ∀ S : Slice (2 * n) n,
        0 ≤ matchingAllTranspositionHeat τ (fun T => |f T|) S := by
    intro S
    rw [matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ
      (fun T => |f T|)]
    exact matchingPoissonHeat_nonneg hn (by positivity) (fun T => |f T|)
      (fun T => abs_nonneg (f T)) S
  have hnonneg :
      matchingSliceLpNorm
          (matchingAllTranspositionGrossQp (n := n) p τ)
          (matchingAllTranspositionHeat τ (fun T => |f T|)) ≤
        matchingSliceLpNorm p f := by
    have h :=
      matchingAllTranspositionHeat_hypercontractive_nonneg_p hn p hp
        (fun T => |f T|) (fun T => abs_nonneg (f T)) τ hτ
    simpa [matchingSliceLpNorm, abs_of_nonneg (hheat_nonneg _), abs_abs] using h
  have hnoise :
      matchingAllTranspositionHeat τ f =
        matchingAbssSliceNoise η f := by
    rw [matchingAllTranspositionHeat_eq_matchingPoissonHeat hn τ f,
      htime]
    exact matchingPoissonHeat_eq_matchingAbssSliceNoise hn hη0 f
  calc
    matchingSliceLpNorm q (matchingAbssSliceNoise η f) =
        matchingSliceLpNorm q (matchingAllTranspositionHeat τ f) := by
      rw [hnoise]
    _ ≤ matchingSliceLpNorm q
          (matchingAllTranspositionHeat τ (fun T => |f T|)) := hsigned
    _ ≤ matchingSliceLpNorm
          (matchingAllTranspositionGrossQp (n := n) p τ)
          (matchingAllTranspositionHeat τ (fun T => |f T|)) := hmono
    _ ≤ matchingSliceLpNorm p f := hnonneg

/-- The cube average of the square of the balanced-slice lift is `C(2n, n) / 4^n` times the
slice average of `h²`. This is the Parseval normalization used when the Cayley bound is
transported back to the matching kernel. -/

theorem matchingBalancedSliceLift_sq_avg
    {n : ℕ} (h : Slice (2 * n) n → ℝ) :
    Boolean.CubeFourier.expect
        (fun x => matchingBalancedSliceLift h x ^ 2) =
      ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
        Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) := by
  have hpoint : ∀ x : BooleanCube (2 * n),
      matchingBalancedSliceLift h x ^ 2 =
        matchingBalancedSliceLift (fun S => h S ^ 2) x := by
    intro x
    by_cases hx : (matchingParitySupport x).card = n
    · simp [matchingBalancedSliceLift, hx]
    · simp [matchingBalancedSliceLift, hx]
  rw [show (fun x : BooleanCube (2 * n) =>
      matchingBalancedSliceLift h x ^ 2) =
      matchingBalancedSliceLift (fun S => h S ^ 2) by
        funext x
        exact hpoint x]
  exact matchingBalancedSliceLift_avg (fun S => h S ^ 2)

/-- ABSS25 Lemma 3.5, transported through the balanced-slice lift: there is `C > 0` such that for
`n ≥ 2` and `g` with values in `[0, 1]` and mean `ρ > 0`,
`E_S Σ_T K(S, T) g(S) g(T) ≤ ρ² + (C log n / √n) ρ`. -/

theorem matchingKernelWeight_cayley_pair_bound
    : ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        Probability.avg (fun S : Slice (2 * n) n =>
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * (g S * g T)) ≤
          ρ ^ 2 + (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * ρ := by
  obtain ⟨C, hC, hfourier⟩ :=
    matchingBalancedSliceLift_cayley_mean_zero_fourier_bound
  refine ⟨C, hC, ?_⟩
  intro n hn ρ hρ g hg havg
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  let h : Slice (2 * n) n → ℝ := fun S => g S - ρ
  have hmean : Probability.avg h = 0 := by
    dsimp [h]
    rw [Probability.avg_sub,
      @Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty ρ,
      havg]
    ring
  have hsq : Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) ≤ ρ := by
    have hvar :
        Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) =
          Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) - ρ ^ 2 := by
      dsimp [h]
      rw [show (fun S : Slice (2 * n) n => (g S - ρ) ^ 2) =
          (fun S => g S ^ 2 - 2 * ρ * g S + ρ ^ 2) by
            funext S
            ring]
      rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left]
      rw [@Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty (ρ ^ 2),
        havg]
      ring
    rw [hvar]
    have hsqg : Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) ≤ Probability.avg g := by
      apply Probability.avg_le_avg
      intro S
      have h0 := (hg S).1
      have h1 := (hg S).2
      nlinarith
    calc
      Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) - ρ ^ 2 ≤
          Probability.avg g - ρ ^ 2 := sub_le_sub_right hsqg _
      _ = ρ - ρ ^ 2 := by rw [havg]
      _ ≤ ρ := by nlinarith
  have hpair :
      Probability.avg (fun S : Slice (2 * n) n =>
        ∑ T : Slice (2 * n) n,
          matchingKernelWeight S T * (g S * g T)) =
        ρ ^ 2 + l2Inner h (matchingKernelOperator h) := by
    exact matchingKernelPairForm_eq_centeredQuadratic (by omega) ρ g havg
  have hleft :
      Boolean.CubeFourier.expect (fun x =>
        matchingBalancedSliceLift h x *
          ∑ y : matchingEvenParityCube n,
            matchingEvenParityCayleyWeight y *
              matchingBalancedSliceLift h (matchingCubeXor x y.1)) =
        ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
          l2Inner h (matchingKernelOperator h) := by
    simpa [l2Inner, matchingKernelOperator] using
      (matchingBalancedSliceLift_cayley_bilinear (by omega) h h)
  have hsq_lift :
      Boolean.CubeFourier.expect
          (fun x => matchingBalancedSliceLift h x ^ 2) =
        ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
          Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) := by
    exact matchingBalancedSliceLift_sq_avg h
  have hcpos :
      0 < ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) := by
    have hchoose : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
    exact div_pos (by exact_mod_cast hchoose) (by positivity)
  have hbound := hfourier n (by omega) h hmean
  have hquad :
      l2Inner h (matchingKernelOperator h) ≤
        (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
          Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) := by
    have habs :
        |((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
            l2Inner h (matchingKernelOperator h)| ≤
          (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            (((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
              Probability.avg (fun S : Slice (2 * n) n => h S ^ 2)) := by
      calc
        |((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
            l2Inner h (matchingKernelOperator h)| =
            |Boolean.CubeFourier.expect (fun x =>
              matchingBalancedSliceLift h x *
                ∑ y : matchingEvenParityCube n,
                  matchingEvenParityCayleyWeight y *
                    matchingBalancedSliceLift h (matchingCubeXor x y.1))| := by
          rw [hleft]
        _ ≤ (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            Boolean.CubeFourier.expect
              (fun x => matchingBalancedSliceLift h x ^ 2) := hbound
        _ = (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            (((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
              Probability.avg (fun S : Slice (2 * n) n => h S ^ 2)) := by
          rw [hsq_lift]
    have hmul :
        ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
            l2Inner h (matchingKernelOperator h) ≤
          (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            (((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
              Probability.avg (fun S : Slice (2 * n) n => h S ^ 2)) := by
      exact le_trans (le_abs_self _) habs
    have hmul' :
        ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
            l2Inner h (matchingKernelOperator h) ≤
          ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) *
            ((C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
              Probability.avg (fun S : Slice (2 * n) n => h S ^ 2)) := by
      convert hmul using 1; ring_nf
    exact le_of_mul_le_mul_left hmul' hcpos
  rw [hpair]
  calc
    ρ ^ 2 + l2Inner h (matchingKernelOperator h) ≤
        ρ ^ 2 +
          (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) *
            Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) := by
      simpa [add_comm] using add_le_add_left hquad (ρ ^ 2)
    _ ≤ ρ ^ 2 +
          (C * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) * ρ := by
      have hcoef : 0 ≤ C * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hlog : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
        positivity
      simpa [add_comm] using
        add_le_add_left (mul_le_mul_of_nonneg_left hsq hcoef) (ρ ^ 2)

/-- For `g` with values in `[0, 1]` and mean `ρ`, `‖g - ρ‖² ≤ ρ`. This bounds the Parseval mass
of the high-degree tail in the spectral split. -/

theorem matchingCentered_l2NormSq_le_density
    {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    (g : Slice (2 * n) n → ℝ)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    (havg : Probability.avg g = ρ) :
    l2NormSq (fun S : Slice (2 * n) n => g S - ρ) ≤ ρ := by
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  let h : Slice (2 * n) n → ℝ := fun S => g S - ρ
  have hvar :
      Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) =
        Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) - ρ ^ 2 := by
    dsimp [h]
    rw [show (fun S : Slice (2 * n) n => (g S - ρ) ^ 2) =
        (fun S => g S ^ 2 - 2 * ρ * g S + ρ ^ 2) by
          funext S
          ring]
    rw [Probability.avg_add, Probability.avg_sub, Probability.avg_mul_left]
    rw [@Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty (ρ ^ 2),
      havg]
    ring
  have hsqg :
      Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) ≤ Probability.avg g := by
    apply Probability.avg_le_avg
    intro S
    have h0 := (hg S).1
    have h1 := (hg S).2
    nlinarith
  have hsq : Probability.avg (fun S : Slice (2 * n) n => h S ^ 2) ≤ ρ := by
    rw [hvar]
    calc
      Probability.avg (fun S : Slice (2 * n) n => g S ^ 2) - ρ ^ 2 ≤
          Probability.avg g - ρ ^ 2 := sub_le_sub_right hsqg _
      _ = ρ - ρ ^ 2 := by rw [havg]
      _ ≤ ρ := by nlinarith
  simpa [l2NormSq, l2Inner, pow_two, h] using hsq

/-- The spectral split at the scale `n ≥ 2^256`: there are `α, δ > 0` such that for `g` with values
in `[0, 1]` and mean `ρ > 0`,
`E_S Σ_T K(S, T) g(S) g(T) ≤ ‖T_η g‖² + ρ · 2^(-n^α)` with `η = n^(-δ) / 2`. The proof combines
the low- and high-cutoff coefficient bounds, the vanishing of odd coefficients and the centered
Parseval tail. -/

theorem matchingKernelWeight_highDegree_noise_bound_large
    : ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧
      ∀ n : ℕ, 2 ^ 256 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        Probability.avg (fun S : Slice (2 * n) n =>
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * (g S * g T)) ≤
          l2NormSq (matchingAbssSliceNoise
            ((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)) g) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
  refine ⟨1 / 16, 1 / 256, by norm_num, by norm_num, ?_⟩
  intro n hnN ρ hρ g hg havg
  classical
  have hn2 : 2 ≤ n := by omega
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  obtain ⟨c, hdecomp⟩ :=
    matchingKernelOperator_degreeDecomposition (n := n) (by omega)
  let η : ℝ := (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ))
  let tail : ℝ := Real.rpow 2 (-Real.rpow (n : ℝ) (1 / 16 : ℝ))
  let hlow : Fin (maxDeg (2 * n) n + 1) → Prop := fun s =>
    (s.1 : ℝ) ≤ Real.rpow (n : ℝ) (1 / 4 : ℝ)
  let h : Slice (2 * n) n → ℝ := fun S => g S - ρ
  have hlowScale : (4 : ℝ) ≤ Real.rpow (n : ℝ) (1 / 128 : ℝ) :=
    matchingKernel_low_cutoff_scale hnN
  have hhighScale :
      Real.rpow (n : ℝ) (1 / 16 : ℝ) + 1 ≤
        Real.rpow (n : ℝ) (1 / 4 : ℝ) / 64 :=
    matchingKernel_high_cutoff_scale (by omega)
  have htail0 : 0 ≤ tail := by
    dsimp [tail]
    positivity
  have hcoefLow : ∀ s, hlow s →
      c s ≤
        (η ^ ((s.1 : ℝ) *
          (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 := by
    intro s hs
    dsimp [hlow] at hs
    by_cases hs0 : s.1 = 0
    · rw [show s = ⟨0, by
        have hmax : maxDeg (2 * n) n = n := by
          unfold maxDeg
          rw [show 2 * n - n = n by omega]
          exact Nat.min_self n
        simp [hmax]⟩ by
          apply Fin.ext
          exact hs0]
      rw [matchingKernelSpectralCoeff_zero_eq_one hn2 c hdecomp]
      simp [η]
    · have ht1 : 1 ≤ s.1 := Nat.one_le_iff_ne_zero.mpr hs0
      have ht : s.1 ≤ n := by
        have hslt := s.isLt
        have hmax : maxDeg (2 * n) n = n := by
          unfold maxDeg
          rw [show 2 * n - n = n by omega]
          exact Nat.min_self n
        have hslt' : s.1 < n + 1 := by
          simpa [hmax] using hslt
        omega
      have hcoeff := matchingKernelSpectralCoeff_abs_le_low_cutoff
        n hn2 s.1 ht1 ht hs c hdecomp
      have hend := matchingKernel_low_cutoff_noise_endpoint
        (n := n) (t := s.1) (by omega) ht1 ht hlowScale
      have hle : c s ≤ |c s| := le_abs_self _
      have hcoeff' : |c s| ≤
          Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (s.1 : ℝ))) := by
        simpa only [neg_mul] using hcoeff
      have hbound : c s ≤
          (((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) ^
            ((s.1 : ℝ) *
              (1 - ((s.1 : ℝ) - 1) / ((2 * n : ℕ) : ℝ)))) ^ 2 :=
        hle.trans (hcoeff'.trans hend)
      simpa [η] using hbound
  have hcoefHigh : ∀ s, ¬ hlow s → c s ≤ tail := by
    intro s hs
    dsimp [hlow] at hs
    have hhigh : Real.rpow (n : ℝ) (1 / 4 : ℝ) < (s.1 : ℝ) :=
      lt_of_not_ge hs
    have hnR : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    have hroot : (1 : ℝ) < Real.rpow (n : ℝ) (1 / 4 : ℝ) := by
      have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
        hnR (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))
      simpa [Real.rpow_one] using h
    have ht2 : 2 ≤ s.1 := by
      have htR : (1 : ℝ) < (s.1 : ℝ) := lt_trans hroot hhigh
      have htNat : 1 < s.1 := by exact_mod_cast htR
      omega
    have ht : s.1 ≤ n := by
      have hslt := s.isLt
      have hmax : maxDeg (2 * n) n = n := by
        unfold maxDeg
        rw [show 2 * n - n = n by omega]
        exact Nat.min_self n
      have hslt' : s.1 < n + 1 := by
        simpa [hmax] using hslt
      omega
    by_cases htEven : Even s.1
    · have hcoeff := matchingKernelSpectralCoeff_abs_le_high_cutoff
        n hn2 s.1 ht2 ht htEven hhigh c hdecomp
      have hend := matchingKernel_high_cutoff_noise_tail_endpoint
        (n := n) (t := s.1) hn2 hhigh hhighScale
      have hle : c s ≤ |c s| := le_abs_self _
      have hcoeff' : |c s| ≤
          Real.rpow (n : ℝ) (-((1 / 64 : ℝ) * (s.1 : ℝ))) +
            Real.rpow 2 (-((s.1 : ℝ) / 4)) := by
        simpa only [neg_mul] using hcoeff
      have hbound : c s ≤
          Real.rpow 2 (-Real.rpow (n : ℝ) (1 / 16 : ℝ)) :=
        hle.trans (hcoeff'.trans hend)
      simpa [tail] using hbound
    · have hcoeff := matchingKernelSpectralCoeff_eq_perm_avg
        hn2 ht c hdecomp
      have hzero : c s = 0 := by
        calc
          c s = Probability.avg (fun pr : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
              Probability.avg (fun b : BooleanCube n =>
                ∏ i : Fin s.1,
                  matchingKernelSpectralFactor ht pr.1 pr.2 b i)) := by
            simpa using hcoeff
          _ = Probability.avg (fun _ : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
              (0 : ℝ)) := by
            apply Probability.avg_eq_of_const
            intro pr
            have htOdd : Odd s.1 := by
              rcases Nat.even_or_odd s.1 with he | ho
              · exact (htEven he).elim
              · exact ho
            exact matchingKernelSpectralCoeff_zero_of_odd
              ht htOdd pr.1 pr.2
          _ = 0 := by simp [Probability.avg_const]
      rw [hzero]
      exact htail0
  have hquad := matchingKernel_degreeSquares_le_noise_of_coeff_bounds
    hn2 η tail htail0 c hdecomp h hlow hcoefLow hcoefHigh
  have hmass := matchingCentered_l2NormSq_le_density hn2 ρ g hg havg
  have hpair := matchingKernelPairForm_eq_centeredQuadratic
    (by omega) ρ g havg
  have htransport := matchingAbssSliceNoise_centered_transport
    hn2 ρ η g havg
  rw [hpair]
  calc
    ρ ^ 2 + l2Inner h (matchingKernelOperator h) ≤
        ρ ^ 2 +
          (l2NormSq (matchingAbssSliceNoise η h) +
            tail * l2NormSq h) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left hquad (ρ ^ 2)
    _ ≤ ρ ^ 2 +
          (l2NormSq (matchingAbssSliceNoise η h) + tail * ρ) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left
          (add_le_add_left (mul_le_mul_of_nonneg_left hmass htail0)
            (l2NormSq (matchingAbssSliceNoise η h))) (ρ ^ 2)
    _ = l2NormSq (matchingAbssSliceNoise η g) + ρ * tail := by
      rw [htransport]
      ring
    _ = l2NormSq (matchingAbssSliceNoise
          ((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-(1 / 256 : ℝ))) g) +
          ρ * Real.rpow 2 (-Real.rpow (n : ℝ) (1 / 16 : ℝ)) := by
      rfl

/-- ABSS25 Lemma 3.13 (spectral split), with noise parameter `η = (2 n^δ)⁻¹`: the statement of
`matchingKernelWeight_highDegree_noise_bound_large`. The factor `2` gives `η ≤ 1/2`, so the
exponent `p = 1/(1 - η)` with which `matchingKernelWeight_pairBound` applies hypercontractivity
from `L^p` to `L^2` satisfies `p ≤ 2`. -/

theorem matchingKernelWeight_highDegree_noise_bound
    : ∃ α δ : ℝ, 0 < α ∧ 0 < δ ∧
      ∀ n : ℕ, 2 ^ 256 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        Probability.avg (fun S : Slice (2 * n) n =>
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * (g S * g T)) ≤
          l2NormSq (matchingAbssSliceNoise
            ((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)) g) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
  obtain ⟨α, δ, hα, hδ, hbound⟩ :=
    matchingKernelWeight_highDegree_noise_bound_large
  refine ⟨α, δ, hα, hδ, ?_⟩
  intro n hnN ρ hρ g hg havg
  exact hbound n hnN ρ hρ g hg havg

/-- The bound of Lemma 5.1 for the matching kernel: there is `α > 0` such that for `n ≥ 2^256`
and `g` with values in `[0, 1]` and mean `ρ > 0`,
`E_S Σ_T K(S, T) g(S) g(T) ≤ ρ^(2 - 2/n^α) + ρ · 2^(-n^α)`. It combines the spectral split with
hypercontractivity (TR26-152 Appendix B, following ABSS25 Lemma 3.2). -/

theorem matchingKernelWeight_pairBound
    : ∃ α : ℝ, 0 < α ∧
      ∀ n : ℕ, 2 ^ 256 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        Probability.avg (fun S : Slice (2 * n) n =>
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * (g S * g T)) ≤
          Real.rpow ρ (2 - 2 / Real.rpow (n : ℝ) α) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
  obtain ⟨α₀, δ, hα₀, hδ, hsplit⟩ := matchingKernelWeight_highDegree_noise_bound
  refine ⟨min α₀ δ, lt_min hα₀ hδ, ?_⟩
  intro n hn ρ hρ g hg havg
  have hSliceNonempty : Nonempty (Slice (2 * n) n) :=
    Fintype.card_pos_iff.mp (card_slice_pos (by omega))
  have hρ1 : ρ ≤ 1 := by
    have hle :
        Probability.avg g ≤ Probability.avg (fun _ : Slice (2 * n) n => (1 : ℝ)) := by
      apply Probability.avg_le_avg
      intro z
      exact (hg z).2
    calc
      ρ = Probability.avg g := havg.symm
      _ ≤ Probability.avg (fun _ : Slice (2 * n) n => (1 : ℝ)) := hle
      _ = 1 := @Probability.avg_const (Slice (2 * n) n) inferInstance hSliceNonempty 1
  by_cases hn2 : 2 ≤ n
  · let η : ℝ := (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)
    let p : ℝ := 1 / (1 - η)
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hnRpos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (show 0 < n by omega)
    have hpow0 : 0 ≤ Real.rpow (n : ℝ) (-δ) :=
      Real.rpow_nonneg (by positivity) _
    have hpowpos : 0 < Real.rpow (n : ℝ) (-δ) :=
      Real.rpow_pos_of_pos hnRpos _
    have hpow1 : Real.rpow (n : ℝ) (-δ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
    have hη0 : 0 < η := by
      dsimp [η]
      positivity
    have hηhalf : η ≤ 1 / 2 := by
      dsimp [η]
      change (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ) ≤ 1 / 2
      nlinarith [hpow1]
    have hη1 : η < 1 := by linarith [hηhalf]
    have hden : 0 < 1 - η := by linarith
    have hp1 : 1 < p := by
      dsimp [p]
      apply (lt_div_iff₀ hden).2
      linarith
    have hp2 : p ≤ 2 := by
      dsimp [p]
      apply (div_le_iff₀ hden).2
      nlinarith [hηhalf]
    have hratio : (2 - 1) / (p - 1) ≤ Real.exp (Real.log (1 / η)) := by
      let x : ℝ := Real.rpow (n : ℝ) (-δ)
      have hx : 0 < x := hpowpos
      have hx1 : x ≤ 1 := hpow1
      have hdenx : 0 < 1 - x / 2 := by linarith
      have hpden : 0 < 1 / (1 - x / 2) - 1 := by
        have : 1 < 1 / (1 - x / 2) := by
          apply (lt_div_iff₀ hdenx).2
          linarith
        linarith
      have h2x : 0 < 2 - x := by linarith
      have hratio_eq :
          1 / (1 / (1 - x / 2) - 1) = (2 - x) / x := by
        field_simp [ne_of_gt hdenx, ne_of_gt hx, ne_of_gt hpden, ne_of_gt h2x]
        ring
      have hratio0' :
          1 / (1 / (1 - x / 2) - 1) ≤ 1 / (x / 2) := by
        rw [hratio_eq]
        apply (div_le_div_iff₀ hx (by positivity)).2
        nlinarith [sq_nonneg x]
      have hxeq : η = x / 2 := by
        dsimp [η, x]
        ring
      have hratio0 :
          (2 - 1) / (1 / (1 - η) - 1) ≤ 1 / η := by
        calc
          (2 - 1) / (1 / (1 - η) - 1) =
              1 / (1 / (1 - x / 2) - 1) := by
                rw [hxeq]
                norm_num
          _ ≤ 1 / (x / 2) := hratio0'
          _ = 1 / η := by rw [hxeq]
      have hratio_p : (2 - 1) / (p - 1) ≤ 1 / η := by
        dsimp [p]
        simpa using hratio0
      calc
        (2 - 1) / (p - 1) ≤ 1 / η := hratio_p
        _ = Real.exp (Real.log (1 / η)) := by
          rw [Real.exp_log (by positivity)]
    have hhc :=
      matchingAbssSliceNoise_hypercontractive n hn2 η p 2 hη0
        (le_of_lt hη1) hp1 hp2 (by norm_num) hratio g
    have hLp_g : matchingSliceLpNorm p g ≤ Real.rpow ρ (1 / p) := by
      unfold matchingSliceLpNorm
      have habs_g :
          (fun z : Slice (2 * n) n => |g z| ^ p) =
            (fun z => g z ^ p) := by
        funext z
        rw [abs_of_nonneg (hg z).1]
      rw [habs_g]
      simpa [havg] using
        (avg_rpow_norm_le_mean_rpow_of_unit_interval p (le_of_lt hp1) g hg)
    have hnorm :
        matchingSliceLpNorm 2 (matchingAbssSliceNoise η g) ≤
          Real.rpow ρ (1 / p) :=
      le_trans hhc hLp_g
    have hnorm_nonneg :
        0 ≤ matchingSliceLpNorm 2 (matchingAbssSliceNoise η g) := by
      unfold matchingSliceLpNorm
      apply Real.rpow_nonneg
      exact @Probability.avg_nonneg (Slice (2 * n) n) inferInstance hSliceNonempty
        (fun S => |matchingAbssSliceNoise η g S| ^ 2)
        (fun S => Real.rpow_nonneg (abs_nonneg _) _)
    have hsqnorm :
        (matchingSliceLpNorm 2 (matchingAbssSliceNoise η g)) ^ (2 : ℕ) ≤
          (Real.rpow ρ (1 / p)) ^ (2 : ℕ) :=
      (sq_le_sq₀ hnorm_nonneg (Real.rpow_nonneg (le_of_lt hρ) _)).2 hnorm
    have hl2norm :
        l2NormSq (matchingAbssSliceNoise η g) =
          (matchingSliceLpNorm 2 (matchingAbssSliceNoise η g)) ^ (2 : ℕ) := by
      have habs :
          (fun z : Slice (2 * n) n =>
            |matchingAbssSliceNoise η g z| ^ (2 : ℝ)) =
          (fun z => matchingAbssSliceNoise η g z *
            matchingAbssSliceNoise η g z) := by
        funext z
        have h := Real.rpow_two |matchingAbssSliceNoise η g z|
        have h' := sq_abs (matchingAbssSliceNoise η g z)
        exact h.trans (by simp [pow_two])
      have havg_nonneg :
          0 ≤ Probability.avg (fun z : Slice (2 * n) n =>
            matchingAbssSliceNoise η g z * matchingAbssSliceNoise η g z) :=
        @Probability.avg_nonneg (Slice (2 * n) n) inferInstance hSliceNonempty
          (fun z =>
            matchingAbssSliceNoise η g z * matchingAbssSliceNoise η g z)
          (fun z => mul_self_nonneg _)
      unfold l2NormSq l2Inner matchingSliceLpNorm
      rw [habs]
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul havg_nonneg]
      norm_num
    have hnoise :
        l2NormSq (matchingAbssSliceNoise
          ((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)) g) ≤
          Real.rpow ρ (2 - Real.rpow (n : ℝ) (-δ)) := by
      rw [hl2norm]
      calc
        (matchingSliceLpNorm 2 (matchingAbssSliceNoise η g)) ^ (2 : ℕ) ≤
            (Real.rpow ρ (1 / p)) ^ (2 : ℕ) := hsqnorm
        _ = Real.rpow ρ (2 - Real.rpow (n : ℝ) (-δ)) := by
          change (ρ ^ (1 / p) : ℝ) ^ (2 : ℕ) =
            ρ ^ (2 - (n : ℝ) ^ (-δ))
          dsimp [p, η]
          have hden' : 0 < 1 - (1 / 2 : ℝ) *
              (n : ℝ) ^ (-δ) := by
            change 0 < 1 - (1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)
            nlinarith [hpow1]
          rw [← Real.rpow_natCast]
          rw [← Real.rpow_mul (le_of_lt hρ)]
          congr 1
          field_simp [ne_of_gt hden']
          ring
    have hlow_exp :
        Real.rpow ρ (2 - Real.rpow (n : ℝ) (-δ)) ≤
          Real.rpow ρ
            (2 - 2 / Real.rpow (n : ℝ) (min α₀ δ)) := by
      have hαδ : min α₀ δ ≤ δ := min_le_right _ _
      have hpowαδ : Real.rpow (n : ℝ) (min α₀ δ) ≤
          Real.rpow (n : ℝ) δ :=
        Real.rpow_le_rpow_of_exponent_le hnR hαδ
      have hpowαpos : 0 < Real.rpow (n : ℝ) (min α₀ δ) :=
        Real.rpow_pos_of_pos hnRpos _
      have hinv : 1 / Real.rpow (n : ℝ) δ ≤
          1 / Real.rpow (n : ℝ) (min α₀ δ) :=
        one_div_le_one_div_of_le hpowαpos hpowαδ
      have htwo : 1 / Real.rpow (n : ℝ) δ ≤
          2 / Real.rpow (n : ℝ) (min α₀ δ) := by
        calc
          1 / Real.rpow (n : ℝ) δ ≤
              1 / Real.rpow (n : ℝ) (min α₀ δ) := hinv
          _ ≤ 2 / Real.rpow (n : ℝ) (min α₀ δ) := by
            apply (div_le_div_iff_of_pos_right hpowαpos).2
            norm_num
      have hnneg : Real.rpow (n : ℝ) (-δ) =
          1 / Real.rpow (n : ℝ) δ := by
        change (n : ℝ) ^ (-δ) = 1 / (n : ℝ) ^ δ
        rw [Real.rpow_neg (by positivity)]
        simp [one_div]
      rw [hnneg]
      apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
      linarith
    have hα0 : min α₀ δ ≤ α₀ := min_le_left _ _
    have hpow_tail : Real.rpow (n : ℝ) (min α₀ δ) ≤
        Real.rpow (n : ℝ) α₀ :=
      Real.rpow_le_rpow_of_exponent_le hnR hα0
    have htail_exp : -Real.rpow (n : ℝ) α₀ ≤
        -Real.rpow (n : ℝ) (min α₀ δ) := by
      linarith
    have htail : Real.rpow 2 (-Real.rpow (n : ℝ) α₀) ≤
        Real.rpow 2 (-Real.rpow (n : ℝ) (min α₀ δ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact htail_exp
    have hsplit_n := hsplit n hn ρ hρ g hg havg
    calc
      Probability.avg (fun S : Slice (2 * n) n =>
          ∑ T : Slice (2 * n) n,
            matchingKernelWeight S T * (g S * g T)) ≤
          l2NormSq (matchingAbssSliceNoise
            ((1 / 2 : ℝ) * Real.rpow (n : ℝ) (-δ)) g) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α₀) := hsplit_n
      _ ≤ Real.rpow ρ (2 - Real.rpow (n : ℝ) (-δ)) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α₀) := by
        exact add_le_add hnoise le_rfl
      _ ≤ Real.rpow ρ (2 - 2 / Real.rpow (n : ℝ) (min α₀ δ)) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) (min α₀ δ)) := by
        exact add_le_add hlow_exp
          (mul_le_mul_of_nonneg_left htail (le_of_lt hρ))
  · have hn1 : n = 1 := by omega
    subst n
    have hbase :
        Probability.avg (fun S : Slice 2 1 =>
          ∑ T : Slice 2 1,
            matchingKernelWeight (n := 1) S T * (g S * g T)) ≤ 1 := by
      have hterm : ∀ S T : Slice 2 1,
          matchingKernelWeight (n := 1) S T * (g S * g T) ≤
            matchingKernelWeight (n := 1) S T := by
        intro S T
        have hw : 0 ≤ matchingKernelWeight (n := 1) S T :=
          matchingKernelWeight_nonneg (n := 1) S T
        have hprod : g S * g T ≤ 1 := by
          calc
            g S * g T ≤ 1 * g T :=
              mul_le_mul_of_nonneg_right (hg S).2 (hg T).1
            _ ≤ 1 * 1 :=
              mul_le_mul_of_nonneg_left (hg T).2 (by norm_num)
            _ = 1 := by norm_num
        simpa using (mul_le_mul_of_nonneg_left hprod hw)
      have hsum : ∀ S : Slice 2 1,
          (∑ T : Slice 2 1,
            matchingKernelWeight (n := 1) S T * (g S * g T)) ≤ 1 := by
        intro S
        calc
          (∑ T : Slice 2 1,
              matchingKernelWeight (n := 1) S T * (g S * g T)) ≤
              ∑ T : Slice 2 1, matchingKernelWeight (n := 1) S T :=
            Finset.sum_le_sum (fun T _ => hterm S T)
          _ = 1 := matchingKernelWeight_sum_eq_one (n := 1) S
      calc
        Probability.avg (fun S : Slice 2 1 =>
            ∑ T : Slice 2 1,
              matchingKernelWeight (n := 1) S T * (g S * g T)) ≤
            Probability.avg (fun _ : Slice 2 1 => (1 : ℝ)) := by
          apply Probability.avg_le_avg
          exact hsum
        _ = 1 := by simp [Probability.avg_const]
    calc
      Probability.avg (fun S : Slice (2 * 1) 1 =>
          ∑ T : Slice (2 * 1) 1,
            matchingKernelWeight S T * (g S * g T)) ≤ 1 := by
        simpa using hbase
      _ ≤ _ := by
        have htail0 : 0 ≤ Real.rpow 2 (-Real.rpow (1 : ℝ) (min α₀ δ)) :=
          Real.rpow_nonneg (by norm_num) _
        have htail : 0 ≤ ρ *
            Real.rpow 2 (-Real.rpow (1 : ℝ) (min α₀ δ)) :=
          mul_nonneg (le_of_lt hρ) htail0
        have hsimple : (1 : ℝ) ≤ 1 + ρ *
            Real.rpow 2 (-Real.rpow (1 : ℝ) (min α₀ δ)) := by
          linarith
        simpa using hsimple

/-- The bound of Lemma 5.1 for the matching kernel moment `matchingKernelMoment g`. -/
theorem matchingKernelMoment_le_abss_endpoint
    : ∃ α : ℝ, 0 < α ∧
      ∀ n : ℕ, 2 ^ 256 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        matchingKernelMoment g ≤
          Real.rpow ρ (2 - 2 / Real.rpow (n : ℝ) α) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
  obtain ⟨α, hα, hbound⟩ := matchingKernelWeight_pairBound
  refine ⟨α, hα, ?_⟩
  intro n hn ρ hρ g hg havg
  rw [matchingKernelMoment_eq_matchingKernelWeight_sum]
  exact hbound n hn ρ hρ g hg havg

/-- TR26-152 Lemma 5.1: there is `α > 0` such that for `n ≥ 2^256` and every
`g : Slice (2 * n) n → ℝ` with values in `[0, 1]` and mean `ρ > 0`,
`matchingSamplingMoment g ≤ ρ^(2 - 2/n^α) + ρ · 2^(-n^α)`. The paper's ambient dimension `n` is
`2 * n` here, and the bound is stated in terms of the half-dimension `n`. -/
theorem lemma51_matching_sampling
    : ∃ α : ℝ, 0 < α ∧
      ∀ n : ℕ, 2 ^ 256 ≤ n →
      ∀ ρ : ℝ, 0 < ρ →
      ∀ g : Slice (2 * n) n → ℝ,
        (∀ z, 0 ≤ g z ∧ g z ≤ 1) →
        Probability.avg g = ρ →
        matchingSamplingMoment g ≤
          Real.rpow ρ (2 - 2 / Real.rpow (n : ℝ) α) +
            ρ * Real.rpow 2 (-Real.rpow (n : ℝ) α) := by
  obtain ⟨α, hα, hbound⟩ := matchingKernelMoment_le_abss_endpoint
  refine ⟨α, hα, ?_⟩
  intro n hn ρ hρ g hg havg
  rw [matchingSamplingMoment_eq_matchingKernelMoment]
  exact hbound n hn ρ hρ g hg havg

end
end Slice.LowDegreeTest
