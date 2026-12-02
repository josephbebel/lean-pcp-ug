import Slice.LowDegreeTest.Matching.CompletionFibers
import Slice.LowDegreeTest.Section4.GlobalDegree
import Slice.LowDegreeTest.Matching.SemanticFamily
import Probability.Events.Averaging
import PCP.Composition.Soundness

/-!
# TR26-152 Claim 4.4 and Proposition 4.2: the global error

The global function built from coherent local polynomials has error probability at most the
local error bound (`claim44_globalError_eventProb_le`). Together with Claim 4.4 this gives a
degree-`d` global function close to `f` whenever every matching restriction is close
(`proposition42_global_completion`), and the contrapositive form of Proposition 4.2
(`proposition42_distance_contrapositive`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

lemma card_booleanCube_product {n₁ n₀ : ℕ} :
    Fintype.card (BooleanCube n₁ × BooleanCube n₀) = 2 ^ (n₁ + n₀) := by
  simp only [BooleanCube, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  exact (pow_add 2 n₁ n₀).symm

lemma matchingError_eventProb_eq_card_div {n₁ n₀ : ℕ} {G : Type*}
    [AddCommGroup G] (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G) :
    Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
      y ∈ matchingErrorSet M f p) =
      ((matchingErrorSet M f p).card : ℝ) /
        (Fintype.card (BooleanCube n₁ × BooleanCube n₀) : ℝ) := by
  classical
  unfold Probability.eventProb Probability.avg
  simp [matchingErrorSet, Finset.card_filter]

/-- If the matching error set of `p` has at most `δ · 2^(n₁ + n₀)` points, then a uniformly random
point of `BooleanCube n₁ × BooleanCube n₀` lies in it with probability at most `δ`. -/
theorem matchingError_eventProb_le_of_card_bound
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (δ : ℚ)
    (herror : ((matchingErrorSet M f p).card : ℚ) ≤
      δ * (2 : ℚ) ^ (n₁ + n₀)) :
    Probability.eventProb (fun y : BooleanCube n₁ × BooleanCube n₀ =>
      y ∈ matchingErrorSet M f p) ≤ (δ : ℝ) := by
  rw [matchingError_eventProb_eq_card_div, card_booleanCube_product]
  have herrorR :
      ((matchingErrorSet M f p).card : ℝ) ≤
        (δ : ℝ) * (2 : ℝ) ^ (n₁ + n₀) := by
    exact_mod_cast herror
  have hden : (0 : ℝ) < (2 : ℝ) ^ (n₁ + n₀) := by positivity
  rw [Nat.cast_pow]
  exact (div_le_iff₀ hden).mpr (by
    simpa [mul_comm] using herrorR)

/-- The global error bound in Claim 4.4 of TR26-152. Let `F` be a global function whose
completion along every perfect matching `M` agrees with the local polynomial `p M`, and suppose
every matching error set has at most `δ · 2^(n₁ + n₀)` points. Then `F` differs from `f` with
probability at most `δ` at a uniform point of `BooleanCube n₁ × Slice (2 * n₀) n₀`. The point
`z₀` only witnesses that the domain is nonempty. -/
theorem claim44_globalError_eventProb_le
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (δ : ℚ)
    (herror : ∀ M : PerfectMatching n₀,
      ((matchingErrorSet M f (p M)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G)
    (hF : ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁)
      (b : BooleanCube n₀),
      F (x, matchingCompletion M b) =
        GroupPolynomial.eval (p M) matchingCoordinate (x, b))
    (z₀ : BooleanCube n₁ × Slice (2 * n₀) n₀) :
    Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
      z ∈ globalErrorSet f F) ≤ (δ : ℝ) := by
  classical
  let Ω := PerfectMatching n₀ × (BooleanCube n₁ × BooleanCube n₀)
  let β := BooleanCube n₁ × Slice (2 * n₀) n₀
  let map : Ω → β := matchingCompletionMap
  let globalEvent : β → Prop := fun z => z ∈ globalErrorSet f F
  let localEvent : Ω → Prop := fun q =>
    q.2 ∈ matchingErrorSet q.1 f (p q.1)
  have hMatchNonempty : Nonempty (PerfectMatching n₀) :=
    perfectMatching_nonempty n₀
  have hpull (q : Ω) :
      localEvent q ↔ globalEvent (map q) := by
    have hset := matchingErrorSet_eq_globalError_preimage
      (M := q.1) (f := f) (p := p q.1) (F := F) (hF := hF q.1)
    dsimp [localEvent, globalEvent, map]
    rw [hset]
    simp [matchingCompletionMap]
  have hfiber_nonempty :
      Nonempty (matchingCompletionMapFiber z₀) := by
    obtain ⟨M, b, hb⟩ := exists_matchingCompletion_eq z₀.2
    refine ⟨⟨(M, (z₀.1, b)), ?_⟩⟩
    simp [matchingCompletionMap, hb]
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
  have hlocal : Probability.eventProb localEvent ≤ (δ : ℝ) := by
    refine @Probability.eventProb_prod_le_of_right_fiber_bound
      (PerfectMatching n₀) (BooleanCube n₁ × BooleanCube n₀) _ _
      hMatchNonempty localEvent (δ : ℝ) ?_
    intro M
    simpa [localEvent] using
      matchingError_eventProb_le_of_card_bound M f (p M) δ (herror M)
  calc
    Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
        z ∈ globalErrorSet f F) = Probability.eventProb globalEvent := by rfl
    _ = Probability.eventProb (fun q : Ω => globalEvent (map q)) := hpush.symm
    _ = Probability.eventProb localEvent := by
      apply congrArg (fun E : Ω → Prop => Probability.eventProb E)
      funext q
      exact propext (hpull q).symm
    _ ≤ (δ : ℝ) := hlocal

/-- Proposition 4.2 of TR26-152, in terms of local polynomials. Let `2 ≤ n₀`, `1 ≤ d` and
`d + 1 ≤ n₀`. If for every perfect matching `M` the degree-`≤ d` polynomial `p M` has matching
error set of size at most `δ · 2^(n₁ + n₀)`, with `δ ≤ 2^-(d + 3)`, then some global function `F`
of degree at most `d` on `BooleanCube n₁ × Slice (2 * n₀) n₀` differs from `f` with probability at
most `δ`. -/
theorem proposition42_global_completion
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : ∀ M : PerfectMatching n₀, (p M).HasDegreeAtMost d)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror : ∀ M : PerfectMatching n₀,
      ((matchingErrorSet M f (p M)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀)) :
    ∃ F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G,
      GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
          (fun z => F (z.1, z.2)) ∧
      Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
          z ∈ globalErrorSet f F) ≤ (δ : ℝ) := by
  let localValue := matchingSemanticLocalValue p
  have hrepr := matchingSemanticLocalValue_repr hd hnd f p hp δ hδ herror
  obtain ⟨F, hF⟩ := claim44_exists_globalFunction
    hn hd hnd f localValue p hp δ hδ herror hrepr
  obtain ⟨M₀⟩ := perfectMatching_nonempty n₀
  refine ⟨F, ?_, ?_⟩
  · exact claim44_globalFunction_isPolynomialOfDegreeAtMost F p hp hF
  · exact claim44_globalError_eventProb_le f p δ herror F hF
      ((fun _ => false), matchingCompletion M₀ (fun _ => false))

/-- The restriction of `f` along the perfect matching `M` is `δ`-close to degree `d`: some
polynomial of degree at most `d` in the matching variables differs from it on at most
`δ · 2^(n₁ + n₀)` points of `BooleanCube n₁ × BooleanCube n₀`. -/
def matchingRestrictionClose
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (d : ℕ) (δ : ℚ) : Prop :=
  ∃ p : GroupPolynomial (MatchingVariable n₁ n₀) G,
    p.HasDegreeAtMost d ∧
      ((matchingErrorSet M f p).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀)

/-- Proposition 4.2 of TR26-152 (in contrapositive form). Let `2 ≤ n₀`, `1 ≤ d`, `d + 1 ≤ n₀`
and `δ ≤ 2^-(d + 3)`. If the restriction of `f` along every perfect matching is `δ`-close to
degree `d`, then `f` is `δ`-close to a global function of degree at most `d`. -/
theorem proposition42_distance_contrapositive
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (hclose : ∀ M : PerfectMatching n₀,
      matchingRestrictionClose M f d δ) :
    ∃ F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G,
      GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
          (fun z => F (z.1, z.2)) ∧
        Probability.eventProb (fun z : BooleanCube n₁ × Slice (2 * n₀) n₀ =>
          z ∈ globalErrorSet f F) ≤ (δ : ℝ) := by
  classical
  have hclose' : ∀ M : PerfectMatching n₀,
      ∃ p : GroupPolynomial (MatchingVariable n₁ n₀) G,
        p.HasDegreeAtMost d ∧
          ((matchingErrorSet M f p).card : ℚ) ≤
            δ * (2 : ℚ) ^ (n₁ + n₀) := by
    intro M
    simpa [matchingRestrictionClose] using hclose M
  choose p hp herror using hclose'
  exact proposition42_global_completion hn hd hnd f p hp δ hδ herror

end
end Slice.LowDegreeTest
