import Slice.LowDegreeTest.Section4.Claim43AtCompletion
import Slice.LowDegreeTest.Matching.Chain

/-!
# Claim 4.4: coherence of the local values

Part of Claim 4.4 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over
Boolean Slices* (ECCC TR26-152). Two perfect matchings that complete to the same slice point are
joined by a chain of adjacent matchings all completing to that point
(`MatchingCompletionPath`); applying Claim 4.3 along each step shows that the local values of
any two matchings agree at every slice point they both complete to
(`claim44_matching_value_coherence`). This is what makes the global function of Claim 4.4 well
defined.
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- Along a `MatchingCompletionPath S M N`, the local value of `M` at `(x, S)` equals that of
`N`, provided each `p M` is a degree-`d` polynomial representing the local value of `M` with
error at most `δ * 2^(n₁ + n₀)` against `f`, where `δ ≤ (1 / 2) ^ (d + 3)`. -/
theorem matchingCompletionPath_semantic_value_eq
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (localValue : Finset (Finset (Fin (2 * n₀))) →
      BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : ∀ M : PerfectMatching n₀, (p M).HasDegreeAtMost d)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror : ∀ M : PerfectMatching n₀,
      ((matchingErrorSet M f (p M)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (hrepr : ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁)
      (b : BooleanCube n₀),
      GroupPolynomial.eval (p M) matchingCoordinate (x, b) =
        localValue (matchingEdges M) x (matchingCompletion M b))
    {S : Slice (2 * n₀) n₀} {M N : PerfectMatching n₀}
    (hPath : MatchingCompletionPath S M N) (x : BooleanCube n₁) :
    localValue (matchingEdges M) x S = localValue (matchingEdges N) x S := by
  induction hPath with
  | edgeSet hM hN hEdges =>
      rw [hEdges]
  | @cons M M' N hM hAdjacent hM' hPath ih =>
      obtain ⟨bM, hbM⟩ := hM
      obtain ⟨bM', hbM'⟩ := hM'
      obtain ⟨hcrossing⟩ := matchingAdjacent_crossing hAdjacent
      have hcard := matchingCommonEdges_card_of_adjacent hAdjacent
      have hcomp : matchingCompletion M bM = matchingCompletion M' bM' :=
        hbM.trans hbM'.symm
      have heval := claim43_matchingAdjacent_at_completion
        hn hd hnd hAdjacent hcrossing hcard f (p M) (p M')
        (hp M) (hp M') δ hδ (herror M) (herror M') bM bM' hcomp x
      calc
        localValue (matchingEdges M) x S =
            localValue (matchingEdges M) x (matchingCompletion M bM) := by
          rw [hbM]
        _ = GroupPolynomial.eval (p M) matchingCoordinate (x, bM) :=
          (hrepr M x bM).symm
        _ = GroupPolynomial.eval (p M') matchingCoordinate (x, bM') := heval
        _ = localValue (matchingEdges M') x (matchingCompletion M' bM') :=
          hrepr M' x bM'
        _ = localValue (matchingEdges M') x S := by
          rw [hbM']
        _ = localValue (matchingEdges N) x S := ih

/-- Claim 4.4, coherence: under the hypotheses of `matchingCompletionPath_semantic_value_eq`, if
`matchingCompletion M b = matchingCompletion N c`, then the local values of `M` and `N` at that
common slice point agree. -/
theorem claim44_matching_value_coherence
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 2 ≤ n₀) (hd : 1 ≤ d) (hnd : d + 1 ≤ n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (localValue : Finset (Finset (Fin (2 * n₀))) →
      BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : ∀ M : PerfectMatching n₀, (p M).HasDegreeAtMost d)
    (δ : ℚ) (hδ : δ ≤ (1 / 2 : ℚ) ^ (d + 3))
    (herror : ∀ M : PerfectMatching n₀,
      ((matchingErrorSet M f (p M)).card : ℚ) ≤
        δ * (2 : ℚ) ^ (n₁ + n₀))
    (hrepr : ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁)
      (b : BooleanCube n₀),
      GroupPolynomial.eval (p M) matchingCoordinate (x, b) =
        localValue (matchingEdges M) x (matchingCompletion M b))
    {M N : PerfectMatching n₀} {b c : BooleanCube n₀}
    (hcomp : matchingCompletion M b = matchingCompletion N c)
    (x : BooleanCube n₁) :
    localValue (matchingEdges M) x (matchingCompletion M b) =
      localValue (matchingEdges N) x (matchingCompletion N c) := by
  let S := matchingCompletion M b
  have hPath : MatchingCompletionPath S M N := by
    exact matchingCompletionPath_of_eq hcomp
  have hpathValue := matchingCompletionPath_semantic_value_eq
    hn hd hnd f localValue p hp δ hδ herror hrepr hPath x
  calc
    localValue (matchingEdges M) x (matchingCompletion M b) =
        localValue (matchingEdges M) x S := by
      rfl
    _ = localValue (matchingEdges N) x S := hpathValue
    _ = localValue (matchingEdges N) x (matchingCompletion N c) := by
      have hS : S = matchingCompletion N c := by
        simpa [S] using hcomp
      rw [hS]

end Slice.LowDegreeTest
