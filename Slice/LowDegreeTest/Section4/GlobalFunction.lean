import Slice.LowDegreeTest.Section4.Claim44
import Slice.LowDegreeTest.Matching.CompletionSurjective

/-!
# Claim 4.4: a global function from pairwise consistency

Part of Claim 4.4 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over
Boolean Slices* (ECCC TR26-152): given degree-`d` local polynomials for all perfect matchings
with small errors, there is a function `F` on the mixed domain whose restriction along every
matching is the corresponding local polynomial (`claim44_exists_globalFunction`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- Claim 4.4, existence of the global function. Let `1 ≤ d`, `d + 1 ≤ n₀`, and for each perfect
matching `M` let `p M` be a degree-`d` polynomial that represents the local value of `M` and
disagrees with the matching restriction of `f` on at most `δ * 2^(n₁ + n₀)` points, where
`δ ≤ (1 / 2) ^ (d + 3)`. Then some `F` satisfies `F (x, matchingCompletion M b) = p M` at
`(x, b)` for all `M`, `x`, `b`. `F` is defined at a slice point through any matching completing
to it; Claim 4.4 coherence (`claim44_matching_value_coherence`) makes the choice irrelevant. -/
theorem claim44_exists_globalFunction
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
        localValue (matchingEdges M) x (matchingCompletion M b)) :
    ∃ F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G,
      ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁)
        (b : BooleanCube n₀),
        F (x, matchingCompletion M b) =
          GroupPolynomial.eval (p M) matchingCoordinate (x, b) := by
  classical
  let chosenM : ∀ S : Slice (2 * n₀) n₀, PerfectMatching n₀ :=
    fun S => Classical.choose (exists_matchingCompletion_eq S)
  let chosenB : ∀ S : Slice (2 * n₀) n₀, BooleanCube n₀ :=
    fun S => Classical.choose
      (Classical.choose_spec (exists_matchingCompletion_eq S))
  have hchosen (S : Slice (2 * n₀) n₀) :
      matchingCompletion (chosenM S) (chosenB S) = S := by
    dsimp [chosenM, chosenB]
    exact Classical.choose_spec
      (Classical.choose_spec (exists_matchingCompletion_eq S))
  let F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G :=
    fun z => localValue (matchingEdges (chosenM z.2)) z.1
      (matchingCompletion (chosenM z.2) (chosenB z.2))
  refine ⟨F, ?_⟩
  intro M x b
  have hcomp : matchingCompletion M b =
      matchingCompletion (chosenM (matchingCompletion M b))
        (chosenB (matchingCompletion M b)) := by
    symm
    exact hchosen (matchingCompletion M b)
  have hcoh := claim44_matching_value_coherence
    hn hd hnd f localValue p hp δ hδ herror hrepr hcomp x
  dsimp [F]
  exact hcoh.symm.trans (hrepr M x b).symm

end Slice.LowDegreeTest
