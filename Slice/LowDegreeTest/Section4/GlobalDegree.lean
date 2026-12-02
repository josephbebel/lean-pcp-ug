import Slice.LowDegreeTest.Section4.GlobalFunction
import Slice.LowDegreeTest.Section4.Proposition41

/-!
# Claim 4.4: the global function has degree at most d

Part of Claim 4.4 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over
Boolean Slices* (ECCC TR26-152): a function on the mixed domain whose restriction along every
perfect matching is a degree-`d` polynomial is itself a polynomial of degree at most `d`
(`claim44_globalFunction_isPolynomialOfDegreeAtMost`), by Proposition 4.1
(`proposition41_mixed`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- If `F` on `BooleanCube n₁ × Slice (2 * n₀) n₀` satisfies
`F (x, matchingCompletion M b) = p M` at `(x, b)` for every perfect matching `M`, with each
`p M` of degree at most `d`, then `F` is a polynomial of degree at most `d` in the source
coordinates. -/
theorem claim44_globalFunction_isPolynomialOfDegreeAtMost
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G)
    (p : PerfectMatching n₀ →
      GroupPolynomial (MatchingVariable n₁ n₀) G)
    (hp : ∀ M : PerfectMatching n₀, (p M).HasDegreeAtMost d)
    (hF : ∀ (M : PerfectMatching n₀) (x : BooleanCube n₁)
      (b : BooleanCube n₀),
      F (x, matchingCompletion M b) =
        GroupPolynomial.eval (p M) matchingCoordinate (x, b)) :
    GroupPolynomial.IsPolynomialOfDegreeAtMost sourceCoordinate d
      (fun z => F (z.1, z.2)) := by
  apply (proposition41_mixed (d := d) (fun x S => F (x, S))).mpr
  intro M
  refine ⟨p M, hp M, ?_⟩
  intro z
  change GroupPolynomial.eval (p M) matchingCoordinate z =
    F (z.1, matchingCompletion M z.2)
  exact (hF M z.1 z.2).symm

end Slice.LowDegreeTest
