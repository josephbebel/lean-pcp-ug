import Slice.LowDegreeTest.Section4.GlobalFunction

/-!
# The global error set

The set `globalErrorSet f F` where `f` and a candidate global function `F` differ. When `F`
restricts along `M` to the local polynomial `p`, the matching error set of `p` is the preimage
of the global error set under completion (`matchingErrorSet_eq_globalError_preimage`).
-/

namespace Slice.LowDegreeTest

open Gaussian

/-- The points of `BooleanCube n₁ × Slice (2 * n₀) n₀` where `f` and the candidate global
function `F` differ. -/
noncomputable def globalErrorSet {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G) :
    Finset (BooleanCube n₁ × Slice (2 * n₀) n₀) :=
  Finset.univ.filter (fun z => f z.1 z.2 ≠ F z)

/-- If the completion of `F` along `M` agrees with the local polynomial `p`, then the matching
error set of `p` is the preimage of the global error set under the completion map. -/
theorem matchingErrorSet_eq_globalError_preimage
    {n₁ n₀ : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G)
    (p : GroupPolynomial (MatchingVariable n₁ n₀) G)
    (F : BooleanCube n₁ × Slice (2 * n₀) n₀ → G)
    (hF : ∀ (x : BooleanCube n₁) (b : BooleanCube n₀),
      F (x, matchingCompletion M b) =
        GroupPolynomial.eval p matchingCoordinate (x, b)) :
    matchingErrorSet M f p =
      Finset.univ.filter (fun y =>
        (y.1, matchingCompletion M y.2) ∈ globalErrorSet f F) := by
  ext y
  simp only [mem_matchingErrorSet, Finset.mem_filter, Finset.mem_univ,
    true_and, globalErrorSet]
  rw [hF y.1 y.2]
  exact ne_comm

end Slice.LowDegreeTest
