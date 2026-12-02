import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace ForMathlib

open scoped BigOperators

/-!
# Trace of a projection in finite dimension

Over a field, the trace of a linear projection `f` onto a submodule `p` of a finite-dimensional
space is `finrank p` (`LinearMap.IsProj.trace_eq_finrank_of_finiteDimensional`). The file also
shows that a space linearly equivalent to `ι → K`, with `ι` finite, is finite-dimensional.
-/

section Field

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
/-- A vector space linearly equivalent to `ι → K`, with `ι` finite, is finite-dimensional. -/
lemma finiteDimensional_of_linearEquiv_pi (e : V ≃ₗ[K] (ι → K)) : FiniteDimensional K V := by
  classical
  -- `ι → K` is finite-dimensional as soon as `ι` is finite.
  exact FiniteDimensional.of_injective (f := e.toLinearMap) e.injective

set_option backward.isDefEq.respectTransparency false in
/-- Over a field, the trace of a projection `f` onto `p` in a finite-dimensional space equals
`finrank p`. -/
theorem LinearMap.IsProj.trace_eq_finrank_of_finiteDimensional
    [FiniteDimensional K V] {p : Submodule K V} {f : V →ₗ[K] V} (h : LinearMap.IsProj p f) :
    LinearMap.trace K V f = (Module.finrank K p : K) := by
  classical
  -- `Module.Free` instances for `p` and `ker f`, from bases of vector spaces.
  have : Module.Free K p := Module.Free.of_basis (Module.Basis.ofVectorSpace K p)
  have : Module.Free K (LinearMap.ker f) :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace K (LinearMap.ker f))
  simpa using (LinearMap.IsProj.trace (R := K) (M := V) (p := p) (f := f) h)

end Field

end ForMathlib
