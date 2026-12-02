import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Double-dual evaluation in finite dimension

A linear functional on the dual of a finite-dimensional vector space is evaluation at a vector of
the space (`dual_dual_eval_surjective_finiteDimensional`).  It is stated over a general field and
is applied over `𝔽₂` in the Grassmann decoding arguments.
-/

namespace UniqueGames
section

noncomputable section

namespace GrassmannAgreement

/-- Every linear functional on the dual of a finite-dimensional vector space is evaluation at
some vector. -/
theorem dual_dual_eval_surjective_finiteDimensional
    (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (F : Module.Dual 𝔽 (Module.Dual 𝔽 V)) :
    ∃ v : V, ∀ x : Module.Dual 𝔽 V, F x = x v := by
  refine ⟨(Module.evalEquiv 𝔽 V).symm F, ?_⟩
  intro x
  simp

end GrassmannAgreement

end

end
end UniqueGames
