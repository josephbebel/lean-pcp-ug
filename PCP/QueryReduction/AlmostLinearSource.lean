import PCP.Verifier.Basic

/-!
# Almost-linear low-error PCP source

The query-reduction argument of Moshkovitz–Raz (*Two Query PCP with Sub-Constant Error*,
Theorem 15) starts from a low-error PCP of almost-linear size with many queries (their
Theorem 7, item 1). This file records that starting point as a finite object: a complete and
sound PCP verifier together with the parameters used by sequential repetition and query
reduction.

The construction of this source PCP is not formalized here; the paper takes it from earlier
almost-linear PCP constructions.
-/

namespace PCP
section

noncomputable section

/--
A low-error PCP verifier used as the input of the Moshkovitz–Raz query reduction.

The verifier has perfect completeness and soundness `soundness`. The four natural-number fields
record its randomness, number of queries, proof length and alphabet size, for use in asymptotic
statements; the finite query-reduction theorems do not use them.
-/
structure AlmostLinearLowErrorPCPSource
    (Stmt Proof Rand : Type*) [Fintype Rand] where
  verifier : PCPVerifier Stmt Proof Rand
  soundness : ℝ
  completenessOne : verifier.CompletenessOne
  soundnessBound : verifier.Soundness soundness
  randomnessBudget : ℕ
  queryBudget : ℕ
  proofLengthBudget : ℕ
  alphabetSizeBudget : ℕ

end

end
end PCP
