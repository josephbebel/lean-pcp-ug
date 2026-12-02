import PCP.MRTwoQuery.Theorem14.Chain

/-!
# Theorem 14: final assembly

Theorem 14 of Moshkovitz–Raz, *Two-query PCP with subconstant error*: the construction of
almost-linear-size binary bipartite locally decode/reject codes (LDRCs). This file defines the
global data `theorem14AssemblyData`, built from the bipartite expander family of Lemma 5.3, and
proves `theorem14_bipartiteLDRC_construction`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-- The Theorem 14 constants and instance family, for the expander family chosen from
`lemma53_bipartiteExpanders`: the grid exponent `α`, the subconstant size overhead, the uniform
soundness, size, alphabet, degree and list-size constants, and, for every tuple collection in the
parameter range with `n ≥ theorem14AlignedN0`, an LDRC instance from
`theorem14InstanceData_of_chain`. -/
noncomputable def theorem14AssemblyData : Theorem14AssemblyData where
  α := theorem14GridAlpha (Classical.choice lemma53_bipartiteExpanders)
  α_pos := theorem14GridAlpha_pos (Classical.choice lemma53_bipartiteExpanders)
  α_lt_half := theorem14GridAlpha_lt_half (Classical.choice lemma53_bipartiteExpanders)
  overhead := theorem14Overhead
  overhead_nonneg := theorem14Overhead_nonneg
  overhead_subconstant := theorem14Overhead_subconstant
  soundnessConstant := theorem14SoundnessConstant
  soundnessConstant_pos := theorem14SoundnessConstant_pos
  size_C := theorem14SizeConstant (Classical.choice lemma53_bipartiteExpanders)
  size_C_pos := theorem14SizeConstant_pos (Classical.choice lemma53_bipartiteExpanders)
  size_n₀ := theorem14SizeThreshold (Classical.choice lemma53_bipartiteExpanders)
  leftAlphabet_C := theorem14LeftAlphabetConstant (Classical.choice lemma53_bipartiteExpanders)
  leftAlphabet_p := theorem14LeftAlphabetExponent (Classical.choice lemma53_bipartiteExpanders)
  leftAlphabet_C_pos :=
    theorem14LeftAlphabetConstant_pos (Classical.choice lemma53_bipartiteExpanders)
  leftAlphabet_p_nonneg :=
    theorem14LeftAlphabetExponent_nonneg (Classical.choice lemma53_bipartiteExpanders)
  rightAlphabet_C := theorem14RightAlphabetConstant (Classical.choice lemma53_bipartiteExpanders)
  rightAlphabet_C_pos :=
    theorem14RightAlphabetConstant_pos (Classical.choice lemma53_bipartiteExpanders)
  leftDegree_C := theorem14LeftDegreeConstant (Classical.choice lemma53_bipartiteExpanders)
  leftDegree_p := theorem14LeftDegreeExponent (Classical.choice lemma53_bipartiteExpanders)
  leftDegree_C_pos :=
    theorem14LeftDegreeConstant_pos (Classical.choice lemma53_bipartiteExpanders)
  leftDegree_p_nonneg :=
    theorem14LeftDegreeExponent_nonneg (Classical.choice lemma53_bipartiteExpanders)
  rightDegree_C := theorem14RightDegreeConstant (Classical.choice lemma53_bipartiteExpanders)
  rightDegree_C_pos :=
    theorem14RightDegreeConstant_pos (Classical.choice lemma53_bipartiteExpanders)
  listMax_C := theorem14ListMaxConstant
  listMax_p := theorem14ListMaxExponent
  listMax_C_pos := theorem14ListMaxConstant_pos
  listMax_p_nonneg := theorem14ListMaxExponent_nonneg
  regime_n₀ := theorem14AlignedN0 (Classical.choice lemma53_bipartiteExpanders)
  instanceData := by
    intro n k N tuple ε h hn0
    have hsec : section96ParameterRange
        (theorem14GridAlpha (Classical.choice lemma53_bipartiteExpanders)) n k ε := by
      rw [← theorem14ParameterRange_iff_section96ParameterRange]; exact h
    exact (theorem14InstanceData_of_chain (Classical.choice lemma53_bipartiteExpanders)
      (theorem14GridAlpha_pos (Classical.choice lemma53_bipartiteExpanders))
      (theorem14GridAlpha_le_quarter (Classical.choice lemma53_bipartiteExpanders))
      rfl tuple hsec hn0).some

/--
Theorem 14 of the paper: the construction of almost-linear-size bipartite LDRCs with the paper's
alphabet and degree bounds.

The construction runs through Sections 6–18: the §9.6 large-prime selector, the §9.5 balanced
Reed–Muller ⋄ Hadamard edge-reading construction (which uses the low-degree-test regime inputs of
Theorem 18), and Corollary 17's binary conversion, combined in `Theorem14AssemblyData`. The
instance family is provided for `n ≥ regime_n₀ = theorem14AlignedN0`, the paper's implicit "for
sufficiently large `n`", with a concrete threshold
(`max 65536 ⌈exp((max 2 (4(M+1)/(α·log 2)))^{2/α})⌉` at explicit family constants), which gives
the loglog-versus-power comparison `capCeil·innerDec^{10} ≤ C·(D0+1)` (see
`theorem14FieldBudgetCap_le_target`).
-/
theorem theorem14_bipartiteLDRC_construction :
    Nonempty Theorem14BipartiteLDRCConstruction :=
  ⟨theorem14AssemblyData.toConstruction⟩

end

end
end PCP.MRTwoQuery
