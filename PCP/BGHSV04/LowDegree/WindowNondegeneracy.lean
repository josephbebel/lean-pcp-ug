import PCP.BGHSV04.LowDegree.Nondegeneracy

/-!
# Nondegeneracy at the general-`m` window degrees of §6.2

`succ_lt_card_assignmentDegree` and the two lemmas after it prove `d + 1 < Fintype.card F` from the
degree hypotheses of the general-`m` verifier, with `dA`, `dP` and `degreeBound` abstract.  This
file does the same at the values §6.2 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust
PCPs of Proximity*, selects for them, `generalWindowAssignmentDegree m h = m·2^h`,
`generalWindowConstraintDegree m h = 118·(m+1)·2^h` and
`generalWindowDegreeBound m h = 118·m·(m+1)·2^h`, from the single field-size hypothesis
`100 · generalWindowRootNumerator m h ≤ Fintype.card F`, which `PCP.BGHSV04.generalWindow_card_ge`
derives from `ε ≤ 1/100` and the field-size hypothesis `hFsize`.

Hence none of the three low-degree tests accepts everything: each is sensitive at every point of
the line, and `PCP.BGHSV04.card_le_of_lowDegreeLineAccepts_arity` applies.
-/

namespace PCP.BGHSV04
section

noncomputable section

variable {F : Type*} [Fintype F] {m h : ℕ}

/-- **The §6.2 assignment degree is nondegenerate**, with margin `4·m·2^h - 1`. -/
theorem succ_lt_card_generalWindowAssignmentDegree (hm : 0 < m)
    (hnat : 100 * generalWindowRootNumerator m h ≤ Fintype.card F) :
    generalWindowAssignmentDegree m h + 1 < Fintype.card F := by
  have hpos : 0 < generalWindowAssignmentDegree m h := by
    unfold generalWindowAssignmentDegree; positivity
  exact succ_lt_card_of_five_mul_le ((generalWindowAssignmentDegree_le m h).trans hnat) hpos

/-- **The §6.2 constraint degree is nondegenerate**, with margin `4·118·(m+1)·2^h - 1`. -/
theorem succ_lt_card_generalWindowConstraintDegree (hm : 0 < m)
    (hnat : 100 * generalWindowRootNumerator m h ≤ Fintype.card F) :
    generalWindowConstraintDegree m h + 1 < Fintype.card F := by
  have hpos : 0 < generalWindowConstraintDegree m h := by
    unfold generalWindowConstraintDegree; positivity
  exact succ_lt_card_of_five_mul_le ((generalWindowConstraintDegree_le hm h).trans hnat) hpos

/-- **The §6.2 residual degree bound is nondegenerate**, with margin
`99 · generalWindowRootNumerator m h`.  No positivity hypothesis on `m` is needed. -/
theorem succ_lt_card_generalWindowDegreeBound
    (hnat : 100 * generalWindowRootNumerator m h ≤ Fintype.card F) :
    generalWindowDegreeBound m h + 1 < Fintype.card F :=
  succ_lt_card_of_hundred_mul_le hnat (generalWindowDegreeBound_succ_le m h)

end

end
end PCP.BGHSV04
