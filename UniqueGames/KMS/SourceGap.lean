import UniqueGames.DKKMS.Statements

/-! The regular 3-Lin promises used as input to the KMS reduction. -/

namespace UniqueGames.KMS.Reduction

open DKKMS DKKMS.ThreeLin

/-- A bundled 3-Lin instance is regular and has at least one equation. -/
def RegularNonempty (I : BundledThreeLin) : Prop :=
  I.inst.IsRegular ∧ 0 < I.m

/-- The completeness promise of the source: `I` is regular and nonempty, and some assignment
satisfies at least a `1 - ε` fraction of its equations. -/
def Gap3LinYes (ε : ℝ) (I : BundledThreeLin) : Prop :=
  RegularNonempty I ∧ ∃ x, 1 - ε ≤ I.inst.satFrac x

/-- The soundness promise of the source: `I` is regular and nonempty, and every assignment
satisfies at most an `s` fraction of its equations. -/
def Gap3LinNo (s : ℝ) (I : BundledThreeLin) : Prop :=
  RegularNonempty I ∧ ∀ x, I.inst.satFrac x ≤ s

end UniqueGames.KMS.Reduction
