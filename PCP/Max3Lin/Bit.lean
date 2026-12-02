import PCP.Max3Lin.Basic

/-!
# Boolean XOR view of weighted MAX-3LIN

`PCP.Max3Lin.Basic` stores MAX-3LIN constraints in the `{+1,-1}` sign convention.  This module
gives the equivalent Boolean/XOR form, used when translating the verifier to linear equations
over `F_2`, and proves that the satisfaction probabilities and optimum values agree.
-/

namespace PCP

noncomputable section

namespace Literal

variable {Var : Type*}

/-- Boolean value of a signed literal.  A negated literal flips the assignment bit. -/
def bitEval (τ : Var → Bool) (l : Literal Var) : Bool :=
  Bool.xor (τ l.var) l.neg

/-- The signed literal value is the sign of its Boolean/XOR value. -/
theorem eval_eq_sgn_bitEval (τ : Var → Bool) (l : Literal Var) :
    eval τ l = Boolean.Cube.sgn (bitEval τ l) := by
  cases l with
  | mk v neg =>
      cases neg <;> cases h : τ v <;> norm_num [eval, bitEval, Bool.xor, Boolean.Cube.sgn, h]

end Literal

namespace WeightedMax3Lin

variable {Var : Type*} [Fintype Var]

/-- Boolean/XOR form of a signed 3LIN constraint. -/
def bitAccepts (I : WeightedMax3Lin Var) (τ : Var → Bool) (c : I.Constraint) : Prop :=
  Bool.xor (Bool.xor (Literal.bitEval τ (I.lit₁ c)) (Literal.bitEval τ (I.lit₂ c)))
    (Literal.bitEval τ (I.lit₃ c)) = I.rhs c

theorem sgn_mul_mul_eq_iff_xor (a b c r : Bool) :
    Boolean.Cube.sgn a * Boolean.Cube.sgn b * Boolean.Cube.sgn c = Boolean.Cube.sgn r ↔
      Bool.xor (Bool.xor a b) c = r := by
  cases a <;> cases b <;> cases c <;> cases r <;> norm_num [Bool.xor, Boolean.Cube.sgn]

/-- The sign-convention and Boolean/XOR acceptance predicates are equivalent. -/
theorem accepts_iff_bitAccepts
    (I : WeightedMax3Lin Var) (τ : Var → Bool) (c : I.Constraint) :
    I.accepts τ c ↔ I.bitAccepts τ c := by
  unfold accepts bitAccepts
  rw [Literal.eval_eq_sgn_bitEval, Literal.eval_eq_sgn_bitEval,
    Literal.eval_eq_sgn_bitEval]
  exact sgn_mul_mul_eq_iff_xor
    (Literal.bitEval τ (I.lit₁ c)) (Literal.bitEval τ (I.lit₂ c))
    (Literal.bitEval τ (I.lit₃ c)) (I.rhs c)

/-- Satisfaction probability computed using the Boolean/XOR predicate. -/
def bitSatProb (I : WeightedMax3Lin Var) (τ : Var → Bool) : ℝ := by
  classical
  exact I.weight.prob fun c => I.bitAccepts τ c

/-- The Boolean/XOR objective is identical to the signed objective. -/
theorem bitSatProb_eq_satProb (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    I.bitSatProb τ = I.satProb τ := by
  classical
  unfold bitSatProb satProb
  exact I.weight.prob_congr fun c => (I.accepts_iff_bitAccepts τ c).symm

/-- Optimum weighted satisfaction probability computed in Boolean/XOR form: the maximum of
`bitSatProb` over all assignments. -/
def bitValue (I : WeightedMax3Lin Var) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Var → Bool)).image I.bitSatProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

/-- The Boolean/XOR optimum is identical to the signed-convention optimum. -/
theorem bitValue_eq_value (I : WeightedMax3Lin Var) :
    I.bitValue = I.value := by
  classical
  unfold bitValue value
  apply le_antisymm
  · refine Finset.max'_le _ _ _ ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨τ, hτ, rfl⟩
    exact Finset.le_max'
      ((Finset.univ : Finset (Var → Bool)).image I.satProb)
      (I.bitSatProb τ)
      (Finset.mem_image.mpr ⟨τ, hτ, (I.bitSatProb_eq_satProb τ).symm⟩)
  · refine Finset.max'_le _ _ _ ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨τ, hτ, rfl⟩
    exact Finset.le_max'
      ((Finset.univ : Finset (Var → Bool)).image I.bitSatProb)
      (I.satProb τ)
      (Finset.mem_image.mpr ⟨τ, hτ, I.bitSatProb_eq_satProb τ⟩)

theorem bitSatProb_le_bitValue (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    I.bitSatProb τ ≤ I.bitValue := by
  rw [I.bitValue_eq_value, I.bitSatProb_eq_satProb]
  exact I.satProb_le_value τ

theorem bitValue_le_of_forall_bitSatProb_le (I J : WeightedMax3Lin Var)
    (h : ∀ τ : Var → Bool, I.bitSatProb τ ≤ J.bitValue) :
    I.bitValue ≤ J.bitValue := by
  classical
  unfold bitValue
  refine Finset.max'_le _ _ _ ?_
  intro value hvalue
  rcases Finset.mem_image.mp hvalue with ⟨τ, _hτ, rfl⟩
  exact h τ

theorem bitValue_eq_of_forall_bitSatProb_eq (I J : WeightedMax3Lin Var)
    (h : ∀ τ : Var → Bool, I.bitSatProb τ = J.bitSatProb τ) :
    I.bitValue = J.bitValue := by
  apply le_antisymm
  · exact I.bitValue_le_of_forall_bitSatProb_le J (fun τ => by
      rw [h τ]
      exact J.bitSatProb_le_bitValue τ)
  · exact J.bitValue_le_of_forall_bitSatProb_le I (fun τ => by
      rw [← h τ]
      exact I.bitSatProb_le_bitValue τ)

theorem bitValue_nonneg (I : WeightedMax3Lin Var) :
    0 ≤ I.bitValue := by
  rw [I.bitValue_eq_value]
  exact I.value_nonneg

theorem bitValue_le_one (I : WeightedMax3Lin Var) :
    I.bitValue ≤ 1 := by
  rw [I.bitValue_eq_value]
  exact I.value_le_one

end WeightedMax3Lin

end

end PCP
