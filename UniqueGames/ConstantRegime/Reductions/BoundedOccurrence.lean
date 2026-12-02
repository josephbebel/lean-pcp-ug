import PCP.Max3Lin.Bit
import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.Max3LIN

/-!
# Instantiating bounded-occurrence Max-3LIN from PCP-style instances

The PCP development represents MAX-3LIN as a weighted Boolean XOR instance with signed literals.
The constant-regime projection-game construction consumes an unweighted, uniform `F₂` instance.

This file records the lossless bridge in the uniform case: signed Boolean literals are absorbed
into the right-hand side of an equation over `ZMod 2`, and uniform weighted satisfaction
probability becomes the uniform value used by `Max3LINInstance`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace PCPMax3LIN

open Probability

universe u w

variable {Var : Type u}

/-- Boolean bits embedded in `F₂`. -/
def boolToF2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- A Boolean assignment as an `F₂` assignment. -/
def boolAssignmentToF2 (τ : Var → Bool) : Var → ZMod 2 :=
  fun v => boolToF2 (τ v)

/-- The Boolean assignment represented by an `F₂` assignment. -/
def f2AssignmentToBool (σ : Var → ZMod 2) : Var → Bool :=
  fun v => decide (σ v = 1)

@[simp]
theorem boolToF2_false :
    boolToF2 false = 0 := by
  rfl

@[simp]
theorem boolToF2_true :
    boolToF2 true = 1 := by
  rfl

@[simp]
theorem boolToF2_xor (a b : Bool) :
    boolToF2 (Bool.xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

@[simp]
theorem boolToF2_decide_eq_one (z : ZMod 2) :
    boolToF2 (decide (z = 1)) = z := by
  let : DecidableEq (ZMod 2) := ZMod.decidableEq 2
  fin_cases z <;> rfl

@[simp]
theorem boolAssignmentToF2_f2AssignmentToBool (σ : Var → ZMod 2) :
    boolAssignmentToF2 (f2AssignmentToBool σ) = σ := by
  funext v
  exact boolToF2_decide_eq_one (σ v)

theorem f2_three_sum_eq_rhsBool_iff_bitAccepts
    (a b c n0 n1 n2 r : Bool) :
    boolToF2 a + boolToF2 b + boolToF2 c =
        boolToF2 (Bool.xor (Bool.xor (Bool.xor n0 n1) n2) r) ↔
      Bool.xor (Bool.xor (Bool.xor a n0) (Bool.xor b n1)) (Bool.xor c n2) = r := by
  cases a <;> cases b <;> cases c <;> cases n0 <;> cases n1 <;> cases n2 <;> cases r <;>
    decide

/-- Signed-literal flips, folded into the equation right-hand side. -/
def rhsBool [Fintype Var] (I : PCP.WeightedMax3Lin Var) (c : I.Constraint) : Bool :=
  Bool.xor
    (Bool.xor
      (Bool.xor (I.lit₁ c).neg (I.lit₂ c).neg)
      (I.lit₃ c).neg)
    (I.rhs c)

/-- The unweighted `F₂` instance underlying a signed Boolean PCP MAX-3LIN instance. -/
@[reducible] def toMax3LINInstance [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) : Max3LINInstance where
  Var := Var
  Eq := I.Constraint
  varFintype := inferInstance
  eqFintype := inferInstance
  varDecEq := inferInstance
  x0 := fun c => (I.lit₁ c).var
  x1 := fun c => (I.lit₂ c).var
  x2 := fun c => (I.lit₃ c).var
  rhs := fun c => boolToF2 (rhsBool I c)

theorem toMax3LINInstance_satisfied_iff_bitAccepts_bool
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) (τ : Var → Bool) (c : I.Constraint) :
    (toMax3LINInstance I).Satisfied (boolAssignmentToF2 τ) c ↔ I.bitAccepts τ c := by
  change boolAssignmentToF2 τ (I.lit₁ c).var + boolAssignmentToF2 τ (I.lit₂ c).var +
      boolAssignmentToF2 τ (I.lit₃ c).var = boolToF2 (rhsBool I c) ↔ I.bitAccepts τ c
  simpa [boolAssignmentToF2, rhsBool, PCP.WeightedMax3Lin.bitAccepts, PCP.Literal.bitEval]
    using f2_three_sum_eq_rhsBool_iff_bitAccepts
      (τ (I.lit₁ c).var) (τ (I.lit₂ c).var) (τ (I.lit₃ c).var)
      (I.lit₁ c).neg (I.lit₂ c).neg (I.lit₃ c).neg (I.rhs c)

theorem toMax3LINInstance_satisfied_iff_bitAccepts_f2
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) (σ : Var → ZMod 2) (c : I.Constraint) :
    (toMax3LINInstance I).Satisfied σ c ↔ I.bitAccepts (f2AssignmentToBool σ) c := by
  have hsat :
      (toMax3LINInstance I).Satisfied σ c =
        (toMax3LINInstance I).Satisfied (boolAssignmentToF2 (f2AssignmentToBool σ)) c := by
    rw [boolAssignmentToF2_f2AssignmentToBool]
  rw [hsat]
  exact toMax3LINInstance_satisfied_iff_bitAccepts_bool I (f2AssignmentToBool σ) c

theorem toMax3LINInstance_value_eq_bitSatProb_of_uniform
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) [Nonempty I.Constraint]
    (hweight : I.weight = FDist.uniform I.Constraint)
    (τ : Var → Bool) :
    (toMax3LINInstance I).value (boolAssignmentToF2 τ) = I.bitSatProb τ := by
  classical
  have hpoint :
      ∀ c : I.Constraint,
        (toMax3LINInstance I).equationSatisfiedIndicator (boolAssignmentToF2 τ) c =
          if I.bitAccepts τ c then (1 : ℝ) else 0 := by
    intro c
    unfold Max3LINInstance.equationSatisfiedIndicator
    by_cases hsat : (toMax3LINInstance I).Satisfied (boolAssignmentToF2 τ) c
    · have hbit : I.bitAccepts τ c :=
        (toMax3LINInstance_satisfied_iff_bitAccepts_bool I τ c).mp hsat
      simp [hsat, hbit]
    · have hbit : ¬ I.bitAccepts τ c := by
        intro hbit
        exact hsat ((toMax3LINInstance_satisfied_iff_bitAccepts_bool I τ c).mpr hbit)
      simp [hsat, hbit]
  calc
    (toMax3LINInstance I).value (boolAssignmentToF2 τ)
        = (∑ c : I.Constraint, if I.bitAccepts τ c then (1 : ℝ) else 0) /
            (Fintype.card I.Constraint : ℝ) := by
          unfold Max3LINInstance.value Probability.avg
          exact congrArg (fun s : ℝ => s / (Fintype.card I.Constraint : ℝ))
            (Finset.sum_congr rfl (by intro c _hc; exact hpoint c))
    _ = I.bitSatProb τ := by
          rw [PCP.WeightedMax3Lin.bitSatProb, hweight,
            FDist.uniform_prob_eq_average_indicator]

theorem toMax3LINInstance_value_eq_bitSatProb_of_uniform_f2
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) [Nonempty I.Constraint]
    (hweight : I.weight = FDist.uniform I.Constraint)
    (σ : Var → ZMod 2) :
    (toMax3LINInstance I).value σ = I.bitSatProb (f2AssignmentToBool σ) := by
  have hvalue :
      (toMax3LINInstance I).value σ =
        (toMax3LINInstance I).value (boolAssignmentToF2 (f2AssignmentToBool σ)) := by
    rw [boolAssignmentToF2_f2AssignmentToBool]
  rw [hvalue]
  exact toMax3LINInstance_value_eq_bitSatProb_of_uniform I hweight (f2AssignmentToBool σ)

theorem exists_toMax3LINInstance_value_ge_of_exists_bitSatProb_ge
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) [Nonempty I.Constraint]
    (hweight : I.weight = FDist.uniform I.Constraint)
    {s : ℝ}
    (h : ∃ τ : Var → Bool, s ≤ I.bitSatProb τ) :
    ∃ σ : (toMax3LINInstance I).Assignment,
      s ≤ (toMax3LINInstance I).value σ := by
  rcases h with ⟨τ, hτ⟩
  refine ⟨boolAssignmentToF2 τ, ?_⟩
  rw [toMax3LINInstance_value_eq_bitSatProb_of_uniform I hweight τ]
  exact hτ

theorem toMax3LINInstance_value_le_of_bitSatProb_le
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) [Nonempty I.Constraint]
    (hweight : I.weight = FDist.uniform I.Constraint)
    {s : ℝ}
    (h : ∀ τ : Var → Bool, I.bitSatProb τ ≤ s)
    (σ : (toMax3LINInstance I).Assignment) :
    (toMax3LINInstance I).value σ ≤ s := by
  rw [toMax3LINInstance_value_eq_bitSatProb_of_uniform_f2 I hweight σ]
  exact h (f2AssignmentToBool σ)

/-- Bounded occurrence for the signed Boolean PCP view. -/
def WeightedOccurrenceBound [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) (Δ : ℕ) : Prop :=
  ∀ x : Var,
    (Finset.univ.filter fun c : I.Constraint =>
      (I.lit₁ c).var = x ∨ (I.lit₂ c).var = x ∨ (I.lit₃ c).var = x).card ≤ Δ

theorem toMax3LINInstance_occurrenceBound
    [Fintype Var] [DecidableEq Var]
    (I : PCP.WeightedMax3Lin Var) {Δ : ℕ}
    (hΔ : WeightedOccurrenceBound I Δ) :
    (toMax3LINInstance I).OccurrenceBound Δ := by
  classical
  intro x
  change (Finset.univ.filter fun c : I.Constraint =>
    (I.lit₁ c).var = x ∨ (I.lit₂ c).var = x ∨ (I.lit₃ c).var = x).card ≤ Δ
  exact hΔ x

/--
A uniform weighted PCP MAX-3LIN instance packaged with the typeclass data needed by
`Max3LINInstance`.
-/
structure UniformWeightedMax3LINInstance where
  Var : Type u
  [varFintype : Fintype Var]
  [varDecEq : DecidableEq Var]
  I : PCP.WeightedMax3Lin Var
  [constraintNonempty : Nonempty I.Constraint]
  uniformWeight : I.weight = FDist.uniform I.Constraint

attribute [instance] UniformWeightedMax3LINInstance.varFintype
attribute [instance] UniformWeightedMax3LINInstance.varDecEq
attribute [instance] UniformWeightedMax3LINInstance.constraintNonempty

namespace UniformWeightedMax3LINInstance

/-- Forget the PCP weights and signed literals, producing the uniform `F₂` instance. -/
def toMax3LINInstance (B : UniformWeightedMax3LINInstance.{u}) : Max3LINInstance.{u, u} :=
  PCPMax3LIN.toMax3LINInstance B.I

theorem exists_value_ge_of_exists_bitSatProb_ge
    (B : UniformWeightedMax3LINInstance.{u}) {s : ℝ}
    (h : ∃ τ : B.Var → Bool, s ≤ B.I.bitSatProb τ) :
    ∃ σ : B.toMax3LINInstance.Assignment,
      s ≤ B.toMax3LINInstance.value σ := by
  exact exists_toMax3LINInstance_value_ge_of_exists_bitSatProb_ge B.I B.uniformWeight h

theorem value_le_of_bitSatProb_le
    (B : UniformWeightedMax3LINInstance.{u}) {s : ℝ}
    (h : ∀ τ : B.Var → Bool, B.I.bitSatProb τ ≤ s)
    (σ : B.toMax3LINInstance.Assignment) :
    B.toMax3LINInstance.value σ ≤ s := by
  exact toMax3LINInstance_value_le_of_bitSatProb_le B.I B.uniformWeight h σ

theorem occurrenceBound
    (B : UniformWeightedMax3LINInstance.{u}) {Δ : ℕ}
    (hΔ : WeightedOccurrenceBound B.I Δ) :
    B.toMax3LINInstance.OccurrenceBound Δ := by
  exact toMax3LINInstance_occurrenceBound B.I hΔ

end UniformWeightedMax3LINInstance

/--
PCP-style certificate that directly instantiates the existing
`BoundedOccurrenceMax3LINHardness` interface after the uniform bridge above.
-/
structure UniformWeightedBoundedOccurrenceMax3LINHardness
    (Source : Type w) (IsYes : Source → Prop) where
  reduce : (η : ℝ) → 0 < η → Source → UniformWeightedMax3LINInstance.{u}
  occurrenceBound : (η : ℝ) → 0 < η → ℕ
  completeness :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      IsYes φ →
        ∃ τ : (reduce η hη φ).Var → Bool,
          1 - η ≤ (reduce η hη φ).I.bitSatProb τ
  soundness :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      ¬ IsYes φ →
        ∀ τ : (reduce η hη φ).Var → Bool,
          (reduce η hη φ).I.bitSatProb τ ≤ 1 / 2 + η
  boundedOccurrence :
    ∀ (η : ℝ) (hη : 0 < η) (φ : Source),
      WeightedOccurrenceBound (reduce η hη φ).I (occurrenceBound η hη)

namespace UniformWeightedBoundedOccurrenceMax3LINHardness

variable {Source : Type w} {IsYes : Source → Prop}

/-- Instantiate the constant-regime bounded-occurrence Max-3LIN hardness interface. -/
def toBoundedOccurrenceMax3LINHardness
    (H : UniformWeightedBoundedOccurrenceMax3LINHardness.{u, w} Source IsYes) :
    BoundedOccurrenceMax3LINHardness.{u, u, w} Source IsYes where
  reduce := fun η hη φ => (H.reduce η hη φ).toMax3LINInstance
  occurrenceBound := H.occurrenceBound
  completeness := by
    intro η hη φ hyes
    exact (H.reduce η hη φ).exists_value_ge_of_exists_bitSatProb_ge
      (H.completeness η hη φ hyes)
  soundness := by
    intro η hη φ hno σ
    exact (H.reduce η hη φ).value_le_of_bitSatProb_le
      (H.soundness η hη φ hno) σ
  boundedOccurrence := by
    intro η hη φ
    exact (H.reduce η hη φ).occurrenceBound
      (H.boundedOccurrence η hη φ)

end UniformWeightedBoundedOccurrenceMax3LINHardness

end PCPMax3LIN

end

end UniqueGames.ConstantRegime
