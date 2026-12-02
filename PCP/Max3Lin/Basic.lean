import Probability.FDist.Pi.Basic
import Probability.FDist.Uniform
import Boolean.Fourier.Walsh

/-!
# Boolean cubes, folded long codes and weighted MAX-3LIN

Definitions for long-code PCP arguments: Boolean cubes in the `±1` sign convention,
folded long-code functions, biased noise on a cube, parity images of Fourier sets under
projection maps, and weighted MAX-3LIN instances with their satisfaction probability and optimum
value.
-/

namespace PCP

open scoped BigOperators

noncomputable section

/-- Boolean cube indexed by a finite type.  The sign convention is inherited from `Boolean.Cube.sgn`:
`false` is `+1` and `true` is `-1`. -/
abbrev BoolCube (α : Type*) := α → Bool

namespace BoolCube

variable {α β : Type*}

/-- The all-`+1` cube point. -/
def one (α : Type*) : BoolCube α :=
  fun _ => false

/-- Pointwise multiplication in sign convention, represented as XOR on Booleans. -/
def mul (x y : BoolCube α) : BoolCube α :=
  fun a => Bool.xor (x a) (y a)

/-- Pointwise sign negation. -/
def neg (x : BoolCube α) : BoolCube α :=
  fun a => !(x a)

/-- Pull back an `α`-cube along a map `β → α`.  In the projection-game orientation used here,
`π : B → A`, this copies an Alice-coordinate cube to Bob coordinates. -/
def pullback (π : β → α) (x : BoolCube α) : BoolCube β :=
  fun b => x (π b)

@[simp]
theorem one_apply (a : α) :
    one α a = false := rfl

@[simp]
theorem mul_apply (x y : BoolCube α) (a : α) :
    mul x y a = Bool.xor (x a) (y a) := rfl

@[simp]
theorem neg_apply (x : BoolCube α) (a : α) :
    neg x a = !(x a) := rfl

@[simp]
theorem pullback_apply (π : β → α) (x : BoolCube α) (b : β) :
    pullback π x b = x (π b) := rfl

@[simp]
theorem sgn_xor (p q : Bool) :
    Boolean.Cube.sgn (Bool.xor p q) = Boolean.Cube.sgn p * Boolean.Cube.sgn q := by
  cases p <;> cases q <;> norm_num [Bool.xor, Boolean.Cube.sgn]

@[simp]
theorem sgn_not (p : Bool) :
    Boolean.Cube.sgn (!p) = -Boolean.Cube.sgn p := by
  cases p <;> norm_num [Boolean.Cube.sgn]

theorem sgn_mul_apply (x y : BoolCube α) (a : α) :
    Boolean.Cube.sgn (mul x y a) = Boolean.Cube.sgn (x a) * Boolean.Cube.sgn (y a) := by
  exact sgn_xor (x a) (y a)

theorem sgn_neg_apply (x : BoolCube α) (a : α) :
    Boolean.Cube.sgn (neg x a) = -Boolean.Cube.sgn (x a) := by
  exact sgn_not (x a)

@[simp]
theorem mul_one (x : BoolCube α) :
    mul x (one α) = x := by
  funext a
  cases h : x a <;> simp [mul, one, Bool.xor, h]

@[simp]
theorem one_mul (x : BoolCube α) :
    mul (one α) x = x := by
  funext a
  cases h : x a <;> simp [mul, one, Bool.xor, h]

@[simp]
theorem mul_self (x : BoolCube α) :
    mul x x = one α := by
  funext a
  cases h : x a <;> simp [mul, one, Bool.xor, h]

theorem mul_comm (x y : BoolCube α) :
    mul x y = mul y x := by
  funext a
  cases hx : x a <;> cases hy : y a <;> simp [mul, Bool.xor, hx, hy]

theorem mul_assoc (x y z : BoolCube α) :
    mul (mul x y) z = mul x (mul y z) := by
  funext a
  cases hx : x a <;> cases hy : y a <;> cases hz : z a <;>
    simp [mul, Bool.xor, hx, hy, hz]

/-- A Boolean-valued long-code function is folded if negating the cube point flips the output
bit, i.e. flips the associated `±1` sign. -/
def Folded (f : BoolCube α → Bool) : Prop :=
  ∀ x, f (neg x) = !(f x)

/-- Dictator long code in Boolean representation. -/
def dictator (a : α) : BoolCube α → Bool :=
  fun x => x a

theorem folded_dictator (a : α) :
    Folded (dictator (α := α) a) := by
  intro x
  rfl

/-- Real sign value of a Boolean-valued long-code function. -/
def signEval (f : BoolCube α → Bool) (x : BoolCube α) : ℝ :=
  Boolean.Cube.sgn (f x)

theorem folded_signEval_neg {f : BoolCube α → Bool} (hf : Folded f) (x : BoolCube α) :
    signEval f (neg x) = -signEval f x := by
  rw [signEval, signEval, hf x]
  exact sgn_not (f x)

end BoolCube

namespace FDist



/-- Bernoulli sign noise: `false` has mass `1 - ρ` and `true` has mass `ρ`. -/
def noiseBit (ρ : NNReal) (hρ : ρ ≤ 1) : Probability.FDist Bool where
  p := fun b => if b then ρ else 1 - ρ
  mass_one := by
    rw [Fintype.sum_bool]
    exact add_tsub_cancel_of_le hρ

@[simp]
theorem noiseBit_apply_false (ρ : NNReal) (hρ : ρ ≤ 1) :
    (noiseBit ρ hρ).p false = 1 - ρ := by
  simp [noiseBit]

@[simp]
theorem noiseBit_apply_true (ρ : NNReal) (hρ : ρ ≤ 1) :
    (noiseBit ρ hρ).p true = ρ := by
  simp [noiseBit]

/-- The single-coordinate biased-noise sign expectation is `1 - 2ρ`. -/
theorem noiseBit_sgn_expectation (ρ : NNReal) (hρ : ρ ≤ 1) :
    (∑ b : Bool, ((noiseBit ρ hρ).p b : ℝ) * Boolean.Cube.sgn b) =
      1 - 2 * (ρ : ℝ) := by
  rw [Fintype.sum_bool]
  simp [noiseBit, NNReal.coe_sub hρ]
  ring

/-- Independent biased sign noise on a Boolean cube. -/
def noiseCube (α : Type*) [Fintype α] [DecidableEq α] (ρ : NNReal) (hρ : ρ ≤ 1) :
    Probability.FDist (BoolCube α) :=
  Probability.FDist.pi fun _ : α => noiseBit ρ hρ

theorem noiseCube_map_coord
    (α : Type*) [Fintype α] [DecidableEq α] (ρ : NNReal) (hρ : ρ ≤ 1) (a : α) :
    (noiseCube α ρ hρ).map (fun z => z a) = noiseBit ρ hρ := by
  exact Probability.FDist.pi_map_coord (fun _ : α => noiseBit ρ hρ) a

theorem noiseCube_coord_false_prob
    (α : Type*) [Fintype α] [DecidableEq α] (ρ : NNReal) (hρ : ρ ≤ 1) (a : α) :
    (noiseCube α ρ hρ).prob (fun z => z a = false) = ((1 - ρ : NNReal) : ℝ) := by
  rw [← Probability.FDist.prob_map_preimage (noiseCube α ρ hρ) (fun z => z a)
    (fun b => b = false)]
  rw [noiseCube_map_coord]
  simp [Probability.FDist.prob, Probability.FDist.probNNReal]

end FDist

namespace Fourier

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Parity image of a Fourier set under a projection map `π : β → α`.
An `α`-coordinate appears exactly when the fiber intersection has odd cardinality. -/
def parityImage (π : β → α) (S : Finset β) : Finset α :=
  Finset.univ.filter fun a => Odd ((S.filter fun b => π b = a).card)

omit [Fintype β] [DecidableEq β] in
@[simp]
theorem mem_parityImage_iff (π : β → α) (S : Finset β) (a : α) :
    a ∈ parityImage π S ↔ Odd ((S.filter fun b => π b = a).card) := by
  simp [parityImage]

end Fourier

/-- A signed literal for a MAX-3LIN equation.  `neg = true` means the negated literal. -/
structure Literal (Var : Type*) where
  var : Var
  neg : Bool
deriving DecidableEq

namespace Literal

variable {Var : Type*}

/-- Evaluate a signed literal in the `±1` convention. -/
def eval (τ : Var → Bool) (l : Literal Var) : ℝ :=
  (if l.neg then (-1 : ℝ) else 1) * Boolean.Cube.sgn (τ l.var)

@[simp]
theorem eval_mk_false (τ : Var → Bool) (v : Var) :
    eval τ ⟨v, false⟩ = Boolean.Cube.sgn (τ v) := by
  simp [eval]

@[simp]
theorem eval_mk_true (τ : Var → Bool) (v : Var) :
    eval τ ⟨v, true⟩ = -Boolean.Cube.sgn (τ v) := by
  cases h : τ v <;> norm_num [eval, Boolean.Cube.sgn, h]

@[simp]
theorem eval_sq (τ : Var → Bool) (l : Literal Var) :
    eval τ l ^ 2 = 1 := by
  cases l with
  | mk v neg =>
      cases neg <;> cases τ v <;> norm_num [eval, Boolean.Cube.sgn]

end Literal

/-- Weighted MAX-3LIN instance in `±1` form: a finite type of constraints with a probability
distribution `weight`, where constraint `c` asks that the product of the three signed literals
`lit₁ c`, `lit₂ c`, `lit₃ c` equal the sign of `rhs c`. -/
structure WeightedMax3Lin (Var : Type*) [Fintype Var] where
  Constraint : Type*
  [constraintFintype : Fintype Constraint]
  weight : Probability.FDist Constraint
  lit₁ : Constraint → Literal Var
  lit₂ : Constraint → Literal Var
  lit₃ : Constraint → Literal Var
  rhs : Constraint → Bool

attribute [instance] WeightedMax3Lin.constraintFintype

namespace WeightedMax3Lin

variable {Var : Type*} [Fintype Var]

/-- Whether an assignment satisfies a signed 3LIN constraint. -/
def accepts (I : WeightedMax3Lin Var) (τ : Var → Bool) (c : I.Constraint) : Prop :=
  Literal.eval τ (I.lit₁ c) * Literal.eval τ (I.lit₂ c) * Literal.eval τ (I.lit₃ c) =
    Boolean.Cube.sgn (I.rhs c)

/-- Acceptance probability of an assignment for a weighted MAX-3LIN instance. -/
def satProb (I : WeightedMax3Lin Var) (τ : Var → Bool) : ℝ := by
  classical
  exact I.weight.prob fun c => I.accepts τ c

/-- Optimum weighted satisfaction probability: the maximum of `satProb` over all assignments. -/
def value (I : WeightedMax3Lin Var) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Var → Bool)).image I.satProb).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

theorem satProb_nonneg (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    0 ≤ I.satProb τ := by
  classical
  exact I.weight.prob_nonneg _

theorem satProb_le_one (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    I.satProb τ ≤ 1 := by
  classical
  exact I.weight.prob_le_one _

theorem satProb_le_value (I : WeightedMax3Lin Var) (τ : Var → Bool) :
    I.satProb τ ≤ I.value := by
  classical
  unfold value
  exact Finset.le_max'
    (((Finset.univ : Finset (Var → Bool)).image I.satProb))
    (I.satProb τ)
    (Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, rfl⟩)

theorem value_nonneg (I : WeightedMax3Lin Var) :
    0 ≤ I.value := by
  classical
  unfold value
  have hv :
      ((Finset.univ : Finset (Var → Bool)).image I.satProb).max'
          (by
            rw [Finset.image_nonempty]
            exact Finset.univ_nonempty)
        ∈ ((Finset.univ : Finset (Var → Bool)).image I.satProb) :=
    Finset.max'_mem
      (((Finset.univ : Finset (Var → Bool)).image I.satProb))
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)
  rcases Finset.mem_image.mp hv with ⟨τ, _hτ, hτ⟩
  rw [← hτ]
  exact I.satProb_nonneg τ

theorem value_le_one (I : WeightedMax3Lin Var) :
    I.value ≤ 1 := by
  classical
  unfold value
  exact Finset.max'_le _ _ _ (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨τ, _hτ, rfl⟩
    exact I.satProb_le_one τ)

end WeightedMax3Lin

end

end PCP
