import Invariance.Mossel.Hypercontractivity.Tensorization
import Invariance.Mossel.Tensorization.Power

/-!
# Finite-prefix tensorization of hypercontractive operators

Product induction applies the two-factor mixed-norm estimate from
`Invariance.Mossel.Hypercontractivity.Tensorization` to the nonempty finite prefix
`T_0 ⊗ ... ⊗ T_n`: if each coordinate operator is an `L^p -> L^q`
contraction, then the whole tensor-prefix operator is also an `L^p -> L^q`
contraction.
-/

namespace Invariance.Mossel


open Invariance.MOO Probability

noncomputable section

namespace FiniteProbabilityMass

universe u

variable {X : Type u} [Fintype X]

/-- Nonempty finite product of one-coordinate probability masses. -/
def tensorPrefixMass
    (P : ℕ → FiniteProbabilityMass X) :
    (n : ℕ) → FiniteProbabilityMass (NonemptyTensorPowerType X n)
  | 0 => P 0
  | n + 1 => (P 0).prod (tensorPrefixMass (fun i : ℕ => P (i + 1)) n)

/--
Tensor-prefix operator `T_0 ⊗ ... ⊗ T_n`, applying the tail operator inside
each head-coordinate fiber.
-/
def tensorPrefixOp
    (T : ℕ → (X → ℝ) → X → ℝ) :
    (n : ℕ) →
      (NonemptyTensorPowerType X n → ℝ) → NonemptyTensorPowerType X n → ℝ
  | 0, F => T 0 F
  | n + 1, F =>
      finiteProductTensorOp (T 0)
        (tensorPrefixOp (fun i : ℕ => T (i + 1)) n) F

/--
Finite-prefix product tensorization, Proposition 3.14 of Mossel, *Gaussian bounds for noise
correlation of functions*.

If every coordinate operator is an `L^p → L^q` contraction, `1 ≤ p ≤ q`, then their nonempty
finite tensor product is an `L^p → L^q` contraction.
-/
theorem tensorPrefixOp_lpContraction
    (P : ℕ → FiniteProbabilityMass X)
    (T : ℕ → (X → ℝ) → X → ℝ)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hT : ∀ i : ℕ, FiniteLpContraction (P i) p q (T i)) :
    ∀ n : ℕ,
      FiniteLpContraction (tensorPrefixMass P n) p q (tensorPrefixOp T n)
  | 0 => hT 0
  | n + 1 => by
      let Ptail : ℕ → FiniteProbabilityMass X := fun i : ℕ => P (i + 1)
      let Ttail : ℕ → (X → ℝ) → X → ℝ := fun i : ℕ => T (i + 1)
      change
        FiniteLpContraction
          ((P 0).prod (tensorPrefixMass Ptail n)) p q
          (finiteProductTensorOp (T 0) (tensorPrefixOp Ttail n))
      exact
        finiteProductTensorOp_lpContraction
          (P 0) (tensorPrefixMass Ptail n) hp1 hpq
          (hT 0)
          (tensorPrefixOp_lpContraction Ptail Ttail hp1 hpq
            (fun i : ℕ => hT (i + 1)) n)

/-- Identical-coordinate nonempty finite product mass. -/
def tensorPowerMass (P : FiniteProbabilityMass X) (n : ℕ) :
    FiniteProbabilityMass (NonemptyTensorPowerType X n) :=
  tensorPrefixMass (fun _ : ℕ => P) n

/-- Identical-coordinate nonempty tensor-power operator. -/
def tensorPowerOp (T : (X → ℝ) → X → ℝ) (n : ℕ) :
    (NonemptyTensorPowerType X n → ℝ) → NonemptyTensorPowerType X n → ℝ :=
  tensorPrefixOp (fun _ : ℕ => T) n

/--
Identical-coordinate tensor-power form of Proposition 3.14 of Mossel's paper.
-/
theorem tensorPowerOp_lpContraction
    (P : FiniteProbabilityMass X) (T : (X → ℝ) → X → ℝ)
    {p q : ℝ} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hT : FiniteLpContraction P p q T) :
    ∀ n : ℕ, FiniteLpContraction (tensorPowerMass P n) p q (tensorPowerOp T n) :=
  tensorPrefixOp_lpContraction (fun _ : ℕ => P) (fun _ : ℕ => T)
    hp1 hpq (fun _ : ℕ => hT)

end FiniteProbabilityMass

end

end Invariance.Mossel
