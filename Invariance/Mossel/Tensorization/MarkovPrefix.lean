import Invariance.Mossel.Tensorization.Prefix

/-!
# Tensor-prefix Markov operators

This file proves the nonempty finite-prefix form of Mossel's Proposition 2.4 for the
right-associated tensor product `pairTensorPrefixMass P n` of coordinate laws `P 0, …, P n`:
both marginals factor over coordinates, the right-to-left Markov operator sends a product
observable `∏ᵢ gᵢ(yᵢ)` to `∏ᵢ Tᵢ gᵢ(xᵢ)`, and for an arbitrary observable it equals the recursive
tensor product `tensorPrefixMarkovRightToLeft` of the coordinate operators. The file ends with
the product-component contraction of Proposition 2.12: for right-centered factors and coordinate
maximal-correlation bounds `ρᵢ`, the Markov operator shrinks the second moment of `∏ᵢ gᵢ` by
`∏ᵢ ρᵢ²`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

/-- Product observable on a right-associated nonempty tensor prefix. -/
def nonemptyTensorPrefixProduct
    {Y : Type v} (g : ℕ → Y → ℝ) : (n : ℕ) → NonemptyTensorPowerType Y n → ℝ
  | 0, y => g 0 y
  | n + 1, y => g 0 y.1 * nonemptyTensorPrefixProduct (fun i => g (i + 1)) n y.2

/-- Product of a nonempty finite prefix of scalar factors. -/
def nonemptyScalarPrefixProduct (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | n + 1 => a 0 * nonemptyScalarPrefixProduct (fun i => a (i + 1)) n

theorem nonemptyScalarPrefixProduct_nonneg
    (a : ℕ → ℝ) (ha : ∀ i : ℕ, 0 ≤ a i) :
    ∀ n : ℕ, 0 ≤ nonemptyScalarPrefixProduct a n
  | 0 => ha 0
  | n + 1 => by
      exact mul_nonneg (ha 0)
        (nonemptyScalarPrefixProduct_nonneg (fun i : ℕ => a (i + 1))
          (fun i : ℕ => ha (i + 1)) n)

theorem nonemptyScalarPrefixProduct_le
    (a b : ℕ → ℝ)
    (ha : ∀ i : ℕ, 0 ≤ a i)
    (hb : ∀ i : ℕ, 0 ≤ b i)
    (hle : ∀ i : ℕ, a i ≤ b i) :
    ∀ n : ℕ, nonemptyScalarPrefixProduct a n ≤ nonemptyScalarPrefixProduct b n
  | 0 => hle 0
  | n + 1 => by
      have htail_nonneg :
          0 ≤ nonemptyScalarPrefixProduct (fun i : ℕ => a (i + 1)) n :=
        nonemptyScalarPrefixProduct_nonneg (fun i : ℕ => a (i + 1))
          (fun i : ℕ => ha (i + 1)) n
      have htail_le :
          nonemptyScalarPrefixProduct (fun i : ℕ => a (i + 1)) n
            ≤ nonemptyScalarPrefixProduct (fun i : ℕ => b (i + 1)) n :=
        nonemptyScalarPrefixProduct_le
          (fun i : ℕ => a (i + 1)) (fun i : ℕ => b (i + 1))
          (fun i : ℕ => ha (i + 1)) (fun i : ℕ => hb (i + 1))
          (fun i : ℕ => hle (i + 1)) n
      exact mul_le_mul (hle 0) htail_le htail_nonneg (hb 0)

theorem nonemptyScalarPrefixProduct_mul
    (a b : ℕ → ℝ) :
    ∀ n : ℕ,
      nonemptyScalarPrefixProduct (fun i : ℕ => a i * b i) n =
        nonemptyScalarPrefixProduct a n * nonemptyScalarPrefixProduct b n
  | 0 => by
      rfl
  | n + 1 => by
      change
        (a 0 * b 0) *
            nonemptyScalarPrefixProduct (fun i : ℕ => a (i + 1) * b (i + 1)) n
          =
        (a 0 * nonemptyScalarPrefixProduct (fun i : ℕ => a (i + 1)) n) *
          (b 0 * nonemptyScalarPrefixProduct (fun i : ℕ => b (i + 1)) n)
      rw [nonemptyScalarPrefixProduct_mul
        (fun i : ℕ => a (i + 1)) (fun i : ℕ => b (i + 1)) n]
      ring

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/--
Left marginal of a finite tensor-prefix pair law factors over coordinates.
This is the marginal part of Mossel's Proposition 2.4.
-/
theorem pairTensorPrefixMass_marginalLeft_weight
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ n : ℕ,
      (marginalLeft (pairTensorPrefixMass P n)).weight =
        nonemptyTensorPrefixProduct
          (fun i : ℕ => (marginalLeft (P i)).weight) n
  | 0 => by
      rfl
  | n + 1 => by
      funext x
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      have htail :=
        congrFun (pairTensorPrefixMass_marginalLeft_weight Ptail n) x.2
      change
        (marginalLeft (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n))).weight (x.1, x.2) =
          (marginalLeft (P 0)).weight x.1 *
            nonemptyTensorPrefixProduct
              (fun i : ℕ => (marginalLeft (P (i + 1))).weight) n x.2
      rw [Mossel.FiniteProbabilityMass.pairTensorMass_marginalLeft_weight]
      rw [htail]

/--
Right marginal of a finite tensor-prefix pair law factors over coordinates.
This is the right-endpoint marginal part of Mossel's Proposition 2.4.
-/
theorem pairTensorPrefixMass_marginalRight_weight
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ n : ℕ,
      (marginalRight (pairTensorPrefixMass P n)).weight =
        nonemptyTensorPrefixProduct
          (fun i : ℕ => (marginalRight (P i)).weight) n
  | 0 => by
      rfl
  | n + 1 => by
      funext y
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      have htail :=
        congrFun (pairTensorPrefixMass_marginalRight_weight Ptail n) y.2
      change
        (marginalRight (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n))).weight (y.1, y.2) =
          (marginalRight (P 0)).weight y.1 *
            nonemptyTensorPrefixProduct
              (fun i : ℕ => (marginalRight (P (i + 1))).weight) n y.2
      rw [Mossel.FiniteProbabilityMass.pairTensorMass_marginalRight_weight]
      rw [htail]

/--
Finite-prefix product form of Mossel's Proposition 2.4.

If every coordinate law has full left support, the right-to-left Markov operator of the
tensor-prefix product law sends a product observable `∏ᵢ gᵢ(yᵢ)` to the product `∏ᵢ Tᵢ gᵢ(xᵢ)`.
-/
theorem pairTensorPrefixMass_markovRightToLeft_product
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (g : ℕ → Y → ℝ) :
    ∀ n : ℕ,
      markovRightToLeft (pairTensorPrefixMass P n)
          (nonemptyTensorPrefixProduct g n)
        =
      nonemptyTensorPrefixProduct
        (fun i : ℕ => markovRightToLeft (P i) (g i)) n
  | 0 => by
      rfl
  | n + 1 => by
      funext x
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      let gtail : ℕ → Y → ℝ := fun i => g (i + 1)
      have htail_left :
          LeftFullSupport (pairTensorPrefixMass Ptail n) := by
        exact leftFullSupport_pairTensorPrefixMass Ptail
          (fun i : ℕ => hleft (i + 1)) n
      have hmul :=
        pairTensorMass_markovRightToLeft_mul
          (P 0) (pairTensorPrefixMass Ptail n)
          (hleft 0) htail_left
          (g 0) (nonemptyTensorPrefixProduct gtail n) x
      have htail :=
        congrFun
          (pairTensorPrefixMass_markovRightToLeft_product
            Ptail (fun i : ℕ => hleft (i + 1)) gtail n)
          x.2
      change
        markovRightToLeft
            (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n))
            (fun y : Y × NonemptyTensorPowerType Y n =>
              g 0 y.1 * nonemptyTensorPrefixProduct gtail n y.2) x
          =
        markovRightToLeft (P 0) (g 0) x.1 *
          nonemptyTensorPrefixProduct
            (fun i : ℕ => markovRightToLeft (P (i + 1)) (g (i + 1))) n x.2
      rw [hmul, htail]

/--
Arbitrary-observable successor form of Mossel's Proposition 2.4.

On a tensor prefix with head coordinate `0` and tail `1..n+1`, the product
Markov operator is obtained by first applying the head-coordinate conditional
expectation inside each tail fiber, and then applying the tail tensor Markov
operator.  This is the finite recursive form of `T = ⊗ᵢ Tᵢ`.
-/
theorem pairTensorPrefixMass_markovRightToLeft_succ
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (n : ℕ)
    (H : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    markovRightToLeft (pairTensorPrefixMass P (n + 1)) H =
      fun x : NonemptyTensorPowerType X (n + 1) =>
        markovRightToLeft (pairTensorPrefixMass (fun i : ℕ => P (i + 1)) n)
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail)) x.1)
          x.2 := by
  let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
  have htail_left :
      LeftFullSupport (pairTensorPrefixMass Ptail n) := by
    exact leftFullSupport_pairTensorPrefixMass Ptail
      (fun i : ℕ => hleft (i + 1)) n
  change
    markovRightToLeft (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n)) H =
      fun x : X × NonemptyTensorPowerType X n =>
        markovRightToLeft (pairTensorPrefixMass Ptail n)
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail)) x.1)
          x.2
  rw [pairTensorMass_markovRightToLeft_eq_partialMarkovSnd_partialMarkovFst
    (P 0) (pairTensorPrefixMass Ptail n) (hleft 0) htail_left H]
  rfl

/--
Recursive tensor product of the one-coordinate right-to-left Markov operators
on a nonempty finite prefix.
-/
def tensorPrefixMarkovRightToLeft
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      (NonemptyTensorPowerType Y n → ℝ) →
        NonemptyTensorPowerType X n → ℝ
  | 0, H => markovRightToLeft (P 0) H
  | n + 1, H =>
      fun x : X × NonemptyTensorPowerType X n =>
        tensorPrefixMarkovRightToLeft (fun i : ℕ => P (i + 1)) n
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail)) x.1)
          x.2

/--
Finite-prefix arbitrary-observable form of Mossel's Proposition 2.4: if every coordinate law has
full left support, the Markov operator of the tensor-prefix pair law equals the recursive
tensor product of the one-coordinate Markov operators.
-/
theorem pairTensorPrefixMass_markovRightToLeft_eq_tensorPrefixMarkovRightToLeft
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i)) :
    ∀ (n : ℕ) (H : NonemptyTensorPowerType Y n → ℝ),
      markovRightToLeft (pairTensorPrefixMass P n) H =
        tensorPrefixMarkovRightToLeft P n H
  | 0, H => by
      rfl
  | n + 1, H => by
      rw [pairTensorPrefixMass_markovRightToLeft_succ P hleft n H]
      funext x
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      let K : NonemptyTensorPowerType Y n → ℝ :=
        fun ytail : NonemptyTensorPowerType Y n =>
          markovRightToLeft (P 0) (fun y0 : Y => H (y0, ytail)) x.1
      change
        markovRightToLeft (pairTensorPrefixMass Ptail n) K x.2 =
          tensorPrefixMarkovRightToLeft Ptail n K x.2
      rw [pairTensorPrefixMass_markovRightToLeft_eq_tensorPrefixMarkovRightToLeft
        Ptail (fun i : ℕ => hleft (i + 1)) n K]

/--
Right-marginal second moment of a product observable factors over a nonempty
finite tensor prefix.
-/
theorem pairTensorPrefixMass_marginalRight_secondMoment_product
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (g : ℕ → Y → ℝ) :
    ∀ n : ℕ,
      (marginalRight (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct g n)
        =
      nonemptyScalarPrefixProduct
        (fun i : ℕ => (marginalRight (P i)).secondMoment (g i)) n
  | 0 => by
      rfl
  | n + 1 => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      let gtail : ℕ → Y → ℝ := fun i => g (i + 1)
      have htail :=
        pairTensorPrefixMass_marginalRight_secondMoment_product Ptail gtail n
      change
        (marginalRight (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n))).secondMoment
            (fun y : Y × NonemptyTensorPowerType Y n =>
              g 0 y.1 * nonemptyTensorPrefixProduct gtail n y.2)
          =
        (marginalRight (P 0)).secondMoment (g 0) *
          nonemptyScalarPrefixProduct
            (fun i : ℕ => (marginalRight (P (i + 1))).secondMoment (g (i + 1))) n
      rw [pairTensorMass_marginalRight_secondMoment_mul]
      rw [htail]

/--
Left-marginal second moment of a product observable factors over a nonempty
finite tensor prefix.
-/
theorem pairTensorPrefixMass_marginalLeft_secondMoment_product
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (f : ℕ → X → ℝ) :
    ∀ n : ℕ,
      (marginalLeft (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct f n)
        =
      nonemptyScalarPrefixProduct
        (fun i : ℕ => (marginalLeft (P i)).secondMoment (f i)) n
  | 0 => by
      rfl
  | n + 1 => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i => P (i + 1)
      let ftail : ℕ → X → ℝ := fun i => f (i + 1)
      have htail :=
        pairTensorPrefixMass_marginalLeft_secondMoment_product Ptail ftail n
      change
        (marginalLeft (pairTensorMass (P 0) (pairTensorPrefixMass Ptail n))).secondMoment
            (fun x : X × NonemptyTensorPowerType X n =>
              f 0 x.1 * nonemptyTensorPrefixProduct ftail n x.2)
          =
        (marginalLeft (P 0)).secondMoment (f 0) *
          nonemptyScalarPrefixProduct
            (fun i : ℕ => (marginalLeft (P (i + 1))).secondMoment (f (i + 1))) n
      rw [pairTensorMass_marginalLeft_secondMoment_mul]
      rw [htail]

/--
Finite-prefix product-component contraction from Mossel's Proposition 2.12.

If each coordinate law has full left support and maximal-correlation bound `ρᵢ`, and each factor
`gᵢ` is centered on the right marginal, then the product Markov operator contracts the
second moment of `∏ᵢ gᵢ` by `∏ᵢ ρᵢ²`.
-/
theorem pairTensorPrefixMass_markovSecondMoment_product_le
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (ρ : ℕ → ℝ)
    (hP : ∀ i : ℕ, (P i).PairMaximalCorrelationAtMost (ρ i))
    (g : ℕ → Y → ℝ)
    (hcenter : ∀ i : ℕ, (marginalRight (P i)).avg (g i) = 0) :
    ∀ n : ℕ,
      (marginalLeft (pairTensorPrefixMass P n)).secondMoment
          (markovRightToLeft (pairTensorPrefixMass P n)
            (nonemptyTensorPrefixProduct g n))
        ≤
      nonemptyScalarPrefixProduct (fun i : ℕ => ρ i ^ (2 : ℕ)) n *
        (marginalRight (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct g n) := by
  intro n
  let Tg : ℕ → X → ℝ := fun i : ℕ => markovRightToLeft (P i) (g i)
  have hmarkov :
      markovRightToLeft (pairTensorPrefixMass P n)
          (nonemptyTensorPrefixProduct g n)
        =
      nonemptyTensorPrefixProduct Tg n :=
    pairTensorPrefixMass_markovRightToLeft_product P hleft g n
  have hleft_factor :
      (marginalLeft (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct Tg n)
        =
      nonemptyScalarPrefixProduct
        (fun i : ℕ => (marginalLeft (P i)).secondMoment (Tg i)) n :=
    pairTensorPrefixMass_marginalLeft_secondMoment_product P Tg n
  have hright_factor :
      (marginalRight (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct g n)
        =
      nonemptyScalarPrefixProduct
        (fun i : ℕ => (marginalRight (P i)).secondMoment (g i)) n :=
    pairTensorPrefixMass_marginalRight_secondMoment_product P g n
  have hcoord :
      ∀ i : ℕ,
        (marginalLeft (P i)).secondMoment (Tg i)
          ≤
        (ρ i ^ (2 : ℕ)) * (marginalRight (P i)).secondMoment (g i) := by
    intro i
    exact marginalLeft_secondMoment_markovRightToLeft_le_rho_sq
      (P i) (hleft i) (hP i) (g i) (hcenter i)
  have hprod_le :
      nonemptyScalarPrefixProduct
          (fun i : ℕ => (marginalLeft (P i)).secondMoment (Tg i)) n
        ≤
      nonemptyScalarPrefixProduct
          (fun i : ℕ =>
            ρ i ^ (2 : ℕ) * (marginalRight (P i)).secondMoment (g i)) n := by
    exact nonemptyScalarPrefixProduct_le
      (fun i : ℕ => (marginalLeft (P i)).secondMoment (Tg i))
      (fun i : ℕ =>
        ρ i ^ (2 : ℕ) * (marginalRight (P i)).secondMoment (g i))
      (fun i : ℕ => (marginalLeft (P i)).secondMoment_nonneg (Tg i))
      (fun i : ℕ =>
        mul_nonneg (sq_nonneg (ρ i))
          ((marginalRight (P i)).secondMoment_nonneg (g i)))
      hcoord n
  calc
    (marginalLeft (pairTensorPrefixMass P n)).secondMoment
        (markovRightToLeft (pairTensorPrefixMass P n)
          (nonemptyTensorPrefixProduct g n))
        =
      (marginalLeft (pairTensorPrefixMass P n)).secondMoment
        (nonemptyTensorPrefixProduct Tg n) := by
        rw [hmarkov]
    _ =
      nonemptyScalarPrefixProduct
          (fun i : ℕ => (marginalLeft (P i)).secondMoment (Tg i)) n := hleft_factor
    _ ≤
      nonemptyScalarPrefixProduct
          (fun i : ℕ =>
            ρ i ^ (2 : ℕ) * (marginalRight (P i)).secondMoment (g i)) n := hprod_le
    _ =
      nonemptyScalarPrefixProduct (fun i : ℕ => ρ i ^ (2 : ℕ)) n *
        nonemptyScalarPrefixProduct
          (fun i : ℕ => (marginalRight (P i)).secondMoment (g i)) n := by
        rw [nonemptyScalarPrefixProduct_mul]
    _ =
      nonemptyScalarPrefixProduct (fun i : ℕ => ρ i ^ (2 : ℕ)) n *
        (marginalRight (pairTensorPrefixMass P n)).secondMoment
          (nonemptyTensorPrefixProduct g n) := by
        rw [hright_factor]

end FiniteProbabilityMass

end

end Invariance.Mossel
