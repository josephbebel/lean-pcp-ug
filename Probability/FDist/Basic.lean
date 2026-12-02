import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic

/-!
# Finite probability distributions

This file defines `FDist α`, a probability distribution on a finite type `α` given by
`NNReal`-valued point masses summing to one, with event probabilities, point masses, pushforward
(`map`), monadic `bind`, independent products, `n`-fold independent samples (`iid`) and total
variation distance. Probabilities are finite sums and pushforwards are sums over fibers.
-/

namespace Probability

open scoped BigOperators

noncomputable section

/-- Base-two logarithm. -/
def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- A finite probability distribution on `α`, represented by nonnegative point masses. -/
structure FDist (α : Type*) [Fintype α] where
  p : α → NNReal
  mass_one : ∑ a, p a = 1

namespace FDist

variable {α β γ : Type*}
variable [Fintype α] [Fintype β] [Fintype γ]

@[ext]
theorem ext {μ ν : FDist α} (h : ∀ a, μ.p a = ν.p a) : μ = ν := by
  cases μ with
  | mk p hp =>
    cases ν with
    | mk q hq =>
      have hpq : p = q := funext h
      cases hpq
      rfl

/-- The probability of an event, as an `NNReal`. -/
def probNNReal (μ : FDist α) (E : α → Prop) [DecidablePred E] : NNReal :=
  ∑ a, if E a then μ.p a else 0

/-- The probability of an event, as a real number. -/
def prob (μ : FDist α) (E : α → Prop) [DecidablePred E] : ℝ :=
  (μ.probNNReal E : ℝ)

@[simp]
theorem probNNReal_true (μ : FDist α) : μ.probNNReal (fun _ => True) = 1 := by
  simp [probNNReal, μ.mass_one]

@[simp]
theorem prob_true (μ : FDist α) : μ.prob (fun _ => True) = 1 := by
  simp [prob]

theorem probNNReal_le_one (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.probNNReal E ≤ 1 := by
  rw [← μ.mass_one]
  exact Finset.sum_le_sum (by
    intro a _ha
    by_cases hE : E a <;> simp [hE])

theorem prob_nonneg (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    0 ≤ μ.prob E := by
  exact_mod_cast (zero_le (a := μ.probNNReal E))

theorem prob_le_one (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.prob E ≤ 1 := by
  exact_mod_cast (μ.probNNReal_le_one E)

/-- Point mass at `a`. -/
def pure (a : α) : FDist α := by
  classical
  refine
    { p := fun x => if x = a then 1 else 0
      mass_one := ?_ }
  simp

@[simp]
theorem pure_apply_self [DecidableEq α] (a : α) :
    (pure (α := α) a).p a = 1 := by
  simp [pure]

@[simp]
theorem pure_apply_ne [DecidableEq α] {a x : α} (h : x ≠ a) :
    (pure (α := α) a).p x = 0 := by
  simp [pure, h]

/-- Pushforward of a finite distribution. -/
def map (f : α → β) (μ : FDist α) : FDist β := by
  classical
  refine
    { p := fun b => ∑ a, if f a = b then μ.p a else 0
      mass_one := ?_ }
  calc
    (∑ b : β, ∑ a : α, if f a = b then μ.p a else 0)
        =
      ∑ a : α, ∑ b : β, if f a = b then μ.p a else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ a : α, μ.p a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp
    _ = 1 := μ.mass_one

/-- Monadic bind, equivalently composition with a finite Markov kernel. -/
def bind (μ : FDist α) (κ : α → FDist β) : FDist β := by
  classical
  refine
    { p := fun b => ∑ a, μ.p a * (κ a).p b
      mass_one := ?_ }
  calc
    (∑ b : β, ∑ a : α, μ.p a * (κ a).p b)
        =
      ∑ a : α, ∑ b : β, μ.p a * (κ a).p b := by
        rw [Finset.sum_comm]
    _ =
      ∑ a : α, μ.p a * (∑ b : β, (κ a).p b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ = ∑ a : α, μ.p a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp [(κ a).mass_one]
    _ = 1 := μ.mass_one

/-- Product of independent finite distributions. -/
def prod (μ : FDist α) (ν : FDist β) : FDist (α × β) :=
  μ.bind fun a => (ν.map fun b => (a, b))

/-- Append one coordinate to a `Fin n`-indexed vector. -/
def finSnoc {n : ℕ} (xs : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun i =>
    if h : (i : ℕ) < n then
      xs ⟨i, h⟩
    else
      a

omit [Fintype α] in
@[simp]
theorem finSnoc_last {n : ℕ} (xs : Fin n → α) (a : α) :
    finSnoc xs a ⟨n, Nat.lt_succ_self n⟩ = a := by
  simp [finSnoc]

omit [Fintype α] in
@[simp]
theorem finSnoc_castSucc {n : ℕ} (xs : Fin n → α) (a : α) (i : Fin n) :
    finSnoc xs a i.castSucc = xs i := by
  simp [finSnoc, i.isLt]

/-- The `n`-fold independent product distribution, indexed by `Fin n`. -/
def iid (μ : FDist α) : (n : ℕ) → FDist (Fin n → α)
  | 0 => pure (fun i => Fin.elim0 i)
  | n + 1 => ((iid μ n).prod μ).map fun z => finSnoc z.1 z.2

/-- Total variation distance between finite distributions. -/
def tv (μ ν : FDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|

theorem tv_nonneg (μ ν : FDist α) : 0 ≤ tv μ ν := by
  unfold tv
  positivity

theorem tv_comm (μ ν : FDist α) : tv μ ν = tv ν μ := by
  unfold tv
  congr 1
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [abs_sub_comm]

end FDist

end

end Probability
