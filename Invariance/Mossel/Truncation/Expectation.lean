import Invariance.Mossel.Truncation.Tail
import Invariance.Mossel.Regularization.ProductFiber

/-!
# Expected truncation tail estimates

The proof of Mossel's Theorem 4.2 applies the deterministic tail estimates for `ζ` and `χ`
after taking expectations. This file states them for finite weighted expectations, with the
function split as `a + b` into a low-degree part `a` and a tail `b`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

theorem avg_neg (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => -f ω) = -P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

theorem abs_avg_le_avg_abs (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) :
    |P.avg f| ≤ P.avg (fun ω : Ω => |f ω|) := by
  have hupper :
      P.avg f ≤ P.avg (fun ω : Ω => |f ω|) :=
    P.avg_le_of_pointwise fun ω => le_abs_self (f ω)
  have hlower :
      -P.avg f ≤ P.avg (fun ω : Ω => |f ω|) := by
    have h :=
      P.avg_le_of_pointwise
        (f := fun ω : Ω => -f ω)
        (g := fun ω : Ω => |f ω|)
        (fun ω => neg_le_abs (f ω))
    rwa [avg_neg] at h
  rw [abs_le]
  exact ⟨by linarith, hupper⟩

/--
Expectation form of the `ζ` tail perturbation estimate from
Theorem 4.2: if the full value `a+b` stays in `[0,1]^k` pointwise, then
the expected truncation change `|E ζ(a+b) - E ζ(a)|` is bounded by the expected tail
`∑ᵢ(|aᵢbᵢ|+bᵢ²)`.
-/
theorem abs_avg_trunc_add_sub_avg_trunc_le_avg_tail
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (a b : Ω → Fin k → ℝ)
    (hmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ a ω i + b ω i ∧ a ω i + b ω i ≤ 1) :
    |P.avg (fun ω : Ω => trunc (fun i : Fin k => a ω i + b ω i)) -
        P.avg (fun ω : Ω => trunc (a ω))|
      ≤
    P.avg (fun ω : Ω =>
      ∑ i : Fin k, (|a ω i * b ω i| + b ω i ^ (2 : ℕ))) := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω =>
        trunc (fun i : Fin k => a ω i + b ω i) - trunc (a ω))).trans
    (P.avg_le_of_pointwise fun ω =>
      abs_trunc_add_sub_trunc_le_sum_abs_mul_add_sq_tail (hmem ω))

/--
Expectation form of the `χ` tail perturbation estimate: the clamped product is
`1`-Lipschitz in coordinate `ℓ¹`, so the expected change is bounded by the
expected sum of absolute coordinate tails.
-/
theorem abs_avg_truncProd_add_sub_avg_truncProd_le_avg_tail
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (a b : Ω → Fin k → ℝ) :
    |P.avg (fun ω : Ω => truncProd (fun i : Fin k => a ω i + b ω i)) -
        P.avg (fun ω : Ω => truncProd (a ω))|
      ≤ P.avg (fun ω : Ω => ∑ i : Fin k, |b ω i|) := by
  rw [← avg_sub]
  exact (abs_avg_le_avg_abs P
      (fun ω : Ω =>
        truncProd (fun i : Fin k => a ω i + b ω i) - truncProd (a ω))).trans
    (P.avg_le_of_pointwise fun ω =>
      abs_truncProd_add_sub_truncProd_le_sum_abs_tail (a ω) (b ω))

end FiniteProbabilityMass

end

end Invariance.Mossel
