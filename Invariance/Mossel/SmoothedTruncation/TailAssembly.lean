import Invariance.Mossel.Truncation.MomentTail

/-!
# Tail assembly for Mossel's smoothed invariance theorem

This file proves the high-degree tail step of Theorem 4.2 of Mossel, "Gaussian bounds for noise
correlation of functions". Write each of two vector-valued functions as `full = low + tail`. If
the low-degree parts satisfy an invariance estimate `η` for `ζ = trunc` or `χ = truncProd`, then
the full functions satisfy it up to `η` plus a second-moment bound on each tail.

## Main definitions

* `truncSecondMomentTailBudget`, `truncProdSecondMomentTailBudget`: the tail error terms
  `∑ᵢ (‖lowᵢ‖₂ ‖tailᵢ‖₂ + ‖tailᵢ‖₂²)` and `∑ᵢ ‖tailᵢ‖₂`.

## Main results

* `abs_avg_trunc_full_sub_full_le_low_error_add_tailBudgets`
* `abs_avg_truncProd_full_sub_full_le_low_error_add_tailBudgets`
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The tail error term for `ζ = trunc` in Mossel's Theorem 4.2:
`∑ᵢ (√E[lowᵢ²] · √E[tailᵢ²] + E[tailᵢ²])`.

For `full = low + tail` this bounds the tail term `E ∑ᵢ (|lowᵢ tailᵢ| + tailᵢ²)` of the paper,
after Cauchy–Schwarz in each coordinate.
-/
def truncSecondMomentTailBudget
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (low tail : Ω → Fin k → ℝ) : ℝ :=
  ∑ i : Fin k,
    (Real.sqrt (P.secondMoment fun ω : Ω => low ω i) *
        Real.sqrt (P.secondMoment fun ω : Ω => tail ω i) +
      P.secondMoment fun ω : Ω => tail ω i)

/--
The tail error term `∑ᵢ √E[tailᵢ²]` for `χ = truncProd` in Mossel's Theorem 4.2.
-/
def truncProdSecondMomentTailBudget
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (tail : Ω → Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, Real.sqrt (P.secondMoment fun ω : Ω => tail ω i)

/--
Mossel's Theorem 4.2: the tail step for the `ζ = trunc` functional.

If `lowR + tailR` and `lowS + tailS` are `[0,1]`-valued and the `trunc` expectations of the low
parts differ by at most `η`, then the full `trunc` expectations differ by at most
`η + truncSecondMomentTailBudget P lowR tailR + truncSecondMomentTailBudget P lowS tailS`.
-/
theorem abs_avg_trunc_full_sub_full_le_low_error_add_tailBudgets
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (lowR tailR lowS tailS : Ω → Fin k → ℝ) {η : ℝ}
    (hRmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ lowR ω i + tailR ω i ∧ lowR ω i + tailR ω i ≤ 1)
    (hSmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ lowS ω i + tailS ω i ∧ lowS ω i + tailS ω i ≤ 1)
    (hlow :
      |P.avg (fun ω : Ω => trunc (lowR ω)) -
          P.avg (fun ω : Ω => trunc (lowS ω))| ≤ η) :
    |P.avg (fun ω : Ω => trunc (fun i : Fin k => lowR ω i + tailR ω i)) -
        P.avg (fun ω : Ω => trunc (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤
    η +
      truncSecondMomentTailBudget P lowR tailR +
      truncSecondMomentTailBudget P lowS tailS := by
  let fullR : Ω → Fin k → ℝ :=
    fun ω i => lowR ω i + tailR ω i
  let fullS : Ω → Fin k → ℝ :=
    fun ω i => lowS ω i + tailS ω i
  let AR : ℝ := P.avg fun ω : Ω => trunc (fullR ω)
  let BR : ℝ := P.avg fun ω : Ω => trunc (lowR ω)
  let BS : ℝ := P.avg fun ω : Ω => trunc (lowS ω)
  let AS : ℝ := P.avg fun ω : Ω => trunc (fullS ω)
  have htailR :
      |AR - BR| ≤ truncSecondMomentTailBudget P lowR tailR := by
    simpa [AR, BR, fullR, truncSecondMomentTailBudget] using
      abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail
        P lowR tailR hRmem
  have htailS :
      |BS - AS| ≤ truncSecondMomentTailBudget P lowS tailS := by
    have h :=
      abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail
        P lowS tailS hSmem
    simpa [AS, BS, fullS, truncSecondMomentTailBudget, abs_sub_comm] using h
  have htri :
      |AR - AS| ≤ |AR - BR| + |BR - BS| + |BS - AS| := by
    calc
      |AR - AS|
          = |(AR - BR) + (BR - BS) + (BS - AS)| := by
            ring_nf
      _ ≤ |AR - BR| + |BR - BS| + |BS - AS| := by
            have h₁ :
                |(AR - BR) + (BR - BS) + (BS - AS)|
                  ≤ |(AR - BR) + (BR - BS)| + |BS - AS| :=
              abs_add_le ((AR - BR) + (BR - BS)) (BS - AS)
            have h₂ :
                |(AR - BR) + (BR - BS)| ≤ |AR - BR| + |BR - BS| :=
              abs_add_le (AR - BR) (BR - BS)
            linarith
  have hlow' : |BR - BS| ≤ η := by
    simpa [BR, BS] using hlow
  have hfinal :
      |AR - AS| ≤
        η +
          truncSecondMomentTailBudget P lowR tailR +
          truncSecondMomentTailBudget P lowS tailS := by
    linarith
  simpa [AR, AS, fullR, fullS] using hfinal

/--
Mossel's Theorem 4.2 for `ζ = trunc`, with the error collected into one bound: if
`η + truncSecondMomentTailBudget P lowR tailR + truncSecondMomentTailBudget P lowS tailS ≤ ε`,
the full truncation expectations differ by at most `ε`.
-/
theorem abs_avg_trunc_full_sub_full_le_of_budget
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (lowR tailR lowS tailS : Ω → Fin k → ℝ) {η ε : ℝ}
    (hRmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ lowR ω i + tailR ω i ∧ lowR ω i + tailR ω i ≤ 1)
    (hSmem : ∀ ω : Ω, ∀ i : Fin k,
      0 ≤ lowS ω i + tailS ω i ∧ lowS ω i + tailS ω i ≤ 1)
    (hlow :
      |P.avg (fun ω : Ω => trunc (lowR ω)) -
          P.avg (fun ω : Ω => trunc (lowS ω))| ≤ η)
    (hbudget :
      η +
          truncSecondMomentTailBudget P lowR tailR +
          truncSecondMomentTailBudget P lowS tailS
        ≤ ε) :
    |P.avg (fun ω : Ω => trunc (fun i : Fin k => lowR ω i + tailR ω i)) -
        P.avg (fun ω : Ω => trunc (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤ ε := by
  exact (abs_avg_trunc_full_sub_full_le_low_error_add_tailBudgets
    P lowR tailR lowS tailS hRmem hSmem hlow).trans hbudget

/--
Mossel's Theorem 4.2: tail assembly for the `χ = truncProd` functional.

If the low-degree parts satisfy `|E truncProd lowR - E truncProd lowS| ≤ η`, the full functions
satisfy the same estimate with error `η + ∑ᵢ √E[tailRᵢ²] + ∑ᵢ √E[tailSᵢ²]`. No `[0,1]`
hypothesis is needed, since `truncProd` is globally Lipschitz.
-/
theorem abs_avg_truncProd_full_sub_full_le_low_error_add_tailBudgets
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (lowR tailR lowS tailS : Ω → Fin k → ℝ) {η : ℝ}
    (hlow :
      |P.avg (fun ω : Ω => truncProd (lowR ω)) -
          P.avg (fun ω : Ω => truncProd (lowS ω))| ≤ η) :
    |P.avg (fun ω : Ω => truncProd (fun i : Fin k => lowR ω i + tailR ω i)) -
        P.avg (fun ω : Ω => truncProd (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤
    η +
      truncProdSecondMomentTailBudget P tailR +
      truncProdSecondMomentTailBudget P tailS := by
  let fullR : Ω → Fin k → ℝ :=
    fun ω i => lowR ω i + tailR ω i
  let fullS : Ω → Fin k → ℝ :=
    fun ω i => lowS ω i + tailS ω i
  let AR : ℝ := P.avg fun ω : Ω => truncProd (fullR ω)
  let BR : ℝ := P.avg fun ω : Ω => truncProd (lowR ω)
  let BS : ℝ := P.avg fun ω : Ω => truncProd (lowS ω)
  let AS : ℝ := P.avg fun ω : Ω => truncProd (fullS ω)
  have htailR :
      |AR - BR| ≤ truncProdSecondMomentTailBudget P tailR := by
    simpa [AR, BR, fullR, truncProdSecondMomentTailBudget] using
      abs_avg_truncProd_add_sub_avg_truncProd_le_secondMoment_tail
        P lowR tailR
  have htailS :
      |BS - AS| ≤ truncProdSecondMomentTailBudget P tailS := by
    have h :=
      abs_avg_truncProd_add_sub_avg_truncProd_le_secondMoment_tail
        P lowS tailS
    simpa [AS, BS, fullS, truncProdSecondMomentTailBudget, abs_sub_comm] using h
  have htri :
      |AR - AS| ≤ |AR - BR| + |BR - BS| + |BS - AS| := by
    calc
      |AR - AS|
          = |(AR - BR) + (BR - BS) + (BS - AS)| := by
            ring_nf
      _ ≤ |AR - BR| + |BR - BS| + |BS - AS| := by
            have h₁ :
                |(AR - BR) + (BR - BS) + (BS - AS)|
                  ≤ |(AR - BR) + (BR - BS)| + |BS - AS| :=
              abs_add_le ((AR - BR) + (BR - BS)) (BS - AS)
            have h₂ :
                |(AR - BR) + (BR - BS)| ≤ |AR - BR| + |BR - BS| :=
              abs_add_le (AR - BR) (BR - BS)
            linarith
  have hlow' : |BR - BS| ≤ η := by
    simpa [BR, BS] using hlow
  have hfinal :
      |AR - AS| ≤
        η +
          truncProdSecondMomentTailBudget P tailR +
          truncProdSecondMomentTailBudget P tailS := by
    linarith
  simpa [AR, AS, fullR, fullS] using hfinal

/--
Mossel's Theorem 4.2 for `χ = truncProd`, with the error collected into one bound `≤ ε`.
-/
theorem abs_avg_truncProd_full_sub_full_le_of_budget
    (P : FiniteProbabilityMass Ω) {k : ℕ}
    (lowR tailR lowS tailS : Ω → Fin k → ℝ) {η ε : ℝ}
    (hlow :
      |P.avg (fun ω : Ω => truncProd (lowR ω)) -
          P.avg (fun ω : Ω => truncProd (lowS ω))| ≤ η)
    (hbudget :
      η +
          truncProdSecondMomentTailBudget P tailR +
          truncProdSecondMomentTailBudget P tailS
        ≤ ε) :
    |P.avg (fun ω : Ω => truncProd (fun i : Fin k => lowR ω i + tailR ω i)) -
        P.avg (fun ω : Ω => truncProd (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤ ε := by
  exact (abs_avg_truncProd_full_sub_full_le_low_error_add_tailBudgets
    P lowR tailR lowS tailS hlow).trans hbudget

end FiniteProbabilityMass

end

end Invariance.Mossel
