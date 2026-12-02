import Invariance.Mossel.SmoothedTruncation.PowerLaw

/-!
# Two-space form of the tail step in Mossel's Theorem 4.2

`Invariance.Mossel.SmoothedTruncation.TailAssembly` proves the high-degree tail step when both
expectations are taken with respect to the same finite probability mass. Mossel's Theorem 4.2
compares `Q(X)` and `Q(Y)`, which may live over different product spaces. This file proves the
same estimates for two finite probability masses `PR` and `PS`, for `ζ = trunc` and
`χ = truncProd`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
Mossel's Theorem 4.2, tail step for `ζ = trunc` over two probability spaces: if `lowR + tailR`
and `lowS + tailS` are `[0,1]`-valued and the `trunc` expectations of the low parts differ by at
most `η`, the full expectations differ by at most
`η + truncSecondMomentTailBudget PR lowR tailR + truncSecondMomentTailBudget PS lowS tailS`.
-/
theorem abs_avg_trunc_twoMass_full_sub_full_le_low_error_add_tailBudgets
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS) {k : ℕ}
    (lowR tailR : ΩR → Fin k → ℝ)
    (lowS tailS : ΩS → Fin k → ℝ) {η : ℝ}
    (hRmem : ∀ ω : ΩR, ∀ i : Fin k,
      0 ≤ lowR ω i + tailR ω i ∧ lowR ω i + tailR ω i ≤ 1)
    (hSmem : ∀ ω : ΩS, ∀ i : Fin k,
      0 ≤ lowS ω i + tailS ω i ∧ lowS ω i + tailS ω i ≤ 1)
    (hlow :
      |PR.avg (fun ω : ΩR => trunc (lowR ω)) -
          PS.avg (fun ω : ΩS => trunc (lowS ω))| ≤ η) :
    |PR.avg (fun ω : ΩR => trunc (fun i : Fin k => lowR ω i + tailR ω i)) -
        PS.avg (fun ω : ΩS => trunc (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤
    η +
      truncSecondMomentTailBudget PR lowR tailR +
      truncSecondMomentTailBudget PS lowS tailS := by
  let fullR : ΩR → Fin k → ℝ :=
    fun ω i => lowR ω i + tailR ω i
  let fullS : ΩS → Fin k → ℝ :=
    fun ω i => lowS ω i + tailS ω i
  let AR : ℝ := PR.avg fun ω : ΩR => trunc (fullR ω)
  let BR : ℝ := PR.avg fun ω : ΩR => trunc (lowR ω)
  let BS : ℝ := PS.avg fun ω : ΩS => trunc (lowS ω)
  let AS : ℝ := PS.avg fun ω : ΩS => trunc (fullS ω)
  have htailR :
      |AR - BR| ≤ truncSecondMomentTailBudget PR lowR tailR := by
    simpa [AR, BR, fullR, truncSecondMomentTailBudget] using
      abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail
        PR lowR tailR hRmem
  have htailS :
      |BS - AS| ≤ truncSecondMomentTailBudget PS lowS tailS := by
    have h :=
      abs_avg_trunc_add_sub_avg_trunc_le_secondMoment_tail
        PS lowS tailS hSmem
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
          truncSecondMomentTailBudget PR lowR tailR +
          truncSecondMomentTailBudget PS lowS tailS := by
    linarith
  simpa [AR, AS, fullR, fullS] using hfinal

/--
The two-space `ζ = trunc` tail step with the error collected into one bound `≤ ε`.
-/
theorem abs_avg_trunc_twoMass_full_sub_full_le_of_budget
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS) {k : ℕ}
    (lowR tailR : ΩR → Fin k → ℝ)
    (lowS tailS : ΩS → Fin k → ℝ) {η ε : ℝ}
    (hRmem : ∀ ω : ΩR, ∀ i : Fin k,
      0 ≤ lowR ω i + tailR ω i ∧ lowR ω i + tailR ω i ≤ 1)
    (hSmem : ∀ ω : ΩS, ∀ i : Fin k,
      0 ≤ lowS ω i + tailS ω i ∧ lowS ω i + tailS ω i ≤ 1)
    (hlow :
      |PR.avg (fun ω : ΩR => trunc (lowR ω)) -
          PS.avg (fun ω : ΩS => trunc (lowS ω))| ≤ η)
    (hbudget :
      η +
          truncSecondMomentTailBudget PR lowR tailR +
          truncSecondMomentTailBudget PS lowS tailS
        ≤ ε) :
    |PR.avg (fun ω : ΩR => trunc (fun i : Fin k => lowR ω i + tailR ω i)) -
        PS.avg (fun ω : ΩS => trunc (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤ ε :=
  (abs_avg_trunc_twoMass_full_sub_full_le_low_error_add_tailBudgets
    PR PS lowR tailR lowS tailS hRmem hSmem hlow).trans hbudget

/--
Mossel's Theorem 4.2, tail step for `χ = truncProd` over two probability spaces: if the
`truncProd` expectations of the low parts differ by at most `η`, the full expectations differ by
at most `η + truncProdSecondMomentTailBudget PR tailR + truncProdSecondMomentTailBudget PS tailS`.
-/
theorem abs_avg_truncProd_twoMass_full_sub_full_le_low_error_add_tailBudgets
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS) {k : ℕ}
    (lowR tailR : ΩR → Fin k → ℝ)
    (lowS tailS : ΩS → Fin k → ℝ) {η : ℝ}
    (hlow :
      |PR.avg (fun ω : ΩR => truncProd (lowR ω)) -
          PS.avg (fun ω : ΩS => truncProd (lowS ω))| ≤ η) :
    |PR.avg (fun ω : ΩR => truncProd (fun i : Fin k => lowR ω i + tailR ω i)) -
        PS.avg (fun ω : ΩS => truncProd (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤
    η +
      truncProdSecondMomentTailBudget PR tailR +
      truncProdSecondMomentTailBudget PS tailS := by
  let fullR : ΩR → Fin k → ℝ :=
    fun ω i => lowR ω i + tailR ω i
  let fullS : ΩS → Fin k → ℝ :=
    fun ω i => lowS ω i + tailS ω i
  let AR : ℝ := PR.avg fun ω : ΩR => truncProd (fullR ω)
  let BR : ℝ := PR.avg fun ω : ΩR => truncProd (lowR ω)
  let BS : ℝ := PS.avg fun ω : ΩS => truncProd (lowS ω)
  let AS : ℝ := PS.avg fun ω : ΩS => truncProd (fullS ω)
  have htailR :
      |AR - BR| ≤ truncProdSecondMomentTailBudget PR tailR := by
    simpa [AR, BR, fullR, truncProdSecondMomentTailBudget] using
      abs_avg_truncProd_add_sub_avg_truncProd_le_secondMoment_tail
        PR lowR tailR
  have htailS :
      |BS - AS| ≤ truncProdSecondMomentTailBudget PS tailS := by
    have h :=
      abs_avg_truncProd_add_sub_avg_truncProd_le_secondMoment_tail
        PS lowS tailS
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
          truncProdSecondMomentTailBudget PR tailR +
          truncProdSecondMomentTailBudget PS tailS := by
    linarith
  simpa [AR, AS, fullR, fullS] using hfinal

/--
The two-space `χ = truncProd` tail step with the error collected into one bound `≤ ε`.
-/
theorem abs_avg_truncProd_twoMass_full_sub_full_le_of_budget
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS) {k : ℕ}
    (lowR tailR : ΩR → Fin k → ℝ)
    (lowS tailS : ΩS → Fin k → ℝ) {η ε : ℝ}
    (hlow :
      |PR.avg (fun ω : ΩR => truncProd (lowR ω)) -
          PS.avg (fun ω : ΩS => truncProd (lowS ω))| ≤ η)
    (hbudget :
      η +
          truncProdSecondMomentTailBudget PR tailR +
          truncProdSecondMomentTailBudget PS tailS
        ≤ ε) :
    |PR.avg (fun ω : ΩR => truncProd (fun i : Fin k => lowR ω i + tailR ω i)) -
        PS.avg (fun ω : ΩS => truncProd (fun i : Fin k => lowS ω i + tailS ω i))|
      ≤ ε :=
  (abs_avg_truncProd_twoMass_full_sub_full_le_low_error_add_tailBudgets
    PR PS lowR tailR lowS tailS hlow).trans hbudget

end FiniteProbabilityMass

end

end Invariance.Mossel
