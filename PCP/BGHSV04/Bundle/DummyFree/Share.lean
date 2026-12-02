import PCP.BGHSV04.Bundle.PCPP.WeightedRep
import PCP.BGHSV04.Binary.DummyFreeShare

/-!
# The proof and input shares of the bundled verifier's local view

This file computes the two oracle shares of the local view of
`bundledPhysicalShortSymbolQueryVerifierRep`, the bundled verifier of §8.2 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to
Coding*, without the dummy-padded repetition blocks of the §8.3 weighting. The general facts about
such dummy-free shares are in `PCP.BGHSV04.Binary.DummyFreeShare`.

At ambient dimension one the Proximity Test's input slot is the whole input domain, repeated
`rep` times (`proximityInputSlotRep_card_dim_one`), so the number of base query positions is
exactly

```
N = Aalg + |F| + rep·K,   Aalg = Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) = 5|F| + h
```

and the two shares of the local view are

```
proof share = (Aalg + |F|) / N,      input share = rep·K / N,
```

which sum to `1`. Choosing `rep·K` of order `(Aalg + |F|)/γ` therefore makes the input share close
to `1` and the proof share of order `γ` at the same time. This is the weighting of the paper's
Remark 7.3: one parameter and one factor of `γ`, in contrast with the product shares `A·B` and
`(1-A)(1-B)` of the dummy-padded weighting, whose consequence is
`bundledPhysicalShortWeightedRobustThresholdValidRep_forces_quadratic_delta`.
-/

namespace PCP.BGHSV04
section

open PCP
open MixedQueryPCPVerifier
open PCP.RobustLTC

noncomputable section

/-- The share arithmetic: when the total number of queried positions is `(Aalg + Fc + repK) · t`
and the two oracles occupy `t·(Aalg + Fc)` and `t·repK` of them, the repetition count `t` cancels
and the two shares are `(Aalg + Fc)/(Aalg + Fc + repK)` and `repK/(Aalg + Fc + repK)`. -/
theorem baseOracleShare_arith {proofCard inputCard queryCount alg fieldCard inputSlot t : ℕ}
    (ht : 0 < t)
    (hq : queryCount = (alg + fieldCard + inputSlot) * t)
    (hP : proofCard = t * (alg + fieldCard))
    (hI : inputCard = t * inputSlot) :
    (proofCard : ℝ) / (queryCount : ℝ) =
        ((alg + fieldCard : ℕ) : ℝ) / ((alg + fieldCard + inputSlot : ℕ) : ℝ) ∧
      (inputCard : ℝ) / (queryCount : ℝ) =
        ((inputSlot : ℕ) : ℝ) / ((alg + fieldCard + inputSlot : ℕ) : ℝ) := by
  have htr : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hqr : (queryCount : ℝ) = ((alg + fieldCard + inputSlot : ℕ) : ℝ) * (t : ℝ) := by
    rw [hq]; push_cast; ring
  constructor
  · rw [hP, hqr]
    push_cast
    rw [mul_comm (t : ℝ) ((alg : ℝ) + fieldCard)]
    exact mul_div_mul_right _ _ (ne_of_gt htr)
  · rw [hI, hqr]
    push_cast
    rw [mul_comm (t : ℝ) (inputSlot : ℝ)]
    exact mul_div_mul_right _ _ (ne_of_gt htr)

set_option maxHeartbeats 4000000 in
/-- **The two oracle shares of the bundled local view.** For each random string `r` whose
low-degree line has a nonzero direction, the proof positions (`weightedProofCarrier` at repeat
counts `1, 1`) make up the fraction `(Aalg + |F|)/(Aalg + |F| + rep·K)` of the local view of
`bundledPhysicalShortSymbolQueryVerifierRep`, and the input positions the fraction
`rep·K/(Aalg + |F| + rep·K)`. In particular the two shares sum to `1`. -/
theorem bundledPhysicalShort_baseOracleShares (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ : (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hdirLine : direction r.lowLine.1 (pivot r.lowLine.1) ≠ 0) :
    ((weightedProofCarrier (inputRepeat := 1) (proofRepeat := 1)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).card : ℝ) /
        (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) : ℝ) =
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F : ℕ) : ℝ) /
        ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
          rep * K : ℕ) : ℝ) ∧
    ((weightedInputCarrier (inputRepeat := 1) (proofRepeat := 1)
        (bundledPhysicalShortSymbolQueryVerifierRep (rep := rep)
          (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
          (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
          direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint)
        () r).card : ℝ) /
        (factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) : ℝ) =
      ((rep * K : ℕ) : ℝ) /
        ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F +
          rep * K : ℕ) : ℝ) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  have hRepeat := bundledPhysicalShortQuerySlot_repeat_specRep (rep := rep)
    direction pivot assignmentPoint r hinj
  have hQ : 0 < factorialQueryCount (bundledPhysicalShortQueryCountRep (rep := rep) F h) :=
    Nat.factorial_pos _
  have hprod : 0 < Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
      assignmentPoint r) *
      factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
        (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
          assignmentPoint r)) := by
    rw [hRepeat]; exact hQ
  have ht : 0 < factorialQueryRepeat (bundledPhysicalShortQueryCountRep (rep := rep) F h)
      (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
        assignmentPoint r)) := Nat.pos_of_mul_pos_left hprod
  have hIfull : Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine
      assignmentPoint) = rep * K :=
    proximityInputSlotRep_card_dim_one rep r.lowLine hdirLine assignmentPoint
  have hNexact : Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
      assignmentPoint r) =
      Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * K := by
    have hstep : Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
        assignmentPoint r) =
        Nat.card (bundledPhysicalAlgebraicQuerySlot F h) +
          (Nat.card F +
            Nat.card (proximityInputSlotRep (rep := rep) direction pivot r.lowLine
              assignmentPoint)) := by
      show Nat.card (bundledPhysicalAlgebraicQuerySlot F h ⊕
        (F ⊕ proximityInputSlotRep (rep := rep) direction pivot r.lowLine assignmentPoint)) = _
      simp only [Nat.card_sum]
    rw [hstep, hIfull, Nat.card_eq_fintype_card (α := bundledPhysicalAlgebraicQuerySlot F h),
      Nat.card_eq_fintype_card (α := F)]
    ring
  have hPcard := bundledPhysicalShort_weightedProofCarrier_cardRep (rep := rep)
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
  have hIcard := bundledPhysicalShort_weightedInputCarrier_cardRep (rep := rep)
    (inputRepeat := 1) (proofRepeat := 1)
    (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
    (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
    direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint r
  rw [hIfull] at hIcard
  refine baseOracleShare_arith (t := factorialQueryRepeat
      (bundledPhysicalShortQueryCountRep (rep := rep) F h)
      (Nat.card (bundledPhysicalShortQuerySlotRep (rep := rep) direction pivot
        assignmentPoint r)))
    ht ?_ (by rw [hPcard, one_mul]) (by rw [hIcard, one_mul])
  rw [← hRepeat, hNexact]

end

end
end PCP.BGHSV04
