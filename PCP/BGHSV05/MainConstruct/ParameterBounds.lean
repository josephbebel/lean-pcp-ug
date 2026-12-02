import PCP.BGHSV04.Common.UniformCarrier

/-!
# Uniform degree parameters for the two-index verifier of Section 8.3

For the Circuit Value instances of size `n`, the number of route words `|Fin (RouteDimension D) →
ZMod 2|` is at most `10 (3n + 19)`, uniformly in the instance.  This file uses that bound to
verify the degree conditions of the weighted two-index verifier of Section 8.3 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to
Coding*, for the choices `assignmentDegree = 10 * (3 * n + 19)` and
`constraintDegree = degreeBound = 117 * (10 * (3 * n + 19))`.  The field-size, sampler,
repetition and threshold conditions of Section 8.3 are not treated here.
-/

namespace PCP.BGHSV05
section

open PCP.BGHSV04
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

/-- The degree conditions of the two-index verifier hold for every Circuit Value instance `X` of
size `n`, with assignment degree `10 (3n + 19)` and constraint degree and degree bound
`117 · 10 (3n + 19)`: the route-word count is at most both degrees, `commonTwoIndexConstraintBound`
holds, and the two residual degrees are at most `117 · 10 (3n + 19)`. -/
theorem commonTwoIndex_uniform_degree_premises
    (n : ℕ) :
    ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
          10 * (3 * n + 19) ∧
        1 * Fintype.card (Fin (RouteDimension
          (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
          117 * (10 * (3 * n + 19)) ∧
        commonTwoIndexConstraintBound
          (constraintDegree := 117 * (10 * (3 * n + 19))) X ∧
        max (117 * (10 * (3 * n + 19)))
            (Fintype.card (Fin 4 → ZMod 2) * (10 * (3 * n + 19))) ≤
          117 * (10 * (3 * n + 19)) ∧
        max (117 * (10 * (3 * n + 19)))
            (((Fintype.card ConstantGateType - 1) +
              3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card
                (Fin (RouteDimension
                  (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2))
                (max (10 * (3 * n + 19))
                  (max (10 * (3 * n + 19)) (10 * (3 * n + 19))))) ≤
          117 * (10 * (3 * n + 19)) := by
  intro X
  let H : ℕ := 10 * (3 * n + 19)
  let Q : ℕ :=
    Fintype.card
      (Fin (RouteDimension
        (StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2)
  have hQ : Q ≤ H := by
    simpa [Q, H] using commonTwoIndex_routeWordCard_le_uniform X
  have hconstraint : commonTwoIndexConstraintBound
      (constraintDegree := 117 * H) X := by
    simpa [H] using
      (commonTwoIndexConstraintBound_of_uniform_degree
        (n := n) (constraintDegree := 117 * H) (by omega) X)
  have hres := commonTwoIndex_residualDegreeBound_of_uniform X
  have hres' : max (117 * H)
      (((Fintype.card ConstantGateType - 1) +
        3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
        max Q (max H (max H H))) ≤ 117 * H := by
    simpa [H, Q] using hres
  have hres0 : max (117 * H)
      (Fintype.card (Fin 4 → ZMod 2) * H) ≤ 117 * H := by
    have hcard4 : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
    rw [hcard4]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [H, Q] using hQ
  · have : Q ≤ 117 * H := by omega
    simpa [H, Q] using this
  · simpa [H] using hconstraint
  · exact hres0
  · simpa [H, Q] using hres'

end
end
end PCP.BGHSV05
