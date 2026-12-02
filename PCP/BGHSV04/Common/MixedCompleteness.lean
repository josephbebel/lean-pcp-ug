import PCP.BGHSV04.Common.UniformCarrier
import PCP.BGHSV04.Binary.SymbolLift

/-!
# Completeness of the bit-block lift of the common two-index verifier

This is the completeness half of the alphabet change in §8.3 of Ben-Sasson–Goldreich–Harsha–
Sudan–Vadhan (*Robust PCPs of Proximity*). The common two-index verifier is complete for proofs
over `Fin (2 ^ a)`. Writing each proof symbol as a block of `a` bits, with the same queries, gives
an accepting proof for the verifier `symbolQueryLift` that reads a Boolean input and bit-block proof
symbols, the form used by the error-correcting-code step (`commonTwoIndex_mixed_completeness`).
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- Completeness of the bit-block lift: under the degree hypotheses of
`commonTwoIndexQueryVerifier_completeness`, for every Boolean input `y` with `(X, y)` in the
circuit-value language there is a proof `π` with `a`-bit symbols that `symbolQueryLift` of the
common two-index verifier accepts on every random string `R`. -/
theorem commonTwoIndex_mixed_completeness
    {n B f a assignmentDegree constraintDegree degreeBound : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hbits : 2 ≤ 2 ^ a)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hcard : Fintype.card F ≤ 2 ^ a)
    (hassignment : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        assignmentDegree)
    (hdegree : ∀ X : CircuitValueInput n,
      1 * Fintype.card (Fin (RouteDimension
        (PCP.BGHSV04.TwoIndex.StraightLineBridge.inputPaddedTranslatedCircuit X.2.1 X.1.2)) → ZMod 2) ≤
        degreeBound)
    (hconstraint : ∀ X : CircuitValueInput n,
      commonTwoIndexConstraintBound (constraintDegree := constraintDegree) X)
    (X : CircuitValueInput n)
    (y : Fin n → Bool)
    (hy : circuitValueLanguage n X (fun i => eccBoolToFinTwo (y i))) :
    ∃ π : Fin (proofOracleLength F (5 * B) 1) → Fin a → Bool,
      ∀ R, (symbolQueryLift
        (commonTwoIndexQueryVerifier (assignmentDegree := assignmentDegree)
          (constraintDegree := constraintDegree) (degreeBound := degreeBound)
          basis hh4 hBf hB hGateCardCommon hbits direction pivot) hbits).accepts X y π R := by
  let input : Fin n → Fin (2 ^ a) := fun i => boolSymbol hbits (y i)
  have hinput : ∀ i : Fin n,
      input i = Fin.castLE hbits (eccBoolToFinTwo (y i)) := by
    intro i
    simp [input, boolSymbol, eccBoolToFinTwo]
  rcases commonTwoIndexQueryVerifier_completeness
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hBf hB hGateCardCommon hbits direction pivot
      hcard hassignment hdegree hconstraint X
      (fun i => eccBoolToFinTwo (y i)) hy input hinput with
    ⟨proof, hproof⟩
  refine ⟨fun i => symbolBits (proof i), ?_⟩
  intro R
  rw [symbolQueryLift_accepts_iff]
  have hcombine :
      Fin.append (fun i => boolSymbol hbits (y i))
          (fun i => Fin.ofBits (symbolBits (proof i))) =
        combineProof input proof := by
    funext q
    induction q using Fin.addCases with
    | left i =>
        simp [combineProof, input]
    | right i =>
        simp [combineProof, ofBits_symbolBits]
  rw [hcombine]
  exact hproof R

end

end
end PCP.BGHSV04
