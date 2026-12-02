import PCP.BGHSV04.General.FullCarrier.Completeness
import PCP.BGHSV04.Verifier.BalancedArity

/-!
# The general-`m` full verifier at the balanced (factorial-free) query count

Part of the formalization of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan (BGHSV), *Robust PCPs
of Proximity, Shorter PCPs and Applications to Coding*, §8.2–§8.3.

One test of the general-ambient verifier reads the slots of
`bundledPhysicalGeneralFullQuerySlotRep`: the algebraic queries on the two test lines
(`bundledPhysicalGeneralQuerySlot`), the Proximity line, and `rep` repeated input queries.  To get
a verifier of fixed arity, `bundledPhysicalGeneralFullQueryVerifierRep` repeats each slot until the
query count is `factorialQueryCount M = M !`, where `M = bundledPhysicalGeneralFullQueryCountRep
rep F h ≥ |F|`.  A query count of `M !` is far above the `n^{1/m}·poly(log n, 1/δ)` that
Theorem 3.1 requires.

This file is the general-`m` analogue of the balanced definitions in
`PCP.BGHSV04.Bundle.Physical.FullCarrierRep`: the same slots and the same local predicate, at the
polynomial query count `balancedQueryCount M L = M · L`.  The `M · L` reads are distributed over
the `N` slots as evenly as possible, every read addressing a real slot.

With balanced repetition the exact `distanceToAccept` identity becomes a `± 1/L` bound; that
bound is proved in `PCP.BGHSV04.General.Balanced.Robustness`.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The two positivity side conditions of the balanced repetition -/

/-- The slot type `bundledPhysicalGeneralFullQuerySlotRep` has positive `Nat.card` (it contains
the line queries `bundledPhysicalGeneralQuerySlot F h`).  This is the `0 < N` side condition of
the balanced repetition. -/
theorem bundledPhysicalGeneralFullQuerySlot_card_posRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint) :
    0 < Nat.card (bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R) := by
  classical
  let : Finite (proximityInputSlot direction pivot R.1.lowLine inputPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := R.1.lowLine) (assignmentPoint := inputPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  change 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h ⊕
    proximityQuerySlotRep rep direction pivot R.1.lowLine inputPoint)
  rw [Nat.card_sum]
  have hphysical : 0 < Nat.card (bundledPhysicalGeneralQuerySlot F h) := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  omega

/-- The count `M = bundledPhysicalGeneralFullQueryCountRep rep F h` is positive. -/
theorem bundledPhysicalGeneralFullQueryCountRep_pos (rep : ℕ)
    (F : Type*) [Fintype F] [Nonempty F] (h : ℕ) :
    0 < bundledPhysicalGeneralFullQueryCountRep rep F h := by
  have hF : 0 < Fintype.card F := Fintype.card_pos
  dsimp [bundledPhysicalGeneralFullQueryCountRep]
  omega

/-! ### 2. The two query-to-slot maps -/

/-- The slot read by query `q` of the factorial-arity verifier.

This is the slot map used inside `bundledPhysicalGeneralFullRepeatedViewRep` and
`bundledPhysicalGeneralFullRepeatedPositionRep`, given a name so that it can be compared with
`bundledPhysicalGeneralFullBalancedSlotRep`. -/
noncomputable def bundledPhysicalGeneralFullFactorialSlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h))) :
    bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R :=
  (bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj).symm
    ((finProdFinEquiv.symm (Fin.cast
      (bundledPhysicalGeneralFullQuerySlot_repeat_specRep rep direction pivot inputPoint R
        hinj).symm q)).1)

/-- The slot read by query `q` of the balanced verifier.  Each of the `N` slots is read
`t = ⌊M·L/N⌋ ≥ L` times, and the `s = M·L % N < N` leftover reads all go to the slot `e.symm 0`
(`e` the enumeration of the slots); in particular every read is of a real slot. -/
noncomputable def bundledPhysicalGeneralFullBalancedSlotRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) L)) :
    bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R :=
  (bundledPhysicalGeneralFullQuerySlot_equivFinRep rep direction pivot inputPoint R hinj).symm
    (balancedQueryCountSlot (bundledPhysicalGeneralFullQueryCountRep rep F h) L
      (bundledPhysicalGeneralFullQuerySlot_card_posRep rep direction pivot inputPoint R hinj) q)

/-- The balanced analogue of `bundledPhysicalGeneralFullRepeatedViewRep`: the answer to query `q`
of the balanced verifier, read off a local view of the slots. -/
noncomputable def bundledPhysicalGeneralFullBalancedViewRep (rep L : ℕ)
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (view : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R → A)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) L)) : A :=
  view (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj q)

/-- The balanced analogue of `bundledPhysicalGeneralFullRepeatedPositionRep`: the proof position
read by query `q` of the balanced verifier. -/
noncomputable def bundledPhysicalGeneralFullBalancedPositionRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (hinj : Function.Injective inputPoint)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) L)) :
    Fin (K + bundledProofLength F (n + 1)) :=
  bundledPhysicalGeneralFullQueryPositionRep rep direction pivot nodes inputPoint R
    (bundledPhysicalGeneralFullBalancedSlotRep rep L direction pivot inputPoint R hinj q)

/-! ### 3. The balanced verifier -/

/-- The balanced analogue of `bundledPhysicalGeneralFullQueryVerifierRep`: the same local predicate
`bundledPhysicalGeneralFullAcceptsRep` at the polynomial query count `M * L`.  A view is accepted
when it is the balanced spread of an accepted local view of the slots. -/
noncomputable def bundledPhysicalGeneralFullBalancedQueryVerifierRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :
    QueryPCPVerifier Unit (K + bundledProofLength F (n + 1)) bundleBits
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountRep rep F h) L)
      (GeneralTestRandom F Y l n h pivot) where
  query := fun _ R q =>
    bundledPhysicalGeneralFullBalancedPositionRep rep L direction pivot nodes inputPoint R hinj q
  acceptLocal := fun _ R view =>
    ∃ localView : bundledPhysicalGeneralFullQuerySlotRep rep direction pivot inputPoint R →
        Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsRep rep basis hh4 hl inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ q, view q = bundledPhysicalGeneralFullBalancedViewRep rep L direction pivot inputPoint R
        hinj localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)

/-- The balanced analogue of `bundledPhysicalGeneralSymbolQueryVerifierRep`: the `symbolQueryLift`
of the balanced verifier, to which the bit-level error-correcting-code construction is applied. -/
noncomputable def bundledPhysicalGeneralBalancedSymbolQueryVerifierRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective inputPoint)
    (hcard : Fintype.card (bundledProofAlphabet F l (n + 1)) ≤ 2 ^ bundleBits)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (shiftHeight : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F) :=
  symbolQueryLift
    (bundledPhysicalGeneralFullBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl inputPoint hinj hcard hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint) hbits

end

end
end PCP.BGHSV04
