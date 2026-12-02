import PCP.BGHSV04.General.Tiled.Completeness
import PCP.BGHSV04.Verifier.BalancedArity

/-!
# The fixed-width general-`m` verifier at the balanced (factorial-free) query count

The analogue of `PCP.BGHSV04.General.Balanced.Carrier` for the fixed-width slot type
`bundledPhysicalGeneralFullQuerySlotTiled w F h`, in which the `rep` repeated input queries are
replaced by `w` input positions, so that the slot type is the same on every canonical line.  The
two query-to-slot maps and the balanced verifier are the `Rep` ones with
`bundledPhysicalGeneralFullQuerySlotRep … R` replaced by
`bundledPhysicalGeneralFullQuerySlotTiled w F h`; the injectivity hypothesis `hinj` is not needed,
because the fixed-width slot type is a `Fintype` outright.
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC

noncomputable section

/-! ### 1. The positivity side condition of the balanced repetition -/

/-- The fixed-width slot count `(7|F| + h) + w` is positive. -/
theorem bundledPhysicalGeneralFullQueryCountTiled_pos (w : ℕ)
    (F : Type) [Field F] [Fintype F] (h : ℕ) :
    0 < bundledPhysicalGeneralFullQueryCountTiled w F h := by
  have := bundledPhysicalGeneralQueryCount_add_card_pos F h
  simp only [bundledPhysicalGeneralFullQueryCountTiled]
  omega

/-! ### 2. The two query-to-slot maps -/

/-- The slot read by query `q` of the factorial-arity fixed-width verifier. -/
noncomputable def bundledPhysicalGeneralFullFactorialSlotTiled (w : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : ℕ)
    (q : Fin (factorialQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h))) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h :=
  (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
    ((finProdFinEquiv.symm (Fin.cast
      (bundledPhysicalGeneralFullQuerySlotTiled_repeat_spec w F h).symm q)).1)

/-- The slot read by query `q` of the balanced fixed-width verifier: each slot is read
`⌊M·L/N⌋` times and the leftover reads go to one fixed slot. -/
noncomputable def bundledPhysicalGeneralFullBalancedSlotTiled (w L : ℕ)
    (F : Type) [Field F] [Fintype F] [DecidableEq F] (h : ℕ)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) :
    bundledPhysicalGeneralFullQuerySlotTiled w F h :=
  (bundledPhysicalGeneralFullQuerySlotTiled_equivFin w F h).symm
    (balancedQueryCountSlot (bundledPhysicalGeneralFullQueryCountTiled w F h) L
      (bundledPhysicalGeneralFullQuerySlotTiled_card_pos w F h) q)

/-- The balanced analogue of `bundledPhysicalGeneralFullRepeatedViewTiled`: the answer to query `q`
read off a local view of the slots. -/
noncomputable def bundledPhysicalGeneralFullBalancedViewTiled (w L : ℕ)
    {F : Type} {A : Type*} [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (view : bundledPhysicalGeneralFullQuerySlotTiled w F h → A)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) : A :=
  view (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q)

/-- The balanced analogue of `bundledPhysicalGeneralFullRepeatedPositionTiled`: the proof position
read by query `q`. -/
noncomputable def bundledPhysicalGeneralFullBalancedPositionTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ} (hK : 0 < K)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (inputPoint : Fin K → (Fin (n + 1) → F))
    (R : GeneralTestRandom F Y l n h pivot)
    (q : Fin (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)) :
    Fin (K + bundledProofLength F (n + 1)) :=
  bundledPhysicalGeneralFullQueryPositionTiled w hK direction pivot nodes inputPoint R
    (bundledPhysicalGeneralFullBalancedSlotTiled w L F h q)

/-! ### 3. The balanced verifier -/

/-- The balanced analogue of `bundledPhysicalGeneralFullQueryVerifierTiled`: the same local
predicate at the polynomial query count `((7|F| + h) + w) * L`. -/
noncomputable def bundledPhysicalGeneralFullBalancedQueryVerifierTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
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
      (balancedQueryCount (bundledPhysicalGeneralFullQueryCountTiled w F h) L)
      (GeneralTestRandom F Y l n h pivot) where
  query := fun _ R q =>
    bundledPhysicalGeneralFullBalancedPositionTiled w L hK direction pivot nodes inputPoint R q
  acceptLocal := fun _ R view =>
    ∃ localView : bundledPhysicalGeneralFullQuerySlotTiled w F h → Fin (2 ^ bundleBits),
      bundledPhysicalGeneralFullAcceptsTiled w basis hh4 hl hK inputPoint hbits shiftHeight
        assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag
        edgeNudge edgeRule₀ edgeRule₁ R localView ∧
      ∀ q, view q = bundledPhysicalGeneralFullBalancedViewTiled w L localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard shiftHeight assignment constraint)

/-- The balanced analogue of `bundledPhysicalGeneralSymbolQueryVerifierTiled`: the `symbolQueryLift`
of the balanced fixed-width verifier. -/
noncomputable def bundledPhysicalGeneralBalancedSymbolQueryVerifierTiled (w L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l n h bundleBits assignmentDegree constraintDegree degreeBound : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hl : 0 < l) (hK : 0 < K)
    (inputPoint : Fin K → (Fin (n + 1) → F))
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
    (bundledPhysicalGeneralFullBalancedQueryVerifierTiled w L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl hK inputPoint hcard hbits
      shiftHeight nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁
      assignment constraint) hbits

end

end
end PCP.BGHSV04
