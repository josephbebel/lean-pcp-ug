import PCP.BGHSV04.Bundle.Physical.ValidDistance
import PCP.BGHSV04.Verifier.ProximityView
import PCP.BGHSV04.Verifier.LocalAcceptingCode
import PCP.BGHSV04.Verifier.ArityReindex

/-!
# The bundled physical full query carrier

The physical §8.2 proof table and the Proximity line must share one bundled proof alphabet.  This
file defines the full local carrier of the bundled verifier, which joins the physical algebraic
queries with the Proximity Test: physical algebraic queries and Proximity line points both address
the `bundledProofLength F 1` ambient positions of the proof, while the Proximity input subtype
addresses the input prefix.  The flat `proximityQueryPosition` is not used here because it
addresses the flattened component-indexed proof oracle.  Each local view is repeated so that every
random string makes `factorialQueryCount (bundledPhysicalShortQueryCount F h)` queries; the file
shows that the canonical proof is accepted and that the distance of a local view to the full
accepting code dominates the distance of its algebraic part.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- Physical algebraic queries together with the line and input queries of Proximity. -/
abbrev bundledPhysicalShortQuerySlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) : Type :=
  bundledPhysicalAlgebraicQuerySlot F h ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint

/-- An upper bound on the size of the full local carrier: the physical algebraic queries plus `|F|`
Proximity line points and at most `|F|` Proximity input positions
(`bundledPhysicalShortQuerySlot_card_le`). -/
abbrev bundledPhysicalShortQueryCount (F : Type*) [Fintype F] (h : ℕ) : ℕ :=
  Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + 2 * Fintype.card F

/-- The fixed proof position used by one local bundled physical query. -/
def bundledPhysicalShortQueryPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) :
    Fin (K + bundledProofLength F 1) :=
  match q with
  | Sum.inl q =>
      Fin.natAdd K
        (bundledPhysicalAlgebraicQueryPosition direction pivot nodes r q)
  | Sum.inr q =>
      match q with
      | Sum.inl t =>
          Fin.natAdd K
            (bundledProofPosition (canonicalLinePoint direction pivot r.lowLine t))
      | Sum.inr i =>
          Fin.castAdd (bundledProofLength F 1) i.1

theorem bundledPhysicalShortQueryPosition_line
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) (t : F) :
    bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r
        (Sum.inr (Sum.inl t)) =
      Fin.natAdd K
        (bundledProofPosition (canonicalLinePoint direction pivot r.lowLine t)) := by
  rfl

theorem bundledPhysicalShortQuerySlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) ≤
      bundledPhysicalShortQueryCount F h := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  have hinput :
      Nat.card (proximityInputSlot direction pivot r.lowLine assignmentPoint) ≤ Nat.card F :=
    proximityInputSlot_card_le hinj
  change Nat.card
      (bundledPhysicalAlgebraicQuerySlot F h ⊕
        (F ⊕ proximityInputSlot direction pivot r.lowLine assignmentPoint)) ≤ _
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card] at hinput ⊢
  dsimp [bundledPhysicalShortQueryCount]
  simp only [Fintype.card_sum] at ⊢
  omega

theorem bundledPhysicalShortQuerySlot_repeat_spec
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) *
        factorialQueryRepeat
          (bundledPhysicalShortQueryCount F h)
          (Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)) =
      factorialQueryCount (bundledPhysicalShortQueryCount F h) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  apply factorialQueryRepeat_spec
  · change 0 < Nat.card
      (bundledPhysicalAlgebraicQuerySlot F h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint)
    rw [Nat.card_sum]
    simp only [Nat.card_eq_fintype_card]
    have hphys : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
      change 0 < Fintype.card
        (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
      simp only [Fintype.card_sum]
      have hF : 0 < Fintype.card F := Fintype.card_pos
      omega
    omega
  · exact bundledPhysicalShortQuerySlot_card_le direction pivot assignmentPoint r hinj

/-- A numbering of the full local carrier by `Fin` of its cardinality (it is finite because
`assignmentPoint` is injective). -/
noncomputable def bundledPhysicalShortQuerySlot_equivFin
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    bundledPhysicalShortQuerySlot direction pivot assignmentPoint r ≃
      Fin (Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  let : Finite (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) := by
    dsimp [bundledPhysicalShortQuerySlot]
    infer_instance
  let : Fintype (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) :=
    Fintype.ofFinite _
  let e₀ : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r ≃
      Fin (Fintype.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)) :=
    Fintype.equivFin _
  exact e₀.trans
    ((Fin.castOrderIso (Nat.card_eq_fintype_card (α :=
      bundledPhysicalShortQuerySlot direction pivot assignmentPoint r))).symm.toEquiv)

/-- The repeated local view: query `q` of the `factorialQueryCount` uniform queries reads the local
query numbered by the first factor of `q` under `Fin (N * t) ≃ Fin N × Fin t`, so each local query
appears `t` times. -/
noncomputable def bundledPhysicalShortRepeatedView
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h t : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (hRepeat : Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) * t =
      factorialQueryCount (bundledPhysicalShortQueryCount F h))
    (view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r → A)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F h))) : A :=
  view ((bundledPhysicalShortQuerySlot_equivFin direction pivot assignmentPoint r hinj).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The proof position read by each of the `factorialQueryCount` repeated queries, under the same
numbering as `bundledPhysicalShortRepeatedView`. -/
def bundledPhysicalShortRepeatedPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h t : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (hRepeat : Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) * t =
      factorialQueryCount (bundledPhysicalShortQueryCount F h))
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F h))) :
    Fin (K + bundledProofLength F 1) :=
  bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r
    ((bundledPhysicalShortQuerySlot_equivFin direction pivot assignmentPoint r hinj).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The Proximity predicate on bundled symbols: some polynomial `p` of degree at most `degreeBound`
is such that every line symbol decodes (`fieldSymbolDecode`) to a bundle whose assignment
coordinate at component `0` equals `p(t)`, and every input position lying on the line carries the
binary encoding of the bit given by basis coordinate `2` of `p` at that point. -/
def bundledPhysicalProximityAccepts
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlot direction pivot line assignmentPoint →
      Fin (2 ^ bundleBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        ∃ bundle : bundledProofAlphabet F l 1,
          fieldSymbolDecode (view (Sum.inl t)) = some bundle ∧
            bundle (assignmentSlot ⟨0, hl⟩) = p.eval t) ∧
      (∀ (i : proximityInputSlot direction pivot line assignmentPoint) (t : F),
        assignmentPoint i.1 = canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr i) = binarySymbolEncode hbits b)

theorem bundledPhysicalProximityAccepts_nonempty
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits) :
    ∃ view : proximityQuerySlot direction pivot line assignmentPoint →
        Fin (2 ^ bundleBits),
      bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbits degreeBound
        direction pivot line view ∧
      ∀ i : proximityInputSlot direction pivot line assignmentPoint,
        view (Sum.inr i) = binarySymbolEncode hbits 0 := by
  let view : proximityQuerySlot direction pivot line assignmentPoint →
      Fin (2 ^ bundleBits) := fun q =>
    match q with
    | Sum.inl _ => fieldSymbolEncode hcard (fun _ => (0 : F))
    | Sum.inr _ => binarySymbolEncode hbits 0
  refine ⟨view, ?_, ?_⟩
  · refine ⟨0, by simp, ?_, ?_⟩
    · intro t
      refine ⟨fun _ => (0 : F), ?_, ?_⟩
      · exact fieldSymbolDecode_encode hcard _
      · simp
    · intro i t _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [view, binarySymbolEncode]
  · intro i
    simp [view, binarySymbolEncode]

/-- The full local predicate on the bundled carrier: the physical algebraic part satisfies
`bundledPhysicalAlgebraicBinaryAccepts` and the Proximity part satisfies
`bundledPhysicalProximityAccepts` on the Low-Degree line `r.lowLine`. -/
def bundledPhysicalShortAccepts
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K l h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits)) : Prop :=
  bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) ∧
  bundledPhysicalProximityAccepts basis hh4 hl assignmentPoint hbits degreeBound
      direction pivot r.lowLine (fun q => view (Sum.inr q))

/-- The full bundled verifier with uniform query count: on random string `r` it reads the physical
algebraic and Proximity queries, each repeated `factorialQueryRepeat` times, and accepts when the
repeated view comes from a local view satisfying `bundledPhysicalShortAccepts`.  A valid proof is
an arbitrary input prefix followed by `bundledPhysicalBinaryProof`.  The weighting of input against
proof positions is applied separately. -/
noncomputable def bundledPhysicalShortQueryVerifier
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
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    PCP.QueryPCPVerifier Unit
      (K + bundledProofLength F 1) bundleBits
      (factorialQueryCount (bundledPhysicalShortQueryCount F h))
      (AlgebraicTestRandom F Y l 0 h pivot) where
  query := fun _ r q =>
    bundledPhysicalShortRepeatedPosition direction pivot nodes assignmentPoint r hinj
      (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj) q
  acceptLocal := fun _ r view =>
    ∃ localView : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits),
      bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortRepeatedView direction pivot assignmentPoint r hinj
          (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj)
          localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard 1 assignment constraint)

/-- The canonical local binary view of the shared bundled proof and input prefix. -/
def bundledPhysicalShortCanonicalView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h bundleBits : ℕ}
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits) := fun s =>
  match s with
  | Sum.inl s =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle 1 assignment constraint
          (bundledPhysicalAlgebraicPoint direction pivot nodes r s))
  | Sum.inr (Sum.inl t) =>
      fieldSymbolEncode hcard
        (bundledPhysicalFieldOracle 1 assignment constraint
          (canonicalLinePoint direction pivot r.lowLine t))
  | Sum.inr (Sum.inr i) => input i.1

theorem bundledPhysicalShortQueryVerifier_validProof_canonical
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
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits)) :
    (bundledPhysicalShortQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).validProof
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) := by
  exact ⟨input, rfl⟩

theorem bundledPhysicalShortQueryVerifier_localView_canonical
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
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F h))) :
    (bundledPhysicalShortQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).localView
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r q =
      bundledPhysicalShortRepeatedView direction pivot assignmentPoint r hinj
        (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj)
        (bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
          constraint assignmentPoint input r) q := by
  classical
  unfold PCP.QueryPCPVerifier.localView
  unfold bundledPhysicalShortRepeatedView
  simp only [bundledPhysicalShortQueryVerifier, bundledPhysicalShortRepeatedPosition,
    bundledPhysicalShortQueryPosition]
  let s := (bundledPhysicalShortQuerySlot_equivFin direction pivot assignmentPoint r hinj).symm
    ((finProdFinEquiv.symm
      (Fin.cast (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj).symm q)).1)
  change (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint))
      (bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r s) =
    bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
      constraint assignmentPoint input r s
  cases s with
  | inl s =>
      simp [bundledPhysicalShortCanonicalView, bundledPhysicalShortQueryPosition,
        bundledPhysicalAlgebraicQueryPosition,
        bundledPhysicalBinaryProof, bundledProofPosition, Fin.append_right]
  | inr s =>
      cases s with
      | inl t =>
          simp [bundledPhysicalShortCanonicalView, bundledPhysicalShortQueryPosition,
            bundledPhysicalBinaryProof,
            bundledProofPosition, Fin.append_right]
      | inr i =>
          simp [bundledPhysicalShortCanonicalView, bundledPhysicalShortQueryPosition,
            Fin.append_left]

theorem bundledPhysicalShortQueryVerifier_accepts_canonical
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
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hlocal : bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
      (bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
        constraint assignmentPoint input r)) :
    (bundledPhysicalShortQueryVerifier
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment constraint).accepts
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r := by
  refine ⟨bundledPhysicalShortCanonicalView hcard nodes direction pivot assignment
    constraint assignmentPoint input r, hlocal, ?_⟩
  intro q
  exact bundledPhysicalShortQueryVerifier_localView_canonical basis hh4 hl assignmentPoint hinj
    hcard hbits nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
    constraint input r q

theorem bundledPhysicalShortRepeatedAccepts_distanceToAccept_eq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ bundleBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (proof : Fin (K + bundledProofLength F 1) → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [hfin : Fintype (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)]
    [hdec : DecidableEq (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)]
    (haccepted : ∃ localView : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits),
      bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r localView) :
    PCP.RobustLTC.distanceToCode
        {view : Fin (factorialQueryCount
          (bundledPhysicalShortQueryCount F h)) → Fin (2 ^ bundleBits) |
      ∃ localView : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits),
        bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
          constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortRepeatedView direction pivot assignmentPoint r hinj
          (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj)
          localView q}
        (fun q => proof (bundledPhysicalShortRepeatedPosition direction pivot nodes assignmentPoint r hinj
          (bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj) q)) =
      PCP.RobustLTC.distanceToCode
        {view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits) |
      bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}
        (fun q => proof (bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r q)) := by
  classical
  let S := bundledPhysicalShortQuerySlot direction pivot assignmentPoint r
  let N := Nat.card S
  let M := bundledPhysicalShortQueryCount F h
  let t := factorialQueryRepeat M N
  let Q := factorialQueryCount M
  let e : S ≃ Fin N :=
    bundledPhysicalShortQuerySlot_equivFin direction pivot assignmentPoint r hinj
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let C : Set (S → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}
  let baseView : S → Fin (2 ^ bundleBits) :=
    fun q => proof (bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r q)
  let Cfin : Set (Fin N → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => view (e q))}
  have hC : C.Nonempty := by
    rcases haccepted with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hCfin : Cfin.Nonempty := by
    rcases hC with ⟨view, hview⟩
    change bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view at hview
    refine ⟨PCP.RobustLTC.MProduct.reindexWord e view, ?_⟩
    simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hview
  have hpre :
      {view : S → Fin (2 ^ bundleBits) |
        PCP.RobustLTC.MProduct.reindexWord e view ∈ Cfin} = C := by
    have heq (view : S → Fin (2 ^ bundleBits)) :
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) = view := by
      funext q
      simp [PCP.RobustLTC.MProduct.reindexWord]
    ext view
    constructor
    · intro hv
      change bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) at hv
      rw [heq] at hv
      exact hv
    · intro hv
      change bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view at hv
      change bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q))
      rw [heq]
      exact hv
  have hbase :
      PCP.RobustLTC.distanceToCode C baseView =
        PCP.RobustLTC.distanceToCode Cfin
          (PCP.RobustLTC.MProduct.reindexWord e baseView) := by
    have h := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq e Cfin hCfin baseView
    rw [hpre] at h
    exact h
  have hN : 0 < N := by
    change 0 < Nat.card
      (bundledPhysicalAlgebraicQuerySlot F h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint)
    rw [Nat.card_sum]
    simp only [Nat.card_eq_fintype_card]
    have hphys : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
      change 0 < Fintype.card
        (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
      simp only [Fintype.card_sum]
      have hF : 0 < Fintype.card F := Fintype.card_pos
      omega
    omega
  have hspec : N * t = Q := by
    exact bundledPhysicalShortQuerySlot_repeat_spec direction pivot assignmentPoint r hinj
  have hQ : 0 < Q := by
    dsimp [Q, factorialQueryCount]
    exact Nat.factorial_pos _
  have ht : 0 < t := by
    have hprod : 0 < N * t := by
      rw [hspec]
      exact hQ
    exact Nat.pos_of_mul_pos_left hprod
  let repeatedCode : Set (Fin Q → Fin (2 ^ bundleBits)) :=
    {view | ∃ c ∈ Cfin, view = fun q => repeatQueryWord (t := t) c
      (Fin.cast hspec.symm q)}
  have hcode :
      {view : Fin Q → Fin (2 ^ bundleBits) |
          ∃ localView : S → Fin (2 ^ bundleBits),
            bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r
              localView ∧
            ∀ q, view q = bundledPhysicalShortRepeatedView direction pivot assignmentPoint r hinj
              hspec localView q} = repeatedCode := by
    ext view
    constructor
    · rintro ⟨localView, hlocal, hview⟩
      refine ⟨PCP.RobustLTC.MProduct.reindexWord e localView, ?_, ?_⟩
      · simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hlocal
      · funext q
        rw [hview]
        simp [bundledPhysicalShortRepeatedView, repeatQueryWord,
          PCP.RobustLTC.MProduct.reindexWord, e]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(fun q => c (e q)), ?_, ?_⟩
      · exact hc
      · intro q
        simp [bundledPhysicalShortRepeatedView, repeatQueryWord, e]
  have hview :
      (fun q => proof (bundledPhysicalShortRepeatedPosition direction pivot nodes assignmentPoint r hinj hspec q)) =
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) := by
    funext q
    simp [bundledPhysicalShortRepeatedPosition, repeatQueryWord, baseView,
      PCP.RobustLTC.MProduct.reindexWord, e]
  rw [hcode, hview]
  calc
    PCP.RobustLTC.distanceToCode repeatedCode
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) =
        PCP.RobustLTC.distanceToCode Cfin
          (PCP.RobustLTC.MProduct.reindexWord e baseView) := by
      exact repeatedQueryCode_cast_distanceToCode hN ht hspec Cfin
        (PCP.RobustLTC.MProduct.reindexWord e baseView)
    _ = PCP.RobustLTC.distanceToCode C baseView := hbase.symm

/-- Restricting to the physical algebraic queries loses no more than the carrier sizes: `|Q|` times
the distance of the algebraic part of `w` to `bundledPhysicalAlgebraicBinaryAcceptingCode` is at
most the full carrier size times the distance of `w` to the full accepting code. -/
theorem bundledPhysicalShort_distanceToCode_ge_physical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f K l h bundleBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ bundleBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    [hP : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    [hAdec : DecidableEq (bundledPhysicalAlgebraicQuerySlot F h)]
    [hPdec : DecidableEq (proximityQuerySlot direction pivot r.lowLine assignmentPoint)]
    (w : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits))
    (hC : ({view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits) |
      bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        PCP.RobustLTC.distanceToCode
          (bundledPhysicalAlgebraicBinaryAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => w (Sum.inl q)) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h ⊕
        proximityQuerySlot direction pivot r.lowLine assignmentPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
            Fin (2 ^ bundleBits) |
            bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view}
          w := by
  classical
  let : Nonempty (bundledPhysicalAlgebraicQuerySlot F h) := by
    change Nonempty (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
    exact ⟨Sum.inl 0⟩
  have hsum := distanceToCode_sum_ge_left
    (C := {view : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits) |
      bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r view})
    (CA := bundledPhysicalAlgebraicBinaryAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (w := w)
    (hproj := by
      intro c hc
      change bundledPhysicalShortAccepts basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r c at hc
      exact hc.1)
    (hC := hC)
  exact hsum

end

end
end PCP.BGHSV04
