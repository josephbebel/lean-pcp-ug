import PCP.BGHSV04.Verifier.BinaryPredicate
import PCP.BGHSV04.Verifier.CommonView
import PCP.BGHSV04.Verifier.ProximityView
import PCP.BGHSV04.Verifier.ArityReindex
import PCP.RobustLTC.MProduct

/-!
# The five-test local query set and its fixed-arity repetition

The four algebraic tests read the common query slots `algebraicQuerySlot`, while the Proximity
test reads every point of the sampled line and exactly the input coordinates in `I ∩ L`. This file
defines the disjoint union `shortQuerySlot` of these slots, bounds its size, and repeats each slot
equally often (`PCP.BGHSV04.Verifier.ArityReindex`) to reach the fixed query count
`factorialQueryCount`. The resulting query verifier is `shortQueryTestVerifier`; the main
results are the readback identities for the canonical proof and
`shortQueryTestVerifier_distanceToAccept_eq`, which says that the repetition does not change local
distances to acceptance.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The local query slots of one run of the verifier: the slots of the four algebraic tests, plus
the Proximity test's slots on `line` (its line points and the input coordinates on it). -/
def shortQuerySlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) : Type :=
  algebraicQuerySlot F l n h ⊕
    proximityQuerySlot direction pivot line assignmentPoint

/-- For injective `assignmentPoint`, there are at most `|algebraicQuerySlot| + 2 |F|` local query
slots. -/
theorem shortQuerySlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n h : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (shortQuerySlot (F := F) (Y := Y) (K := K) (l := l) (n := n) (h := h)
      direction pivot line assignmentPoint) ≤
      Fintype.card (algebraicQuerySlot F l n h) + 2 * Fintype.card F := by
  classical
  have hinput :
      Nat.card (proximityInputSlot (F := F) (Y := Y)
        direction pivot line assignmentPoint) ≤ Nat.card F :=
    proximityInputSlot_card_le hinj
  let : Finite (proximityInputSlot (F := F) (Y := Y)
      direction pivot line assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := line) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  have hcard :
      Nat.card (shortQuerySlot (F := F) (Y := Y) (K := K) (l := l) (n := n) (h := h)
        direction pivot line assignmentPoint) =
        Nat.card (algebraicQuerySlot F l n h) +
          (Nat.card F + Nat.card
            (proximityInputSlot (F := F) (Y := Y) direction pivot line assignmentPoint)) := by
    change Nat.card (algebraicQuerySlot F l n h ⊕
      (F ⊕ proximityInputSlot (F := F) (Y := Y) direction pivot line assignmentPoint)) =
      Nat.card (algebraicQuerySlot F l n h) +
        (Nat.card F +
          Nat.card (proximityInputSlot (F := F) (Y := Y) direction pivot line assignmentPoint))
    simp only [Nat.card_sum]
  calc
    Nat.card (shortQuerySlot (F := F) (Y := Y) (K := K) (l := l) (n := n) (h := h)
        direction pivot line assignmentPoint) =
        Nat.card (algebraicQuerySlot F l n h) +
          (Nat.card F +
            Nat.card (proximityInputSlot (F := F) (Y := Y)
              direction pivot line assignmentPoint)) := hcard
    _ ≤ Fintype.card (algebraicQuerySlot F l n h) + 2 * Fintype.card F := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hinput' :
          Nat.card (proximityInputSlot (F := F) (Y := Y)
            direction pivot line assignmentPoint) ≤ Fintype.card F := by
        simpa only [Nat.card_eq_fintype_card] using hinput
      omega

/-- `shortQuerySlot` for the line `r.lowLine` chosen by the random string `r`. -/
abbrev shortQuerySlotOfRandom
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) : Type :=
  shortQuerySlot (F := F) (Y := Y) (K := K) (l := l) (n := n) (h := H)
    direction pivot r.lowLine
    assignmentPoint

theorem shortQuerySlotOfRandom_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) ≤
      Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F := by
  exact shortQuerySlot_card_le hinj

theorem shortQuerySlotOfRandom_card_pos
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    0 < Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) := by
  classical
  let : Finite (proximityInputSlot (F := F) (Y := Y) direction pivot r.lowLine
      assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine)
        (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  have halg : 0 < Fintype.card (algebraicQuerySlot F l n H) := by
    rw [algebraicQuerySlot_card]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    omega
  have halg' : 0 < Nat.card (algebraicQuerySlot F l n H) := by
    simpa only [Nat.card_eq_fintype_card] using halg
  change 0 < Nat.card (algebraicQuerySlot F l n H ⊕
    proximityQuerySlot direction pivot r.lowLine assignmentPoint)
  rw [Nat.card_sum]
  omega

/-- The number of local slots times its repetition factor is the fixed query count
`factorialQueryCount (|algebraicQuerySlot| + 2 |F|)`. -/
theorem shortQuerySlotOfRandom_repeat_spec
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) *
        factorialQueryRepeat
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F)
          (Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r)) =
      factorialQueryCount
        (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F) := by
  apply factorialQueryRepeat_spec
  · exact shortQuerySlotOfRandom_card_pos assignmentPoint hinj direction pivot r
  · exact shortQuerySlotOfRandom_card_le assignmentPoint hinj direction pivot r

/-- An enumeration of the local query slots of the random string `r` by
`Fin (Nat.card ...)`. -/
noncomputable def shortQuerySlotOfRandom_equivFin
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    shortQuerySlotOfRandom assignmentPoint direction pivot r ≃
      Fin (Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r)) := by
  classical
  letI : Finite (proximityInputSlot (F := F) (Y := Y) direction pivot r.lowLine
      assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine)
        (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  letI : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  letI : Finite (shortQuerySlotOfRandom assignmentPoint direction pivot r) := by
    dsimp [shortQuerySlotOfRandom, shortQuerySlot]
    infer_instance
  letI : Fintype (shortQuerySlotOfRandom assignmentPoint direction pivot r) :=
    Fintype.ofFinite _
  let e₀ : shortQuerySlotOfRandom assignmentPoint direction pivot r ≃
      Fin (Fintype.card (shortQuerySlotOfRandom assignmentPoint direction pivot r)) :=
    Fintype.equivFin _
  exact e₀.trans
    ((Fin.castOrderIso (Nat.card_eq_fintype_card (α :=
      shortQuerySlotOfRandom assignmentPoint direction pivot r))).symm.toEquiv)

@[instance_reducible] noncomputable def shortQuerySlotOfRandomFintype
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    Fintype (shortQuerySlotOfRandom assignmentPoint direction pivot r) :=
  Fintype.ofEquiv _
    (shortQuerySlotOfRandom_equivFin assignmentPoint hinj direction pivot r).symm

noncomputable instance shortQuerySlotOfRandomDecidableEq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    DecidableEq (shortQuerySlotOfRandom assignmentPoint direction pivot r) :=
  Classical.decEq _

/-- The view on the fixed query count `factorialQueryCount (...)` obtained by repeating each local
slot of `view` `t` times. -/
noncomputable def shortQueryRepeatedView
    {F : Type} {Y : Type*} {A : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n t : ℕ}
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hRepeat :
      Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) * t =
        factorialQueryCount
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))
    (view : shortQuerySlotOfRandom assignmentPoint direction pivot r → A)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))) : A :=
  view ((shortQuerySlotOfRandom_equivFin assignmentPoint hinj direction pivot r).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The proof position read by a local query slot: algebraic slots read the proof oracle after the
`K` input coordinates, and Proximity slots read either a line point of the first assignment
oracle or an input coordinate. -/
def shortQueryPositionOfRandom
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n : ℕ}
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : shortQuerySlotOfRandom assignmentPoint direction pivot r) :
    Fin (K + proofOracleLength F l (n + 1)) :=
  match q with
  | Sum.inl q =>
      Fin.natAdd K
        (algebraicTestQueryPosition direction pivot nodes nextLayer gamma₀ gamma₁ r q)
  | Sum.inr q =>
      proximityQueryPosition hl direction pivot r.lowLine
        assignmentPoint q

/-- The proof position read by each of the `factorialQueryCount (...)` repeated queries. -/
def shortQueryRepeatedPositionOfRandom
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n t : ℕ}
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hRepeat :
      Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) * t =
        factorialQueryCount
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))) :
    Fin (K + proofOracleLength F l (n + 1)) :=
  shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁ r
    ((shortQuerySlotOfRandom_equivFin assignmentPoint hinj direction pivot r).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

theorem shortQueryRepeatedLocalView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n t answerBits : ℕ}
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hRepeat :
      Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) * t =
        factorialQueryCount
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))
    (proof : Fin (K + proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))) :
    proof (shortQueryRepeatedPositionOfRandom hl assignmentPoint hinj direction pivot nodes nextLayer
      gamma₀ gamma₁ r hRepeat q) =
      shortQueryRepeatedView assignmentPoint hinj direction pivot r hRepeat
        (fun s => proof (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r s)) q := by
  rfl

/-- The local acceptance predicate of one run: the algebraic slots satisfy
`algebraicTestBinaryAccepts` and the Proximity slots satisfy `structuredProximityAccepts`. -/
def shortQueryAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    (view : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits)) : Prop :=
  algebraicTestBinaryAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) ∧
    structuredProximityAccepts basis hh4 assignmentPoint hbits degreeBound
      direction pivot r.lowLine
      (fun q => view (Sum.inr q))

/-- Acceptance of a repeated view: it is the repetition of a local view accepted by
`shortQueryAccepts`. -/
def shortQueryRepeatedAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n t answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin H → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n H pivot)
    (hRepeat :
      Nat.card (shortQuerySlotOfRandom assignmentPoint direction pivot r) * t =
        factorialQueryCount
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))
    (view : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F)) →
      Fin (2 ^ answerBits)) : Prop :=
  ∃ localView : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
      nodes
      direction pivot edgeRule₀ edgeRule₁ r localView ∧
      ∀ q, view q = shortQueryRepeatedView assignmentPoint hinj direction pivot r hRepeat localView q

/-- The query verifier on the input followed by the proof oracle: for random string `r` it queries
the repeated positions `shortQueryRepeatedPositionOfRandom` and accepts by
`shortQueryRepeatedAccepts`. -/
def shortQueryTestVerifier
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (hl : 0 < l)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F) :
    PCP.QueryPCPVerifier Unit (K + proofOracleLength F l (n + 1)) answerBits
      (factorialQueryCount (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))
      (AlgebraicTestRandom F Y l n H pivot) where
  query := fun _ r q =>
    shortQueryRepeatedPositionOfRandom hl assignmentPoint hinj direction pivot nodes nextLayer gamma₀ gamma₁ r
      (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) q
  acceptLocal := fun _ r view =>
    shortQueryRepeatedAccepts basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
      nodes direction pivot edgeRule₀ edgeRule₁ r
      (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) view
  validProof := fun _ _ => True

theorem shortQueryTestVerifier_localView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (hl : 0 < l)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (proof : Fin (K + proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : Fin (factorialQueryCount
      (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F))) :
    (shortQueryTestVerifier hl basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
      direction pivot nodes nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁).localView () proof r q =
      shortQueryRepeatedView assignmentPoint hinj direction pivot r
        (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r)
    (fun s => proof (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r s)) q := by
  rfl

theorem shortQueryTestVerifier_accepts_iff
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (hl : 0 < l)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)

    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (proof : Fin (K + proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (r : AlgebraicTestRandom F Y l n H pivot) :
    (shortQueryTestVerifier hl basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
      direction pivot nodes nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁).accepts () proof r ↔
      shortQueryRepeatedAccepts basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r
        (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r)
        (fun q => proof (shortQueryRepeatedPositionOfRandom hl assignmentPoint hinj direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) q)) := by
  rfl

theorem shortQueryCanonicalReadback_algebraic
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → (Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : algebraicQuerySlot F l n H) :
    combineProof input (bundledBinaryProof hcard assignment constraint)
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁ r
          (Sum.inl q)) =
      fieldSymbolEncode hcard
        (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r q) := by
  simpa [shortQueryPositionOfRandom, combineProof] using
    (bundledBinaryProof_algebraicTestQuery hcard assignment constraint direction pivot nodes
      nextLayer gamma₀ gamma₁ r q)

theorem shortQueryCanonicalReadback_algebraic_of_unbundled
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → (Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (proof : Fin (proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (proofOraclePosition x s))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : algebraicQuerySlot F l n H) :
    fieldSymbolDecode (F := F)
        (combineProof input proof
          (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inl q))) =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  have hcanonical := binaryProof_eq_bundledBinaryProof_of_encode
    hcard proof assignment constraint hencode
  rw [hcanonical]
  rw [shortQueryCanonicalReadback_algebraic]
  exact fieldSymbolDecode_encode hcard _

theorem shortQueryCanonicalReadback_proximity
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → (Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : proximityQuerySlot direction pivot r.lowLine assignmentPoint) :
    combineProof input (bundledBinaryProof hcard assignment constraint)
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer gamma₀ gamma₁ r
          (Sum.inr q)) =
      match q with
      | Sum.inl t =>
          fieldSymbolEncode hcard (bundledFieldOracle assignment constraint
            (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hl⟩))
      | Sum.inr i => input i.1 := by
  cases q with
  | inl t =>
      simpa [shortQueryPositionOfRandom, proximityQueryPosition, combineProof,
        bundledBinaryOracle] using
        (bundledBinaryProof_at hcard assignment constraint
          (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hl⟩))
  | inr i =>
      simp [shortQueryPositionOfRandom, proximityQueryPosition, combineProof]

theorem shortQueryCanonicalReadback_proximity_of_unbundled
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {H K l n answerBits : ℕ}
    (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → (Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (proof : Fin (proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (hencode : ∀ x s,
      fieldSymbolEncode hcard (bundledFieldOracle assignment constraint x s) =
        proof (proofOraclePosition x s))
    (r : AlgebraicTestRandom F Y l n H pivot)
    (q : proximityQuerySlot direction pivot r.lowLine assignmentPoint) :
    combineProof input proof
        (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
          gamma₀ gamma₁ r (Sum.inr q)) =
      match q with
      | Sum.inl t =>
          fieldSymbolEncode hcard (bundledFieldOracle assignment constraint
            (canonicalLinePoint direction pivot r.lowLine t) (assignmentSlot ⟨0, hl⟩))
      | Sum.inr i => input i.1 := by
  have hcanonical := binaryProof_eq_bundledBinaryProof_of_encode
    hcard proof assignment constraint hencode
  rw [hcanonical]
  exact shortQueryCanonicalReadback_proximity hcard hl assignmentPoint direction pivot
    nodes nextLayer gamma₀ gamma₁ assignment constraint input r q

/-- At each random string, the distance of the repeated view to the repeated accepting set equals
the distance of the local view to the local accepting set `shortQueryAccepts`. -/
theorem shortQueryTestVerifier_distanceToAccept_eq
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {f H K l n answerBits : ℕ}
    (hl : 0 < l)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hinj : Function.Injective assignmentPoint)
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin H → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (proof : Fin (K + proofOracleLength F l (n + 1)) → Fin (2 ^ answerBits))
    (r : AlgebraicTestRandom F Y l n H pivot)
    [hfin : Fintype (shortQuerySlotOfRandom assignmentPoint direction pivot r)]
    (haccepted : ∃ localView : shortQuerySlotOfRandom assignmentPoint direction pivot r →
      Fin (2 ^ answerBits),
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r localView) :
    PCP.RobustLTC.distanceToCode
        {view : Fin (factorialQueryCount
          (Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F)) →
          Fin (2 ^ answerBits) |
      shortQueryRepeatedAccepts basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
            nodes direction pivot edgeRule₀ edgeRule₁ r
        (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) view}
        (fun q => proof (shortQueryRepeatedPositionOfRandom hl assignmentPoint hinj direction pivot nodes
          nextLayer gamma₀ gamma₁ r
          (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) q)) =
      PCP.RobustLTC.distanceToCode
        {view : shortQuerySlotOfRandom assignmentPoint direction pivot r → Fin (2 ^ answerBits) |
      shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r view}
    (fun q => proof (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
      gamma₀ gamma₁ r q)) := by
  classical
  let S := shortQuerySlotOfRandom assignmentPoint direction pivot r
  let N := Nat.card S
  let M := Fintype.card (algebraicQuerySlot F l n H) + 2 * Fintype.card F
  let t := factorialQueryRepeat M N
  let Q := factorialQueryCount M
  let e : S ≃ Fin N := shortQuerySlotOfRandom_equivFin assignmentPoint hinj direction pivot r
  let C : Set (S → Fin (2 ^ answerBits)) :=
    {view | shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
      nodes direction pivot edgeRule₀ edgeRule₁ r view}
  let baseView : S → Fin (2 ^ answerBits) :=
    fun q => proof (shortQueryPositionOfRandom hl assignmentPoint direction pivot nodes nextLayer
      gamma₀ gamma₁ r q)
  let Cfin : Set (Fin N → Fin (2 ^ answerBits)) :=
    {view | shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
      nodes direction pivot edgeRule₀ edgeRule₁ r (fun q => view (e q))}
  have hC : C.Nonempty := by
    rcases haccepted with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hCfin : Cfin.Nonempty := by
    rcases hC with ⟨view, hview⟩
    change shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
      nodes direction pivot edgeRule₀ edgeRule₁ r view at hview
    refine ⟨PCP.RobustLTC.MProduct.reindexWord e view, ?_⟩
    simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hview
  have hpre :
      {view : S → Fin (2 ^ answerBits) |
        PCP.RobustLTC.MProduct.reindexWord e view ∈ Cfin} = C := by
    have heq (view : S → Fin (2 ^ answerBits)) :
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) = view := by
      funext q
      simp [PCP.RobustLTC.MProduct.reindexWord]
    ext view
    constructor
    · intro hv
      change shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) at hv
      rw [heq] at hv
      exact hv
    · intro hv
      change shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r view at hv
      change shortQueryAccepts basis hh4 assignmentPoint hbits assignmentDegree constraintDegree degreeBound
        nodes direction pivot edgeRule₀ edgeRule₁ r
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
    exact shortQuerySlotOfRandom_card_pos assignmentPoint hinj direction pivot r
  have hspec : N * t = Q := by
    exact shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r
  have hQ : 0 < Q := by
    dsimp [Q, factorialQueryCount]
    exact Nat.factorial_pos _
  have ht : 0 < t := by
    have hprod : 0 < N * t := by
      rw [hspec]
      exact hQ
    exact Nat.pos_of_mul_pos_left hprod
  let repeatedCode : Set (Fin Q → Fin (2 ^ answerBits)) :=
    {view | ∃ c ∈ Cfin, view = fun q => repeatQueryWord (t := t) c
      (Fin.cast hspec.symm q)}
  have hcode :
      {view : Fin Q → Fin (2 ^ answerBits) |
          shortQueryRepeatedAccepts basis hh4 assignmentPoint hinj hbits assignmentDegree constraintDegree degreeBound
            nodes direction pivot edgeRule₀ edgeRule₁ r
            (shortQuerySlotOfRandom_repeat_spec assignmentPoint hinj direction pivot r) view} =
        repeatedCode := by
    ext view
    constructor
    · rintro ⟨localView, hlocal, hview⟩
      refine ⟨PCP.RobustLTC.MProduct.reindexWord e localView, ?_, ?_⟩
      · simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hlocal
      · funext q
        rw [hview]
        simp [shortQueryRepeatedView, repeatQueryWord,
          PCP.RobustLTC.MProduct.reindexWord, e]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(fun q => c (e q)), ?_, ?_⟩
      · exact hc
      · intro q
        simp [shortQueryRepeatedView, repeatQueryWord, e]
  have hview :
      (fun q => proof (shortQueryRepeatedPositionOfRandom hl assignmentPoint hinj direction pivot nodes
          nextLayer gamma₀ gamma₁ r hspec q)) =
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) := by
    funext q
    simp [shortQueryRepeatedPositionOfRandom, repeatQueryWord, baseView,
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

end

end
end PCP.BGHSV04
