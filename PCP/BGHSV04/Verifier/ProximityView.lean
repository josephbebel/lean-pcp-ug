import PCP.BGHSV04.Basic
import PCP.BGHSV04.Verifier.CommonView

/-!
# The input/proof view of the Short Proximity Test

The Proximity Test reads every point of a canonical line from the `A₀` proof component and only
the input coordinates whose embedded assignment locations lie on that line.  The input part is
therefore a line-dependent subtype rather than an arbitrary padded block of input queries.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The input coordinates read by the Proximity Test on `line`: the indices `i : Fin K` whose
embedded location `assignmentPoint i` lies on the line. -/
def proximityInputSlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) : Type :=
  {i : Fin K // ∃ t : F,
    assignmentPoint i = canonicalLinePoint direction pivot line t}

/-- The query slots of the Proximity Test: one `A₀` query for each line parameter `t : F`, and
the input coordinates of `proximityInputSlot`. -/
def proximityQuerySlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) : Type :=
  F ⊕ proximityInputSlot direction pivot line assignmentPoint

/-- A line parameter `t` at which the input coordinate `i` lies on the line. -/
noncomputable def proximityInputWitness
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    (i : proximityInputSlot direction pivot line assignmentPoint) : F :=
  Classical.choose i.2

theorem proximityInputWitness_injective
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective assignmentPoint) :
    Function.Injective (proximityInputWitness (direction := direction) (pivot := pivot)
      (line := line) (assignmentPoint := assignmentPoint)) := by
  intro i j hij
  apply Subtype.ext
  apply hinj
  calc
    assignmentPoint i.1 = canonicalLinePoint direction pivot line
        (proximityInputWitness i) := Classical.choose_spec i.2
    _ = canonicalLinePoint direction pivot line (proximityInputWitness j) := by rw [hij]
    _ = assignmentPoint j.1 := (Classical.choose_spec j.2).symm

/-- If the embedding `assignmentPoint` is injective, at most `|F|` input coordinates lie on a
line. -/
theorem proximityInputSlot_card_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (proximityInputSlot direction pivot line assignmentPoint) ≤
      Nat.card F := by
  exact Nat.card_le_card_of_injective _ (proximityInputWitness_injective hinj)

/-- `rep` copies of each input coordinate on the line, all constrained identically.
This is the input-side repetition of Remark 7.3: it repeats *only* the input slots, with no
padding of the other oracle, unlike the weighting of `exactWeightedQuery`, which repeats the whole
base query and pads the non-matching oracle with an unconstrained dummy query.  Since the `F`
line-read slots do not grow with `rep`, the input share
`rep * Nat.card (proximityInputSlot …) / Nat.card (proximityQuerySlotRep …)` of the Proximity
query slots tends to `1` as `rep` grows, provided some input coordinate lies on the line. -/
def proximityInputSlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) : Type :=
  Fin rep × proximityInputSlot direction pivot line assignmentPoint

/-- The Proximity query slot with the input-side repetition of `proximityInputSlotRep` in place
of the plain `proximityInputSlot`.  At `rep = 1` this is `proximityQuerySlot` up to the
`Fin 1 × ·`/identity relabeling. -/
def proximityQuerySlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F)) : Type :=
  F ⊕ proximityInputSlotRep rep direction pivot line assignmentPoint

theorem proximityInputSlotRep_card
    (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)} :
    Nat.card (proximityInputSlotRep rep direction pivot line assignmentPoint) =
      rep * Nat.card (proximityInputSlot direction pivot line assignmentPoint) := by
  show Nat.card (Fin rep × proximityInputSlot direction pivot line assignmentPoint) = _
  rw [Nat.card_prod]
  simp

theorem proximityInputSlotRep_card_le
    (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K n : ℕ}
    {direction : Y → (Fin (n + 1) → F)}
    {pivot : Y → Fin (n + 1)}
    {line : canonicalLineCarrier (F := F) pivot}
    {assignmentPoint : Fin K → (Fin (n + 1) → F)}
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (proximityInputSlotRep rep direction pivot line assignmentPoint) ≤
      rep * Nat.card F := by
  rw [proximityInputSlotRep_card]
  exact Nat.mul_le_mul_left rep (proximityInputSlot_card_le hinj)

/-- The position of each Proximity query in the combined input-and-proof table: the line query
`t` reads the assignment slot `0` (the oracle `A₀`) at `canonicalLinePoint … t`, and an input
query reads its input coordinate. -/
def proximityQueryPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n : ℕ} (hl : 0 < l)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (q : proximityQuerySlot direction pivot line assignmentPoint) :
    Fin (K + proofOracleLength F l (n + 1)) :=
  match q with
  | Sum.inl t =>
      Fin.natAdd K
        (proofOraclePosition (canonicalLinePoint direction pivot line t)
          (assignmentSlot ⟨0, hl⟩))
  | Sum.inr i => Fin.castAdd (proofOracleLength F l (n + 1)) i.1

/-- The Proximity local view of an honest proof: a line query returns the encoded `A₀` value of
the bundled field oracle (tagged `Sum.inl`), and an input query returns the input symbol (tagged
`Sum.inr`). -/
def proximityEncodedFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n answerBits : ℕ} (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (q : proximityQuerySlot direction pivot line assignmentPoint) :
    Sum (Fin (2 ^ answerBits)) (Fin (2 ^ answerBits)) :=
  match q with
  | Sum.inl t =>
      Sum.inl (fieldSymbolEncode hcard (bundledFieldOracle assignment constraint
        (canonicalLinePoint direction pivot line t) (assignmentSlot ⟨0, hl⟩)))
  | Sum.inr i => Sum.inr (input i.1)

/-- The field element `0` or `1` corresponding to a bit. -/
def binaryFieldValue {F : Type} [Field F] (b : Fin 2) : F :=
  if b = 0 then 0 else 1

/-- Coordinate `coordinate` of `z` in the `ZMod 2`-basis `basis` of `F`, mapped into `F`. -/
def structuredBasisCoordinateValue
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f : ℕ} (basis : Module.Basis (Fin f) (ZMod 2) F)
    (coordinate : Fin f) (z : F) : F :=
  algebraMap (ZMod 2) F (basis.repr z coordinate)

/-- A bit as a symbol of the answer alphabet `Fin (2 ^ answerBits)`. -/
def binarySymbolEncode {answerBits : ℕ} (hbits : 2 ≤ 2 ^ answerBits) (b : Fin 2) :
    Fin (2 ^ answerBits) :=
  Fin.castLE hbits b

/-- The acceptance predicate of the Proximity Test on a binary local view: there is a univariate
polynomial `p` of degree at most `degreeBound` such that every line query decodes to `p t`, and
for every input coordinate lying on the line at parameter `t`, basis coordinate `2` of `p t` is a
bit `b` and the input symbol is the encoding of `b`. -/
def structuredProximityAccepts
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {Y : Type*} [Fintype Y]
    {f K n answerBits : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (view : proximityQuerySlot direction pivot line
      assignmentPoint → Fin (2 ^ answerBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        fieldSymbolDecode (view (Sum.inl t)) = some (p.eval t)) ∧
      (∀ (i : proximityInputSlot direction pivot line
          assignmentPoint) (t : F),
        assignmentPoint i.1 =
            canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr i) = binarySymbolEncode hbits b)

/-- On the honest proof `combineProof input (bundledBinaryProof …)`, the Proximity query positions
read `proximityEncodedFieldView`. -/
theorem combineProof_proximityQuery
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l n answerBits : ℕ} (hcard : Fintype.card F ≤ 2 ^ answerBits)
    (hl : 0 < l)
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin (n + 1) → F))
    (input : Fin K → Fin (2 ^ answerBits))
    (q : proximityQuerySlot direction pivot line assignmentPoint) :
    (match q with
      | Sum.inl _ => Sum.inl
          (combineProof input (bundledBinaryProof hcard assignment constraint)
            (proximityQueryPosition hl direction pivot line assignmentPoint q))
      | Sum.inr _ => Sum.inr
          (combineProof input (bundledBinaryProof hcard assignment constraint)
            (proximityQueryPosition hl direction pivot line assignmentPoint q))) =
      proximityEncodedFieldView hcard hl assignment constraint direction pivot line
        assignmentPoint input q := by
  cases q with
  | inl t =>
      simp [combineProof, proximityQueryPosition, proximityEncodedFieldView,
        bundledBinaryProof_at, bundledBinaryOracle, bundledFieldOracle]
  | inr i =>
      simp [combineProof, proximityQueryPosition, proximityEncodedFieldView]

end

end
end PCP.BGHSV04
