import PCP.BGHSV04.Bundle.Paper.Verifier
import PCP.BGHSV04.Bundle.Paper.ParameterData

/-!
# The one-dimensional bundled verifier over a fixed maximal-layer alphabet

The Equation-(5) bundle of an `l`-layer circuit is padded into the alphabet of a fixed number
`L ≥ l` of layers (`paperBundlePad`), so that the proof alphabet does not depend on the circuit.
This file defines the local views and acceptance predicates of the one-dimensional bundled
verifier in this padded alphabet: the algebraic test keeps the circuit's own layer count `l`,
decodes symbols in the `L`-layer alphabet, and reads only the embedded `l`-layer slots
(`paperBundleSlotEmbed`). It proves completeness for the padded honest proof and that acceptance
transfers to the `l`-layer verifier of `PCP.BGHSV04.Bundle.Paper.Carrier` after restricting each
proof symbol (`paperBundleActiveSymbol`), a map that does not increase relative distance.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The honest local view in the padded alphabet: a proof slot carries the padded bundled proof
`paperBundledPaddedBinaryProof`, an input slot carries the input symbol. -/
def paperBundledOneDimensionalPaddedCanonicalView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L answerBits : ℕ}
    (h : ℕ) (hh : 0 < h) (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) :
    Fin (2 ^ answerBits) :=
  match q with
  | Sum.inl p =>
      paperBundledPaddedBinaryProof h hh hslot hcard assignment constraint p.1
  | Sum.inr i => input i.1

/-- The restriction of a local view from the `L`-layer to the `l`-layer alphabet: each proof symbol
is replaced by `paperBundleActiveSymbol` of it, input symbols are unchanged. -/
def paperBundledPaddedToActiveView
    {F : Type} [Fintype F] [Inhabited F]
    {Y : Type*} [Field F] [DecidableEq F] [Fintype Y]
    {K l L answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits)) :
    paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits)
  | Sum.inl p => paperBundleActiveSymbol hslot hactive (view (Sum.inl p))
  | Sum.inr i => view (Sum.inr i)

/-- The field value that a view of the padded bundled proof gives an algebraic query: decode the
symbol at the query's point in the `L`-layer alphabet and read the embedded slot of the query's
component; `none` if the symbol does not decode. -/
def paperBundledOneDimensionalPaddedAlgebraicFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits))
    (q : algebraicQuerySlot F l 0 h) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F L 1)
      (view (paperBundledOneDimensionalSlotOfPoint
        (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)))).map
    (fun bundle => bundle (paperBundleSlotEmbed hslot
      (paperBundledAlgebraicSlot nextLayer r q)))

theorem paperBundledOneDimensionalPaddedAlgebraicFieldView_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L answerBits h : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hh : 0 < h)
    (q : algebraicQuerySlot F l 0 h) :
    paperBundledOneDimensionalPaddedAlgebraicFieldView hslot direction nodes nextLayer
        gamma₀ gamma₁ r
        (fun p => paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment
          constraint input direction pivot line assignmentPoint (Sum.inl p)) q =
      some (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r q) := by
  unfold paperBundledOneDimensionalPaddedAlgebraicFieldView
  simp only [paperBundledOneDimensionalPaddedCanonicalView,
    paperBundledOneDimensionalSlotOfPoint_coe]
  have hread := paperBundledPaddedFieldReadback_at (F := F) (l := l) (L := L)
    (m := 1) (answerBits := answerBits) h hh hslot hcard assignment constraint
    (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)
    (paperBundledAlgebraicSlot nextLayer r q)
  unfold paperBundledPaddedFieldReadback at hread
  rw [hread]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_one_eq]
  cases q with
  | inl q =>
      cases q <;> rfl
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          fin_cases k <;> rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  fin_cases side <;>
                    simp [algebraicTestFieldView, paperBundledAlgebraicPoint,
                      paperBundledAlgebraicSlot, zeroPropagationFieldViewOfRandom,
                      zeroPropagationFieldView]
              | inr k => rfl
          | inr q => rfl

/-- The field value a padded view gives the line query at `t`: the embedded first-layer assignment
component of the decoded `L`-layer symbol at the line point, or `none` if it does not decode. -/
def paperBundledOneDimensionalPaddedLineFieldView
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l L answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L) (hl : 0 < l)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (t : F) : Option F :=
  (paperBundleDecode (A := paperBundleAlphabet F L 1)
      (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
        (canonicalLinePoint direction pivot line t))))).map
    (fun bundle => bundle (paperBundleSlotEmbed hslot (assignmentSlot ⟨0, hl⟩)))

theorem paperBundledOneDimensionalPaddedAlgebraicFieldView_to_active
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L h answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (q : algebraicQuerySlot F l 0 h)
    {bundle : paperBundleAlphabet F L 1}
    (hdecode : paperBundleDecode (A := paperBundleAlphabet F L 1)
      (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
        (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)))) = some bundle) :
    paperBundledOneDimensionalPaddedAlgebraicFieldView hslot direction nodes nextLayer
        gamma₀ gamma₁ r (fun p => view (Sum.inl p)) q =
      paperBundledOneDimensionalAlgebraicFieldView direction nodes nextLayer gamma₀ gamma₁ r
        (fun p => paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint view
          (Sum.inl p)) q := by
  unfold paperBundledOneDimensionalPaddedAlgebraicFieldView
    paperBundledOneDimensionalAlgebraicFieldView
  simp only [paperBundledPaddedToActiveView]
  rw [hdecode]
  rw [paperBundleActiveSymbol_value_of_decode hslot hactive hdecode]
  rfl

theorem paperBundledOneDimensionalPaddedLineFieldView_to_active
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L) (hl : 0 < l)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits))
    (t : F)
    {bundle : paperBundleAlphabet F L 1}
    (hdecode : paperBundleDecode (A := paperBundleAlphabet F L 1)
      (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
        (canonicalLinePoint direction pivot line t)))) = some bundle) :
    paperBundledOneDimensionalPaddedLineFieldView hslot hl direction line assignmentPoint view t =
      paperBundledOneDimensionalLineFieldView hl direction line assignmentPoint
        (paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint view) t := by
  unfold paperBundledOneDimensionalPaddedLineFieldView
    paperBundledOneDimensionalLineFieldView
  simp only [paperBundledPaddedToActiveView]
  rw [hdecode]
  rw [paperBundleActiveSymbol_value_of_decode hslot hactive hdecode]
  rfl

theorem paperBundledOneDimensionalPaddedLineFieldView_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L answerBits : ℕ}
    (hslot : l ≤ L) (hl : 0 < l)
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (t : F) :
    paperBundledOneDimensionalPaddedLineFieldView hslot hl direction line assignmentPoint
        (paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment constraint input
          direction pivot line assignmentPoint) t =
      some (assignment ⟨0, hl⟩ (canonicalLinePoint direction pivot line t)) := by
  unfold paperBundledOneDimensionalPaddedLineFieldView
  simp only [paperBundledOneDimensionalPaddedCanonicalView,
    paperBundledOneDimensionalSlotOfPoint_coe]
  have hread := paperBundledPaddedFieldReadback_at (F := F) (l := l) (L := L)
    (m := 1) (answerBits := answerBits) h hh hslot hcard assignment constraint
    (canonicalLinePoint direction pivot line t) (assignmentSlot ⟨0, hl⟩)
  unfold paperBundledPaddedFieldReadback at hread
  rw [hread]
  rw [paperBundledFieldOracle_eq_bundledFieldOracle_shifted]
  rw [paperCyclicShiftIterate_one_eq]
  rfl

/-- The algebraic test accepts a view of the padded bundled proof: every queried symbol decodes in
the `L`-layer alphabet, and the field values read from the embedded slots pass
`algebraicTestFieldAccepts`. -/
def paperBundledOneDimensionalPaddedAlgebraicAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (assignmentDegree constraintDegree : ℕ)
    (nodes : Fin h → F)
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (direction : Y → (Fin 1 → F))
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (view : paperBundledOneDimensionalSlot (F := F) → Fin (2 ^ answerBits)) : Prop :=
  ∃ fieldView : algebraicQuerySlot F l 0 h → F,
    (∀ q, paperBundledOneDimensionalPaddedAlgebraicFieldView hslot direction nodes nextLayer
      gamma₀ gamma₁ r view q = some (fieldView q)) ∧
      algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
        edgeRule₀ edgeRule₁ r fieldView

/-- The proximity test for a padded local view: there is a polynomial `p` of degree at most
`degreeBound` such that the line values (`paperBundledOneDimensionalPaddedLineFieldView`) are
`p(t)`, and every sampled input coordinate whose point is the line point at `t` carries the bit
given by basis coordinate `2` of `p(t)`. -/
def paperBundledOneDimensionalPaddedProximityAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l L answerBits : ℕ}
    (hslot : l ≤ L) (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (degreeBound : ℕ)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (hl : 0 < l)
    (view : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        paperBundledOneDimensionalPaddedLineFieldView hslot hl direction line assignmentPoint
            view t = some (p.eval t)) ∧
      (∀ (i : proximityInputSlot direction pivot line assignmentPoint) (t : F),
        assignmentPoint i.1 = canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr i) = binarySymbolEncode hbits b)

/-- The padded one-dimensional bundled local verifier accepts a view: the padded algebraic test and
the padded proximity test both accept. -/
def paperBundledOneDimensionalPaddedAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l L h answerBits : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (view : paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits)) : Prop :=
  paperBundledOneDimensionalPaddedAlgebraicAccepts hslot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ direction nextLayer gamma₀ gamma₁ r
      (fun p => view (Sum.inl p)) ∧
    paperBundledOneDimensionalPaddedProximityAccepts hslot basis hh4 assignmentPoint hbits
      degreeBound direction pivot r.lowLine hl view

/-- Acceptance in the padded alphabet implies acceptance by the `l`-layer verifier
`paperBundledOneDimensionalAccepts` of the restricted view `paperBundledPaddedToActiveView`. -/
theorem paperBundledOneDimensionalPaddedAccepts_to_active
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F] [Algebra (ZMod 2) F]
    {K l L h answerBits : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (view : paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalPaddedAccepts hslot basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl view) :
    paperBundledOneDimensionalAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r
      hl (paperBundledPaddedToActiveView hslot hactive direction r.lowLine assignmentPoint view) := by
  rcases haccept with ⟨hAlgebraic, hProximity⟩
  constructor
  · rcases hAlgebraic with ⟨fieldView, hfieldView, hfieldAccept⟩
    refine ⟨fieldView, ?_, hfieldAccept⟩
    intro q
    have hdecode : ∃ bundle : paperBundleAlphabet F L 1,
        paperBundleDecode (A := paperBundleAlphabet F L 1)
          (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)))) = some bundle := by
      cases hd : paperBundleDecode (A := paperBundleAlphabet F L 1)
          (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
            (paperBundledAlgebraicPoint direction nodes gamma₀ gamma₁ r q)))) with
      | none =>
          have hq := hfieldView q
          simp [paperBundledOneDimensionalPaddedAlgebraicFieldView, hd] at hq
      | some bundle => exact ⟨bundle, rfl⟩
    rcases hdecode with ⟨bundle, hdecode⟩
    have htransport := paperBundledOneDimensionalPaddedAlgebraicFieldView_to_active
      hslot hactive direction nodes nextLayer gamma₀ gamma₁ r r.lowLine assignmentPoint view q
      hdecode
    calc
      paperBundledOneDimensionalAlgebraicFieldView direction nodes nextLayer gamma₀ gamma₁ r
          (fun p => paperBundledPaddedToActiveView hslot hactive direction r.lowLine
            assignmentPoint view (Sum.inl p)) q =
          paperBundledOneDimensionalPaddedAlgebraicFieldView hslot direction nodes nextLayer
            gamma₀ gamma₁ r (fun p => view (Sum.inl p)) q := htransport.symm
      _ = some (fieldView q) := hfieldView q
  · rcases hProximity with ⟨p, hpdeg, hpline, hpinput⟩
    refine ⟨p, hpdeg, ?_, ?_⟩
    · intro t
      have hdecode : ∃ bundle : paperBundleAlphabet F L 1,
          paperBundleDecode (A := paperBundleAlphabet F L 1)
            (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
              (canonicalLinePoint direction pivot r.lowLine t)))) = some bundle := by
        cases hd : paperBundleDecode (A := paperBundleAlphabet F L 1)
            (view (Sum.inl (paperBundledOneDimensionalSlotOfPoint
              (canonicalLinePoint direction pivot r.lowLine t)))) with
        | none =>
            have ht := hpline t
            simp [paperBundledOneDimensionalPaddedLineFieldView, hd] at ht
        | some bundle => exact ⟨bundle, rfl⟩
      rcases hdecode with ⟨bundle, hdecode⟩
      have htransport := paperBundledOneDimensionalPaddedLineFieldView_to_active
        hslot hl hactive direction r.lowLine assignmentPoint view t hdecode
      calc
        paperBundledOneDimensionalLineFieldView hl direction r.lowLine assignmentPoint
            (paperBundledPaddedToActiveView hslot hactive direction r.lowLine assignmentPoint view) t =
            paperBundledOneDimensionalPaddedLineFieldView hslot hl direction r.lowLine
              assignmentPoint view t := htransport.symm
        _ = some (p.eval t) := hpline t
    · intro i t hi
      simpa [paperBundledPaddedToActiveView] using hpinput i t hi

/-- The restriction `paperBundledPaddedToActiveView` applied to a view of the repeated query
interface: each query that repeats a proof slot has its symbol restricted with
`paperBundleActiveSymbol`, each query that repeats an input slot is unchanged. -/
def paperBundledPaddedToActiveRepeatedView
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited F]
    {Y : Type*} [Fintype Y]
    {K l L answerBits t : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (view : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin (2 ^ answerBits))
    (q : Fin (factorialQueryCount (2 * Fintype.card F))) : Fin (2 ^ answerBits) :=
  match (paperBundledOneDimensionalLocalSlot_equivFin direction pivot line assignmentPoint).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) with
  | Sum.inl _ => paperBundleActiveSymbol hslot hactive (view q)
  | Sum.inr _ => view q

theorem paperBundledPaddedToActiveRepeatedView_of_repeated
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited F]
    {Y : Type*} [Fintype Y]
    {K l L answerBits t : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (localView : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint →
      Fin (2 ^ answerBits)) :
    paperBundledPaddedToActiveRepeatedView hslot hactive direction line assignmentPoint hRepeat
        (paperBundledOneDimensionalRepeatedView direction line assignmentPoint hRepeat localView) =
      paperBundledOneDimensionalRepeatedView direction line assignmentPoint hRepeat
        (paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint localView) := by
  funext q
  unfold paperBundledPaddedToActiveRepeatedView
    paperBundledOneDimensionalRepeatedView
  cases hq : (paperBundledOneDimensionalLocalSlot_equivFin direction pivot line assignmentPoint).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) with
  | inl p => rfl
  | inr i => rfl

/-- Restricting proof symbols does not increase the relative distance between two local views. -/
theorem paperBundledPaddedToActiveView_relativeDistance_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F]
    {K l L answerBits : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (source candidate : paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint → Fin (2 ^ answerBits)) :
    PCP.RobustLTC.relativeDistance
        (paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint source)
        (paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint candidate) ≤
      PCP.RobustLTC.relativeDistance source candidate := by
  let activeView := paperBundledPaddedToActiveView hslot hactive direction line assignmentPoint
  have hsub :
      ((Finset.univ : Finset (paperBundledOneDimensionalLocalSlot direction pivot line
        assignmentPoint)).filter (fun q => activeView source q ≠ activeView candidate q)).card ≤
        ((Finset.univ : Finset (paperBundledOneDimensionalLocalSlot direction pivot line
          assignmentPoint)).filter (fun q => source q ≠ candidate q)).card := by
    apply Finset.card_le_card
    intro q hq
    have hne := (Finset.mem_filter.mp hq).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hne
    have hmapEq : activeView source q = activeView candidate q := by
      cases q with
      | inl p =>
          exact congrArg (fun z => paperBundleActiveSymbol hslot hactive z) heq
      | inr i => exact heq
    exact hmapEq
  have hcard : (0 : ℝ) <
      Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) := by
    exact_mod_cast paperBundledOneDimensionalLocalSlot_fintype_card_pos direction pivot line
      assignmentPoint
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  apply (div_le_div_iff_of_pos_right hcard).2
  exact_mod_cast hsub

/-- Restricting proof symbols does not increase the relative distance between two views of the
repeated query interface. -/
theorem paperBundledPaddedToActiveRepeatedView_relativeDistance_le
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F]
    {K l L answerBits t : ℕ} {pivot : Y → Fin 1}
    (hslot : l ≤ L)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (direction : Y → (Fin 1 → F))
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot line
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (source candidate : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin (2 ^ answerBits)) :
    PCP.RobustLTC.relativeDistance
        (paperBundledPaddedToActiveRepeatedView hslot hactive direction line assignmentPoint
          hRepeat source)
        (paperBundledPaddedToActiveRepeatedView hslot hactive direction line assignmentPoint
          hRepeat candidate) ≤
      PCP.RobustLTC.relativeDistance source candidate := by
  have hsub :
      ((Finset.univ : Finset (Fin (factorialQueryCount (2 * Fintype.card F)))).filter
        (fun q =>
          paperBundledPaddedToActiveRepeatedView hslot hactive direction line assignmentPoint
              hRepeat source q ≠
            paperBundledPaddedToActiveRepeatedView hslot hactive direction line assignmentPoint
              hRepeat candidate q)).card ≤
        ((Finset.univ : Finset (Fin (factorialQueryCount (2 * Fintype.card F)))).filter
          (fun q => source q ≠ candidate q)).card := by
    apply Finset.card_le_card
    intro q hq
    have hne := (Finset.mem_filter.mp hq).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    apply hne
    unfold paperBundledPaddedToActiveRepeatedView
    cases hs : (paperBundledOneDimensionalLocalSlot_equivFin direction pivot line
        assignmentPoint).symm
        ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1) with
    | inl p =>
        exact congrArg (fun z => paperBundleActiveSymbol hslot hactive z) heq
    | inr i => exact heq
  have hcard : (0 : ℝ) < Fintype.card (Fin (factorialQueryCount (2 * Fintype.card F))) := by
    simp only [Fintype.card_fin]
    exact_mod_cast Nat.factorial_pos (2 * Fintype.card F)
  unfold PCP.RobustLTC.relativeDistance PCP.RobustLTC.hammingDistance
  apply (div_le_div_iff_of_pos_right hcard).2
  exact_mod_cast hsub

/-- Completeness of the padded one-dimensional bundled local verifier: under the same hypotheses as
`paperBundledOneDimensionalAccepts_canonical`, the honest padded local view is accepted. -/
theorem paperBundledOneDimensionalPaddedAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    [Algebra (ZMod 2) F]
    {K l L h answerBits : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (hfield : algebraicTestFieldAccepts pivot assignmentDegree constraintDegree nodes
      edgeRule₀ edgeRule₁ r
      (algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
        gamma₀ gamma₁ r))
    (hproximity :
      ∃ p : Polynomial F,
        p.natDegree ≤ degreeBound ∧
          (∀ t : F,
            assignment ⟨0, hl⟩ (canonicalLinePoint direction pivot r.lowLine t) = p.eval t) ∧
          (∀ (i : proximityInputSlot direction pivot r.lowLine assignmentPoint) (t : F),
            assignmentPoint i.1 = canonicalLinePoint direction pivot r.lowLine t →
              ∃ b : Fin 2,
                structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                    binaryFieldValue b ∧
                  input i.1 = binarySymbolEncode hbits b)) :
    paperBundledOneDimensionalPaddedAccepts hslot basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl
      (fun q => paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment
        constraint input direction pivot r.lowLine assignmentPoint q) := by
  unfold paperBundledOneDimensionalPaddedAccepts
  constructor
  · refine ⟨algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r, ?_, hfield⟩
    intro q
    exact paperBundledOneDimensionalPaddedAlgebraicFieldView_canonical hslot hcard assignment
      constraint input direction r.lowLine assignmentPoint nodes nextLayer gamma₀ gamma₁ r hh q
  · rcases hproximity with ⟨p, hpdeg, hpline, hpinput⟩
    refine ⟨p, hpdeg, ?_, ?_⟩
    · intro t
      rw [paperBundledOneDimensionalPaddedLineFieldView_canonical hslot hl h hh hcard assignment
        constraint input direction pivot r.lowLine assignmentPoint t]
      rw [hpline t]
    · intro i t hi
      rcases hpinput i t hi with ⟨b, hb, hbi⟩
      refine ⟨b, hb, ?_⟩
      change input i.1 = binarySymbolEncode hbits b
      exact hbi

/-- The honest combined oracle in the padded alphabet: the input symbols followed by the padded
bundled proof. -/
def paperBundledOneDimensionalPaddedCanonicalOracle
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited F]
    {K l L answerBits : ℕ}
    (h : ℕ) (hh : 0 < h) (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits)) :
    Fin (K + paperBundledProofLength F 1) → Fin (2 ^ answerBits) :=
  combineProof input
    (paperBundledPaddedBinaryProof h hh hslot hcard assignment constraint)

theorem paperBundledOneDimensionalPaddedCanonicalOracle_localSlot_readback
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    {K l L answerBits : ℕ}
    (h : ℕ) (hh : 0 < h) (hslot : l ≤ L)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (line : canonicalLineCarrier (F := F) pivot)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (q : paperBundledOneDimensionalLocalSlot direction pivot line assignmentPoint) :
    paperBundledOneDimensionalPaddedCanonicalOracle h hh hslot hcard assignment constraint input
        (paperBundledOneDimensionalLocalSlotPosition direction line assignmentPoint q) =
      paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment constraint input
        direction pivot line assignmentPoint q := by
  cases q <;>
    simp [paperBundledOneDimensionalPaddedCanonicalOracle,
      paperBundledOneDimensionalLocalSlotPosition,
      paperBundledOneDimensionalPaddedCanonicalView, combineProof]

/-- The padded verifier accepts a view of the repeated query interface: the view repeats some local
view (`paperBundledOneDimensionalRepeatedView`) that `paperBundledOneDimensionalPaddedAccepts`
accepts. -/
def paperBundledOneDimensionalPaddedRepeatedAccepts
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    {K l L h answerBits : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot r.lowLine
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (view : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin (2 ^ answerBits)) : Prop :=
  ∃ localView : paperBundledOneDimensionalLocalSlot direction pivot r.lowLine assignmentPoint →
      Fin (2 ^ answerBits),
    paperBundledOneDimensionalPaddedAccepts hslot basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl localView ∧
      ∀ q, view q = paperBundledOneDimensionalRepeatedView direction r.lowLine assignmentPoint
        hRepeat localView q

/-- Acceptance of a repeated view in the padded alphabet implies acceptance by the `l`-layer
verifier `paperBundledOneDimensionalRepeatedAccepts` of its restriction. -/
theorem paperBundledOneDimensionalPaddedRepeatedAccepts_to_active
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Inhabited F] [Algebra (ZMod 2) F]
    {K l L h answerBits t : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (hactive : Fintype.card (paperBundleAlphabet F l 1) ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot r.lowLine
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (view : Fin (factorialQueryCount (2 * Fintype.card F)) → Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalPaddedRepeatedAccepts hslot basis hh4 assignmentPoint
      hbits assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀
      gamma₁ edgeRule₀ edgeRule₁ r hl hRepeat view) :
    paperBundledOneDimensionalRepeatedAccepts basis hh4 assignmentPoint hbits assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r
      hl hRepeat (paperBundledPaddedToActiveRepeatedView hslot hactive direction r.lowLine
        assignmentPoint hRepeat view) := by
  rcases haccept with ⟨localView, hlocal, hview⟩
  refine ⟨paperBundledPaddedToActiveView hslot hactive direction r.lowLine assignmentPoint localView,
    ?_, ?_⟩
  · exact paperBundledOneDimensionalPaddedAccepts_to_active hslot basis hh4 assignmentPoint hbits
      hactive assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀
      gamma₁ edgeRule₀ edgeRule₁ r hl localView hlocal
  · have hrepeat := paperBundledPaddedToActiveRepeatedView_of_repeated hslot hactive direction
      r.lowLine assignmentPoint hRepeat localView
    intro q
    calc
      paperBundledPaddedToActiveRepeatedView hslot hactive direction r.lowLine assignmentPoint
          hRepeat view q =
          paperBundledPaddedToActiveRepeatedView hslot hactive direction r.lowLine assignmentPoint
            hRepeat (paperBundledOneDimensionalRepeatedView direction r.lowLine assignmentPoint
              hRepeat localView) q := by
        unfold paperBundledPaddedToActiveRepeatedView
        rw [hview q]
      _ = paperBundledOneDimensionalRepeatedView direction r.lowLine assignmentPoint hRepeat
          (paperBundledPaddedToActiveView hslot hactive direction r.lowLine assignmentPoint localView) q :=
        congrFun hrepeat q

/-- Completeness of the padded repeated verifier: if the honest padded local view is accepted, the
honest combined oracle read through the repeated query interface is accepted. -/
theorem paperBundledOneDimensionalPaddedRepeatedAccepts_canonical
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Inhabited F]
    [Algebra (ZMod 2) F]
    {K l L h answerBits : ℕ}
    (hslot : l ≤ L)
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (hbits : 2 ≤ 2 ^ answerBits)
    (assignmentDegree constraintDegree degreeBound : ℕ)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hl : 0 < l)
    {t : ℕ}
    (hRepeat : Fintype.card (paperBundledOneDimensionalLocalSlot direction pivot r.lowLine
      assignmentPoint) * t = factorialQueryCount (2 * Fintype.card F))
    (h : ℕ) (hh : 0 < h)
    (hcard : Fintype.card (paperBundleAlphabet F L 1) ≤ 2 ^ answerBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (input : Fin K → Fin (2 ^ answerBits))
    (haccept : paperBundledOneDimensionalPaddedAccepts hslot basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl
      (fun q => paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment
        constraint input direction pivot r.lowLine assignmentPoint q)) :
    paperBundledOneDimensionalPaddedRepeatedAccepts hslot basis hh4 assignmentPoint hbits
      assignmentDegree constraintDegree degreeBound nodes direction pivot nextLayer gamma₀ gamma₁
      edgeRule₀ edgeRule₁ r hl hRepeat
      (fun q => paperBundledOneDimensionalPaddedCanonicalOracle h hh hslot hcard assignment
        constraint input
        (paperBundledOneDimensionalLocalSlotPosition direction r.lowLine assignmentPoint
          (paperBundledOneDimensionalRepeatedSlot direction r.lowLine assignmentPoint hRepeat q))) := by
  refine ⟨fun q => paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment
    constraint input direction pivot r.lowLine assignmentPoint q, haccept, ?_⟩
  intro q
  change paperBundledOneDimensionalPaddedCanonicalOracle h hh hslot hcard assignment constraint input
      (paperBundledOneDimensionalLocalSlotPosition direction r.lowLine assignmentPoint
        (paperBundledOneDimensionalRepeatedSlot direction r.lowLine assignmentPoint hRepeat q)) =
    paperBundledOneDimensionalPaddedCanonicalView h hh hslot hcard assignment constraint input
      direction pivot r.lowLine assignmentPoint
      (paperBundledOneDimensionalRepeatedSlot direction r.lowLine assignmentPoint hRepeat q)
  exact paperBundledOneDimensionalPaddedCanonicalOracle_localSlot_readback h hh hslot hcard
    assignment constraint input direction pivot r.lowLine assignmentPoint _

end

end
end PCP.BGHSV04
