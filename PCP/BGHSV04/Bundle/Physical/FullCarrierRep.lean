import PCP.BGHSV04.Bundle.Physical.FullCarrier
import PCP.BGHSV04.Verifier.BalancedArity

/-!
# The bundled physical full query carrier, with independent input repetition

`PCP.BGHSV04.Bundle.Physical.FullCarrier` joins the physical algebraic queries with the Proximity
line and Proximity-input queries via `proximityQuerySlot = F ⊕ proximityInputSlot`. That carrier
caps the input share of the local view at
`Nat.card (proximityInputSlot …) / (Fintype.card F + Nat.card (proximityInputSlot …))`, which is
`Θ(K / |F|)` and, since the construction forces `|F| ≥ 15 K`, far too small for the target
`1 - γ/3` of Remark 7.3 of Ben-Sasson, Goldreich, Harsha, Sudan, Vadhan, *Robust PCPs of
proximity, shorter PCPs and applications to coding*.

This file repeats *only* the Proximity input slot, `rep` times, using `proximityQuerySlotRep`
in place of `proximityQuerySlot`. All `rep` copies of an input position are queried and
constrained identically (the weighting of Remark 7.3: repeat each oracle's queries among
themselves, with no padding by dummy queries to the other oracle). The line-read component `F` does
not grow with `rep`, so the input share
`rep * Nat.card (proximityInputSlot …) / (Fintype.card F + rep * Nat.card (proximityInputSlot …))`
tends to `1` as `rep` grows.

Each declaration here is the analogue of the declaration of `FullCarrier` without the `Rep`
suffix, with `proximityQuerySlot` replaced by `proximityQuerySlotRep rep`.  The only differences
beyond that substitution are (i) `bundledPhysicalShortQueryCountRep`, whose padding upper bound is
`Aalg + |F| + rep·|F|` instead of `Aalg + 2|F|`, and (ii) the Proximity predicate and canonical
view, which quantify an extra copy index `j : Fin rep` and read and write through `i.2.1`/`(j, i)`
instead of `i.1`/`i`. -/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- Physical algebraic queries together with the line and `rep`-repeated input queries of
Proximity. -/
abbrev bundledPhysicalShortQuerySlotRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) : Type :=
  bundledPhysicalAlgebraicQuerySlot F h ⊕
    proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint

/-- Padding upper bound for the exact query-slot count: `Aalg + |F| + rep·|F|`, using
`Nat.card (proximityInputSlot …) ≤ Nat.card F` so that `rep * Nat.card (proximityInputSlot …) ≤
rep * Nat.card F` regardless of the (line-dependent) exact input-slot cardinality. -/
abbrev bundledPhysicalShortQueryCountRep (rep : ℕ) (F : Type*) [Fintype F] (h : ℕ) : ℕ :=
  Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + Fintype.card F + rep * Fintype.card F

/-- The fixed proof position used by one local bundled physical query.  All `rep` copies of an
input slot address the same input position. -/
def bundledPhysicalShortQueryPositionRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (q : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) :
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
          Fin.castAdd (bundledProofLength F 1) i.2.1

theorem bundledPhysicalShortQueryPositionRep_line (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) (t : F) :
    bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r
        (Sum.inr (Sum.inl t)) =
      Fin.natAdd K
        (bundledProofPosition (canonicalLinePoint direction pivot r.lowLine t)) := by
  rfl

theorem bundledPhysicalShortQuerySlot_card_leRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) ≤
      bundledPhysicalShortQueryCountRep rep F h := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Fintype (proximityInputSlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityInputSlotRep
    infer_instance
  let : Fintype (F ⊕ proximityInputSlotRep rep direction pivot r.lowLine assignmentPoint) := by
    infer_instance
  have hinput :
      Nat.card (proximityInputSlotRep rep direction pivot r.lowLine assignmentPoint) ≤
        rep * Nat.card F :=
    proximityInputSlotRep_card_le rep hinj
  change Nat.card
      (bundledPhysicalAlgebraicQuerySlot F h ⊕
        (F ⊕ proximityInputSlotRep rep direction pivot r.lowLine assignmentPoint)) ≤ _
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card] at hinput ⊢
  dsimp [bundledPhysicalShortQueryCountRep]
  simp only [Fintype.card_sum] at ⊢
  omega

theorem bundledPhysicalShortQuerySlot_repeat_specRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) *
        factorialQueryRepeat
          (bundledPhysicalShortQueryCountRep rep F h)
          (Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)) =
      factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  apply factorialQueryRepeat_spec
  · change 0 < Nat.card
      (bundledPhysicalAlgebraicQuerySlot F h ⊕
        proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint)
    rw [Nat.card_sum]
    simp only [Nat.card_eq_fintype_card]
    have hphys : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
      change 0 < Fintype.card
        (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
      simp only [Fintype.card_sum]
      have hF : 0 < Fintype.card F := Fintype.card_pos
      omega
    omega
  · exact bundledPhysicalShortQuerySlot_card_leRep rep direction pivot assignmentPoint r hinj

/-- A numbering of the `rep`-repeated local carrier by `Fin` of its cardinality (it is finite
because `assignmentPoint` is injective). -/
noncomputable def bundledPhysicalShortQuerySlot_equivFinRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r ≃
      Fin (Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Finite (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Finite (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) := by
    dsimp [bundledPhysicalShortQuerySlotRep]
    infer_instance
  let : Fintype (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) :=
    Fintype.ofFinite _
  let e₀ : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r ≃
      Fin (Fintype.card
        (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)) :=
    Fintype.equivFin _
  exact e₀.trans
    ((Fin.castOrderIso (Nat.card_eq_fintype_card (α :=
      bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r))).symm.toEquiv)

/-- The factorial repeated view: query `q` reads the local query numbered by the first factor of
`q` under `Fin (N * t) ≃ Fin N × Fin t`, so each local query appears `t` times. -/
noncomputable def bundledPhysicalShortRepeatedViewRep (rep : ℕ)
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h t : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (hRepeat : Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) *
        t =
      factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))
    (view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r → A)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))) : A :=
  view ((bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r
      hinj).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- The proof position read by each factorial repeated query, under the same numbering as
`bundledPhysicalShortRepeatedViewRep`. -/
def bundledPhysicalShortRepeatedPositionRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h t : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (hRepeat : Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) *
        t =
      factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))) :
    Fin (K + bundledProofLength F 1) :=
  bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r
    ((bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj).symm
      ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1))

/-- Proximity reads the assignment coordinate only after decoding a complete bundled symbol.
Every one of the `rep` copies `(j, i)` of an input slot `i` is constrained to the *same* decoded
bit `b`. -/
def bundledPhysicalProximityAcceptsRep (rep : ℕ)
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
    (view : proximityQuerySlotRep rep direction pivot line assignmentPoint →
      Fin (2 ^ bundleBits)) : Prop :=
  ∃ p : Polynomial F,
    p.natDegree ≤ degreeBound ∧
      (∀ t : F,
        ∃ bundle : bundledProofAlphabet F l 1,
          fieldSymbolDecode (view (Sum.inl t)) = some bundle ∧
            bundle (assignmentSlot ⟨0, hl⟩) = p.eval t) ∧
      (∀ (j : Fin rep) (i : proximityInputSlot direction pivot line assignmentPoint) (t : F),
        assignmentPoint i.1 = canonicalLinePoint direction pivot line t →
          ∃ b : Fin 2,
            structuredBasisCoordinateValue basis ⟨2, by omega⟩ (p.eval t) =
                binaryFieldValue b ∧
              view (Sum.inr (j, i)) = binarySymbolEncode hbits b)

theorem bundledPhysicalProximityAccepts_nonemptyRep (rep : ℕ)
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
    ∃ view : proximityQuerySlotRep rep direction pivot line assignmentPoint →
        Fin (2 ^ bundleBits),
      bundledPhysicalProximityAcceptsRep rep basis hh4 hl assignmentPoint hbits degreeBound
        direction pivot line view ∧
      ∀ (j : Fin rep) (i : proximityInputSlot direction pivot line assignmentPoint),
        view (Sum.inr (j, i)) = binarySymbolEncode hbits 0 := by
  let view : proximityQuerySlotRep rep direction pivot line assignmentPoint →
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
    · intro j i t _
      refine ⟨0, ?_, ?_⟩
      · simp [structuredBasisCoordinateValue, binaryFieldValue]
      · simp [view, binarySymbolEncode]
  · intro j i
    simp [view, binarySymbolEncode]

/-- The full local predicate on the `rep`-repeated carrier: the physical algebraic part satisfies
`bundledPhysicalAlgebraicBinaryAccepts` and the Proximity part satisfies
`bundledPhysicalProximityAcceptsRep` on the Low-Degree line `r.lowLine`. -/
def bundledPhysicalShortAcceptsRep (rep : ℕ)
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
    (view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits)) : Prop :=
  bundledPhysicalAlgebraicBinaryAccepts pivot assignmentDegree constraintDegree nodes
      nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r (fun q => view (Sum.inl q)) ∧
  bundledPhysicalProximityAcceptsRep rep basis hh4 hl assignmentPoint hbits degreeBound
      direction pivot r.lowLine (fun q => view (Sum.inr q))

/-- The full bundled verifier with `rep`-fold input repetition and uniform query count
`factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h)`: each local query is repeated
equally often, and the repeated view must come from a local view satisfying
`bundledPhysicalShortAcceptsRep`.  The weighting of input against proof positions is applied
separately. -/
noncomputable def bundledPhysicalShortQueryVerifierRep (rep : ℕ)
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
      (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))
      (AlgebraicTestRandom F Y l 0 h pivot) where
  query := fun _ r q =>
    bundledPhysicalShortRepeatedPositionRep rep direction pivot nodes assignmentPoint r hinj
      (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r hinj) q
  acceptLocal := fun _ r view =>
    ∃ localView : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits),
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortRepeatedViewRep rep direction pivot assignmentPoint r
          hinj
          (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r
            hinj)
          localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard 1 assignment constraint)

/-- The canonical local binary view of the shared bundled proof and input prefix.  All `rep`
copies of an input slot read the same canonical input answer. -/
def bundledPhysicalShortCanonicalViewRep (rep : ℕ)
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
    bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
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
  | Sum.inr (Sum.inr i) => input i.2.1

theorem bundledPhysicalShortQueryVerifier_validProof_canonicalRep (rep : ℕ)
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
    (bundledPhysicalShortQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).validProof
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) := by
  exact ⟨input, rfl⟩

theorem bundledPhysicalShortQueryVerifier_localView_canonicalRep (rep : ℕ)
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
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCountRep rep F h))) :
    (bundledPhysicalShortQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).localView
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r q =
      bundledPhysicalShortRepeatedViewRep rep direction pivot assignmentPoint r hinj
        (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r hinj)
        (bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
          constraint assignmentPoint input r) q := by
  classical
  unfold PCP.QueryPCPVerifier.localView
  unfold bundledPhysicalShortRepeatedViewRep
  simp only [bundledPhysicalShortQueryVerifierRep, bundledPhysicalShortRepeatedPositionRep,
    bundledPhysicalShortQueryPositionRep]
  let s := (bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r
      hinj).symm
    ((finProdFinEquiv.symm
      (Fin.cast (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot
        assignmentPoint r hinj).symm q)).1)
  change (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint))
      (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r s) =
    bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
      constraint assignmentPoint input r s
  cases s with
  | inl s =>
      simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
        bundledPhysicalAlgebraicQueryPosition,
        bundledPhysicalBinaryProof, bundledProofPosition, Fin.append_right]
  | inr s =>
      cases s with
      | inl t =>
          simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
            bundledPhysicalBinaryProof,
            bundledProofPosition, Fin.append_right]
      | inr i =>
          simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
            Fin.append_left]

theorem bundledPhysicalShortQueryVerifier_accepts_canonicalRep (rep : ℕ)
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
    (hlocal : bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r
      (bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
        constraint assignmentPoint input r)) :
    (bundledPhysicalShortQueryVerifierRep rep
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).accepts
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r := by
  refine ⟨bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
    constraint assignmentPoint input r, hlocal, ?_⟩
  intro q
  exact bundledPhysicalShortQueryVerifier_localView_canonicalRep rep basis hh4 hl assignmentPoint
    hinj
    hcard hbits nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
    constraint input r q

/-- When some local view is accepted, factorial repetition preserves the distance to the accepting
set exactly: the distance of the repeated view of `proof` to the repeated accepting set equals the
distance of the local view of `proof` to the local accepting set. -/
theorem bundledPhysicalShortRepeatedAccepts_distanceToAccept_eqRep (rep : ℕ)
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
    [hfin : Fintype (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    [hdec : DecidableEq
      (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    (haccepted : ∃ localView :
      bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits),
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r localView) :
    PCP.RobustLTC.distanceToCode
        {view : Fin (factorialQueryCount
          (bundledPhysicalShortQueryCountRep rep F h)) → Fin (2 ^ bundleBits) |
      ∃ localView : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits),
        bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
          constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortRepeatedViewRep rep direction pivot assignmentPoint r
          hinj
          (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r
            hinj)
          localView q}
        (fun q => proof (bundledPhysicalShortRepeatedPositionRep rep direction pivot nodes
          assignmentPoint r hinj
          (bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r
            hinj) q)) =
      PCP.RobustLTC.distanceToCode
        {view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits) |
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view}
        (fun q => proof
          (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r
            q)) := by
  classical
  let S := bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r
  let N := Nat.card S
  let M := bundledPhysicalShortQueryCountRep rep F h
  let t := factorialQueryRepeat M N
  let Q := factorialQueryCount M
  let e : S ≃ Fin N :=
    bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let C : Set (S → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r view}
  let baseView : S → Fin (2 ^ bundleBits) :=
    fun q => proof (bundledPhysicalShortQueryPositionRep rep direction pivot nodes
      assignmentPoint r q)
  let Cfin : Set (Fin N → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r
        (fun q => view (e q))}
  have hC : C.Nonempty := by
    rcases haccepted with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hCfin : Cfin.Nonempty := by
    rcases hC with ⟨view, hview⟩
    change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r view at hview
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
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) at hv
      rw [heq] at hv
      exact hv
    · intro hv
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view at hv
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r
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
        proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint)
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
    exact bundledPhysicalShortQuerySlot_repeat_specRep rep direction pivot assignmentPoint r hinj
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
            bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
              assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r
              localView ∧
            ∀ q, view q = bundledPhysicalShortRepeatedViewRep rep direction pivot
              assignmentPoint r hinj
              hspec localView q} = repeatedCode := by
    ext view
    constructor
    · rintro ⟨localView, hlocal, hview⟩
      refine ⟨PCP.RobustLTC.MProduct.reindexWord e localView, ?_, ?_⟩
      · simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hlocal
      · funext q
        rw [hview]
        simp [bundledPhysicalShortRepeatedViewRep, repeatQueryWord,
          PCP.RobustLTC.MProduct.reindexWord, e]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(fun q => c (e q)), ?_, ?_⟩
      · exact hc
      · intro q
        simp [bundledPhysicalShortRepeatedViewRep, repeatQueryWord, e]
  have hview :
      (fun q => proof (bundledPhysicalShortRepeatedPositionRep rep direction pivot nodes
          assignmentPoint r hinj hspec q)) =
        (fun q => repeatQueryWord (t := t)
          (PCP.RobustLTC.MProduct.reindexWord e baseView)
          (Fin.cast hspec.symm q)) := by
    funext q
    simp [bundledPhysicalShortRepeatedPositionRep, repeatQueryWord, baseView,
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

/-! ### Balanced versions

The declarations from here on are the versions of the ones above for the balanced arity of
`PCP.BGHSV04.Verifier.BalancedArity`: the uniform query count is
`balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L = M * L` instead of
`factorialQueryCount … = M !`, and the exact identity
`bundledPhysicalShortRepeatedAccepts_distanceToAccept_eqRep` becomes the two-sided
`± 1 / L` bound `bundledPhysicalShortBalancedAccepts_distanceToAccept_abs_sub_leRep`. -/

/-- The physical query carrier is nonempty (it contains the algebraic branch), so its `Nat.card`
is positive.  This is the `0 < N` side condition of the balanced padding. -/
theorem bundledPhysicalShortQuerySlot_card_posRep (rep : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    0 < Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) := by
    unfold proximityQuerySlotRep proximityInputSlotRep
    infer_instance
  let : Fintype (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  change 0 < Nat.card
    (bundledPhysicalAlgebraicQuerySlot F h ⊕
      proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint)
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card]
  have hphys : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
    change 0 < Fintype.card (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
    simp only [Fintype.card_sum]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    omega
  omega

/-- The padding budget `M = Aalg + |F| + rep·|F|` is positive. -/
theorem bundledPhysicalShortQueryCountRep_pos (rep : ℕ)
    {F : Type} [Field F] [Fintype F] (h : ℕ) :
    0 < bundledPhysicalShortQueryCountRep rep F h := by
  have hF : 0 < Fintype.card F := Fintype.card_pos
  dsimp [bundledPhysicalShortQueryCountRep]
  omega

/-- The balanced counterpart of `bundledPhysicalShortQuerySlot_repeat_specRep`: the factorial
version needs `N ∣ M !`, while the block decomposition `N * t + s = M * L` holds unconditionally. -/
theorem bundledPhysicalShortQuerySlot_balanced_specRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot) :
    Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r) *
        balancedQueryRepeat (bundledPhysicalShortQueryCountRep rep F h) L
          (Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)) +
      balancedQueryRemainder (bundledPhysicalShortQueryCountRep rep F h) L
        (Nat.card (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)) =
      balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L :=
  balancedQuery_spec _ _ _

/-- The physical slot addressed by balanced query `q`.  Each of the `N` physical slots is addressed
`t = ⌊M·L/N⌋ ≥ L` times and the `s = M·L % N < N` leftover reads all go to the slot numbered `0`
by `bundledPhysicalShortQuerySlot_equivFinRep`, so every read is a read of a real local query. -/
noncomputable def bundledPhysicalShortBalancedSlotRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)) :
    bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r :=
  (bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj).symm
    (balancedQueryCountSlot (bundledPhysicalShortQueryCountRep rep F h) L
      (bundledPhysicalShortQuerySlot_card_posRep rep direction pivot assignmentPoint r hinj) q)

/-- The balanced repeated view: balanced query `q` reads the local view at
`bundledPhysicalShortBalancedSlotRep q`. -/
noncomputable def bundledPhysicalShortBalancedViewRep (rep L : ℕ)
    {F : Type} {Y A : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r → A)
    (q : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)) : A :=
  view (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj q)

/-- The proof position read by balanced query `q`: the position of the local query
`bundledPhysicalShortBalancedSlotRep q`. -/
noncomputable def bundledPhysicalShortBalancedPositionRep (rep L : ℕ)
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)) :
    Fin (K + bundledProofLength F 1) :=
  bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r
    (bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj q)

theorem bundledPhysicalShort_distanceToCode_ge_physicalRep (rep : ℕ)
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
    [hP : Fintype (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint)]
    [hAdec : DecidableEq (bundledPhysicalAlgebraicQuerySlot F h)]
    [hPdec : DecidableEq (proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint)]
    (w : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits))
    (hC : ({view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits) |
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view}).Nonempty) :
    (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) : ℝ) *
        PCP.RobustLTC.distanceToCode
          (bundledPhysicalAlgebraicBinaryAcceptingCode pivot assignmentDegree
            constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
          (fun q => w (Sum.inl q)) ≤
      (Fintype.card (bundledPhysicalAlgebraicQuerySlot F h ⊕
        proximityQuerySlotRep rep direction pivot r.lowLine assignmentPoint) : ℝ) *
        PCP.RobustLTC.distanceToCode
          {view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
            Fin (2 ^ bundleBits) |
            bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
              assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r view}
          w := by
  classical
  let : Nonempty (bundledPhysicalAlgebraicQuerySlot F h) := by
    change Nonempty (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
    exact ⟨Sum.inl 0⟩
  have hsum := distanceToCode_sum_ge_left
    (C := {view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits) |
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view})
    (CA := bundledPhysicalAlgebraicBinaryAcceptingCode pivot assignmentDegree
      constraintDegree nodes nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ r)
    (w := w)
    (hproj := by
      intro c hc
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r c at hc
      exact hc.1)
    (hC := hC)
  exact hsum

/-- The balanced version of `bundledPhysicalShortQueryVerifierRep`: the same local predicate at the
polynomial query count `M * L`. -/
noncomputable def bundledPhysicalShortBalancedQueryVerifierRep (rep L : ℕ)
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
      (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)
      (AlgebraicTestRandom F Y l 0 h pivot) where
  query := fun _ r q =>
    bundledPhysicalShortBalancedPositionRep rep L direction pivot nodes assignmentPoint r hinj q
  acceptLocal := fun _ r view =>
    ∃ localView : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
        Fin (2 ^ bundleBits),
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortBalancedViewRep rep L direction pivot assignmentPoint r
          hinj localView q
  validProof := fun _ proof =>
    ∃ input : Fin K → Fin (2 ^ bundleBits),
      proof = Fin.append input
        (bundledPhysicalBinaryProof hcard 1 assignment constraint)

theorem bundledPhysicalShortBalancedQueryVerifier_validProof_canonicalRep (rep L : ℕ)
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
    (bundledPhysicalShortBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).validProof
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) :=
  ⟨input, rfl⟩

theorem bundledPhysicalShortBalancedQueryVerifier_localView_canonicalRep (rep L : ℕ)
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
    (q : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L)) :
    (bundledPhysicalShortBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).localView
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r q =
      bundledPhysicalShortBalancedViewRep rep L direction pivot assignmentPoint r hinj
        (bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
          constraint assignmentPoint input r) q := by
  classical
  unfold PCP.QueryPCPVerifier.localView
  unfold bundledPhysicalShortBalancedViewRep
  simp only [bundledPhysicalShortBalancedQueryVerifierRep,
    bundledPhysicalShortBalancedPositionRep]
  set s := bundledPhysicalShortBalancedSlotRep rep L direction pivot assignmentPoint r hinj q
    with hs
  clear_value s
  cases s with
  | inl s =>
      simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
        bundledPhysicalAlgebraicQueryPosition,
        bundledPhysicalBinaryProof, bundledProofPosition, Fin.append_right]
  | inr s =>
      cases s with
      | inl t =>
          simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
            bundledPhysicalBinaryProof,
            bundledProofPosition, Fin.append_right]
      | inr i =>
          simp [bundledPhysicalShortCanonicalViewRep, bundledPhysicalShortQueryPositionRep,
            Fin.append_left]

theorem bundledPhysicalShortBalancedQueryVerifier_accepts_canonicalRep (rep L : ℕ)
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
    (hlocal : bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r
      (bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
        constraint assignmentPoint input r)) :
    (bundledPhysicalShortBalancedQueryVerifierRep rep L
      (assignmentDegree := assignmentDegree) (constraintDegree := constraintDegree)
      (degreeBound := degreeBound) basis hh4 hl assignmentPoint hinj hcard hbits nodes
      direction pivot nextLayer edgeFlag edgeNudge edgeRule₀ edgeRule₁ assignment
      constraint).accepts
      () (Fin.append input (bundledPhysicalBinaryProof hcard 1 assignment constraint)) r := by
  refine ⟨bundledPhysicalShortCanonicalViewRep rep hcard nodes direction pivot assignment
    constraint assignmentPoint input r, hlocal, ?_⟩
  intro q
  exact bundledPhysicalShortBalancedQueryVerifier_localView_canonicalRep rep L basis hh4 hl
    assignmentPoint hinj hcard hbits nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
    edgeRule₁ assignment constraint input r q

/-- **Balanced counterpart of `bundledPhysicalShortRepeatedAccepts_distanceToAccept_eqRep`.**

For `0 < L`, the distance of the balanced repeated view to the balanced accepting set differs from
the distance of the local view to the local accepting set by at most `1 / L`.  The factorial
repetition preserves this distance exactly, but exact preservation forces `N ∣ Q` for every
attainable arity `N` and hence a factorial query count (`dvd_of_forall_exact_repeat`).  Allowing
the two-sided `1 / L` error brings the query count down to `balancedQueryCount M L = M * L`.

The `1 / L` error is a real loss: a robustness parameter `ρ` established on the physical local view
becomes `ρ - 1/L` on the uniformized one, so `L = ⌈3/ρ⌉` retains `2ρ/3` at query count
`O(M/ρ)`. -/
theorem bundledPhysicalShortBalancedAccepts_distanceToAccept_abs_sub_leRep (rep L : ℕ)
    (hL : 0 < L)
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
    [hfin : Fintype (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    [hdec : DecidableEq
      (bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r)]
    (haccepted : ∃ localView :
      bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits),
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r localView) :
    |PCP.RobustLTC.distanceToCode
        {view : Fin (balancedQueryCount (bundledPhysicalShortQueryCountRep rep F h) L) →
          Fin (2 ^ bundleBits) |
      ∃ localView : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits),
        bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
          constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
          edgeRule₀ edgeRule₁ r localView ∧
        ∀ q, view q = bundledPhysicalShortBalancedViewRep rep L direction pivot assignmentPoint r
          hinj localView q}
        (fun q => proof (bundledPhysicalShortBalancedPositionRep rep L direction pivot nodes
          assignmentPoint r hinj q)) -
      PCP.RobustLTC.distanceToCode
        {view : bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r →
          Fin (2 ^ bundleBits) |
      bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view}
        (fun q => proof
          (bundledPhysicalShortQueryPositionRep rep direction pivot nodes assignmentPoint r
            q))| ≤ 1 / (L : ℝ) := by
  classical
  let S := bundledPhysicalShortQuerySlotRep rep direction pivot assignmentPoint r
  let N := Nat.card S
  let M := bundledPhysicalShortQueryCountRep rep F h
  let e : S ≃ Fin N :=
    bundledPhysicalShortQuerySlot_equivFinRep rep direction pivot assignmentPoint r hinj
  have hN : 0 < N :=
    bundledPhysicalShortQuerySlot_card_posRep rep direction pivot assignmentPoint r hinj
  have hNM : N ≤ M :=
    bundledPhysicalShortQuerySlot_card_leRep rep direction pivot assignmentPoint r hinj
  have hM : 0 < M := bundledPhysicalShortQueryCountRep_pos rep (F := F) h
  let C : Set (S → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r view}
  let baseView : S → Fin (2 ^ bundleBits) :=
    fun q => proof (bundledPhysicalShortQueryPositionRep rep direction pivot nodes
      assignmentPoint r q)
  let Cfin : Set (Fin N → Fin (2 ^ bundleBits)) :=
    {view | bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r
        (fun q => view (e q))}
  have hC : C.Nonempty := by
    rcases haccepted with ⟨view, hview⟩
    exact ⟨view, hview⟩
  have hCfin : Cfin.Nonempty := by
    rcases hC with ⟨view, hview⟩
    change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
      assignmentDegree
      constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge edgeRule₀
      edgeRule₁ r view at hview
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
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r
        (fun q => PCP.RobustLTC.MProduct.reindexWord e view (e q)) at hv
      rw [heq] at hv
      exact hv
    · intro hv
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r view at hv
      change bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
        assignmentDegree
        constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
        edgeRule₀ edgeRule₁ r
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
  have hcode :
      {view : Fin (balancedQueryCount M L) → Fin (2 ^ bundleBits) |
          ∃ localView : S → Fin (2 ^ bundleBits),
            bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits
              assignmentDegree
              constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
              edgeRule₀ edgeRule₁ r
              localView ∧
            ∀ q, view q = bundledPhysicalShortBalancedViewRep rep L direction pivot
              assignmentPoint r hinj localView q} =
        {v : Fin (balancedQueryCount M L) → Fin (2 ^ bundleBits) |
          ∃ c ∈ Cfin, v = fun q => c (balancedQueryCountSlot M L hN q)} := by
    ext view
    constructor
    · rintro ⟨localView, hlocal, hview⟩
      refine ⟨PCP.RobustLTC.MProduct.reindexWord e localView, ?_, ?_⟩
      · simpa [Cfin, PCP.RobustLTC.MProduct.reindexWord] using hlocal
      · funext q
        rw [hview]
        simp [bundledPhysicalShortBalancedViewRep, bundledPhysicalShortBalancedSlotRep,
          balancedQueryCountSlot, PCP.RobustLTC.MProduct.reindexWord, e]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(fun q => c (e q)), hc, ?_⟩
      intro q
      simp [bundledPhysicalShortBalancedViewRep, bundledPhysicalShortBalancedSlotRep,
        balancedQueryCountSlot, e]
  have hview :
      (fun q => proof (bundledPhysicalShortBalancedPositionRep rep L direction pivot nodes
          assignmentPoint r hinj q)) =
        (fun q : Fin (balancedQueryCount M L) =>
          PCP.RobustLTC.MProduct.reindexWord e baseView (balancedQueryCountSlot M L hN q)) := by
    funext q
    simp [bundledPhysicalShortBalancedPositionRep, bundledPhysicalShortBalancedSlotRep,
      balancedQueryCountSlot, baseView, PCP.RobustLTC.MProduct.reindexWord, e]
  have hbase' :
      (PCP.RobustLTC.distanceToCode
        {view : S → Fin (2 ^ bundleBits) |
          bundledPhysicalShortAcceptsRep rep basis hh4 hl assignmentPoint hbits assignmentDegree
            constraintDegree degreeBound nodes direction pivot nextLayer edgeFlag edgeNudge
            edgeRule₀ edgeRule₁ r view}
        (fun q => proof (bundledPhysicalShortQueryPositionRep rep direction pivot nodes
          assignmentPoint r q)) : ℝ) =
      PCP.RobustLTC.distanceToCode Cfin
        (PCP.RobustLTC.MProduct.reindexWord e baseView) := hbase
  rw [hcode, hview, hbase']
  exact balancedQueryCountSlot_distanceToCode_abs_sub_le hM hL hN hNM hCfin
    (PCP.RobustLTC.MProduct.reindexWord e baseView)

end

end
end PCP.BGHSV04
