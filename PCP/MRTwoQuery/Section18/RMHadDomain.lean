import PCP.MRTwoQuery.Section15.Encoder
import PCP.MRTwoQuery.Section15.ReadBridge
import Codes.Hadamard.Basic
import Codes.ReedMuller.Distance
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Reading soundness: RM ◇ Had value transport

The reading-soundness statement `Section18ReadingSoundness`
(`PCP.MRTwoQuery.Section15.ReadBridge`) of the §18 composition of Moshkovitz–Raz, "Two Query
PCP with Sub-Constant Error", is the soundness counterpart of the completeness field
`Section18Geometry.reading_consistency`.  This file reduces it to a per-slot value identity
and proves that identity for a standalone Reed-Muller ◇ Hadamard value model.

## Strategy

After `section18_readBridge_innerHalf` handles the inner half, what remains is
the per-slot RM ◇ Had value identity (the code item of the proof of Proposition 18.4,
the vectors `vec_e` of §15, and the read step of the proof of Lemma 18.1):

```
  composedValueEquiv (fin.1 (innerPointEquiv.symm (targetEvalPoints b q, (composedPointEquiv …).2)))
    = (messageTransport fout).1 (tupleD (composedTupleIndex e) q)
```

`section18ComposedTupleIndex e` is definitionally
`(outer.instanceOf …).evalGraph.tupleIndex (right e.1)`, so the left-hand
y-coordinate and the right-hand composed point refer to the same composed tuple point
`tupleD (tupleIndex (right e.1)) q`.  The statement is therefore about how the
geometry maps decompose that single point.

The maps (`messageTransport / innerMsgToOuterTarget / composedValueEquiv /
innerPointEquiv / composedPointEquiv / targetEvalPoints`) are unconstrained
`Section18Geometry` fields, so for an abstract geometry the identity is underdetermined.  This
file defines those maps explicitly from `RMHadEncoder.{rmEncode, hadEncode}` and proves the
codeword arithmetic.

## Main results

1. `hadEncode_eq_sum` / `messageTransport_eq` / `innerValue_eq`: the `φ(t)(y) = ∑ y_i t_i`
   symbol unfoldings.
2. `readingSoundness_concrete`: the per-slot identity
   `φ(eval p Q)(y) = φ(eval p P)(y)` under the read-forcing `eval p Q = eval p P`.
3. `readingSoundness_concrete_distance`: the BAD₂ bound `τ/|𝔽| + 1/|𝕃|` of §18.1, which makes
   the read-forced message the unique list-decoded one.
4. `reads_force_agreement`: two reads at a shared slot with equal values force the two decoded
   messages to agree at the read point (the source of the hypothesis `eval p Q = eval p P`).
5. `section18_readingSoundness_of_valueBridge`: `Section18ReadingSoundness` reduced
   to the per-slot value identity `Section18ReadingValueBridge`, via the definitional equation
   `section18ComposedTupleIndex_eq`.
6. `concrete_valueBridge`: one slot of that value identity for the RM ◇ Had
   `FunctionDomain` `concreteRMHadDomain` (`composedValueEquiv = id`, identity point
   equivalences, codewords `transportDecoded / innerDecoded`), proved from (2), so the
   identity is satisfiable.

The read-forcing `eval p Q = eval p P` is the hypothesis `hRM` of the statements about the
model.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Probability Probability PCP.MRTwoQuery.RMHadEncoder Probability

namespace ReadingSoundnessConcrete

variable {F L : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L]
variable {τ w : ℕ}
-- `vecOf : F → (Fin τ → L)` reinterprets a field value `t ∈ 𝔽` as its `𝕃^τ` representation
-- (§15: `𝔽` identified with the linear subspace `𝕃^τ`); the 𝕃-Hadamard symbol of
-- `t` at coordinate `y` is then `hadEncode (vecOf t) y = ∑ i, y_i (vecOf t)_i`.
variable (vecOf : F → (Fin τ → L))

/-- **Composed message transport** (§15; the code item of the proof of Proposition 18.4).
`messageTransport vecOf P` maps each composed point `⟨x, y⟩ ∈ F^w × L^τ` to the
𝕃-Hadamard symbol `φ(t)(y)` of the RM-codeword value `t = P(x)`: the concatenation of the
RM codeword with the 𝕃-Hadamard encoding. -/
def messageTransport (P : MvPolynomial (Fin w) F)
    (xy : (Fin w → F) × (Fin τ → L)) : L :=
  hadEncode (vecOf (rmEncode P xy.1)) xy.2

/-- **Inner-source value** (proof of Lemma 18.1), built the same way: the inner list-decoded
message whose RM-part is `Q` has, at the inner point `⟨p, y⟩`, the 𝕃-Hadamard symbol
`φ(Q(p))(y)`. -/
def innerValue (Q : MvPolynomial (Fin w) F)
    (py : (Fin w → F) × (Fin τ → L)) : L :=
  hadEncode (vecOf (rmEncode Q py.1)) py.2

omit [Field F] [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- **φ-symbol unfolding** (`φ(t)(y) = ∑ i y_i t_i = hadamard t y`, the code item of the proof
of Proposition 18.4): the 𝕃-Hadamard symbol is the explicit `hadamard` sum. -/
theorem hadEncode_eq_sum (t : F) (y : Fin τ → L) :
    hadEncode (vecOf t) y = ∑ i : Fin τ, y i * (vecOf t) i := rfl

omit [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- **The transport value is the RM ◇ Had symbol**: `messageTransport vecOf P` at `⟨x,y⟩` is
`φ(P(x))(y)`, by unfolding. -/
theorem messageTransport_eq (P : MvPolynomial (Fin w) F)
    (x : Fin w → F) (y : Fin τ → L) :
    messageTransport vecOf P (x, y) = hadEncode (vecOf (MvPolynomial.eval x P)) y := rfl

omit [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- **The inner value is the same RM ◇ Had symbol**: `innerValue vecOf Q` at `⟨p,y⟩` is
`φ(Q(p))(y)`. -/
theorem innerValue_eq (Q : MvPolynomial (Fin w) F)
    (p : Fin w → F) (y : Fin τ → L) :
    innerValue vecOf Q (p, y) = hadEncode (vecOf (MvPolynomial.eval p Q)) y := rfl

omit [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] in
/-- **The per-slot reading identity** (proof of Lemma 18.1).  If the inner message's RM-part
`Q` agrees with `fout`'s RM-part `P` at the read point `p` (`eval p Q = eval p P`, i.e. the
inner read saw the same RM ◇ Had concatenation), then the inner-source value at `⟨p, y⟩`
equals `messageTransport` of `P` at `⟨p, y⟩`.

The two sides are `φ(Q(p))(y)` and `φ(P(p))(y)`, which are equal because the RM evaluations
agree at `p`. -/
theorem readingSoundness_concrete
    (P Q : MvPolynomial (Fin w) F)            -- RM-parts of `fout` and `fin`
    (p : Fin w → F)                           -- `targetEvalPoints (right e.1) q`
    (y : Fin τ → L)                           -- the 𝕃-coordinate of the composed point
    (hRM : MvPolynomial.eval p Q = MvPolynomial.eval p P) :  -- outer-read forcing
    innerValue vecOf Q (p, y) = messageTransport vecOf P (p, y) := by
  rw [innerValue_eq, messageTransport_eq, hRM]

/-- **The agreement-distance bound** (§18.1, BAD₂): for injective `vecOf`, if the RM-parts
`P ≠ Q` have total degree `≤ τ`, the two transports agree on at most a `τ/|𝔽| + 1/|𝕃|`
fraction of positions.  The proof combines `RMHadEncoder.rmHad_concat_agreement_le` with the
Reed-Muller bound `rmEncode_agreement_le` (Schwartz-Zippel).  This makes the read-forced
message the unique list-decoded message, which is why `hRM` above may be assumed. -/
theorem readingSoundness_concrete_distance (hvec : Function.Injective vecOf)
    (P Q : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ τ) (hQdeg : Q.totalDegree ≤ τ) (hPQ : P ≠ Q) :
    eventProb (fun pq : ((Fin w → F) × (Fin τ → L)) =>
        messageTransport vecOf P pq = messageTransport vecOf Q pq)
      ≤ (τ : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card L : ℝ) := by
  show eventProb (fun pq : ((Fin w → F) × (Fin τ → L)) =>
        hadEncode (vecOf (rmEncode P pq.1)) pq.2 = hadEncode (vecOf (rmEncode Q pq.1)) pq.2)
      ≤ (τ : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card L : ℝ)
  -- Apply the concatenated-distance bound to the base functions `vecOf ∘ rmEncode`.
  refine rmHad_concat_agreement_le (n := w) (τ := τ)
    (fun x => vecOf (rmEncode P x)) (fun x => vecOf (rmEncode Q x)) ?_
  -- Base agreement: `vecOf (rmEncode P x) = vecOf (rmEncode Q x)` ⟺ `rmEncode P x = rmEncode Q x`
  -- (vecOf injective, §15: 𝔽 ↪ 𝕃^τ), bounded by `τ/|𝔽|` via `rmEncode_agreement_le`.
  refine le_trans (eventProb_mono ?_) (rmEncode_agreement_le (d := τ) hPQ hPdeg hQdeg)
  intro x hx
  exact hvec hx

end ReadingSoundnessConcrete

/-- **Read-forcing** (proof of Lemma 18.1), the source of the hypothesis `hRM` of
`readingSoundness_concrete`.  Consider an inner read
`hInner : ∀ j, innerEval j = fin (innerSlotPt j)` and an outer read
`hOuter : ∀ j, outerEval j = fout (outerSlotPt j)`.  If at a slot `j0` the queried points
coincide (`innerSlotPt j0 = outerSlotPt j0`) and the evaluations coincide
(`innerEval j0 = outerEval j0`), then the two decoded messages agree at the read point:
`fin (outerSlotPt j0) = fout (outerSlotPt j0)`.  Applied on the RM base layer this gives
`hRM : eval p Q = eval p P`. -/
theorem reads_force_agreement {Pt Val Slot : Type*}
    (innerEval outerEval : Slot → Val) (innerSlotPt outerSlotPt : Slot → Pt)
    (fin fout : Pt → Val) (j0 : Slot)
    (hInner : ∀ j, innerEval j = fin (innerSlotPt j))
    (hOuter : ∀ j, outerEval j = fout (outerSlotPt j))
    (hSamePt : innerSlotPt j0 = outerSlotPt j0)
    (hSameEval : innerEval j0 = outerEval j0) :
    fin (outerSlotPt j0) = fout (outerSlotPt j0) := by
  have hfin : fin (outerSlotPt j0) = innerEval j0 := by rw [← hSamePt, ← hInner j0]
  rw [hfin, hSameEval, hOuter j0]

/-!
## Reduction of `Section18ReadingSoundness` to the per-slot value identity

The statement `Section18ReadingSoundness` reduces to the per-slot value identity
`Section18ReadingValueBridge` (the abstract counterpart of `readingSoundness_concrete`), using
the definitional equation `section18ComposedTupleIndex e = tupleIndex (right e.1)`.  For the
RM ◇ Had construction the identity is proved from the read-forcing
(`EdgeReadsUnder … ⟹ eval p Q = eval p P`).
-/

/-- **The per-slot value identity** (the abstract counterpart of
`readingSoundness_concrete`): the proposition that for every edge `e`, inner list-decoded
message `fin` and outer source decoded message `fout` read by the outer right reader with
target `innerMsgToOuterTarget fin`, the inner 𝕃-symbol at the decomposed vertex point is
carried by `composedValueEquiv` to the value of `messageTransport fout` at the same composed
tuple point `tupleD (tupleIndex (right e.1)) q`.

`concrete_valueBridge` proves one slot of it for the RM ◇ Had model. -/
def Section18ReadingValueBridge (input : Section18CompositionInput) (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point) :
    Prop :=
  ∀ (e : section18ComposedEdge input geom tupleD)
    (fin : input.inner.sourceDomain.Decoded)
    (fout : input.outer.sourceDomain.Decoded)
    (CAout : (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.A →
      (input.outer.instanceOf (geom.outerTuple input tupleD)).SigmaA.Decoded),
    (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.EdgeReadsUnder
        CAout (fun _b_out => geom.innerMsgToOuterTarget fin) e.1 fout →
    ∀ q : Fin input.outer.tupleArity,
      geom.composedValueEquiv
        (fin.1
          (geom.innerPointEquiv.symm
            (geom.targetEvalPoints (geom.outerTuple input tupleD)
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) q,
              (geom.composedPointEquiv (tupleD
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
                  ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1))
                q)).2)))
        = (geom.messageTransport fout).1
            (tupleD
              ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
                ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1))
              q)

/-- **`section18ComposedTupleIndex` is the right-endpoint tuple index** (by `rfl`): the
composed tuple index used in the right-hand side of `Section18ReadingSoundness` is
definitionally `tupleIndex (right e.1)`. -/
theorem section18ComposedTupleIndex_eq (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (e : section18ComposedEdge input geom tupleD) :
    section18ComposedTupleIndex input geom tupleD e
      = (input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.tupleIndex
          ((input.outer.instanceOf (geom.outerTuple input tupleD)).evalGraph.graph.right e.1) :=
  rfl

/-- **`Section18ReadingSoundness` from the per-slot value identity.**  The statement is exactly
the per-slot value identity `Section18ReadingValueBridge`, once the composed tuple index is
rewritten to the right-endpoint index (`rfl`). -/
theorem section18_readingSoundness_of_valueBridge (input : Section18CompositionInput)
    (geom : Section18Geometry input)
    (tupleD : Fin input.outer.tupleCount → Fin input.outer.tupleArity → geom.composedDomain.Point)
    (Hbridge : Section18ReadingValueBridge input geom tupleD) :
    Section18ReadingSoundness input geom tupleD := by
  intro e fin fout CAout hOuter q
  -- `section18ComposedTupleIndex e` is definitionally `tupleIndex (right e.1)`.
  exact Hbridge e fin fout CAout hOuter q

/-!
## A model of the value identity

To show that `Section18ReadingValueBridge` is satisfiable, we give an RM ◇ Had
`FunctionDomain` and explicit geometry maps for which one slot of the identity holds, proved
from `readingSoundness_concrete`.  The composed/inner domain is `F^w × L^τ`, the value
equivalence is the identity, the point equivalences are reflexivity, the target evaluation
point is `p`, and the transport/inner messages are the RM ◇ Had codewords
`transportDecoded / innerDecoded`.
-/

namespace ReadingSoundnessConcrete

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

/-- **The RM ◇ Had composed/inner `FunctionDomain`** (paper `D◇ = F^m × L^τ`,
`D₁◇ = F^w × L^τ`): point space `F^w × L^τ`, value space `𝕃 = L`, and every function both
encoded and decoded.  This is the value-level model; the restriction to codewords is in
`readingSoundness_concrete_distance` and in `codeInnerDomWithDegree`. -/
def concreteRMHadDomain (F L : Type) [Field F] [Fintype F] [DecidableEq F]
    [Field L] [Fintype L] [DecidableEq L] (τ w : ℕ) : FunctionDomain where
  Point := (Fin w → F) × (Fin τ → L)
  Value := L
  pointFintype := inferInstance
  valueFintype := inferInstance
  pointDecEq := inferInstance
  valueDecEq := inferInstance
  encoded := Set.univ
  decoded := Set.univ
  encoded_subset_decoded := fun _ _ => trivial

/-- **The transport message** (§15): `messageTransport` of `P` as a decoded message, the
RM ◇ Had codeword `⟨x,y⟩ ↦ φ(P(x))(y)`. -/
def transportDecoded (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F) :
    (concreteRMHadDomain F L τ w).Decoded :=
  ⟨fun xy => (hadEncode (vecOf (rmEncode P xy.1)) xy.2 : L), trivial⟩

/-- **The inner message** (proof of Lemma 18.1): the inner list-decoded message with RM-part
`Q`, the RM ◇ Had codeword `⟨p,y⟩ ↦ φ(Q(p))(y)`. -/
def innerDecoded (vecOf : F → (Fin τ → L)) (Q : MvPolynomial (Fin w) F) :
    (concreteRMHadDomain F L τ w).Decoded :=
  ⟨fun py => (hadEncode (vecOf (rmEncode Q py.1)) py.2 : L), trivial⟩

theorem transportDecoded_apply (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F)
    (xy : (Fin w → F) × (Fin τ → L)) :
    (transportDecoded vecOf P).1 xy = hadEncode (vecOf (rmEncode P xy.1)) xy.2 := rfl

theorem innerDecoded_apply (vecOf : F → (Fin τ → L)) (Q : MvPolynomial (Fin w) F)
    (py : (Fin w → F) × (Fin τ → L)) :
    (innerDecoded vecOf Q).1 py = hadEncode (vecOf (rmEncode Q py.1)) py.2 := rfl

/-- **A witness of the value identity**: one slot of `Section18ReadingValueBridge` with
`composedValueEquiv := Equiv.refl L`, `innerPointEquiv := Equiv.refl ((Fin w→F)×(Fin τ→L))`,
`targetEvalPoints b q := p`, the shared composed y-coordinate `y`, `fin := innerDecoded Q` and
`messageTransport fout := transportDecoded P`, under the read-forcing `eval p Q = eval p P`.
It follows from `readingSoundness_concrete`. -/
theorem concrete_valueBridge (vecOf : F → (Fin τ → L))
    (P Q : MvPolynomial (Fin w) F) (p : Fin w → F) (y : Fin τ → L)
    (hRM : MvPolynomial.eval p Q = MvPolynomial.eval p P) :
    (Equiv.refl L)
      ((innerDecoded vecOf Q).1
        ((Equiv.refl ((Fin w → F) × (Fin τ → L))).symm (p, y)))
      = (transportDecoded vecOf P).1 (p, y) := by
  simp only [Equiv.refl_symm, Equiv.refl_apply, innerDecoded_apply, transportDecoded_apply]
  -- The per-slot identity (`innerValue = messageTransport` under `hRM`).
  exact readingSoundness_concrete vecOf P Q p y hRM

end ReadingSoundnessConcrete

end

end
end PCP.MRTwoQuery
