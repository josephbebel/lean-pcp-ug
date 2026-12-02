import PCP.MRTwoQuery.Section18.InnerRMHad.TransportCore

/-!
# RM ◇ Had inner domain: transport and satisfaction lemmas

Transport and satisfaction lemmas for the Reed-Muller ◇ Hadamard inner domain of §15 and §18 of
Moshkovitz–Raz, "Two Query PCP with Sub-Constant Error".  For an honest codeword (the RM ◇ Had
encoding of a polynomial `P`) and a satisfied outer edge,
`honestPolynomial_transport_satisfaction_alignment_withDegree` and
`honestEdge_reading_transport_satisfaction_withDegree` align the inner codewords, the message
transport to and from the outer Reed-Muller domain, and the Hadamard values at satisfaction-tree
nodes.  For arbitrary decoded messages, `decodedRMHad_extensionality_and_outerTransfer_withDegree`
characterizes equality through the extracted RM polynomials, and
`decodedRMHad_distance_outerTransfer_package_withDegree` gives the BAD₂ agreement bounds.  The
last sections give the relative-distance bound `inner_code_relative_distance_faithful` on the
code-restricted domain, the per-point consistency identities of Lemma 18.1, the random-point
regularity facts `randomPoint_regular_singleton` and `randomPoint_regular_of_equiv`, and the
proposition `InnerSoundnessUniformBound` recording the shape of the inner soundness bound.

The *outside transfer* is `innerMsgToOuterTargetDecodedWithDegree`, which sends a decoded
RM ◇ Had message to the Reed-Muller message of its extracted polynomial.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open Probability PCP.MRTwoQuery.RMHadEncoder Probability PCP.MRTwoQuery.ReadingSoundnessConcrete Probability PCP.MRTwoQuery.EncodeMapsM2 Probability

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

/-- Evaluation table of the polynomial extracted from the honest RM-Had transport of `P`:
it coincides with the evaluation table of `P` itself. -/
theorem codeTransportDecodedWithDegree_extract_eval (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) (x : Fin w → F) :
    MvPolynomial.eval x
        (extractRMHadPolynomialWithDegree vecOf
          (codeTransportDecodedWithDegree degree w vecOf P hPdeg)) =
      MvPolynomial.eval x P :=
  extractRMHadPolynomial_eval_eq_of_codeTransportDecoded_eq degree w vecOf hvec
    (codeTransportDecodedWithDegree degree w vecOf P hPdeg) P hPdeg rfl x

/-- Evaluation table of the polynomial extracted from the honest RM codeword of `P`:
it coincides with the evaluation table of `P` itself. -/
theorem rmCodeDecodedWithDegree_extract_eval (degree w : ℕ)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree) (x : Fin w → F) :
    MvPolynomial.eval x
        (extractRMPolynomialWithDegree (rmCodeDecodedWithDegree degree w P hPdeg)) =
      MvPolynomial.eval x P :=
  extractRMPolynomial_eval_eq_of_rmCodeDecoded_eq degree w
    (rmCodeDecodedWithDegree degree w P hPdeg) P hPdeg rfl x

/-- The decoded left inner codeword is the honest RM-Had transport of its polynomial. -/
theorem innerLeftCodewordWithDegree_decoded_eq (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (P : MvPolynomial (Fin w) F)
    (hPdeg : P.totalDegree ≤ degree) :
    FunctionDomain.encodedToDecoded
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerLeftCodewordWithDegree degree w vecOf P hPdeg) =
      codeTransportDecodedWithDegree degree w vecOf P hPdeg := by
  apply Subtype.ext
  funext xy
  rfl

/-- The decoded right inner codeword is the honest RM-Had transport of its polynomial. -/
theorem innerRightCodewordWithDegree_decoded_eq (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (Q : MvPolynomial (Fin w) F)
    (hQdeg : Q.totalDegree ≤ degree) :
    FunctionDomain.encodedToDecoded
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
        (innerRightCodewordWithDegree degree w vecOf Q hQdeg) =
      codeTransportDecodedWithDegree degree w vecOf Q hQdeg := by
  apply Subtype.ext
  funext xy
  rfl

/-- A read-forced outer message transports onto the honest RM-Had codeword of the
projected left polynomial. -/
theorem messageTransport_read_eq_codeTransport_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (Pleft Pread : MvPolynomial (Fin w) F)
    (hLeftDeg : Pleft.totalDegree ≤ degree) (hReadDeg : Pread.totalDegree ≤ degree)
    (hRead : ∀ p : Fin w → F, MvPolynomial.eval p Pleft = MvPolynomial.eval p Pread) :
    messageTransportDecodedWithDegree degree w vecOf
        (rmCodeDecodedWithDegree degree w Pread hReadDeg) =
      codeTransportDecodedWithDegree degree w vecOf Pleft hLeftDeg := by
  rw [messageTransportDecodedWithDegree_rmCodeDecoded degree w vecOf Pread hReadDeg]
  apply Subtype.ext
  funext xy
  change
    hadEncode (vecOf (MvPolynomial.eval xy.1 Pread)) xy.2 =
      hadEncode (vecOf (MvPolynomial.eval xy.1 Pleft)) xy.2
  rw [← hRead xy.1]

/-- Code-coordinate algebra for an honest RM polynomial of degree `≤ d'`.

For `P` of degree `≤ d'`, let `fin` be its RM ◇ Had codeword and `fout` its RM codeword.  Then
the polynomials extracted from `fin` and `fout` have the evaluation table of `P`, the message
transport sends `fout` to `fin` and the outside transfer sends `fin` back to `fout`, `fin`
agrees pointwise with the transport of `fout`, and the values of `fin` at the satisfaction
nodes are the Hadamard queries `hadamardNodeValueWithDegree` of `P` along the path-point map.
The only step that is not definitional is the outside transfer, which recovers the RM value
from all Hadamard coordinates using injectivity of `vecOf : F → L^τ`. -/
theorem honestPolynomial_transport_satisfaction_alignment_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (P : MvPolynomial (Fin w) F) (hPdeg : P.totalDegree ≤ degree)
    {Node : Type*} (pointOf : Node → (Fin w → F)) (queryOf : Node → (Fin τ → L)) :
    let fin :
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
      codeTransportDecodedWithDegree degree w vecOf P hPdeg
    let fout : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
      rmCodeDecodedWithDegree degree w P hPdeg
    (∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf fin) =
          MvPolynomial.eval x P) ∧
      (∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMPolynomialWithDegree fout) =
          MvPolynomial.eval x P) ∧
      messageTransportDecodedWithDegree degree w vecOf fout = fin ∧
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf fin = fout ∧
      (∀ (p : Fin w → F) (y : Fin τ → L),
        fin.1 (p, y) =
          (messageTransportDecodedWithDegree degree w vecOf fout).1 (p, y)) ∧
      ∃ nodeVal : Node → L,
        (∀ node : Node, fin.1 (pointOf node, queryOf node) = nodeVal node) ∧
          ∀ node : Node,
            nodeVal node =
              hadamardNodeValueWithDegree vecOf P pointOf (queryOf node) node := by
  dsimp
  let fin :
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
    codeTransportDecodedWithDegree degree w vecOf P hPdeg
  let fout : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
    rmCodeDecodedWithDegree degree w P hPdeg
  have hInnerEval :
      ∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf fin) =
          MvPolynomial.eval x P :=
    codeTransportDecodedWithDegree_extract_eval degree w vecOf hvec P hPdeg
  have hOuterEval :
      ∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMPolynomialWithDegree fout) =
          MvPolynomial.eval x P :=
    rmCodeDecodedWithDegree_extract_eval degree w P hPdeg
  have hMessageTransport :
      messageTransportDecodedWithDegree degree w vecOf fout = fin :=
    messageTransportDecodedWithDegree_rmCodeDecoded degree w vecOf P hPdeg
  have hOuterTarget :
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf fin = fout :=
    innerMsgToOuterTargetDecodedWithDegree_codeTransportDecoded degree w vecOf hvec
      P hPdeg
  have hPointwiseReading :
      ∀ (p : Fin w → F) (y : Fin τ → L),
        fin.1 (p, y) =
          (messageTransportDecodedWithDegree degree w vecOf fout).1 (p, y) := by
    intro p y
    rw [hMessageTransport]
  have hNodeAssignment :
      ∃ nodeVal : Node → L,
        (∀ node : Node, fin.1 (pointOf node, queryOf node) = nodeVal node) ∧
          ∀ node : Node,
            nodeVal node =
              hadamardNodeValueWithDegree vecOf P pointOf (queryOf node) node := by
    refine
      ⟨fun node => hadamardNodeValueWithDegree vecOf P pointOf (queryOf node) node, ?_, ?_⟩
    · intro node
      change
        (codeTransportDecodedWithDegree degree w vecOf P hPdeg).1
            (pointOf node, queryOf node) =
          hadamardNodeValueWithDegree vecOf P pointOf (queryOf node) node
      rfl
    · intro node
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hInnerEval
  · exact hOuterEval
  · exact hMessageTransport
  · exact hOuterTarget
  · exact hPointwiseReading
  · exact hNodeAssignment

/-- Full §18 codeword transport for one satisfied outer edge and one read-forced
outer message.

The theorem keeps the three polynomial roles separate.  `Pleft` is the projected left
polynomial used to build the inner left RM-Hadamard codeword, `Pright` is the right-vertex
polynomial, and `Pread` is the outer decoded message that is transported into the inner
alphabet.  The edge-satisfaction hypothesis `hEdge` proves left/right inner-codeword
consistency.  The read-forcing hypothesis `hRead` proves pointwise equality with the
transported outer message.  The remaining conclusions assemble the outside transfer back to
the RM target and the path-node Hadamard assignment used by §18 satisfaction consistency. -/
theorem honestEdge_reading_transport_satisfaction_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (Pleft Pright Pread : MvPolynomial (Fin w) F)
    (hLeftDeg : Pleft.totalDegree ≤ degree)
    (hRightDeg : Pright.totalDegree ≤ degree)
    (hReadDeg : Pread.totalDegree ≤ degree)
    (hEdge : Pleft = Pright)
    (hRead : ∀ p : Fin w → F, MvPolynomial.eval p Pleft = MvPolynomial.eval p Pread)
    {Node : Type*} (pointOf : Node → (Fin w → F)) (queryOf : Node → (Fin τ → L)) :
    let codeDom : FunctionDomain :=
      codeInnerDomWithDegree (F := F) (L := L) degree w vecOf
    let rmDom : FunctionDomain :=
      rmCodeDomWithDegree (F := F) degree w
    let leftEnc : codeDom.Encoded :=
      innerLeftCodewordWithDegree degree w vecOf Pleft hLeftDeg
    let rightEnc : codeDom.Encoded :=
      innerRightCodewordWithDegree degree w vecOf Pright hRightDeg
    let leftDec : codeDom.Decoded :=
      FunctionDomain.encodedToDecoded codeDom leftEnc
    let rightDec : codeDom.Decoded :=
      FunctionDomain.encodedToDecoded codeDom rightEnc
    let readOuter : rmDom.Decoded :=
      rmCodeDecodedWithDegree degree w Pread hReadDeg
    let leftTarget : rmDom.Decoded :=
      rmCodeDecodedWithDegree degree w Pleft hLeftDeg
    leftEnc = rightEnc ∧
      leftDec = rightDec ∧
      (∀ (p : Fin w → F) (y : Fin τ → L),
        leftDec.1 (p, y) = rightDec.1 (p, y)) ∧
      (∀ (p : Fin w → F) (y : Fin τ → L),
        leftDec.1 (p, y) =
          (messageTransportDecodedWithDegree degree w vecOf readOuter).1 (p, y)) ∧
      messageTransportDecodedWithDegree degree w vecOf readOuter = leftDec ∧
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf leftDec = leftTarget ∧
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf rightDec = leftTarget ∧
      (∀ x : Fin w → F,
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf leftDec).1 x =
          MvPolynomial.eval x Pleft) ∧
      (∀ node : Node,
        leftDec.1 (pointOf node, queryOf node) =
          hadamardNodeValueWithDegree vecOf Pleft pointOf (queryOf node) node) ∧
      ∃ nodeVal : Node → L,
        (∀ node : Node, leftDec.1 (pointOf node, queryOf node) = nodeVal node) ∧
          ∀ node : Node,
            nodeVal node =
              hadamardNodeValueWithDegree vecOf Pleft pointOf (queryOf node) node := by
  dsimp
  let codeDom : FunctionDomain :=
    codeInnerDomWithDegree (F := F) (L := L) degree w vecOf
  let rmDom : FunctionDomain :=
    rmCodeDomWithDegree (F := F) degree w
  let leftEnc : codeDom.Encoded :=
    innerLeftCodewordWithDegree degree w vecOf Pleft hLeftDeg
  let rightEnc : codeDom.Encoded :=
    innerRightCodewordWithDegree degree w vecOf Pright hRightDeg
  let leftDec : codeDom.Decoded :=
    FunctionDomain.encodedToDecoded codeDom leftEnc
  let rightDec : codeDom.Decoded :=
    FunctionDomain.encodedToDecoded codeDom rightEnc
  let readOuter : rmDom.Decoded :=
    rmCodeDecodedWithDegree degree w Pread hReadDeg
  let leftTarget : rmDom.Decoded :=
    rmCodeDecodedWithDegree degree w Pleft hLeftDeg
  have hLeftDecCode :
      leftDec = codeTransportDecodedWithDegree degree w vecOf Pleft hLeftDeg :=
    innerLeftCodewordWithDegree_decoded_eq degree w vecOf Pleft hLeftDeg
  have hRightDecCode :
      rightDec = codeTransportDecodedWithDegree degree w vecOf Pright hRightDeg :=
    innerRightCodewordWithDegree_decoded_eq degree w vecOf Pright hRightDeg
  have hReadOuterEval :
      ∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMPolynomialWithDegree readOuter) =
          MvPolynomial.eval x Pread :=
    rmCodeDecodedWithDegree_extract_eval degree w Pread hReadDeg
  have hLeftExtractEval :
      ∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf leftDec) =
          MvPolynomial.eval x Pleft := by
    intro x
    rw [hLeftDecCode]
    exact codeTransportDecodedWithDegree_extract_eval degree w vecOf hvec Pleft hLeftDeg x
  have hRightExtractEval :
      ∀ x : Fin w → F,
        MvPolynomial.eval x (extractRMHadPolynomialWithDegree vecOf rightDec) =
          MvPolynomial.eval x Pright := by
    intro x
    rw [hRightDecCode]
    exact codeTransportDecodedWithDegree_extract_eval degree w vecOf hvec Pright hRightDeg x
  have hLeftEncRight :
      leftEnc = rightEnc := by
    change
      innerLeftCodewordWithDegree degree w vecOf Pleft hLeftDeg =
        innerRightCodewordWithDegree degree w vecOf Pright hRightDeg
    exact
      innerCodeword_consistency_withDegree degree w vecOf
        Pleft Pright hLeftDeg hRightDeg hEdge
  have hLeftDecRight :
      leftDec = rightDec := by
    change
      FunctionDomain.encodedToDecoded codeDom leftEnc =
        FunctionDomain.encodedToDecoded codeDom rightEnc
    rw [hLeftEncRight]
  have hLeftRightPointwise :
      ∀ (p : Fin w → F) (y : Fin τ → L),
        leftDec.1 (p, y) = rightDec.1 (p, y) := by
    intro p y
    rw [hLeftDecRight]
  have hReadTransportCode :
      messageTransportDecodedWithDegree degree w vecOf readOuter =
        codeTransportDecodedWithDegree degree w vecOf Pread hReadDeg :=
    messageTransportDecodedWithDegree_rmCodeDecoded degree w vecOf Pread hReadDeg
  have hReadingPointwise :
      ∀ (p : Fin w → F) (y : Fin τ → L),
        leftDec.1 (p, y) =
          (messageTransportDecodedWithDegree degree w vecOf readOuter).1 (p, y) := by
    intro p y
    rw [hLeftDecCode, hReadTransportCode]
    exact
      reading_consistency_withDegree degree w vecOf
        Pread Pleft hReadDeg hLeftDeg p y (hRead p)
  have hReadTransportLeft :
      messageTransportDecodedWithDegree degree w vecOf readOuter = leftDec := by
    rw [hLeftDecCode]
    exact
      messageTransport_read_eq_codeTransport_withDegree degree w vecOf Pleft Pread
        hLeftDeg hReadDeg hRead
  have hLeftOuterTarget :
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf leftDec = leftTarget := by
    rw [hLeftDecCode]
    change
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf
          (codeTransportDecodedWithDegree degree w vecOf Pleft hLeftDeg) =
        rmCodeDecodedWithDegree degree w Pleft hLeftDeg
    exact
      innerMsgToOuterTargetDecodedWithDegree_codeTransportDecoded
        degree w vecOf hvec Pleft hLeftDeg
  have hRightOuterTarget :
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf rightDec = leftTarget := by
    rw [← hLeftDecRight]
    exact hLeftOuterTarget
  have hLeftOuterTargetPoint :
      ∀ x : Fin w → F,
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf leftDec).1 x =
          MvPolynomial.eval x Pleft := by
    intro x
    rw [hLeftOuterTarget]
    change (rmCodeDecodedWithDegree degree w Pleft hLeftDeg).1 x =
      MvPolynomial.eval x Pleft
    rfl
  have hNodePoint :
      ∀ node : Node,
        leftDec.1 (pointOf node, queryOf node) =
          hadamardNodeValueWithDegree vecOf Pleft pointOf (queryOf node) node := by
    intro node
    rw [hLeftDecCode]
    exact
      satisfaction_consistency_withDegree degree w vecOf Pleft hLeftDeg
        pointOf (queryOf node) node
  have hNodeAssignment :
      ∃ nodeVal : Node → L,
        (∀ node : Node, leftDec.1 (pointOf node, queryOf node) = nodeVal node) ∧
          ∀ node : Node,
            nodeVal node =
              hadamardNodeValueWithDegree vecOf Pleft pointOf (queryOf node) node := by
    refine
      ⟨fun node => hadamardNodeValueWithDegree vecOf Pleft pointOf (queryOf node) node,
        ?_, ?_⟩
    · intro node
      exact hNodePoint node
    · intro node
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hLeftEncRight
  · exact hLeftDecRight
  · exact hLeftRightPointwise
  · exact hReadingPointwise
  · exact hReadTransportLeft
  · exact hLeftOuterTarget
  · exact hRightOuterTarget
  · exact hLeftOuterTargetPoint
  · exact hNodePoint
  · exact hNodeAssignment

/-! ### Decoded RM ◇ Had extensionality lemmas

The steps of `decodedRMHad_extensionality_and_outerTransfer_withDegree` and
`decodedRMHad_distance_outerTransfer_package_withDegree`, stated in terms of the extracted
polynomials. -/

/-- Symbol readout of a decoded RM-Hadamard message via its extracted RM polynomial. -/
theorem decodedRMHad_symbols_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) (y : Fin τ → L) :
    f.1 (p, y) =
      hadEncode
        (vecOf (MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f))) y := by
  rw [extractRMHadPolynomialWithDegree_eq vecOf f]
  rfl

/-- Fiber-wise symbol agreement forces extracted-RM-value agreement: read the basis
Hadamard coordinates and use injectivity of `vecOf`. -/
theorem decodedRMHad_fiber_agreement_to_eval_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F)
    (hall : ∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y)) :
    MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  apply hvec
  funext i
  have hbasis :
      f.1 (p, Codes.Hadamard.basisVector (K := L) i) =
        g.1 (p, Codes.Hadamard.basisVector (K := L) i) :=
    hall (Codes.Hadamard.basisVector (K := L) i)
  rw [decodedRMHad_symbols_withDegree degree w vecOf f p
      (Codes.Hadamard.basisVector (K := L) i),
    decodedRMHad_symbols_withDegree degree w vecOf g p
      (Codes.Hadamard.basisVector (K := L) i)] at hbasis
  change
      hadEncode
          (vecOf ((MvPolynomial.eval p) (extractRMHadPolynomialWithDegree vecOf f)))
          (Codes.Hadamard.basisVector (K := L) i) =
        hadEncode
          (vecOf ((MvPolynomial.eval p) (extractRMHadPolynomialWithDegree vecOf g)))
          (Codes.Hadamard.basisVector (K := L) i) at hbasis
  simpa [ProjCoreConcrete.hadEncode_basis_eq] using hbasis

/-- Extracted-RM-value agreement forces fiber-wise symbol agreement (Hadamard-encoding
congruence). -/
theorem decodedRMHad_eval_to_fiber_agreement_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F)
    (hbase :
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g))
    (y : Fin τ → L) :
    f.1 (p, y) = g.1 (p, y) := by
  rw [decodedRMHad_symbols_withDegree degree w vecOf f p y,
    decodedRMHad_symbols_withDegree degree w vecOf g p y, hbase]

/-- Fiber-wise symbol agreement is equivalent to extracted-RM-value agreement. -/
theorem decodedRMHad_fiber_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) :
    (∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y)) ↔
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro hall
    exact decodedRMHad_fiber_agreement_to_eval_withDegree degree w vecOf hvec f g p hall
  · intro hbase
    exact decodedRMHad_eval_to_fiber_agreement_withDegree degree w vecOf f g p hbase

/-- Fiber-wise symbol disagreement is equivalent to extracted-RM-value disagreement. -/
theorem decodedRMHad_fiberDiff_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) :
    (∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y)) ↔
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) ≠
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro hsymbol hbase
    obtain ⟨y, hy⟩ := hsymbol
    exact hy (decodedRMHad_eval_to_fiber_agreement_withDegree degree w vecOf f g p hbase y)
  · intro hbase
    by_contra hnone
    apply hbase
    apply decodedRMHad_fiber_agreement_to_eval_withDegree degree w vecOf hvec f g p
    intro y
    by_contra hy
    exact hnone ⟨y, hy⟩

/-- Global symbol agreement is equivalent to global extracted-RM-value agreement. -/
theorem decodedRMHad_allSymbols_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    (∀ xy : (Fin w → F) × (Fin τ → L), f.1 xy = g.1 xy) ↔
      ∀ p : Fin w → F,
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro hall p
    apply decodedRMHad_fiber_agreement_to_eval_withDegree degree w vecOf hvec f g p
    intro y
    exact hall (p, y)
  · intro hbase xy
    exact decodedRMHad_eval_to_fiber_agreement_withDegree degree w vecOf f g
      xy.1 (hbase xy.1) xy.2

/-- Decoded-message equality is equivalent to global extracted-RM-value agreement. -/
theorem decodedRMHad_eq_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    f = g ↔
      ∀ p : Fin w → F,
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro hfg
    apply (decodedRMHad_allSymbols_iff_withDegree degree w vecOf hvec f g).mp
    intro xy
    rw [hfg]
  · intro hbase
    apply Subtype.ext
    funext xy
    exact (decodedRMHad_allSymbols_iff_withDegree degree w vecOf hvec f g).mpr hbase xy

/-- Outside-target equality is equivalent to global extracted-RM-value agreement. -/
theorem decodedRMHad_target_eq_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    innerMsgToOuterTargetDecodedWithDegree degree w vecOf f =
        innerMsgToOuterTargetDecodedWithDegree degree w vecOf g ↔
      ∀ p : Fin w → F,
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro htarget p
    have hpoint :
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p =
          (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p := by
      rw [htarget]
    rw [innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf f p,
      innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf g p] at hpoint
    exact hpoint
  · intro hbase
    apply Subtype.ext
    funext p
    rw [innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf f p,
      innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf g p, hbase p]

/-- The outside transfer preserves and reflects decoded-message equality. -/
theorem decodedRMHad_target_eq_iff_eq_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    innerMsgToOuterTargetDecodedWithDegree degree w vecOf f =
        innerMsgToOuterTargetDecodedWithDegree degree w vecOf g ↔
      f = g := by
  constructor
  · intro htarget
    exact (decodedRMHad_eq_iff_withDegree degree w vecOf hvec f g).mpr
      ((decodedRMHad_target_eq_iff_withDegree degree w vecOf f g).mp htarget)
  · intro hfg
    exact (decodedRMHad_target_eq_iff_withDegree degree w vecOf f g).mpr
      ((decodedRMHad_eq_iff_withDegree degree w vecOf hvec f g).mp hfg)

/-- The outside transfer preserves and reflects decoded-message inequality. -/
theorem decodedRMHad_target_ne_iff_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    innerMsgToOuterTargetDecodedWithDegree degree w vecOf f ≠
        innerMsgToOuterTargetDecodedWithDegree degree w vecOf g ↔
      f ≠ g := by
  constructor
  · intro htargetNe hfg
    exact htargetNe ((decodedRMHad_target_eq_iff_eq_withDegree degree w vecOf hvec f g).mpr hfg)
  · intro hfgNe htarget
    exact hfgNe ((decodedRMHad_target_eq_iff_eq_withDegree degree w vecOf hvec f g).mp htarget)

/-- Decoded-message inequality is equivalent to an explicit RM-point disagreement witness. -/
theorem decodedRMHad_ne_iff_eval_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    f ≠ g ↔
      ∃ p : Fin w → F,
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) ≠
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro hfgNe
    by_contra hnone
    apply hfgNe
    apply (decodedRMHad_eq_iff_withDegree degree w vecOf hvec f g).mpr
    intro p
    by_contra hp
    exact hnone ⟨p, hp⟩
  · intro hbase hfg
    obtain ⟨p, hp⟩ := hbase
    exact hp ((decodedRMHad_eq_iff_withDegree degree w vecOf hvec f g).mp hfg p)

/-- Decoded-message inequality is equivalent to an explicit symbol disagreement witness. -/
theorem decodedRMHad_ne_iff_symbol_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    f ≠ g ↔
      ∃ p : Fin w → F, ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y) := by
  constructor
  · intro hfgNe
    obtain ⟨p, hp⟩ := (decodedRMHad_ne_iff_eval_ne_withDegree degree w vecOf hvec f g).mp hfgNe
    obtain ⟨y, hy⟩ := (decodedRMHad_fiberDiff_iff_withDegree degree w vecOf hvec f g p).mpr hp
    exact ⟨p, y, hy⟩
  · intro hsymbol hfg
    obtain ⟨p, y, hy⟩ := hsymbol
    exact hy (by rw [hfg])

/-- Extensionality and outside-transfer alignment for arbitrary decoded RM ◇ Had messages.

A decoded RM ◇ Had message has an extracted RM polynomial.  Equality of all Hadamard symbols
over a fixed RM point is equivalent to equality of the two extracted RM values at that point:
one direction reads the basis Hadamard coordinates and uses injectivity of `vecOf`, the other
is congruence of the Hadamard encoding.  Consequently two decoded RM ◇ Had messages are equal
iff their extracted RM evaluation tables are, and the outside transfer
`innerMsgToOuterTargetDecodedWithDegree` preserves and reflects equality. -/
theorem decodedRMHad_extensionality_and_outerTransfer_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    let Pf : MvPolynomial (Fin w) F := extractRMHadPolynomialWithDegree vecOf f
    let Pg : MvPolynomial (Fin w) F := extractRMHadPolynomialWithDegree vecOf g
    let targetF : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf f
    let targetG : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf g
    (∀ (p : Fin w → F) (y : Fin τ → L),
        f.1 (p, y) = hadEncode (vecOf (MvPolynomial.eval p Pf)) y) ∧
      (∀ (p : Fin w → F) (y : Fin τ → L),
        g.1 (p, y) = hadEncode (vecOf (MvPolynomial.eval p Pg)) y) ∧
      (∀ p : Fin w → F, targetF.1 p = MvPolynomial.eval p Pf) ∧
      (∀ p : Fin w → F, targetG.1 p = MvPolynomial.eval p Pg) ∧
      (∀ p : Fin w → F,
        (∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y)) ↔
          MvPolynomial.eval p Pf = MvPolynomial.eval p Pg) ∧
      (∀ p : Fin w → F,
        (∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y)) ↔
          MvPolynomial.eval p Pf ≠ MvPolynomial.eval p Pg) ∧
      ((∀ xy : (Fin w → F) × (Fin τ → L), f.1 xy = g.1 xy) ↔
        ∀ p : Fin w → F, MvPolynomial.eval p Pf = MvPolynomial.eval p Pg) ∧
      (f = g ↔
        ∀ p : Fin w → F, MvPolynomial.eval p Pf = MvPolynomial.eval p Pg) ∧
      (targetF = targetG ↔
        ∀ p : Fin w → F, MvPolynomial.eval p Pf = MvPolynomial.eval p Pg) ∧
      (targetF = targetG ↔ f = g) ∧
      (targetF ≠ targetG ↔ f ≠ g) ∧
      (f ≠ g ↔
        ∃ p : Fin w → F, MvPolynomial.eval p Pf ≠ MvPolynomial.eval p Pg) ∧
      (f ≠ g ↔
        ∃ p : Fin w → F, ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y)) := by
  classical
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodedRMHad_symbols_withDegree degree w vecOf f
  · exact decodedRMHad_symbols_withDegree degree w vecOf g
  · exact innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf f
  · exact innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf g
  · exact decodedRMHad_fiber_iff_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_fiberDiff_iff_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_allSymbols_iff_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_eq_iff_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_target_eq_iff_withDegree degree w vecOf f g
  · exact decodedRMHad_target_eq_iff_eq_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_target_ne_iff_ne_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_ne_iff_eval_ne_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_ne_iff_symbol_ne_withDegree degree w vecOf hvec f g

/-! ### Decoded RM ◇ Had distance lemmas

The steps of `decodedRMHad_distance_outerTransfer_package_withDegree`. -/

/-- Outside-target point agreement is equivalent to extracted-RM-value agreement. -/
theorem decodedRMHad_targetPoint_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) :
    (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p =
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p ↔
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  constructor
  · intro htarget
    rw [innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf f p,
      innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf g p] at htarget
    exact htarget
  · intro hbase
    rw [innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf f p,
      innerMsgToOuterTargetDecodedWithDegree_apply degree w vecOf g p, hbase]

/-- Fiber-wise symbol agreement is equivalent to outside-target point agreement. -/
theorem decodedRMHad_fiber_target_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) :
    (∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y)) ↔
      (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p =
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p := by
  constructor
  · intro hall
    exact (decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g p).mpr
      (decodedRMHad_fiber_agreement_to_eval_withDegree degree w vecOf hvec f g p hall)
  · intro htarget
    exact decodedRMHad_eval_to_fiber_agreement_withDegree degree w vecOf f g p
      ((decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g p).mp htarget)

/-- Outside-target point disagreement is equivalent to a symbol disagreement witness. -/
theorem decodedRMHad_targetPointDiff_iff_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (p : Fin w → F) :
    (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p ≠
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p ↔
      ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y) := by
  constructor
  · intro htarget
    by_contra hnone
    apply htarget
    apply (decodedRMHad_fiber_target_iff_withDegree degree w vecOf hvec f g p).mp
    intro y
    by_contra hy
    exact hnone ⟨y, hy⟩
  · intro hsymbol htarget
    obtain ⟨y, hy⟩ := hsymbol
    exact hy
      ((decodedRMHad_fiber_target_iff_withDegree degree w vecOf hvec f g p).mpr htarget y)

/-- Distinct decoded RM-Hadamard messages have distinct extracted RM polynomials. -/
theorem decodedRMHad_extract_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    extractRMHadPolynomialWithDegree vecOf f ≠ extractRMHadPolynomialWithDegree vecOf g := by
  intro hpoly
  apply hfg
  apply Subtype.ext
  funext xy
  cases xy with
  | mk p y =>
      rw [decodedRMHad_symbols_withDegree degree w vecOf f p y,
        decodedRMHad_symbols_withDegree degree w vecOf g p y, hpoly]

/-- Distinct decoded RM-Hadamard messages disagree at some extracted-RM evaluation point. -/
theorem decodedRMHad_eval_exists_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    ∃ p : Fin w → F,
      MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) ≠
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
  by_contra hnone
  apply hfg
  apply Subtype.ext
  funext xy
  cases xy with
  | mk p y =>
      rw [decodedRMHad_symbols_withDegree degree w vecOf f p y,
        decodedRMHad_symbols_withDegree degree w vecOf g p y]
      have hbase :
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
            MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g) := by
        by_contra hbad
        exact hnone ⟨p, hbad⟩
      rw [hbase]

/-- Distinct decoded RM-Hadamard messages disagree at some composed symbol. -/
theorem decodedRMHad_symbol_exists_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    ∃ p : Fin w → F, ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y) := by
  obtain ⟨p, hp⟩ := decodedRMHad_eval_exists_ne_withDegree degree w vecOf f g hfg
  have htarget :
      (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p ≠
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p := by
    intro htg
    exact hp ((decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g p).mp htg)
  exact ⟨p, (decodedRMHad_targetPointDiff_iff_withDegree degree w vecOf hvec f g p).mp htarget⟩

/-- The outside transfer separates distinct decoded RM-Hadamard messages. -/
theorem decodedRMHad_target_ne_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    innerMsgToOuterTargetDecodedWithDegree degree w vecOf f ≠
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf g := by
  intro htarget
  obtain ⟨p, hp⟩ := decodedRMHad_eval_exists_ne_withDegree degree w vecOf f g hfg
  have hpoint :
      (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p =
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p := by
    rw [htarget]
  exact hp ((decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g p).mp hpoint)

/-- Extracted-RM evaluation tables of distinct decoded messages agree on at most
`d'/|F|` of base points. -/
theorem decodedRMHad_eval_agreement_le_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    eventProb (fun p : Fin w → F =>
        MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf f) =
          MvPolynomial.eval p (extractRMHadPolynomialWithDegree vecOf g))
      ≤ (degree : ℝ) / (Fintype.card F : ℝ) := by
  change eventProb (fun p : Fin w → F =>
      rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf f) p =
        rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf g) p)
    ≤ (degree : ℝ) / (Fintype.card F : ℝ)
  exact rmEncode_agreement_le (d := degree)
    (decodedRMHad_extract_ne_withDegree degree w vecOf f g hfg)
    (extractRMHadPolynomialWithDegree_deg vecOf f)
    (extractRMHadPolynomialWithDegree_deg vecOf g)

/-- The outside RM target messages of distinct decoded messages agree on at most
`d'/|F|` of base points. -/
theorem decodedRMHad_target_agreement_le_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    eventProb (fun p : Fin w → F =>
        (innerMsgToOuterTargetDecodedWithDegree degree w vecOf f).1 p =
          (innerMsgToOuterTargetDecodedWithDegree degree w vecOf g).1 p)
      ≤ (degree : ℝ) / (Fintype.card F : ℝ) := by
  refine le_trans (eventProb_mono ?_)
    (decodedRMHad_eval_agreement_le_withDegree degree w vecOf f g hfg)
  intro p htarget
  exact (decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g p).mp htarget

/-- Distinct decoded messages agree on whole fibers on at most `d'/|F|` of base points. -/
theorem decodedRMHad_allFiber_agreement_le_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    eventProb (fun p : Fin w → F =>
        ∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y))
      ≤ (degree : ℝ) / (Fintype.card F : ℝ) := by
  refine le_trans (eventProb_mono ?_)
    (decodedRMHad_target_agreement_le_withDegree degree w vecOf f g hfg)
  intro p hall
  exact (decodedRMHad_fiber_target_iff_withDegree degree w vecOf hvec f g p).mp hall

/-- The Hadamard re-encodings of the extracted RM tables of distinct decoded messages agree
on at most `d'/|F| + 1/|L|` of composed points. -/
theorem decodedRMHad_hadamardSymbol_agreement_le_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    eventProb (fun xy : (Fin w → F) × (Fin τ → L) =>
        hadEncode
            (vecOf (MvPolynomial.eval xy.1 (extractRMHadPolynomialWithDegree vecOf f)))
            xy.2 =
          hadEncode
            (vecOf (MvPolynomial.eval xy.1 (extractRMHadPolynomialWithDegree vecOf g)))
            xy.2)
      ≤ innerCodeRelativeDistanceConstWithDegree F L degree := by
  show eventProb (fun xy : (Fin w → F) × (Fin τ → L) =>
      hadEncode (vecOf (rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf f) xy.1))
          xy.2 =
        hadEncode (vecOf (rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf g) xy.1))
          xy.2)
    ≤ innerCodeRelativeDistanceConstWithDegree F L degree
  unfold innerCodeRelativeDistanceConstWithDegree
  refine rmHad_concat_agreement_le (n := w) (τ := τ)
    (fun x => vecOf (rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf f) x))
    (fun x => vecOf (rmEncode (n := w) (extractRMHadPolynomialWithDegree vecOf g) x)) ?_
  refine le_trans (eventProb_mono ?_)
    (rmEncode_agreement_le (d := degree)
      (decodedRMHad_extract_ne_withDegree degree w vecOf f g hfg)
      (extractRMHadPolynomialWithDegree_deg vecOf f)
      (extractRMHadPolynomialWithDegree_deg vecOf g))
  intro p hpoint
  exact hvec hpoint

/-- Symbol agreement of decoded messages transfers to their Hadamard re-encodings. -/
theorem decodedRMHad_symbol_to_hadamard_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L))
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (xy : (Fin w → F) × (Fin τ → L))
    (hxy : f.1 xy = g.1 xy) :
    hadEncode (vecOf (MvPolynomial.eval xy.1 (extractRMHadPolynomialWithDegree vecOf f)))
        xy.2 =
      hadEncode (vecOf (MvPolynomial.eval xy.1 (extractRMHadPolynomialWithDegree vecOf g)))
        xy.2 := by
  rw [← decodedRMHad_symbols_withDegree degree w vecOf f xy.1 xy.2,
    ← decodedRMHad_symbols_withDegree degree w vecOf g xy.1 xy.2]
  exact hxy

/-- Distinct decoded RM-Hadamard messages agree on at most `d'/|F| + 1/|L|` of composed
points. -/
theorem decodedRMHad_symbol_agreement_le_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    eventProb (fun xy : (Fin w → F) × (Fin τ → L) => f.1 xy = g.1 xy)
      ≤ innerCodeRelativeDistanceConstWithDegree F L degree := by
  refine le_trans (eventProb_mono ?_)
    (decodedRMHad_hadamardSymbol_agreement_le_withDegree degree w vecOf hvec f g hfg)
  intro xy hxy
  exact decodedRMHad_symbol_to_hadamard_withDegree degree w vecOf f g xy hxy

/-- BAD₂ distance and outside-transfer consequences for distinct decoded RM ◇ Had messages,
the probabilistic counterpart of `decodedRMHad_extensionality_and_outerTransfer_withDegree`.

For decoded RM ◇ Had messages `f ≠ g`, the extracted polynomials are distinct, there are
explicit RM-point and RM ◇ Had-symbol witnesses of disagreement, and both agreement bounds
used in §18 hold:

* the outside RM target messages agree on at most a `d'/|F|` fraction of base points;
* the inner RM ◇ Had messages agree on at most a `d'/|F| + 1/|L|` fraction of composed points.

The proof combines the lemmas of this section: the basis Hadamard readout, injectivity of
`vecOf`, monotonicity of finite probabilities, and the RM and RM ◇ Had distance bounds. -/
theorem decodedRMHad_distance_outerTransfer_package_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (hfg : f ≠ g) :
    let Pf : MvPolynomial (Fin w) F := extractRMHadPolynomialWithDegree vecOf f
    let Pg : MvPolynomial (Fin w) F := extractRMHadPolynomialWithDegree vecOf g
    let targetF : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf f
    let targetG : (rmCodeDomWithDegree (F := F) degree w).Decoded :=
      innerMsgToOuterTargetDecodedWithDegree degree w vecOf g
    Pf ≠ Pg ∧
      targetF ≠ targetG ∧
      (∃ p : Fin w → F, MvPolynomial.eval p Pf ≠ MvPolynomial.eval p Pg) ∧
      (∃ p : Fin w → F, ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y)) ∧
      (∀ p : Fin w → F,
        targetF.1 p = targetG.1 p ↔
          MvPolynomial.eval p Pf = MvPolynomial.eval p Pg) ∧
      (∀ p : Fin w → F,
        (∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y)) ↔
          targetF.1 p = targetG.1 p) ∧
      eventProb (fun p : Fin w → F => targetF.1 p = targetG.1 p)
        ≤ (degree : ℝ) / (Fintype.card F : ℝ) ∧
      eventProb (fun p : Fin w → F =>
          MvPolynomial.eval p Pf = MvPolynomial.eval p Pg)
        ≤ (degree : ℝ) / (Fintype.card F : ℝ) ∧
      eventProb (fun p : Fin w → F =>
          ∀ y : Fin τ → L, f.1 (p, y) = g.1 (p, y))
        ≤ (degree : ℝ) / (Fintype.card F : ℝ) ∧
      eventProb (fun xy : (Fin w → F) × (Fin τ → L) => f.1 xy = g.1 xy)
        ≤ innerCodeRelativeDistanceConstWithDegree F L degree ∧
      eventProb (fun xy : (Fin w → F) × (Fin τ → L) =>
          hadEncode (vecOf (MvPolynomial.eval xy.1 Pf)) xy.2 =
            hadEncode (vecOf (MvPolynomial.eval xy.1 Pg)) xy.2)
        ≤ innerCodeRelativeDistanceConstWithDegree F L degree ∧
      (∀ xy : (Fin w → F) × (Fin τ → L),
        f.1 xy = g.1 xy →
          hadEncode (vecOf (MvPolynomial.eval xy.1 Pf)) xy.2 =
            hadEncode (vecOf (MvPolynomial.eval xy.1 Pg)) xy.2) ∧
      (∀ p : Fin w → F,
        targetF.1 p ≠ targetG.1 p ↔
          ∃ y : Fin τ → L, f.1 (p, y) ≠ g.1 (p, y)) := by
  classical
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodedRMHad_extract_ne_withDegree degree w vecOf f g hfg
  · exact decodedRMHad_target_ne_withDegree degree w vecOf f g hfg
  · exact decodedRMHad_eval_exists_ne_withDegree degree w vecOf f g hfg
  · exact decodedRMHad_symbol_exists_ne_withDegree degree w vecOf hvec f g hfg
  · exact decodedRMHad_targetPoint_iff_withDegree degree w vecOf f g
  · exact decodedRMHad_fiber_target_iff_withDegree degree w vecOf hvec f g
  · exact decodedRMHad_target_agreement_le_withDegree degree w vecOf f g hfg
  · exact decodedRMHad_eval_agreement_le_withDegree degree w vecOf f g hfg
  · exact decodedRMHad_allFiber_agreement_le_withDegree degree w vecOf hvec f g hfg
  · exact decodedRMHad_symbol_agreement_le_withDegree degree w vecOf hvec f g hfg
  · exact decodedRMHad_hadamardSymbol_agreement_le_withDegree degree w vecOf hvec f g hfg
  · exact decodedRMHad_symbol_to_hadamard_withDegree degree w vecOf f g
  · exact decodedRMHad_targetPointDiff_iff_withDegree degree w vecOf hvec f g

/-- The point space of the code-restricted RM ◇ Had domain is nonempty (it contains the zero
RM point with zero Hadamard suffix). -/
theorem codeInnerDomWithDegree_point_nonempty (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) :
    Nonempty (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point :=
  ⟨(fun _ => 0, fun _ => 0)⟩

/-- The code-restricted RM ◇ Had domain has a decoded message: the codeword of the zero
polynomial. -/
theorem codeInnerDomWithDegree_decoded_nonempty (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) :
    Nonempty (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded := by
  refine
    ⟨⟨fun xy =>
        hadEncode (ι := Fin τ) (K := L)
          (vecOf (rmEncode (K := F) (n := w) (0 : MvPolynomial (Fin w) F) xy.1)) xy.2,
      ?_⟩⟩
  exact ⟨0, by simp, rfl⟩

/-- The code-restricted RM ◇ Had inner domain `codeInnerDomWithDegree τ w vecOf`, with degree
bound `τ`. -/
def codeInnerDom (w : ℕ) (vecOf : F → (Fin τ → L)) : FunctionDomain :=
  codeInnerDomWithDegree τ w vecOf

/-- **`inner_code_relative_distance` (§5.3, §18.1), explicit-degree form**: for injective
`vecOf`, any two distinct decoded messages of the code-restricted inner domain of degree
`≤ d'` agree on at most a `d'/|𝔽| + 1/|𝕃|` fraction of points.  The proof recovers the
underlying polynomials `P ≠ Q` and applies `inner_code_relative_distance_concrete_withDegree`. -/
theorem inner_code_relative_distance_faithful_withDegree (degree w : ℕ)
    (vecOf : F → (Fin τ → L)) (hvec : Function.Injective vecOf)
    (f g : (codeInnerDomWithDegree degree w vecOf).Decoded) (hfg : f ≠ g) :
    eventProb (fun p : (codeInnerDomWithDegree degree w vecOf).Point => f.1 p = g.1 p)
      ≤ innerCodeRelativeDistanceConstWithDegree F L degree := by
  obtain ⟨P, hPdeg, hPeq⟩ := f.2
  obtain ⟨Q, hQdeg, hQeq⟩ := g.2
  -- `P ≠ Q`, since otherwise `f = g`.
  have hPQ : P ≠ Q := by
    intro hPQ
    apply hfg
    apply Subtype.ext
    rw [hPeq, hQeq, hPQ]
  have hrw : (fun p : (codeInnerDomWithDegree degree w vecOf).Point => f.1 p = g.1 p) =
      (fun pq : ((Fin w → F) × (Fin τ → L)) =>
        messageTransport vecOf P pq = messageTransport vecOf Q pq) := by
    funext p
    rw [hPeq, hQeq]
    rfl
  rw [hrw]
  unfold innerCodeRelativeDistanceConstWithDegree
  exact
    inner_code_relative_distance_concrete_withDegree vecOf hvec degree P Q hPdeg hQdeg hPQ

/-- **`inner_code_relative_distance` (§5.3, §18.1)** on `codeInnerDom`: for injective `vecOf`,
any two distinct decoded messages agree on at most a `τ/|𝔽| + 1/|𝕃|` fraction of points
(`innerCodeRelativeDistanceConst F L τ`).  This is
`inner_code_relative_distance_faithful_withDegree` at degree `τ`, the BAD₂ bound used in the
§18 soundness argument. -/
theorem inner_code_relative_distance_faithful (w : ℕ) (vecOf : F → (Fin τ → L))
    (hvec : Function.Injective vecOf)
    (f g : (codeInnerDom w vecOf).Decoded) (hfg : f ≠ g) :
    eventProb (fun p : (codeInnerDom w vecOf).Point => f.1 p = g.1 p)
      ≤ innerCodeRelativeDistanceConst F L τ := by
  exact inner_code_relative_distance_faithful_withDegree τ w vecOf hvec f g hfg

/-! ## Reading consistency (Lemma 18.1): the φ-symbol value identity under read-forcing. -/

/-- **`reading_consistency` core (Lemma 18.1)** over the RM ◇ Had domain: if the outer read
forces `eval p Q = eval p P`, the inner 𝕃-symbol of `Q`'s codeword at the inner point `(p, y)`
(with `innerPointEquiv` and `composedValueEquiv` the identity) equals the value of the
transport of `P` at `(p, y)`.  This is the φ-symbol identity in the proof of
Proposition 18.4, and is `ReadingSoundnessConcrete.concrete_valueBridge`. -/
theorem reading_consistency_concrete
    (vecOf : F → (Fin τ → L))
    (P Q : MvPolynomial (Fin w) F) (p : Fin w → F) (y : Fin τ → L)
    (hRM : MvPolynomial.eval p Q = MvPolynomial.eval p P) :
    (Equiv.refl L)
      ((innerDecoded vecOf Q).1 (innerPointEquivRefl.symm (p, y)))
      = (transportDecoded vecOf P).1 (p, y) :=
  concrete_valueBridge vecOf P Q p y hRM

/-! ## Inner-codeword consistency (Lemma 18.1): both sides encode the same projected message. -/

/-- **`innerCodeword_consistency` core (Lemma 18.1)**: the honest inner-source codewords
`transportDecoded vecOf P` and `transportDecoded vecOf P'` are equal when `P = P'`.  In §18,
outer edge satisfaction makes the left projected message equal to the right vertex message,
which gives `P = P'`. -/
theorem innerCodeword_consistency_concrete
    (vecOf : F → (Fin τ → L)) (P P' : MvPolynomial (Fin w) F) (hPP' : P = P') :
    transportDecoded vecOf P = transportDecoded vecOf P' := by
  rw [hPP']

/-! ## Random-point regularity (§18.1): the fiber-count datum. -/

/-- **`randomPoint_regular` (§18.1)** in the simplest instance: a random-point family on the
singleton index set `Fin 1` hits the point `p = randomPoint 0` exactly once. -/
theorem randomPoint_regular_singleton
    (randomPoint : Fin 1 → (innerDom F L τ w).Point) (p : (innerDom F L τ w).Point)
    (hp : randomPoint 0 = p) :
    Fintype.card {i : Fin 1 // randomPoint i = p} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨0, hp⟩, fun y => Subtype.ext ?_⟩
  exact Subsingleton.elim _ _

/-- **`randomPoint_regular` for the paper's bijective random queried-point family**: if the
random slot index is identified with the inner source point space, every point is hit exactly
once.  In §18 this is instantiated after the cardinality calculation
`|F|^w * |L|^τ = |F|^{w+1}`. -/
theorem randomPoint_regular_of_equiv {Point : Type*} [Fintype Point] [DecidableEq Point]
    {n : ℕ} (e : Fin n ≃ Point) (p : Point) :
    Fintype.card {i : Fin n // e i = p} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨e.symm p, e.apply_symm_apply p⟩, fun y => Subtype.ext ?_⟩
  exact e.injective (by
    rw [e.apply_symm_apply]
    exact y.2)

/-! ## The inner soundness bound (Lemma 18.1)

`Section18Geometry.inner_soundnessConstant_le` is a field of `Section18Geometry`, so it is a
hypothesis on the geometry, not a derived fact; it comes from the uniform soundness of the inner
RM ◇ Had left-reader construction algorithm (§9.4).  The definition below records its shape for
an arbitrary instance-soundness map and uniform bound. -/

/-- The proposition that every inner instance's soundness constant `instanceSoundness tup` is
at most `uniformBound`; this is the shape of the hypothesis `inner_soundnessConstant_le`
(Lemma 18.1). -/
def InnerSoundnessUniformBound
    (instanceSoundness : ((Fin w → F) × (Fin τ → L)) → ℝ) (uniformBound : ℝ) : Prop :=
  ∀ tup, instanceSoundness tup ≤ uniformBound


end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
