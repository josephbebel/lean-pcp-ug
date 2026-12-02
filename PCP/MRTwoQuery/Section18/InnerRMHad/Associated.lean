import PCP.MRTwoQuery.Section18.InnerRMHad.Basic

/-!
# Concrete RM ⋄ Had inner domain: associated Hadamard transport

The associated Hadamard coefficient-domain transport for Lemma 8.7 of Moshkovitz–Raz (*Two Query
PCP with Sub-Constant Error*), in the variant with a single degree bound `d`: an RM-Hadamard
codeword of degree `≤ d` is sent to the Hadamard message on its coefficient blocks, and a Hadamard
candidate list is pulled back to RM-Hadamard codewords. The resulting construction algorithm is
`rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

open DHK RMHadEncoder ReadingSoundnessConcrete EncodeMapsM2

namespace ConcreteInnerRMHad

variable {F L : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {τ w : ℕ}

/-! ### Associated Hadamard coefficient-domain transport for Lemma 8.7 -/

section AssociatedHadamard

variable [Algebra L F]

/-- The §15 source-message transport from a faithful RM-Hadamard decoded codeword to the
associated Hadamard decoded message on the fixed degree-`≤ d` coefficient domain.  The
polynomial witness is extracted from the code-restricted RM-Hadamard decoded message, then
flattened into coefficient blocks using the chosen `L`-basis of `F`. -/
noncomputable def associatedHadamardDecodedOfCodeWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (fin :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Decoded) :
    (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded :=
  PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreeAssociatedHadamardDecoded
    degree basis coord
    (extractRMHadPolynomialWithDegree
      (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin)

/-- The associated Hadamard point determined by an RM-Hadamard source point `(x,y)`. -/
noncomputable def associatedHadamardPointOfCodePointWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (xy :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point) :
    (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
  PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreeAssociatedLinearQuery
    basis coord xy.1 xy.2

/-- The core Lemma 8.7 source-message law in carrier form: the associated Hadamard message,
queried at the point induced by `(x,y)`, returns exactly the original RM-Hadamard decoded
codeword value at `(x,y)`. -/
theorem associatedHadamardDecodedOfCodeWithDegree_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (fin :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Decoded)
    (xy :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point) :
    (associatedHadamardDecodedOfCodeWithDegree degree basis coord fin).1
        (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) =
      fin.1 xy := by
  have hquery :
      (associatedHadamardDecodedOfCodeWithDegree degree basis coord fin).1
          (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) =
        messageTransport (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
          (extractRMHadPolynomialWithDegree
            (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin)
          (xy.1, xy.2) :=
    PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreeAssociatedHadamardDecoded_query
      (d := degree) basis coord
      (extractRMHadPolynomialWithDegree
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin)
      (extractRMHadPolynomialWithDegree_deg
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin)
      xy.1 xy.2
  have hfin :
      fin.1 xy =
        messageTransport (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
          (extractRMHadPolynomialWithDegree
            (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin)
          (xy.1, xy.2) := by
    rw [extractRMHadPolynomialWithDegree_eq
      (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis) fin]
    rfl
  exact hquery.trans hfin.symm

/-- Encoded-message version of the §15 source-message transport.  This is the object used
on the Hadamard side when transporting the uniform encoding field of a Had-LR algorithm. -/
noncomputable def associatedHadamardEncodedOfCodeWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (f :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Encoded) :
    (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
  PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreeAssociatedHadamardEncoded
    degree basis coord
    (extractRMHadPolynomialWithDegree
      (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
      (FunctionDomain.encodedToDecoded _ f))

/-- Decoding the associated Hadamard encoded message agrees with applying the decoded-message
transport to the decoded RM-Hadamard codeword. -/
theorem associatedHadamardEncodedOfCodeWithDegree_toDecoded {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (f :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Encoded) :
    FunctionDomain.encodedToDecoded (PCP.MRTwoQuery.hadamardFunctionDomain L M)
        (associatedHadamardEncodedOfCodeWithDegree degree basis coord f) =
      associatedHadamardDecodedOfCodeWithDegree degree basis coord
        (FunctionDomain.encodedToDecoded _ f) := by
  rfl

/-- Encoded-message query law: after decoding both sides, the associated Hadamard encoding
reads the same value as the original faithful RM-Hadamard encoding at the corresponding
RM-Hadamard point. -/
theorem associatedHadamardEncodedOfCodeWithDegree_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (f :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Encoded)
    (xy :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point) :
    (FunctionDomain.encodedToDecoded (PCP.MRTwoQuery.hadamardFunctionDomain L M)
        (associatedHadamardEncodedOfCodeWithDegree degree basis coord f)).1
        (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) =
      (FunctionDomain.encodedToDecoded _ f).1 xy := by
  rw [associatedHadamardEncodedOfCodeWithDegree_toDecoded]
  exact associatedHadamardDecodedOfCodeWithDegree_query degree basis coord
    (FunctionDomain.encodedToDecoded _ f) xy

/-- Forward §15 decoded transport over a named `vecOf`, when that embedding is the chosen
basis-coordinate map.  This is the Hadamard-side message used to feed a faithful RM-Had decoded
message into the original Had-LR reader. -/
noncomputable def associatedHadamardDecodedOfCodeWithDegreeOfVec {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded) :
    (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded :=
  associatedHadamardDecodedOfCodeWithDegree degree basis coord
    (FunctionDomain.decodedEquivOfEq (by rw [hvec]) fin)

/-- Query law for the named-`vecOf` forward decoded §15 transport. -/
theorem associatedHadamardDecodedOfCodeWithDegreeOfVec_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (fin : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (associatedHadamardDecodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        degree basis coord vecOf hvec fin).1
        (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) =
      fin.1 xy := by
  subst hvec
  exact associatedHadamardDecodedOfCodeWithDegree_query degree basis coord fin xy

/-- Forward §15 encoded transport over a named `vecOf`, aligned with a basis-coordinate map.
This is the encoding-side map used by the Had-LR encoders in Lemma 8.7. -/
noncomputable def associatedHadamardEncodedOfCodeWithDegreeOfVec {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded) :
    (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
  associatedHadamardEncodedOfCodeWithDegree degree basis coord
    (FunctionDomain.encodedEquivOfEq (by rw [hvec]) f)

/-- Decoding the named-`vecOf` forward encoded transport agrees with transporting the decoded
RM-Had codeword. -/
theorem associatedHadamardEncodedOfCodeWithDegreeOfVec_toDecoded {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded) :
    FunctionDomain.encodedToDecoded (PCP.MRTwoQuery.hadamardFunctionDomain L M)
        (associatedHadamardEncodedOfCodeWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec f) =
      associatedHadamardDecodedOfCodeWithDegreeOfVec degree basis coord vecOf hvec
        (FunctionDomain.encodedToDecoded
          (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) f) := by
  subst hvec
  rfl

/-- Encoding-side query law for the named-`vecOf` forward §15 transport. -/
theorem associatedHadamardEncodedOfCodeWithDegreeOfVec_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (f : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Encoded)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (FunctionDomain.encodedToDecoded (PCP.MRTwoQuery.hadamardFunctionDomain L M)
        (associatedHadamardEncodedOfCodeWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec f)).1
        (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) =
      (FunctionDomain.encodedToDecoded
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) f).1 xy := by
  rw [associatedHadamardEncodedOfCodeWithDegreeOfVec_toDecoded]
  exact associatedHadamardDecodedOfCodeWithDegreeOfVec_query
    degree basis coord vecOf hvec
    (FunctionDomain.encodedToDecoded
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) f) xy

/-- Tuple-level point transport for the uniform reader: every RM-Hadamard tuple entry is sent
to the associated Hadamard coefficient-domain query point determined by the same `(x,y)`. -/
noncomputable def associatedHadamardTupleOfCodeTupleWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    {tupleArity tupleCount : ℕ}
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w
          (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point) :
    Fin tupleCount → Fin tupleArity →
      (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
  fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j)

/-- Tuple-level query law for transporting Had-LR read equations through §15. -/
theorem associatedHadamardDecodedOfCodeWithDegree_query_tuple {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    {tupleArity tupleCount : ℕ}
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w
          (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point)
    (fin :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Decoded)
    (i : Fin tupleCount) (j : Fin tupleArity) :
    (associatedHadamardDecodedOfCodeWithDegree degree basis coord fin).1
        (associatedHadamardTupleOfCodeTupleWithDegree degree basis coord tuple i j) =
      fin.1 (tuple i j) := by
  exact associatedHadamardDecodedOfCodeWithDegree_query degree basis coord fin (tuple i j)

/-- The inverse §15 source-message transport used for Lemma 8.7 list decoding.  A decoded
Hadamard message on the associated coefficient domain is represented by a linear functional;
the §15 inverse algebra rebuilds the unique degree-`≤ d` RM polynomial encoded by that
functional's coefficient blocks, then concatenates it with the Hadamard basis encoding. -/
noncomputable def codeDecodedOfAssociatedHadamardWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (had : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w
      (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Decoded :=
  let Λ : (Fin M → L) →ₗ[L] L := Classical.choose had.2
  codeTransportDecodedWithDegree degree w
    (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreePolynomialOfHadamardFunctional
      (F := F) (L := L) (τ := τ) (w := w) degree basis coord Λ)
    (PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreePolynomialOfHadamardFunctional_totalDegree_le
      (F := F) (L := L) (τ := τ) (w := w) degree basis coord Λ)

/-- Pointwise inverse §15 query law.  Pulling an associated Hadamard decoded functional back
to the faithful RM-Hadamard code domain gives a codeword whose value at `(x,y)` is exactly the
original Hadamard decoded message at the associated coefficient-domain query point. -/
theorem codeDecodedOfAssociatedHadamardWithDegree_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (had : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (xy :
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point) :
    (codeDecodedOfAssociatedHadamardWithDegree degree basis coord had).1 xy =
      had.1 (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) := by
  classical
  let Λ : (Fin M → L) →ₗ[L] L := Classical.choose had.2
  have hhad : had.1 = fun z : (Fin M → L) => Λ z := Classical.choose_spec had.2
  unfold codeDecodedOfAssociatedHadamardWithDegree
  rw [codeTransportDecodedWithDegree_apply]
  change
    PCP.MRTwoQuery.ReadingSoundnessConcrete.messageTransport
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
        (PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreePolynomialOfHadamardFunctional
          (F := F) (L := L) (τ := τ) (w := w) degree basis coord Λ) (xy.1, xy.2) =
      had.1
        (PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreeAssociatedLinearQuery
          basis coord xy.1 xy.2)
  rw [PCP.MRTwoQuery.RMHadTransportAlgebra.fixedDegreePolynomialOfHadamardFunctional_query]
  rw [hhad]

/-- Tuple-level inverse §15 query law, matching the arity used by Had-LR list-decoding
clauses. -/
theorem codeDecodedOfAssociatedHadamardWithDegree_query_tuple {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    {tupleArity : ℕ}
    (tuple :
      Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w
          (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point)
    (had : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (j : Fin tupleArity) :
    (codeDecodedOfAssociatedHadamardWithDegree degree basis coord had).1 (tuple j) =
      had.1 (associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple j)) := by
  exact codeDecodedOfAssociatedHadamardWithDegree_query degree basis coord had (tuple j)

/-- Pull a Hadamard-side candidate list back to the faithful RM-Hadamard code domain.  This is
the concrete list map needed in Lemma 8.7: every listed global Hadamard functional becomes the
degree-bounded RM-Had codeword determined by its coefficient blocks. -/
noncomputable def codeCandidateListOfAssociatedHadamardWithDegree {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    List
      (codeInnerDomWithDegree (F := F) (L := L) degree w
        (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Decoded :=
  messages.map (fun had => codeDecodedOfAssociatedHadamardWithDegree degree basis coord had)

/-- The inverse candidate-list transport preserves list size, so Had-LR list-size bounds
transfer unchanged to the faithful RM-Hadamard domain. -/
theorem codeCandidateListOfAssociatedHadamardWithDegree_length {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    (codeCandidateListOfAssociatedHadamardWithDegree
        (F := F) (L := L) (τ := τ) (w := w) degree basis coord messages).length =
      messages.length := by
  simp [codeCandidateListOfAssociatedHadamardWithDegree]

/-- The Hadamard-side no-message condition transfers through the inverse §15 candidate list.
If no Hadamard candidate in `messages` matches the transported tuple values at the associated
query points, then no pulled-back RM-Hadamard candidate matches the original RM-Had tuple
values. -/
theorem codeCandidateListOfAssociatedHadamardWithDegree_tuple_miss {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    {tupleArity : ℕ}
    (tuple :
      Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w
          (PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)).Point)
    (values : Fin tupleArity → L)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (hmiss :
      ∀ had, had ∈ messages →
        ¬ ∀ j : Fin tupleArity,
          values j =
            had.1 (associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple j))) :
    ∀ code,
      code ∈
        codeCandidateListOfAssociatedHadamardWithDegree
          (F := F) (L := L) (τ := τ) (w := w) degree basis coord messages →
        ¬ ∀ j : Fin tupleArity, values j = code.1 (tuple j) := by
  intro code hcode hread
  rw [codeCandidateListOfAssociatedHadamardWithDegree, List.mem_map] at hcode
  rcases hcode with ⟨had, hhad_mem, rfl⟩
  exact hmiss had hhad_mem (by
    intro j
    exact (hread j).trans
      (codeDecodedOfAssociatedHadamardWithDegree_query degree basis coord had (tuple j)))

/-- Variant of the inverse §15 decoded transport over an externally supplied `vecOf`, provided
that `vecOf` is the basis-coordinate embedding used by the coefficient algebra.  This is the
form needed by the Lemma 8.7 input, whose faithful RM-Hadamard source domain is
recorded with a named `vecOf` field. -/
noncomputable def codeDecodedOfAssociatedHadamardWithDegreeOfVec {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (had : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
  FunctionDomain.decodedEquivOfEq (by rw [hvec])
    (codeDecodedOfAssociatedHadamardWithDegree degree basis coord had)

/-- Query law for the `vecOf`-aligned inverse §15 decoded transport. -/
theorem codeDecodedOfAssociatedHadamardWithDegreeOfVec_query {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (had : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (xy : (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point) :
    (codeDecodedOfAssociatedHadamardWithDegreeOfVec degree basis coord vecOf hvec had).1 xy =
      had.1 (associatedHadamardPointOfCodePointWithDegree degree basis coord xy) := by
  subst hvec
  exact codeDecodedOfAssociatedHadamardWithDegree_query degree basis coord had xy

/-- Pull a Hadamard-side candidate list back to the faithful RM-Hadamard code domain carried
by a named `vecOf`, when that embedding is the chosen basis-coordinate map. -/
noncomputable def codeCandidateListOfAssociatedHadamardWithDegreeOfVec {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    List (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded :=
  messages.map
    (fun had => codeDecodedOfAssociatedHadamardWithDegreeOfVec degree basis coord vecOf hvec had)

/-- The `vecOf`-aligned inverse candidate-list transport preserves list size. -/
theorem codeCandidateListOfAssociatedHadamardWithDegreeOfVec_length {M : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded) :
    (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w) degree basis coord vecOf hvec messages).length =
      messages.length := by
  simp [codeCandidateListOfAssociatedHadamardWithDegreeOfVec]

/-- Hadamard-side no-message transfer for the `vecOf`-aligned inverse candidate list. -/
theorem codeCandidateListOfAssociatedHadamardWithDegreeOfVec_tuple_miss {M : ℕ}
    (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    {tupleArity : ℕ}
    (tuple : Fin tupleArity → (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point)
    (values : Fin tupleArity → L)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (hmiss :
      ∀ had, had ∈ messages →
        ¬ ∀ j : Fin tupleArity,
          values j =
            had.1 (associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple j))) :
    ∀ code,
      code ∈
        codeCandidateListOfAssociatedHadamardWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w) degree basis coord vecOf hvec messages →
        ¬ ∀ j : Fin tupleArity, values j = code.1 (tuple j) := by
  intro code hcode hread
  rw [codeCandidateListOfAssociatedHadamardWithDegreeOfVec, List.mem_map] at hcode
  rcases hcode with ⟨had, hhad_mem, rfl⟩
  exact hmiss had hhad_mem (by
    intro j
    exact (hread j).trans
      (codeDecodedOfAssociatedHadamardWithDegreeOfVec_query
        degree basis coord vecOf hvec had (tuple j)))

/-- The no-listed-message bad event for a Hadamard-side uniform left reader, written as a
named predicate so the §15 transfer theorem below does not expose the full inline event. -/
def associatedHadamardUniformBad {M tupleArity tupleCount : ℕ}
    {U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount}
    {tuple :
      Fin tupleCount → Fin tupleArity →
        (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point}
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U tuple)
    (CB : U.B → U.SigmaB.Decoded)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (CA : U.A → U.SigmaA.Decoded) (e : C.Edge) : Prop :=
  ((C.sat (C.left e) (CA (C.left e)) ∧
    C.proj (C.left e) (CA (C.left e)) (C.label e) = CB (C.right e)) ∧
    ∀ had, had ∈ messages →
      ¬ ∀ j : Fin tupleArity,
        C.eval (C.left e) (CA (C.left e)) j =
          had.1 (tuple (U.tupleIndex (C.left e)) j))

/-- The corresponding no-listed-message event after pulling the Hadamard candidate list back
to the faithful degree-restricted RM-Hadamard code domain.  The graph, labels, projections,
and left evaluation table are the Hadamard reader's; only the source tuple and candidate
messages live in the RM-Hadamard domain. -/
def rmHadAssociatedUniformBadWithDegree {M tupleArity tupleCount : ℕ}
    (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point)
    {U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount}
    {hadTuple :
      Fin tupleCount → Fin tupleArity →
        (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point}
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U hadTuple)
    (CB : U.B → U.SigmaB.Decoded)
    (messages :
      List (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Decoded)
    (CA : U.A → U.SigmaA.Decoded) (e : C.Edge) : Prop :=
  ((C.sat (C.left e) (CA (C.left e)) ∧
    C.proj (C.left e) (CA (C.left e)) (C.label e) = CB (C.right e)) ∧
    ∀ code, code ∈ messages →
      ¬ ∀ j : Fin tupleArity,
        C.eval (C.left e) (CA (C.left e)) j =
          code.1 (tuple (U.tupleIndex (C.left e)) j))

/-- Pointwise §15 no-message transfer for a uniform reader edge.  If the RM-Hadamard-side
pulled-back candidate list misses the edge read, then the original Hadamard candidate list
also misses the associated Hadamard tuple. -/
theorem rmHadAssociatedUniformBadWithDegreeOfVec_to_associatedHadamardUniformBad
    {M tupleArity tupleCount : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point)
    {U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount}
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U
        (fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord
          (tuple i j)))
    (CB : U.B → U.SigmaB.Decoded)
    (messages : List (PCP.MRTwoQuery.hadamardFunctionDomain L M).Decoded)
    (CA : U.A → U.SigmaA.Decoded) (e : C.Edge)
    (hbad :
      rmHadAssociatedUniformBadWithDegree (F := F) (L := L) (τ := τ)
        (M := M) (tupleArity := tupleArity) (tupleCount := tupleCount)
        degree w vecOf tuple C CB
        (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec messages) CA e) :
    associatedHadamardUniformBad
      (M := M) (tupleArity := tupleArity) (tupleCount := tupleCount)
      C CB messages CA e := by
  rcases hbad with ⟨hsatProj, hmissCode⟩
  refine ⟨hsatProj, ?_⟩
  intro had hhad_mem hhad_read
  have hcode_mem :
      codeDecodedOfAssociatedHadamardWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec had ∈
        codeCandidateListOfAssociatedHadamardWithDegreeOfVec
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec messages := by
    rw [codeCandidateListOfAssociatedHadamardWithDegreeOfVec]
    exact List.mem_map.mpr ⟨had, hhad_mem, rfl⟩
  exact hmissCode
    (codeDecodedOfAssociatedHadamardWithDegreeOfVec
      (F := F) (L := L) (τ := τ) (w := w)
      degree basis coord vecOf hvec had)
    hcode_mem (by
      intro j
      exact (hhad_read j).trans
        (codeDecodedOfAssociatedHadamardWithDegreeOfVec_query
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec had
          (tuple (U.tupleIndex (C.left e)) j)).symm)

/-- Lemma 8.7 list-decoding transfer in `LDTListDecodingClause` form.  A Hadamard uniform
left reader on the associated coefficient-domain tuple gives the same list-decoding clause
for the faithful degree-restricted RM-Hadamard domain after pulling the Hadamard candidate
list back through the inverse §15 coefficient transport. -/
theorem associatedHadamardUniformListDecodingClause_to_rmHadWithDegreeOfVec
    {M tupleArity tupleCount : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point)
    {U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount}
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U
        (fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord
          (tuple i j)))
    (CB : U.B → U.SigmaB.Decoded) {δ : ℝ} :
    letI : Fintype C.Edge := C.fintypeEdge
    PCP.MRTwoQuery.LDTListDecodingClause
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf)
      C.Edge
      (U.A → U.SigmaA.Decoded)
      (U.B → U.SigmaB.Decoded)
      (rmHadAssociatedUniformBadWithDegree (F := F) (L := L) (τ := τ)
        (M := M) degree w vecOf tuple C)
      C.quality.deltaMin C.soundnessConstant C.quality.listMax.bound CB δ := by
  let : Fintype C.Edge := C.fintypeEdge
  intro hδ_min hδ_lt
  rcases C.listDecoding CB hδ_min hδ_lt with ⟨messages, hlen, hsound⟩
  refine
    ⟨codeCandidateListOfAssociatedHadamardWithDegreeOfVec
      (F := F) (L := L) (τ := τ) (w := w)
      degree basis coord vecOf hvec messages, ?_, ?_⟩
  · rw [codeCandidateListOfAssociatedHadamardWithDegreeOfVec_length]
    exact hlen
  · intro CA
    have hmono :
        @Probability.eventProb C.Edge C.fintypeEdge
            (fun e : C.Edge =>
              rmHadAssociatedUniformBadWithDegree
                (F := F) (L := L) (τ := τ) (M := M)
                degree w vecOf tuple C CB
                (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                  (F := F) (L := L) (τ := τ) (w := w)
                  degree basis coord vecOf hvec messages) CA e)
          ≤
        @Probability.eventProb C.Edge C.fintypeEdge
            (fun e : C.Edge =>
              associatedHadamardUniformBad
                (M := M) (tupleArity := tupleArity) (tupleCount := tupleCount)
                C CB messages CA e) := by
      exact Probability.eventProb_mono (fun e hbad =>
        rmHadAssociatedUniformBadWithDegreeOfVec_to_associatedHadamardUniformBad
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec tuple C CB messages CA e hbad)
    exact le_trans hmono (by
      simpa [associatedHadamardUniformBad] using hsound CA)

/-- The RM-Hadamard uniform reader structure obtained from a Hadamard uniform reader
structure by keeping the graph, alphabets, labels, and tuple-indexing unchanged.  The source
domain changes from the associated Hadamard coefficient domain to the faithful RM-Had domain;
the fields themselves are independent of source points. -/
def rmHadUniformStructureOfAssociatedHadamardWithDegree {M tupleArity tupleCount : ℕ}
    (degree w : ℕ) (vecOf : F → (Fin τ → L))
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount) :
    PCP.MRTwoQuery.UniformLeftReaderStructure
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) tupleArity tupleCount where
  SigmaA := U.SigmaA
  SigmaB := U.SigmaB
  A := U.A
  B := U.B
  Omega := U.Omega
  fintypeA := U.fintypeA
  fintypeB := U.fintypeB
  fintypeOmega := U.fintypeOmega
  decEqA := U.decEqA
  decEqB := U.decEqB
  tupleIndex := U.tupleIndex
  tupleMultiplicity := U.tupleMultiplicity
  tupleMultiplicity_pos := U.tupleMultiplicity_pos
  tupleIndex_regular := U.tupleIndex_regular

/-- The transported uniform maps for Lemma 8.7.  Encoders first turn an RM-Had codeword into
its associated Hadamard coefficient-domain codeword; the list decoder pulls the Hadamard
candidate list back to faithful RM-Had codewords. -/
noncomputable def rmHadUniformMapsOfAssociatedHadamardWithDegree
    {M tupleArity tupleCount : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount)
    (maps : PCP.MRTwoQuery.UniformLeftReaderMaps
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U) :
    PCP.MRTwoQuery.UniformLeftReaderMaps
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) tupleArity tupleCount
      (rmHadUniformStructureOfAssociatedHadamardWithDegree degree w vecOf U) where
  rightEncoder := fun f b =>
    maps.rightEncoder
      (associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        degree basis coord vecOf hvec f) b
  leftEncoder := fun tuple f a =>
    maps.leftEncoder
      (fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
      (associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        degree basis coord vecOf hvec f) a
  listDecoder := fun CB δ =>
    codeCandidateListOfAssociatedHadamardWithDegreeOfVec
      (F := F) (L := L) (τ := τ) (w := w)
      degree basis coord vecOf hvec (maps.listDecoder CB δ)

/-- The exact uniform-reader part of Lemma 8.7.  A Hadamard uniform left reader on the
associated coefficient-domain tuple becomes an RM-Hadamard uniform left reader on the original
RM-Had tuple, with the same graph, constraints, projection, evaluation table, quality, and
soundness constant.  Completeness is transported by the forward encoded query law; soundness is
transported by `associatedHadamardUniformListDecodingClause_to_rmHadWithDegreeOfVec`. -/
noncomputable def rmHadUniformLeftReaderOfAssociatedHadamardWithDegree
    {M tupleArity tupleCount : ℕ} (degree : ℕ)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (tuple :
      Fin tupleCount → Fin tupleArity →
        (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf).Point)
    (U : PCP.MRTwoQuery.UniformLeftReaderStructure
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount)
    (C : PCP.MRTwoQuery.UniformLeftReaderLDRC
      (PCP.MRTwoQuery.hadamardFunctionDomain L M) tupleArity tupleCount U
        (fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord
          (tuple i j))) :
    PCP.MRTwoQuery.UniformLeftReaderLDRC
      (codeInnerDomWithDegree (F := F) (L := L) degree w vecOf) tupleArity tupleCount
      (rmHadUniformStructureOfAssociatedHadamardWithDegree degree w vecOf U) tuple where
  Edge := C.Edge
  fintypeEdge := C.fintypeEdge
  left := C.left
  right := C.right
  sat := C.sat
  label := C.label
  proj := C.proj
  eval := C.eval
  evaluatorDegree := C.evaluatorDegree
  evaluatorDegree_eq := C.evaluatorDegree_eq
  quality := C.quality
  soundnessConstant := C.soundnessConstant
  soundnessConstant_pos := C.soundnessConstant_pos
  encoding := by
    intro f
    let hadF :
        (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
      associatedHadamardEncodedOfCodeWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        degree basis coord vecOf hvec f
    rcases C.encoding hadF with ⟨CA, CB, henc⟩
    refine ⟨CA, CB, ?_⟩
    intro e
    rcases henc e with ⟨hsatProj, hread⟩
    refine ⟨hsatProj, ?_⟩
    intro j
    exact
      (hread j).trans
        (associatedHadamardEncodedOfCodeWithDegreeOfVec_query
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec f
          (tuple (U.tupleIndex (C.left e)) j))
  listDecoding := by
    intro CB δ hδ_min hδ_lt
    rcases
      associatedHadamardUniformListDecodingClause_to_rmHadWithDegreeOfVec
        (F := F) (L := L) (τ := τ) (w := w)
        degree basis coord vecOf hvec tuple C CB (δ := δ) hδ_min hδ_lt with
      ⟨messages, hlen, hsound⟩
    refine ⟨messages, hlen, ?_⟩
    intro CA
    change
      @Probability.eventProb C.Edge C.fintypeEdge
          (fun e : C.Edge =>
            rmHadAssociatedUniformBadWithDegree
              (F := F) (L := L) (τ := τ) (M := M)
              degree w vecOf tuple C CB messages CA e)
        ≤ C.soundnessConstant * δ
    exact hsound CA

/-- Exact-source Lemma 8.7 construction algorithm.  A Had-LR construction whose source is
definitionally the associated Hadamard coefficient domain becomes an RM-Hadamard LR construction
over the faithful degree-restricted `F^w × L^τ` domain.  The graph, alphabets, constraints,
projection, evaluator degree, quality, soundness constant, and right-degree profile are inherited
from the Hadamard construction.  The encoders and list decoder are the §15 coefficient-vector
transports, and the two construction-level laws are proved by the forward encoded query law and
the inverse candidate-list/no-message transfer above. -/
noncomputable def rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree
    {M : ℕ} (degree w : ℕ)
    (source : PCP.MRTwoQuery.RMHadamardDomainProfile)
    (basis : Module.Basis (Fin τ) L F)
    (coord :
      (Fin M → L) ≃ₗ[L]
        (PCP.MRTwoQuery.RMHadTransportAlgebra.boundedMonomialIndex w degree ×
          Fin τ → L))
    (vecOf : F → (Fin τ → L))
    (hvec : vecOf = PCP.MRTwoQuery.RMHadTransportAlgebra.basisVec basis)
    (A : PCP.MRTwoQuery.HadLRConstructionAlgorithmOn
      (PCP.MRTwoQuery.hadamardFunctionDomain L M)) :
    PCP.MRTwoQuery.RMHadLRConstructionAlgorithm := by
  let codeDom : FunctionDomain := codeInnerDomWithDegree (F := F) (L := L) degree w vecOf
  let rmUniform :
      PCP.MRTwoQuery.UniformLeftReaderStructure
        codeDom A.tupleArity A.tupleCount :=
    rmHadUniformStructureOfAssociatedHadamardWithDegree degree w vecOf A.uniformStructure
  let rmMaps :
      PCP.MRTwoQuery.UniformLeftReaderMaps
        codeDom A.tupleArity A.tupleCount rmUniform :=
    rmHadUniformMapsOfAssociatedHadamardWithDegree
      (F := F) (L := L) (τ := τ) (w := w)
      degree basis coord vecOf hvec A.uniformStructure A.uniformMaps
  exact
    { sourceDomain := codeDom
      source := source
      tupleArity := A.tupleArity
      tupleCount := A.tupleCount
      params := A.params
      quality := A.quality
      soundnessConstant := A.soundnessConstant
      soundnessConstant_pos := A.soundnessConstant_pos
      uniformStructure := rmUniform
      uniformMaps := rmMaps
      instanceOf := fun tuple =>
        rmHadUniformLeftReaderOfAssociatedHadamardWithDegree
          (F := F) (L := L) (τ := τ) (w := w)
          degree basis coord vecOf hvec tuple A.uniformStructure
          (A.instanceOf
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j)))
      output_sat_trivial := by
        intro tuple a sigmaA
        exact
          A.output_sat_trivial
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
            a sigmaA
      output_uniformEncoding := by
        intro tuple f e
        let hadTuple :
            Fin A.tupleCount → Fin A.tupleArity →
              (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
          fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j)
        let hadF : (PCP.MRTwoQuery.hadamardFunctionDomain L M).Encoded :=
          associatedHadamardEncodedOfCodeWithDegreeOfVec
            (F := F) (L := L) (τ := τ) (w := w)
            degree basis coord vecOf hvec f
        have henc := A.output_uniformEncoding hadTuple hadF e
        rcases henc with ⟨hsatProj, hread⟩
        refine ⟨hsatProj, ?_⟩
        intro j
        exact
          (hread j).trans
            (associatedHadamardEncodedOfCodeWithDegreeOfVec_query
              (F := F) (L := L) (τ := τ) (w := w)
              degree basis coord vecOf hvec f
              (tuple (A.uniformStructure.tupleIndex ((A.instanceOf hadTuple).left e)) j))
      output_uniformListDecoding := by
        intro tuple CB δ hδ_min hδ_lt
        let hadTuple :
            Fin A.tupleCount → Fin A.tupleArity →
              (PCP.MRTwoQuery.hadamardFunctionDomain L M).Point :=
          fun i j => associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j)
        have hHad := A.output_uniformListDecoding hadTuple CB hδ_min hδ_lt
        refine ⟨?_, ?_⟩
        · change
            ((codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                (F := F) (L := L) (τ := τ) (w := w)
                degree basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)).length : ℝ) ≤
              A.quality.listMax.bound δ
          rw [codeCandidateListOfAssociatedHadamardWithDegreeOfVec_length]
          exact hHad.1
        · intro CA
          have hmono :
              @Probability.eventProb (A.instanceOf hadTuple).Edge (A.instanceOf hadTuple).fintypeEdge
                  (fun e : (A.instanceOf hadTuple).Edge =>
                    rmHadAssociatedUniformBadWithDegree
                      (F := F) (L := L) (τ := τ) (M := M)
                      degree w vecOf tuple (A.instanceOf hadTuple) CB
                      (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                        (F := F) (L := L) (τ := τ) (w := w)
                        degree basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)) CA e)
                ≤
              @Probability.eventProb (A.instanceOf hadTuple).Edge (A.instanceOf hadTuple).fintypeEdge
                  (fun e : (A.instanceOf hadTuple).Edge =>
                    associatedHadamardUniformBad
                      (M := M) (tupleArity := A.tupleArity) (tupleCount := A.tupleCount)
                      (A.instanceOf hadTuple) CB (A.uniformMaps.listDecoder CB δ) CA e) := by
            exact
              @Probability.eventProb_mono (A.instanceOf hadTuple).Edge
                (A.instanceOf hadTuple).fintypeEdge
                (fun e : (A.instanceOf hadTuple).Edge =>
                  rmHadAssociatedUniformBadWithDegree
                    (F := F) (L := L) (τ := τ) (M := M)
                    degree w vecOf tuple (A.instanceOf hadTuple) CB
                    (codeCandidateListOfAssociatedHadamardWithDegreeOfVec
                      (F := F) (L := L) (τ := τ) (w := w)
                      degree basis coord vecOf hvec (A.uniformMaps.listDecoder CB δ)) CA e)
                (fun e : (A.instanceOf hadTuple).Edge =>
                  associatedHadamardUniformBad
                    (M := M) (tupleArity := A.tupleArity) (tupleCount := A.tupleCount)
                    (A.instanceOf hadTuple) CB (A.uniformMaps.listDecoder CB δ) CA e)
                (fun e hbad =>
                  rmHadAssociatedUniformBadWithDegreeOfVec_to_associatedHadamardUniformBad
                    (F := F) (L := L) (τ := τ) (w := w)
                    degree basis coord vecOf hvec tuple (A.instanceOf hadTuple) CB
                    (A.uniformMaps.listDecoder CB δ) CA e hbad)
          exact le_trans hmono (by
            change _ ≤ (A.instanceOf hadTuple).soundnessConstant * δ
            simpa [associatedHadamardUniformBad] using hHad.2 CA)
      output_soundnessConstant_le := by
        intro tuple
        exact
          A.output_soundnessConstant_le
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
      rightDegreeProfile := A.rightDegreeProfile
      rightDegreeProfile_le := A.rightDegreeProfile_le
      output_quality_eq := by
        intro tuple
        exact
          A.output_quality_eq
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
      output_size_le := by
        intro tuple
        exact
          A.output_size_le
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
      output_leftDegree_eq := by
        intro tuple a
        exact
          A.output_leftDegree_eq
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
            a
      output_rightDegree_profile := by
        intro tuple b
        exact
          A.output_rightDegree_profile
            (fun i j =>
              associatedHadamardPointOfCodePointWithDegree degree basis coord (tuple i j))
            b }

end AssociatedHadamard

end ConcreteInnerRMHad

end

end
end PCP.MRTwoQuery
