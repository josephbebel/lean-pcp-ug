import PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable
import PCP.MRLowDegree.SpacePoint.DinurComposition.SubspaceFintype
import PCP.Dinur.VerifierFamily
import PCP.Dinur.ShortPCP.Seed

/-!
# Composition of a two-query verifier with subspace-vs-point tests

Given `V : QueryPCPVerifier Stmt proofSize answerBits 2 Rand`, this module builds the six-query
verifier `dinurComposedVerifier` and proves its perfect completeness.  The construction encodes
`V`'s proof table as a low-degree polynomial
(`PCP.MRLowDegree.SpacePoint.DinurComposition.ProofTable`) and tests it with the
subspace-vs-point ("SpacePoint") low degree test of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*.  It uses an extension field `F` of `ZMod p`, a grid, and a
degree bound large enough for the encoding.

The randomness is `Rand` together with two independent
`ManifoldLDTNonzeroSample (ZMod p) F m` samples, one per query of `V`.
The composed table contains the point oracle `compB` at every ambient point and
the subspace oracle `compA` at every pair
`Σ S : SpacePointSubspace (ZMod p) F m, S.1` of a subspace and a point in it.  Equal
subspace/point pairs share an address even when obtained from different random samples.

The six reads are two point-oracle reads at `V`'s encoded query addresses
and a subspace/point consistency pair for each sample.  Acceptance requires
`V.acceptLocal` on the two decoded symbols and, for both samples,
`spacePointDependent ∨ (A-read = B-read)`.

`W.validProof φ T` requires `T` to serialize the low-degree encoding of a table
that `V` accepts on every random string.  At each designated point the honest
point oracle recovers that table's symbol, and `decodeFieldSymbol` inverts the field
encoding when `2 ^ answerBits ≤ p`.  The honest oracle pair passes both
subspace-vs-point tests on every sample, which gives `dinurComposedVerifier_completenessOne`.

Soundness is proved in `PCP.MRLowDegree.SpacePoint.DinurComposition.Soundness`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

/-! ## Decoding a field element back to a `V`-proof-table symbol -/

section FieldDecode

variable {p : ℕ} [Fact p.Prime]

/-- Decode an `F`-valued table entry into a `V`-proof-table symbol `Fin (2 ^ answerBits)`:
pull it back along `algebraMap (ZMod p) F` (as `decodeAssignmentOfPolynomial` does) and reduce
the resulting `ZMod p` value mod `2 ^ answerBits`. -/
def decodeFieldSymbol (answerBits : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] (y : F) :
    Fin (2 ^ answerBits) :=
  ⟨(Function.invFun (algebraMap (ZMod p) F) y : ZMod p).val % 2 ^ answerBits,
    Nat.mod_lt _ (by positivity)⟩

/-- **Round trip.** Decoding the image in `F` of an `embedProofSymbol`-encoded symbol recovers
the symbol, provided the alphabet fits inside `ZMod p` (`2 ^ answerBits ≤ p`). -/
theorem decodeFieldSymbol_embedProofSymbol {answerBits : ℕ} (hp : 2 ^ answerBits ≤ p)
    (F : Type*) [Field F] [Algebra (ZMod p) F] (i : Fin (2 ^ answerBits)) :
    decodeFieldSymbol (p := p) answerBits F (algebraMap (ZMod p) F (embedProofSymbol answerBits i))
      = i := by
  have hinj : Function.Injective (algebraMap (ZMod p) F) :=
    FaithfulSMul.algebraMap_injective (ZMod p) F
  have hval :
      (Function.invFun (algebraMap (ZMod p) F)
        (algebraMap (ZMod p) F (embedProofSymbol answerBits i)) : ZMod p) =
        embedProofSymbol answerBits i :=
    Function.leftInverse_invFun hinj _
  have hlt : i.val < p := lt_of_lt_of_le i.isLt hp
  have hvalEq : (embedProofSymbol (p := p) answerBits i).val = i.val := by
    simp [embedProofSymbol, ZMod.val_cast_of_lt hlt]
  apply Fin.ext
  show
    (Function.invFun (algebraMap (ZMod p) F)
        (algebraMap (ZMod p) F (embedProofSymbol answerBits i)) : ZMod p).val % 2 ^ answerBits
      = i.val
  rw [hval, hvalEq, Nat.mod_eq_of_lt i.isLt]

end FieldDecode

/-! ## The honest low-degree encoding of an arbitrary `V`-proof table -/

section HonestEncoding

variable {p proofSize answerBits : ℕ} [Fact p.Prime]

/-- A fixed grid embedding of `V`'s `proofSize` proof positions, reused for every proof table. -/
def compE (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m) :
    Fin proofSize ↪ (Fin m → H) :=
  PCP.gridEmbeddingOfCardLe H m proofSize hgrid

/-- The low-degree polynomial encoding of a proof table `π`, over the base field `ZMod p`. -/
def compQ (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) : MvPolynomial (Fin m) (ZMod p) :=
  proofTablePolynomial H m (compE H m hgrid) π

theorem eval_compQ (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) (i : Fin proofSize) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (compE H m hgrid i))
        (compQ H m hgrid π) = embedProofSymbol answerBits (π i) :=
  eval_proofTablePolynomial_eq H m (compE H m hgrid) π i

theorem compQ_totalDegree_le (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) :
    (compQ H m hgrid π).totalDegree ≤ m * (H.card - 1) :=
  totalDegree_proofTablePolynomial_le H m (compE H m hgrid) π

variable (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]

/-- The polynomial encoding `compQ`, mapped into the field `F` of the low degree test. -/
def compQf (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) : MvPolynomial (Fin m) F :=
  MvPolynomial.map (algebraMap (ZMod p) F) (compQ H m hgrid π)

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
theorem compQf_totalDegree_le (H : Finset (ZMod p)) (m d0 : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0) (π : PCP.QueryProof proofSize answerBits) :
    (compQf F H m hgrid π).totalDegree ≤ d0 := by
  have hmap : (compQf F H m hgrid π).totalDegree ≤ (compQ H m hgrid π).totalDegree := by
    unfold compQf MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset (algebraMap (ZMod p) F) _)
  exact hmap.trans ((compQ_totalDegree_le H m hgrid π).trans hd0)

/-- The honest subspace oracle for a proof table `π`. -/
def compA (H : Finset (ZMod p)) (m d0 : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0) (π : PCP.QueryProof proofSize answerBits) :
    DeterministicSpacePointOracle (ZMod p) F m d0 :=
  deterministicSpacePointOracleOfPolynomial (compQf F H m hgrid π) d0
    (compQf_totalDegree_le F H m d0 hgrid hd0 π)

/-- The honest point oracle for a proof table `π`. -/
def compB (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) : ManifoldAmbient F m → F :=
  honestPointOracle (compQf F H m hgrid π)

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- **Direct-read correctness.** `compB`, evaluated at a designated grid point, recovers the proof
table's field-embedded value there exactly. -/
theorem compB_eval_eq (H : Finset (ZMod p)) (m : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (π : PCP.QueryProof proofSize answerBits) (i : Fin proofSize) :
    compB F H m hgrid π
        (fun j => algebraMap (ZMod p) F ((compE H m hgrid i : Fin m → H) j : ZMod p)) =
      algebraMap (ZMod p) F (embedProofSymbol answerBits (π i)) := by
  show MvPolynomial.eval
      (fun j => algebraMap (ZMod p) F ((compE H m hgrid i : Fin m → H) j : ZMod p))
      (compQf F H m hgrid π) = algebraMap (ZMod p) F (embedProofSymbol answerBits (π i))
  rw [compQf, eval_map_algebraMap_comp (K := ZMod p) (F := F) (compQ H m hgrid π)
    (fun j => ((compE H m hgrid i : Fin m → H) j : ZMod p))]
  congr 1
  exact eval_compQ H m hgrid π i

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- **Self-consistency.** The deterministic subspace-vs-point test accepts the honest pair
`(compA, compB)` on every nonzero sample. -/
theorem compA_compB_accepts (H : Finset (ZMod p)) (m d0 : ℕ) (hgrid : proofSize ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0) (π : PCP.QueryProof proofSize answerBits)
    (R : ManifoldLDTNonzeroSample (ZMod p) F m) :
    deterministicSpacePointNonzeroAccepts (K := ZMod p) (F := F) (m := m)
      (compB F H m hgrid π) (compA F H m d0 hgrid hd0 π) R :=
  deterministicSpacePointNonzeroAccepts_honestPointOracle
    (compQf F H m hgrid π) d0 (compQf_totalDegree_le F H m d0 hgrid hd0 π) R

end HonestEncoding

/-! ## The composed verifier `W`

Every definition below takes its parameters explicitly, in the order `p`, `F`, `V` (when
needed), `m`, `d0` (when needed), `H`, `hgrid`, `hd0` (when needed), `hp` (when needed), then
the remaining data. -/

/-- `W`'s proof size: the number of table addresses, one per ambient point and one per
`(subspace, point-in-subspace)` pair (finite by the `Fintype (SpacePointSubspace K F m)`
instance of `PCP.MRLowDegree.SpacePoint.DinurComposition.SubspaceFintype`). -/
def dinurCompProofSize (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [Fintype Fˣ] (m : ℕ) : ℕ :=
  Fintype.card (ManifoldAmbient F m ⊕ (Σ S : SpacePointSubspace (ZMod p) F m, S.1))

/-- `W`'s answer alphabet: large enough to encode a single `F`-value. -/
def dinurCompAnswerBits (F : Type*) [Fintype F] : ℕ :=
  PCP.Dinur.ConstraintGraph.verifierAnswerBits F

/-- The equivalence between addresses (ambient points, and `(subspace, point)` pairs) and
table positions `Fin (dinurCompProofSize p F m)`. -/
def dinurCompAddrEquiv (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [Fintype Fˣ] (m : ℕ) :
    (ManifoldAmbient F m ⊕ (Σ S : SpacePointSubspace (ZMod p) F m, S.1)) ≃
      Fin (dinurCompProofSize p F m) :=
  Fintype.equivFin _

/-- The raw table value at a given address, for the honest encoding of proof table `π`. The
`compA` side is addressed canonically by `Σ S : SpacePointSubspace (ZMod p) F m, S.1`, a
`(subspace, point)` pair, rather than by a raw sample; `.value S x` is the oracle's value at
that pair. -/
def compValues (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F]
    [DecidableEq F] [Fintype Fˣ] {proofSize answerBits : ℕ} (m d0 : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (π : PCP.QueryProof proofSize answerBits) :
    (ManifoldAmbient F m ⊕ (Σ S : SpacePointSubspace (ZMod p) F m, S.1)) → F :=
  Sum.elim (compB F H m hgrid π)
    (fun SX => (compA F H m d0 hgrid hd0 π).value SX.1 SX.2)

/-- The honest serialized proof table for `W`: every address's value, encoded via
`PCP.Dinur.ConstraintGraph.encodeSymbol`. -/
def honestSerializedProof (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ] {proofSize answerBits : ℕ}
    (m d0 : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0) (π : PCP.QueryProof proofSize answerBits) :
    PCP.QueryProof (dinurCompProofSize p F m) (dinurCompAnswerBits F) :=
  fun idx =>
    PCP.Dinur.ConstraintGraph.encodeSymbol
      (compValues p F m d0 H hgrid hd0 π ((dinurCompAddrEquiv p F m).symm idx))

/-- Address of the direct `compB` read for `V`-query slot `i` under statement `φ` and random
string `r`. -/
def dinurCompBAddr (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m : ℕ) (H : Finset (ZMod p))
    (hgrid : proofSize ≤ H.card ^ m) (φ : Stmt) (r : Rand) (i : Fin 2) :
    Fin (dinurCompProofSize p F m) :=
  (dinurCompAddrEquiv p F m) (Sum.inl (fun j =>
    algebraMap (ZMod p) F ((compE H m hgrid (V.query φ r i) : Fin m → H) j : ZMod p)))

/-- Address of the subspace-oracle read for a sample `R`: the `(subspace, point)` pair `R` lands
on, so two samples landing on the same pair read the same table entry. -/
def dinurCompAAddr (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [Fintype Fˣ] (m : ℕ)
    (R : ManifoldLDTNonzeroSample (ZMod p) F m) : Fin (dinurCompProofSize p F m) :=
  (dinurCompAddrEquiv p F m) (Sum.inr
    ⟨spacePointSubspaceOfSample (manifoldNonzeroToFull R),
      ⟨manifoldQuery (manifoldNonzeroToFull R), manifoldQuery_mem_spacePointSpan _⟩⟩)

/-- **`W`, the composed verifier.** The randomness is `V`'s random string together with one
independent nonzero sample of the subspace-vs-point test per query slot; the proof table stores
`compB`'s value at every ambient point and `compA`'s value at every `(subspace, point)` pair.
`acceptLocal` decodes the two direct reads to `V`'s alphabet and runs `V.acceptLocal` on them,
and checks the deterministic subspace-vs-point acceptance condition for each of the two
samples.  A valid proof is the honest serialization of a table `V` accepts on every random
string. -/
def dinurComposedVerifier (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)] (F : Type*) [Field F]
    [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ] {Stmt Rand : Type*}
    [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) :
    PCP.QueryPCPVerifier Stmt (dinurCompProofSize p F m) (dinurCompAnswerBits F) 6
      (Rand × ManifoldLDTNonzeroSample (ZMod p) F m × ManifoldLDTNonzeroSample (ZMod p) F m) where
  query := fun φ RR i =>
    let r := RR.1
    let R0 := RR.2.1
    let R1 := RR.2.2
    match i with
    | 0 => dinurCompBAddr p F V m H hgrid φ r 0
    | 1 => dinurCompBAddr p F V m H hgrid φ r 1
    | 2 => dinurCompAAddr p F m R0
    | 3 => (dinurCompAddrEquiv p F m) (Sum.inl (manifoldNonzeroQuery R0))
    | 4 => dinurCompAAddr p F m R1
    | 5 => (dinurCompAddrEquiv p F m) (Sum.inl (manifoldNonzeroQuery R1))
  acceptLocal := fun φ RR answers =>
    let r := RR.1
    let R0 := RR.2.1
    let R1 := RR.2.2
    let b0 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 0)
    let b1 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 1)
    let a2 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 2)
    let b3 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 3)
    let a4 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 4)
    let b5 : F := PCP.Dinur.ConstraintGraph.decodeSymbol (answers 5)
    let sym0 : Fin (2 ^ answerBits) := decodeFieldSymbol (p := p) answerBits F b0
    let sym1 : Fin (2 ^ answerBits) := decodeFieldSymbol (p := p) answerBits F b1
    V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then sym0 else sym1) ∧
      (spacePointDependent (K := ZMod p) (F := F) R0.2.z R0.2.y₁ R0.2.y₂ ∨ a2 = b3) ∧
      (spacePointDependent (K := ZMod p) (F := F) R1.2.z R1.2.y₁ R1.2.y₂ ∨ a4 = b5)
  validProof := fun φ T =>
    ∃ π : PCP.QueryProof proofSize answerBits, (∀ r, V.accepts φ π r) ∧
      T = honestSerializedProof p F m d0 H hgrid hd0 π

/-! ## Completeness -/

/-- The `V`-query answers decoded from the honest table are those of `π`. -/
theorem dinurComposedVerifier_localView_eq (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)]
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) (π : PCP.QueryProof proofSize answerBits) (φ : Stmt) (r : Rand)
    (i : Fin 2) :
    decodeFieldSymbol (p := p) answerBits F
        (PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompBAddr p F V m H hgrid φ r i)))
      = π (V.query φ r i) := by
  unfold dinurCompBAddr honestSerializedProof
  rw [Equiv.symm_apply_apply]
  show decodeFieldSymbol (p := p) answerBits F
      (PCP.Dinur.ConstraintGraph.decodeSymbol
        (PCP.Dinur.ConstraintGraph.encodeSymbol
          (compValues p F m d0 H hgrid hd0 π (Sum.inl (fun j =>
            algebraMap (ZMod p) F ((compE H m hgrid (V.query φ r i) : Fin m → H) j : ZMod p))))))
      = π (V.query φ r i)
  rw [PCP.Dinur.ConstraintGraph.decode_encodeSymbol]
  show decodeFieldSymbol (p := p) answerBits F
      (compB F H m hgrid π (fun j =>
        algebraMap (ZMod p) F ((compE H m hgrid (V.query φ r i) : Fin m → H) j : ZMod p)))
    = π (V.query φ r i)
  rw [compB_eval_eq F H m hgrid π (V.query φ r i)]
  exact decodeFieldSymbol_embedProofSymbol hp F (π (V.query φ r i))

/-- On the honest table, the subspace read and the point read of each consistency check agree,
for every sample. -/
theorem dinurComposedVerifier_selfTest_eq (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)]
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {proofSize answerBits : ℕ} (m d0 : ℕ) (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0) (π : PCP.QueryProof proofSize answerBits)
    (R : ManifoldLDTNonzeroSample (ZMod p) F m) :
    spacePointDependent (K := ZMod p) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
      PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompAAddr p F m R)) =
        PCP.Dinur.ConstraintGraph.decodeSymbol
          (honestSerializedProof p F m d0 H hgrid hd0 π
            ((dinurCompAddrEquiv p F m) (Sum.inl (manifoldNonzeroQuery R)))) := by
  unfold honestSerializedProof dinurCompAAddr
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    PCP.Dinur.ConstraintGraph.decode_encodeSymbol, PCP.Dinur.ConstraintGraph.decode_encodeSymbol]
  show spacePointDependent (K := ZMod p) (F := F) R.2.z R.2.y₁ R.2.y₂ ∨
      (compA F H m d0 hgrid hd0 π).value (spacePointSubspaceOfSample (manifoldNonzeroToFull R))
          ⟨manifoldQuery (manifoldNonzeroToFull R), manifoldQuery_mem_spacePointSpan _⟩ =
        compB F H m hgrid π (manifoldNonzeroQuery R)
  exact compA_compB_accepts F H m d0 hgrid hd0 π R

/-- **`W` has perfect completeness.** Whenever `T` is the honest serialization of a `V`-accepting
proof table, `W` accepts on every random string. -/
theorem dinurComposedVerifier_completenessOne (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)]
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {Stmt Rand : Type*} [Fintype Rand] {proofSize answerBits : ℕ}
    (V : PCP.QueryPCPVerifier Stmt proofSize answerBits 2 Rand) (m d0 : ℕ)
    (H : Finset (ZMod p)) (hgrid : proofSize ≤ H.card ^ m) (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ answerBits ≤ p) :
    (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).CompletenessOne := by
  intro φ hvalid
  obtain ⟨T, π, hVaccept, hTeq⟩ := hvalid
  refine ⟨T, ?_⟩
  rintro ⟨r, R0, R1⟩
  subst hTeq
  show
    (dinurComposedVerifier p F V m d0 H hgrid hd0 hp).acceptLocal φ (r, R0, R1)
      ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).localView φ
        (honestSerializedProof p F m d0 H hgrid hd0 π) (r, R0, R1))
  have hsym0 :
      decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompBAddr p F V m H hgrid φ r 0)))
        = π (V.query φ r 0) :=
    dinurComposedVerifier_localView_eq p F V m d0 H hgrid hd0 hp π φ r 0
  have hsym1 :
      decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompBAddr p F V m H hgrid φ r 1)))
        = π (V.query φ r 1) :=
    dinurComposedVerifier_localView_eq p F V m d0 H hgrid hd0 hp π φ r 1
  have hcore :
      V.acceptLocal φ r
        (fun i : Fin 2 => if i = 0 then π (V.query φ r 0) else π (V.query φ r 1)) := by
    have hview : (fun i : Fin 2 => if i = 0 then π (V.query φ r 0) else π (V.query φ r 1))
        = V.localView φ π r := by
      funext i
      fin_cases i <;> simp [PCP.QueryPCPVerifier.localView]
    rw [hview]
    exact hVaccept r
  have htest0 := dinurComposedVerifier_selfTest_eq p F m d0 H hgrid hd0 π R0
  have htest1 := dinurComposedVerifier_selfTest_eq p F m d0 H hgrid hd0 π R1
  show
    V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
        decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 0)))
      else
        decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 1)))) ∧
      (spacePointDependent (K := ZMod p) (F := F) R0.2.z R0.2.y₁ R0.2.y₂ ∨
        PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 2)) =
          PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 3))) ∧
      (spacePointDependent (K := ZMod p) (F := F) R1.2.z R1.2.y₁ R1.2.y₂ ∨
        PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 4)) =
          PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π
              ((dinurComposedVerifier p F V m d0 H hgrid hd0 hp).query φ (r, R0, R1) 5)))
  refine ⟨?_, ?_, ?_⟩
  · show V.acceptLocal φ r (fun i : Fin 2 => if i = 0 then
        decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompBAddr p F V m H hgrid φ r 0)))
      else
        decodeFieldSymbol (p := p) answerBits F
          (PCP.Dinur.ConstraintGraph.decodeSymbol
            (honestSerializedProof p F m d0 H hgrid hd0 π (dinurCompBAddr p F V m H hgrid φ r 1))))
    rw [hsym0, hsym1]
    exact hcore
  · exact htest0
  · exact htest1

/-! ## Instantiation at Dinur's constraint-graph verifier family -/

/-- Perfect completeness of the composed verifier for
`V := PCP.Dinur.ConstraintGraph.familyVerifier Vtx G`, the two-query verifier family of the
constraint graphs `G φ` over the alphabet `Fin 8`.  The completeness and soundness of `V`
itself are `PCP.Dinur.ConstraintGraph.familyVerifier_completenessOne` and
`PCP.Dinur.ConstraintGraph.familyVerifier_soundness`. -/
theorem dinurComposedVerifier_completenessOne_familyVerifier
    (p : ℕ) [Fact p.Prime] [Fintype (ZMod p)]
    (F : Type*) [Field F] [Algebra (ZMod p) F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
    {Stmt : Type} [Fintype Stmt] [DecidableEq Stmt]
    (Vtx : Stmt → Type) [∀ φ, Fintype (Vtx φ)] [∀ φ, DecidableEq (Vtx φ)]
    (G : ∀ φ : Stmt, PCP.Dinur.ConstraintGraph (Vtx φ) (Fin 8)) (m d0 : ℕ) (H : Finset (ZMod p))
    (hgrid : PCP.QueryPCPVerifier.uniformProofSize
      (PCP.Dinur.ConstraintGraph.familyProofLen Vtx) ≤ H.card ^ m)
    (hd0 : m * (H.card - 1) ≤ d0)
    (hp : 2 ^ PCP.Dinur.ConstraintGraph.verifierAnswerBits (Fin 8) ≤ p) :
    (dinurComposedVerifier p F (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m d0 H hgrid hd0
      hp).CompletenessOne :=
  dinurComposedVerifier_completenessOne p F (PCP.Dinur.ConstraintGraph.familyVerifier Vtx G) m d0 H
    hgrid hd0 hp

end

end
end PCP.MRLowDegree
