import PCP.EncodedLabelCover.Succinct.Codec
import PCP.EncodedLabelCover.Succinct.CircuitParser
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import PCP.EncodedLabelCover.Succinct.Tables
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# NP membership of succinct two-query instances

A certificate for a succinct two-query instance (`PCP.Succinct.Instance`) is one global labeling,
written as a bit string of length `Instance.proofLength`. On random string `i` the local circuit
reads the public input, `i` in binary, and exactly the two labels addressed by row `i` of the
query table (`Instance.localInput`). The checker `certificateCheck` validates the instance, checks
the certificate length, and evaluates the circuit on every random string in one bounded scan; it
runs in polynomial time. Since certificates and global labelings correspond in both directions
(`Instance.labeling_represent`, `Instance.labeling_decode`), the language `yesLanguage` of
canonical satisfiable instances is in NP (`yesLanguage_mem_NP`). This file assumes no PCP
theorem, projection property or hardness reduction.
-/

namespace PCP.Succinct
open UniqueGames.DKKMS

/-- The low bits of a tape index, in little-endian order. -/
def tapeBits (width index : ℕ) : List Bool :=
  (List.range width).map index.testBit

/-- The left vertex queried on random string `i`: the first `leftCount` bits of row `i` of the
query table, read in little-endian binary and capped at `leftCount - 1`. -/
def Instance.leftIndex (I : Instance) (i : ℕ) : ℕ :=
  min (Turing.MultiTapeTM.ofBits ((I.queryTable.drop (i*(I.leftCount+I.rightCount))).take I.leftCount))
    (I.leftCount-1)

/-- The right vertex queried on random string `i`: the last `rightCount` bits of row `i` of the
query table, read in little-endian binary and capped at `rightCount - 1`. -/
def Instance.rightIndex (I : Instance) (i : ℕ) : ℕ :=
  min (Turing.MultiTapeTM.ofBits ((I.queryTable.drop (i*(I.leftCount+I.rightCount)+I.leftCount)).take I.rightCount))
    (I.rightCount-1)

theorem Instance.leftIndex_lt (I : Instance) (h : 0<I.leftCount) (i : ℕ) :
    I.leftIndex i < I.leftCount :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h (by decide))

theorem Instance.rightIndex_lt (I : Instance) (h : 0<I.rightCount) (i : ℕ) :
    I.rightIndex i < I.rightCount :=
  lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h (by decide))

/-- The input of the local circuit on random string `i` and certificate `proof`: the public
input, `i` as a `coinLength`-bit word, and the labels of the queried left and right vertices read
from `proof`. -/
def Instance.localInput (I : Instance) (i : ℕ) (proof : List Bool) : List Bool :=
  wirePair I.publicInput (wirePair (tapeBits I.coinLength i)
    (wirePair ((proof.drop (I.leftIndex i*I.leftWidth)).take I.leftWidth)
      ((proof.drop (I.leftCount*I.leftWidth+I.rightIndex i*I.rightWidth)).take I.rightWidth)))

/-- The local circuit accepts the certificate `proof` on random string `i`. -/
def Instance.Accepts (I : Instance) (proof : List Bool) (i : ℕ) : Prop :=
  circuitFamilyAccept (I.circuit, I.localInput i proof) = true

instance (I : Instance) (proof : List Bool) (i : ℕ) : Decidable (I.Accepts proof i) := by
  unfold Instance.Accepts
  infer_instance

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem localInput_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => (decode p.1.1).localInput p.2 p.1.2)
      (encPair (encPair encBits encBits) encUnary) encBits := by
  have hpair := fst (encPair encBits encBits) encUnary
  have hi := snd (encPair encBits encBits) encUnary
  have hI := (fst encBits encBits).comp hpair
  have hproof := (snd encBits encBits).comp hpair
  have hf (j : ℕ) := (field_computableInPolyTime j).comp hI
  have hA := length_bits.comp (hf 1)
  have hB := length_bits.comp (hf 2)
  have hW := length_bits.comp (hf 3)
  have hE := length_bits.comp (hf 4)
  have hR := length_bits.comp (hf 5)
  have ht := hf 6
  have hs := unary_mul' hi (unary_add' hA hB)
  have hl := (unary_sub' hA (const 1)).binary_min_unary'
    (bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput ht hs) hA))
  have hr := (unary_sub' hB (const 1)).binary_min_unary'
    (bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput ht (unary_add' hs hA)) hB))
  have hleft := bitsTakeWithInput (bitsDropWithInput hproof (unary_mul' hl hW)) hW
  have hright := bitsTakeWithInput
    (bitsDropWithInput hproof (unary_add' (unary_mul' hA hW) (unary_mul' hr hE))) hE
  let enc := encPair (encPair encBits encBits) encUnary
  have hcoins := mapToBitsWithInput
    (f := fun (p : (List Bool × List Bool) × ℕ) j => p.2.testBit j) (unary_range' hR)
    (binary_testBit ((unary_to_binary.comp hi).comp (fst enc encUnary)) (snd enc encUnary))
  have hlabels := wirePair_computableInPolyTime.comp (hleft.prod hright)
  have htail := wirePair_computableInPolyTime.comp (hcoins.prod hlabels)
  apply (wirePair_computableInPolyTime.comp ((hf 0).prod htail)).of_enc_eq
  intro p
  simp only [Instance.localInput, Instance.leftIndex, Instance.rightIndex, decode,
    Function.comp_def, Nat.min_comm, tapeBits]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem localAccept_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => decide ((decode p.1.1).Accepts p.1.2 p.2))
      (encPair (encPair encBits encBits) encUnary) encBool := by
  have hI := (fst encBits encBits).comp (fst (encPair encBits encBits) encUnary)
  have hcode := (suffix_computableInPolyTime 7).comp hI
  apply (circuitFamilyAccept_computableInPolyTime.comp
    (hcode.prod localInput_computableInPolyTime)).of_enc_eq
  intro p
  change encBool (decide (circuitFamilyAccept
    ((decode p.1.1).circuit, (decode p.1.1).localInput p.2 p.1.2) = true)) =
    encBool (circuitFamilyAccept ((decode p.1.1).circuit, (decode p.1.1).localInput p.2 p.1.2))
  cases circuitFamilyAccept ((decode p.1.1).circuit, (decode p.1.1).localInput p.2 p.1.2) <;> rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem allLocalAccept_computableInPolyTime :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => (List.range (tapeCount p.1)).all
        (fun i => decide ((decode p.1).Accepts p.2 i)))
      (encPair encBits encBits) encBool :=
  allWith localAccept_computableInPolyTime id'
    (unary_range' (tapeCount_computableInPolyTime.comp (fst encBits encBits)))

/-- `wirePair instance proof` is an accepted wirePair: the instance encoding is valid, `proof` has length
`proofLength`, and the local circuit accepts `proof` on every random string. -/
def Certificate (bits : List Bool) : Prop :=
  Valid (wirePairPrefix bits) ∧ (wirePairSuffix bits).length=(decode (wirePairPrefix bits)).proofLength ∧
    ∀ i < 2^(decode (wirePairPrefix bits)).coinLength,
      (decode (wirePairPrefix bits)).Accepts (wirePairSuffix bits) i

/-- The Boolean certificate checker: validate the instance, check that the certificate has
length `proofLength`, then evaluate the local circuit on each of the `tapeCount` random strings.
It agrees with `Certificate` by `certificateCheck_true_iff`. -/
def certificateCheck (bits : List Bool) : Bool :=
  validCheck (wirePairPrefix bits) &&
    (decide ((wirePairSuffix bits).length=(decode (wirePairPrefix bits)).proofLength) &&
      (List.range (tapeCount (wirePairPrefix bits))).all fun i =>
        decide ((decode (wirePairPrefix bits)).Accepts (wirePairSuffix bits) i))

theorem certificateCheck_true_iff (bits : List Bool) :
    certificateCheck bits=true ↔ Certificate bits := by
  simp only [certificateCheck,Bool.and_eq_true,validCheck_true_iff,List.all_eq_true,
    List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hv,hlen,hall⟩
    refine ⟨hv,hlen,?_⟩
    simpa only [tapeCount_eq _ hv.2] using hall
  · rintro ⟨hv,hlen,hall⟩
    refine ⟨hv,hlen,?_⟩
    simpa only [tapeCount_eq _ hv.2] using hall

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem certificateCheck_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => certificateCheck (wirePair p.1 p.2))
      (encPair encBits encBits) encBool := by
  have hinput := fst encBits encBits
  have hvalid := validCheck_computableInPolyTime.comp hinput
  have hlength := decide_eq' (length_bits.comp (snd encBits encBits))
    (proofLength_computableInPolyTime.comp hinput)
  apply (bool_and' hvalid (bool_and' hlength allLocalAccept_computableInPolyTime)).of_enc_eq
  intro p
  simp only [certificateCheck, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Function.comp_def]

/-- A global labeling: a `leftWidth`-bit label for each left vertex and a `rightWidth`-bit label
for each right vertex. -/
abbrev Instance.Labeling (I : Instance) :=
  (Fin I.leftCount → Fin I.leftWidth → Bool) × (Fin I.rightCount → Fin I.rightWidth → Bool)

/-- The input of the local circuit on random string `i` under a global labeling. -/
def Instance.labelInput (I : Instance) (h : I.Valid) (labels : I.Labeling) (i : ℕ) : List Bool :=
  wirePair I.publicInput (wirePair (tapeBits I.coinLength i)
    (wirePair (List.ofFn (labels.1 ⟨I.leftIndex i,I.leftIndex_lt h.1 i⟩))
      (List.ofFn (labels.2 ⟨I.rightIndex i,I.rightIndex_lt h.2.1 i⟩))))

/-- Every global labeling is represented by one certificate of length `proofLength` that gives
the same local circuit input on every random string. -/
theorem Instance.labeling_represent (I : Instance) (h : I.Valid) (labels : I.Labeling) :
    ∃ proof : List Bool, proof.length=I.proofLength ∧
      ∀ i, I.localInput i proof=I.labelInput h labels i := by
  let left := fun v : Fin I.leftCount => List.ofFn (labels.1 v)
  let right := fun v : Fin I.rightCount => List.ofFn (labels.2 v)
  obtain ⟨hlen,hl,hr⟩ := wordTables_reads I.leftCount I.rightCount I.leftWidth I.rightWidth
    left right (by intro v; exact List.length_ofFn) (by intro v; exact List.length_ofFn)
  refine ⟨(List.ofFn left).flatten++(List.ofFn right).flatten,hlen,?_⟩
  intro i
  have hleft := hl ⟨I.leftIndex i,I.leftIndex_lt h.1 i⟩
  have hright := hr ⟨I.rightIndex i,I.rightIndex_lt h.2.1 i⟩
  simp only [Instance.localInput,Instance.labelInput]
  rw [hleft,hright]

/-- A certificate of length `proofLength` decodes to a global labeling that gives the same local
circuit input on every random string. -/
theorem Instance.labeling_decode (I : Instance) (h : I.Valid) (proof : List Bool)
    (hlen : proof.length=I.proofLength) :
    ∃ labels : I.Labeling, ∀ i, I.localInput i proof=I.labelInput h labels i := by
  have hl (v : Fin I.leftCount) :
      ((proof.drop (v.val*I.leftWidth)).take I.leftWidth).length=I.leftWidth := by
    simp only [List.length_take,List.length_drop,hlen,Instance.proofLength]
    apply Nat.min_eq_left
    have hh := Nat.mul_le_mul_right I.leftWidth (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at hh
    omega
  have hr (v : Fin I.rightCount) :
      ((proof.drop (I.leftCount*I.leftWidth+v.val*I.rightWidth)).take I.rightWidth).length=I.rightWidth := by
    simp only [List.length_take,List.length_drop,hlen,Instance.proofLength]
    apply Nat.min_eq_left
    have hh := Nat.mul_le_mul_right I.rightWidth (Nat.succ_le_of_lt v.isLt)
    rw [Nat.succ_mul] at hh
    omega
  let left := fun v : Fin I.leftCount =>
    Cslib.BitString.ofList I.leftWidth ((proof.drop (v.val*I.leftWidth)).take I.leftWidth)
  let right := fun v : Fin I.rightCount =>
    Cslib.BitString.ofList I.rightWidth
      ((proof.drop (I.leftCount*I.leftWidth+v.val*I.rightWidth)).take I.rightWidth)
  refine ⟨(left,right),?_⟩
  intro i
  have hleft (v : Fin I.leftCount) : List.ofFn (left v)=
      (proof.drop (v.val*I.leftWidth)).take I.leftWidth := Cslib.BitString.ofFn_ofList (hl v)
  have hright (v : Fin I.rightCount) : List.ofFn (right v)=
      (proof.drop (I.leftCount*I.leftWidth+v.val*I.rightWidth)).take I.rightWidth :=
    Cslib.BitString.ofFn_ofList (hr v)
  simp only [Instance.localInput,Instance.labelInput,hleft,hright]

/-- The instance is valid and some global labeling makes the local circuit accept on every
random string. -/
def Instance.Satisfiable (I : Instance) : Prop :=
  ∃ h : I.Valid, ∃ labels : I.Labeling, ∀ i < 2^I.coinLength,
    circuitFamilyAccept (I.circuit, I.labelInput h labels i) = true

/-- The language of canonical encodings of satisfiable instances, defined through global
labelings. -/
def yesLanguage : Set (List Bool) :=
  {bits | canonicalize bits=bits ∧ (decode bits).Satisfiable}

/-- A word is in `yesLanguage` exactly when it has a certificate. -/
theorem certificate_iff (bits : List Bool) :
    bits ∈ yesLanguage ↔ ∃ proof : List Bool, Certificate (wirePair bits proof) := by
  constructor
  · rintro ⟨hcanon,hvalid,labels,hall⟩
    obtain ⟨proof,hlen,hreads⟩ := (decode bits).labeling_represent hvalid labels
    refine ⟨proof,?_⟩
    simp only [Certificate,wirePairPrefix_wirePair,wirePairSuffix_wirePair]
    refine ⟨⟨hcanon,hvalid⟩,hlen,?_⟩
    intro i hi
    unfold Instance.Accepts
    rw [hreads i]
    exact hall i hi
  · rintro ⟨proof,hcert⟩
    simp only [Certificate,wirePairPrefix_wirePair,wirePairSuffix_wirePair] at hcert
    obtain ⟨labels,hreads⟩ := (decode bits).labeling_decode hcert.1.2 proof hcert.2.1
    refine ⟨hcert.1.1,hcert.1.2,labels,?_⟩
    intro i hi
    have hh := hcert.2.2 i hi
    unfold Instance.Accepts at hh
    rw [hreads i] at hh
    exact hh

section

attribute [local irreducible] certificateCheck

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem yesLanguage_mem_frontierNP : yesLanguage ∈ Cslib.Complexity.NP encBits := by
  let verifier := fun p : List Bool × List Bool =>
    certificateCheck (wirePair p.1 (p.2.take (decode p.1).proofLength))
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2, verifier, ?_, ?_⟩
  · have hx := fst encBits encBits
    have hw := bitsTakeWithInput (snd encBits encBits) (proofLength_computableInPolyTime.comp hx)
    exact (certificateCheck_computableInPolyTime.comp (hx.prod hw)).of_enc_eq (fun _ => rfl)
  · intro bits
    rw [certificate_iff]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      encBits_apply]
    constructor
    · rintro ⟨proof, hproof⟩
      have hlen : proof.length = (decode bits).proofLength := by
        simpa only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] using hproof.2.1
      refine ⟨proof ++ List.replicate (2 * bits.length ^ 2 - proof.length) false, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate]
        have hbound := proofLength_le bits
        omega
      · change certificateCheck (wirePair bits
          ((proof ++ List.replicate (2 * bits.length ^ 2 - proof.length) false).take
            (decode bits).proofLength)) = true
        rw [← hlen, List.take_left]
        exact (certificateCheck_true_iff _).mpr hproof
    · rintro ⟨proof, _, hproof⟩
      exact ⟨proof.take (decode bits).proofLength, (certificateCheck_true_iff _).mp hproof⟩

end

end PCP.Succinct
