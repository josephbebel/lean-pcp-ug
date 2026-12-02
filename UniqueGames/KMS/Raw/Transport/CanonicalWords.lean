import UniqueGames.DKKMS.Statements
import UniqueGames.KMS.Raw.RelationTableCarrier

/-!
# UniqueGames.KMS: fixed-width relation-table transport

The uniform carrier uses the source-indexed width
`localCharacteristicBLCOrderedPairBitWidthAt ell k m`, while the existing semantic scan is indexed
by the bundled source table.  This leaf proves the exact inverse width transport and applies it to
the accepted slot set, recovering the proof-indexed canonical relation table without placing its
witnesses in finite control.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

def rawCanonicalWordFromAt
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m)
    (word : Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :
    Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool :=
  fun i => word (Fin.cast
    ((localCharacteristicBLCOrderedPairBitWidth_eq_at I ell k).trans
      (congrArg (localCharacteristicBLCOrderedPairBitWidthAt ell k) hI)) i)

theorem rawCanonicalWordFromAt_rawCanonicalWordAt
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m)
    (word : Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) :
    rawCanonicalWordFromAt (ell := ell) (k := k) I hI
        (rawCanonicalWordAt (ell := ell) (k := k) I hI word) = word := by
  funext i
  simp [rawCanonicalWordFromAt, rawCanonicalWordAt]

theorem rawCanonicalWordAt_rawCanonicalWordFromAt
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m)
    (word : Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :
    rawCanonicalWordAt (ell := ell) (k := k) I hI
        (rawCanonicalWordFromAt (ell := ell) (k := k) I hI word) = word := by
  funext i
  simp [rawCanonicalWordFromAt, rawCanonicalWordAt]

theorem rawCanonicalWordFromAt_injective
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m) :
    Function.Injective (rawCanonicalWordFromAt (ell := ell) (k := k) I hI) := by
  intro a b hab
  have htransport := congrArg
    (rawCanonicalWordAt (ell := ell) (k := k) I hI) hab
  simpa only [rawCanonicalWordAt_rawCanonicalWordFromAt] using htransport

noncomputable def rawCanonicalWordFromAtEmbedding
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m) :
    (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) ↪
      (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) :=
  ⟨rawCanonicalWordFromAt (ell := ell) (k := k) I hI,
    rawCanonicalWordFromAt_injective (ell := ell) (k := k) I hI⟩

noncomputable def rawCanonicalWordFromAtFinsetImage
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m)
    (table : Finset (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool)) :
    Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) :=
  table.image (rawCanonicalWordFromAtEmbedding I hI)

theorem rawCanonicalWordFromAtFinsetImage_filterMap_eq
    {m ell k : ℕ}
    (I : UniqueGames.DKKMS.BundledThreeLin)
    (hI : I.m = m)
    {α : Type*}
    (slots : List α)
    (word : α → Option (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool)) :
    (slots.filterMap (fun slot =>
      Option.map (rawCanonicalWordAt (ell := ell) (k := k) I hI) (word slot))).toFinset.image
        (rawCanonicalWordFromAtEmbedding I hI) =
      (slots.filterMap word).toFinset := by
  induction slots with
  | nil => simp
  | cons slot slots ih =>
      cases hword : word slot with
      | none =>
          simp [hword, ih]
      | some w =>
          have hcongr := congrArg
            (fun s : Finset (Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) =>
              insert w s) ih
          simpa [hword, rawCanonicalWordFromAtEmbedding,
            rawCanonicalWordFromAt_rawCanonicalWordAt] using hcongr

theorem rawCanonicalWordFromAtFinsetImage_rawScan_eq
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthinPhysical
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I (by
      change (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m = m
      rfl)
      (rawRelationSlotCanonicalWords? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
          (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k) T))).toFinset =
      rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
        (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree := by
  dsimp only
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
    ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
  let hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
    ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
  let hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
    ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let hI : I.m = m := by
    change (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m = m
    rfl
  let slots := rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k) T
  rw [rawRelationSlotCanonicalWords?_wireBuffers_eq source slots
    hcardMachine hthinPhysical hdegreePhysical]
  change rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I hI
      ((slots.filterMap (fun slot => Option.map
        (rawCanonicalWordAt (ell := ell) (k := k) I hI)
          (rawCandidatePairScanSlotWord (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree slot))).toFinset) =
    rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
      (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree
  unfold rawCanonicalWordFromAtFinsetImage
  rw [rawCanonicalWordFromAtFinsetImage_filterMap_eq
    (ell := ell) (k := k) I hI slots
    (rawCandidatePairScanSlotWord (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree)]
  exact congrArg List.toFinset
    (rawCandidatePairScanSlots_filterMap_eq_words
      (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree)

theorem rawCanonicalWordFromAtFinsetImage_rawScan_eq_encoded
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthinPhysical
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I (by
      change (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m = m
      rfl)
      (rawRelationSlotCanonicalWords? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
          (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k) T))).toFinset =
      encodedLocalCharacteristicBLCRelationTableFromRawScan
        (n := n) (m := m) (ell := ell) (k := k) T hcard hthin hdegree hell := by
  dsimp only
  calc
    rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableToBundled
          (ExecutableSourceEncoding.Raw.sourceTableDecode source)
          (ExecutableSourceEncoding.Raw.sourceCardValid_condition source
            ((rawSourceRowsCardMachineValid?_iff source).1 hcardMachine))
          (ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source (by
            rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
            exact hthinPhysical))
          (ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source
            ((rawSourceDegreePhysical?_iff source).1 hdegreePhysical))) (by rfl)
        (rawRelationSlotCanonicalWords? (n := n) (m := m) (ell := ell) (k := k)
          (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
            (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source)))).toFinset =
      rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical
        (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
        (ExecutableSourceEncoding.Raw.sourceCardValid_condition source
          ((rawSourceRowsCardMachineValid?_iff source).1 hcardMachine))
        (ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source (by
          rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
          exact hthinPhysical))
        (ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source
          ((rawSourceDegreePhysical?_iff source).1 hdegreePhysical)) := by
          exact rawCanonicalWordFromAtFinsetImage_rawScan_eq source hell
            hcardMachine hthinPhysical hdegreePhysical
    _ = encodedLocalCharacteristicBLCRelationTableFromRawScan
        (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
        (ExecutableSourceEncoding.Raw.sourceCardValid_condition source
          ((rawSourceRowsCardMachineValid?_iff source).1 hcardMachine))
        (ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source (by
          rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
          exact hthinPhysical))
        (ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source
          ((rawSourceDegreePhysical?_iff source).1 hdegreePhysical)) hell := by
      rw [rawEncodedLocalCharacteristicBLCRelationTableFromRawScanCanonical_eq_scan,
        encodedLocalCharacteristicBLCRelationTableFromRawScan_eq_scan]

theorem rawCanonicalWordFromAtFinsetImage_rawBitsDirect_eq_some
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthinPhysical
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
    encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect n m ell k hell source =
      some ⟨I,
        rawCanonicalWordFromAtFinsetImage (ell := ell) (k := k) I (by
          change (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).m = m
          rfl)
          (rawRelationSlotCanonicalWords? (n := n) (m := m) (ell := ell) (k := k)
            (rawRelationSlotWireBuffers (n := n) (m := m) (ell := ell) (k := k) source
              (rawCandidatePairScanSlots (n := n) (m := m) (ell := ell) (k := k) T))).toFinset⟩ := by
  dsimp only
  have hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
  have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  have hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
  simp [encodedLocalCharacteristicBLCRelationTableFromRawBitsDirect,
    hcardSemantic, hthinSemantic, hdegreeSemantic]
  exact (rawCanonicalWordFromAtFinsetImage_rawScan_eq_encoded source hell
    hcardMachine hthinPhysical hdegreePhysical).symm

end
end UniqueGames.KMS.ComputationalEncoding
