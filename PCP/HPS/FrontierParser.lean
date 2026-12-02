import PCP.HPS.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.ZMod

/-! Polynomial-time parsing of the unary headers in the exact QS₃ format. -/

namespace PCP.HPS.QuadEq

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A header ends at the first false bit. An unterminated header is malformed. -/
theorem readUnary_eq_prefixScan (bits : List Bool) :
    readUnary bits =
      let n := (bits.takeWhile id).length
      if n < bits.length then some (n, bits.drop (n + 1)) else none := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
      cases b
      · simp [readUnary]
      · simp only [readUnary, ih, List.takeWhile_cons, id, ite_true, List.length_cons]
        by_cases h : (bits.takeWhile id).length < bits.length
        · have hs : (bits.takeWhile id).length + 1 < bits.length + 1 := by omega
          simp [h, hs, List.drop_succ_cons]
        · have hs : ¬ (bits.takeWhile id).length + 1 < bits.length + 1 := by omega
          simp [h, hs]

theorem readUnary_computableInPolyTime :
    ComputableInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have hprefix : ComputableInPolyTime (fun bits : List Bool => bits.takeWhile id)
      encBits (encList encBool) :=
    takeWhileWithInput (pred := fun _ b => b)
      ComputableInDegree.bitsToList.computableInPolyTime (snd encBits encBool)
  have hn := (length encBool).comp hprefix
  have hn' := unary_add' hn (const 1)
  have hrest := ComputableInDegree.bitsDrop.computableInPolyTime.comp (id'.prod hn')
  apply (ite' (unary_lt' hn length_bits)
    ((optionSome _).comp (hn.prod hrest)) (const none)).of_enc_eq
  intro bits
  rw [readUnary_eq_prefixScan]
  simp only [Function.comp_apply, decide_eq_true_eq]

/-- Read the variable count, equation count, and coefficient payload. -/
def readQS3Headers (bits : List Bool) : Option (ℕ × ℕ × List Bool) := do
  let (numVars, rest) ← readUnary bits
  let (numEqs, payload) ← readUnary rest
  pure (numVars, numEqs, payload)

theorem readQS3Headers_computableInPolyTime :
    ComputableInPolyTime readQS3Headers encBits
      (encOption (encPair encUnary (encPair encUnary encBits))) := by
  let header := encPair encUnary encBits
  have hfirst := snd encBits header
  have hsecond := readUnary_computableInPolyTime.comp hfirst.snd'
  have hbody := optionMapWithInput (f := fun p q => (p.2.1, q)) hsecond
    ((fst (encPair encBits header) header).snd'.fst'.prod (snd (encPair encBits header) header))
  apply (optionElimWithInput
    (body := fun _ p => (readUnary p.2).map (fun q => (p.1, q)))
    readUnary_computableInPolyTime (const none) hbody).of_enc_eq
  intro bits
  cases h : readUnary bits with
  | none => simp [readQS3Headers, h]
  | some p =>
    rcases p with ⟨n, rest⟩
    cases h' : readUnary rest <;> simp [readQS3Headers, h, h', header]

/-- Decode a pair of bits as a coefficient, reserving `11` for failure. -/
def readCoeffPair : Bool × Bool → Option (ZMod 3)
  | (false, false) => some 0
  | (false, true) => some 1
  | (true, false) => some 2
  | (true, true) => none

/-- The coefficient scan reads from the right. The pending bit, when present, is
the right half of the next coefficient. A reserved code makes failure permanent. -/
def coeffReadStep (state : Option (Option Bool × List (ZMod 3))) (bit : Bool) :
    Option (Option Bool × List (ZMod 3)) := do
  let (pending, values) ← state
  match pending with
  | none => some (some bit, values)
  | some next => (readCoeffPair (bit, next)).map (fun a => (none, a :: values))

/-- Only a complete scan with no pending half-coefficient yields a coefficient list. -/
def finishCoeffRead (state : Option (Option Bool × List (ZMod 3))) :
    Option (List (ZMod 3)) := do
  let (pending, values) ← state
  if pending.isSome then none else some values

theorem finishCoeffRead_foldr (bits : List Bool) :
    finishCoeffRead (bits.foldr (fun b s => coeffReadStep s b) (some (none, []))) =
      readCoeffs bits := by
  induction bits using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons b c rest ih _ =>
    cases hr : rest.foldr (fun b s => coeffReadStep s b) (some (none, [])) with
    | none =>
      rw [hr] at ih
      simp only [List.foldr_cons, hr]
      cases b <;> cases c <;> simp [readCoeffs, ← ih, finishCoeffRead, coeffReadStep]
    | some state =>
      rcases state with ⟨pending, values⟩
      rw [hr] at ih
      simp only [List.foldr_cons, hr]
      cases pending with
      | none =>
        cases b <;> cases c <;>
          simp [readCoeffs, ← ih, coeffReadStep, finishCoeffRead, readCoeffPair]
      | some next =>
        cases next <;> cases b <;> cases c <;>
          simp [readCoeffs, ← ih, coeffReadStep, finishCoeffRead, readCoeffPair]

abbrev coeffReadData := encPair (encOption encBool) (encList (encZMod 3))

theorem coeffReadStep_computableInPolyTime :
    ComputableInPolyTime (fun p => coeffReadStep p.1 p.2)
      (encPair (encOption coeffReadData) encBool) (encOption coeffReadData) := by
  let input := encPair (encOption coeffReadData) encBool
  let present := encPair input coeffReadData
  let pending := encPair present encBool
  have hstate := fst (encOption coeffReadData) encBool
  have hdata := snd input coeffReadData
  have hbit := (fst input coeffReadData).snd'
  have hstart := (optionSome coeffReadData).comp
    (((optionSome encBool).comp hbit).prod hdata.snd')
  have hdecode : ComputableInPolyTime readCoeffPair
      (encPair encBool encBool) (encOption (encZMod 3)) := of_finite _
  have hvalue := hdecode.comp
    ((hbit.comp (fst present encBool)).prod (snd present encBool))
  have hrest := (snd input coeffReadData).snd'.comp
    (fst pending (encZMod 3) |>.fst')
  have hpush := optionMapWithInput (encC := coeffReadData)
    (f := fun p a => (none, a :: p.1.2.2)) hvalue
    ((const (encOut := encOption encBool) none).prod (cons' (snd pending (encZMod 3)) hrest))
  have hbody := optionElimWithInput
    (body := fun p b => (readCoeffPair (p.1.2, b)).map (fun a => (none, a :: p.2.2)))
    hdata.fst' hstart hpush
  apply (optionElimWithInput
    (body := fun p data => data.1.elim (some (some p.2, data.2))
      (fun b => (readCoeffPair (p.2, b)).map (fun a => (none, a :: data.2))))
    hstate (const none) hbody).of_enc_eq
  rintro ⟨state, bit⟩
  cases state with
  | none => rfl
  | some data =>
    rcases data with ⟨pending, values⟩
    cases pending <;> rfl

theorem finishCoeffRead_computableInPolyTime :
    ComputableInPolyTime finishCoeffRead (encOption coeffReadData)
      (encOption (encList (encZMod 3))) := by
  let input := encOption coeffReadData
  have hdata := snd input coeffReadData
  have hbody := ite' (optionIsSome hdata.fst') (const none)
    ((optionSome (encList (encZMod 3))).comp hdata.snd')
  apply (optionElimWithInput
    (body := fun _ data => if data.1.isSome then none else some data.2)
    (id' (encIn := input)) (const none) hbody).of_enc_eq
  intro state
  cases state <;> rfl

theorem coeffReadStep_growth (state : Option (Option Bool × List (ZMod 3))) (bit : Bool) :
    (encOption coeffReadData (coeffReadStep state bit)).length ≤
      (encOption coeffReadData state).length +
        (4 + (frame (encZMod 3 0)).length + (frame (encZMod 3 1)).length +
          (frame (encZMod 3 2)).length) := by
  rcases state with _ | ⟨pending, values⟩
  · simp [coeffReadStep]
  cases pending with
  | none =>
    simp only [coeffReadStep, Option.bind_eq_bind, Option.bind_some, encOption_some, List.length_cons,
      coeffReadData, length_encPair, encOption_none, List.length_nil, encBool_apply]
    omega
  | some next =>
    cases bit <;> cases next <;>
      simp only [coeffReadStep, Option.bind_eq_bind, Option.bind_some, readCoeffPair,
        Option.map_some, Option.map_none,
        encOption_some, encOption_none, List.length_cons, List.length_nil, coeffReadData,
        length_encPair, encBool_apply, encList_cons, List.length_append] <;>
      omega

theorem readCoeffs_computableInPolyTime :
    ComputableInPolyTime readCoeffs encBits (encOption (encList (encZMod 3))) := by
  have hreverse := ComputableInDegree.bitsToList.computableInPolyTime.comp bitsReverse
  have hfold := foldl_of_bounded_growth hreverse (const (some (none, [])))
    coeffReadStep_computableInPolyTime coeffReadStep_growth
  apply (finishCoeffRead_computableInPolyTime.comp hfold).of_enc_eq
  intro bits
  simp only [Function.comp_apply, List.foldl_reverse]
  rw [finishCoeffRead_foldr]

/-- Parse the headers and all coefficient symbols before validating the shape of the table. -/
def readQS3Fields (bits : List Bool) : Option (ℕ × ℕ × List (ZMod 3)) := do
  let (n, s, payload) ← readQS3Headers bits
  let coefficients ← readCoeffs payload
  pure (n, s, coefficients)

theorem readQS3Fields_computableInPolyTime :
    ComputableInPolyTime readQS3Fields encBits
      (encOption (encPair encUnary (encPair encUnary (encList (encZMod 3))))) := by
  let headers := encPair encUnary (encPair encUnary encBits)
  let fields := encList (encZMod 3)
  let input := encPair encBits headers
  have hheaders := snd encBits headers
  have hcoeffs := readCoeffs_computableInPolyTime.comp hheaders.snd'.snd'
  have hprefix := (fst input fields).snd'
  have hbody := optionMapWithInput
    (f := fun p xs => (p.2.1, p.2.2.1, xs)) hcoeffs
    (hprefix.fst'.prod (hprefix.snd'.fst'.prod (snd input fields)))
  apply (optionElimWithInput
    (body := fun _ p => (readCoeffs p.2.2).map (fun xs => (p.1, p.2.1, xs)))
    readQS3Headers_computableInPolyTime (const none) hbody).of_enc_eq
  intro bits
  cases h : readQS3Headers bits with
  | none => simp [readQS3Fields, h]
  | some p =>
    rcases p with ⟨n, s, payload⟩
    cases h' : readCoeffs payload <;> simp [readQS3Fields, h, h', fields]

theorem qs3RowWidth_computableInPolyTime :
    ComputableInPolyTime qs3RowWidth encUnary encUnary := by
  have hn := id' (encIn := encUnary)
  exact unary_add' (unary_add' (const 1) hn) (unary_mul' hn hn)

/-- Check the exact number of coefficients after reading the headers and the payload. -/
def qs3FieldsCountValid (fields : ℕ × ℕ × List (ZMod 3)) : Bool :=
  decide (fields.2.2.length = fields.2.1 * qs3RowWidth fields.1)

theorem qs3FieldsCountValid_computableInPolyTime :
    ComputableInPolyTime qs3FieldsCountValid
      (encPair encUnary (encPair encUnary (encList (encZMod 3)))) encBool := by
  let tail := encPair encUnary (encList (encZMod 3))
  have htail := snd encUnary tail
  have hcount := (length (encZMod 3)).comp htail.snd'
  have hwidth := qs3RowWidth_computableInPolyTime.comp (fst encUnary tail)
  exact unary_eq' hcount (unary_mul' htail.fst' hwidth)

theorem qs3Get_computableInPolyTime :
    ComputableInPolyTime (fun p : List (ZMod 3) × ℕ => qs3Get p.1 p.2)
      (encPair (encList (encZMod 3)) encUnary) (encZMod 3) := by
  let values := encList (encZMod 3)
  have hdrop := listDropWithInput (fst values encUnary) (snd values encUnary)
  have hhead := (head? (encZMod 3)).comp hdrop
  have h := optionGetDWithInput hhead (const 0)
  exact h.of_enc_eq fun p => by
    simp only [qs3Get, List.getD_eq_getElem?_getD, Function.comp_apply, List.head?_drop]

/-- The Frontier parser and the table decoder consume the same headers and payload. -/
theorem decodeTable_eq_readQS3Fields (bits : List Bool) :
    decodeTable bits = (do
      let (n, s, coefficients) ← readQS3Fields bits
      if h : coefficients.length = s * qs3RowWidth n then
        if hp : qs3PaddingZero n s coefficients then
          if hn : qs3RowsNonconstant n s coefficients then
            some ⟨n, s, coefficients, h, hp, hn⟩
          else none
        else none
      else none) := by
  unfold decodeTable readQS3Fields readQS3Headers
  cases h : readUnary bits with
  | none => rfl
  | some first =>
    rcases first with ⟨n, rest⟩
    cases h' : readUnary rest with
    | none => simp [h']
    | some second =>
      rcases second with ⟨s, payload⟩
      cases h'' : readCoeffs payload <;> simp [h', h'']

end PCP.HPS.QuadEq
