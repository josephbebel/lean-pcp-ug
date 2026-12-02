import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! Bit framing for the label-cover wire format. -/

namespace UniqueGames.DKKMS

/-- Double the first word's bits, mark its end with `01`, and append the second word. -/
def wirePair (x y : List Bool) : List Bool :=
  (x.flatMap (fun b => [b, b]) ++ [false, true]) ++ y

@[simp] theorem wirePair_length (x y : List Bool) :
    (wirePair x y).length = 2 * x.length + 2 + y.length := by
  induction x with
  | nil => simp [wirePair] <;> omega
  | cons b x ih =>
    simp [wirePair] at ih ⊢
    omega

/-- Scan doubled bits into a reversed accumulator until reaching the separator. -/
def readWirePair (reversed : List Bool) : List Bool → Option (List Bool × List Bool)
  | first :: second :: rest =>
    if first = second then readWirePair (first :: reversed) rest
    else if first then none else some (reversed.reverse, rest)
  | _ => none

/-- Decode a frame, preserving the second word verbatim. -/
def decodeWirePair? (input : List Bool) : Option (List Bool × List Bool) :=
  readWirePair [] input

/-- Project the suffix, returning the empty word on malformed frames. -/
def wirePairSuffix (w : List Bool) : List Bool :=
  (decodeWirePair? w).elim [] Prod.snd

/-- The complete doubled bits before the first mismatched or incomplete pair. -/
def wirePairPrefix : List Bool → List Bool
  | false :: false :: rest => false :: wirePairPrefix rest
  | true :: true :: rest => true :: wirePairPrefix rest
  | _ => []

theorem readWirePair_wirePair (reversed x y : List Bool) :
    readWirePair reversed (wirePair x y) = some (reversed.reverse ++ x, y) := by
  induction x generalizing reversed with
  | nil => simp [wirePair, readWirePair]
  | cons b x ih =>
    change readWirePair reversed (b :: b :: wirePair x y) = _
    simp [readWirePair, ih, List.reverse_cons, List.append_assoc]

@[simp] theorem decodeWirePair?_wirePair (x y : List Bool) :
    decodeWirePair? (wirePair x y) = some (x, y) := by
  simpa [decodeWirePair?] using readWirePair_wirePair [] x y

@[simp] theorem wirePairPrefix_wirePair (x y : List Bool) :
    wirePairPrefix (wirePair x y) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change wirePairPrefix (b :: b :: wirePair x y) = b :: x
    cases b <;> simp [wirePairPrefix, ih]

@[simp] theorem wirePairSuffix_wirePair (x y : List Bool) :
    wirePairSuffix (wirePair x y) = y := by
  simp [wirePairSuffix]

theorem wirePair_inj {x₁ x₂ y₁ y₂ : List Bool} (h : wirePair x₁ y₁ = wirePair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg decodeWirePair? h
  simpa only [decodeWirePair?_wirePair, Option.some.injEq, Prod.mk.injEq] using h'

theorem eq_wirePair_of_decodeWirePair {input x y : List Bool}
    (h : decodeWirePair? input = some (x, y)) : input = wirePair x y := by
  have scan (reversed input : List Bool) :
      ∀ {x y : List Bool}, readWirePair reversed input = some (x, y) →
        ∃ word, x = reversed.reverse ++ word ∧ input = wirePair word y := by
    induction input using List.twoStepInduction generalizing reversed with
    | nil => simp [readWirePair]
    | singleton b => simp [readWirePair]
    | cons_cons first second rest ih _ =>
      intro x y h
      by_cases heq : first = second
      · subst second
        simp [readWirePair] at h
        obtain ⟨word, rfl, rfl⟩ := ih (first :: reversed) h
        exact ⟨first :: word, by simp [List.reverse_cons, List.append_assoc], rfl⟩
      · cases first <;> cases second <;> simp [readWirePair] at heq h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], by simp, rfl⟩
  obtain ⟨word, rfl, heq⟩ := scan [] input h
  exact heq

theorem decodeWirePair_length {input x y : List Bool}
    (h : decodeWirePair? input = some (x, y)) :
    input.length = 2 * x.length + 2 + y.length := by
  rw [eq_wirePair_of_decodeWirePair h, wirePair_length]

theorem wirePairSuffix_length_le (input : List Bool) :
    (wirePairSuffix input).length ≤ input.length := by
  unfold wirePairSuffix
  cases h : decodeWirePair? input with
  | none => simp
  | some fields =>
    obtain ⟨x, y⟩ := fields
    rw [decodeWirePair_length h]
    simp

open Turing.MultiTapeTM in
/-- Frontier compiles the wire-pair writer from a typed pair of raw words. -/
theorem wirePair_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => wirePair p.1 p.2)
      (encPair encBits encBits) encBits := by
  let enc := encPair encBits encBits
  have hduplicate : ComputableInPolyTime (fun b : Bool => [b, b]) encBool encBits := by
    apply (ComputableInPolyTime.ite (encC := encBool) ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true, true]) (ComputableInPolyTime.const [false, false])).of_enc_eq
    intro b
    cases b <;> rfl
  have hbody : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.flatMap fun b => [b, b])
      enc encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (f := fun _ b => [b, b])
      (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst encBits encBits))
      (hduplicate.comp (ComputableInPolyTime.snd enc encBool))
  have hsuffix := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.const [false, true]) (ComputableInPolyTime.snd encBits encBits)
  apply (ComputableInPolyTime.bitsAppend hbody hsuffix).of_enc_eq
  intro p
  exact List.append_assoc _ _ _

end UniqueGames.DKKMS
