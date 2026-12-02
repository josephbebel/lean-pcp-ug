import PCP.HPS.Encoding
import UniqueGames.DKKMS.WirePair
import PCP.DHK.FieldWord
import PCP.DHK.AlgebraicDecoder
import PCP.BGHSV05.Arithmetization

/-!
# Concrete DHK algebraic-decoder serialization

This file serializes the finite first-order descriptions produced by an algebraic PCP decoder in
the modular composition of Dinur–Harsha–Kindler (DHK), *Polynomially Low Error PCPs with
polyloglog n Queries via Modular Composition*.  Field elements use fixed-width binary words,
while algebraic circuits use a prefix traversal with self-delimiting constructor tags.  Every
decoder preserves the unconsumed suffix, so the circuit codec can be used directly inside the
generated-tuple codec.
-/

namespace PCP.DHK
namespace Encoding

open PCP.BGHSV05 UniqueGames.DKKMS

/-! ### Algebraic circuits -/

/--
Preorder encoding of an algebraic circuit.  Tags `0,1,2,3,4` respectively denote variables,
constants, addition, multiplication, and `letIn`.  Variables have unary numeric payloads and
constants have fixed-width binary payloads.
-/
def encodeAlgCircuit (fieldBits : ℕ) :
    {n : ℕ} → AlgCircuit (ZMod p) n → List Bool
  | _, .var i => PCP.HPS.QuadEq.unaryBits 0 ++ PCP.HPS.QuadEq.unaryBits i.val
  | _, .const c => PCP.HPS.QuadEq.unaryBits 1 ++ encodeZMod fieldBits p c
  | _, .add a b => PCP.HPS.QuadEq.unaryBits 2 ++ encodeAlgCircuit fieldBits a ++
      encodeAlgCircuit fieldBits b
  | _, .mul a b => PCP.HPS.QuadEq.unaryBits 3 ++ encodeAlgCircuit fieldBits a ++
      encodeAlgCircuit fieldBits b
  | _, .letIn e b => PCP.HPS.QuadEq.unaryBits 4 ++ encodeAlgCircuit fieldBits e ++
      encodeAlgCircuit fieldBits b

theorem encodeAlgCircuit_ne_nil {p fieldBits n : ℕ}
    (C : AlgCircuit (ZMod p) n) : encodeAlgCircuit fieldBits C ≠ [] := by
  cases C <;> simp [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits]

/-- Fuelled prefix parser for algebraic circuits. -/
def decodeAlgCircuitAux : ℕ → (p fieldBits n : ℕ) → List Bool →
    Option (AlgCircuit (ZMod p) n × List Bool)
  | 0, _, _, _, _ => none
  | fuel + 1, p, fieldBits, n, bits =>
      match PCP.HPS.QuadEq.readUnary bits with
      | none => none
      | some (tag, rest) =>
          match tag with
          | 0 =>
              match PCP.HPS.QuadEq.readUnary rest with
              | none => none
              | some (i, tail) =>
                  if h : i < n then some (.var ⟨i, h⟩, tail) else none
          | 1 =>
              if _h : fieldBits ≤ rest.length then
                some (.const (decodeZMod p (rest.take fieldBits)), rest.drop fieldBits)
              else
                none
          | 2 =>
              match decodeAlgCircuitAux fuel p fieldBits n rest with
              | none => none
              | some (a, rest') =>
                  match decodeAlgCircuitAux fuel p fieldBits n rest' with
                  | some (b, tail) => some (.add a b, tail)
                  | none => none
          | 3 =>
              match decodeAlgCircuitAux fuel p fieldBits n rest with
              | none => none
              | some (a, rest') =>
                  match decodeAlgCircuitAux fuel p fieldBits n rest' with
                  | some (b, tail) => some (.mul a b, tail)
                  | none => none
          | 4 =>
              match decodeAlgCircuitAux fuel p fieldBits n rest with
              | none => none
              | some (e, rest') =>
                  match decodeAlgCircuitAux fuel p fieldBits (n + 1) rest' with
                  | some (b, tail) => some (.letIn e b, tail)
                  | none => none
          | _ => none

/-- Parse one algebraic circuit and retain the unconsumed suffix. -/
def decodeAlgCircuit (p fieldBits n : ℕ) (bits : List Bool) :
    Option (AlgCircuit (ZMod p) n × List Bool) :=
  decodeAlgCircuitAux (bits.length + 1) p fieldBits n bits

theorem decodeAlgCircuitAux_encode {p fieldBits : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) :
    ∀ (fuel n : ℕ) (C : AlgCircuit (ZMod p) n) (rest : List Bool),
      (encodeAlgCircuit fieldBits C ++ rest).length ≤ fuel →
        decodeAlgCircuitAux fuel p fieldBits n
          (encodeAlgCircuit fieldBits C ++ rest) = some (C, rest) := by
  intro fuel
  induction fuel with
  | zero =>
      intro n C rest h
      cases hC : encodeAlgCircuit fieldBits C with
      | nil => exact False.elim ((encodeAlgCircuit_ne_nil C) hC)
      | cons a as => simp [hC, List.length_append] at h
  | succ fuel ih =>
      intro n C rest h
      induction C generalizing rest with
      | var i =>
          simp [decodeAlgCircuitAux, encodeAlgCircuit]
      | const c =>
          simp [decodeAlgCircuitAux, encodeAlgCircuit, decodeZMod_encode hp]
      | add a b ihA ihB =>
          have htail :
              (encodeAlgCircuit fieldBits a ++ encodeAlgCircuit fieldBits b ++ rest).length ≤
                fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have ha :
              (encodeAlgCircuit fieldBits a ++
                (encodeAlgCircuit fieldBits b ++ rest)).length ≤ fuel := by
            simpa [List.append_assoc] using htail
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at ha ⊢
            omega
          simp [decodeAlgCircuitAux, encodeAlgCircuit,
            ih _ a (encodeAlgCircuit fieldBits b ++ rest) ha,
            ih _ b rest hb, List.append_assoc]
      | mul a b ihA ihB =>
          have htail :
              (encodeAlgCircuit fieldBits a ++ encodeAlgCircuit fieldBits b ++ rest).length ≤
                fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have ha :
              (encodeAlgCircuit fieldBits a ++
                (encodeAlgCircuit fieldBits b ++ rest)).length ≤ fuel := by
            simpa [List.append_assoc] using htail
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at ha ⊢
            omega
          simp [decodeAlgCircuitAux, encodeAlgCircuit,
            ih _ a (encodeAlgCircuit fieldBits b ++ rest) ha,
            ih _ b rest hb, List.append_assoc]
      | letIn e b ihE ihB =>
          have htail :
              (encodeAlgCircuit fieldBits e ++ encodeAlgCircuit fieldBits b ++ rest).length ≤
                fuel := by
            simp only [encodeAlgCircuit, PCP.HPS.QuadEq.unaryBits, List.length_replicate, List.length_singleton, List.length_append] at h ⊢
            omega
          have he :
              (encodeAlgCircuit fieldBits e ++
                (encodeAlgCircuit fieldBits b ++ rest)).length ≤ fuel := by
            simpa [List.append_assoc] using htail
          have hb : (encodeAlgCircuit fieldBits b ++ rest).length ≤ fuel := by
            simp only [List.length_append] at he ⊢
            omega
          simp [decodeAlgCircuitAux, encodeAlgCircuit,
            ih _ e (encodeAlgCircuit fieldBits b ++ rest) he,
            ih _ b rest hb, List.append_assoc]

/-- Decoding an encoded algebraic circuit recovers the circuit and exact suffix. -/
theorem decodeAlgCircuit_encode {p fieldBits n : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) (C : AlgCircuit (ZMod p) n) (rest : List Bool) :
    decodeAlgCircuit p fieldBits n (encodeAlgCircuit fieldBits C ++ rest) =
      some (C, rest) := by
  unfold decodeAlgCircuit
  apply decodeAlgCircuitAux_encode hp
  simp [List.length_append]

/-- Exact structural bit length of an algebraic-circuit encoding. -/
def encodeAlgCircuitLength (fieldBits : ℕ) :
    {n : ℕ} → AlgCircuit (ZMod p) n → ℕ
  | _, .var i => i.val + 2
  | _, .const _ => fieldBits + 2
  | _, .add a b => 3 + encodeAlgCircuitLength fieldBits a +
      encodeAlgCircuitLength fieldBits b
  | _, .mul a b => 4 + encodeAlgCircuitLength fieldBits a +
      encodeAlgCircuitLength fieldBits b
  | _, .letIn e b => 5 + encodeAlgCircuitLength fieldBits e +
      encodeAlgCircuitLength fieldBits b

theorem encodeAlgCircuit_length {p fieldBits n : ℕ}
    (C : AlgCircuit (ZMod p) n) :
    (encodeAlgCircuit fieldBits C).length = encodeAlgCircuitLength fieldBits C := by
  have unaryBits_length (i : ℕ) : (PCP.HPS.QuadEq.unaryBits i).length = i + 1 := by
    simp [PCP.HPS.QuadEq.unaryBits]
  induction C with
  | var i =>
      simp [encodeAlgCircuit, encodeAlgCircuitLength, unaryBits_length]
      omega
  | const c =>
      simp [encodeAlgCircuit, encodeAlgCircuitLength, unaryBits_length]
      omega
  | add a b iha ihb =>
      simp [encodeAlgCircuit, encodeAlgCircuitLength, unaryBits_length, iha, ihb]
      omega
  | mul a b iha ihb =>
      simp [encodeAlgCircuit, encodeAlgCircuitLength, unaryBits_length, iha, ihb]
      omega
  | letIn e b ihe ihb =>
      simp [encodeAlgCircuit, encodeAlgCircuitLength, unaryBits_length, ihe, ihb]
      omega

/-! ### Finite query and circuit slots -/

/--
Prefix a suffix by `count` binary words in `Fin` order.  Complexitylib's pairing codec makes each
word self-delimiting without changing the suffix.
-/
def encodeFinWords : (count : ℕ) → (Fin count → List Bool) → List Bool → List Bool
  | 0, _, suffix => suffix
  | count + 1, words, suffix =>
      wirePair (words 0)
        (encodeFinWords count (fun i => words i.succ) suffix)

/-- Parse `count` paired binary words into their original finite indexing function. -/
def decodeFinWords : (count : ℕ) → List Bool →
    Option ((Fin count → List Bool) × List Bool)
  | 0, bits => some (fun i => Fin.elim0 i, bits)
  | count + 1, bits =>
      match decodeWirePair? bits with
      | none => none
      | some (word, rest) =>
          match decodeFinWords count rest with
          | none => none
          | some (words, tail) => some (Fin.cases word words, tail)

theorem decodeFinWords_encode :
    ∀ (count : ℕ) (words : Fin count → List Bool) (suffix : List Bool),
      decodeFinWords count (encodeFinWords count words suffix) =
        some (words, suffix) := by
  intro count
  induction count with
  | zero =>
      intro words suffix
      have hwords : words = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      simp [encodeFinWords, decodeFinWords, hwords]
  | succ count ih =>
      intro words suffix
      rw [show encodeFinWords (count + 1) words suffix =
        wirePair (words 0)
          (encodeFinWords count (fun i => words i.succ) suffix) by rfl]
      simp only [decodeFinWords, decodeWirePair?_wirePair]
      rw [ih]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl

/-- Successful fixed-family decoding reconstructs the exact nested pair encoding. -/
theorem eq_encodeFinWords_of_decode_eq_some :
    ∀ (count : ℕ) (bits : List Bool) (words : Fin count → List Bool)
      (suffix : List Bool),
      decodeFinWords count bits = some (words, suffix) →
        bits = encodeFinWords count words suffix := by
  intro count
  induction count with
  | zero =>
      intro bits words suffix hdecode
      simp only [decodeFinWords, Option.some.injEq, Prod.mk.injEq] at hdecode
      rcases hdecode with ⟨hwords, hsuffix⟩
      subst words
      subst suffix
      rfl
  | succ count ih =>
      intro bits words suffix hdecode
      cases hpair : decodeWirePair? bits with
      | none => simp [decodeFinWords, hpair] at hdecode
      | some decoded =>
          obtain ⟨word, rest⟩ := decoded
          cases htail : decodeFinWords count rest with
          | none => simp [decodeFinWords, hpair, htail] at hdecode
          | some decodedTail =>
              obtain ⟨tailWords, tail⟩ := decodedTail
              simp only [decodeFinWords, hpair, htail, Option.some.injEq,
                Prod.mk.injEq] at hdecode
              rcases hdecode with ⟨hwords, hsuffix⟩
              have hbits := eq_wirePair_of_decodeWirePair hpair
              have hrest := ih rest tailWords tail htail
              subst words
              subst suffix
              rw [hbits, hrest]
              rfl

/-- Bit cost of the finite word prefix, excluding its arbitrary suffix. -/
def encodeFinWordsLength : (count : ℕ) → (Fin count → List Bool) → ℕ
  | 0, _ => 0
  | count + 1, words =>
      2 * (words 0).length + 2 +
        encodeFinWordsLength count (fun i => words i.succ)

theorem encodeFinWords_length :
    ∀ (count : ℕ) (words : Fin count → List Bool) (suffix : List Bool),
      (encodeFinWords count words suffix).length =
        encodeFinWordsLength count words + suffix.length := by
  intro count
  induction count with
  | zero => simp [encodeFinWords, encodeFinWordsLength]
  | succ count ih =>
      intro words suffix
      rw [show encodeFinWords (count + 1) words suffix =
        wirePair (words 0)
          (encodeFinWords count (fun i => words i.succ) suffix) by rfl]
      rw [wirePair_length, ih]
      simp [encodeFinWordsLength]
      omega

theorem encodeFinWords_append :
    ∀ (count : ℕ) (words : Fin count → List Bool) (left right : List Bool),
      encodeFinWords count words left ++ right =
        encodeFinWords count words (left ++ right) := by
  intro count
  induction count with
  | zero => simp [encodeFinWords]
  | succ count ih =>
      intro words left right
      simp only [encodeFinWords]
      simp [wirePair, ih, List.append_assoc]

/--
Serialize a finite family of equal-arity algebraic circuits in `Fin` order.  Each complete circuit
word is enveloped once by `pair`, so a string machine can locate circuit boundaries without
interpreting the recursive circuit syntax.
-/
def encodeFinAlgCircuits (fieldBits : ℕ) :
    (count : ℕ) → (Fin count → AlgCircuit (ZMod p) n) → List Bool
  | 0, _ => []
  | count + 1, circuits =>
      wirePair (encodeAlgCircuit fieldBits (circuits 0))
        (encodeFinAlgCircuits fieldBits count (fun i => circuits i.succ))

/-- Parse a known number of equal-arity algebraic circuits. -/
def decodeFinAlgCircuits (p fieldBits n : ℕ) :
    (count : ℕ) → List Bool →
      Option ((Fin count → AlgCircuit (ZMod p) n) × List Bool)
  | 0, bits => some (fun i => Fin.elim0 i, bits)
  | count + 1, bits =>
      match decodeWirePair? bits with
      | none => none
      | some (circuitWord, rest) =>
          match decodeAlgCircuit p fieldBits n circuitWord with
          | none => none
          | some (circuit, []) =>
              match decodeFinAlgCircuits p fieldBits n count rest with
              | none => none
              | some (circuits, tail) => some (Fin.cases circuit circuits, tail)
          | some (_, _ :: _) => none

theorem decodeFinAlgCircuits_encode {p fieldBits n : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits) :
    ∀ (count : ℕ) (circuits : Fin count → AlgCircuit (ZMod p) n)
      (suffix : List Bool),
      decodeFinAlgCircuits p fieldBits n count
          (encodeFinAlgCircuits fieldBits count circuits ++ suffix) =
        some (circuits, suffix) := by
  intro count
  induction count with
  | zero =>
      intro circuits suffix
      have hcircuits : circuits = fun i => Fin.elim0 i := by
        funext i
        exact Fin.elim0 i
      simp [encodeFinAlgCircuits, decodeFinAlgCircuits, hcircuits]
  | succ count ih =>
      intro circuits suffix
      rw [show encodeFinAlgCircuits fieldBits (count + 1) circuits =
        wirePair (encodeAlgCircuit fieldBits (circuits 0))
          (encodeFinAlgCircuits fieldBits count (fun i => circuits i.succ)) by rfl]
      rw [show wirePair (encodeAlgCircuit fieldBits (circuits 0))
          (encodeFinAlgCircuits fieldBits count (fun i => circuits i.succ)) ++ suffix =
        wirePair (encodeAlgCircuit fieldBits (circuits 0))
          (encodeFinAlgCircuits fieldBits count (fun i => circuits i.succ) ++ suffix) by
        simp [wirePair, List.append_assoc]]
      simp only [decodeFinAlgCircuits, decodeWirePair?_wirePair]
      have hdecode : decodeAlgCircuit p fieldBits n
          (encodeAlgCircuit fieldBits (circuits 0)) = some (circuits 0, []) := by
        simpa only [List.append_nil] using
          decodeAlgCircuit_encode hp (circuits 0) []
      rw [hdecode]
      simp only
      rw [ih]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl

/-- Structural bit cost of a finite family of algebraic circuits. -/
def encodeFinAlgCircuitsLength (fieldBits : ℕ) :
    (count : ℕ) → (Fin count → AlgCircuit (ZMod p) n) → ℕ
  | 0, _ => 0
  | count + 1, circuits =>
      2 * encodeAlgCircuitLength fieldBits (circuits 0) + 2 +
        encodeFinAlgCircuitsLength fieldBits count (fun i => circuits i.succ)

theorem encodeFinAlgCircuits_length {p fieldBits n : ℕ} :
    ∀ (count : ℕ) (circuits : Fin count → AlgCircuit (ZMod p) n),
      (encodeFinAlgCircuits fieldBits count circuits).length =
        encodeFinAlgCircuitsLength fieldBits count circuits := by
  intro count
  induction count with
  | zero => simp [encodeFinAlgCircuits, encodeFinAlgCircuitsLength]
  | succ count ih =>
      intro circuits
      rw [show encodeFinAlgCircuits fieldBits (count + 1) circuits =
        wirePair (encodeAlgCircuit fieldBits (circuits 0))
          (encodeFinAlgCircuits fieldBits count (fun i => circuits i.succ)) by rfl]
      simp [encodeAlgCircuit_length, encodeFinAlgCircuitsLength, ih]

/-! ### Structural views of encoded tuples -/

/-- A generated tuple at the string-transport layer: circuit descriptions remain opaque words. -/
structure PrimeFieldGeneratedTupleWords (projectionCount outputCount : ℕ) where
  mainQuery : List Bool
  projectionQuery : Fin projectionCount → List Bool
  predicateWord : List Bool
  projectWord : Fin projectionCount → List Bool
  outputWord : Fin outputCount → List Bool
  deriving DecidableEq

/-- Serialize a structural tuple with exactly the same framing as the typed tuple codec. -/
def encodePrimeFieldGeneratedTupleWords {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount) : List Bool :=
  wirePair tuple.mainQuery
    (encodeFinWords projectionCount tuple.projectionQuery
      (wirePair tuple.predicateWord
        (encodeFinWords projectionCount tuple.projectWord
          (encodeFinWords outputCount tuple.outputWord []))))

/-- Parse the fixed tuple framing while leaving every complete circuit word uninterpreted. -/
def decodePrimeFieldGeneratedTupleWords (projectionCount outputCount : ℕ)
    (bits : List Bool) :
    Option (PrimeFieldGeneratedTupleWords projectionCount outputCount × List Bool) :=
  match decodeWirePair? bits with
  | none => none
  | some (mainQuery, rest₁) =>
      match decodeFinWords projectionCount rest₁ with
      | none => none
      | some (projectionQuery, rest₂) =>
          match decodeWirePair? rest₂ with
          | none => none
          | some (predicateWord, rest₃) =>
              match decodeFinWords projectionCount rest₃ with
              | none => none
              | some (projectWord, rest₄) =>
                  match decodeFinWords outputCount rest₄ with
                  | none => none
                  | some (outputWord, tail) =>
                      some
                        ({ mainQuery
                           projectionQuery
                           predicateWord
                           projectWord
                           outputWord }, tail)

/-- The structural generated-tuple framing is an exact prefix codec. -/
theorem decodePrimeFieldGeneratedTupleWords_encode
    {projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount)
    (suffix : List Bool) :
    decodePrimeFieldGeneratedTupleWords projectionCount outputCount
        (encodePrimeFieldGeneratedTupleWords tuple ++ suffix) = some (tuple, suffix) := by
  unfold encodePrimeFieldGeneratedTupleWords decodePrimeFieldGeneratedTupleWords
  rw [show wirePair tuple.mainQuery
      (encodeFinWords projectionCount tuple.projectionQuery
        (wirePair tuple.predicateWord
          (encodeFinWords projectionCount tuple.projectWord
            (encodeFinWords outputCount tuple.outputWord [])))) ++ suffix =
    wirePair tuple.mainQuery
      (encodeFinWords projectionCount tuple.projectionQuery
        (wirePair tuple.predicateWord
          (encodeFinWords projectionCount tuple.projectWord
            (encodeFinWords outputCount tuple.outputWord []))) ++ suffix) by
      simp [wirePair, List.append_assoc]]
  rw [decodeWirePair?_wirePair]
  simp only
  rw [encodeFinWords_append]
  rw [decodeFinWords_encode]

  simp only
  rw [show wirePair tuple.predicateWord
      (encodeFinWords projectionCount tuple.projectWord
        (encodeFinWords outputCount tuple.outputWord [])) ++ suffix =
    wirePair tuple.predicateWord
      (encodeFinWords projectionCount tuple.projectWord
        (encodeFinWords outputCount tuple.outputWord suffix)) by
      simp [wirePair, encodeFinWords_append, List.append_assoc]]
  rw [decodeWirePair?_wirePair]
  simp only
  rw [decodeFinWords_encode]
  simp only
  rw [decodeFinWords_encode]

/-- Successful whole-word structural decoding reconstructs the canonical tuple word exactly. -/
theorem eq_encodePrimeFieldGeneratedTupleWords_of_decode_eq_some
    {projectionCount outputCount : ℕ} {bits : List Bool}
    {tuple : PrimeFieldGeneratedTupleWords projectionCount outputCount}
    (hdecode : decodePrimeFieldGeneratedTupleWords projectionCount outputCount bits =
      some (tuple, [])) :
    bits = encodePrimeFieldGeneratedTupleWords tuple := by
  cases hmain : decodeWirePair? bits with
  | none => simp [decodePrimeFieldGeneratedTupleWords, hmain] at hdecode
  | some mainDecoded =>
      obtain ⟨mainQuery, rest₁⟩ := mainDecoded
      cases hprojection : decodeFinWords projectionCount rest₁ with
      | none =>
          simp [decodePrimeFieldGeneratedTupleWords, hmain, hprojection] at hdecode
      | some projectionDecoded =>
          obtain ⟨projectionQuery, rest₂⟩ := projectionDecoded
          cases hpredicate : decodeWirePair? rest₂ with
          | none =>
              simp [decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                hpredicate] at hdecode
          | some predicateDecoded =>
              obtain ⟨predicateWord, rest₃⟩ := predicateDecoded
              cases hproject : decodeFinWords projectionCount rest₃ with
              | none =>
                  simp [decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                    hpredicate, hproject] at hdecode
              | some projectDecoded =>
                  obtain ⟨projectWord, rest₄⟩ := projectDecoded
                  cases houtput : decodeFinWords outputCount rest₄ with
                  | none =>
                      simp [decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                        hpredicate, hproject, houtput] at hdecode
                  | some outputDecoded =>
                      obtain ⟨outputWord, suffix⟩ := outputDecoded
                      simp only [decodePrimeFieldGeneratedTupleWords, hmain, hprojection,
                        hpredicate, hproject, houtput, Option.some.injEq,
                        Prod.mk.injEq] at hdecode
                      rcases hdecode with ⟨htuple, hsuffix⟩
                      have hbits := eq_wirePair_of_decodeWirePair hmain
                      have hrest₁ := eq_encodeFinWords_of_decode_eq_some
                        projectionCount rest₁ projectionQuery rest₂ hprojection
                      have hrest₂ := eq_wirePair_of_decodeWirePair hpredicate
                      have hrest₃ := eq_encodeFinWords_of_decode_eq_some
                        projectionCount rest₃ projectWord rest₄ hproject
                      have hrest₄ := eq_encodeFinWords_of_decode_eq_some
                        outputCount rest₄ outputWord suffix houtput
                      subst tuple
                      subst suffix
                      rw [hbits, hrest₁, hrest₂, hrest₃, hrest₄]
                      rfl

/-- Circuit-family encoding is exactly word-family encoding of the complete circuit words. -/
theorem encodeFinAlgCircuits_eq_encodeFinWords {p fieldBits n : ℕ} :
    ∀ (count : ℕ) (circuits : Fin count → AlgCircuit (ZMod p) n),
      encodeFinAlgCircuits fieldBits count circuits =
        encodeFinWords count (fun i => encodeAlgCircuit fieldBits (circuits i)) [] := by
  intro count
  induction count with
  | zero => intro circuits; rfl
  | succ count ih =>
      intro circuits
      simp only [encodeFinAlgCircuits, encodeFinWords]
      rw [ih]

/-! ### Complete generated tuples -/

/--
Concrete first-order DHK tuple: binary queries, prime-field algebraic descriptions, and statically
known projection/output slot counts.
-/
abbrev PrimeFieldGeneratedTuple
    (p answerWidth projectionCount outputCount : ℕ) :=
  AlgebraicPCPGeneratedTuple (List Bool) (Fin projectionCount) (List Bool)
    (AlgCircuit (ZMod p) answerWidth) (AlgCircuit (ZMod p) answerWidth)
    (Fin outputCount)

/-- Serialize every component of a concrete generated tuple in paper order `(q, phi, g, f)`. -/
def encodePrimeFieldGeneratedTuple {p answerWidth projectionCount outputCount : ℕ}
    (fieldBits : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) : List Bool :=
  wirePair tuple.mainQuery
    (encodeFinWords projectionCount tuple.projectionQuery
      (wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
        (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
          encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription)))

/-- Forget a typed tuple to the exact opaque circuit words transported by the packed algorithm. -/
def primeFieldGeneratedTupleWords
    {p answerWidth projectionCount outputCount : ℕ} (fieldBits : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    PrimeFieldGeneratedTupleWords projectionCount outputCount where
  mainQuery := tuple.mainQuery
  projectionQuery := tuple.projectionQuery
  predicateWord := encodeAlgCircuit fieldBits tuple.predicateDescription
  projectWord := fun i => encodeAlgCircuit fieldBits (tuple.projectDescription i)
  outputWord := fun i => encodeAlgCircuit fieldBits (tuple.outputDescription i)

/-- The typed tuple encoder is definitionally the structural encoder after forgetting syntax. -/
theorem encodePrimeFieldGeneratedTuple_eq_words
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    encodePrimeFieldGeneratedTuple fieldBits tuple =
      encodePrimeFieldGeneratedTupleWords (primeFieldGeneratedTupleWords fieldBits tuple) := by
  unfold encodePrimeFieldGeneratedTuple encodePrimeFieldGeneratedTupleWords
    primeFieldGeneratedTupleWords
  rw [encodeFinAlgCircuits_eq_encodeFinWords, encodeFinAlgCircuits_eq_encodeFinWords]
  rw [encodeFinWords_append]
  rfl

/-- Structural decoding of a canonical typed tuple recovers all of its exact encoded words. -/
theorem decodePrimeFieldGeneratedTupleWords_encode_typed
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount)
    (suffix : List Bool) :
    decodePrimeFieldGeneratedTupleWords projectionCount outputCount
        (encodePrimeFieldGeneratedTuple fieldBits tuple ++ suffix) =
      some (primeFieldGeneratedTupleWords fieldBits tuple, suffix) := by
  rw [encodePrimeFieldGeneratedTuple_eq_words]
  exact decodePrimeFieldGeneratedTupleWords_encode _ _

/-- Parse one complete concrete generated tuple and retain its unconsumed suffix. -/
def decodePrimeFieldGeneratedTuple
    (p fieldBits answerWidth projectionCount outputCount : ℕ) (bits : List Bool) :
    Option (PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount × List Bool) :=
  match decodeWirePair? bits with
  | none => none
  | some (mainQuery, rest₁) =>
      match decodeFinWords projectionCount rest₁ with
      | none => none
      | some (projectionQuery, rest₂) =>
          match decodeWirePair? rest₂ with
          | none => none
          | some (predicateWord, rest₃) =>
              match decodeAlgCircuit p fieldBits answerWidth predicateWord with
              | none => none
              | some (predicateDescription, []) =>
                  match decodeFinAlgCircuits p fieldBits answerWidth projectionCount rest₃ with
                  | none => none
                  | some (projectDescription, rest₄) =>
                      match decodeFinAlgCircuits p fieldBits answerWidth outputCount rest₄ with
                      | none => none
                      | some (outputDescription, tail) =>
                          some
                            ({ mainQuery
                               projectionQuery
                               predicateDescription
                               projectDescription
                               outputDescription }, tail)
              | some (_, _ :: _) => none

/-- The complete concrete generated-tuple codec is an exact prefix codec. -/
theorem decodePrimeFieldGeneratedTuple_encode
    {p fieldBits answerWidth projectionCount outputCount : ℕ} [NeZero p]
    (hp : p ≤ 2 ^ fieldBits)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount)
    (suffix : List Bool) :
    decodePrimeFieldGeneratedTuple p fieldBits answerWidth projectionCount outputCount
        (encodePrimeFieldGeneratedTuple fieldBits tuple ++ suffix) =
      some (tuple, suffix) := by
  unfold encodePrimeFieldGeneratedTuple decodePrimeFieldGeneratedTuple
  rw [show wirePair tuple.mainQuery
      (encodeFinWords projectionCount tuple.projectionQuery
        (wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
          (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
            encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription))) ++ suffix =
    wirePair tuple.mainQuery
      (encodeFinWords projectionCount tuple.projectionQuery
        (wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
          (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
            encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription)) ++ suffix) by
      simp [wirePair, List.append_assoc]]
  rw [decodeWirePair?_wirePair]
  simp only
  rw [encodeFinWords_append]
  rw [decodeFinWords_encode]
  simp only
  rw [show wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
      (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
        encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription) ++ suffix =
    wirePair (encodeAlgCircuit fieldBits tuple.predicateDescription)
      (encodeFinAlgCircuits fieldBits projectionCount tuple.projectDescription ++
        encodeFinAlgCircuits fieldBits outputCount tuple.outputDescription ++ suffix) by
    simp [wirePair, List.append_assoc]]
  rw [decodeWirePair?_wirePair]
  simp only
  have hdecode : decodeAlgCircuit p fieldBits answerWidth
      (encodeAlgCircuit fieldBits tuple.predicateDescription) =
        some (tuple.predicateDescription, []) := by
    simpa only [List.append_nil] using
      decodeAlgCircuit_encode hp tuple.predicateDescription []
  rw [hdecode]
  simp only
  rw [List.append_assoc]
  rw [decodeFinAlgCircuits_encode hp]
  simp only
  rw [decodeFinAlgCircuits_encode hp]

/-- Exact bit length of a concrete generated tuple. -/
def encodePrimeFieldGeneratedTupleLength
    {p answerWidth projectionCount outputCount : ℕ} (fieldBits : ℕ)
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) : ℕ :=
  2 * tuple.mainQuery.length + 2 +
    encodeFinWordsLength projectionCount tuple.projectionQuery +
    (2 * encodeAlgCircuitLength fieldBits tuple.predicateDescription + 2) +
    encodeFinAlgCircuitsLength fieldBits projectionCount tuple.projectDescription +
    encodeFinAlgCircuitsLength fieldBits outputCount tuple.outputDescription

theorem encodePrimeFieldGeneratedTuple_length
    {p fieldBits answerWidth projectionCount outputCount : ℕ}
    (tuple : PrimeFieldGeneratedTuple p answerWidth projectionCount outputCount) :
    (encodePrimeFieldGeneratedTuple fieldBits tuple).length =
      encodePrimeFieldGeneratedTupleLength fieldBits tuple := by
  simp [encodePrimeFieldGeneratedTuple, encodePrimeFieldGeneratedTupleLength,
    encodeFinWords_length, encodeAlgCircuit_length, encodeFinAlgCircuits_length]
  omega

end Encoding
end PCP.DHK
