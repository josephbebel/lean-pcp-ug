import PCP.BGHSV05.Machine.Transducer.Circuit

/-!
# The request set-up pass's seven-bit classifier

`PCP.BGHSV05.exists_requestSetupTM` must decide, from the bits under its read cursor and before it
writes anything, which of seven words the cursor is sitting on:

```
natField 0 = F          natField 3 = T T F T T
natField 1 = T F T      natField 4 = T T T F F F T
natField 2 = T T F F T  layerTerm  = T F F      progTerm = T T F T F
```

`fieldTrie` is that decision, written as the nine-state walk the machine implements, with `100`
standing for `layerTerm` and `101` for `progTerm`.  `fieldTruth` is what the *decoders*
(`bghsv2DecodeFrame`, `bghsv2DecodeNatFrame`) say about the same bits.  `fieldTrie_exact` checks
that the two agree on every seven-bit word, which is what makes the classifier's rejecting
edges legitimate: each of them really does mean a malformed request.

## Why seven bits are enough

Every word the classifier must accept is at most seven bits long — `natField 4` is the longest, and
`natField k` for `k ≤ 4` is one of the five words above.  So a tail beyond the seventh bit can
never turn a rejection into an acceptance: a framed numeral longer than seven bits has a header of
four or more `1`s, hence a payload of four or more bits, hence a value of at least `8`; and
`layerTerm` and `progTerm` are fixed words of three and five bits.  A seven-bit exhaustive check is
therefore a complete check.
-/

namespace PCP.BGHSV05
section

/-- All bit strings of a given length. -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap (fun b => [false :: b, true :: b])

/-- **The classifier**, as the machine walks it: nine internal states, one verdict per leaf.
`100` is `layerTerm` and `101` is `progTerm`; `none` is a malformed field. -/
def fieldTrie : List Bool → Option ℕ
  | false :: _ => some 0
  | true :: false :: true :: _ => some 1
  | true :: false :: false :: _ => some 100
  | true :: true :: false :: false :: true :: _ => some 2
  | true :: true :: false :: true :: true :: _ => some 3
  | true :: true :: false :: true :: false :: _ => some 101
  | true :: true :: true :: false :: false :: false :: true :: _ => some 4
  | _ => none

/-- **What the decoders say** about the same bits: `100` or `101` for the sentinels `layerTerm`
and `progTerm` (decoded by `bghsv2DecodeFrame` as payloads `[false]` and `[true, false]`), a gate
tag `k ≤ 4` decoded by `bghsv2DecodeNatFrame`, or `none`. -/
def fieldTruth (b : List Bool) : Option ℕ :=
  match bghsv2DecodeFrame b with
  | some ([false], _) => some 100
  | some ([true, false], _) => some 101
  | _ =>
    match bghsv2DecodeNatFrame b with
    | some (k, _) => if k ≤ 4 then some k else none
    | none => none

set_option maxRecDepth 100000 in
/-- **The classifier is exact.**  On every seven-bit word the trie of
`PCP.BGHSV05.exists_requestSetupTM`'s design agrees with `bghsv2DecodeFrame` and
`bghsv2DecodeNatFrame`, so every edge it rejects on really is a malformed request. -/
theorem fieldTrie_exact : ∀ b ∈ allBits 7, fieldTrie b = fieldTruth b := by decide

end
end PCP.BGHSV05
