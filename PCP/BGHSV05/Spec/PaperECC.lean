import PCP.BGHSV05.Machine.EccStage.Words
import PCP.RobustLTC.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString

/-!
# The error-correcting code required by Lemma 7.5

In §7 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in
Polylogarithmic Time*, the proof of Lemma 7.5 does not construct its error-correcting code. It
states four properties that an `ECC : Σ* → Σ*` must have, and then says:

> Such codes can be obtained by modifications to the nearly linear-time codes of [?]; we defer the
> tedious details to the appendix.

The citation is an unresolved reference `[?]` and the paper has no appendix. This file states the
four properties as the structure `PaperECCProperties`. The code used in this library
(`bghsv2EccData` in `PCP.BGHSV05.Spec.ECC`, built from the Spielman codes of `Codes.Spielman`) is
a construction made to meet this specification; it is not attributed to any published source.

## How the fields relate to the paper's clauses

* `length_eq` is the one-sided bound `(ECC u).length ≤ c * u.length`, weaker than the paper's
  `|ECC(u)| = c·|u|`. The exact equality is false for the library's encoder
  `eccStarEncodeList bghsv2EccData`: its input `bghsv2UnaryNat t ++ u` carries its own padding
  parameter `t`, and its output has length `2t`. For a fixed message `u`, two valid parameters
  `t₁ ≠ t₂` would give `2tᵢ = c * (tᵢ + 1 + m)`, which forces different values of `c` because
  `t ↦ 2t/(t+1+m)` is strictly monotone. The paper's argument uses only the one-sided bound (`t`
  has to be large enough to hold the codeword, `t ≥ max{cm, cm'}`), and
  `length_eccStarEncodeList_le_two_mul` below proves it with `c = 2`.
* `quasiLinearTime` bounds the running time of one fixed multitape machine by
  `paperECCQuasilinearBudget c' l` on inputs of length `l`.
* `far` asks for some farness `ρ > 0` rather than the paper's `1/5`. The paper uses Property 3
  once, to deduce `u = ū` from two padded words being `2δ̂`-close, so any fixed positive farness
  exceeding `2δ̂` serves. The corresponding step in this library,
  `PCP.BGHSV05.bghsv2HatMachine_isFar_of_isFar`, is stated with the code's proved constant
  `bghsv2EccPaddedDistanceConstant` (at most `1/16`), and `frontierPrefixHatProximity` is defined so that
  `2δ̂` lies below that constant. The side condition `u ≠ u'` is necessary: for `u = u'` the two
  padded words coincide.
* `decodable` asks for a fixed machine computing the totalized decoder `paperECCDecodeTotal` within
  `50 * l` steps on inputs of length `l`; at `l = 2t` this is the paper's `100t`. The decoder is
  total, rejecting with `[]` on inputs outside the paper's `v ∈ Σ^{2t}`.

`paperECCPaddedRepeat` repeats `ECC u` with its own length `|ECC u|` as the period, not the
asserted `c * |u|`, so `far` and `decodable` remain meaningful when `length_eq` is only an upper
bound.

## Use in the proof of Theorem 2.5

Only the encoder's time bound is relevant to the machine's ECC call. The distance bound for the
constructed code is the separate bound on padded Spielman words proved in
`PCP.BGHSV05.Spec.ECC`.

Whether `far` and `decodable` hold at `ECC := eccStarEncodeList bghsv2EccData` is not proved
here. That encoder already outputs a padded repetition of the raw code, so `paperECCPaddedRepeat`
applied to it pads a padded word a second time; this is a different object from the two singly
padded raw codewords compared in the paper's Property 3, which is what
`Codes.Spielman.VariableLength.eccStarPadded_relativeDistance_lower` is about.

## Implementation notes

The paper works over an abstract alphabet `Σ ⊇ {0, 1}`; this component uses `Σ = Bool` throughout
(`List Bool` words), so `PaperECCProperties` is stated for `ECC : List Bool → List Bool`.
-/

namespace PCP.BGHSV05
section

open Turing.MultiTapeTM

noncomputable section

/-! ### Property 3's padded, repeated codeword -/

/-- The padded, repeated encoding used in the paper's Properties 3 and 4: repeat `ECC u`
cyclically, using its *own* length `|ECC u|` as the period (rather than the asserted rate
`c * |u|`, so that this stays meaningful when `PaperECCProperties.length_eq` is only an upper
bound), and pad with `0`s out to length `2 * t`.  When `(ECC u).length = c * u.length` exactly,
this is precisely the paper's `ECC(u)^⌈t/cm⌉ 0^{2t - ⌈t/cm⌉·cm}`, with `m = u.length`. -/
def paperECCPaddedRepeat (ECC : List Bool → List Bool) (t : ℕ) (u : List Bool) :
    Fin (2 * t) → Bool :=
  fun i =>
    let L := (ECC u).length
    if 0 < L ∧ i.val < L * ((t + L - 1) / L) then
      (ECC u).getD (i.val % L) false
    else
      false

/-! ### Property 4's decoding relation -/

/-- The correctness relation for Property 4's decoding algorithm: on a word `v` of even length
`2 * t`, `out` is an acceptable decoding exactly when `v` is `out`'s padded repeated encoding and
`out`'s length is within the stated bound `t / (log t)^c` (the paper's `m = |u| ≤ t / log^c t`). -/
def PaperECCDecodeSpec (ECC : List Bool → List Bool) (c : ℕ) (v out : List Bool) : Prop :=
  ∃ t : ℕ, v.length = 2 * t ∧
    v = List.ofFn (paperECCPaddedRepeat ECC t out) ∧
      out.length ≤ t / (Nat.log 2 t + 1) ^ c

open Classical in
/-- The totalized form of Property 4's decoder: an acceptable decoding when one exists, and the
rejection value `[]` otherwise (the convention of `bghsv2EccExtractExplicit` and
`sourceHatEmit`, which also reject by returning the empty word). -/
noncomputable def paperECCDecodeTotal (ECC : List Bool → List Bool) (c : ℕ) (v : List Bool) :
    List Bool :=
  if h : ∃ out, PaperECCDecodeSpec ECC c v out then Classical.choose h else []

theorem paperECCDecodeTotal_spec {ECC : List Bool → List Bool} {c : ℕ} {v : List Bool}
    (h : ∃ out, PaperECCDecodeSpec ECC c v out) :
    PaperECCDecodeSpec ECC c v (paperECCDecodeTotal ECC c v) := by
  unfold paperECCDecodeTotal
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem paperECCDecodeTotal_eq_nil_of_not_exists
    {ECC : List Bool → List Bool} {c : ℕ} {v : List Bool}
    (h : ¬ ∃ out, PaperECCDecodeSpec ECC c v out) :
    paperECCDecodeTotal ECC c v = [] := by
  unfold paperECCDecodeTotal
  rw [dite_eq_right h]

def paperECCQuasilinearBudget (c l : ℕ) : ℕ :=
  c * (l + 1) * (Nat.log 2 (l + 1) + 1) ^ c

/-! ### The four properties -/

/-- The four properties of the error-correcting code required in §7 (proof of Lemma 7.5) of the
paper, for `ECC : List Bool → List Bool` and a constant `c`:

1. `length_eq`: "For every `u`, `|ECC(u)| = c·|u|`, for a constant `c ∈ ℕ`." Weakened here to the
   one-sided bound `|ECC(u)| ≤ c·|u|`; the exact equality is false for the library's encoder
   `eccStarEncodeList bghsv2EccData` (see the module docstring), and the paper's argument uses
   only the one-sided bound (`t ≥ max{cm, cm'}` has to be large enough to hold the codeword).
2. `quasiLinearTime`: "On inputs `u` of length `m`, `ECC(u)` can be evaluated in time `Õ(m)`."
   Here the bound is `paperECCQuasilinearBudget c' m` for a fixed `c'`.
3. `far`: "For every two strings `u ∈ Σ^m`, `u' ∈ Σ^{m'}`, and every `t ≥ max{cm, cm'}`," the two
   padded repeated encodings (`paperECCPaddedRepeat`) "are `(1/5)`-far." Generalized here to some
   farness `ρ > 0`, since the proof of Lemma 7.5 needs only a fixed positive farness exceeding
   twice the composed verifier's proximity parameter; the corresponding step
   `PCP.BGHSV05.bghsv2HatMachine_isFar_of_isFar` also uses a positive constant other than `1/5`.
4. `decodable`: "There is an algorithm that, given a string `v ∈ Σ^{2t}` for some `t ∈ ℕ`, runs in
   time `100t` and finds a `u` such that `v = ECC(u)^⌈t/cm⌉0^{2t-⌈t/cm⌉·cm}`, where
   `m = |u| ≤ t/log^c t`, if such a `u` exists. If no such `u` exists, then the algorithm rejects."
   Formalized with the totalized decoder `paperECCDecodeTotal`, computed by a fixed machine within
   `100 * t = 50 * (2 * t)` steps on an input of length `2 * t`.

These are properties of the code alone; the paper's proof of Lemma 7.5 uses them without
proving them. -/
structure PaperECCProperties (ECC : List Bool → List Bool) (c : ℕ) : Prop where
  /-- Property 1, one-sided: the code's length dilation is *at most* the constant `c`.  See the
  module docstring for why the paper's exact equality is dropped. -/
  length_eq : ∀ u : List Bool, (ECC u).length ≤ c * u.length
  /-- Property 2: a fixed binary multitape machine computes the encoder in quasi-linear time. -/
  quasiLinearTime : ∃ (c' : ℕ) (space : ℕ → ℕ),
    ComputableInTimeAndSpaceOfLength ECC encBits encBits (paperECCQuasilinearBudget c') space
  /-- Property 3, generalized: distinct messages, padded and repeated to a common length `2 * t`,
  are `ρ`-far for some fixed positive `ρ` (the paper's `1/5` is one admissible choice of `ρ`). -/
  far : ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (u u' : List Bool), u ≠ u' →
        ∀ t : ℕ, c * u.length ≤ t → c * u'.length ≤ t →
          ρ ≤ PCP.RobustLTC.relativeDistance
            (paperECCPaddedRepeat ECC t u) (paperECCPaddedRepeat ECC t u')
  /-- Property 4: a fixed decoder recovers the encoded message (or rejects) in time `100t` on inputs
  of length `2t`. -/
  decodable : ∃ space : ℕ → ℕ,
    ComputableInTimeAndSpaceOfLength (paperECCDecodeTotal ECC c) encBits encBits
      (fun l => 50 * l) space

/-! ### The output-length bound

Every request `bits = bghsv2UnaryNat t ++ u` has `bits.length ≥ t + 1`, so a successful encoding
has length `2t < 2 * (t + 1) ≤ 2 * bits.length`, and a rejected one has length `0`; `c = 2` works
throughout.

The bound is a size check on the result of the encoder, independent of its machine implementation. -/

theorem length_eccStarEncodeList_le (D : Codes.Spielman.StrongRecursiveData) (bits : List Bool) :
    (eccStarEncodeList D bits).length ≤ 2 * bits.length := by
  unfold eccStarEncodeList
  cases hdec : bghsv2DecodeUnary bits with
  | none => simp
  | some p =>
      obtain ⟨t, u⟩ := p
      -- The parser is exact, so a successful parse pins `bits` to `1^t 0 ++ u`.
      have hbits : bits = bghsv2UnaryNat t ++ u := bghsv2DecodeUnary_eq_some_iff.mp hdec
      have hlen : t + 1 ≤ bits.length := by
        subst hbits
        simp [bghsv2UnaryNat]
      dsimp only
      split
      · -- A successful encoding is `List.ofFn` of a `Fin (2 * t) → Bool`, so it has length `2 * t`.
        rw [List.length_ofFn]
        omega
      · simp

/-- `PaperECCProperties.length_eq` holds for the library's encoder with `c = 2`. -/
theorem length_eccStarEncodeList_le_two_mul (bits : List Bool) :
    (eccStarEncodeList bghsv2EccData bits).length ≤ 2 * bits.length :=
  length_eccStarEncodeList_le bghsv2EccData bits

end
end
end PCP.BGHSV05
