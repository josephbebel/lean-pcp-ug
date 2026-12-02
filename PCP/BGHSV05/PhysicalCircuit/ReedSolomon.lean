import PCP.BGHSV05.AdditiveFFT.LineInterpolation
import PCP.BGHSV05.AdditiveFFT.FFTDecision
import PCP.BGHSV05.Circuit.SharedRawProgram
import PCP.BGHSV04.Verifier.TestPredicates

/-!
# A decision circuit for Reed–Solomon membership

The low-degree test in the Main Construct (Theorem 3.1 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*) checks Reed–Solomon
membership on the whole `|F|`-point line. By `PCP.BGHSV04.lowDegreeLineAccepts_sensitive` and
`PCP.BGHSV04.card_le_of_lowDegreeLineAccepts_arity`, flipping the value at any single point flips
the verdict, so the test is not a predicate of fewer than `|F|` of the queried symbols. This
matters only if the decision circuit must have size linear in the query count, as in
`LinearCircuitPresented`; it does not rule out the `poly(log)` gate budget that Theorem 3.1 claims
(decision complexity `n^{1/m}·poly(log n, 1/δ)`).

This file reindexes the binary input into the basis order of the additive (Cantor / Gao–Mateer)
inverse FFT of `PCP.BGHSV05.AdditiveFFT.InverseFFT`, proves that a quasi-linear shared circuit
decides the line language, and converts that shared circuit into a `PCP.Circuit` within the gate
budget `polyLogBudget`.

The main result, `exists_encodedLine_polyLogPresented`, gives
`CircuitPresentedWithin (polyLogBudget 100 4)`. This is definitionally `decisionBudget 100`
(`decisionBudget_eq_polyLogBudget`), the budget required by
`PCP.BGHSV05.PresentedRobustVerifierSpec.decisionPresented`. The modules
`PCP.BGHSV05.PhysicalCircuit.StructuredLine` and `PCP.BGHSV05.PhysicalCircuit.LowDegree` use this
circuit for one field coordinate of a structured answer and for every line of the Main
Construct's local predicate, respectively.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-- The `poly(log n)` gate budget `c·K·(log₂(K+1)+1)^e` at exponent `e`.
`decisionBudget c = polyLogBudget c 4`. -/
def polyLogBudget (c e K : ℕ) : ℕ := c * K * logFactor K ^ e

@[simp] theorem decisionBudget_eq_polyLogBudget (c K : ℕ) :
    decisionBudget c K = polyLogBudget c 4 K := rfl

/-! ## The line language under a bit encoding -/

/-- **Reed–Solomon membership on the whole line, read off a binary word.**

The `K = |F|·b` implicit-input bits are indexed by a point of the line and a bit position; the
language says they are the `enc`-encoding of the values of a single polynomial of degree `≤ d`. This
is `PCP.BGHSV04.lowDegreeLineAccepts d` transported across the encoding, which is the form decided
by the Main Construct's binary verifier. -/
def encodedLineLanguage {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool) (d : ℕ) (X : Type) :
    PCP.BGHSV04.PairLanguage X K 1 :=
  fun _ y => ∃ values : F → F, PCP.BGHSV04.lowDegreeLineAccepts d values ∧
    ∀ (t : F) (j : Fin b), decide (y (idx.symm (t, j)) = 1) = enc (values t) j

/-- Decode the complete binary word into one field value at every point of the line. -/
noncomputable def decodedEncodedLineValues
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc) (hcard : 2 ^ b = Fintype.card F)
    (y : Fin K → Fin 2) : F → F :=
  fun t =>
    (additiveEncodingEquiv enc hinj hcard).symm
      (fun j => decide (y (idx.symm (t, j)) = 1))

theorem decodedEncodedLineValues_encoding
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc) (hcard : 2 ^ b = Fintype.card F)
    (y : Fin K → Fin 2) (t : F) (j : Fin b) :
    enc (decodedEncodedLineValues idx enc hinj hcard y t) j =
      decide (y (idx.symm (t, j)) = 1) :=
  congrFun ((additiveEncodingEquiv enc hinj hcard).apply_symm_apply
    (fun j => decide (y (idx.symm (t, j)) = 1))) j

/-- The existentially encoded line language is exactly low-degree membership of the uniquely
decoded field word. -/
theorem encodedLineLanguage_iff_lowDegreeLineAccepts
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc) (hcard : 2 ^ b = Fintype.card F)
    (d : ℕ) (X : Type) (x : X) (y : Fin K → Fin 2) :
    encodedLineLanguage idx enc d X x y ↔
      PCP.BGHSV04.lowDegreeLineAccepts d (decodedEncodedLineValues idx enc hinj hcard y) := by
  constructor
  · rintro ⟨values, hdegree, hbits⟩
    have hvalues : values = decodedEncodedLineValues idx enc hinj hcard y := by
      funext t
      apply hinj
      funext j
      calc
        enc (values t) j = decide (y (idx.symm (t, j)) = 1) := (hbits t j).symm
        _ = enc (decodedEncodedLineValues idx enc hinj hcard y t) j :=
          (decodedEncodedLineValues_encoding idx enc hinj hcard y t j).symm
    rwa [← hvalues]
  · intro hdegree
    refine ⟨decodedEncodedLineValues idx enc hinj hcard y, hdegree, ?_⟩
    intro t j
    exact (decodedEncodedLineValues_encoding idx enc hinj hcard y t j).symm

/-- The circuit-facing form of the line language: all inverse-transform coefficients above `d`
vanish. -/
theorem encodedLineLanguage_iff_inverseAdditiveFFT_high_eq_zero
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ)
    (hmargin : 100 * (d + 1) ≤ Fintype.card F)
    (X : Type) (x : X) (y : Fin K → Fin 2) :
    encodedLineLanguage idx enc d X x y ↔
      ∀ k < 2 ^ b, d < k →
        inverseAdditiveFFT (additiveEncodingBasisSequence enc hinj hcard) b 0
          (additiveEncodingOrderedValues enc hinj hcard
            (decodedEncodedLineValues idx enc hinj hcard y)) k = 0 := by
  rw [encodedLineLanguage_iff_lowDegreeLineAccepts idx enc hinj hcard d X x y]
  exact lowDegreeLineAccepts_iff_inverseAdditiveFFT_high_eq_zero
    enc hinj hadd hcard d hmargin (decodedEncodedLineValues idx enc hinj hcard y)

/-- Reindex an encoded-line input into the field-major binary-span order used by the additive
inverse FFT. -/
noncomputable def encodedLineFFTInputIndex
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) :
    Fin ((2 ^ b) * b) → Fin K :=
  fun i =>
    let p := finProdFinEquiv.symm i
    idx.symm
      (binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard)
        b p.1.val, p.2)

/-- Reindexing the binary input gives the encoded field word in precisely the order used by
`additiveEncodingOrderedValues`. -/
theorem encodedLineFFTInput_reindex
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (y : Fin K → Fin 2) :
    (wireCircuit (encodedLineFFTInputIndex idx enc hinj hcard)).evalOutputs
        (fun i => decide (y i = 1)) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ b) =>
          additiveEncodingOrderedValues enc hinj hcard
            (decodedEncodedLineValues idx enc hinj hcard y) k) := by
  rw [wireCircuit_evalOutputs]
  funext i
  let p := finProdFinEquiv.symm i
  have hdecode := decodedEncodedLineValues_encoding
    idx enc hinj hcard y
    (binarySpanPoint (additiveEncodingBasisSequence enc hinj hcard)
      b p.1.val) p.2
  simpa [encodedLineFFTInputIndex, additiveEncodedFieldBlock,
    additiveEncodingOrderedValues, p] using hdecode.symm

/-- The shared Boolean circuit deciding `encodedLineLanguage`: the reindexing wires followed by the
check that every inverse-transform coefficient above `d` vanishes. -/
noncomputable def encodedLineSharedDecisionCircuit
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ) :
    SharedBinaryEncoderCircuit K 1 :=
  compose (wireCircuit (encodedLineFFTInputIndex idx enc hinj hcard))
    (inverseAdditiveFFTHighZeroSharedCircuit enc hinj hcard d)

/-- `encodedLineSharedDecisionCircuit` decides `encodedLineLanguage` when `enc` is an injective
additive encoding and `100·(d+1) ≤ |F|`. -/
theorem encodedLineSharedDecisionCircuit_eval_eq_true_iff
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b),
      enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ)
    (hmargin : 100 * (d + 1) ≤ Fintype.card F)
    (X : Type) (x : X) (y : Fin K → Fin 2) :
    (encodedLineSharedDecisionCircuit idx enc hinj hcard d).evalOutputs
        (fun i => decide (y i = 1)) 0 = true ↔
      encodedLineLanguage idx enc d X x y := by
  rw [encodedLineSharedDecisionCircuit, compose_evalOutputs,
    encodedLineFFTInput_reindex idx enc hinj hcard y]
  exact (inverseAdditiveFFTHighZeroSharedCircuit_eval_encoded_eq_true_iff
    enc hinj hadd hcard d
      (additiveEncodingOrderedValues enc hinj hcard
        (decodedEncodedLineValues idx enc hinj hcard y))).trans
    (encodedLineLanguage_iff_inverseAdditiveFFT_high_eq_zero
      idx enc hinj hadd hcard d hmargin X x y).symm

/-- `encodedLineSharedDecisionCircuit` has at most `b·2^b·(2b)² + 2·2^b·b + 1` gates, which is
quasi-linear in `K = 2^b·b`. -/
theorem encodedLineSharedDecisionCircuit_size_le
    {F : Type} [Field F] [Fintype F] {K b : ℕ}
    (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool)
    (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (d : ℕ) :
    (encodedLineSharedDecisionCircuit idx enc hinj hcard d).size ≤
      b * 2 ^ b * ((b + b) * (b + b)) +
        (2 * ((2 ^ b) * b) + 1) := by
  rw [encodedLineSharedDecisionCircuit, compose_size, wireCircuit_size, zero_add]
  exact inverseAdditiveFFTHighZeroSharedCircuit_size_le enc hinj hcard d

/-- **A `poly(log)`-size decision circuit for Reed–Solomon membership on the whole line.**

The hypotheses describe the field and the encoding: `F` is a binary field of `2^b` elements and
`enc` is the coordinate map of an `𝔽₂`-basis (injective, and additive because addition in
characteristic two is coordinatewise XOR); `100·(d+1) ≤ |F|` is the margin given by
`PCP.BGHSV04.generalWindow_card_ge`. The constants `c` and `e` are quantified outside the family,
so they cannot be chosen per instance.

Proof: `exists_rawProgram_of_sharedCircuit` turns the shared circuit into a straight-line
program, `encodedLineSharedDecisionCircuit_size_le` bounds its gates, and that bound is checked
against `polyLogBudget 100 4`. -/
theorem exists_encodedLine_polyLogPresented :
    ∃ c e : ℕ, ∀ (F : Type) [Field F] [Fintype F] (b K d : ℕ)
      (idx : Fin K ≃ F × Fin b) (enc : F → Fin b → Bool),
      Function.Injective enc →
      (∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j)) →
      2 ^ b = Fintype.card F → 100 * (d + 1) ≤ Fintype.card F →
      ∀ X : Type,
        CircuitPresentedWithin (polyLogBudget c e) X K (encodedLineLanguage idx enc d X) := by
  refine ⟨100, 4, ?_⟩
  intro F _ _ b K d idx enc hinj hadd hcard hmargin X
  have hKcard : K = Fintype.card F * b := by
    have h := Fintype.card_congr idx
    simpa using h
  have hF : 100 ≤ Fintype.card F := by omega
  have hb : 0 < b := by
    by_contra hb0
    have : b = 0 := by omega
    subst b
    simp at hcard
    omega
  have hKpow : K = 2 ^ b * b := by rw [hKcard, ← hcard]
  have hK : 0 < K := by
    rw [hKpow]
    positivity
  have hKlarge : 100 ≤ K := by
    rw [hKcard]
    nlinarith
  have hbLog : b ≤ logFactor K := by
    have hpow : 2 ^ b ≤ K + 1 := by
      rw [hKpow]
      have hb1 : 1 ≤ b := by omega
      have hmul := Nat.mul_le_mul_left (2 ^ b) hb1
      omega
    have hlog : b ≤ Nat.log 2 (K + 1) :=
      Nat.le_log_of_pow_le (by omega) hpow
    unfold logFactor
    omega
  let C := encodedLineSharedDecisionCircuit idx enc hinj hcard d
  obtain ⟨p, hpcount, hpsem⟩ :=
    exists_rawProgram_of_sharedCircuit hK C (0 : Fin 1)
  let lineBound :=
    b * 2 ^ b * ((b + b) * (b + b)) + (2 * (2 ^ b * b) + 1)
  have hCsize : C.size ≤ lineBound :=
    encodedLineSharedDecisionCircuit_size_le idx enc hinj hcard d
  have hpbound : p.numGates ≤ 3 + 7 * lineBound := by
    exact hpcount.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hCsize) 3)
  have hlineBound :
      lineBound = K * ((b + b) * (b + b)) + (2 * K + 1) := by
    dsimp only [lineBound]
    rw [hKpow]
    ring
  let gates := K + p.numGates
  have hpgates : p.numGates ≤ gates := by omega
  have hbudget : gates ≤ polyLogBudget 100 4 K := by
    have hquad : (b + b) * (b + b) ≤ 4 * (logFactor K) ^ 2 := by
      nlinarith [Nat.mul_le_mul hbLog hbLog]
    have hterm :
        K * ((b + b) * (b + b)) ≤ K * (4 * (logFactor K) ^ 2) :=
      Nat.mul_le_mul_left K hquad
    have hL24 : (logFactor K) ^ 2 ≤ (logFactor K) ^ 4 := by
      nlinarith [Nat.one_le_pow 2 (logFactor K) (logFactor_pos K)]
    have hKL : K * (logFactor K) ^ 2 ≤ K * (logFactor K) ^ 4 :=
      Nat.mul_le_mul_left K hL24
    rw [polyLogBudget]
    rw [hlineBound] at hpbound
    dsimp only [gates]
    nlinarith
  let padded := p.pad hK gates hpgates
  refine ⟨gates, by omega, hbudget, ⟨{
    circuit := fun _ => padded.toCircuit
    numVars_eq := by
      intro x
      rfl
    decides := by
      intro x y
      let inp : Fin K → Bool := fun i => decide (y i = 1)
      change encodedLineLanguage idx enc d X x y ↔ padded.toCircuit.satByInput inp
      rw [padded.satByInput_toCircuit]
      have hout : padded.out = p.out := p.pad_out hK gates hpgates
      rw [hout]
      have hpad : padded.val inp p.out = p.val inp p.out :=
        p.pad_val hK gates hpgates inp p.out p.out_lt
      rw [hpad, hpsem inp]
      exact (encodedLineSharedDecisionCircuit_eval_eq_true_iff
        idx enc hinj hadd hcard d hmargin X x y).symm
  }⟩⟩

end

end
end PCP.BGHSV05
