import PCP.HarshaSudan.Encoded.Composition.PointChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierCurveValues
import PCP.HarshaSudan.Encoded.Composition.FrontierBlockChecks
import PCP.HarshaSudan.Encoded.Composition.FrontierAnswerSlots
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector

/-!
# The block/curve consistency checks of the composed verifier

The answers of the composed provers arrive as one concatenated word of fixed-width blocks.
`primeAnswerAt` slices out the answer of one prover, and `primeBlockChecksProgram p` checks, in
polynomial time, that each of the `p` block provers' field answers equals the curve prover's polynomial
(the answer of prover `p + 2`) evaluated at the corresponding curve node `6, …, p + 5` of
`ZMod q`. By `primeBlockChecksProgram_eq` the check is exact on arbitrary raw answers, including
malformed words and answers with the wrong tag, read through `primeComposedAnswerDecode`.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS AroraSudan
open scoped BigOperators

theorem primeAnswerAt_flatten {q n : ℕ} [Fact q.Prime] (d D : ℕ)
    (answers : Fin n → List Bool)
    (hw : ∀ i, (answers i).length=composedAnswerBitBudget (Nat.clog 2 q) d D) (i : Fin n) :
    primeAnswerAt q d D (List.ofFn answers).flatten i.val=answers i := by
  have h := BinaryPolynomial.take_drop_flatten_of_length
    (primeAnswerWidthValue q d D) (List.ofFn answers)
    (by
      intro b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      rw [hw j]
      simp only [primeAnswerWidthValue,max_eq_right (Fact.out : q.Prime).two_le])
    i.val (by simpa only [List.length_ofFn] using i.isLt)
  simpa only [primeAnswerAt, List.getElem_ofFn] using h

/-- The encoded values of the decoded curve polynomial at the `count` points
`start + 1, …, start + count` of `ZMod q`. The input is `wirePair q (wirePair D curveAnswer)`, with `q`
and `D` given as lengths. -/
def primeForcedCurveValuesProgram (count start : ℕ) (bits : List Bool) : List Bool :=
  let q := (wirePairPrefix bits).length
  let D := (wirePairPrefix (wirePairSuffix bits)).length
  let curve := wirePairSuffix (wirePairSuffix bits)
  (List.range count).flatMap fun i => primeEncodeValue q
    (primeAnswerCurveValue q D curve ((start+i+1)%(max 2 q)))

attribute [local irreducible] primeAnswerFieldValue primeAnswerCurveValue primeAnswerWidthValue

open UniqueGames.DKKMS in
theorem frontierPrimeForcedCurveValuesProgram_eq_program (count start : ℕ) (a : List Bool) :
    frontierPrimeForcedCurveValuesProgram count start a = primeForcedCurveValuesProgram count start a := by
  simp only [frontierPrimeForcedCurveValuesProgram, primeForcedCurveValuesProgram,
      frontierPrimeEncodeValue_eq,
      frontierPrimeAnswerCurveValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeForcedCurveValuesProgram_computableInPolyTime (count start : ℕ) :
    ComputableInPolyTime (primeForcedCurveValuesProgram count start) encBits encBits := by
  exact (frontierPrimeForcedCurveValuesProgram_computableInPolyTime count start).of_enc_eq fun a =>
    congrArg encBits (frontierPrimeForcedCurveValuesProgram_eq_program count start a).symm

theorem primeForcedCurveValuesProgram_eq {q : ℕ} [Fact q.Prime]
    (count start d D : ℕ) (qword Dword : List Bool) (hq : qword.length=q) (hD : Dword.length=D)
    (curve : List Bool) :
    primeForcedCurveValuesProgram count start (wirePair qword (wirePair Dword curve)) =
      primeVectorBits (fun i : Fin count => MvPolynomial.eval (fun _ : Fin 1 => ((start+i.val+1 : ℕ) : ZMod q))
        (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D curve))) := by
  have hrows : (List.range count).map (fun i => primeEncodeValue q
      (primeAnswerCurveValue q D curve ((start+i+1)%(max 2 q)))) =
      List.ofFn (fun i : Fin count => primeEncodeValue q
        (MvPolynomial.eval (fun _ : Fin 1 => ((start+i.val+1 : ℕ) : ZMod q))
          (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D curve))).val) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      have hv : (((start+i+1 : ℕ) : ZMod q)).val=(start+i+1)%(max 2 q) := by
        simp only [ZMod.val_natCast,max_eq_right (Fact.out : q.Prime).two_le]
      rw [← hv,primeAnswerCurveValue_zmod d D]
  simp only [primeForcedCurveValuesProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hq,hD,List.flatMap_def,primeVectorBits]
  exact congrArg List.flatten hrows

theorem primeForcedCurveValuesProgram_length (count start : ℕ) (bits : List Bool) :
    (primeForcedCurveValuesProgram count start bits).length=count*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp [primeForcedCurveValuesProgram,primeEncodeValue_length,List.length_flatMap]

/-- The number of block provers `i < p` whose field answer differs from the curve prover's
polynomial evaluated at the node `i + 6`. The input is
`wirePair (wirePair q (wirePair d D)) answers`, with `q`, `d`, `D` given as lengths. -/
def primeBlockMismatchValue (p : ℕ) (bits : List Bool) : ℕ :=
  let config := wirePairPrefix bits
  let qword := wirePairPrefix config
  let d := (wirePairPrefix (wirePairSuffix config)).length
  let Dword := wirePairSuffix (wirePairSuffix config)
  let answers := wirePairSuffix bits
  let curve := primeAnswerAt qword.length d Dword.length answers (p+2)
  let values := primeForcedCurveValuesProgram p 5 (wirePair qword (wirePair Dword curve))
  ∑ i ∈ Finset.range p,
    if primeAnswerFieldValue qword.length (primeAnswerAt qword.length d Dword.length answers i) =
        primeCoordinateValue qword.length values i then 0 else 1

attribute [local irreducible] primeAnswerAt primeForcedCurveValuesProgram

/-- The block/curve check: `[true]` when every block prover's answer agrees with the curve
prover's polynomial at its node, `[false]` otherwise. -/
def primeBlockChecksProgram (p : ℕ) (bits : List Bool) : List Bool :=
  if primeBlockMismatchValue p bits=0 then [true] else [false]

open UniqueGames.DKKMS in
theorem frontierPrimeBlockCheck_eq_program (p : ℕ) (a : List Bool) :
    (if frontierPrimeBlockCheck p a then [true] else [false]) = primeBlockChecksProgram p a := by
  simp only [primeBlockChecksProgram, primeBlockMismatchValue, frontierPrimeBlockCheck,
    frontierPrimeForcedCurveValuesProgram, primeForcedCurveValuesProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierPrimeEncodeValue_eq, frontierPrimeAnswerCurveValue_eq, frontierPrimeCoordinateValue_eq,
    frontierPrimeAnswerFieldValue, primeAnswerFieldValue, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Finset.sum_eq_zero_iff, Finset.mem_range, ite_eq_left_iff, Nat.one_ne_zero,
    imp_false, not_not]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeBlockChecksProgram_computableInPolyTime (p : ℕ) :
    ComputableInPolyTime (primeBlockChecksProgram p) encBits encBits := by
  have h := ComputableInPolyTime.ite' (frontierPrimeBlockCheck_computableInPolyTime p)
    (const (encOut := encBits) [true]) (const [false])
  exact h.of_enc_eq fun a => congrArg encBits (frontierPrimeBlockCheck_eq_program p a).symm

/-- On a prime `q`, `primeBlockChecksProgram p` decides that every block answer agrees with the
decoded curve polynomial at its node `5 + i + 1`. -/
theorem primeBlockChecksProgram_eq {q : ℕ} [Fact q.Prime]
    (p d D : ℕ) (qword dword Dword : List Bool)
    (hq : qword.length=q) (hd : dword.length=d) (hD : Dword.length=D) (answers : List Bool) :
    primeBlockChecksProgram p (wirePair (wirePair qword (wirePair dword Dword)) answers) =
      [decide (∀ i : Fin p,
        ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D (primeAnswerAt q d D answers i.val)) =
          MvPolynomial.eval (fun _ : Fin 1 => ((5+i.val+1 : ℕ) : ZMod q))
            (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D
              (primeAnswerAt q d D answers (p+2)))))] := by
  have hbad : primeBlockMismatchValue p (wirePair (wirePair qword (wirePair dword Dword)) answers)=0 ↔
      ∀ i : Fin p,
        ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D (primeAnswerAt q d D answers i.val)) =
          MvPolynomial.eval (fun _ : Fin 1 => ((5+i.val+1 : ℕ) : ZMod q))
            (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D
              (primeAnswerAt q d D answers (p+2)))) := by
    simp only [primeBlockMismatchValue,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hq,hd,hD]
    rw [primeForcedCurveValuesProgram_eq p 5 d D qword Dword hq hD]
    simp only [Finset.sum_eq_zero_iff,Finset.mem_range]
    constructor
    · intro h i
      have hi := h i.val i.isLt
      rw [primeAnswerFieldValue_zmod d D,primeCoordinateValue_encode] at hi
      by_contra hn
      have hval :
          (ComposedAnswerAlphabet.field (primeComposedAnswerDecode (q := q) d D
            (primeAnswerAt q d D answers i.val))).val ≠
          (MvPolynomial.eval (fun _ : Fin 1 => ((5+i.val+1 : ℕ) : ZMod q))
            (ComposedAnswerAlphabet.curvePoly (primeComposedAnswerDecode (q := q) d D
              (primeAnswerAt q d D answers (p+2))))).val := fun hh => hn (ZMod.val_injective q hh)
      rw [ite_eq_right hval] at hi
      exact Nat.one_ne_zero hi
    · intro h i hi
      rw [primeAnswerFieldValue_zmod d D,primeCoordinateValue_encode _ ⟨i,hi⟩]
      rw [congrArg ZMod.val (h ⟨i,hi⟩)]
      exact ite_eq_left rfl
  simp only [primeBlockChecksProgram]
  split_ifs with h
  · rw [decide_eq_true (hbad.mp h)]
  · rw [decide_eq_false (fun hh => h (hbad.mpr hh))]

end PCP.HarshaSudan
