import PCP.HarshaSudan.Encoded.MIP.GridDigit
import PCP.HarshaSudan.Encoded.APPrime.Amplification
import PCP.HarshaSudan.Encoded.APPrime.LagrangeBasis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.Encoded.Verifier.FrontierCoefficientBoxEval
import PCP.HarshaSudan.Encoded.Graph.HomogeneousVector

/-!
# Evaluating a coefficient box at an encoded point

Harsha–Sudan answers encode a low-degree polynomial in `r` variables over the binary field
`𝔽₂[X]/(modulus lower)` by its coefficient box: one coefficient word for each exponent vector in
`{0, …, D}^r`, listed in base-`(D + 1)` order, of which only the slots of total degree at most `D`
are read (`decodeHSCoefficientBox`). This file defines a polynomial-time program
`hsCoeffBoxEvalProgram r` that evaluates such a box at an encoded point of the field, by iterating
over the `(D + 1)^r` slots and accumulating `coefficient * monomial`.

## Main results

* `hsCoeffBoxEvalProgram_mem_FP`: the evaluator is polynomial-time computable.
* `hsCoeffBoxEvalProgram_reflect`: it computes `MvPolynomial.eval` of the decoded polynomial.
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS BinaryPolynomial

/-- The `i`-th base-`(D.length + 1)` digit of `cursor.length`, in unary. -/
def hsExponentDigit (i : ℕ) (D cursor : List Bool) : List Bool :=
  let base := D.length + 1
  List.replicate (cursor.length / base ^ i % base) true

theorem hsExponentDigit_length (i : ℕ) (D cursor : List Bool) :
    (hsExponentDigit i D cursor).length =
      cursor.length / (D.length + 1) ^ i % (D.length + 1) := by
  simp [hsExponentDigit]

/-- The monomial `∏ i < r, xᵢ ^ eᵢ` in the field `𝔽₂[X]/(modulus lower)`, where `xᵢ` is the
`i`-th block of `points` and `eᵢ` is the `i`-th base-`(D.length + 1)` digit of `cursor.length`. -/
def hsMonomialProgram : (r : ℕ) →
    List Bool → List Bool → List Bool → List Bool → List Bool
  | 0, _, _, _, _ => [true]
  | r + 1, lower, D, points, cursor =>
      frontierGraphModularMul lower (hsMonomialProgram r lower D points cursor)
        ((frontierGraphModularMul lower (frontierFieldSlot lower.length points r))^[
          (hsExponentDigit r D cursor).length] [true])

theorem hsMonomialProgram_reflect (r : ℕ)
    (lower D points cursor : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (hsMonomialProgram r lower D points cursor)) =
        ∏ i : Fin r,
          (AdjoinRoot.mk (modulus lower)
            (decode (frontierFieldSlot lower.length points i.val))) ^
          (cursor.length / (D.length + 1) ^ i.val % (D.length + 1)) := by
  induction r with
  | zero =>
      simp [hsMonomialProgram, decode, bit]
  | succ r ih =>
      simp only [hsMonomialProgram, frontierGraphModularMul_reflect,
        frontierLagrangePower_reflect, hsExponentDigit_length, ih,
        Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]

theorem hsMonomialProgram_length_le (r : ℕ)
    (lower D points cursor : List Bool) :
    (hsMonomialProgram r lower D points cursor).length ≤ lower.length + 1 := by
  cases r with
  | zero => simp [hsMonomialProgram]
  | succ r =>
      unfold hsMonomialProgram
      exact (frontierGraphModularMul_length_le lower _ _).trans (Nat.le_succ _)

/-- The unary sum of the first `r` base-`(D.length + 1)` digits of `cursor.length`, i.e. the
total degree of the exponent vector indexed by `cursor`. -/
def hsExponentSum : (r : ℕ) → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | r + 1, D, cursor =>
      hsExponentSum r D cursor ++ hsExponentDigit r D cursor

theorem hsExponentSum_length (r : ℕ) (D cursor : List Bool) :
    (hsExponentSum r D cursor).length =
      ∑ i : Fin r,
        cursor.length / (D.length + 1) ^ i.val % (D.length + 1) := by
  induction r with
  | zero => simp [hsExponentSum]
  | succ r ih =>
      simp only [hsExponentSum, List.length_append, ih,
        hsExponentDigit_length, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]

/-- One term of the coefficient-box evaluation: `coeff` times the monomial indexed by `cursor`
when that exponent vector has total degree at most `D.length`, and `0` (the empty word)
otherwise. -/
def hsCoeffTermProgram (r : ℕ) (lower D points coeff cursor : List Bool) : List Bool :=
  let monomial := hsMonomialProgram r lower D points cursor
  if (hsExponentSum r D cursor).length ≤ D.length then
    frontierGraphModularMul lower coeff monomial
  else []

theorem hsCoeffTermProgram_reflect (r : ℕ)
    (lower D points coeff cursor : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (hsCoeffTermProgram r lower D points coeff cursor)) =
      if (∑ i : Fin r,
          cursor.length / (D.length + 1) ^ i.val % (D.length + 1)) ≤ D.length then
        AdjoinRoot.mk (modulus lower) (decode coeff) *
          ∏ i : Fin r,
            (AdjoinRoot.mk (modulus lower)
              (decode (frontierFieldSlot lower.length points i.val))) ^
              (cursor.length / (D.length + 1) ^ i.val % (D.length + 1))
      else 0 := by
  simp only [hsCoeffTermProgram, hsExponentSum_length]
  split <;> simp [frontierGraphModularMul_reflect, hsMonomialProgram_reflect, decode]

/-- One step of the evaluation loop. The state is
`wirePair input (wirePair cursor (wirePair remaining accumulator))`; the step adds the term for the next
coefficient word of `remaining` to `accumulator`, advances `cursor` by one and drops that word. -/
def hsCoeffBoxEvalStep (r : ℕ) (state : List Bool) : List Bool :=
  let input := UniqueGames.DKKMS.wirePairPrefix state
  let lower := UniqueGames.DKKMS.wirePairPrefix input
  let D := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix input)
  let points := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix input))
  let cursor := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix state)
  let rest := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix state)
  let remaining := UniqueGames.DKKMS.wirePairPrefix rest
  let accumulator := UniqueGames.DKKMS.wirePairSuffix rest
  let coeff := remaining.take lower.length
  let term := hsCoeffTermProgram r lower D points coeff cursor
  let next := Cslib.AffineDisperser.Li.polyAdd accumulator term
  UniqueGames.DKKMS.wirePair input (UniqueGames.DKKMS.wirePair (cursor ++ [true])
    (UniqueGames.DKKMS.wirePair (remaining.drop lower.length) next))

theorem hsCoeffBoxEvalStep_value (r : ℕ)
    (input cursor remaining accumulator : List Bool) :
    let lower := wirePairPrefix input
    let D := wirePairPrefix (wirePairSuffix input)
    let points := wirePairPrefix (wirePairSuffix (wirePairSuffix input))
    AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix (wirePairSuffix (wirePairSuffix
        (hsCoeffBoxEvalStep r
          (wirePair input (wirePair cursor (wirePair remaining accumulator)))))))) =
      AdjoinRoot.mk (modulus lower) (decode accumulator) +
        AdjoinRoot.mk (modulus lower)
          (decode (hsCoeffTermProgram r lower D points
            (remaining.take lower.length) cursor)) := by
  dsimp only
  simp only [hsCoeffBoxEvalStep,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    decode_frontierPolyAdd, map_add]

theorem hsCoeffTermProgram_length_le (r : ℕ)
    (lower D points coeff cursor : List Bool) :
    (hsCoeffTermProgram r lower D points coeff cursor).length ≤
      lower.length := by
  simp only [hsCoeffTermProgram]
  split
  · exact frontierGraphModularMul_length_le lower coeff _
  · simp

theorem hsCoeffBoxEvalStep_length (r : ℕ)
    (input cursor remaining accumulator : List Bool)
    (hacc : accumulator.length ≤ (wirePairPrefix input).length) :
    (wirePairSuffix (wirePairSuffix (wirePairSuffix
      (hsCoeffBoxEvalStep r
        (wirePair input (wirePair cursor (wirePair remaining accumulator))))))).length ≤
      (wirePairPrefix input).length := by
  simp only [hsCoeffBoxEvalStep,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact (Cslib.AffineDisperser.Li.length_polyAdd_le _ _).trans
    (max_le hacc (hsCoeffTermProgram_length_le r _ _ _ _ _))

theorem hsCoeffBoxIter_state (r : ℕ)
    (input payload : List Bool) (n : ℕ) :
    let state := (hsCoeffBoxEvalStep r)^[n]
      (wirePair input (wirePair [] (wirePair payload [])))
    state = wirePair input (wirePair (List.replicate n true)
      (wirePair (payload.drop (n * (wirePairPrefix input).length))
        (wirePairSuffix (wirePairSuffix (wirePairSuffix state))))) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [hsCoeffBoxEvalStep,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      rw [← List.replicate_one (a := true),
        List.replicate_append_replicate]
      simp only [List.drop_drop]
      congr 2
      have h : (n + 1) * (wirePairPrefix input).length =
          n * (wirePairPrefix input).length + (wirePairPrefix input).length := by
        simp [Nat.add_mul]
      rw [h]

theorem hsCoeffBoxIter_length (r : ℕ)
    (input payload : List Bool) (n : ℕ) :
    (wirePairSuffix (wirePairSuffix (wirePairSuffix
      ((hsCoeffBoxEvalStep r)^[n]
        (wirePair input (wirePair [] (wirePair payload []))))))).length ≤
      (wirePairPrefix input).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hsCoeffBoxIter_state r input payload n]
      exact hsCoeffBoxEvalStep_length r input (List.replicate n true)
        (payload.drop (n * (wirePairPrefix input).length))
        (wirePairSuffix (wirePairSuffix (wirePairSuffix
          ((hsCoeffBoxEvalStep r)^[n]
            (wirePair input (wirePair [] (wirePair payload []))))))) ih

/-- Evaluation of a coefficient box at a point. On input
`wirePair lower (wirePair D (wirePair points payload))` it runs `(D.length + 1)^r` steps of
`hsCoeffBoxEvalStep r` and returns the accumulated value in `𝔽₂[X]/(modulus lower)`. -/
def hsCoeffBoxEvalProgram (r : ℕ) (z : List Bool) : List Bool :=
  let D := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let payload := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z))
  let fuel := List.replicate ((D.length + 1) ^ r) true
  let final := (hsCoeffBoxEvalStep r)^[fuel.length]
    (UniqueGames.DKKMS.wirePair z (UniqueGames.DKKMS.wirePair [] (UniqueGames.DKKMS.wirePair payload [])))
  UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix final))

theorem hsCoeffBoxIter_value (r : ℕ)
    (input payload : List Bool) (n : ℕ) :
    let lower := wirePairPrefix input
    let D := wirePairPrefix (wirePairSuffix input)
    let points := wirePairPrefix (wirePairSuffix (wirePairSuffix input))
    AdjoinRoot.mk (modulus lower)
      (decode (wirePairSuffix (wirePairSuffix (wirePairSuffix
        ((hsCoeffBoxEvalStep r)^[n]
          (wirePair input (wirePair [] (wirePair payload [])))))))) =
      ∑ j : Fin n,
        AdjoinRoot.mk (modulus lower)
          (decode (hsCoeffTermProgram r lower D points
            (frontierFieldSlot lower.length payload j.val) (List.replicate j.val true))) := by
  induction n with
  | zero =>
      simp [decode]
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hsCoeffBoxIter_state r input payload n]
      simp only [hsCoeffBoxEvalStep_value]
      rw [ih]
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
        frontierFieldSlot, Nat.mul_comm (wirePairPrefix input).length n]

theorem hsCoeffBoxEvalProgram_value (r : ℕ)
    (lower D points payload : List Bool) :
    AdjoinRoot.mk (modulus lower)
      (decode (hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair D (wirePair points payload))))) =
      ∑ j : Fin ((D.length + 1) ^ r),
        AdjoinRoot.mk (modulus lower)
          (decode (hsCoeffTermProgram r lower D points
            (frontierFieldSlot lower.length payload j.val) (List.replicate j.val true))) := by
  have h := hsCoeffBoxIter_value r (wirePair lower (wirePair D (wirePair points payload)))
    payload ((D.length + 1) ^ r)
  dsimp only at h
  rw [wirePairPrefix_wirePair] at h
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at h
  simpa only [hsCoeffBoxEvalProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate] using h

open Cslib Cslib.AffineDisperser.Li Polynomial in
theorem frontierHSCoeffBoxEval_eq_legacy (r : ℕ) (lower degree point coefficients : List Bool) :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSCoeffBoxEval r lower point coefficients degree.length)) =
      AdjoinRoot.mk (modulus lower) (decode (hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair degree (wirePair point coefficients))))) := by
  let φ := fun w => AdjoinRoot.mk (modulus lower) (decode w)
  have hadd (a b : List Bool) : φ (polyAdd a b) = φ a + φ b := by
    unfold φ
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add]
  have hterm (i : ℕ) :
      φ (frontierHSBoxTerm r lower point coefficients degree.length i) =
        φ (hsCoeffTermProgram r lower degree point (frontierFieldSlot lower.length coefficients i)
          (List.replicate i true)) := by
    unfold φ
    rw [hsCoeffTermProgram_reflect]
    simp only [List.length_replicate]
    unfold frontierHSBoxTerm
    by_cases h : (∑ j : Fin r, frontierHSExponent degree.length i j.val) ≤ degree.length
    · rw [if_pos h, if_pos (show (∑ j : Fin r,
        i / (degree.length + 1) ^ j.val % (degree.length + 1)) ≤ degree.length from h)]
      unfold frontierGraphModularMul
      rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode, polyOfBits_polyMul,
        frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_mul,
        frontierHSMonomial_reflect]
    · rw [if_neg h, if_neg (show ¬ (∑ j : Fin r,
        i / (degree.length + 1) ^ j.val % (degree.length + 1)) ≤ degree.length from h)]
      simp [decode]
  have hsum (n : ℕ) :
      φ ((List.range n).foldl
        (fun acc i => polyAdd acc (frontierHSBoxTerm r lower point coefficients degree.length i)) []) =
      ∑ i ∈ Finset.range n,
        φ (hsCoeffTermProgram r lower degree point (frontierFieldSlot lower.length coefficients i)
          (List.replicate i true)) := by
    induction n with
    | zero => simp [φ, decode]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        hadd, ih, hterm, Finset.sum_range_succ]
  rw [hsCoeffBoxEvalProgram_value]
  exact (hsum _).trans (Fin.sum_univ_eq_sum_range
    (fun i => φ (hsCoeffTermProgram r lower degree point (frontierFieldSlot lower.length coefficients i)
      (List.replicate i true))) _).symm

open scoped BigOperators

/-- Correctness of `hsCoeffBoxEvalProgram`: on a list of `r` point words and a full coefficient
box, all of width `lower.length`, the program outputs the value at the decoded point of the
polynomial `decodeHSCoefficientBox` decoded from the box. -/
theorem hsCoeffBoxEvalProgram_reflect (r : ℕ)
    (lower D : List Bool) (points : Fin r → List Bool)
    (coeffs : HSCoefficientBox r D.length → List Bool)
    (hpoints : ∀ i, (points i).length = lower.length)
    (hcoeffs : ∀ a, (coeffs a).length = lower.length) :
    AdjoinRoot.mk (modulus lower)
      (decode (hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair D
          (wirePair (List.ofFn points).flatten
            (List.ofFn (fun j : Fin ((D.length + 1) ^ r) =>
              coeffs ((hsCoefficientBoxFinEquiv r D.length).symm j))).flatten))))) =
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (points i)))
        (decodeHSCoefficientBox
          (fun a => AdjoinRoot.mk (modulus lower) (decode (coeffs a)))) := by
  let pointWords := List.ofFn points
  let coeffWords := List.ofFn (fun j : Fin ((D.length + 1) ^ r) =>
    coeffs ((hsCoefficientBoxFinEquiv r D.length).symm j))
  have hpwidth : ∀ b ∈ pointWords, b.length = lower.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    exact hpoints i
  have hcwidth : ∀ b ∈ coeffWords, b.length = lower.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
    exact hcoeffs _
  have hpblock (i : Fin r) :
      frontierFieldSlot lower.length pointWords.flatten i.val = points i := by
    have hi : i.val < pointWords.length := by simp [pointWords]
    have h := take_drop_flatten_of_length lower.length pointWords hpwidth i.val hi
    simp only [pointWords, List.getElem_ofFn] at h
    simpa only [frontierFieldSlot, Nat.mul_comm lower.length i.val] using h
  have hcblock (j : Fin ((D.length + 1) ^ r)) :
      frontierFieldSlot lower.length coeffWords.flatten j.val =
        coeffs ((hsCoefficientBoxFinEquiv r D.length).symm j) := by
    have hj : j.val < coeffWords.length := by simp [coeffWords]
    have h := take_drop_flatten_of_length lower.length coeffWords hcwidth j.val hj
    simp only [coeffWords, List.getElem_ofFn] at h
    simpa only [frontierFieldSlot, Nat.mul_comm lower.length j.val] using h
  change AdjoinRoot.mk (modulus lower)
    (decode (hsCoeffBoxEvalProgram r
      (wirePair lower (wirePair D (wirePair pointWords.flatten coeffWords.flatten))))) = _
  rw [hsCoeffBoxEvalProgram_value]
  rw [← hsCoefficientBox_eval_rankSum r D.length
    (fun a => AdjoinRoot.mk (modulus lower) (decode (coeffs a)))
    (fun i => AdjoinRoot.mk (modulus lower) (decode (points i)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [hcblock j, hsCoeffTermProgram_reflect]
  simp only [List.length_replicate]
  simp_rw [hpblock]
  rfl

end
end PCP.HarshaSudan
