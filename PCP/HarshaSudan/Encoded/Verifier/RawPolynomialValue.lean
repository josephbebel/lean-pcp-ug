import PCP.HarshaSudan.Encoded.Verifier.RawPoint
import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.Verifier.CoefficientBoxEval

/-!
# Evaluating a tagged polynomial answer at a point

The plane and variety answers of the Harsha–Sudan verifier (TR00-061, steps (a) and (b)) are raw
words made of two tag bits followed by a coefficient box. `hsRawPolynomialValueProgram` evaluates
the coefficient box (the slots of total degree at most `D` in base-`(D + 1)` order) at one point
with `hsCoeffBoxEvalProgram`, and outputs the zero field word when the tag is wrong. It is in `FP`,
and `hsRawPlaneValueProgram_reflect` and `hsRawVarietyValueProgram_reflect` identify its value
with the decoded plane and variety polynomials evaluated at the point.
-/

namespace PCP.HarshaSudan
section

/-- The first `N * f` bits after the two tag bits of a raw answer are the concatenation of its
first `N` coefficient words. -/
theorem hsRawCoefficientPrefix (count f N : ℕ) (hN : N ≤ count)
    (bits : Answer (2 + count * f)) :
    ((List.ofFn bits).drop 2).take (N * f) =
      (List.ofFn (fun j : Fin N => List.ofFn
        ((answerFlatten count f).symm
          (splitTape 2 (count * f) bits).2 (Fin.castLE hN j)))).flatten := by
  have hwidth := Nat.mul_le_mul_right f hN
  let payloadPrefix : Fin (N * f) → Bool := fun k => bits ⟨2 + k.val, by omega⟩
  have hp : ((List.ofFn bits).drop 2).take (N * f) = List.ofFn payloadPrefix := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro i hi hi'
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, payloadPrefix]
  rw [hp, List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext k
  simp only [payloadPrefix, answerFlatten_symm_apply, splitTape_snd_apply]
  congr 1
  apply Fin.ext
  change 2 + (j.val * f + k.val) = 2 + (k.val + f * j.val)
  ring

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The value of a tagged polynomial answer at a point. On input
`wirePair lower (wirePair D (wirePair points raw))`, it evaluates the coefficient box following the two tag
bits of `raw` at `points`. The tag is accepted when the first bit is `true` (for `plane = true`),
or when the bits are `false, true` (for `plane = false`, a variety answer); on any other tag the
output is the zero word of length `lower.length`. -/
def hsRawPolynomialValueProgram (r : ℕ) (plane : Bool)
    (z : List Bool) : List Bool :=
  let lower := UniqueGames.DKKMS.wirePairPrefix z
  let rest := UniqueGames.DKKMS.wirePairSuffix z
  let D := UniqueGames.DKKMS.wirePairPrefix rest
  let input := UniqueGames.DKKMS.wirePairSuffix rest
  let points := UniqueGames.DKKMS.wirePairPrefix input
  let raw := UniqueGames.DKKMS.wirePairSuffix input
  let span := (D.length + 1) ^ r * lower.length
  let payload := (raw.drop 2).take span
  let guard := frontierHSRawPolynomialTag plane raw
  if guard then hsCoeffBoxEvalProgram r (UniqueGames.DKKMS.wirePair lower
    (UniqueGames.DKKMS.wirePair D (UniqueGames.DKKMS.wirePair points payload)))
  else List.replicate lower.length false

attribute [local irreducible] hsCoeffBoxEvalProgram

theorem hsRawPolynomialValueProgram_eq (r : ℕ) (plane : Bool)
    (lower D points raw : List Bool) :
    hsRawPolynomialValueProgram r plane
      (wirePair lower (wirePair D (wirePair points raw))) =
      if (if plane then raw.headD false
        else !raw.headD false && (raw.drop 1).headD false)
      then hsCoeffBoxEvalProgram r
        (wirePair lower (wirePair D (wirePair points
          (((raw.drop 1).drop 1).take
            ((D.length + 1) ^ r * lower.length)))))
      else List.replicate lower.length false := by
  simp only [hsRawPolynomialValueProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  cases plane <;> cases raw with
  | nil => rfl
  | cons b bs => cases bs <;> rfl

theorem frontierHSRawPolynomialValue_eq_legacy (r : ℕ) (plane : Bool)
    (lower D points raw : List Bool) :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSRawPolynomialValue r plane lower points raw D.length)) =
      AdjoinRoot.mk (modulus lower) (decode (hsRawPolynomialValueProgram r plane
        (wirePair lower (wirePair D (wirePair points raw))))) := by
  have hzero (n : ℕ) : decode (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, decode, bit, ih]
  simp only [hsRawPolynomialValueProgram, frontierHSRawPolynomialValue,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  by_cases hg' : frontierHSRawPolynomialTag plane raw = true
  · rw [if_pos hg', if_pos hg']
    exact frontierHSCoeffBoxEval_eq_legacy _ _ _ _ _
  · rw [if_neg hg', if_neg hg']
    simp [decode, hzero]

/-- Correctness of `hsRawPolynomialValueProgram` on an answer with `count ≥ (d + 1)^r`
coefficient slots: when the tag guard holds, the output decodes to the value at `points` of the
decoded coefficient box, and otherwise to zero. -/
theorem hsRawPolynomialValueProgram_reflect
    (r : ℕ) (plane : Bool) (lower D : List Bool) (d count : ℕ)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (2 + count * lower.length))
    (points : Fin r → List Bool)
    (hD : D.length = d)
    (hcount : (d + 1) ^ r ≤ count)
    (hpoints : ∀ i, (points i).length = lower.length) :
    let tag := (splitTape 2 (count * lower.length) bits).1
    let guard := if plane then hsPlaneAnswerGuard tag
      else hsVarietyAnswerGuard tag
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (hsRawPolynomialValueProgram r plane
        (wirePair lower (wirePair D (wirePair (List.ofFn points).flatten (List.ofFn bits)))))) =
      if guard then
        MvPolynomial.eval
          (fun i => AdjoinRoot.mk (modulus lower) (decode (points i)))
          (decodeHSCoefficientBox
            (fun a => fieldBits
              ((answerFlatten count lower.length).symm
                (splitTape 2 (count * lower.length) bits).2
                (Fin.castLE hcount (hsCoefficientBoxFinEquiv r d a)))))
      else 0 := by
  classical
  subst d
  let coeffs : HSCoefficientBox r D.length → List Bool := fun a =>
    List.ofFn ((answerFlatten count lower.length).symm
      (splitTape 2 (count * lower.length) bits).2
      (Fin.castLE hcount (hsCoefficientBoxFinEquiv r D.length a)))
  have hcoeffs : ∀ a, (coeffs a).length = lower.length := by
    intro a
    simp [coeffs]
  have hprefix :
      (((List.ofFn bits).drop 1).drop 1).take
        ((D.length + 1) ^ r * lower.length) =
      (List.ofFn (fun j : Fin ((D.length + 1) ^ r) =>
        coeffs ((hsCoefficientBoxFinEquiv r D.length).symm j))).flatten := by
    have hp := hsRawCoefficientPrefix count lower.length
      ((D.length + 1) ^ r) hcount bits
    simp only [List.drop_drop, Nat.reduceAdd]
    simp only [coeffs, Equiv.apply_symm_apply]
    exact hp
  have hguard :
      (if plane then (List.ofFn bits).headD false
        else !(List.ofFn bits).headD false &&
          ((List.ofFn bits).drop 1).headD false) =
        (if plane then
          hsPlaneAnswerGuard (splitTape 2 (count * lower.length) bits).1
          else hsVarietyAnswerGuard
            (splitTape 2 (count * lower.length) bits).1) := by
    have h0 := hsRawTag count lower.length bits 0
    have h1 := hsRawTag count lower.length bits 1
    have hh0 (raw : List Bool) : raw.headD false = raw.getD 0 false := by
      cases raw <;> rfl
    have hh1 (raw : List Bool) :
        (raw.drop 1).headD false = raw.getD 1 false := by
      cases raw with
      | nil => rfl
      | cons _ tail => cases tail <;> rfl
    rw [hh0, hh1]
    have h0' : (List.ofFn bits).getD 0 false =
        (splitTape 2 (count * lower.length) bits).1 0 := h0
    have h1' : (List.ofFn bits).getD 1 false =
        (splitTape 2 (count * lower.length) bits).1 1 := h1
    rw [h0', h1']
    cases plane <;> rfl
  dsimp only
  rw [hsRawPolynomialValueProgram_eq, hguard]
  have hvalue := hsCoeffBoxEvalProgram_reflect r lower D points coeffs hpoints hcoeffs
  split_ifs with hg
  all_goals
    first
    | rw [hprefix, hvalue]
      simp only [coeffs, quotientCoeffEquiv, Equiv.coe_fn_mk]
    | rw [decode_zeroReplicate]
      simp

/-- The plane case of `hsRawPolynomialValueProgram`: it evaluates
`decodeHSPlanePolynomialRaw` at the two given points. -/
theorem hsRawPlaneValueProgram_reflect (lower : List Bool) (r d gridSize : ℕ)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize))
    (points : Fin 2 → List Bool)
    (hpoints : ∀ i, (points i).length = lower.length) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (hsRawPolynomialValueProgram 2 true
        (wirePair lower (wirePair (List.replicate d false)
          (wirePair (List.ofFn points).flatten (List.ofFn bits)))))) =
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (points i)))
        (decodeHSPlanePolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize bits) := by
  classical
  have hcount : (d + 1) ^ 2 ≤ hsAnswerCoeffCount r d gridSize :=
    hsPlaneCoeffCount_le r d gridSize
  have hgen := hsRawPolynomialValueProgram_reflect 2 true lower
    (List.replicate d false) d (hsAnswerCoeffCount r d gridSize)
    bits points (List.length_replicate) hcount hpoints
  dsimp only at hgen
  dsimp only at hgen ⊢
  rw [decodeHSPlanePolynomialRaw_eq]
  by_cases hg : hsPlaneAnswerGuard
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).1 = true
  · simp only [hg, ite_true] at hgen ⊢
    exact hgen
  · simp only [hg, Bool.false_eq_true, ite_false] at hgen ⊢
    have hzero : decodeHSCoefficientBox
        (fun _ : HSCoefficientBox 2 d =>
          (0 : AdjoinRoot (modulus lower))) = 0 := by
      simp [decodeHSCoefficientBox]
    exact hgen.trans (by rw [hzero]; simp)

/-- The variety case of `hsRawPolynomialValueProgram`, with degree bound `r * gridSize * d`:
it evaluates `decodeHSVarietyPolynomialRaw` at the `r` given points. -/
theorem hsRawVarietyValueProgram_reflect (lower : List Bool) (r d gridSize : ℕ)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (bits : Answer (hsAnswerBitBudget lower.length r d gridSize))
    (points : Fin r → List Bool)
    (hpoints : ∀ i, (points i).length = lower.length) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower)
      (decode (hsRawPolynomialValueProgram r false
        (wirePair lower (wirePair (List.replicate (r * gridSize * d) false)
          (wirePair (List.ofFn points).flatten (List.ofFn bits)))))) =
      MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (points i)))
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize bits) := by
  classical
  have hcount : (r * gridSize * d + 1) ^ r ≤ hsAnswerCoeffCount r d gridSize :=
    hsVarietyCoeffCount_le r d gridSize
  have hgen := hsRawPolynomialValueProgram_reflect r false lower
    (List.replicate (r * gridSize * d) false) (r * gridSize * d)
    (hsAnswerCoeffCount r d gridSize)
    bits points (List.length_replicate) hcount hpoints
  dsimp only at hgen ⊢
  rw [decodeHSVarietyPolynomialRaw_eq]
  by_cases hg : hsVarietyAnswerGuard
      (splitTape 2 (hsAnswerCoeffCount r d gridSize * lower.length) bits).1 = true
  · simp only [hg, ite_true] at hgen ⊢
    exact hgen
  · simp only [hg, Bool.false_eq_true, ite_false] at hgen ⊢
    have hzero : decodeHSCoefficientBox
        (fun _ : HSCoefficientBox r (r * gridSize * d) =>
          (0 : AdjoinRoot (modulus lower))) = 0 := by
      simp [decodeHSCoefficientBox]
    exact hgen.trans (by rw [hzero]; simp)

end BinaryPolynomial
end
end PCP.HarshaSudan
