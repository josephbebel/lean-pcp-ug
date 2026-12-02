import PCP.HarshaSudan.Encoded.APPrime.FrontierChecks
import PCP.HarshaSudan.Encoded.Verifier.RawPolynomialValue

/-!
# The point–polynomial consistency check

`hsWordEqualityProgram` tests equality of two field words in the quotient field, and
`hsConsistencyProgram` evaluates the plane answer and the variety answer at their points and
compares both with the point answer (steps (a) and (b) of the Harsha–Sudan verifier). Both are in
`FP`, with `_reflect` correctness lemmas.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan Polynomial
open UniqueGames.DKKMS

/-- On input `wirePair lower (wirePair left right)`, outputs `[true]` exactly when `left` and `right`
decode to the same element of `𝔽₂[X]/(modulus lower)`, and `[false]` otherwise. -/
def hsWordEqualityProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let words := wirePairSuffix z
  let left := wirePairPrefix words
  let right := wirePairSuffix words
  [frontierQuotientZero lower (Cslib.AffineDisperser.Li.polyAdd left right)]

open Cslib Cslib.AffineDisperser.Li in
theorem hsWordEqualityProgram_reflect (lower left right : List Bool) :
    hsWordEqualityProgram (wirePair lower (wirePair left right)) = [true] ↔
      AdjoinRoot.mk (modulus lower) (decode left) =
        AdjoinRoot.mk (modulus lower) (decode right) := by
  simp only [hsWordEqualityProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.cons.injEq, and_true]
  rw [frontierQuotientZero_reflect, ← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd,
    frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode, map_add,
    add_eq_zero_iff_eq_neg, ← map_neg, CharTwo.neg_eq]

/-- The consistency test on three raw answers. The input carries the field word `lower`, the
unary degree `D`, the unary grid size, the plane point `t`, the variety point `v` and the three
answer blocks (point, plane, variety). The output is `[true]` when the point answer equals both
the plane polynomial evaluated at `t` and the variety polynomial (degree
`r * gridSize * D`) evaluated at `v`. -/
def hsConsistencyProgram (r : ℕ) (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let D := wirePairPrefix (wirePairSuffix z)
  let grid := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let t := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let v := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z))))
  let answers := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z))))
  let varietyDegree := List.replicate (r * grid.length * D.length) false
  let budget := List.replicate (hsAnswerBitBudget lower.length r D.length grid.length) false
  let point := hsRawPointValueProgram (wirePair lower (frontierFieldSlot budget.length answers 0))
  let plane := hsRawPolynomialValueProgram 2 true
    (wirePair lower (wirePair D (wirePair t (frontierFieldSlot budget.length answers 1))))
  let variety := hsRawPolynomialValueProgram r false
    (wirePair lower (wirePair varietyDegree (wirePair v (frontierFieldSlot budget.length answers 2))))
  let planeOK := (hsWordEqualityProgram (wirePair lower (wirePair point plane))).headD false
  let varietyOK := (hsWordEqualityProgram (wirePair lower (wirePair point variety))).headD false
  [planeOK && varietyOK]

theorem hsConsistencyProgram_flag (r : ℕ) (z : List Bool) :
    hsConsistencyProgram r z = [true] ∨ hsConsistencyProgram r z = [false] := by
  unfold hsConsistencyProgram
  dsimp only
  suffices ∀ b : Bool, [b] = [true] ∨ [b] = [false] from this _
  intro b
  cases b <;> simp

attribute [local irreducible] frontierFieldSlot hsRawPointValueProgram hsRawPolynomialValueProgram hsWordEqualityProgram
/-- Correctness of `hsConsistencyProgram`: on encoded points and answers it accepts exactly when
the decoded point value equals the decoded plane polynomial at `t` and the decoded variety
polynomial at `v`. -/
theorem hsConsistencyProgram_reflect (r d gridSize : ℕ) (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (t : Fin 2 → List Bool) (v : Fin r → List Bool)
    (ht : ∀ i, (t i).length = lower.length)
    (hv : ∀ i, (v i).length = lower.length)
    (answers : Fin 3 → Answer (hsAnswerBitBudget lower.length r d gridSize)) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let point := decodeHSPointValueRaw (AdjoinRoot (modulus lower))
      fieldBits r d gridSize (answers 0)
    hsConsistencyProgram r
      (wirePair lower (wirePair (List.replicate d false)
        (wirePair (List.replicate gridSize false)
          (wirePair (List.ofFn t).flatten
            (wirePair (List.ofFn v).flatten
              (List.ofFn (fun i : Fin 3 => List.ofFn (answers i))).flatten))))) = [true] ↔
      point = MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (t i)))
        (decodeHSPlanePolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize (answers 1)) ∧
      point = MvPolynomial.eval
        (fun i => AdjoinRoot.mk (modulus lower) (decode (v i)))
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus lower))
          fieldBits r d gridSize (answers 2)) := by
  classical
  dsimp only
  let budget := List.replicate (hsAnswerBitBudget lower.length r d gridSize) false
  let answerWords := List.ofFn (fun i : Fin 3 => List.ofFn (answers i))
  have hwidth : ∀ b ∈ answerWords, b.length = budget.length := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
    simp [budget]
  have hblock (j : Fin 3) :
      frontierFieldSlot budget.length answerWords.flatten j.val = List.ofFn (answers j) := by
    have hj : j.val < answerWords.length := by simp [answerWords]
    have h := take_drop_flatten_of_length budget.length answerWords hwidth j.val hj
    simp only [answerWords, List.getElem_ofFn] at h
    simpa only [frontierFieldSlot, Nat.mul_comm budget.length j.val] using h
  have hhead (left right : List Bool) :
      (hsWordEqualityProgram (wirePair lower (wirePair left right))).headD false = true ↔
        hsWordEqualityProgram (wirePair lower (wirePair left right)) = [true] := by
    simp only [hsWordEqualityProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.headD_cons, List.cons.injEq, and_true]
  simp only [hsConsistencyProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  have hb0 := hblock (0 : Fin 3)
  have hb1 := hblock (1 : Fin 3)
  have hb2 := hblock (2 : Fin 3)
  simp only [budget, List.length_replicate, answerWords, Fin.val_zero, Fin.val_one] at hb0 hb1 hb2
  have htwo : (2 : Fin 3).val = 2 := by decide
  rw [htwo] at hb2
  simp only [List.cons.injEq, and_true, Bool.and_eq_true]
  rw [hb0, hb1, hb2, hhead, hhead,
    hsWordEqualityProgram_reflect, hsWordEqualityProgram_reflect]
  have hpoint := hsRawPointValueProgram_reflect lower r d gridSize (answers 0)
  simp only [hpoint,
    hsRawPlaneValueProgram_reflect lower r d gridSize (answers 1) t ht,
    hsRawVarietyValueProgram_reflect lower r d gridSize (answers 2) v hv]

end BinaryPolynomial
end
end PCP.HarshaSudan

