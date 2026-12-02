import PCP.HarshaSudan.Encoded.APPrime.HomogeneousTransport
import PCP.HarshaSudan.AP.PrimeGapPCSCircuit

/-!
# The encoded matrix question

`matrixImageProgram` computes the image of a point under one of the `AP′` matrices on flat
coefficient words, and `matrixQueryProgram` prepends the leading `f_0 = β` coordinate to obtain
the complete matrix query of the constraint `C_x`, with exact length and
correctness (`_reflect`) lemmas.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The image of a flat point under the `k`-th `AP′` query matrix, as a flat coefficient word:
the two homogeneous successor matrices for `k = 1, 2`, the zero matrix for `k = 5`, and the
projection matrix otherwise.  The input is `wirePair outer (wirePair beta (wirePair unaryM flatPoint))`. -/
def matrixImageProgram (k : Fin 6) (z : List Bool) : List Bool :=
  let outer := wirePairPrefix z
  let pointFrame := wirePairSuffix (wirePairSuffix z)
  if k = 1 then homogeneousMatrixVectorProgram false z
  else if k = 2 then homogeneousMatrixVectorProgram true z
  else if k = 5 then List.replicate
    (((wirePairPrefix pointFrame).length + 2) * outer.length) false
  else projectionMatrixVectorProgram (wirePair outer pointFrame)

/-- The complete `k`-th matrix query: the leading coordinate `f_0 = β` (reduced modulo
`modulus outer`) followed by `matrixImageProgram k`. -/
def matrixQueryProgram (k : Fin 6) (z : List Bool) : List Bool :=
  let outer := wirePairPrefix z
  let beta := wirePairPrefix (wirePairSuffix z)
  padCoefficientWord outer.length (frontierGraphModularMul outer beta [true]) ++
    matrixImageProgram k z

attribute [local irreducible] homogeneousMatrixVectorProgram
  projectionMatrixVectorProgram frontierGraphModularMul

theorem matrixImageProgram_length (k : Fin 6) (outer beta flat : List Bool)
    (m : ℕ) (hflat : flat.length = (m + 2) * outer.length) :
    (matrixImageProgram k
      (wirePair outer (wirePair beta (wirePair (List.replicate m false) flat)))).length =
        (m + 2) * outer.length := by
  fin_cases k <;> simp only [matrixImageProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  all_goals simp
  all_goals first
    | exact homogeneousMatrixVectorProgram_length false outer beta flat m
    | exact homogeneousMatrixVectorProgram_length true outer beta flat m
    | exact projectionMatrixVectorProgram_length outer flat m hflat

theorem matrixQueryProgram_length (k : Fin 6) (outer beta flat : List Bool)
    (m : ℕ) (hflat : flat.length = (m + 2) * outer.length) :
    (matrixQueryProgram k
      (wirePair outer (wirePair beta (wirePair (List.replicate m false) flat)))).length =
        (m + 3) * outer.length := by
  simp only [matrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_append, padCoefficientWord_length]
  rw [matrixImageProgram_length k outer beta flat m hflat]
  ring

/-- Block `i` of `matrixImageProgram k` decodes to coordinate `i` of the `k`-th query matrix
`apPrimeQueryRhoHat ι …` applied to the decoded slots of `point`. -/
theorem matrixImageProgram_reflect (k : Fin 6) (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (m : ℕ) [NeZero m]
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    {P : DeBruijnColorProblem}
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) → AdjoinRoot (modulus inner))
    (tag : Fin 4 → AdjoinRoot (modulus inner))
    (CA : ColorArithmetization P (AdjoinRoot (modulus inner))) (L : ℕ)
    (point : RandTape (outer.length * (m + 2))) (i : Fin (m + 2)) :
    let iota := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (matrixImageProgram k
        (wirePair outer (wirePair beta (wirePair (List.replicate m false) (List.ofFn point)))))
      i.val)) =
      (apPrimeQueryRhoHat iota
        (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L) k).mulVec
          (fun j => AdjoinRoot.mk (modulus outer) (decode
            (List.ofFn (mipTapeSlots outer.length (m + 2) point j)))) i := by
  let iota := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  have hp := projectionMatrixVectorProgram_reflect outer m iota TH tag CA
    (AdjoinRoot.root (modulus inner)) L point i
  have h0 := homogeneousMatrixVectorProgram_lift_reflect false inner outer beta
    m hroot TH tag CA L point i
  have h1 := homogeneousMatrixVectorProgram_lift_reflect true inner outer beta
    m hroot TH tag CA L point i
  fin_cases k <;> simp [matrixImageProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  · exact hp
  · exact h0
  · exact h1
  · change _ = (apPrimePaddedRhoHat iota
      (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L) 0).mulVec _ i
    exact hp
  · change _ = (apPrimePaddedRhoHat iota
      (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L) 0).mulVec _ i
    exact hp
  · change _ = (0 : Matrix (Fin (m + 2)) (Fin (m + 2))
      (AdjoinRoot (modulus outer))).mulVec _ i
    simp [frontierFieldSlot, List.drop_replicate,
      List.take_replicate, decode_zero_run, Matrix.mulVec, dotProduct]

/-- Block `i` of `matrixQueryProgram k` decodes to coordinate `i` of the `AP′` query point
`queryPoint … (Sum.inr (Sum.inl k))`: `β` in coordinate `0`, then the image under the `k`-th
query matrix. -/
theorem matrixQueryProgram_reflect (k : Fin 6) (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (m : ℕ) [NeZero m]
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    {P : DeBruijnColorProblem}
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) → AdjoinRoot (modulus inner))
    (tag : Fin 4 → AdjoinRoot (modulus inner))
    (CA : ColorArithmetization P (AdjoinRoot (modulus inner))) (L : ℕ)
    (point : RandTape (outer.length * (m + 2)))
    (h : ℕ) (hs : Fin h → AdjoinRoot (modulus outer)) (i : Fin (m + 3)) :
    let iota := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (matrixQueryProgram k
        (wirePair outer (wirePair beta (wirePair (List.replicate m false) (List.ofFn point)))))
      i.val)) =
      queryPoint (m + 2) h
        (fun j => (AdjoinRoot.mk (modulus outer) (decode beta)) ^ (j.val + 1)) hs
        (apPrimeQueryRhoHat iota
          (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L))
        (fun j => AdjoinRoot.mk (modulus outer) (decode
          (List.ofFn (mipTapeSlots outer.length (m + 2) point j))))
        (Sum.inr (Sum.inl k)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [matrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Fin.val_zero,
      queryPoint, Fin.cons_zero]
    rw [frontierFieldSlot_zero_append _ _ _ (padCoefficientWord_length outer.length _),
      decode_padCoefficientWord outer.length _ (frontierGraphModularMul_length_le outer beta [true]),
      frontierGraphModularMul_reflect]
    simp [decode, bit]
  · simp only [matrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, Fin.val_succ,
      queryPoint, Fin.cons_succ]
    rw [frontierFieldSlot_succ_append _ _ _ (padCoefficientWord_length outer.length _)]
    exact matrixImageProgram_reflect k inner outer beta m hroot TH tag CA L point j

end BinaryPolynomial
end
end PCP.HarshaSudan
