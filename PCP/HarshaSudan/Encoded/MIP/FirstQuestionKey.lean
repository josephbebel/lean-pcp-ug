import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.Encoded.BinaryField.QuotientListWordInjective

/-!
# Proof addresses of the first MIP question

The word computed by `BinaryPolynomial.firstQuestionProgram` serves as the proof address of the
first query of the MIP verifier `hsFullQuestions` of Harsha–Sudan, *Small PCPs with low query
complexity* (§3.4). `hsFullQuestions_canonicalGrid_firstQuestion_key_iff` shows that two random
tapes give the same word exactly when the verifier asks the same first question on them.
-/

namespace PCP.HarshaSudan
section

open Polynomial

/-- On random tapes `R`, `T`, the words `firstQuestionProgram` computes are equal exactly when
`hsFullQuestions` asks the same first question; this includes tapes with a coordinate on the grid,
where the question is the point zero. -/
theorem hsFullQuestions_canonicalGrid_firstQuestion_key_iff
    (lower : List Bool) (m r N k s t : ℕ)
    [Fact (Irreducible (BinaryPolynomial.modulus lower))]
    [Fintype (AdjoinRoot (BinaryPolynomial.modulus lower))]
    [DecidableEq (AdjoinRoot (BinaryPolynomial.modulus lower))]
    (hcap : N ≤ 2 ^ lower.length) (hstrict : N < 2 ^ lower.length)
    (I : GapPCSInstance (AdjoinRoot (BinaryPolynomial.modulus lower)) m k s t)
    (E : Fin k ↪ (Fin r → canonicalGrid
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus lower) lower.length
        (BinaryPolynomial.modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some
          (BinaryPolynomial.modulus_degree lower))) hcap))
    (jSel : UniformConstraintSelector
      (AdjoinRoot (BinaryPolynomial.modulus lower)) m t)
    (R T : RandTape (lower.length * (3 * m + 2 + r))) :
    let key : RandTape (lower.length * (3 * m + 2 + r)) → List Bool :=
      fun U => BinaryPolynomial.firstQuestionProgram
        (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
          (UniqueGames.DKKMS.wirePair (List.replicate N false)
            (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn U)))))
    let question := fun U : RandTape (lower.length * (3 * m + 2 + r)) =>
      (hsFullQuestions I
        (canonicalGrid
          (BinaryPolynomial.quotientCoeffEquiv
            (BinaryPolynomial.modulus lower) lower.length
            (BinaryPolynomial.modulus_monic lower)
            (Polynomial.natDegree_eq_of_degree_eq_some
              (BinaryPolynomial.modulus_degree lower))) hcap)
        E jSel (fullMIPCoeffTapeEquiv
          (BinaryPolynomial.modulus lower) lower.length m r
          (BinaryPolynomial.modulus_monic lower)
          (Polynomial.natDegree_eq_of_degree_eq_some
            (BinaryPolynomial.modulus_degree lower)) U)) 0
    key R = key T ↔ question R = question T := by
  dsimp only
  let key := fun U : RandTape (lower.length * (3 * m + 2 + r)) =>
    BinaryPolynomial.firstQuestionProgram
      (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair (List.replicate m false)
        (UniqueGames.DKKMS.wirePair (List.replicate N false)
          (UniqueGames.DKKMS.wirePair (List.replicate r false) (List.ofFn U)))))
  have hlen (U : RandTape (lower.length * (3 * m + 2 + r))) :
      (key U).length = m * lower.length :=
    BinaryPolynomial.firstQuestionProgram_length lower m N r (List.ofFn U)
  rw [hsFullQuestions_canonicalGrid_firstQuestion lower m r N k s t
      hcap hstrict I E jSel R,
    hsFullQuestions_canonicalGrid_firstQuestion lower m r N k s t
      hcap hstrict I E jSel T]
  simp only [Sum.inl.injEq]
  change key R = key T ↔
    (fun i : Fin m => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
      (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length (key R) i.val))) =
    (fun i : Fin m => AdjoinRoot.mk (BinaryPolynomial.modulus lower)
      (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot lower.length (key T) i.val)))
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← BinaryPolynomial.frontierSampleSlots_flatten lower.length (key R) m (hlen R),
      ← BinaryPolynomial.frontierSampleSlots_flatten lower.length (key T) m (hlen T)]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    exact BinaryPolynomial.quotientListWord_injective
      (BinaryPolynomial.modulus lower) lower.length
      (BinaryPolynomial.modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (BinaryPolynomial.modulus_degree lower))
      _ _
      (BinaryPolynomial.frontierFieldSlot_length_of_flat lower (key R) m i.val (hlen R) i.isLt)
      (BinaryPolynomial.frontierFieldSlot_length_of_flat lower (key T) m i.val (hlen T) i.isLt)
      (congrFun h i)

end
end PCP.HarshaSudan
