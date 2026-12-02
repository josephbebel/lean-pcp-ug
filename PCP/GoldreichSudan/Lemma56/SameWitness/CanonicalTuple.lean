import PCP.GoldreichSudan.Lemma56.SameWitness.OracleUniqueness

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6: the oracles of the merged polynomial answer like the honest oracles

In the proof of Lemma 5.6 of Goldreich–Sudan (built on the Arora–Lund–Motwani–Sudan–Szegedy
(ALMSS) verifier), if `P` is the honest merged polynomial of `(x, y)`, then on every tuple of query
addresses the oracles `almssPolynomialOracles` derived from `P` give the same field answers as the
honest oracles `almssHonestOracles` of `(x, y)`. For the point, line and curve queries this holds
by definition; for the input queries it is the statement that the honest oracles read back the
input values (`almssHonestOracles_agreesWithInputs`).
-/

/-- If `P` is the honest merged polynomial of `(x, y)`, the answers of the oracles derived from
`P` at the query addresses `A` equal the answers of the honest oracles of `(x, y)`. -/
theorem almssSupportedQueryAnswers_polynomial_eq_honest_of_merged
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {p ell h m : ℕ} {H : Finset K}
    (enum : Fin h ≃ H)
    (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H)
    (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H) (hq : 0 < p * ell)
    (L : LinearConditions (ZMod 2) (p * ell))
    (x : Fin (p * ell) → ZMod 2)
    (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
    (hh : 0 < h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (nodesRestrict : Fin (h + 1) → K)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (A : AlmssSupportedQueryAddresses levelTag blockTag enum
      nodesTwo nodesFirst nodesRestrict scalar)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hPmerged : P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L x y
      levelTag) :
    almssSupportedQueryAnswers hh A
        (almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P) =
      almssSupportedQueryAnswers hh A
        (almssHonestOracles H enum blockTag Eorig Eaux hzero hone hq L x y levelTag) := by
  subst P
  funext s
  rcases hslot : finSumFinEquiv.symm s with i | j
  · simp only [almssSupportedQueryAnswers, hslot, almssInputAnswer,
      almssPolynomialOracles, almssHonestOracles]
    have hread := almssHonestOracles_agreesWithInputs H enum blockTag Eorig Eaux hzero hone hq L
      x y levelTag i (A.1 i)
    exact congrArg (fun q : K => almssPadScalar q) hread
  · fin_cases j <;>
      simp [almssSupportedQueryAnswers, almssPolynomialOracles, almssHonestOracles,
        almssSupportedThreeProofQueries, almssSupportedProofAnswer, hslot]

end

end
end PCP.GoldreichSudan
