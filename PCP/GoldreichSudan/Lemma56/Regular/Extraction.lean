import PCP.GoldreichSudan.Lemma56.Regular.FirstDegree

/-!
# Lemma 5.6: the decoded polynomial of a low-rejection proof

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), a proof rejected with probability at most
`10⁻⁶` has a point oracle within relative distance `1/50000` of a polynomial of total degree `< d`
whose degree in the first coordinate is at most `m' + 1`.
-/

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

/-- If the regular ALMSS verifier rejects `X` with probability at most `10⁻⁶` (and
`m' ≤ h`, `p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), there is a polynomial `P` of total degree `< d` whose
evaluation is within relative distance `1/50000` of the decoded point oracle of `X`, and the
function `x ↦ P(x)` is also computed by a polynomial of total degree at most `d` and degree at most
`m' + 1` in the first coordinate (`IsPolyWithBounds`). The proof combines
`almssRegularSupportedVerifierData_rejProb_gt_of_no_closePolynomial` with
`almssRegularSupportedVerifierData_firstVarDegree_of_lowRejection`. -/
theorem almssRegularSupportedVerifierData_exists_closePolynomial_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K)
    (nodesFirst : Fin (mPrime m + 3) → K) (hnodesFirst : Function.Injective nodesFirst)
    (nodesRestrict : Fin (h + 1) → K) (hnodesRestrict : Function.Injective nodesRestrict)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar)) →
      Sym (ZMod 2) (ellPP h m * k))
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000) :
    ∃ P : MvPolynomial (Fin (mPrime m + 1)) K,
      P.totalDegree < dParam h m ∧
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000 ∧
      IsPolyWithBounds (fun x => MvPolynomial.eval x P) (dParam h m)
        (fun j => if j = 0 then mPrime m + 1 else dParam h m) := by
  have hclose : ∃ P : MvPolynomial (Fin (mPrime m + 1)) K,
      P.totalDegree < dParam h m ∧
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000 := by
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    have hhigh :=
      almssRegularSupportedVerifierData_rejProb_gt_of_no_closePolynomial
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X
        (fun g hg => lt_of_not_ge (hnone g hg))
    exact (not_lt_of_ge hrej) hhigh
  obtain ⟨P, hP, hdistance⟩ := hclose
  have hPle : P.totalDegree ≤ dParam h m := Nat.le_of_lt hP
  have hfirst :=
    almssRegularSupportedVerifierData_firstVarDegree_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hPle hfield hrej hdistance
  exact ⟨P, hP, hdistance, hfirst⟩

end

end
end PCP.GoldreichSudan
