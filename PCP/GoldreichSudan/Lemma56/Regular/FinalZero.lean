import PCP.GoldreichSudan.Lemma56.Regular.Extraction

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Lemma 5.6, condition (4): vanishing at the final level

For the regular verifier of Lemma 5.6 of Goldreich–Sudan (built on the
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), this file proves that the polynomial decoded
from a low-rejection proof vanishes on every point whose first coordinate is the final level tag,
which is condition (4) of the proof. The common point of a batch is uniformly distributed
(`almssRegularVerifierRandomness_common_eventProb_eq`), so the Schwartz–Zippel lower bound for a
nonzero slice contradicts the verifier's bound on the probability that the slice is nonzero at the
common point.
-/

set_option linter.style.haveILetI false in
/-- The common point `R.batch.1.common` of the regular ALMSS randomness is uniformly distributed
on `K^{m'}`: every event about it has the same probability as under the uniform distribution. -/
theorem almssRegularVerifierRandomness_common_eventProb_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {p h m : ℕ}
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (scalar : AlmssAnchoredBatchNode p h m ↪ K)
    (hfresh : Fintype.card (AlmssBatchNode p h m) < Fintype.card K)
    (E : (Fin (mPrime m) → K) → Prop) :
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
      E R.batch.1.common) = Probability.eventProb E := by
  classical
  let Rest := (K × Kˣ) × (Fin (mPrime m + 3) ↪ K)
  let Extra :=
    (((Fin (mPrime m + 1) → K) ×
      ((Fin (mPrime m + 1) → K) × Kˣ)) × AlmssFreshCurveParameter scalar)
  letI : Nonempty (Fin (mPrime m + 3) ↪ K) := ⟨⟨nodesFirst, hnodesFirst⟩⟩
  letI : Nonempty Rest := inferInstance
  letI : Nonempty (AlmssFreshCurveParameter scalar) :=
    almssFreshCurveParameter_nonempty scalar hfresh
  letI : Nonempty Extra := inferInstance
  calc
    Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
        E R.batch.1.common) =
      Probability.eventProb (fun q : AlmssGenuineBatchRandomness (K := K) m × Extra =>
        E q.1.1.common) := by
          apply Probability.eventProb_equiv (almssRegularVerifierRandomnessEquiv scalar)
          intro R
          rfl
    _ = Probability.eventProb (fun r : AlmssGenuineBatchRandomness (K := K) m =>
        E r.1.common) := by
          simpa only using
            (PCP.ALMSS.eventProb_prod_fst
              (A := AlmssGenuineBatchRandomness (K := K) m) (B := Extra)
              (fun r => E r.1.common))
    _ = Probability.eventProb (fun q : (Fin (mPrime m) → K) × Rest => E q.1) := by
          apply Probability.eventProb_equiv almssGenuineBatchRandomnessEquiv
          intro r
          rfl
    _ = Probability.eventProb E := PCP.ALMSS.eventProb_prod_fst E

/-- Condition (4) of Lemma 5.6: if the regular ALMSS verifier rejects `X` with probability at most
`10⁻⁶` and `P` has total degree at most `d` and is within relative distance `1/50000` of the
decoded point oracle (with `m' ≤ h`, `p + 1 ≤ h`, `|K| ≥ 10⁵ (d + 1)³`), then `P` vanishes at every
point whose first coordinate is the final level tag. -/
theorem almssRegularSupportedVerifierData_finalZero_of_lowRejection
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
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree ≤ dParam h m)
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000)
    (hdistance :
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000) :
    ∀ u : Fin (mPrime m) → K,
      MvPolynomial.eval
        (Fin.cons (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) u) P = 0 := by
  classical
  by_contra hPne
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  let finalTag : K := levelTag (almssLevelIndex (mPrime m + 1) (by omega))
  let E : (Fin (mPrime m) → K) → Prop := fun u =>
    MvPolynomial.eval (Fin.cons finalTag u) P ≠ 0
  have hF : IsPolyWithBounds
      (fun x : Fin (mPrime m + 1) → K => MvPolynomial.eval x P)
      (dParam h m) (fun _ => dParam h m) := by
    refine ⟨P, hP, ?_, ?_⟩
    · intro j
      exact (MvPolynomial.degreeOf_le_totalDegree P j).trans hP
    · intro x
      rfl
  have hlowUniform :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤ Probability.eventProb E := by
    simpa [E, finalTag] using
      (isPolyWithBounds_fixed_head_eventProb_ge
        (fun x : Fin (mPrime m + 1) → K => MvPolynomial.eval x P)
        hF (levelTag (almssLevelIndex (mPrime m + 1) (by omega))) hPne)
  have hmarg :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.1.common) P ≠ 0) =
        Probability.eventProb E := by
    simpa [E] using
      (almssRegularVerifierRandomness_common_eventProb_eq
        nodesFirst hnodesFirst scalar hfresh E)
  have hlow :
      1 - (dParam h m : ℝ) / (Fintype.card K : ℝ) ≤
        Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.1.common) P ≠ 0) := by
    rw [hmarg]
    exact hlowUniform
  have hupper :
      Probability.eventProb (fun R : AlmssRegularVerifierRandomness K p h m scalar =>
          MvPolynomial.eval (Fin.cons finalTag R.batch.1.common) P ≠ 0) ≤
        3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) := by
    simpa [V, finalTag] using
      (almssRegularSupportedVerifierData_fixedHead_eventProb_le
        enum levelTag blockTag Eorig Eaux hzero hone hq b hh nodesTwo nodesFirst
        hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh L X P hP)
  have hsmall :
      3 * V.rejProb L X +
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) +
          (dParam h m : ℝ) / ((Fintype.card K - 1 : ℕ) : ℝ) +
          (ellPP h m : ℕ) / (Fintype.card (AlmssFreshCurveParameter scalar) : ℝ) < 1 / 8 := by
    exact almssRegularSupportedVerifierData_lowRejection_error_lt_one_eighth
      scalar hh hm hp hfield (by simpa [V] using hrej) hdistance
  let d := dParam h m
  let q := Fintype.card K
  have hfield' : 100000 * (d + 1) ^ 3 ≤ q := by
    simpa [d, q] using hfield
  have hd_cube : d ≤ (d + 1) ^ 3 := by
    calc
      d ≤ d + 1 := by omega
      _ ≤ (d + 1) ^ 3 := Nat.le_pow (by omega)
  have hdq_nat : 2 * d ≤ q := by omega
  have hqpos : 0 < q := Fintype.card_pos
  have hdq_real : (2 : ℝ) * d ≤ q := by
    exact_mod_cast hdq_nat
  have hratio : (d : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hqpos : (0 : ℝ) < q)]
    norm_num
    linarith
  have hbase : 1 / 8 ≤ 1 - (d : ℝ) / q := by
    linarith
  change False
  dsimp [d, q] at hbase
  linarith

end

end
end PCP.GoldreichSudan
