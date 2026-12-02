import PCP.GoldreichSudan.Lemma56.SameWitness.HeadPadding

universe u v

namespace PCP.GoldreichSudan
section

open DHK

noncomputable section

/-!
# Goldreich–Sudan Lemma 5.6: the oracle tuple of one ambient polynomial

Part of the proof of Lemma 5.6 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*) for the regular Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier. The
file defines the oracle tuple `almssPolynomialOracles` determined by a single polynomial `P` and
shows that a proof with rejection probability at most `10⁻⁶` admits a polynomial `P` of total
degree below `dParam h m`, close to the decoded point oracle, whose oracle tuple passes every
check (1)–(7) of the proof of Lemma 5.6.
-/

/-- The oracle tuple attached to one polynomial `P`: the point table is evaluation of `P`, the
line and curve tables are the coefficients of the restrictions of `P`, and the `i`-th input table
is the level-zero slice `z ↦ P(levelTag 0, padZero (blockTag i, z))` of `P` itself. -/
def almssPolynomialOracles {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K) : AlmssOracles K p h m :=
  { g := fun x => MvPolynomial.eval x P
    glines := fun l r =>
      (restrictToLine (⟨l.1, l.2⟩ : Line K (mPrime m + 1)) P).coeff r
    gcurves := fun C r => (almssCurveRestriction C P).coeff r
    fs := fun i z =>
      MvPolynomial.eval
        (Fin.cons (levelTag 0) (padZero m (Fin.cons (blockTag i.castSucc) z))) P
    padding_ok := True }

/-- If `P` has total degree below `dParam h m`, the polynomial oracle tuple satisfies condition
(1): its point table is a low-degree polynomial, and its line and curve tables are the coefficient
lists of the restrictions of the point table. -/
theorem almssPolynomialOracles_conditionOne
    {K : Type*} [Field K] {p h m : ℕ}
    (levelTag : Fin (mPrime m + 2) ↪ K) (blockTag : Fin (p + 1) → K)
    (P : MvPolynomial (Fin (mPrime m + 1)) K)
    (hP : P.totalDegree < dParam h m) (hh : 0 < h) :
    let O := almssPolynomialOracles levelTag blockTag P
    IsPolyWithBounds O.g (dParam h m) (fun _ => dParam h m) ∧
      (∀ l t, ∑ r : Fin (dParam h m), O.glines l r * t ^ (r : ℕ) =
        O.g (lineEval l t)) ∧
      (∀ C t, ∑ r : Fin (ellPP h m), O.gcurves C r * t ^ (r : ℕ) =
        O.g (curveEval C t)) := by
  dsimp [almssPolynomialOracles]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨P, Nat.le_of_lt hP, ?_, ?_⟩
    · intro j
      exact (MvPolynomial.degreeOf_le_totalDegree P j).trans (Nat.le_of_lt hP)
    · intro z
      rfl
  · intro l t
    exact almssLineRestriction_coeff_eval P hP l t
  · intro C t
    exact almssCurveRestriction_coeff_eval C P hP hh t

/-- A function on `K^{mPrime m}` given by a polynomial of degree zero in every coordinate beyond the
first `m + 1` depends only on the zeroth Rule-Zero block. This is the step `g₀ = f ∘ zBlock₀`. -/
theorem isPolyWithBounds_eq_padZero_zBlock_zero
    {K : Type*} [Field K] {m d : ℕ}
    (F : (Fin (mPrime m) → K) → K)
    (hF : IsPolyWithBounds F d
      (fun j => if (j : ℕ) < m + 1 then d else 0)) :
    ∀ u : Fin (mPrime m) → K,
      F u = F (padZero m (zBlock m u 0)) := by
  classical
  obtain ⟨P, hPtotal, hPdegree, hPeval⟩ := hF
  intro u
  rw [← hPeval u, ← hPeval (padZero m (zBlock m u 0))]
  apply MvPolynomial.eval₂_congr
  intro i c hic hcoeff
  have hci : 0 < c i := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hic)
  have hciDegree : c i ≤ P.degreeOf i := by
    exact MvPolynomial.monomial_le_degreeOf i
      (by simpa [MvPolynomial.mem_support_iff] using hcoeff)
  have hi : (i : ℕ) < m + 1 := by
    by_contra hnot
    have hdegreeZero : P.degreeOf i ≤ 0 := by
      simpa [hnot] using hPdegree i
    omega
  simp [padZero, zBlock, hi]

set_option maxHeartbeats 3000000 in
/-- Lemma 5.6, at fixed restriction nodes `alpha` with nonvanishing barycentric moments
(`hmoments`). If the regular verifier rejects the proof `X` with probability at most `10⁻⁶`, there
is a polynomial `P` of total degree below `dParam h m`, within distance `1/50000` of the decoded
point oracle, whose own oracle tuple satisfies all checks (1)–(7). -/
theorem almssRegularSupportedVerifierData_exists_sameWitnessChecks_at_goodNodes
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (alpha : Fin (h - 1 + 2) ↪ K)
    (nodesRestrict : Fin (h + 1) → K)
    (hnodesRestrict : Function.Injective nodesRestrict)
    (hnode : ∀ j, nodesRestrict j =
      alpha (Fin.cast (by omega : h - 1 + 2 = h + 1).symm j))
    (hmoments : ∀ r : ℕ, r ≤ dParam h m - h →
      ∑ i : Fin (h - 1 + 2),
        PCP.ABSSW.weightedBarycentricCoefficient alpha i *
          alpha i ^ (h + r) ≠ 0)
    (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
    (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
    (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K)
    (L : LinearConditions (ZMod 2) (p * ell))
    (X : OracleIdx p (Fintype.card (Fin m → K))
      (Fintype.card
        (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
          scalar)) → Sym (ZMod 2) (ellPP h m * k))
    (hrej :
      (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
        nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
          L X ≤ 1 / 1000000) :
    ∃ P : MvPolynomial (Fin (mPrime m + 1)) K,
      P.totalDegree < dParam h m ∧
      PCP.ALMSS.dist (almssDecodedPointOracle hh b
        (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict scalar X))
        (fun x => MvPolynomial.eval x P) ≤ 1 / 50000 ∧
      AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux hzero hone hq L
        (almssPolynomialOracles levelTag (fun i => (blockTag i : K)) P) := by
  classical
  obtain ⟨P, hP, hdistance, hfirst⟩ :=
    almssRegularSupportedVerifierData_exists_closePolynomial_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X hrej
  have hPle : P.totalDegree ≤ dParam h m := Nat.le_of_lt hP
  let O : AlmssOracles K p h m :=
    almssPolynomialOracles (h := h) levelTag (fun i => (blockTag i : K)) P
  obtain ⟨hlowDegree, hlines, hcurves⟩ :=
    almssPolynomialOracles_conditionOne levelTag (fun i => (blockTag i : K)) P hP hh
  have hlevelZero :=
    almssRegularSupportedVerifierData_levelZeroDegree_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo hnodesTwo
      nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield
      L X P hPle hrej hdistance
  have hrestrict :=
    almssRegularSupportedVerifierData_restrictDegree_of_lowRejection_at_goodNodes
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst alpha nodesRestrict hnodesRestrict hnode hmoments scalar hcard hfresh
      hfield L X P hPle hrej hdistance
  have hruleZero :=
    almssRegularSupportedVerifierData_ruleZero_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hPle
      hrej hdistance
  have hruleStep :=
    almssRegularSupportedVerifierData_ruleStep_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hPle
      hrej hdistance
  have hfinal :=
    almssRegularSupportedVerifierData_finalZero_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hPle
      hrej hdistance
  have hhead :=
    almssRegularSupportedVerifierData_headPadding_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo nodesFirst
      hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh hfield L X P hP
      hrej hdistance
  have hgzero := isPolyWithBounds_eq_padZero_zBlock_zero
    (fun u : Fin (mPrime m) → K =>
      MvPolynomial.eval (Fin.cons (levelTag 0) u) P) hlevelZero
  let levelFunction : ℕ → (Fin (mPrime m) → K) → K := fun n =>
    if hn : n ≤ mPrime m + 1 then
      fun u => MvPolynomial.eval (Fin.cons (levelTag ⟨n, by omega⟩) u) P
    else fun _ => 0
  let S : RuleSequence K h m :=
    { ζ := fun i => (enum i : K)
      Lhat := almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L)
      f := O.levelZeroRestrict levelTag
      g := levelFunction
      g_zero := by
        intro u
        have htag : (⟨0, by omega⟩ : Fin (mPrime m + 2)) = 0 := by
          apply Fin.ext
          rfl
        simp only [levelFunction]
        change MvPolynomial.eval (Fin.cons (levelTag ⟨0, by omega⟩) u) P =
          MvPolynomial.eval
            (Fin.cons (levelTag 0) (padZero m (zBlock m u 0))) P
        rw [htag]
        exact hgzero u
      rule_zero := by
        simpa [levelFunction, almssLevelIndex] using hruleZero
      rule_step := by
        intro i
        simpa [levelFunction, almssLevelIndex] using hruleStep i }
  have hrules : ∃ S' : RuleSequence K h m,
      S'.ζ = (fun i => (enum i : K)) ∧
      S'.Lhat = almssConstraintTableLhat H
        (almssWidthThreeConstraintTable blockTag Eorig Eaux hzero hone hq L) ∧
      S'.f = O.levelZeroRestrict levelTag ∧
      ∀ (i : ℕ) (hi : i ≤ mPrime m + 1),
        S'.g i = O.level levelTag ⟨i, by omega⟩ := by
    refine ⟨S, rfl, rfl, rfl, ?_⟩
    intro i hi
    funext u
    simp [S, levelFunction, hi, O, almssPolynomialOracles,
      AlmssOracles.level]
  refine ⟨P, hP, hdistance, ?_⟩
  refine
    { lowDegree := by simpa [O] using hlowDegree
      lines_restrict := by simpa [O] using hlines
      curves_restrict := by simpa [O] using hcurves
      firstVarDegree := by simpa [O, almssPolynomialOracles] using hfirst
      rules := hrules
      finalZero := by
        intro u
        change MvPolynomial.eval
          (Fin.cons (levelTag ⟨mPrime m + 1, by omega⟩) u) P = 0
        have htag : (⟨mPrime m + 1, by omega⟩ : Fin (mPrime m + 2)) =
            almssLevelIndex (mPrime m + 1) (by omega) := by
          apply Fin.ext
          rfl
        rw [htag]
        exact hfinal u
      levelZeroDegree := by
        change IsPolyWithBounds
          (fun u : Fin (mPrime m) → K =>
            MvPolynomial.eval (Fin.cons (levelTag 0) u) P)
          (dParam h m)
          (fun j => if (j : ℕ) < m + 1 then dParam h m else 0)
        exact hlevelZero
      restrictDegree := by
        change IsPolyWithBounds
          (fun z : Fin (m + 1) → K =>
            MvPolynomial.eval (Fin.cons (levelTag 0) (padZero m z)) P)
          (dParam h m) (fun _ => h - 1)
        simpa [almssLevelZeroPolynomial_eval] using hrestrict
      agreesWithInputs := by
        intro i z
        rfl
      headPadding := by
        intro c htag z
        change MvPolynomial.eval
          (Fin.cons (levelTag 0) (padZero m (Fin.cons (enum c : K) z))) P = 0
        have htagZero : (0 : Fin (mPrime m + 2)) =
            almssLevelIndex 0 (by omega) := by
          apply Fin.ext
          rfl
        rw [htagZero]
        exact hhead c htag z
      padding := by
        trivial }

set_option maxHeartbeats 3500000 in
/-- **Lemma 5.6 (same witness).** There are restriction nodes `alpha`, chosen before the verifier's
scalar embedding and the proof, such that for every proof `X` with rejection probability at most
`10⁻⁶` some polynomial `P` of total degree below `dParam h m` is within distance `1/50000` of the
decoded point oracle and its own line, curve, input and level tables satisfy every ALMSS check. -/
theorem exists_almssRegularRestrictNodes_sameWitnessChecks_of_lowRejection
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] [Algebra (ZMod 2) K]
    {p ell h m k : ℕ} {H : Finset K}
    (enum : Fin h ≃ H) (levelTag : Fin (mPrime m + 2) ↪ K)
    (blockTag : Fin (p + 1) ↪ H) (Eorig : Fin ell ↪ (Fin m → H))
    (Eaux : (Fin (p * ell) × Fin (p * ell)) ↪ (Fin m → H))
    (hzero : (0 : K) ∈ H) (hone : (1 : K) ∈ H)
    (hq : 0 < p * ell) (b : Module.Basis (Fin k) (ZMod 2) K)
    (hh : 0 < h) (hm : mPrime m ≤ h) (hp : p + 1 ≤ h)
    (nodesTwo : Fin 2 → K) (hnodesTwo : Function.Injective nodesTwo)
    (nodesFirst : Fin (mPrime m + 3) → K)
    (hnodesFirst : Function.Injective nodesFirst)
    (hfield : 100000 * (dParam h m + 1) ^ 3 ≤ Fintype.card K) :
    ∃ alpha : Fin (h - 1 + 2) ↪ K,
      let hEq : h - 1 + 2 = h + 1 := by omega
      let nodesRestrict : Fin (h + 1) → K :=
        fun j => alpha (Fin.cast hEq.symm j)
      let hnodesRestrict : Function.Injective nodesRestrict :=
        alpha.injective.comp (Fin.cast_injective hEq.symm)
      ∀ (scalar : AlmssAnchoredBatchNode.{u, v} p h m ↪ K)
        (hcard : Fintype.card (AlmssBatchNode.{u} p h m) ≤ wParam h m)
        (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K)
        (L : LinearConditions (ZMod 2) (p * ell))
        (X : OracleIdx p (Fintype.card (Fin m → K))
          (Fintype.card
            (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar)) → Sym (ZMod 2) (ellPP h m * k)),
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
            L X ≤ 1 / 1000000 →
        ∃ P : MvPolynomial (Fin (mPrime m + 1)) K,
          P.totalDegree < dParam h m ∧
          PCP.ALMSS.dist (almssDecodedPointOracle hh b
            (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
              scalar X))
            (fun x => MvPolynomial.eval x P) ≤ 1 / 50000 ∧
          AlmssChecks K p ell h m H enum levelTag blockTag Eorig Eaux hzero hone hq L
            (almssPolynomialOracles (h := h) levelTag
              (fun i => (blockTag i : K)) P) := by
  classical
  obtain ⟨alpha, hmoments⟩ :=
    exists_almssRestrictNodes_barycentricMoments_ne_zero
      (K := K) (m := m) hh hfield
  refine ⟨alpha, ?_⟩
  dsimp only
  let hEq : h - 1 + 2 = h + 1 := by omega
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  let hnodesRestrict : Function.Injective nodesRestrict :=
    alpha.injective.comp (Fin.cast_injective hEq.symm)
  intro scalar hcard hfresh L X hrej
  exact almssRegularSupportedVerifierData_exists_sameWitnessChecks_at_goodNodes
    enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo hnodesTwo
    nodesFirst hnodesFirst alpha nodesRestrict hnodesRestrict (fun _ => rfl) hmoments
    scalar hcard hfresh hfield L X hrej

end

end
end PCP.GoldreichSudan
