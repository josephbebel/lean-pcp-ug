import PCP.GoldreichSudan.Lemma56.SameWitness.InputTuple

universe u v

namespace PCP.GoldreichSudan
section

noncomputable section

/-!
# Lemma 5.6: properties of the regular verifier

This file collects, for the regular verifier `almssRegularSupportedVerifierData` of Lemma 5.6 of
Goldreich–Sudan (built on the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) verifier), the facts the
composition with an inner verifier needs: its input and proof lengths, the distance of its
encoding, perfect completeness, and the decoding of a low-rejection oracle to one satisfying
message together with the low-degree polynomial that the checked oracle tables agree with.
The verifier is named explicitly in the statement rather than hidden under an existential, so its
randomness, query map, encoding and condition matrix stay available by definition.
-/

/-- A solution of the width-three system `AlmssWidthThreeSat` built from `L` satisfies `L`. -/
theorem AlmssWidthThreeSat.sat {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hq : 0 < q) (L : LinearConditions F q)
    (x : Fin q → F) (y : Fin q → Fin q → F)
    (h : AlmssWidthThreeSat hq L x y) : L.Sat x := by
  cases q with
  | zero => omega
  | succ n =>
      exact (almssWidthThreeSat_iff_aux_eq_and_sat L x y).mp h |>.2

set_option maxHeartbeats 4000000 in
/-- Properties of the regular ALMSS verifier, assuming `m' ≤ h`, `p + 1 ≤ h` and
`|K| ≥ 10⁵ (d + 1)³`. There are restriction nodes `alpha` such that, for every injective `scalar`
and the stated batch-size bounds, the verifier `V` has input length `|K^m|` and proof length the
number of supported proof addresses; encodings of distinct messages differ in at least half of the
positions; `V` accepts every canonical proof of a satisfying message; and whenever
`V.rejProb L X ≤ 10⁻⁶` there are a message `x`, auxiliary values `y` and a polynomial `P` of total
degree `< d` such that `x` satisfies `L`, the decoded point oracle of `X` is within relative
distance `1/50000` of `P`, `(flatten x, y)` solves the width-three system, and `P` is the honest
merged polynomial of `(flatten x, y)`. -/
theorem exists_almssRegularConcreteData_sameWitness_of_lowRejection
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
        (hfresh : Fintype.card (AlmssBatchNode.{u} p h m) < Fintype.card K),
        let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux
          hzero hone hq b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict
          scalar hcard hfresh
        V.n = Fintype.card (Fin m → K) ∧
        V.N = Fintype.card
          (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
            scalar) ∧
        (∀ x y : Fin ell → ZMod 2, x ≠ y →
          (1 / 2 : ℝ) * (V.n : ℝ) ≤
            (PCP.RobustLTC.hammingDistance (V.E x) (V.E y) : ℝ)) ∧
        (∀ (L : LinearConditions (ZMod 2) (p * ell))
            (x : Fin p → Sym (ZMod 2) ell), L.Sat (flatten x) →
          ∀ R : V.Rand, V.accepts L R (V.canonical L x)) ∧
        ∀ (L : LinearConditions (ZMod 2) (p * ell))
          (X : OracleIdx p V.n V.N → Sym (ZMod 2) (ellPP h m * k)),
          V.rejProb L X ≤ 1 / 1000000 →
          ∃ (x : Fin p → Sym (ZMod 2) ell)
              (y : Fin (p * ell) → Fin (p * ell) → ZMod 2)
              (P : MvPolynomial (Fin (mPrime m + 1)) K),
            L.Sat (flatten x) ∧
            P.totalDegree < dParam h m ∧
            PCP.ALMSS.dist (almssDecodedPointOracle hh b
              (almssSupportedOracleLift levelTag blockTag enum nodesTwo nodesFirst nodesRestrict
                scalar X))
              (fun z => MvPolynomial.eval z P) ≤ 1 / 50000 ∧
            AlmssWidthThreeSat hq L (flatten x) y ∧
            P = almssHonestMergedPolynomial H enum blockTag Eorig Eaux hzero hone hq L
              (flatten x) y levelTag := by
  classical
  obtain ⟨alpha, hsame⟩ :=
    exists_almssRegularRestrictNodes_sameWitnessChecks_of_lowRejection
      enum levelTag blockTag Eorig Eaux hzero hone hq b hh hm hp nodesTwo hnodesTwo
      nodesFirst hnodesFirst hfield
  refine ⟨alpha, ?_⟩
  dsimp only
  let hEq : h - 1 + 2 = h + 1 := by omega
  let nodesRestrict : Fin (h + 1) → K :=
    fun j => alpha (Fin.cast hEq.symm j)
  let hnodesRestrict : Function.Injective nodesRestrict :=
    alpha.injective.comp (Fin.cast_injective hEq.symm)
  intro scalar hcard hfresh
  let V := almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
    nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro x y hxy
    have hencoding : 2 * (m * (h - 1)) ≤ Fintype.card K := by
      have hsmall : 2 * (m * (h - 1)) ≤ dParam h m := by
        calc
          2 * (m * (h - 1)) ≤ 2 * (m * h) := by
            gcongr
            omega
          _ ≤ 2 * ((4 * m + 8) * h) := by
            gcongr
            omega
          _ = dParam h m := by
            simp [dParam, mPrime]
            ring
      have hcube : dParam h m ≤ (dParam h m + 1) ^ 3 := by
        calc
          dParam h m ≤ dParam h m + 1 := by omega
          _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
      calc
        2 * (m * (h - 1)) ≤ dParam h m := hsmall
        _ ≤ (dParam h m + 1) ^ 3 := hcube
        _ ≤ 100000 * (dParam h m + 1) ^ 3 :=
          Nat.le_mul_of_pos_left _ (by norm_num)
        _ ≤ Fintype.card K := hfield
    change (1 / 2 : ℝ) * (Fintype.card (Fin m → K) : ℝ) ≤
      (PCP.RobustLTC.hammingDistance
        ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E x)
        ((almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).E y) : ℝ)
    exact almssRegularSupportedVerifierData_E_dist enum levelTag blockTag Eorig Eaux hzero hone hq
      b hh nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh
      hencoding x y hxy
  · intro L x hsat R
    simpa [V] using
      almssRegularSupportedVerifierData_completeness enum levelTag blockTag Eorig Eaux hzero hone
        hq b hh nodesTwo hnodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard
        hfresh L x hsat R
  · intro L X hrej
    have hrej' :
        (almssRegularSupportedVerifierData enum levelTag blockTag Eorig Eaux hzero hone hq b hh
          nodesTwo nodesFirst hnodesFirst nodesRestrict hnodesRestrict scalar hcard hfresh).rejProb
            L X ≤ 1 / 1000000 := by
      simpa [V] using hrej
    obtain ⟨P, hP, hdist, hchecks⟩ :=
      hsame scalar hcard hfresh L X hrej'
    have hfieldSmall : dParam h m < Fintype.card K := by
      have hdpow : dParam h m ≤ (dParam h m + 1) ^ 3 := by
        calc
          dParam h m ≤ dParam h m + 1 := by omega
          _ ≤ (dParam h m + 1) ^ 3 := Nat.le_pow (by norm_num)
      omega
    obtain ⟨xFlat, y, hwidth, hPhonest⟩ :=
      almssPolynomialOracles_eq_honestMergedPolynomial_of_checks enum levelTag blockTag
        Eorig Eaux hzero hone hq L P hP hh hfieldSmall hchecks
    let x : Fin p → Sym (ZMod 2) ell :=
      fun i j => xFlat (finProdFinEquiv (i, j))
    have hflatten : flatten x = xFlat := by
      funext q
      exact congrArg xFlat (finProdFinEquiv.apply_symm_apply q)
    have hsatFlat : L.Sat xFlat := hwidth.sat
    refine ⟨x, y, P, ?_, hP, hdist, ?_, ?_⟩
    · simpa [hflatten] using hsatFlat
    · simpa [hflatten] using hwidth
    · simpa [hflatten] using hPhonest

end

end
end PCP.GoldreichSudan
