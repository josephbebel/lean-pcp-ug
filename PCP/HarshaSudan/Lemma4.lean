import PCP.HarshaSudan.FrontierGuardedAnswers

attribute [local irreducible] PCP.HarshaSudan.BinaryPolynomial.frontierRootSearch

namespace PCP.HarshaSudan
section

open MvPolynomial DHK Probability
open scoped BigOperators

noncomputable section

/-! ## Lemma 4 -/

set_option maxHeartbeats 2000000 in
/-- **Lemma 4, at the corrected randomness coefficient**:
`SAT ∈ MIP_{1,μ}[3, (6+ε) log n, poly log n]`.

The paper's own proof instantiates `lemma4_explicit` at
`δ = μ/3`, `ε' = ε/2`, `ϵ = min{δμ/12, ε'/3(9+c₁)}`, `m = ϵ log n / log log n`,
`b = (log n)^{3+1/ϵ}`, `q = (log n)^{9+c₁+1/ϵ}`, `r = 1/ϵ`, and then says "we can easily check
that for sufficiently large `n`, …". That check fails at the coefficient (see E163 in
`PCP/HarshaSudan/ERRATA.md`), because the outer field must be a *proper extension of the
routing field*, whose degree is an integer and therefore at least `2`. The schedule below
realises that extremal case: `outerDegree = 2`, so the three plane-point samples cost
`6·(mm·e) ≈ 6 log₂ n` bits and the remaining `(11 + scale)` field samples are `O_ε(log log n)`,
giving `(6 + ε) log n` in total.

Everything else in the paper's argument survives unchanged: the corrected explicit Lemma 10
reduction, the Claim 12 soundness endpoint, the rounded routing schedule, the fields, the exact
Boolean tape and the bounded answer alphabet.  Only the coefficient moves, `3 ↦ 6`.

See the module docstring's erratum **E1**: the statement formalized here is Lemma 4's
(prover count `3`, soundness `μ`), not the closing line of the paper's own proof, which drops the
prover count and writes `½+μ`. The proof of Theorem 2 needs the statement. -/
theorem lemma4_cube.{u} (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ (r a size : ℕ → ℕ) (N : ℕ) (c k : ℝ), 0 < c ∧
      (∀ n ≥ N, (r n : ℝ) ≤ (6 + ε) * PCP.logInputSize n) ∧
      (∀ n ≥ N, (a n : ℝ) ≤ c * PCP.logInputSize n ^ k) ∧
      Nonempty (AroraSudan.MIPMembershipCube.{u} 3 PCP.SizedThreeSAT
        (fun _ => PCP.sizedThreeSATSatisfiable) μ r a size) := by
  obtain ⟨c₀, c₁, hreduce⟩ := lemma4_explicit_sat
  let P : DeBruijnColorProblem := booleanRuleColorProblem
  let C : ℕ := 40
  let cpsi : ℕ :=
    4 * (Fintype.card booleanRuleColorProblem.C₁ +
      Fintype.card booleanRuleColorProblem.C₂) + 5
  have hC : 0 < C := by decide
  let μ₀ : ℝ := μ / 2
  have hμ₀ : 0 < μ₀ := by positivity
  have hμ₀lt : μ₀ < μ := by dsimp [μ₀]; linarith
  let δ : ℝ := min (μ₀ / 3) (1 / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by norm_num)
  have hδμ₀ : δ ≤ μ₀ / 3 := min_le_left _ _
  have hδone : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let η : ℝ := min (δ * μ₀ / 12) (ε / (6 * ((9 + c₁ : ℕ) : ℝ)))
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by positivity) (by positivity)
  -- The randomness slack is normalized to `ε₁ = min ε 1`, so that a bound at `6 + ε₁` is a
  -- fortiori a bound at `6 + ε` and the block scale can absorb it with fixed constants.
  let ε₁ : ℝ := min ε 1
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁le : ε₁ ≤ ε := min_le_left _ _
  have hε₁one : ε₁ ≤ 1 := min_le_right _ _
  -- `9 + c₁ ≤ scale` pins the outer extension degree to its minimum `2`
  -- (`PCP/HarshaSudan/ERRATA.md` E163), and
  -- `100/ε₁ ≤ scale` makes the routing rounding loss `6·mm ≤ 6L/scale` at most `ε₁L/100`.
  let scale : ℕ := max (max (9 + c₁) (Nat.ceil (100 / ε₁))) (max 2 (Nat.ceil (1 / η)))
  have hscale : 2 ≤ scale := (Nat.le_max_left 2 _).trans (Nat.le_max_right _ _)
  have hηScale : 1 / η ≤ (scale : ℝ) := by
    calc
      1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
      _ ≤ (scale : ℝ) := by
        exact_mod_cast (Nat.le_max_right 2 (Nat.ceil (1 / η))).trans (Nat.le_max_right _ _)
  have hscaleOuter : 9 + c₁ ≤ scale :=
    (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have hscaleSlack : 100 / ε₁ ≤ (scale : ℝ) := by
    calc
      100 / ε₁ ≤ (Nat.ceil (100 / ε₁) : ℝ) := Nat.le_ceil _
      _ ≤ (scale : ℝ) := by
        exact_mod_cast (Nat.le_max_right (9 + c₁) (Nat.ceil (100 / ε₁))).trans
          (Nat.le_max_left _ _)
  let outerTarget : ℕ := scale + 9 + c₁
  let outerDegree : ℕ := (outerTarget + (scale - 1)) / scale
  -- **The corrected coefficient.**  `H ⊆ 𝔽` forces an integer extension degree and Lemma 26
  -- forces it to be proper, so `2` is the least value available; the schedule attains it.
  have houterDegreeTwo : outerDegree = 2 := by
    dsimp only [outerDegree, outerTarget]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have houterDegree : 0 < outerDegree := by
    dsimp [outerDegree]
    apply Nat.div_pos
    · dsimp [outerTarget]
      omega
    · omega
  have houterTarget : outerTarget ≤ scale * outerDegree := by
    have hdiv : scale * ((outerTarget + (scale - 1)) / scale) +
        (outerTarget + (scale - 1)) % scale = outerTarget + (scale - 1) :=
      Nat.div_add_mod _ _
    have hmod : (outerTarget + (scale - 1)) % scale < scale := Nat.mod_lt _ (by omega)
    dsimp [outerDegree]
    omega
  have houterPadding : scale * outerDegree < outerTarget + scale := by
    have hdiv : scale * ((outerTarget + (scale - 1)) / scale) +
        (outerTarget + (scale - 1)) % scale = outerTarget + (scale - 1) :=
      Nat.div_add_mod _ _
    dsimp [outerDegree]
    omega
  obtain ⟨Nroute, hroute⟩ := exists_eventual_routeBlockSchedule C scale hC hscale
  let colorCount : ℕ := Fintype.card P.C₁ + Fintype.card P.C₂
  let colorBits : ℕ := Nat.clog 2 colorCount
  let routeSupportBound : ℕ :=
    (cpsi + 1) ^ 7 * (7 * (2 * cpsi + 2) + 4) + 1
  let routeCircuitCoeff : ℕ :=
    routeSupportBound + 4 * 2 ^ (scale + 1) +
      5 * ((scale + 1) * outerDegree) + 16
  let claimMeanCoefficient : ℕ := Nat.ceil (16 / δ ^ 2)
  let claimFieldCoefficient : ℕ := Nat.ceil ((c₀ : ℝ) * (2 / δ) ^ c₁)
  let claimConcentrationLogCoefficient : ℕ :=
    Nat.ceil (16 * Real.exp 2 / δ ^ 2)
  let claimConcentrationBoxCoefficient : ℕ := Nat.ceil (8 / δ)
  let claimBaseCoefficient : ℕ := max claimMeanCoefficient claimFieldCoefficient
  let claimConcentrationCoefficient : ℕ :=
    max claimConcentrationLogCoefficient claimConcentrationBoxCoefficient
  let claimVerifierCoefficient : ℕ :=
    max claimBaseCoefficient claimConcentrationCoefficient
  let claimEndpointCoefficient : ℕ := Nat.ceil (24 / (δ * μ₀))
  let claimOffGridCoefficient : ℕ := Nat.ceil (4 / μ)
  let claimFullSamplerCoefficient : ℕ :=
    max claimEndpointCoefficient claimOffGridCoefficient
  let claimCoefficient : ℕ := max claimVerifierCoefficient claimFullSamplerCoefficient
  let baseParameterFloor : ℕ := max scale (max cpsi (max 12 (max
    (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2)
    (2 * routeCircuitCoeff + 1))))
  let parameterFloor : ℕ := max baseParameterFloor claimCoefficient
  let Nfield : ℕ :=
    max Nroute (max (2 ^ (2 ^ colorBits)) (2 ^ parameterFloor))
  let selectedLower (e : ℕ) : List Bool :=
    stripMonicBit ((primitiveModulusSearch e).getD [])
  have selectedLower_spec (e : ℕ) (he : 0 < e) :
      (selectedLower e).length = e ∧
      (BinaryPolynomial.modulus (selectedLower e)).Monic ∧
      Irreducible (BinaryPolynomial.modulus (selectedLower e)) ∧
      (BinaryPolynomial.modulus (selectedLower e)).natDegree = e ∧
      Nat.card (AdjoinRoot (BinaryPolynomial.modulus (selectedLower e))) = 2 ^ e ∧
      BinaryPolynomial.modulus (selectedLower e) =
        BinaryPolynomial.decode ((primitiveModulusSearch e).getD []) := by
    obtain ⟨bits, hsearch, hmonic, hirr, hdegree, hcard, _⟩ :=
      primitiveModulusSearch_spec e he
    have hword : selectedLower e = List.ofFn bits := by
      simp [selectedLower, hsearch, stripMonicBit_primitiveModulusWord]
    rw [hword, modulus_ofFn_eq_candidate]
    refine ⟨by simp, hmonic, hirr, hdegree, hcard, ?_⟩
    simp [hsearch, primitiveModulusWord_decode]
  have hrouteField : ∀ n : ℕ, Nfield ≤ n →
      ∃ (mm e : ℕ),
        let p := BinaryPolynomial.modulus (selectedLower e)
        mm = Nat.clog 2 (C * n) /
          (scale * Nat.clog 2 (Nat.clog 2 (C * n))) ∧
        e = (Nat.clog 2 (C * n) + (mm - 1)) / mm ∧
        2 ≤ n ∧ 16 ≤ Nat.clog 2 (C * n) ∧
        parameterFloor ≤ Nat.clog 2 (C * n) ∧ 0 < mm ∧ 0 < e ∧
        Nat.clog 2 (C * n) ≤ mm * e ∧
        C * n ≤ 2 ^ (mm * e) ∧ mm * e < Nat.clog 2 (C * n) + mm ∧
        scale * Nat.clog 2 (Nat.clog 2 (C * n)) ≤ e ∧
        e ≤ scale * Nat.clog 2 (Nat.clog 2 (C * n)) + 1 ∧
        2 ^ e ≤ 2 ^ (scale + 1) * Nat.clog 2 (C * n) ^ scale ∧
        (∀ psiDeg : ℕ, psiDeg ≤ cpsi →
          (psiDeg + 1) * (mm + 2) * 2 ^ e + (mm + 3) ≤
            Nat.clog 2 (C * n) ^ (scale + 3)) ∧
        gapPCSQueryCount (mm + 2) (2 ^ e) ≤
          Nat.clog 2 (C * n) ^ (scale + 3) ∧
        (∀ (K : Type) [CommSemiring K] (psiHat : MvPolynomial (Fin 7) K)
          (psiDeg : ℕ), psiHat.totalDegree ≤ psiDeg → psiDeg ≤ cpsi →
          gapPCSCircuitSizeBound (mm + 2) (2 ^ e) (2 ^ (e * outerDegree))
            (psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1) ≤
              Nat.clog 2 (C * n) ^ (scale + 3)) ∧
        gapPCSCircuitSizeBound (mm + 2) (2 ^ e) (2 ^ (e * outerDegree))
          routeSupportBound ≤ Nat.clog 2 (C * n) ^ (scale + 3) ∧
        Nat.clog 2 (C * n) ^ outerTarget ≤ 2 ^ (e * outerDegree) ∧
        (∀ psiDeg : ℕ, psiDeg ≤ cpsi →
          (psiDeg + 1) * (mm + 2) * 2 ^ e < 2 ^ (e * outerDegree)) ∧
        (∀ psiDeg : ℕ, psiDeg ≤ cpsi →
          let D := (psiDeg + 1) * (mm + 2) * 2 ^ e + (mm + 3)
          ((max (psiDeg * D) (D + 2 ^ e) : ℕ) : ℝ) /
              (2 ^ (e * outerDegree) : ℕ) ≤ η) ∧
        p.Monic ∧ Irreducible p ∧ p.natDegree = e ∧
        p.natDegree = (mm * e) / mm ∧
        Nat.card (AdjoinRoot p) = 2 ^ e ∧
        colorCount ≤ Nat.card (AdjoinRoot p) ∧
        orderOf (AdjoinRoot.root p) = 2 ^ e - 1 ∧
        5 * (mm * e) < orderOf (AdjoinRoot.root p) ∧
        p = BinaryPolynomial.decode ((primitiveModulusSearch e).getD []) := by
    intro n hn
    have hnroute : Nroute ≤ n := (Nat.le_max_left _ _).trans hn
    obtain ⟨mm, e, hmmDef, hn2, hL16, hmm, he, hLroute, hcapacity,
      hroutePad, heLog, heUpper, hprimitive⟩ := hroute n hnroute
    have heDef : e = (Nat.clog 2 (C * n) + (mm - 1)) / mm := by
      symm
      apply (Nat.div_eq_iff hmm).2
      constructor
      · rw [Nat.mul_comm e mm]
        omega
      · rw [Nat.mul_comm e mm]
        omega
    have hfieldThreshold : max (2 ^ (2 ^ colorBits)) (2 ^ parameterFloor) ≤ n :=
      (Nat.le_max_right _ _).trans hn
    have hparameterPow : 2 ^ parameterFloor ≤ C * n := by
      have hNparameter : 2 ^ parameterFloor ≤ n :=
        (Nat.le_max_right _ _).trans hfieldThreshold
      have hnCn : n ≤ C * n := Nat.le_mul_of_pos_left n hC
      exact hNparameter.trans hnCn
    have hparameter : parameterFloor ≤ Nat.clog 2 (C * n) := by
      calc
        parameterFloor = Nat.clog 2 (2 ^ parameterFloor) :=
          (Nat.clog_pow 2 parameterFloor (by norm_num)).symm
        _ ≤ Nat.clog 2 (C * n) := Nat.clog_mono_right 2 hparameterPow
    have hbaseParameter : baseParameterFloor ≤ Nat.clog 2 (C * n) :=
      (Nat.le_max_left _ _).trans hparameter
    have hclaimCoefficient : claimCoefficient ≤ Nat.clog 2 (C * n) :=
      (Nat.le_max_right _ _).trans hparameter
    obtain ⟨bits, hsearch, hcandidateMonic, hcandidateIrr,
      hcandidateDegree, hcandidateCard, hcandidateOrder⟩ :=
      primitiveModulusSearch_spec e he
    let p : Polynomial (ZMod 2) := BinaryPolynomial.modulus (selectedLower e)
    have hpsearch : p = BinaryPolynomial.decode
        ((primitiveModulusSearch e).getD []) :=
      (selectedLower_spec e he).2.2.2.2.2
    have hpdecode : p = primitiveModulusCandidate e bits := by
      simp [hpsearch, hsearch, primitiveModulusWord_decode]
    have hpmonic : p.Monic := by rw [hpdecode]; exact hcandidateMonic
    have hpirr : Irreducible p := by rw [hpdecode]; exact hcandidateIrr
    have hpdeg : p.natDegree = e := by rw [hpdecode]; exact hcandidateDegree
    have hpcard : Nat.card (AdjoinRoot p) = 2 ^ e := by
      rw [hpdecode]
      exact hcandidateCard
    have horder : orderOf (AdjoinRoot.root p) = 2 ^ e - 1 := by
      rw [hpdecode]
      exact hcandidateOrder
    have hinnerPower : 2 ^ e ≤
        2 ^ (scale + 1) * Nat.clog 2 (C * n) ^ scale :=
      innerFieldCard_le_of_blockExponent (Nat.clog 2 (C * n)) scale e
        (by omega) heUpper
    have hmmL : mm ≤ Nat.clog 2 (C * n) := by
      rw [hmmDef]
      exact Nat.div_le_self _ _
    have hscaleL : scale ≤ Nat.clog 2 (C * n) := by
      exact (Nat.le_max_left _ _).trans hbaseParameter
    have hcpsiL : cpsi ≤ Nat.clog 2 (C * n) := by
      exact ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans hbaseParameter
    have hlargeBundle :
        max 12 (2 * (cpsi + 1) * 2 ^ (scale + 1) + 2) ≤
          Nat.clog 2 (C * n) := by
      apply (max_le_iff.mpr ⟨?_, ?_⟩).trans hbaseParameter
      · exact ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)
      · exact (((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)).trans (Nat.le_max_right _ _)
    have hlargeCircuit : max 12 (2 * routeCircuitCoeff + 1) ≤
        Nat.clog 2 (C * n) := by
      apply (max_le_iff.mpr ⟨?_, ?_⟩).trans hbaseParameter
      · exact ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)
      · exact (((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)).trans
          (Nat.le_max_right _ _)).trans (Nat.le_max_right _ _)
    have hbundle : ∀ psiDeg : ℕ, psiDeg ≤ cpsi →
        (psiDeg + 1) * (mm + 2) * 2 ^ e + (mm + 3) ≤
          Nat.clog 2 (C * n) ^ (scale + 3) := by
      intro psiDeg hpsiDeg
      exact routeBundleDegree_le_budget (Nat.clog 2 (C * n)) scale cpsi psiDeg mm
        (2 ^ e) hlargeBundle hpsiDeg hmmL hinnerPower
    have hquery : gapPCSQueryCount (mm + 2) (2 ^ e) ≤
        Nat.clog 2 (C * n) ^ (scale + 3) :=
      routeQueryCount_le_budget (Nat.clog 2 (C * n)) scale cpsi mm (2 ^ e)
        hlargeBundle hmmL hinnerPower
    have hclogSelf : Nat.clog 2 (Nat.clog 2 (C * n)) ≤ Nat.clog 2 (C * n) := by
      apply Nat.clog_le_of_le_pow
      induction Nat.clog 2 (C * n) with
      | zero => simp
      | succ L ih =>
          rw [pow_succ]
          have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
          omega
    have houterBitDegree : e * outerDegree ≤
        (scale + 1) * outerDegree * Nat.clog 2 (C * n) := by
      have heLinear : e ≤ (scale + 1) * Nat.clog 2 (C * n) := by
        calc
          e ≤ scale * Nat.clog 2 (Nat.clog 2 (C * n)) + 1 := heUpper
          _ ≤ scale * Nat.clog 2 (C * n) + Nat.clog 2 (C * n) := by
            gcongr
            omega
          _ = (scale + 1) * Nat.clog 2 (C * n) := by ring
      calc
        e * outerDegree ≤
            ((scale + 1) * Nat.clog 2 (C * n)) * outerDegree :=
          Nat.mul_le_mul_right outerDegree heLinear
        _ = (scale + 1) * outerDegree * Nat.clog 2 (C * n) := by ring
    have hcircuit :
        ∀ (K : Type) [CommSemiring K] (psiHat : MvPolynomial (Fin 7) K)
          (psiDeg : ℕ), psiHat.totalDegree ≤ psiDeg → psiDeg ≤ cpsi →
          gapPCSCircuitSizeBound (mm + 2) (2 ^ e) (2 ^ (e * outerDegree))
            (psiHat.support.card * (7 * (2 * psiDeg + 2) + 4) + 1) ≤
              Nat.clog 2 (C * n) ^ (scale + 3) := by
      intro K _ psiHat psiDeg hpsiDegree hpsi
      apply routeCircuitSize_le_budget (Nat.clog 2 (C * n)) scale cpsi psiDeg mm
        (2 ^ e) (e * outerDegree) outerDegree psiHat hscale
      · simpa [routeCircuitCoeff, routeSupportBound] using hlargeCircuit
      · exact hpsiDegree
      · exact hpsi
      · exact hmmL
      · exact hinnerPower
      · exact houterBitDegree
    have hcircuitLiteral :
        gapPCSCircuitSizeBound (mm + 2) (2 ^ e) (2 ^ (e * outerDegree))
          routeSupportBound ≤ Nat.clog 2 (C * n) ^ (scale + 3) := by
      apply routeLiteralCircuitSize_le_budget (Nat.clog 2 (C * n)) scale cpsi
        mm (2 ^ e) (e * outerDegree) outerDegree hscale
      · simpa [routeCircuitCoeff, routeSupportBound] using hlargeCircuit
      · exact hmmL
      · exact hinnerPower
      · exact houterBitDegree
    have houterPower : Nat.clog 2 (C * n) ^ outerTarget ≤
        2 ^ (e * outerDegree) :=
      routeOuterFieldPowerBound (Nat.clog 2 (C * n)) scale outerTarget e outerDegree
        heLog houterTarget
    have hfieldGap : ∀ psiDeg : ℕ, psiDeg ≤ cpsi →
        (psiDeg + 1) * (mm + 2) * 2 ^ e < 2 ^ (e * outerDegree) := by
      intro psiDeg hpsiDeg
      exact routeFieldGap_of_bundleBound (Nat.clog 2 (C * n)) scale psiDeg mm
        (2 ^ e) (2 ^ (e * outerDegree)) c₁ (by omega) (hbundle psiDeg hpsiDeg)
        (by simpa [outerTarget] using houterPower)
    have huniform : ∀ psiDeg : ℕ, psiDeg ≤ cpsi →
        let D := (psiDeg + 1) * (mm + 2) * 2 ^ e + (mm + 3)
        ((max (psiDeg * D) (D + 2 ^ e) : ℕ) : ℝ) /
            (2 ^ (e * outerDegree) : ℕ) ≤ η := by
      intro psiDeg hpsiDeg
      let D := (psiDeg + 1) * (mm + 2) * 2 ^ e + (mm + 3)
      have hD : D ≤ Nat.clog 2 (C * n) ^ (scale + 3) := by
        exact hbundle psiDeg hpsiDeg
      have hinnerD : 2 ^ e ≤ D := by
        have hfactorPos : 0 < (psiDeg + 1) * (mm + 2) :=
          Nat.mul_pos (by omega) (by omega)
        have hfactor : 1 ≤ (psiDeg + 1) * (mm + 2) := by omega
        have hmain : 2 ^ e ≤ (psiDeg + 1) * (mm + 2) * 2 ^ e := by
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2 ^ e) hfactor
        dsimp [D]
        omega
      exact routeUniformThreshold_ratio_le (Nat.clog 2 (C * n)) scale cpsi psiDeg D
        (2 ^ e) (2 ^ (e * outerDegree)) c₁ η hη hηScale (by omega) hscaleL
        hpsiDeg hcpsiL hD hinnerD (by simpa [outerTarget] using houterPower)
    have hpdegDiv : p.natDegree = (mm * e) / mm := by
      calc
        p.natDegree = e := hpdeg
        _ = (mm * e) / mm := (Nat.mul_div_cancel_left e hmm).symm
    have hrootOrder : 5 * (mm * e) < orderOf (AdjoinRoot.root p) := by
      calc
        5 * (mm * e) < 2 ^ e - 1 := hprimitive
        _ = orderOf (AdjoinRoot.root p) := horder.symm
    have hthreshold : 2 ^ (2 ^ colorBits) ≤ C * n := by
      have hNcolor : 2 ^ (2 ^ colorBits) ≤ n :=
        (Nat.le_max_left _ _).trans hfieldThreshold
      have hnCn : n ≤ C * n := Nat.le_mul_of_pos_left n hC
      exact hNcolor.trans hnCn
    have hcolorPowL : 2 ^ colorBits ≤ Nat.clog 2 (C * n) := by
      calc
        2 ^ colorBits = Nat.clog 2 (2 ^ (2 ^ colorBits)) :=
          (Nat.clog_pow 2 (2 ^ colorBits) (by norm_num)).symm
        _ ≤ Nat.clog 2 (C * n) := Nat.clog_mono_right 2 hthreshold
    have hcolorBitsLog : colorBits ≤ Nat.clog 2 (Nat.clog 2 (C * n)) := by
      calc
        colorBits = Nat.clog 2 (2 ^ colorBits) :=
          (Nat.clog_pow 2 colorBits (by norm_num)).symm
        _ ≤ Nat.clog 2 (Nat.clog 2 (C * n)) :=
          Nat.clog_mono_right 2 hcolorPowL
    have hcolorBitsE : colorBits ≤ e := by
      calc
        colorBits ≤ Nat.clog 2 (Nat.clog 2 (C * n)) := hcolorBitsLog
        _ = 1 * Nat.clog 2 (Nat.clog 2 (C * n)) := by simp
        _ ≤ scale * Nat.clog 2 (Nat.clog 2 (C * n)) :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ e := heLog
    have hcolorCount : colorCount ≤ 2 ^ colorBits := by
      exact Nat.le_pow_clog (by norm_num) _
    have hcolorCard : colorCount ≤ Nat.card (AdjoinRoot p) := by
      rw [hpcard]
      exact hcolorCount.trans (Nat.pow_le_pow_right (by norm_num) hcolorBitsE)
    let : Fact (Irreducible p) := ⟨hpirr⟩
    have hp0 : p ≠ 0 := hpmonic.ne_zero
    let : Fintype (AdjoinRoot p) :=
      Module.fintypeOfFintype (AdjoinRoot.powerBasis hp0).basis
    exact ⟨mm, e, hmmDef, heDef, hn2, hL16, hparameter, hmm, he, hLroute, hcapacity,
      hroutePad, heLog, heUpper, hinnerPower, hbundle, hquery, hcircuit,
      hcircuitLiteral, houterPower,
      hfieldGap, huniform,
      hpmonic, hpirr, hpdeg, hpdegDiv, hpcard, hcolorCard,
      horder, hrootOrder, hpsearch⟩
  let LargeInput := {n : ℕ // Nfield ≤ n}
  choose routeMM routeE routeMMDef routeEDef routeN2 routeL16 routeParameter
    routeMMPos routeEPos routeLog routeCapacity routePad routeELog routeEUpper
    routeInnerPower routeBundle routeQuery routeCircuit routeCircuitLiteral
    routeOuterPower routeFieldGap
    routeUniform routePMonic routePIrreducible routePDegree routePDegreeDiv routeInnerCard
    routeColorCard routeRootOrder routeRootMargin routePFromSearch using
      fun x : LargeInput => hrouteField x.1 x.2
  let routeP (x : LargeInput) : Polynomial (ZMod 2) :=
    BinaryPolynomial.modulus (selectedLower (routeE x))
  have routeClaimCoefficient (x : LargeInput) :
      16 / δ ^ 2 ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      16 / δ ^ 2 ≤ (claimMeanCoefficient : ℝ) := by
        dsimp [claimMeanCoefficient]
        exact Nat.le_ceil (16 / δ ^ 2)
      _ ≤ (claimBaseCoefficient : ℝ) := by
        dsimp [claimBaseCoefficient]
        exact_mod_cast Nat.le_max_left
          claimMeanCoefficient claimFieldCoefficient
      _ ≤ (claimVerifierCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimBaseCoefficient claimConcentrationCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  have routeClaimFieldCoefficient (x : LargeInput) :
      (c₀ : ℝ) * (2 / δ) ^ c₁ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      (c₀ : ℝ) * (2 / δ) ^ c₁ ≤ (claimFieldCoefficient : ℝ) := by
        exact Nat.le_ceil ((c₀ : ℝ) * (2 / δ) ^ c₁)
      _ ≤ (claimBaseCoefficient : ℝ) := by
        dsimp [claimBaseCoefficient]
        exact_mod_cast Nat.le_max_right
          claimMeanCoefficient claimFieldCoefficient
      _ ≤ (claimVerifierCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimBaseCoefficient claimConcentrationCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  have routeClaimConcentrationLogCoefficient (x : LargeInput) :
      16 * Real.exp 2 / δ ^ 2 ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      16 * Real.exp 2 / δ ^ 2 ≤ (claimConcentrationLogCoefficient : ℝ) := by
        dsimp [claimConcentrationLogCoefficient]
        exact Nat.le_ceil (16 * Real.exp 2 / δ ^ 2)
      _ ≤ (claimConcentrationCoefficient : ℝ) := by
        dsimp [claimConcentrationCoefficient]
        exact_mod_cast Nat.le_max_left claimConcentrationLogCoefficient
          claimConcentrationBoxCoefficient
      _ ≤ (claimVerifierCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_right claimBaseCoefficient claimConcentrationCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  have routeClaimConcentrationBoxCoefficient (x : LargeInput) :
      8 / δ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      8 / δ ≤ (claimConcentrationBoxCoefficient : ℝ) := by
        dsimp [claimConcentrationBoxCoefficient]
        exact Nat.le_ceil (8 / δ)
      _ ≤ (claimConcentrationCoefficient : ℝ) := by
        dsimp [claimConcentrationCoefficient]
        exact_mod_cast Nat.le_max_right claimConcentrationLogCoefficient
          claimConcentrationBoxCoefficient
      _ ≤ (claimVerifierCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_right claimBaseCoefficient claimConcentrationCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_left claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  have routeClaimEndpointCoefficient (x : LargeInput) :
      24 / (δ * μ₀) ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      24 / (δ * μ₀) ≤ (claimEndpointCoefficient : ℝ) := by
        dsimp [claimEndpointCoefficient]
        exact Nat.le_ceil (24 / (δ * μ₀))
      _ ≤ (claimFullSamplerCoefficient : ℝ) := by
        dsimp [claimFullSamplerCoefficient]
        exact_mod_cast Nat.le_max_left claimEndpointCoefficient claimOffGridCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_right claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  have routeClaimOffGridCoefficient (x : LargeInput) :
      4 / μ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
    calc
      4 / μ ≤ (claimOffGridCoefficient : ℝ) := by
        dsimp [claimOffGridCoefficient]
        exact Nat.le_ceil (4 / μ)
      _ ≤ (claimFullSamplerCoefficient : ℝ) := by
        dsimp [claimFullSamplerCoefficient]
        exact_mod_cast Nat.le_max_right claimEndpointCoefficient claimOffGridCoefficient
      _ ≤ (claimCoefficient : ℝ) := by
        exact_mod_cast Nat.le_max_right claimVerifierCoefficient claimFullSamplerCoefficient
      _ ≤ (Nat.clog 2 (C * x.1) : ℝ) := by
        exact_mod_cast (Nat.le_max_right baseParameterFloor claimCoefficient).trans
          (routeParameter x)
  let routeMMNeZero (x : LargeInput) : NeZero (routeMM x) := ⟨(routeMMPos x).ne'⟩
  let routeDimensionNeZero (x : LargeInput) : NeZero (routeMM x * routeE x) :=
    ⟨(Nat.mul_pos (routeMMPos x) (routeEPos x)).ne'⟩
  let routeIrreducibleFact (x : LargeInput) : Fact (Irreducible (routeP x)) :=
    ⟨routePIrreducible x⟩
  let routeInnerFintype (x : LargeInput) : Fintype (AdjoinRoot (routeP x)) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (routePMonic x).ne_zero).basis
  let routeTag (x : LargeInput) : Fin 4 → AdjoinRoot (routeP x) :=
    fun i => (AdjoinRoot.root (routeP x)) ^ (i.val + 1)
  have routeTagInjective (x : LargeInput) : Function.Injective (routeTag x) := by
    intro i j hij
    have hfour : 4 < orderOf (AdjoinRoot.root (routeP x)) := by
      have hpositive := Nat.mul_pos (routeMMPos x) (routeEPos x)
      have hmargin := routeRootMargin x
      change 5 * (routeMM x * routeE x) <
        orderOf (AdjoinRoot.root (routeP x)) at hmargin
      omega
    have hi : i.val + 1 < orderOf (AdjoinRoot.root (routeP x)) := by omega
    have hj : j.val + 1 < orderOf (AdjoinRoot.root (routeP x)) := by omega
    have hp := pow_injOn_Iio_orderOf hi hj hij
    exact Fin.ext (by omega)
  have routeTag_ne_zero (x : LargeInput) (i : Fin 4) : routeTag x i ≠ 0 := by
    have hpositive : 0 < orderOf (AdjoinRoot.root (routeP x)) := by
      have hmargin := routeRootMargin x
      change 5 * (routeMM x * routeE x) <
        orderOf (AdjoinRoot.root (routeP x)) at hmargin
      omega
    have hroot : AdjoinRoot.root (routeP x) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero] at hpositive
      omega
    exact pow_ne_zero _ hroot
  let routeInnerCharP (x : LargeInput) : CharP (AdjoinRoot (routeP x)) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := routeP x)) 2
  let : NeZero outerDegree := ⟨houterDegree.ne'⟩
  let routeInnerLower (x : LargeInput) := selectedLower (routeE x)
  let routeOuterLower (x : LargeInput) := selectedLower (routeE x * outerDegree)
  let RouteOuter (x : LargeInput) :=
    AdjoinRoot (BinaryPolynomial.modulus (routeOuterLower x))
  let routeOuterFact (x : LargeInput) :
      Fact (Irreducible (BinaryPolynomial.modulus (routeOuterLower x))) :=
    ⟨(selectedLower_spec (routeE x * outerDegree)
      (Nat.mul_pos (routeEPos x) houterDegree)).2.2.1⟩
  let routeOuterFintype (x : LargeInput) : Fintype (RouteOuter x) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis
        (BinaryPolynomial.modulus_monic (routeOuterLower x)).ne_zero).basis
  let routeOuterDecidableEq (x : LargeInput) : DecidableEq (RouteOuter x) :=
    Classical.decEq (RouteOuter x)
  let routeFieldBits (x : LargeInput) : ℕ := routeE x * outerDegree
  let routeFieldWordEquiv (x : LargeInput) :
      (Fin (routeFieldBits x) → Bool) ≃ RouteOuter x :=
    BinaryPolynomial.quotientCoeffEquiv
      (BinaryPolynomial.modulus (routeOuterLower x)) (routeFieldBits x)
      (BinaryPolynomial.modulus_monic (routeOuterLower x))
      (by
        dsimp only [routeFieldBits]
        exact (selectedLower_spec (routeE x * outerDegree)
          (Nat.mul_pos (routeEPos x) houterDegree)).2.2.2.1)
  let routeRootCap (x : LargeInput) :=
    List.replicate (2 ^ (routeE x * outerDegree)) false
  let routeRootWord (x : LargeInput) :=
    BinaryPolynomial.frontierRootSearch
      (routeOuterLower x) (routeInnerLower x) (routeRootCap x).length
  have routeInnerModulus (x : LargeInput) :
      BinaryPolynomial.modulus (routeInnerLower x) = routeP x := by
    exact (selectedLower_spec (routeE x) (routeEPos x)).2.2.2.2.2.trans
      (routePFromSearch x).symm
  have routeRootActual (x : LargeInput) :
      Polynomial.aeval
        (AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode (routeRootWord x)))
        (routeP x) = 0 := by
    obtain ⟨hilength, _, hiirreducible, _, _, _⟩ :=
      selectedLower_spec (routeE x) (routeEPos x)
    obtain ⟨holength, _, hoirreducible, _, _, _⟩ :=
      selectedLower_spec (routeE x * outerDegree)
        (Nat.mul_pos (routeEPos x) houterDegree)
    have hdiv : (routeInnerLower x).length ∣ (routeOuterLower x).length := by
      rw [hilength, holength]
      exact dvd_mul_right (routeE x) outerDegree
    have hcap : 2 ^ (routeOuterLower x).length ≤ (routeRootCap x).length := by
      rw [holength]
      simp [routeRootCap]
    rw [← routeInnerModulus x]
    exact BinaryPolynomial.frontierRootSearch_isRoot
      (routeOuterLower x) (routeInnerLower x) (routeRootCap x).length
      hiirreducible hoirreducible hdiv hcap
  let routeIota (x : LargeInput) :
      AdjoinRoot (routeP x) →+* RouteOuter x :=
    (AdjoinRoot.liftAlgHom (routeP x)
      (Algebra.ofId (ZMod 2) (RouteOuter x))
      (AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
        (BinaryPolynomial.decode (routeRootWord x)))
      (routeRootActual x)).toRingHom
  let routeFs (x : LargeInput) : Fin (routeMM x + 4) → RouteOuter x :=
    fun i => routeIota x ((AdjoinRoot.root (routeP x)) ^ (i.val + 1))
  have routeFsWord (x : LargeInput) (i : Fin (routeMM x + 4)) :
      AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
        (BinaryPolynomial.decode
          ((BinaryPolynomial.frontierGraphModularMul (routeOuterLower x)
            (routeRootWord x))^[i.val + 1] [true])) = routeFs x i := by
    have hrootImage : routeIota x (AdjoinRoot.root (routeP x)) =
        AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode (routeRootWord x)) := by
      change (AdjoinRoot.liftAlgHom (routeP x)
          (Algebra.ofId (ZMod 2) (RouteOuter x))
          (AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
            (BinaryPolynomial.decode (routeRootWord x)))
          (routeRootActual x)) (AdjoinRoot.root (routeP x)) = _
      exact AdjoinRoot.liftAlgHom_root (routeP x)
        (Algebra.ofId (ZMod 2) (RouteOuter x))
        (AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode (routeRootWord x))) (routeRootActual x)
    rw [BinaryPolynomial.frontierLagrangePower_reflect]
    simp only [routeFs, map_pow, hrootImage]
  have routeFsInjective (x : LargeInput) : Function.Injective (routeFs x) := by
    intro i j hij
    have hwidth : routeMM x + 4 ≤ 5 * (routeMM x * routeE x) := by
      nlinarith [routeMMPos x, routeEPos x]
    have hi : i.val + 1 < orderOf (AdjoinRoot.root (routeP x)) := by
      have hmargin := routeRootMargin x
      change 5 * (routeMM x * routeE x) <
        orderOf (AdjoinRoot.root (routeP x)) at hmargin
      omega
    have hj : j.val + 1 < orderOf (AdjoinRoot.root (routeP x)) := by
      have hmargin := routeRootMargin x
      change 5 * (routeMM x * routeE x) <
        orderOf (AdjoinRoot.root (routeP x)) at hmargin
      omega
    have hp : (AdjoinRoot.root (routeP x)) ^ (i.val + 1) =
        (AdjoinRoot.root (routeP x)) ^ (j.val + 1) :=
      (routeIota x).injective hij
    have h := pow_injOn_Iio_orderOf hi hj hp
    exact Fin.ext (by omega)
  have routeOuterCard (x : LargeInput) :
      Nat.card (RouteOuter x) = 2 ^ (routeE x * outerDegree) := by
    exact (selectedLower_spec (routeE x * outerDegree)
      (Nat.mul_pos (routeEPos x) houterDegree)).2.2.2.2.1
  have routeColorCardFintype (x : LargeInput) :
      Fintype.card P.C₁ + Fintype.card P.C₂ ≤
        Fintype.card (AdjoinRoot (routeP x)) := by
    rw [← Nat.card_eq_fintype_card]
    simpa [colorCount] using routeColorCard x
  have routeColorCapacity (x : LargeInput) : 2049 ≤ 2 ^ routeE x := by
    have hcard := routeColorCardFintype x
    change Fintype.card BooleanRuleTheoremColor +
      Fintype.card BooleanRuleProofColor ≤
        Fintype.card (AdjoinRoot (routeP x)) at hcard
    rw [booleanRuleTheoremColor_card, booleanRuleProofColor_card,
      ← Nat.card_eq_fintype_card, routeInnerCard x] at hcard
    omega
  let routeCA (x : LargeInput) :
      ColorArithmetization booleanRuleColorProblem (AdjoinRoot (routeP x)) := by
    have hspec := selectedLower_spec (routeE x) (routeEPos x)
    letI : Fact (Irreducible (BinaryPolynomial.modulus (routeInnerLower x))) :=
      ⟨hspec.2.2.1⟩
    have hcap : 2049 ≤ 2 ^ (routeInnerLower x).length := by
      rw [hspec.1]
      exact routeColorCapacity x
    have hdegree : (BinaryPolynomial.modulus (routeInnerLower x)).natDegree =
        (routeInnerLower x).length := by
      rw [hspec.1]
      exact hspec.2.2.2.1
    exact colorPsiCanonicalCA (routeInnerLower x) hcap
      (BinaryPolynomial.modulus_monic (routeInnerLower x)) hdegree
  have routeCADegree (x : LargeInput) :
      (routeCA x).deg + 4 ≤ cpsi := by
    change Fintype.card P.C₁ + 3 * Fintype.card P.C₂ + 1 + 4 ≤
      4 * (Fintype.card P.C₁ + Fintype.card P.C₂) + 5
    omega
  have hcolorRoute (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    hreduce x.1 (routeN2 x) phi (routeMM x) (routeE x)
      (routeMMNeZero x) ⟨(routeEPos x).ne'⟩ (routeDimensionNeZero x)
      (routeCapacity x) (routeP x)
      (routePMonic x) (routePIrreducible x) (routePDegree x) (routeRootMargin x)
      (AdjoinRoot (routeP x)) (RingHom.id (AdjoinRoot (routeP x)))
      (routeCA x) (routeTag x) (routeTagInjective x)
  let routeT (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    @frontierThreeSATColorTable x.1 phi (routeMM x * routeE x)
      (routeDimensionNeZero x) (routeCapacity x)
  let routeTH (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    @colorAPPrimeSourceTable booleanRuleColorProblem (routeMM x) (routeE x)
      (routeDimensionNeZero x) none (routeT x phi) (routeP x)
      (AdjoinRoot (routeP x)) inferInstance (inferInstance : DecidableEq (AdjoinRoot (routeP x)))
      (RingHom.id (AdjoinRoot (routeP x))) (routeCA x)
  let RouteInstance (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    colorAPPrimeInstance (routeTH x phi) (routeTag x) (routeCA x)
      ((RingHom.id (AdjoinRoot (routeP x))) (AdjoinRoot.root (routeP x)))
      (5 * (routeMM x * routeE x))
  have routeInnerCardFintype (x : LargeInput) :
      Fintype.card (AdjoinRoot (routeP x)) = 2 ^ routeE x := by
    rw [← Nat.card_eq_fintype_card]
    exact routeInnerCard x
  let routePrimeEnum (x : LargeInput) :
      Fin (gridOf (routeIota x)).card ≃ gridOf (routeIota x) :=
    canonicalPrimeGridEnum (routeIota x) (routeInnerLower x).length
      (BinaryPolynomial.quotientCoeffEquiv (routeP x) (routeInnerLower x).length
        (routePMonic x) (by
          rw [(selectedLower_spec (routeE x) (routeEPos x)).1]
          exact routePDegree x)) (by
            rw [(selectedLower_spec (routeE x) (routeEPos x)).1]
            exact routeInnerCardFintype x)
  have routeOuterCardFintype (x : LargeInput) :
      Fintype.card (RouteOuter x) = 2 ^ (routeE x * outerDegree) := by
    rw [← Nat.card_eq_fintype_card]
    exact routeOuterCard x
  let routePointIndex (x : LargeInput) :
      (Fin (routeMM x + 2) → RouteOuter x) ≃
        Fin (Fintype.card (RouteOuter x) ^ (routeMM x + 2)) :=
    selectedPointEquiv
      (BinaryPolynomial.quotientCoeffEquiv
        (BinaryPolynomial.modulus (routeOuterLower x)) (routeOuterLower x).length
        (BinaryPolynomial.modulus_monic (routeOuterLower x)) (by
          rw [(selectedLower_spec (routeE x * outerDegree)
            (Nat.mul_pos (routeEPos x) houterDegree)).1]
          exact (selectedLower_spec (routeE x * outerDegree)
            (Nat.mul_pos (routeEPos x) houterDegree)).2.2.2.1)) (by
              rw [(selectedLower_spec (routeE x * outerDegree)
                (Nat.mul_pos (routeEPos x) houterDegree)).1]
              exact routeOuterCardFintype x)
  let routeSelector (x : LargeInput) :
      UniformConstraintSelector (RouteOuter x) (routeMM x + 3)
        (Fintype.card (RouteOuter x) ^ (routeMM x + 2)) :=
    UniformConstraintSelector.dropHead (RouteOuter x) (routeMM x + 2)
      (tailEquiv := routePointIndex x)
  have routeFieldGapActual (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      ((routeCA x).deg + 5) * (routeMM x + 2) *
          Fintype.card (AdjoinRoot (routeP x)) < Fintype.card (RouteOuter x) := by
    rw [routeInnerCardFintype x, routeOuterCardFintype x]
    simpa [Nat.add_assoc] using
      routeFieldGap x ((routeCA x).deg + 4) (routeCADegree x)
  have routeBundleActual (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      apPrimeBundleDegree (RouteInstance x phi) ≤
        Nat.clog 2 (C * x.1) ^ (scale + 3) := by
    simpa [RouteInstance, apPrimeBundleDegree, colorAPPrimeInstance,
      routeInnerCardFintype x, Nat.add_assoc] using
        routeBundle x ((routeCA x).deg + 4) (routeCADegree x)
  have routeQueryActual (x : LargeInput) :
      gapPCSQueryCount (routeMM x + 2) (Fintype.card (AdjoinRoot (routeP x))) ≤
        Nat.clog 2 (C * x.1) ^ (scale + 3) := by
    simpa [routeInnerCardFintype x] using routeQuery x
  have routeCircuitActual (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      apPrimeGapPCSSize (routeIota x) (RouteInstance x phi) ≤
        Nat.clog 2 (C * x.1) ^ (scale + 3) := by
    have h := routeCircuit x (RouteOuter x)
      (apPrimePsiHat (routeIota x) (RouteInstance x phi)) ((routeCA x).deg + 4)
      (totalDegree_apPrimePsiHat_le (routeIota x) (RouteInstance x phi))
      (routeCADegree x)
    simpa [apPrimeGapPCSSize, RouteInstance, colorAPPrimeInstance, card_gridOf,
      routeInnerCardFintype x, routeOuterCardFintype x] using h
  have routeUniformActual (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      ((apPrimeUniformThreshold (RouteInstance x phi)
          (apPrimeBundleDegree (RouteInstance x phi)) : ℕ) : ℝ) /
          (Fintype.card (RouteOuter x) : ℝ) ≤ η := by
    have h := routeUniform x ((routeCA x).deg + 4) (routeCADegree x)
    simpa [RouteInstance, apPrimeUniformThreshold, apPrimeBundleDegree,
      colorAPPrimeInstance, routeInnerCardFintype x, routeOuterCardFintype x,
      Nat.add_assoc] using h
  have hgapRoute (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    (hcolorRoute x phi).2 (RouteOuter x) (routeIota x) (routeFs x)
      (routePointIndex x) (routePrimeEnum x)
      (routeFsInjective x) (Nat.clog 2 (C * x.1) ^ (scale + 3)) η
      (routeFieldGapActual x phi) (routeBundleActual x phi) (routeQueryActual x)
      (routeCircuitActual x phi) (routeUniformActual x phi)
  let routeD (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    apPrimeBundleDegree (RouteInstance x phi)
  let routeK (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    gapPCSQueryCount (routeMM x + 2) (gridOf (routeIota x)).card
  let routeS (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    gapPCSCircuitSizeBound (routeMM x + 2) (gridOf (routeIota x)).card
      (Fintype.card (RouteOuter x)) routeSupportBound
  let routeJ (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    colorPsiGapPCSInstance (routeInnerLower x) (routeOuterLower x)
      (routeRootWord x) (routeIota x) (RouteInstance x phi)
      (routeFs x) (routePointIndex x) (routePrimeEnum x)
  have routeJNodeFirstWord (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (j : Fin (Fintype.card (RouteOuter x) ^ (routeMM x + 2)))
      (i : Fin (routeMM x + 4)) :
      (routeJ x phi).x j
        (queryIdxEquiv (routeMM x + 2) (gridOf (routeIota x)).card
          (Sum.inl i)) 0 =
        AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode
            ((BinaryPolynomial.frontierGraphModularMul (routeOuterLower x)
              (routeRootWord x))^[i.val + 1] [true])) := by
    simp only [routeJ, colorPsiGapPCSInstance, constraintQueryPoints_apply,
      queryPoint, Fin.cons_zero]
    exact (routeFsWord x i).symm
  have routeJUpdateWord (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (c : Fin (Fintype.card (RouteOuter x) ^ (routeMM x + 2)))
      (j : Fin (routeMM x + 2))
      (l : Fin (gridOf (routeIota x)).card)
      (row : Fin (routeMM x + 3)) :
      AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
        (BinaryPolynomial.decode (BinaryPolynomial.frontierFieldSlot (routeOuterLower x).length
          (BinaryPolynomial.selectedUpdatePointProgram
            (UniqueGames.DKKMS.wirePair (routeInnerLower x)
              (UniqueGames.DKKMS.wirePair (routeOuterLower x)
                (UniqueGames.DKKMS.wirePair (routeRootWord x)
                  (UniqueGames.DKKMS.wirePair (routeRootCap x)
                    (UniqueGames.DKKMS.wirePair (List.replicate (routeMM x + 2) false)
                      (UniqueGames.DKKMS.wirePair (List.replicate c.val true)
                        (UniqueGames.DKKMS.wirePair (List.replicate j.val false)
                          (List.replicate l.val true))))))))) row.val)) =
        (routeJ x phi).x c
          (queryIdxEquiv (routeMM x + 2) (gridOf (routeIota x)).card
            (Sum.inr (Sum.inr (Sum.inl (j, l))))) row := by
    have hinLen : (routeInnerLower x).length = routeE x :=
      (selectedLower_spec (routeE x) (routeEPos x)).1
    have houtLen : (routeOuterLower x).length = routeE x * outerDegree :=
      (selectedLower_spec (routeE x * outerDegree)
        (Nat.mul_pos (routeEPos x) houterDegree)).1
    have hcap : 2 ^ (routeInnerLower x).length ≤
        2 ^ (routeOuterLower x).length := by
      rw [hinLen, houtLen]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [houterDegree])
    have hroot : Polynomial.aeval
        (AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode (routeRootWord x)))
        (BinaryPolynomial.modulus (routeInnerLower x)) = 0 := by
      rw [routeInnerModulus x]
      exact routeRootActual x
    have hfs : routeFs x = (fun i =>
        AdjoinRoot.mk (BinaryPolynomial.modulus (routeOuterLower x))
          (BinaryPolynomial.decode (routeRootWord x)) ^ (i.val + 1)) := by
      funext i
      have h := routeFsWord x i
      rw [BinaryPolynomial.frontierLagrangePower_reflect] at h
      exact h.symm
    have hpoint := BinaryPolynomial.selectedUpdateQueryPoint_reflect
      (routeInnerLower x) (routeOuterLower x) (routeRootWord x) (routeMM x + 2)
      (routeRootCap x)
      (by rw [hinLen]; exact routeInnerCardFintype x)
      (by rw [houtLen]; exact routeOuterCardFintype x)
      (by rw [hinLen]; exact routePDegree x)
      (by rw [houtLen]; exact (selectedLower_spec (routeE x * outerDegree)
        (Nat.mul_pos (routeEPos x) houterDegree)).2.2.2.1)
      (by rw [houtLen]; exact Nat.mul_pos (routeEPos x) houterDegree)
      (by simp only [routeRootCap, houtLen, List.length_replicate])
      hcap hroot (apPrimeQueryRhoHat (routeIota x) (RouteInstance x phi))
      c j l row
    simp only [routeJ, colorPsiGapPCSInstance, constraintQueryPoints_apply]
    rw [hfs]
    exact hpoint
  have routeRuleWire (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (j : Fin (Fintype.card (RouteOuter x) ^ (routeMM x + 2)))
      (v : Fin (routeK x phi) → RouteOuter x) :
      ((routeJ x phi).A j).eval v = 0 ↔
        ((apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
          (routeFs x) (routePointIndex x) (routePrimeEnum x)).A j).eval v = 0 := by
    have hspec := selectedLower_spec (routeE x) (routeEPos x)
    have hcap : 2049 ≤ 2 ^ (routeInnerLower x).length := by
      rw [hspec.1]
      exact routeColorCapacity x
    have he : 12 ≤ (routeInnerLower x).length := by
      by_contra h
      have hpow : 2 ^ (routeInnerLower x).length ≤ 2 ^ 11 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdegree : (BinaryPolynomial.modulus (routeInnerLower x)).natDegree =
        (routeInnerLower x).length := by
      rw [hspec.1]
      exact hspec.2.2.2.1
    exact colorPsiGapPCSInstance_wire_iff
      (routeInnerLower x) (routeOuterLower x) (routeRootWord x)
      he hcap (BinaryPolynomial.modulus_monic (routeInnerLower x)) hdegree
      (routeTagInjective x) (routeRootActual x)
      (routeTH x phi) (AdjoinRoot.root (routeP x))
      (5 * (routeMM x * routeE x)) (routeFs x) (routePointIndex x)
      (routePrimeEnum x) j v
  have routeDPos (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      0 < routeD x phi := (hgapRoute x phi).1
  have routeDBudget (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      routeD x phi ≤ Nat.clog 2 (C * x.1) ^ (scale + 3) := (hgapRoute x phi).2.1
  have routeKBudget (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      routeK x phi ≤ Nat.clog 2 (C * x.1) ^ (scale + 3) := (hgapRoute x phi).2.2.1
  have routeSBudget (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      routeS x phi ≤ Nat.clog 2 (C * x.1) ^ (scale + 3) :=
    by
      simpa [routeS, card_gridOf, routeInnerCardFintype x,
        routeOuterCardFintype x] using routeCircuitLiteral x
  have routeSatAt (x : LargeInput) (phi : PCP.SizedThreeSAT x.1)
      (p : MvPolynomial (Fin (routeMM x + 3)) (RouteOuter x))
      (j : Fin (Fintype.card (RouteOuter x) ^ (routeMM x + 2))) :
      (routeJ x phi).SatisfiesAt p j ↔
        (apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
          (routeFs x) (routePointIndex x) (routePrimeEnum x)).SatisfiesAt p j := by
    exact routeRuleWire x phi j
      (fun i => MvPolynomial.eval ((routeJ x phi).x j i) p)
  have routeYes (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      PCP.sizedThreeSATSatisfiable phi → (routeJ x phi).IsYes (routeD x phi) :=
    by
      intro hsat
      obtain ⟨p, hdeg, hall⟩ := (hgapRoute x phi).2.2.2.2.1 hsat
      refine ⟨p, hdeg, ?_⟩
      intro j
      exact (routeSatAt x phi p j).2 (hall j)
  have routeNo (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      ¬ PCP.sizedThreeSATSatisfiable phi →
        (routeJ x phi).IsNo (routeD x phi) η :=
    by
      intro hno p hp
      have hg := (hgapRoute x phi).2.2.2.2.2.1 hno p hp
      have hprob : (routeJ x phi).satisfiedFraction p =
          (apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
            (routeFs x) (routePointIndex x) (routePrimeEnum x)).satisfiedFraction p := by
        unfold GapPCSInstance.satisfiedFraction
        congr 1
        funext j
        exact propext (routeSatAt x phi p j)
      rw [hprob]
      exact hg
  have routeMIPAccepts (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) (r : ℕ)
      (S : Finset (RouteOuter x))
      (E : Fin (routeK x phi) ↪ (Fin r → S))
      (jSel : UniformConstraintSelector (RouteOuter x) (routeMM x + 3)
        (Fintype.card (RouteOuter x) ^ (routeMM x + 2)))
      (Prov : HSProvers (RouteOuter x) (routeMM x + 3) r)
      (ω : MIPRand (RouteOuter x) (routeMM x + 3) r S) :
      hsAccepts (routeJ x phi) S E jSel Prov ω ↔
        hsAccepts
          (apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
            (routeFs x) (routePointIndex x) (routePrimeEnum x)) S E jSel Prov ω := by
    let Jg := apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
      (routeFs x) (routePointIndex x) (routePrimeEnum x)
    have hx : (routeJ x phi).x = Jg.x := rfl
    exact mipAccepts_congr_rule (routeJ x phi) Jg hx
      (routeRuleWire x phi) S E jSel
      Prov.pointOracle Prov.planesOracle Prov.varietiesOracle ω
  have routeAcceptanceProb (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) (r : ℕ)
      (S : Finset (RouteOuter x))
      (E : Fin (routeK x phi) ↪ (Fin r → S))
      (jSel : UniformConstraintSelector (RouteOuter x) (routeMM x + 3)
        (Fintype.card (RouteOuter x) ^ (routeMM x + 2)))
      (Prov : HSProvers (RouteOuter x) (routeMM x + 3) r) :
      hsAcceptanceProb (routeJ x phi) S E jSel Prov =
        hsAcceptanceProb
          (apPrimeGapPCSInstance (routeIota x) (RouteInstance x phi)
            (routeFs x) (routePointIndex x) (routePrimeEnum x)) S E jSel Prov := by
    unfold hsAcceptanceProb
    congr 1
    funext ω
    exact propext (routeMIPAccepts x phi r S E jSel Prov ω)
  have routeVerifier (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    (hgapRoute x phi).2.2.2.2.2.2
  have routeGridCap (x : LargeInput) :
      Nat.clog 2 (C * x.1) ^ 3 ≤ 2 ^ routeFieldBits x := by
    let L := Nat.clog 2 (C * x.1)
    have hL : 2 ≤ L := (show 2 ≤ 16 by omega).trans (routeL16 x)
    have hfield : L ^ (scale + 9 + c₁) ≤ Fintype.card (RouteOuter x) := by
      rw [routeOuterCardFintype x]
      simpa [L, outerTarget] using routeOuterPower x
    have hgridField : L ^ 3 < Fintype.card (RouteOuter x) :=
      (Nat.pow_lt_pow_right hL (by omega)).trans_le hfield
    rw [← routeOuterCardFintype x]
    exact hgridField.le
  let routeGrid (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      Finset (RouteOuter x) :=
    canonicalGrid (routeFieldWordEquiv x) (routeGridCap x)
  have routeGridCard (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      (routeGrid x phi).card = Nat.clog 2 (C * x.1) ^ 3 :=
    canonicalGrid_card (routeFieldWordEquiv x) (routeGridCap x)
  have routeGridLt (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      (routeGrid x phi).card < Fintype.card (RouteOuter x) := by
    rw [routeGridCard x phi]
    have hL : 2 ≤ Nat.clog 2 (C * x.1) :=
      (show 2 ≤ 16 by omega).trans (routeL16 x)
    have hfield : Nat.clog 2 (C * x.1) ^ (scale + 9 + c₁) ≤
        Fintype.card (RouteOuter x) := by
      rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    exact (Nat.pow_lt_pow_right hL (by omega)).trans_le hfield
  let routeEmbed (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      Fin (routeK x phi) ↪ (Fin scale → routeGrid x phi) :=
    canonicalGridTupleEmbedding (routeFieldWordEquiv x) (routeGridCap x) (by
      have hsc : 2 ≤ scale := hscale
      have hL : 2 ≤ Nat.clog 2 (C * x.1) :=
        (show 2 ≤ 16 by omega).trans (routeL16 x)
      calc
        routeK x phi ≤ Nat.clog 2 (C * x.1) ^ (scale + 3) := routeKBudget x phi
        _ ≤ Nat.clog 2 (C * x.1) ^ (3 * scale) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        _ = (Nat.clog 2 (C * x.1) ^ 3) ^ scale := by rw [pow_mul])
  have routeMeanJohnson (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :
      (4 : ℝ) * (routeD x phi + 1) ≤
          δ / 2 * Fintype.card (RouteOuter x) ∧
        16 * ((routeD x phi : ℝ) / Fintype.card (RouteOuter x)) ≤ δ ^ 2 := by
    apply routeMeanAndJohnson_of_powerGap (Nat.clog 2 (C * x.1)) scale c₁
      (routeD x phi) (Fintype.card (RouteOuter x)) δ
    · exact (show 2 ≤ 16 by omega).trans (routeL16 x)
    · exact hδ
    · exact hδone
    · exact routeDPos x phi
    · exact routeDBudget x phi
    · rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    · exact routeClaimCoefficient x
  have routeMean (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    (routeMeanJohnson x phi).1
  have routeJohnson (x : LargeInput) (phi : PCP.SizedThreeSAT x.1) :=
    (routeMeanJohnson x phi).2
  have routeAmbientDimension (x : LargeInput) :
      routeMM x + 3 ≤ 2 * Nat.clog 2 (C * x.1) := by
    have hmm : routeMM x ≤ Nat.clog 2 (C * x.1) := by
      rw [routeMMDef x]
      exact Nat.div_le_self _ _
    have hL3 : 3 ≤ Nat.clog 2 (C * x.1) := (by omega : 3 ≤ 16).trans (routeL16 x)
    omega
  have routeTheorem11Field (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      (c₀ : ℝ) * routeD x phi *
          (((routeMM x + 3 : ℕ) : ℝ) / δ) ^ c₁ ≤
        Fintype.card (RouteOuter x) := by
    apply routeTheorem11Field_of_powerGap (Nat.clog 2 (C * x.1)) scale c₀ c₁
      (routeD x phi) (routeMM x + 3) (Fintype.card (RouteOuter x)) δ
    · exact (show 2 ≤ 16 by omega).trans (routeL16 x)
    · exact hδ
    · exact routeDBudget x phi
    · exact routeAmbientDimension x
    · rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    · exact routeClaimFieldCoefficient x
  have routeConcentration (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      ((degreeLEPolynomialFinset (RouteOuter x) (routeMM x + 3)
          (routeD x phi)).card : ℝ) *
          Real.exp (
            -((δ / 2) / 2 *
              (Fintype.card (RouteOuter x) : ℝ) ^ (routeMM x + 3)) *
            (Real.log ((δ / 2) *
              (Fintype.card (RouteOuter x) : ℝ) / 2) - 1)) < 1 := by
    apply routePolynomialCarrierConcentration_of_powerGap
      (RouteOuter x) (Nat.clog 2 (C * x.1)) scale c₁
      (routeD x phi) (routeMM x + 3) δ
    · exact (show 2 ≤ 16 by omega).trans (routeL16 x)
    · exact hδ
    · omega
    · exact routeDBudget x phi
    · rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    · exact routeClaimConcentrationLogCoefficient x
    · exact routeClaimConcentrationBoxCoefficient x
  have routeVerifierActual (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :=
    routeVerifier x phi scale δ (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x) hδ hδone (by omega) (routeDPos x phi)
      (routeTheorem11Field x phi) (routeMean x phi) (routeConcentration x phi)
      (routeJohnson x phi) (routeGridLt x phi)
  have routeScaleLe (x : LargeInput) :
      scale ≤ Nat.clog 2 (C * x.1) := by
    exact (Nat.le_max_left scale _).trans
      ((Nat.le_max_left baseParameterFloor claimCoefficient).trans (routeParameter x))
  have routeEndpoint (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      δ + 4 * η / δ +
          4 * ((scale * (routeGrid x phi).card * routeD x phi : ℕ) : ℝ) /
            (δ * ((Fintype.card (RouteOuter x) : ℝ) -
              ((routeGrid x phi).card : ℝ))) ≤ μ₀ := by
    apply routeSoundnessEndpoint_of_powerGap
      (Nat.clog 2 (C * x.1)) scale c₁ (routeD x phi)
      (routeGrid x phi).card (Fintype.card (RouteOuter x)) δ η μ₀
    · exact (show 2 ≤ 16 by omega).trans (routeL16 x)
    · exact hδ
    · exact hμ₀
    · exact hδμ₀
    · exact min_le_left _ _
    · exact routeScaleLe x
    · exact routeDBudget x phi
    · exact routeGridCard x phi
    · rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    · exact routeClaimEndpointCoefficient x
  have routeOffGrid (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      (scale : ℝ) * ((routeGrid x phi).card : ℝ) /
          (Fintype.card (RouteOuter x) : ℝ) ≤ μ / 4 := by
    apply routeOffGridError_of_powerGap
      (Nat.clog 2 (C * x.1)) scale c₁ (routeGrid x phi).card
      (Fintype.card (RouteOuter x)) μ
    · exact (show 2 ≤ 16 by omega).trans (routeL16 x)
    · exact hμ
    · exact routeScaleLe x
    · exact routeGridCard x phi
    · rw [routeOuterCardFintype x]
      simpa [outerTarget] using routeOuterPower x
    · exact routeClaimOffGridCoefficient x
  have routeSemanticCompleteness (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (hphi : PCP.sizedThreeSATSatisfiable phi) :
      ∃ Prov : HSProvers (RouteOuter x) (routeMM x + 3) scale,
        HSProversDegreeLE (routeGrid x phi) (routeD x phi) scale Prov ∧
          1 ≤ hsAcceptanceProb (routeJ x phi) (routeGrid x phi)
            (routeEmbed x phi)
            (routeSelector x) Prov := by
    obtain ⟨Prov, hdeg, hacc⟩ := (routeVerifierActual x phi).1 hphi
    refine ⟨Prov, hdeg, ?_⟩
    rw [routeAcceptanceProb x phi scale (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x) Prov]
    exact hacc
  have routeSemanticSoundness (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (hphi : ¬ PCP.sizedThreeSATSatisfiable phi)
      (Prov : HSProvers (RouteOuter x) (routeMM x + 3) scale)
      (hProv : HSProversDegreeLE (routeGrid x phi) (routeD x phi) scale Prov) :
      hsAcceptanceProb (routeJ x phi) (routeGrid x phi) (routeEmbed x phi)
          (routeSelector x) Prov ≤ μ₀ := by
    rw [routeAcceptanceProb x phi scale (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x) Prov]
    exact ((routeVerifierActual x phi).2 hphi Prov hProv).trans (routeEndpoint x phi)
  let routeAnswerBudget (x : LargeInput) : ℕ :=
    hsAnswerBitBudget (routeFieldBits x) scale
      (Nat.clog 2 (C * x.1) ^ (scale + 3))
      (Nat.clog 2 (C * x.1) ^ 3)
  have routeAnswerBudgetLocal_le (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      hsAnswerBitBudget (routeFieldBits x) scale (routeD x phi)
          (routeGrid x phi).card ≤ routeAnswerBudget x := by
    dsimp [routeAnswerBudget, hsAnswerBitBudget, hsAnswerCoeffCount]
    have hgrid := routeGridCard x phi
    gcongr
    all_goals first | exact routeDBudget x phi | exact hgrid.le
  have routeAnswerBudget_ge_base (x : LargeInput) :
      Nat.clog 2 (C * x.1) ≤ routeAnswerBudget x := by
    have hL : 0 < Nat.clog 2 (C * x.1) :=
      (by omega : 0 < 16).trans_le (routeL16 x)
    dsimp only [routeAnswerBudget]
    apply gridScale_le_hsAnswerBitBudget
    · calc
        Nat.clog 2 (C * x.1) = Nat.clog 2 (C * x.1) ^ 1 := by simp
        _ ≤ Nat.clog 2 (C * x.1) ^ 3 :=
          Nat.pow_le_pow_right hL (by omega)
    · dsimp only [routeFieldBits]
      have := Nat.mul_pos (routeEPos x) houterDegree
      omega
    · omega
    · exact Nat.one_le_pow _ _ hL
  have routeFieldTableBound (x : LargeInput) :
      2 ^ routeFieldBits x ≤
        Nat.clog 2 (C * x.1) ^ (4 * scale + 4) := by
    let L := Nat.clog 2 (C * x.1)
    have hL : 2 ≤ L := (show 2 ≤ 16 by omega).trans (routeL16 x)
    have htwoPower : 2 ^ (scale + 1) ≤ L ^ (scale + 1) :=
      Nat.pow_le_pow_left hL _
    have hinner : 2 ^ routeE x ≤ L ^ (2 * scale + 1) := by
      calc
        2 ^ routeE x ≤ 2 ^ (scale + 1) * L ^ scale := by
          simpa [L] using routeInnerPower x
        _ ≤ L ^ (scale + 1) * L ^ scale :=
          Nat.mul_le_mul_right (L ^ scale) htwoPower
        _ = L ^ (2 * scale + 1) := by
          rw [← pow_add]
          congr 1
          omega
    calc
      2 ^ routeFieldBits x = (2 ^ routeE x) ^ outerDegree := by
        simp only [routeFieldBits, pow_mul]
      _ = (2 ^ routeE x) ^ 2 := by rw [houterDegreeTwo]
      _ ≤ (L ^ (2 * scale + 1)) ^ 2 := Nat.pow_le_pow_left hinner 2
      _ = L ^ ((2 * scale + 1) * 2) :=
        (pow_mul L (2 * scale + 1) 2).symm
      _ ≤ L ^ (4 * scale + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = Nat.clog 2 (C * x.1) ^ (4 * scale + 4) := rfl
  have routeUniformCircuitBound (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      hsUniformFullAcceptCircuitBound (routeFieldBits x) scale (routeD x phi)
          (routeGrid x phi).card (routeS x phi) ≤
        (routeAnswerBudget x + 2) ^
          ((4 * scale + 5) * (8 * scale + 22)) := by
    let L := Nat.clog 2 (C * x.1)
    have hL : 2 ≤ L := (show 2 ≤ 16 by omega).trans (routeL16 x)
    have hLpow : L ≤ L ^ (4 * scale + 4) := by
      calc
        L = L ^ 1 := by simp
        _ ≤ L ^ (4 * scale + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hfield : 2 ^ routeFieldBits x ≤ L ^ (4 * scale + 4) := by
      simpa [L] using routeFieldTableBound x
    have hfieldBits : routeFieldBits x ≤ L ^ (4 * scale + 4) := by
      have hself : ∀ n : ℕ, n ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ]
            have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
            omega
      exact (hself (routeFieldBits x)).trans hfield
    apply hsUniformFullAcceptCircuitBound_le_answer_pow
      (L := L) (K := 4 * scale + 4)
    · exact hL
    · omega
    · omega
    · exact hfieldBits
    · exact (routeScaleLe x).trans hLpow
    · exact (routeDBudget x phi).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact (routeGridCard x phi).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact (routeSBudget x phi).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · exact hfield
    · simpa [L] using routeAnswerBudget_ge_base x
  have routeAnswerCard (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :
      Fintype.card (HSBoundedAnswer (RouteOuter x) scale
          (routeD x phi) (routeGrid x phi).card) ≤
        2 ^ routeAnswerBudget x := by
    calc
      Fintype.card (HSBoundedAnswer (RouteOuter x) scale
          (routeD x phi) (routeGrid x phi).card) ≤
          2 ^ hsAnswerBitBudget (routeFieldBits x) scale
            (routeD x phi) (routeGrid x phi).card := by
        apply card_hsBoundedAnswer_le_two_pow
        dsimp [routeFieldBits]
        exact routeOuterCardFintype x
      _ ≤ 2 ^ routeAnswerBudget x :=
        Nat.pow_le_pow_right (by omega) (routeAnswerBudgetLocal_le x phi)
  let routeFieldBitsNeZero (x : LargeInput) : NeZero (routeFieldBits x) := by
    refine ⟨?_⟩
    dsimp only [routeFieldBits]
    exact (Nat.mul_pos (routeEPos x) houterDegree).ne'
  let routeAnswerBudgetNeZero (x : LargeInput) : NeZero (routeAnswerBudget x) := by
    refine ⟨?_⟩
    have hbase := routeAnswerBudget_ge_base x
    have hpositive : 0 < Nat.clog 2 (C * x.1) :=
      (by omega : 0 < 16).trans_le (routeL16 x)
    omega
  let routeLocalBooleanVerifier (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) :=
    hsBooleanVerifier (routeFieldBits x) (routeFieldWordEquiv x)
      (fun _ : PCP.SizedThreeSAT x.1 => routeJ x phi)
      (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x)
      (routeD x phi) (routeAnswerBudget x) (routeAnswerBudgetLocal_le x phi)
  let RouteLargeQuestion (x : LargeInput) :=
    Sigma fun phi : PCP.SizedThreeSAT x.1 =>
      HSBoundedQuestion (RouteOuter x) (routeMM x + 3) scale
        (routeGrid x phi).card
  let routeLargeQuestionFintype (x : LargeInput) : Fintype (RouteLargeQuestion x) :=
    Fintype.ofFinite (RouteLargeQuestion x)
  let routeRandomBudget (x : LargeInput) : ℕ :=
    routeFieldBits x * (3 * (routeMM x + 3) + 2 + scale)
  let routeBooleanVerifier (x : LargeInput) :
      MIPVerifier 3 (PCP.SizedThreeSAT x.1) (RouteLargeQuestion x)
        (routeRandomBudget x) (routeAnswerBudget x) :=
    sigmaBundle (routeLocalBooleanVerifier x)
  have routeBundleDecision (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1) (R : Answer (routeRandomBudget x)) :
      AroraSudan.CubeDecisionCertificate ((routeBooleanVerifier x).decisionFunction phi R)
        ((routeAnswerBudget x + 2) ^ ((4 * scale + 5) * (8 * scale + 22) + 2)) := by
    have hlocal := hsBooleanVerifier_cubeDecision
      (routeFieldBits x) (routeOuterCardFintype x) (routeFieldWordEquiv x)
      (fun _ : PCP.SizedThreeSAT x.1 => routeJ x phi)
      (routeGrid x phi) (routeEmbed x phi) (routeSelector x)
      (routeD x phi) (routeAnswerBudget x) (routeAnswerBudgetLocal_le x phi) phi R
    apply hlocal.mono
    refine hsFrontierOffGridCircuitBound_le_uniform.trans ?_
    have ha : 0 < routeAnswerBudget x := NeZero.pos _
    have hfive : 5 ≤ (routeAnswerBudget x + 2) ^ 2 := by nlinarith
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul (routeUniformCircuitBound x phi) hfive
  have routeLocalBooleanCompleteness (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (hphi : PCP.sizedThreeSATSatisfiable phi) :
      ∃ strat : MIPVerifier.Provers 3
          (HSBoundedQuestion (RouteOuter x) (routeMM x + 3) scale
            (routeGrid x phi).card) (routeAnswerBudget x),
        1 ≤ (routeLocalBooleanVerifier x phi).acceptanceProb phi strat := by
    dsimp [routeLocalBooleanVerifier]
    apply hsBooleanVerifier_completeness
      (routeFieldBits x)
      (routeFieldWordEquiv x)
      (fun _ : PCP.SizedThreeSAT x.1 => routeJ x phi)
      (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x)
      (routeD x phi) (routeAnswerBudget x) (routeAnswerBudgetLocal_le x phi)
      (by omega) phi (routeYes x phi hphi)
  -- Boolean-level soundness: Claim 12's endpoint `μ₀ = μ/2` on the conditioned sampler, plus the
  -- exact tape's exceptional on-grid case, itself at most `μ/4` (`routeOffGrid`).
  have routeLocalBooleanSoundness (x : LargeInput)
      (phi : PCP.SizedThreeSAT x.1)
      (hphi : ¬ PCP.sizedThreeSATSatisfiable phi)
      (strat : MIPVerifier.Provers 3
          (HSBoundedQuestion (RouteOuter x) (routeMM x + 3) scale
            (routeGrid x phi).card) (routeAnswerBudget x)) :
      (routeLocalBooleanVerifier x phi).acceptanceProb phi strat < μ := by
    set Prov := decodeBoundedHSProvers (routeFieldWordEquiv x) (routeGrid x phi)
      (routeD x phi) (routeAnswerBudget x) (routeAnswerBudgetLocal_le x phi) strat with hProvDef
    have hdeg : HSProversDegreeLE (routeGrid x phi) (routeD x phi) scale Prov :=
      decodeBoundedHSProvers_degreeLE (routeFieldWordEquiv x)
        (routeGrid x phi) (routeD x phi) scale (routeAnswerBudget x)
        (routeAnswerBudgetLocal_le x phi) strat
    have h1 : (routeLocalBooleanVerifier x phi).acceptanceProb phi strat =
        hsFullAcceptanceProb (routeJ x phi) (routeGrid x phi) (routeEmbed x phi)
          (routeSelector x) Prov := by
      dsimp only [routeLocalBooleanVerifier]
      exact hsBooleanVerifier_acceptanceProb_eq _ (routeFieldWordEquiv x)
        _ _ _ _ _ _ _ phi strat
    have h2 := hsFullAcceptanceProb_le (routeJ x phi) (routeGrid x phi) (routeEmbed x phi)
      (routeSelector x) Prov
    have h3 := routeSemanticSoundness x phi hphi Prov hdeg
    have h4 := routeOffGrid x phi
    have hμ₀eq : μ₀ = μ / 2 := rfl
    rw [h1]
    linarith
  have routeBundleCompleteness (x : LargeInput) :
      (routeBooleanVerifier x).CompletenessAtLeast 1
        (fun phi : PCP.SizedThreeSAT x.1 => PCP.sizedThreeSATSatisfiable phi) :=
    sigmaBundle_completenessAtLeast _ (routeLocalBooleanCompleteness x)
  have routeBundleSoundness (x : LargeInput) :
      (routeBooleanVerifier x).SoundnessBelow μ
        (fun phi : PCP.SizedThreeSAT x.1 => PCP.sizedThreeSATSatisfiable phi) :=
    sigmaBundle_soundnessBelow _ (routeLocalBooleanSoundness x)
  -- The total budget functions: the construction's budgets above the threshold, `0` below it,
  -- where the spliced exact decision verifier needs no randomness and one dummy answer bit.
  let rBudget : ℕ → ℕ := fun n => if h : Nfield ≤ n then routeRandomBudget ⟨n, h⟩ else 0
  let aBudget : ℕ → ℕ := fun n => if h : Nfield ≤ n then routeAnswerBudget ⟨n, h⟩ else 1
  let routeSizeExponent : ℕ := (4 * scale + 5) * (8 * scale + 22) + 2
  let routeSizeBudget : ℕ → ℕ := fun n => (aBudget n + 2) ^ routeSizeExponent
  have routeAnswerNeZero (n : ℕ) : NeZero (3 * aBudget n) := by
    refine ⟨?_⟩
    have ha : 0 < aBudget n := by
      dsimp only [aBudget]
      split
      · exact NeZero.pos (routeAnswerBudget ⟨n, ‹Nfield ≤ n›⟩)
      · omega
    exact (Nat.mul_pos (by omega) ha).ne'
  -- `MIPMembership.Question` lives at an arbitrary universe, the construction's question space at
  -- `0`; `ULift` plus `transportQuestion` moves it up without touching acceptance probabilities.
  have hVexists : ∀ n (h : Nfield ≤ n),
      ∃ V : MIPVerifier 3 (PCP.SizedThreeSAT n)
          (ULift.{u} (RouteLargeQuestion ⟨n, h⟩)) (rBudget n) (aBudget n),
        V.CompletenessAtLeast 1 (fun phi => PCP.sizedThreeSATSatisfiable phi) ∧
        V.SoundnessBelow μ (fun phi => PCP.sizedThreeSATSatisfiable phi) ∧
        ∀ phi R, AroraSudan.CubeDecisionCertificate (V.decisionFunction phi R)
          (routeSizeBudget n) := by
    intro n h
    have hr : rBudget n = routeRandomBudget ⟨n, h⟩ := dite_eq_left h
    have ha : aBudget n = routeAnswerBudget ⟨n, h⟩ := dite_eq_left h
    rw [hr, ha]
    refine ⟨(routeBooleanVerifier ⟨n, h⟩).transportQuestion Equiv.ulift.symm,
      MIPVerifier.transportQuestion_completenessAtLeast _ _ (routeBundleCompleteness ⟨n, h⟩),
      MIPVerifier.transportQuestion_soundnessBelow _ _ (routeBundleSoundness ⟨n, h⟩), ?_⟩
    intro phi R
    change AroraSudan.CubeDecisionCertificate
      ((routeBooleanVerifier ⟨n, h⟩).decisionFunction phi R) _
    simpa only [routeSizeBudget, routeSizeExponent, ha] using
      routeBundleDecision ⟨n, h⟩ phi R
  choose Vfam VfamComplete VfamSound VfamDecision using hVexists
  let sourceDecision : ∀ n, DecidablePred
      (fun phi : PCP.SizedThreeSAT n => PCP.sizedThreeSATSatisfiable phi) :=
    fun _ phi => sizedThreeSATDecision phi
  let routeMembership : MIPMembership 3 PCP.SizedThreeSAT
      (fun _ phi => PCP.sizedThreeSATSatisfiable phi) 1 μ rBudget aBudget :=
    MIPMembership.ofLarge (fun _ => PCP.sizedThreeSATSatisfiable)
      (instDecide := sourceDecision) hμ
      Vfam VfamComplete VfamSound
  have routeMembershipDecision (n : ℕ) (phi : PCP.SizedThreeSAT n) (R : Answer (rBudget n)) :
      AroraSudan.CubeDecisionCertificate ((routeMembership.verifier n).decisionFunction phi R)
        (routeSizeBudget n) := by
    change AroraSudan.CubeDecisionCertificate
      ((spliceVerifier (fun _ phi => PCP.sizedThreeSATSatisfiable phi)
        (instDecide := sourceDecision) Vfam n).decisionFunction phi R) _
    unfold spliceVerifier
    split
    · exact VfamDecision n ‹Nfield ≤ n› phi R
    · let := routeAnswerNeZero n
      let c := (Cslib.Circuits.Formula.const (evalThreeSAT phi.1) :
        Cslib.Circuits.Formula Cslib.Circuits.Boolean.signature (3 * aBudget n)).toCircuit
      refine AroraSudan.CubeDecisionCertificate.mono
        (AroraSudan.cubeDecisionCertificate_of_frontier c (s := 1)
          (by simp [c, circuit_simps]) ?_) ?_
      · intro bits
        simp [c, circuit_simps, MIPVerifier.exactVerifier, MIPVerifier.decisionFunction,
          MIPVerifier.transportQuestion, sizedThreeSATDecision_decide]
      · dsimp only [routeSizeBudget]
        exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero (aBudget n + 1)))
  let routeCS : AroraSudan.MIPMembershipCube 3 PCP.SizedThreeSAT
      (fun _ phi => PCP.sizedThreeSATSatisfiable phi) μ rBudget aBudget routeSizeBudget := {
    membership := routeMembership
    answerNeZero := routeAnswerNeZero
    decision := routeMembershipDecision
    sizeExponent := routeSizeExponent
    size_le := fun _ => le_rfl }
  -- The two asymptotic thresholds of the randomness budget.
  set Kcoeff : ℕ := 2 * (scale + 1) * (scale + 11) with hKcoeff
  obtain ⟨Nclog, hNclog⟩ :=
    exists_eventual_clogInputBound C hC (ε₁ / 100) (by positivity)
  obtain ⟨Nlin, hNlin⟩ :=
    exists_eventual_clogLinearBound Kcoeff (by positivity) (ε₁ / 100) (by positivity)
  set Kans : ℕ := scale * scale + 8 * scale + 5 with hKans
  refine ⟨rBudget, aBudget, routeSizeBudget, max Nfield (max Nclog (2 ^ Nlin)),
    (1 + ε₁ / 100) ^ Kans, (Kans : ℝ), by positivity, ?_, ?_,
    ⟨routeCS⟩⟩
  · -- **The corrected randomness bound.**
    intro n hn
    have hNf : Nfield ≤ n := (le_max_left _ _).trans hn
    have hNc : Nclog ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hNl : 2 ^ Nlin ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    set x : LargeInput := ⟨n, hNf⟩ with hxdef
    set L : ℕ := Nat.clog 2 (C * n) with hLdef
    have hL16 : 16 ≤ L := routeL16 x
    have hclogpos : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by norm_num) (by omega)
    have hbudget : routeRandomBudget x ≤ 6 * L + 6 * (L / scale) + Kcoeff * Nat.clog 2 L := by
      have hrw : routeRandomBudget x = routeE x * 2 * (3 * (routeMM x + 3) + 2 + scale) := by
        dsimp only [routeRandomBudget, routeFieldBits]
        rw [houterDegreeTwo]
      rw [hrw, hKcoeff]
      exact routeRandomBudget_le L scale (routeMM x) (routeE x) hscale hclogpos
        (routePad x) (routeMMDef x) (routeEUpper x)
    -- the natural-number budget, cast to `ℝ`
    have hlog0 : (0 : ℝ) ≤ PCP.logInputSize n := by
      unfold PCP.logInputSize
      have : (1 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hLbound : (L : ℝ) ≤ (1 + ε₁ / 100) * PCP.logInputSize n := hNclog n hNc
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    -- the rounding loss `6·mm ≤ 6L/scale`
    have hscalepos : (0 : ℝ) < (scale : ℝ) := by
      have : (2 : ℕ) ≤ scale := hscale
      exact_mod_cast lt_of_lt_of_le (by norm_num) this
    have hdivcast : ((L / scale : ℕ) : ℝ) ≤ (L : ℝ) / (scale : ℝ) := Nat.cast_div_le
    have hslack : (L : ℝ) / (scale : ℝ) ≤ (L : ℝ) * (ε₁ / 100) := by
      rw [div_le_iff₀ hscalepos]
      have h100 : (100 : ℝ) / ε₁ ≤ (scale : ℝ) := hscaleSlack
      rw [div_le_iff₀ hε₁] at h100
      nlinarith
    -- the residual `Kcoeff · clog₂ L`
    have hLNlin : Nlin ≤ L := by
      have hnCn : n ≤ C * n := Nat.le_mul_of_pos_left n hC
      calc
        Nlin = Nat.clog 2 (2 ^ Nlin) := (Nat.clog_pow 2 Nlin (by norm_num)).symm
        _ ≤ Nat.clog 2 (C * n) := Nat.clog_mono_right 2 (hNl.trans hnCn)
    have hres : (Kcoeff : ℝ) * (Nat.clog 2 L : ℝ) ≤ (ε₁ / 100) * (L : ℝ) := hNlin L hLNlin
    have hbudgetR : (routeRandomBudget x : ℝ) ≤
        6 * (L : ℝ) + 6 * ((L : ℝ) * (ε₁ / 100)) + (ε₁ / 100) * (L : ℝ) := by
      have hcast : (routeRandomBudget x : ℝ) ≤
          6 * (L : ℝ) + 6 * ((L / scale : ℕ) : ℝ) + (Kcoeff : ℝ) * (Nat.clog 2 L : ℝ) := by
        exact_mod_cast hbudget
      have h6 : 6 * ((L / scale : ℕ) : ℝ) ≤ 6 * ((L : ℝ) * (ε₁ / 100)) := by
        have := hdivcast.trans hslack
        linarith
      linarith
    have hcoef : (1 + ε₁ / 100) * (6 + 7 * (ε₁ / 100)) ≤ 6 + ε := by nlinarith
    rw [show rBudget n = routeRandomBudget x from dite_eq_left hNf]
    calc
      (routeRandomBudget x : ℝ) ≤ (L : ℝ) * (6 + 7 * (ε₁ / 100)) := by linarith
      _ ≤ ((1 + ε₁ / 100) * PCP.logInputSize n) * (6 + 7 * (ε₁ / 100)) :=
        mul_le_mul_of_nonneg_right hLbound (by positivity)
      _ = ((1 + ε₁ / 100) * (6 + 7 * (ε₁ / 100))) * PCP.logInputSize n := by ring
      _ ≤ (6 + ε) * PCP.logInputSize n := mul_le_mul_of_nonneg_right hcoef hlog0
  · -- **The answer bound.**
    intro n hn
    have hNf : Nfield ≤ n := (le_max_left _ _).trans hn
    have hNc : Nclog ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    set x : LargeInput := ⟨n, hNf⟩ with hxdef
    set L : ℕ := Nat.clog 2 (C * n) with hLdef
    have hL16 : 16 ≤ L := routeL16 x
    have hscaleL : scale ≤ L := routeScaleLe x
    have hclogL : Nat.clog 2 L ≤ L := by
      apply Nat.clog_le_of_le_pow
      induction L with
      | zero => simp
      | succ M ih =>
          rw [pow_succ]
          have hpow : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
          omega
    have hf : routeFieldBits x ≤ L ^ 3 := by
      have he : routeE x ≤ (scale + 1) * Nat.clog 2 L := by
        calc
          routeE x ≤ scale * Nat.clog 2 L + 1 := routeEUpper x
          _ ≤ scale * Nat.clog 2 L + Nat.clog 2 L := by
            have : 1 ≤ Nat.clog 2 L := Nat.clog_pos (by norm_num) (by omega)
            omega
          _ = (scale + 1) * Nat.clog 2 L := by ring
      have hstep : routeE x * 2 ≤ 2 * ((L + 1) * L) := by
        have : (scale + 1) * Nat.clog 2 L ≤ (L + 1) * L :=
          Nat.mul_le_mul (by omega) hclogL
        omega
      have hcube : 2 * ((L + 1) * L) ≤ L ^ 3 := by nlinarith
      simpa [routeFieldBits, houterDegreeTwo] using hstep.trans hcube
    have hans : aBudget n ≤ L ^ Kans := by
      rw [show aBudget n = routeAnswerBudget x from dite_eq_left hNf]
      exact hsAnswerBitBudget_le_pow L scale (routeFieldBits x) (by omega) hscale hscaleL hf
    have hlog1 : (1 : ℝ) ≤ PCP.logInputSize n := by
      have hn2 : 2 ≤ n := routeN2 x
      unfold PCP.logInputSize
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      have : (2 : ℝ) ≤ ((Nat.max n 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_max_right n 2
      simpa using Real.log_le_log (by norm_num) this
    have hLbound : (L : ℝ) ≤ (1 + ε₁ / 100) * PCP.logInputSize n := hNclog n hNc
    calc
      (aBudget n : ℝ) ≤ ((L ^ Kans : ℕ) : ℝ) := by exact_mod_cast hans
      _ = (L : ℝ) ^ Kans := by push_cast; ring
      _ ≤ ((1 + ε₁ / 100) * PCP.logInputSize n) ^ Kans :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hLbound Kans
      _ = (1 + ε₁ / 100) ^ Kans * PCP.logInputSize n ^ Kans := by rw [mul_pow]
      _ = (1 + ε₁ / 100) ^ Kans * PCP.logInputSize n ^ ((Kans : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]

/-- Lemma 4 at the corrected coefficient `6 + ε`, without the circuit-size clause; derived from
`lemma4_cube`. -/
theorem lemma4.{u} (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) :
    ∃ (r a : ℕ → ℕ) (N : ℕ) (c k : ℝ), 0 < c ∧
      (∀ n ≥ N, (r n : ℝ) ≤ (6 + ε) * PCP.logInputSize n) ∧
      (∀ n ≥ N, (a n : ℝ) ≤ c * PCP.logInputSize n ^ k) ∧
      Nonempty (MIPMembership.{u} 3 PCP.SizedThreeSAT
        (fun _ => PCP.sizedThreeSATSatisfiable) 1 μ r a) := by
  obtain ⟨r, a, _, N, c, k, hc, hr, ha, ⟨M⟩⟩ := lemma4_cube ε μ hε hμ
  exact ⟨r, a, N, c, k, hc, hr, ha, ⟨M.membership⟩⟩

end

end
end PCP.HarshaSudan
