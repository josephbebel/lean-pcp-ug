import PCP.MRTwoQuery.Theorem10.Statement

/-!
# §12 power-reduction numerics, §9.1/§9.2 alphabet-materialization lifts, Lemmas 8.4–8.7

Statement-layer declarations for Moshkovitz–Raz, *Two-query PCP with subconstant error*: the §12
power-reduction numeric side conditions and alphabet-substitution lifts used in §9.1/§9.2, the
statements of Lemmas 8.4, 8.5, 8.6 and 8.7 (including the faithful-carrier form of Lemma 8.7),
Lemma 9.4, the non-vacuity witnesses for the inputs of Lemmas 9.1, 9.2 and 9.4, and the §9.1
`δ_min` witness. Part of the statement layer collected by `PCP.MRTwoQuery.Statements.Core`.
-/

namespace PCP.MRTwoQuery
section

noncomputable section
/-! ### §12 power-reduction numeric side conditions

The §12 alphabet substitution `PowerReduction.substSigmaA_reedMuller` reduces the
RM-LR's A-side alphabet from the dim-`m₁` Reed-Muller domain `𝒟₁ = ⟨F, m₁, d₁, d₁'⟩`
to the dim-`m₁·b₁` multilinear domain `𝒟₂ = ⟨F, m₁·b₁, m₁·b₁, d₂'⟩`, where the bit
budget is `b₁ = ⌈log₂(d₁+1)⌉ = Nat.clog 2 (d₁+1)` and the reduced decoding degree is
`d₂' = ⌊d₁'/d₁⌋ = d₁' / d₁`.  It carries three numeric obligations besides the gap;
the following three lemmas discharge them from the §12 parameter facts (which the §9.1
input provides as `powerReduction_gap`/`encodingDegree_gap`). -/

/-- §12 bit-budget fact (`hbit`): `d₁ < 2^{⌈log₂(d₁+1)⌉}`.  The bit budget covers all
degree-`≤ d₁` exponents. -/
theorem powerReduction_bit_budget (d₁ : ℕ) : d₁ < 2 ^ Nat.clog 2 (d₁ + 1) := by
  have h := (Nat.clog_le_iff_le_pow (b := 2) (by norm_num)
    (x := d₁ + 1) (y := Nat.clog 2 (d₁ + 1))).1 le_rfl
  omega

/-- §12 lower-bound fact: `2^{⌈log₂(d₁+1)⌉ - 1} ≤ d₁` for `d₁ ≥ 1`.  The half-budget
underestimates the degree, so the decoding-degree gap survives the lift. -/
theorem powerReduction_half_budget_le (d₁ : ℕ) (hd₁ : 1 ≤ d₁) :
    2 ^ (Nat.clog 2 (d₁ + 1) - 1) ≤ d₁ := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := d₁ + 1) (by omega)
  rw [Nat.pred_eq_sub_one] at h
  omega

/-- §12 decoding-degree fact (`hdeg`): `(d₁'/d₁) · 2^{⌈log₂(d₁+1)⌉ - 1} ≤ d₁'` for
`d₁ ≥ 1`.  Combines `(d₁'/d₁)·d₁ ≤ d₁'` with the half-budget bound `2^{b₁-1} ≤ d₁`. -/
theorem powerReduction_decodingDegree_gap (d₁ d₁' : ℕ) (hd₁ : 1 ≤ d₁) :
    (d₁' / d₁) * 2 ^ (Nat.clog 2 (d₁ + 1) - 1) ≤ d₁' := by
  calc (d₁' / d₁) * 2 ^ (Nat.clog 2 (d₁ + 1) - 1)
      ≤ (d₁' / d₁) * d₁ := Nat.mul_le_mul_left _ (powerReduction_half_budget_le d₁ hd₁)
    _ ≤ d₁' := Nat.div_mul_le_self _ _

/--
Target/profile update associated with Lemma 8.4(1) of the paper.
The algorithm's target profile is replaced by `powerReductionTarget`, preserving
its fixed alphabet, size, degrees, and quality.

This updates only the profile; it does not perform the Section 12 polynomial substitution.
The separate `substSigmaA_rmLeftReader` lift below materializes the reduced fixed alphabet.
-/
theorem lemma84_powerReduction (input : Lemma84PowerReductionInput) :
    Nonempty (Lemma84PowerReductionOutput input) :=
  ⟨{ algorithm := { input.algorithm with
        target := powerReductionTarget input.algorithm.target input.gap_condition
          input.target_dimension_pos }
     sourceDomain_eq := rfl, source_eq := rfl
     targetDomain_eq := rfl, sigmaAFixed_eq := rfl
     leftEvalValueEquiv_heq := HEq.rfl
     leftProjEncode_heq := HEq.rfl
     tupleArity_eq := rfl, tupleCount_eq := rfl
     target_fieldCard_eq := rfl, target_dimension_eq := rfl, target_encodingDegree_eq := rfl
     target_decodingDegree_eq := rfl, size_eq := rfl, degLeft_eq := rfl, degRight_eq := rfl
     block_bound := block_bound_witness _ _ _ _, quality_eq := rfl }⟩

/-- The §12 decoding pullback `powerReductionφdec` acts on the underlying evaluation
table by precomposition with the point embedding `φPoint`: `(φdec σ).1 p = σ.1 (φPoint p)`.
Definitional (`powerReductionφdec g = ⟨fun x => g.1 (φPoint x), …⟩`), recorded for the
dim-4b RM-LR alphabet-substitution point transports. -/
theorem powerReductionφdec_apply {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁')
    (σ : (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂).Decoded)
    (p : (reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁).Point) :
    (PCP.MRTwoQuery.PowerReduction.powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ).1 p
      = σ.1 (PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁ p) := rfl

/-- The transported §12 decoding pullback (`(decodedEquivOfEq hSigma).symm ∘ φdec`, the
per-tuple `φdec` of `substSigmaA_reedMuller`) reads the underlying evaluation table by
precomposition with `φPoint ∘ pointEquivOfEq hSigma`.  Reduces to `rfl` after `subst hSigma`;
this is the single identity behind all the dim-4b RM-LR point transports. -/
theorem powerReductionφdec_transported_apply {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (S : FunctionDomain) (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (b₁ d₂' : ℕ) (hd₂ : m₁ * b₁ ≤ d₂')
    (hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁')
    (hSigma : S = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (σ : (reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂).Decoded) (p : S.Point) :
    ((FunctionDomain.decodedEquivOfEq hSigma).symm
        (PCP.MRTwoQuery.PowerReduction.powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ)).1 p
      = (FunctionDomain.valueEquivOfEq hSigma).symm
          (σ.1 (PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
            (FunctionDomain.pointEquivOfEq hSigma p))) := by
  subst hSigma; rfl

/-- **§12 dim-4b RM-LR alphabet substitution lift (Lemma 8.4(1)).**

Given an RM-LR construction algorithm `A` whose fixed A-side alphabet `Σ_A` is the dim-`m₁`
Reed-Muller domain `𝒟₁ = ⟨F, m₁, d₁, d₁'⟩` (`hSigmaFixed`), produce the RM-LR whose A-side
alphabet is the power-reduced multilinear domain `𝒟₂ = ⟨F, m₁·b₁, m₁·b₁, ⌊d₁'/d₁⌋⟩`
(`b₁ = ⌈log₂(d₁+1)⌉`), with the same graphs, degrees, size and quality.  Each per-tuple
instance is the §12 substitution `substSigmaA_reedMuller`; the Def-7.5(4)/(5) query points
are transported by `φPoint ∘ pointEquivOfEq` (`powerReductionφdec_transported_apply`).

This materializes the reduced alphabet `𝒟₂` (dim-`m₁·b₁`), as Def 7.5 requires, unlike the
profile-only `target` update of `lemma84_powerReduction`, which leaves `Σ_A` at the dim-`m₁`
value. -/
noncomputable def substSigmaA_rmLeftReader
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    RMLeftReaderConstructionAlgorithm :=
  let b₁ := Nat.clog 2 (d₁ + 1)
  let d₂' := d₁' / d₁
  let new := reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂
  let hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁' := powerReduction_decodingDegree_gap d₁ d₁' hd₁
  let hbit : d₁ < 2 ^ b₁ := powerReduction_bit_budget d₁
  -- Per-tuple `Σ_A = 𝒟₁` equality from the fixed-alphabet equality.
  let hSigma : ∀ tuple, (A.instanceOf tuple).SigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁ :=
    fun tuple => (A.output_sigmaA_eq tuple).trans hSigmaFixed
  -- The per-tuple substituted instance and its (definitional) transported φdec.
  let inst : ∀ tuple, LeftTargetReaderLDRC A.sourceDomain A.targetDomain
      A.tupleArity A.tupleCount tuple :=
    fun tuple => PCP.MRTwoQuery.PowerReduction.substSigmaA_reedMuller
      (A.instanceOf tuple) m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg hbit (hSigma tuple)
  -- The transported φdec that `inst` precomposes its `sat`/`proj`/`eval` with.
  let φdecT : ∀ tuple, new.Decoded → (A.instanceOf tuple).SigmaA.Decoded :=
    fun tuple σ => (FunctionDomain.decodedEquivOfEq (hSigma tuple)).symm
      (PCP.MRTwoQuery.PowerReduction.powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ)
  { sourceDomain := A.sourceDomain
    targetDomain := A.targetDomain
    source := A.source
    target := powerReductionTarget A.target target_gap target_dimension_pos
    tupleArity := A.tupleArity
    tupleCount := A.tupleCount
    params := A.params
    quality := A.quality
    soundnessConstant := A.soundnessConstant
    soundnessConstant_pos := A.soundnessConstant_pos
    instanceOf := inst
    leftUniform :=
      { A := A.leftUniform.A
        B := A.leftUniform.B
        Omega := A.leftUniform.Omega
        fintypeA := A.leftUniform.fintypeA
        fintypeB := A.leftUniform.fintypeB
        fintypeOmega := A.leftUniform.fintypeOmega
        decEqA := A.leftUniform.decEqA
        decEqB := A.leftUniform.decEqB
        decEqOmega := A.leftUniform.decEqOmega
        aEquiv := fun tuple => A.leftUniform.aEquiv tuple
        bEquiv := fun tuple => A.leftUniform.bEquiv tuple
        labelEquiv := fun tuple => A.leftUniform.labelEquiv tuple
        proj := fun tuple a σ ξ => A.leftUniform.proj tuple a (φdecT tuple σ) ξ
        proj_uniform := fun tuple a σ ξ => A.leftUniform.proj_uniform tuple a (φdecT tuple σ) ξ }
    sigmaAFixed := new
    output_sigmaA_eq := fun tuple => rfl
    output_sat_trivial := fun tuple a σ => A.output_sat_trivial tuple a (φdecT tuple σ)
    leftEvalPoints := fun tuple a j =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftEvalPoints tuple a j))
    leftEvalValueEquiv := fun tuple =>
      (FunctionDomain.valueEquivOfEq (hSigma tuple)).symm.trans (A.leftEvalValueEquiv tuple)
    eval_leftEvalPoints := by
      intro tuple a σ j
      rw [show (inst tuple).evalGraph.eval a σ j
            = (A.instanceOf tuple).evalGraph.eval a (φdecT tuple σ) j from rfl,
          A.eval_leftEvalPoints tuple a (φdecT tuple σ) j]
      show A.leftEvalValueEquiv tuple ((φdecT tuple σ).1 (A.leftEvalPoints tuple a j))
        = (A.leftEvalValueEquiv tuple)
            ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm _)
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftEvalPoints tuple a j)
    leftProjPoints := fun tuple a ξ =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftProjPoints tuple a ξ))
    leftProjEncode := fun tuple v =>
      A.leftProjEncode tuple ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm v)
    proj_leftProjValue := by
      intro tuple a σ ξ
      rw [show (inst tuple).evalGraph.graph.proj a σ ξ
            = (A.instanceOf tuple).evalGraph.graph.proj a (φdecT tuple σ) ξ from rfl,
          A.proj_leftProjValue tuple a (φdecT tuple σ) ξ]
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftProjPoints tuple a ξ)
    output_quality_eq := fun tuple => A.output_quality_eq tuple
    output_size_le := fun tuple => A.output_size_le tuple
    output_leftDegree_eq := fun tuple a => A.output_leftDegree_eq tuple a
    output_rightDegree_eq := fun tuple b => A.output_rightDegree_eq tuple b
    output_soundnessConstant_le := fun tuple => A.output_soundnessConstant_le tuple }

/-- Precomposing an equiv `e : E.Value ≃ V` with the value-transport `(valueEquivOfEq h).symm`
(`h : D = E`) is HEq-identity: `(valueEquivOfEq h).symm.trans e ≍ e`.  This is exactly the factor
the dim-4b alphabet-materialization lift inserts into `leftEvalValueEquiv`. -/
theorem valueEquivOfEq_symm_trans_heq {D E : FunctionDomain} {V : Type}
    (h : D = E) (e : D.Value ≃ V) :
    HEq ((FunctionDomain.valueEquivOfEq h).symm.trans e) e := by
  subst h; rfl

/-- Precomposing a map `e : D.Value → T` with the value-transport `(valueEquivOfEq h).symm`
(`h : D = E`) is HEq-identity: `(fun v => e ((valueEquivOfEq h).symm v)) ≍ e`.  This is the
`leftProjEncode` analogue of `valueEquivOfEq_symm_trans_heq`. -/
theorem valueEquivOfEq_symm_precomp_heq {D E : FunctionDomain} {T : Type}
    (h : D = E) (e : D.Value → T) :
    HEq (fun v => e ((FunctionDomain.valueEquivOfEq h).symm v)) e := by
  subst h; rfl

/-- The lift's `sigmaAFixed` is the materialized dim-`m₁·b₁` Reed-Muller domain `new` by `rfl`. -/
theorem substSigmaA_rmLeftReader_sigmaAFixed
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sigmaAFixed =
      reedMullerFunctionDomain F (m₁ * Nat.clog 2 (d₁ + 1)) (m₁ * Nat.clog 2 (d₁ + 1))
        (d₁' / d₁) hd₂ := rfl

/-- The lift preserves `sourceDomain`, `target`, `quality`, `source`, `targetDomain`,
`tupleArity`, `tupleCount` by `rfl`. -/
theorem substSigmaA_rmLeftReader_sourceDomain
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sourceDomain = A.sourceDomain := rfl

/-- The lift's `leftEvalValueEquiv` whole-function is HEq to the input's: the lift gains a
`(valueEquivOfEq (hSigma tuple)).symm` factor (RM-domain → RM-domain, value `𝔽` on both sides),
which is HEq-identity, so the per-tuple equiv is HEq to `A.leftEvalValueEquiv tuple`.  The
tuple-domain type is identical (`sourceDomain`/`tupleArity`/`tupleCount` are preserved by `rfl`),
so `Function.hfunext` reduces this to the per-tuple `valueEquivOfEq_symm_trans_heq`. -/
theorem substSigmaA_rmLeftReader_leftEvalValueEquiv_heq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    HEq
      (fun tuple => (substSigmaA_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftEvalValueEquiv tuple)
      (fun tuple => A.leftEvalValueEquiv tuple) := by
  refine Function.hfunext rfl (fun a a' ha => ?_)
  cases (eq_of_heq ha)
  -- `lift.leftEvalValueEquiv a = (valueEquivOfEq (hSigma a)).symm.trans (A.leftEvalValueEquiv a)`.
  exact valueEquivOfEq_symm_trans_heq _ _

/-- The lift's `leftProjEncode` whole-function is HEq to the input's: the lift precomposes with the
HEq-identity value-transport `(valueEquivOfEq (hSigma tuple)).symm`. -/
theorem substSigmaA_rmLeftReader_leftProjEncode_heq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    HEq
      (fun tuple => (substSigmaA_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftProjEncode tuple)
      (fun tuple => A.leftProjEncode tuple) := by
  refine Function.hfunext rfl (fun a a' ha => ?_)
  cases (eq_of_heq ha)
  -- `lift.leftProjEncode a = fun v => A.leftProjEncode a ((valueEquivOfEq (hSigma a)).symm v)` (rfl).
  show HEq (fun v => A.leftProjEncode a
      ((FunctionDomain.valueEquivOfEq ((A.output_sigmaA_eq a).trans hSigmaFixed)).symm v))
    (A.leftProjEncode a)
  exact valueEquivOfEq_symm_precomp_heq _ _

/-! ### §9.1 (balanced) dim-4b max-degree alphabet-materialization lift

The max-degree analogue of `substSigmaA_rmLeftReader`.  The balanced Construction-2 Lemma 8.2
construction outputs a `MaxDegreeRMLeftReaderConstructionAlgorithm` (tuple-dependent right
degrees) together with a `UniformEdgeStructure` witness.  The balanced §9.1 path needs the same
dim-4b alphabet-materialization lift (`substSigmaA_reedMuller`) as the exact path, but for
max-degree algorithms, carrying the `UniformEdgeStructure` edge carrier through the substitution.

The §12 substitution `LeftTargetReaderLDRC.substSigmaA` leaves the underlying
`evalGraph.graph.{A,B,Edge,Omega,left,right,leftDegreeAt,rightDegreeAt}` unchanged; it only
replaces `SigmaA`/`sat`/`proj`/`eval`.  Hence the tuple-dependent right-degree profile, the
edge carrier, and the `UniformEdgeStructure.edgeEquiv` all carry over verbatim (by `rfl`/defeq),
and the Def-7.5(4)/(5) point transports are exactly those of the right-regular version. -/

/-- **§12 dim-4b max-degree RM-LR alphabet substitution lift (Lemma 8.4(1)).**

The max-degree analogue of `substSigmaA_rmLeftReader`.  Given a max-degree RM-LR construction
algorithm `A` whose fixed A-side alphabet `Σ_A` is the dim-`m₁` Reed-Muller domain
`𝒟₁ = ⟨F, m₁, d₁, d₁'⟩` (`hSigmaFixed`), produce the max-degree RM-LR whose A-side alphabet
is the power-reduced multilinear domain `𝒟₂ = ⟨F, m₁·b₁, m₁·b₁, ⌊d₁'/d₁⌋⟩`, with the same
graphs (hence same tuple-dependent right-degree profile and edge carrier), degrees, size and
quality.  Each per-tuple instance is the §12 substitution `substSigmaA_reedMuller`; the
Def-7.5(4)/(5) query points are transported by `φPoint ∘ pointEquivOfEq`.

This is the lift used by the balanced §9.1 construction: it materializes the reduced
alphabet `𝒟₂` (dim-`m₁·b₁`), as Def 7.5 requires, for max-degree algorithms. -/
noncomputable def substSigmaA_maxDegree_rmLeftReader
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    MaxDegreeRMLeftReaderConstructionAlgorithm :=
  let b₁ := Nat.clog 2 (d₁ + 1)
  let d₂' := d₁' / d₁
  let new := reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂
  let hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁' := powerReduction_decodingDegree_gap d₁ d₁' hd₁
  let hbit : d₁ < 2 ^ b₁ := powerReduction_bit_budget d₁
  -- Per-tuple `Σ_A = 𝒟₁` equality from the fixed-alphabet equality.
  let hSigma : ∀ tuple, (A.instanceOf tuple).SigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁ :=
    fun tuple => (A.output_sigmaA_eq tuple).trans hSigmaFixed
  -- The per-tuple substituted instance and its (definitional) transported φdec.
  let inst : ∀ tuple, LeftTargetReaderLDRC A.sourceDomain A.targetDomain
      A.tupleArity A.tupleCount tuple :=
    fun tuple => PCP.MRTwoQuery.PowerReduction.substSigmaA_reedMuller
      (A.instanceOf tuple) m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg hbit (hSigma tuple)
  -- The transported φdec that `inst` precomposes its `sat`/`proj`/`eval` with.
  let φdecT : ∀ tuple, new.Decoded → (A.instanceOf tuple).SigmaA.Decoded :=
    fun tuple σ => (FunctionDomain.decodedEquivOfEq (hSigma tuple)).symm
      (PCP.MRTwoQuery.PowerReduction.powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ)
  { sourceDomain := A.sourceDomain
    targetDomain := A.targetDomain
    source := A.source
    target := powerReductionTarget A.target target_gap target_dimension_pos
    tupleArity := A.tupleArity
    tupleCount := A.tupleCount
    params := A.params
    quality := A.quality
    soundnessConstant := A.soundnessConstant
    soundnessConstant_pos := A.soundnessConstant_pos
    instanceOf := inst
    leftUniform :=
      { A := A.leftUniform.A
        B := A.leftUniform.B
        Omega := A.leftUniform.Omega
        fintypeA := A.leftUniform.fintypeA
        fintypeB := A.leftUniform.fintypeB
        fintypeOmega := A.leftUniform.fintypeOmega
        decEqA := A.leftUniform.decEqA
        decEqB := A.leftUniform.decEqB
        decEqOmega := A.leftUniform.decEqOmega
        aEquiv := fun tuple => A.leftUniform.aEquiv tuple
        bEquiv := fun tuple => A.leftUniform.bEquiv tuple
        labelEquiv := fun tuple => A.leftUniform.labelEquiv tuple
        proj := fun tuple a σ ξ => A.leftUniform.proj tuple a (φdecT tuple σ) ξ
        proj_uniform := fun tuple a σ ξ => A.leftUniform.proj_uniform tuple a (φdecT tuple σ) ξ }
    sigmaAFixed := new
    output_sigmaA_eq := fun tuple => rfl
    output_sat_trivial := fun tuple a σ => A.output_sat_trivial tuple a (φdecT tuple σ)
    leftEvalPoints := fun tuple a j =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftEvalPoints tuple a j))
    leftEvalValueEquiv := fun tuple =>
      (FunctionDomain.valueEquivOfEq (hSigma tuple)).symm.trans (A.leftEvalValueEquiv tuple)
    eval_leftEvalPoints := by
      intro tuple a σ j
      rw [show (inst tuple).evalGraph.eval a σ j
            = (A.instanceOf tuple).evalGraph.eval a (φdecT tuple σ) j from rfl,
          A.eval_leftEvalPoints tuple a (φdecT tuple σ) j]
      show A.leftEvalValueEquiv tuple ((φdecT tuple σ).1 (A.leftEvalPoints tuple a j))
        = (A.leftEvalValueEquiv tuple)
            ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm _)
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftEvalPoints tuple a j)
    leftProjPoints := fun tuple a ξ =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftProjPoints tuple a ξ))
    leftProjEncode := fun tuple v =>
      A.leftProjEncode tuple ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm v)
    proj_leftProjValue := by
      intro tuple a σ ξ
      rw [show (inst tuple).evalGraph.graph.proj a σ ξ
            = (A.instanceOf tuple).evalGraph.graph.proj a (φdecT tuple σ) ξ from rfl,
          A.proj_leftProjValue tuple a (φdecT tuple σ) ξ]
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftProjPoints tuple a ξ)
    -- The right-degree profile and edge carrier are unchanged by the substitution:
    -- `substSigmaA` leaves `evalGraph.graph.{B,Edge,rightDegreeAt}` intact, so the
    -- tuple-dependent profile and `output_rightDegree_profile` law carry over by defeq.
    rightDegreeProfile := fun tuple b => A.rightDegreeProfile tuple b
    rightDegreeProfile_le := fun tuple b => A.rightDegreeProfile_le tuple b
    output_quality_eq := fun tuple => A.output_quality_eq tuple
    output_size_le := fun tuple => A.output_size_le tuple
    output_leftDegree_eq := fun tuple a => A.output_leftDegree_eq tuple a
    output_rightDegree_profile := fun tuple b => A.output_rightDegree_profile tuple b
    output_soundnessConstant_le := fun tuple => A.output_soundnessConstant_le tuple }

/-- The max-degree lift transports a `UniformEdgeStructure` for the input algorithm to one for
the lifted algorithm.  The §12 substitution leaves `evalGraph.graph.Edge` unchanged, so the
per-tuple edge equivalence `(instanceOf tuple).evalGraph.graph.Edge ≃ Edge` carries over by
defeq. -/
noncomputable def substSigmaA_maxDegree_rmLeftReader_uniformEdge
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (edge : MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure A)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    MaxDegreeRMLeftReaderConstructionAlgorithm.UniformEdgeStructure
      (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos) where
  Edge := edge.Edge
  fintypeEdge := edge.fintypeEdge
  decEqEdge := edge.decEqEdge
  edgeEquiv := fun tuple => edge.edgeEquiv tuple

/-- The max-degree lift's `sigmaAFixed` is the materialized dim-`m₁·b₁` Reed-Muller domain by
`rfl`. -/
theorem substSigmaA_maxDegree_rmLeftReader_sigmaAFixed
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sigmaAFixed =
      reedMullerFunctionDomain F (m₁ * Nat.clog 2 (d₁ + 1)) (m₁ * Nat.clog 2 (d₁ + 1))
        (d₁' / d₁) hd₂ := rfl

/-- The max-degree lift preserves `sourceDomain` by `rfl`. -/
theorem substSigmaA_maxDegree_rmLeftReader_sourceDomain
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sourceDomain = A.sourceDomain := rfl

/-- The max-degree lift preserves `targetDomain` by `rfl`. -/
theorem substSigmaA_maxDegree_rmLeftReader_targetDomain
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).targetDomain = A.targetDomain := rfl

/-- The max-degree lift preserves `quality` by `rfl` (the lift copies `quality := A.quality`),
so the deltaMin chain is unchanged, as on the exact path. -/
theorem substSigmaA_maxDegree_rmLeftReader_quality
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).quality = A.quality := rfl

/-- The max-degree lift's `leftEvalValueEquiv` whole-function is HEq to the input's: the lift
gains a `(valueEquivOfEq (hSigma tuple)).symm` factor (RM-domain → RM-domain, value `𝔽` on both
sides), which is HEq-identity.  Analogue of `substSigmaA_rmLeftReader_leftEvalValueEquiv_heq`. -/
theorem substSigmaA_maxDegree_rmLeftReader_leftEvalValueEquiv_heq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    HEq
      (fun tuple => (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂
        target_gap target_dimension_pos).leftEvalValueEquiv tuple)
      (fun tuple => A.leftEvalValueEquiv tuple) := by
  refine Function.hfunext rfl (fun a a' ha => ?_)
  cases (eq_of_heq ha)
  exact valueEquivOfEq_symm_trans_heq _ _

/-- The max-degree lift's `leftProjEncode` whole-function is HEq to the input's: the lift
precomposes with the HEq-identity value-transport `(valueEquivOfEq (hSigma tuple)).symm`.
Analogue of `substSigmaA_rmLeftReader_leftProjEncode_heq`. -/
theorem substSigmaA_maxDegree_rmLeftReader_leftProjEncode_heq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : MaxDegreeRMLeftReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.sigmaAFixed = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    HEq
      (fun tuple => (substSigmaA_maxDegree_rmLeftReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂
        target_gap target_dimension_pos).leftProjEncode tuple)
      (fun tuple => A.leftProjEncode tuple) := by
  refine Function.hfunext rfl (fun a a' ha => ?_)
  cases (eq_of_heq ha)
  show HEq (fun v => A.leftProjEncode a
      ((FunctionDomain.valueEquivOfEq ((A.output_sigmaA_eq a).trans hSigmaFixed)).symm v))
    (A.leftProjEncode a)
  exact valueEquivOfEq_symm_precomp_heq _ _

/-! ### §9.2 inner dim-m̃ alphabet-materialization lift

The RM-LPR (point-reader) analogue of `substSigmaA_rmLeftReader`.  See
`substSigmaA_rmLeftPointReader` below; these are the transport-cancellation helpers it needs to
carry the per-tuple `uniform.sigmaAEquiv`/`sigmaAEncodedEquiv` (which the inner
`RMLeftPointReaderUniformStructure` couples to `sigmaA`, unlike the outer LR's algebra-level
`output_sigmaA_eq`) through the §12 substitution to a *tuple-independent* fixed transport. -/

/-- Transport cancellation (decoded): transporting back along `h₁.trans h₂` then forward along `h₁`
collapses to the single backward transport along `h₂`.  This is the identity that makes the
inner lift's per-tuple `sigmaAEquiv ∘ φdecPer` reduce to the tuple-independent `φdecFixed`. -/
theorem decodedEquivOfEq_trans_symm_cancel {X Y Z : FunctionDomain}
    (h₁ : X = Y) (h₂ : Y = Z) (w : Z.Decoded) :
    FunctionDomain.decodedEquivOfEq h₁
        ((FunctionDomain.decodedEquivOfEq (h₁.trans h₂)).symm w)
      = (FunctionDomain.decodedEquivOfEq h₂).symm w := by
  subst h₁; subst h₂; rfl

/-- Transport cancellation (encoded): the encoded-message analogue of
`decodedEquivOfEq_trans_symm_cancel`. -/
theorem encodedEquivOfEq_trans_symm_cancel {X Y Z : FunctionDomain}
    (h₁ : X = Y) (h₂ : Y = Z) (w : Z.Encoded) :
    FunctionDomain.encodedEquivOfEq h₁
        ((FunctionDomain.encodedEquivOfEq (h₁.trans h₂)).symm w)
      = (FunctionDomain.encodedEquivOfEq h₂).symm w := by
  subst h₁; subst h₂; rfl

open PCP.MRTwoQuery.PowerReduction in
/-- **§9.2 inner dim-m̃ RM-LPR alphabet-materialization lift (Lemma 8.4(2)).**

The point-reader analogue of `substSigmaA_rmLeftReader`.  Given an RM-LPR construction algorithm
`A` whose fixed A-side alphabet `uniform.sigmaA` is the dim-`m₁` Reed-Muller domain
`𝒟₁ = ⟨F, m₁, d₁, d₁'⟩` (`hSigmaFixed`), produce the RM-LPR whose A-side alphabet is the
power-reduced multilinear domain `𝒟₂ = ⟨F, m₁·b₁, m₁·b₁, ⌊d₁'/d₁⌋⟩`, with the same graphs,
degrees, size and quality.  Each per-tuple instance is `substSigmaA_reedMuller_point`; the
point-evaluation data is carried verbatim and the Def-7.5(4)/(5) + Def-7.6(2) transports are
proved.  The per-tuple `uniform` alphabet equivalences collapse to a *tuple-independent* fixed
transport `φdecFixed`/`φencFixed` via `decodedEquivOfEq_trans_symm_cancel`. -/
noncomputable def substSigmaA_rmLeftPointReader
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftPointReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    RMLeftPointReaderConstructionAlgorithm := by
  classical
  let b₁ := Nat.clog 2 (d₁ + 1)
  let d₂' := d₁' / d₁
  let new := reedMullerFunctionDomain F (m₁ * b₁) (m₁ * b₁) d₂' hd₂
  let hdeg : d₂' * 2 ^ (b₁ - 1) ≤ d₁' := powerReduction_decodingDegree_gap d₁ d₁' hd₁
  let hbit : d₁ < 2 ^ b₁ := powerReduction_bit_budget d₁
  -- `hSigmaU` is the uniform-alphabet equality; `hSigma tuple` the per-tuple one.
  let hSigmaU : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁ := hSigmaFixed
  let hSigma : ∀ tuple, (A.instanceOf tuple).SigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁ :=
    fun tuple => (A.output_sigmaA_eq tuple).trans hSigmaFixed
  -- Per-tuple substituted instance.
  let inst : ∀ tuple, LeftPointReaderLDRC A.sourceDomain A.targetDomain
      A.tupleArity A.tupleCount tuple :=
    fun tuple => substSigmaA_reedMuller_point
      (A.instanceOf tuple) m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg hbit (hSigma tuple)
  -- The per-tuple transported φdec it precomposes with.
  let φdecT : ∀ tuple, new.Decoded → (A.instanceOf tuple).SigmaA.Decoded :=
    fun tuple σ => (FunctionDomain.decodedEquivOfEq (hSigma tuple)).symm
      (powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ)
  -- The fixed (tuple-independent) transports through the uniform alphabet equality.
  let φdecFixed : new.Decoded → A.uniform.sigmaA.Decoded :=
    fun σ => (FunctionDomain.decodedEquivOfEq hSigmaU).symm
      (powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ)
  let φencFixed : A.uniform.sigmaA.Encoded → new.Encoded :=
    fun g => powerReductionφenc m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂
      (FunctionDomain.encodedEquivOfEq hSigmaU g)
  exact
  { sourceDomain := A.sourceDomain
    targetDomain := A.targetDomain
    source := A.source
    target := powerReductionTarget A.target target_gap target_dimension_pos
    tupleArity := A.tupleArity
    tupleCount := A.tupleCount
    params := A.params
    quality := A.quality
    instanceOf := inst
    uniform :=
      { sigmaA := new
        A := A.uniform.A
        B := A.uniform.B
        Omega := A.uniform.Omega
        fintypeA := A.uniform.fintypeA
        fintypeB := A.uniform.fintypeB
        fintypeOmega := A.uniform.fintypeOmega
        decEqA := A.uniform.decEqA
        decEqB := A.uniform.decEqB
        decEqOmega := A.uniform.decEqOmega
        aEquiv := fun tuple => A.uniform.aEquiv tuple
        bEquiv := fun tuple => A.uniform.bEquiv tuple
        sigmaAEquiv := fun _tuple => Equiv.refl new.Decoded
        sigmaAEncodedEquiv := fun _tuple => Equiv.refl new.Encoded
        sigmaAEncodedEquiv_decoded := fun _tuple σ => rfl
        labelEquiv := fun tuple => A.uniform.labelEquiv tuple
        pointAssoc := A.uniform.pointAssoc
        pointAssoc_uniform := fun tuple b => A.uniform.pointAssoc_uniform tuple b
        proj := fun a σ ξ => A.uniform.proj a (φdecFixed σ) ξ
        proj_uniform := by
          intro tuple a σ ξ
          -- LHS reduces to `A`'s proj precomposed with `φdecT`, then `A.proj_uniform`.
          show (A.instanceOf tuple).evalGraph.base.graph.proj a (φdecT tuple σ) ξ
            = A.uniform.proj (A.uniform.aEquiv tuple a) (φdecFixed σ)
                (A.uniform.labelEquiv tuple ξ)
          rw [A.uniform.proj_uniform tuple a (φdecT tuple σ) ξ]
          -- `A.sigmaAEquiv tuple (φdecT tuple σ) = φdecFixed σ` by transport cancellation.
          congr 1
          rw [← A.output_sigmaA_transport_uniform tuple]
          show FunctionDomain.decodedEquivOfEq (A.output_sigmaA_eq tuple)
              ((FunctionDomain.decodedEquivOfEq (hSigma tuple)).symm
                (powerReductionφdec m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg σ))
            = φdecFixed σ
          exact decodedEquivOfEq_trans_symm_cancel (A.output_sigmaA_eq tuple) hSigmaU _ }
    output_sigmaA_eq := fun tuple => rfl
    output_sigmaA_transport_uniform := fun tuple σ => rfl
    output_sat_trivial := fun tuple a σ => A.output_sat_trivial tuple a (φdecT tuple σ)
    soundnessConstant := A.soundnessConstant
    soundnessConstant_nonneg := A.soundnessConstant_nonneg
    output_soundnessConstant_le := fun tuple => A.output_soundnessConstant_le tuple
    sourcePointNonempty := A.sourcePointNonempty
    sourceDecodedNonempty := A.sourceDecodedNonempty
    uniformANonempty := A.uniformANonempty
    sourceCodeRelativeDistance := A.sourceCodeRelativeDistance
    sourceCodeRelativeDistance_nonneg := A.sourceCodeRelativeDistance_nonneg
    sourceCodeRelativeDistance_le := A.sourceCodeRelativeDistance_le
    source_code_relative_distance := A.source_code_relative_distance
    pointAssociationMultiplicity := A.pointAssociationMultiplicity
    pointAssociationMultiplicity_pos := A.pointAssociationMultiplicity_pos
    output_pointAssociation_regular := fun tuple p => A.output_pointAssociation_regular tuple p
    output_quality_eq := fun tuple => A.output_quality_eq tuple
    output_size_le := fun tuple => A.output_size_le tuple
    output_leftDegree_eq := fun tuple a => A.output_leftDegree_eq tuple a
    output_rightDegree_eq := fun tuple b => A.output_rightDegree_eq tuple b
    leftEvalPoints := fun tuple a j =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftEvalPoints tuple a j))
    leftEvalValueEquiv := fun tuple =>
      (FunctionDomain.valueEquivOfEq (hSigma tuple)).symm.trans (A.leftEvalValueEquiv tuple)
    eval_leftEvalPoints := by
      intro tuple a σ j
      rw [show (inst tuple).evalGraph.base.eval a σ j
            = (A.instanceOf tuple).evalGraph.base.eval a (φdecT tuple σ) j from rfl,
          A.eval_leftEvalPoints tuple a (φdecT tuple σ) j]
      show A.leftEvalValueEquiv tuple ((φdecT tuple σ).1 (A.leftEvalPoints tuple a j))
        = (A.leftEvalValueEquiv tuple)
            ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm _)
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftEvalPoints tuple a j)
    -- a-independence, inherited via `A.leftEvalPoints_aIndep`.
    leftEvalPoints_aIndep := by
      intro tuple a a' j
      show PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
          (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftEvalPoints tuple a j)) = _
      rw [A.leftEvalPoints_aIndep tuple a a' j]
    -- The lift's uniform value transport is the uniform
    -- `A.leftEvalValueEquiv_uniform` precomposed with the power-reduction value cast (the law
    -- uses `output_sigmaA_eq = rfl` + `FunctionDomain.valueEquivOfEq_symm_trans_factor` + `A`'s
    -- own uniform law).
    leftEvalValueEquiv_uniform :=
      (FunctionDomain.valueEquivOfEq hSigmaU).symm.trans A.leftEvalValueEquiv_uniform
    leftEvalValueEquiv_uniform_eq := by
      intro tuple
      show (FunctionDomain.valueEquivOfEq (rfl : new = new)).symm.trans
          ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm.trans (A.leftEvalValueEquiv tuple)) =
        (FunctionDomain.valueEquivOfEq hSigmaU).symm.trans A.leftEvalValueEquiv_uniform
      rw [show (hSigma tuple) = (A.output_sigmaA_eq tuple).trans hSigmaU from rfl,
        FunctionDomain.valueEquivOfEq_symm_trans_factor (A.output_sigmaA_eq tuple) hSigmaU
          (A.leftEvalValueEquiv tuple), A.leftEvalValueEquiv_uniform_eq tuple]
      rfl
    leftProjPoints := fun tuple a ξ =>
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ b₁
        (FunctionDomain.pointEquivOfEq (hSigma tuple) (A.leftProjPoints tuple a ξ))
    leftProjEncode := fun tuple v =>
      A.leftProjEncode tuple ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm v)
    proj_leftProjValue := by
      intro tuple a σ ξ
      rw [show (inst tuple).evalGraph.base.graph.proj a σ ξ
            = (A.instanceOf tuple).evalGraph.base.graph.proj a (φdecT tuple σ) ξ from rfl,
          A.proj_leftProjValue tuple a (φdecT tuple σ) ξ]
      congr 1
      exact powerReductionφdec_transported_apply ((A.instanceOf tuple).SigmaA)
        m₁ d₁ d₁' hdd₁ b₁ d₂' hd₂ hdeg
        (hSigma tuple) σ (A.leftProjPoints tuple a ξ)
    pointEvalValueExtract := fun tuple X =>
      FunctionDomain.valueEquivOfEq (hSigma tuple) (A.pointEvalValueExtract tuple X)
    evalPoint_pointEvalValue := by
      intro tuple b X
      rw [show (inst tuple).evalGraph.evalPoint b X
            = (A.instanceOf tuple).evalGraph.evalPoint b X from rfl,
          A.evalPoint_pointEvalValue tuple b X]
      -- RHS: `leftEvalValueEquiv = (valueEquivOfEq).symm.trans A.leftEvalValueEquiv`, and the
      -- lift's `pointEvalValueExtract` applies `valueEquivOfEq` forward, so the `.symm` cancels.
      show A.leftEvalValueEquiv tuple (A.pointEvalValueExtract tuple X)
        = (A.leftEvalValueEquiv tuple)
            ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm
              (FunctionDomain.valueEquivOfEq (hSigma tuple) (A.pointEvalValueExtract tuple X)))
      rw [Equiv.symm_apply_apply]
    pointEvalValueExtract_inj := by
      intro tuple X X' h
      apply A.pointEvalValueExtract_inj tuple
      exact (FunctionDomain.valueEquivOfEq (hSigma tuple)).injective h
    pointEvalValueExtract_leftProjEncode := by
      -- `pointEvalValueExtract (leftProjEncode v)`
      --   `= valueEquivOfEq hSigma`
      --     `(A.pointEvalValueExtract (A.leftProjEncode ((valueEquivOfEq hSigma).symm v)))`
      --   `= valueEquivOfEq hSigma ((valueEquivOfEq hSigma).symm v) = v`
      -- via `A.pointEvalValueExtract_leftProjEncode` and the equiv round-trip.
      intro tuple v
      show FunctionDomain.valueEquivOfEq (hSigma tuple)
          (A.pointEvalValueExtract tuple
            (A.leftProjEncode tuple ((FunctionDomain.valueEquivOfEq (hSigma tuple)).symm v))) = v
      rw [A.pointEvalValueExtract_leftProjEncode tuple]
      exact Equiv.apply_symm_apply _ v }

/-- The §12 RM-LPR lift's `leftEvalValueEquiv` whole-function is HEq to the input's: the lift
gains a precomposed `(valueEquivOfEq (hSigma tuple)).symm` factor, which is HEq-identity, so the
per-tuple equiv is HEq to `A.leftEvalValueEquiv tuple`.  Analogue of the RM-LR
`substSigmaA_rmLeftReader_leftEvalValueEquiv_heq`. -/
theorem substSigmaA_rmLeftPointReader_leftEvalValueEquiv_heq
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftPointReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension) :
    HEq
      (fun tuple => (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftEvalValueEquiv tuple)
      (fun tuple => A.leftEvalValueEquiv tuple) := by
  refine Function.hfunext rfl (fun a a' ha => ?_)
  cases (eq_of_heq ha)
  -- `lift.leftEvalValueEquiv a = (valueEquivOfEq (hSigma a)).symm.trans (A.leftEvalValueEquiv a)`.
  exact valueEquivOfEq_symm_trans_heq _ _

open PCP.MRTwoQuery.PowerReduction in
/-- **The §12 lift's `leftEvalPoints` are the `φPoint`-embedded base points.**
`substSigmaA_rmLeftPointReader` sets
`leftEvalPoints tuple a j =
φPoint m₁ b₁ (pointEquivOfEq (hSigma tuple) (A.leftEvalPoints tuple a j))`
with `b₁ = clog 2 (d₁+1)`, by `rfl`.  Stated so that the §10 coordinate-0 distinctness survives
the lift via `φPoint_pointEquivOfEq_coord0_ne`. -/
theorem substSigmaA_rmLeftPointReader_leftEvalPoints
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftPointReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension)
    (tuple : Fin A.tupleCount →
      Fin A.tupleArity →
      (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sourceDomain.Point)
    (a : ((substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
      target_dimension_pos).instanceOf tuple).evalGraph.base.graph.A)
    (j : Fin A.tupleArity) :
    (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftEvalPoints tuple a j =
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ (Nat.clog 2 (d₁ + 1))
        (FunctionDomain.pointEquivOfEq
          ((A.output_sigmaA_eq tuple).trans hSigmaFixed) (A.leftEvalPoints tuple a j)) :=
  rfl

open PCP.MRTwoQuery.PowerReduction in
/-- **The §12 lift's `leftProjPoints` are the `φPoint`-embedded base points.**  Analogue of
`substSigmaA_rmLeftPointReader_leftEvalPoints` for the Def-7.5(5) ancestor projection points,
`rfl`. -/
theorem substSigmaA_rmLeftPointReader_leftProjPoints
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : RMLeftPointReaderConstructionAlgorithm)
    (m₁ d₁ d₁' : ℕ) (hdd₁ : d₁ ≤ d₁') (hd₁ : 1 ≤ d₁)
    (hSigmaFixed : A.uniform.sigmaA = reedMullerFunctionDomain F m₁ d₁ d₁' hdd₁)
    (hd₂ : m₁ * Nat.clog 2 (d₁ + 1) ≤ d₁' / d₁)
    (target_gap : powerReductionTargetDimension A.target * A.target.encodingDegree ≤
      A.target.decodingDegree)
    (target_dimension_pos : 0 < A.target.dimension)
    (tuple : Fin A.tupleCount →
      Fin A.tupleArity →
      (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).sourceDomain.Point)
    (a : ((substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
      target_dimension_pos).instanceOf tuple).evalGraph.base.graph.A)
    (ξ : ((substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
      target_dimension_pos).instanceOf tuple).evalGraph.base.graph.Omega) :
    (substSigmaA_rmLeftPointReader A m₁ d₁ d₁' hdd₁ hd₁ hSigmaFixed hd₂ target_gap
        target_dimension_pos).leftProjPoints tuple a ξ =
      PCP.MRTwoQuery.PowerReduction.φPoint m₁ (Nat.clog 2 (d₁ + 1))
        (FunctionDomain.pointEquivOfEq
          ((A.output_sigmaA_eq tuple).trans hSigmaFixed) (A.leftProjPoints tuple a ξ)) :=
  rfl

/--
Lemma 8.4(1) of the paper, max-degree RM-LR power reduction.

This is the target-only Section-12 update for raw balanced-curve RM-LRs: the
tuple-dependent right-degree profile and tuple-uniform edge carrier are
preserved unchanged.
-/
theorem lemma84_powerReduction_maxDegree (input : Lemma84MaxDegreePowerReductionInput) :
    Nonempty (Lemma84MaxDegreePowerReductionOutput input) :=
  ⟨{ algorithm := { input.algorithm with
        target := powerReductionTarget input.algorithm.target input.gap_condition
          input.target_dimension_pos }
     edgeUniform :=
      { Edge := input.edgeUniform.Edge
        fintypeEdge := input.edgeUniform.fintypeEdge
        decEqEdge := input.edgeUniform.decEqEdge
        edgeEquiv := fun tuple => input.edgeUniform.edgeEquiv tuple }
     sourceDomain_eq := rfl, source_eq := rfl
     targetDomain_eq := rfl, sigmaAFixed_eq := rfl
     leftEvalValueEquiv_heq := HEq.rfl
     leftProjEncode_heq := HEq.rfl
     tupleArity_eq := rfl, tupleCount_eq := rfl
     target_fieldCard_eq := rfl, target_dimension_eq := rfl, target_encodingDegree_eq := rfl
     target_decodingDegree_eq := rfl, size_eq := rfl, degLeft_eq := rfl, degRight_eq := rfl
     block_bound := block_bound_witness _ _ _ _, quality_eq := rfl }⟩

/--
Lemma 8.4(2) of the paper, power reduction on RM-LPRs, preserving uniformity
in the point association.
-/
theorem lemma84_powerReduction_lpr (input : Lemma84PowerReductionLPRInput) :
    Nonempty (Lemma84PowerReductionLPROutput input) :=
  ⟨{ algorithm := { input.algorithm with
        target := powerReductionTarget input.algorithm.target input.gap_condition
          input.target_dimension_pos }
     sourceDomain_eq := rfl, uniformSigmaA_eq := rfl, source_eq := rfl
     tupleArity_eq := rfl, tupleCount_eq := rfl
     target_fieldCard_eq := rfl, target_dimension_eq := rfl, target_encodingDegree_eq := rfl
     target_decodingDegree_eq := rfl, size_eq := rfl, degLeft_eq := rfl, degRight_eq := rfl
     block_bound := block_bound_witness _ _ _ _, quality_eq := rfl }⟩

/--
Lemma 8.6(1) of the paper, switching sides: a right-regular RM-LR
construction algorithm is turned into an RM-RR construction algorithm with the
left and right degrees swapped, `block* = degright·block`, depth `1`, and
`δ_min* = √δ_min`, `l_max*(δ) = (1/δ)·l_max(δ²)`.

The proof is the Section 14.1 side-switching construction `lemma86Output` with the depth-1
tree-satisfiability constraint.
-/
theorem lemma86_switchingSides (input : Lemma86SwitchingSidesInput) :
    Nonempty (Lemma86SwitchingSidesOutput input) :=
  ⟨lemma86Output input⟩

/--
Lemma 8.6(2) of the paper, switching sides on RM-LPRs, producing RM-RPRs and
preserving uniformity in the point association.
-/
theorem lemma86_switchingSides_lpr (input : Lemma86SwitchingSidesLPRInput) :
    Nonempty (Lemma86SwitchingSidesLPROutput input) :=
  ⟨lemma86OutputLPR input⟩

/--
Lemma 8.7 of the paper.  This transforms a uniform Had-LR construction
algorithm on the associated Hadamard domain into a uniform RM-Hadamard LR
construction algorithm with the same structural parameters and quality.

This is the relabeling form (`lemma87Algorithm`); the faithful coefficient-vector /
Hadamard-concatenation form is
`lemma87_hadLeftReader_to_faithful_rmHadLeftReader_of_realization`.
-/
theorem lemma87_hadLeftReader_to_rmHadLeftReader
    (input : Lemma87HadToRMHadInput) :
    Nonempty (Lemma87HadToRMHadOutput input) :=
  ⟨{ algorithm := lemma87Algorithm input
     sourceDomain_eq := input.had_sourceDomain_eq
     source_eq := rfl, tupleArity_eq := rfl, tupleCount_eq := rfl
     rightAlphabet_card_eq := rfl
     uniformSigmaA_eq := rfl
     params_eq := rfl, quality_eq := rfl, soundnessConstant_eq := rfl }⟩

/--
Faithful input data for the §15 Lemma 8.7 transform.

Unlike the relabeling input `Lemma87HadToRMHadInput`, this records the two distinct
carriers that appear in the paper: the associated Hadamard coefficient domain
`𝕃^(Mτ)` used by Lemma 8.3, and the RM-Hadamard code domain `𝔽^w × 𝕃^τ` used by the
post-Lemma-8.7 RM ⋄ Had reader.  The proof obligation is the paper's coefficient-vector
map: an RM-Hadamard codeword evaluates at `(x,y)` by evaluating the associated Hadamard
message at the coefficient vector determined by `(x,y)`.
-/
structure Lemma87FaithfulHadToRMHadInput where
  F : Type
  L : Type
  [fieldF : Field F]
  [fieldL : Field L]
  [fintypeF : Fintype F]
  [fintypeL : Fintype L]
  [decEqF : DecidableEq F]
  [decEqL : DecidableEq L]
  sourceDomain : FunctionDomain
  source : RMHadamardDomainProfile
  hadAlgorithm : HadLRConstructionAlgorithm
  /-- The paper's fixed linear identification `𝔽 ↪ 𝕃^τ`. -/
  vecOf : F → (Fin source.extensionDegree → L)
  vecOf_injective : Function.Injective vecOf
  fieldCard_eq : Fintype.card F = source.rm.fieldCard
  subfieldCard_eq : Fintype.card L = source.subfieldCard
  had_fieldCard_eq : hadAlgorithm.source.fieldCard = source.subfieldCard
  had_dimension_eq : hadAlgorithm.source.dimension = rmHadAssociatedHadamardDimension source
  had_sourceDomain_eq :
    hadAlgorithm.sourceDomain = hadamardFunctionDomain L (rmHadAssociatedHadamardDimension source)
  sourceDomain_eq_code :
    sourceDomain =
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := F) (L := L) (τ := source.extensionDegree)
        source.rm.encodingDegree source.rm.decodingDegree source.rm.dimension
        source.rm.encodingDegree_le_decodingDegree vecOf

/--
Concrete §15 realization data for the faithful Lemma 8.7 transport.

The structural Lemma 8.7 input records the two source carriers, but the
coefficient-vector proof also needs the paper's field-extension algebra,
the `𝕃`-basis identifying `𝔽` with `𝕃^τ`, and a linear coordinate system for
the associated Hadamard coefficient domain.  These are exactly the pieces used
by `Section15EncodeMaps`/`Section18ConcreteInnerRMHad` to turn a Hadamard
candidate over `𝕃^(Mτ)` into a degree-bounded RM-Hadamard codeword over
`𝔽^w × 𝕃^τ`.
-/
structure Lemma87FaithfulSection15Realization
    (input : Lemma87FaithfulHadToRMHadInput) where
  algebraLF :
    (letI := input.fieldF
     letI := input.fieldL
     Algebra input.L input.F)
  basis :
    (letI := input.fieldF
     letI := input.fieldL
     letI := algebraLF
     Module.Basis (Fin input.source.extensionDegree) input.L input.F)
  vecOf_eq_basis :
    (letI := input.fieldF
     letI := input.fieldL
     letI := algebraLF
    input.vecOf = RMHadTransportAlgebra.basisVec basis
    )
  coefficientCoord :
    (letI := input.fieldL
    (Fin (rmHadAssociatedHadamardDimension input.source) → input.L) ≃ₗ[input.L]
      (RMHadTransportAlgebra.boundedMonomialIndex
          input.source.rm.dimension input.source.rm.encodingDegree ×
        Fin input.source.extensionDegree → input.L))

namespace Lemma87FaithfulSection15Realization

/-- The associated Hadamard coefficient-domain carrier for a faithful Lemma 8.7 input. -/
abbrev hadDomain (input : Lemma87FaithfulHadToRMHadInput) : FunctionDomain :=
  by
    let _ := input.fieldL
    let _ := input.fintypeL
    let _ := input.decEqL
    exact hadamardFunctionDomain input.L (rmHadAssociatedHadamardDimension input.source)

/-- The faithful RM-Hadamard code domain carried by a Lemma 8.7 input. -/
abbrev codeDomain (input : Lemma87FaithfulHadToRMHadInput) : FunctionDomain :=
  by
    let _ := input.fieldF
    let _ := input.fieldL
    let _ := input.fintypeF
    let _ := input.fintypeL
    let _ := input.decEqF
    let _ := input.decEqL
    exact
      ConcreteInnerRMHad.codeInnerDomWithDegree2
        (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
        input.source.rm.encodingDegree input.source.rm.decodingDegree
        input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree input.vecOf

/-- The §15 associated Hadamard query point attached to an RM-Hadamard source point, in the
faithful Lemma 8.7 input vocabulary. -/
noncomputable def associatedPoint
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    (xy : (codeDomain input).Point) : (hadDomain input).Point := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  exact
    ConcreteInnerRMHad.associatedHadamardPointOfCodePointWithDegree
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (w := input.source.rm.dimension)
      input.source.rm.encodingDegree realization.basis realization.coefficientCoord xy

/-- The concrete §15 inverse source-message transport attached to a faithful Lemma 8.7
realization: every associated Hadamard decoded message becomes the RM-Hadamard codeword
obtained from its coefficient blocks. -/
noncomputable def codeDecodedOfHadamard
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    (had : (hadDomain input).Decoded) : (codeDomain input).Decoded := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  exact
    ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedInclusion
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      input.source.rm.encodingDegree input.source.rm.decodingDegree
      input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree input.vecOf
      (ConcreteInnerRMHad.codeDecodedOfAssociatedHadamardWithDegreeOfVec
        (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
        (w := input.source.rm.dimension)
        input.source.rm.encodingDegree realization.basis realization.coefficientCoord
        input.vecOf realization.vecOf_eq_basis had)

/-- Pointwise §15 inverse query law in the faithful Lemma 8.7 input vocabulary. -/
theorem codeDecodedOfHadamard_query
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    (had : (hadDomain input).Decoded) (xy : (codeDomain input).Point) :
    (codeDecodedOfHadamard realization had).1 xy =
      had.1 (associatedPoint realization xy) := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  rw [codeDecodedOfHadamard,
    ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedInclusion_apply]
  exact
    ConcreteInnerRMHad.codeDecodedOfAssociatedHadamardWithDegreeOfVec_query
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (w := input.source.rm.dimension)
      input.source.rm.encodingDegree realization.basis realization.coefficientCoord
      input.vecOf realization.vecOf_eq_basis had xy

/-- Candidate-list pullback in the faithful Lemma 8.7 input vocabulary. -/
noncomputable def codeCandidateList
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    (messages : List (hadDomain input).Decoded) : List (codeDomain input).Decoded := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  exact
    (ConcreteInnerRMHad.codeCandidateListOfAssociatedHadamardWithDegreeOfVec
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (w := input.source.rm.dimension)
      input.source.rm.encodingDegree realization.basis realization.coefficientCoord
      input.vecOf realization.vecOf_eq_basis messages).map
        (ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedInclusion
          (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
          input.source.rm.encodingDegree input.source.rm.decodingDegree
          input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree input.vecOf)

/-- The faithful Lemma 8.7 candidate-list pullback preserves the Hadamard-side list size. -/
theorem codeCandidateList_length
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    (messages : List (hadDomain input).Decoded) :
    (codeCandidateList realization messages).length = messages.length := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  rw [codeCandidateList, List.length_map]
  exact
    ConcreteInnerRMHad.codeCandidateListOfAssociatedHadamardWithDegreeOfVec_length
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (w := input.source.rm.dimension)
      input.source.rm.encodingDegree realization.basis realization.coefficientCoord
      input.vecOf realization.vecOf_eq_basis messages

/-- No-message transfer for the faithful Lemma 8.7 candidate-list pullback. -/
theorem codeCandidateList_tuple_miss
    {input : Lemma87FaithfulHadToRMHadInput}
    (realization : Lemma87FaithfulSection15Realization input)
    {tupleArity : ℕ}
    (tuple : Fin tupleArity → (codeDomain input).Point)
    (values : Fin tupleArity → input.L)
    (messages : List (hadDomain input).Decoded)
    (hmiss :
      ∀ had, had ∈ messages →
        ¬ ∀ j : Fin tupleArity,
          values j =
            had.1 (associatedPoint realization (tuple j))) :
    ∀ code, code ∈ codeCandidateList realization messages →
      ¬ ∀ j : Fin tupleArity, values j = code.1 (tuple j) := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  intro code hcode hread
  rw [codeCandidateList, List.mem_map] at hcode
  rcases hcode with ⟨c, hc_mem, rfl⟩
  exact
    ConcreteInnerRMHad.codeCandidateListOfAssociatedHadamardWithDegreeOfVec_tuple_miss
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (w := input.source.rm.dimension)
      input.source.rm.encodingDegree realization.basis realization.coefficientCoord
      input.vecOf realization.vecOf_eq_basis tuple values messages hmiss
      c hc_mem (by
        intro j
        rw [hread j,
          ConcreteInnerRMHad.codeInnerDomWithDegree2_decodedInclusion_apply])

end Lemma87FaithfulSection15Realization

/-- The output promised by the faithful §15 Lemma 8.7 transform. -/
structure Lemma87FaithfulHadToRMHadOutput
    (input : Lemma87FaithfulHadToRMHadInput) where
  algorithm : RMHadLRConstructionAlgorithm
  sourceDomain_eq : algorithm.sourceDomain = input.sourceDomain
  source_eq : algorithm.source = input.source
  tupleArity_eq : algorithm.tupleArity = input.hadAlgorithm.tupleArity
  tupleCount_eq : algorithm.tupleCount = input.hadAlgorithm.tupleCount
  rightAlphabet_card_eq :
    @Fintype.card algorithm.uniformStructure.SigmaB.Decoded inferInstance =
      @Fintype.card input.hadAlgorithm.uniformStructure.SigmaB.Decoded inferInstance
  uniformSigmaA_eq :
    algorithm.uniformStructure.SigmaA = input.hadAlgorithm.uniformStructure.SigmaA
  params_eq : algorithm.params = input.hadAlgorithm.params
  quality_eq : algorithm.quality = input.hadAlgorithm.quality
  soundnessConstant_eq :
    algorithm.soundnessConstant = input.hadAlgorithm.soundnessConstant

/--
Lemma 8.7 of the paper, faithful carrier form.

This is the §15 construction used by §18: it transports a Had-LR algorithm on the
associated Hadamard coefficient domain to an RM ⋄ Had-LR algorithm whose source domain is the
code-restricted RM-Hadamard carrier `𝔽^w × 𝕃^τ`.  It builds the source-message bijection,
transports the uniform encoders/list decoder, and proves that tuple evaluations read the
RM-Hadamard codeword value through the coefficient-vector map.  The statement preserves the
same structural parameters, quality, and soundness constant as Lemma 8.7.
-/
theorem lemma87_hadLeftReader_to_faithful_rmHadLeftReader_of_realization
    (input : Lemma87FaithfulHadToRMHadInput)
    (realization : Lemma87FaithfulSection15Realization input) :
    Nonempty (Lemma87FaithfulHadToRMHadOutput input) := by
  classical
  let _ := input.fieldF
  let _ := input.fieldL
  let _ := input.fintypeF
  let _ := input.fintypeL
  let _ := input.decEqF
  let _ := input.decEqL
  let _ := realization.algebraLF
  let hadAlgorithmOn :
      HadLRConstructionAlgorithmOn
        (hadamardFunctionDomain input.L (rmHadAssociatedHadamardDimension input.source)) :=
    HadLRConstructionAlgorithmOn.ofConstructionAlgorithmEq
      input.hadAlgorithm input.had_sourceDomain_eq
  let algorithm : RMHadLRConstructionAlgorithm :=
    ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2
      (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
      (M := rmHadAssociatedHadamardDimension input.source)
      input.source.rm.encodingDegree input.source.rm.decodingDegree
      input.source.rm.encodingDegree_le_decodingDegree input.source
      realization.basis realization.coefficientCoord input.vecOf realization.vecOf_eq_basis
      hadAlgorithmOn
  refine
    ⟨{ algorithm := algorithm
       sourceDomain_eq := ?_
       source_eq := ?_
       tupleArity_eq := ?_
       tupleCount_eq := ?_
       rightAlphabet_card_eq := ?_
       uniformSigmaA_eq := ?_
       params_eq := ?_
       quality_eq := ?_
       soundnessConstant_eq := ?_ }⟩
  · change
      ConcreteInnerRMHad.codeInnerDomWithDegree2
          (F := input.F) (L := input.L) (τ := input.source.extensionDegree)
          input.source.rm.encodingDegree input.source.rm.decodingDegree
          input.source.rm.dimension input.source.rm.encodingDegree_le_decodingDegree
          input.vecOf =
        input.sourceDomain
    exact input.sourceDomain_eq_code.symm
  · rfl
  · simp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2]
  · simp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2]
  · dsimp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2,
      ConcreteInnerRMHad.rmHadUniformStructureOfAssociatedHadamardWithDegree2]
    exact HadLRConstructionAlgorithmOn.ofConstructionAlgorithmEq_rightAlphabet_card
      input.hadAlgorithm input.had_sourceDomain_eq
  · dsimp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2,
      ConcreteInnerRMHad.rmHadUniformStructureOfAssociatedHadamardWithDegree2]
    exact HadLRConstructionAlgorithmOn.ofConstructionAlgorithmEq_uniformSigmaA
      input.hadAlgorithm input.had_sourceDomain_eq
  · simp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2]
  · simp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2]
  · simp [algorithm, hadAlgorithmOn,
      ConcreteInnerRMHad.rmHadLRConstructionAlgorithmOfAssociatedHadamardWithDegree2]

/--
Lemma 8.5 / Lemma 5.3 of the paper, the expander profile used for
right-degree reduction: `α < 1` and `T(Δ) = Θ(Δ)`.

The asymptotic profile data (`α < 1`, `T(Δ) = Θ(Δ)`) is supplied here by
`nonempty_rightDegreeReductionProfile`.  The expander-graph construction of Lemma 5.3 itself is
`PCP.MRTwoQuery.lemma53_bipartiteExpanders` (in `PCP.MRTwoQuery.BipartiteExpanders`).
-/
theorem lemma85_rightDegreeReduction_profile :
    Nonempty RightDegreeReductionProfile :=
  nonempty_rightDegreeReductionProfile

/--
Lemma 8.5(2) of the paper, specialized to RM-Hadamard left readers.
The output is right regular and has the displayed
`δ_min* = max {sqrt δ_min, 1 / T(Δ)^(1-α)}` and
`l_max*(δ) = (1 / δ) * l_max(δ^2)`.

This is proved by the Section-13 right-degree reduction over the supplied
`BipartiteExpanderFamily`; existence of that family is Lemma 5.3.
-/
theorem lemma85_rmHadRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMHadRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85RMHadRightDegreeReductionOutput input) :=
  section13_rmHadRightDegreeReduction family input

/--
Lemma 8.5(1) of the paper, the RM-LR case of right-degree reduction.  The output is right
regular with the displayed structural parameters `(O(Δ·size), block, T(Δ)·degleft, T(Δ))`,
`δ_min* = max {√δ_min, 1 / T(Δ)^(1-α)}` and `l_max*(δ) = (1/δ)·l_max(δ²)`.

The proof is the Section 13 projection-preserving right-degree reduction
(`section13_rmLRRightDegreeReduction`) driven by the Lemma 5.3 bipartite expander family.
-/
theorem lemma85_rmLRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMLRRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85RMLRRightDegreeReductionOutput input) :=
  section13_rmLRRightDegreeReduction family input

/--
Lemma 8.5(1) of the paper, max-degree RM-LR variant for raw balanced-curve
Lemma 8.2 outputs.  A tuple-uniform edge carrier identifies the
Section-13 cloud `Σ b, [deg(b)]` with a fixed right carrier, so the output is
the usual exact right-regular RM-LR.
-/
theorem lemma85_rmLRMaxDegreeRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85MaxDegreeRMLRRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85MaxDegreeRMLRRightDegreeReductionOutput input) :=
  section13_rmLRMaxDegreeRightDegreeReduction family input

/--
Lemma 8.5(3) of the paper, the RM-LPR case of right-degree reduction, uniform in the point
association.  Same displayed structural parameters and `(δ_min*, l_max*)` as Lemma 8.5(1).

The proof is the Section 13 projection-preserving right-degree reduction
(`section13_rmLPRRightDegreeReduction`) driven by the Lemma 5.3 bipartite expander family.
-/
theorem lemma85_rmLPRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMLPRRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85RMLPRRightDegreeReductionOutput input) :=
  section13_rmLPRRightDegreeReduction family input

/--
Lemma 8.5(4) of the paper, the RM-RR case of right-degree reduction, preserving the `depth`
parameter.  Same displayed structural parameters and `(δ_min*, l_max*)` as Lemma 8.5(1).

The proof is the Section 13 projection-preserving right-degree reduction driven by the
Lemma 5.3 bipartite expander family.
-/
theorem lemma85_rmRRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMRRRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85RMRRRightDegreeReductionOutput input) :=
  section13_rmRRRightDegreeReduction family input

/--
Lemma 8.5(5) of the paper, the RM-RPR case of right-degree reduction, uniform in the point
association and preserving the `depth` parameter.  Same displayed structural parameters and
`(δ_min*, l_max*)` as Lemma 8.5(1).

The proof is the Section 13 projection-preserving right-degree reduction driven by the
Lemma 5.3 bipartite expander family.
-/
theorem lemma85_rmRPRRightDegreeReduction
    (family : BipartiteExpanderFamily)
    (input : Lemma85RMRPRRightDegreeReductionInput) :
    input.profile = family.toRightDegreeReductionProfile →
    Nonempty (Lemma85RMRPRRightDegreeReductionOutput input) :=
  section13_rmRPRRightDegreeReduction family input

/-
Lemma 9.2 of the paper, the inner RM-RPR construction algorithm, is assembled in
`PCP.MRTwoQuery.Statements.Lemma92` (`lemma92_innerRMRPR_construction_for` +
`lemma92_innerRMRPR_construction`) as the five-step §9.2 chain (Lemmas 8.1, 8.4(2), 8.5(3),
8.6(2), 8.5(5)), parallel to the §9.1 `lemma91_outerRMRR_construction`. It reuses the
analytic helpers shared with §9.1 (`lemma91_deltaMin_witness`, `lemma91_listMax_eq`,
`lemma91_block_bridge`) together with the point-variant `lemma92_size_bridge`.
-/

/--
**Non-vacuity witness for Lemma 9.4.**

The profile-parameterized input record `Lemma94InputProfiled` carries four analytic
well-formedness side conditions (prime subfield, `|F| = |L|^τ`, and the two standing
`δ_min < 1` requirements).  This theorem proves the record is inhabited
for the concrete right-degree-reduction profile `rightDegreeReductionProfile`
(`T(Δ) = Δ+1`, `α = 1/2`): a concrete `RM ⋄ Had` domain with prime subfield `|L| = 67 > 64`,
extension degree `τ = 1`, RM dimension `m = 3`, encoding/decoding degree `1`, so
`M = binom(4,3) = 4`, `M·τ = 4 ≥ tupleArity + 2`, and `Δ = 1`.

It exhibits both an admissible input and its finite-field realization at the profile
`rightDegreeReductionProfile`. The profile chosen in
`lemma94_profiled` is that of the expander family from `lemma53_bipartiteExpanders`, which this
witness does not cover.

`hadLRDeltaMin < 1` holds because `|L| = 67 > 64 = 2^6` makes `2·(1/67)^{1/6} < 2·(1/2) = 1`;
`reduced_deltaMin < 1` holds because both `√(hadLRDeltaMin) < 1` and
`1 / (Δ+1)^{1/2} < 1` for `Δ ≥ 1`.
-/
theorem lemma94Input_realized_inhabited :
    Nonempty (Σ input : Lemma94InputProfiled rightDegreeReductionProfile,
      Lemma94InputProfiledDomainRealization input) := by
  classical
  -- The concrete `RM ⋄ Had` domain profile: prime subfield 67 (> 64), extension degree 1,
  -- so |F| = 67; RM dimension 3, encoding/decoding degree 1; M·τ = binom(4,3)·1 = 4.
  refine ⟨⟨{
    sourceDomain := hadamardFunctionDomain (ZMod 67) 4
    source :=
      { rm :=
          { fieldCard := 67
            dimension := 3
            encodingDegree := 1
            decodingDegree := 1
            one_lt_fieldCard := by norm_num
            encodingDegree_pos := by norm_num
            encodingDegree_le_decodingDegree := by norm_num
            decodingDegree_lt_fieldCard := by norm_num }
        subfieldCard := 67
        extensionDegree := 1
        one_lt_subfieldCard := by norm_num
        extensionDegree_pos := by norm_num }
    tupleArity := 1
    tupleCount := 1
    Delta := 1
    one_le_tupleArity := le_refl 1
    tupleArity_add_two_le_hadamardDimension := ?hdim
    four_le_hadamardDimension := ?hfour
    tupleCount_pos := by norm_num
    Delta_pos := by norm_num
    subfieldCard_prime := ?hprime
    fieldCard_eq_subfield_pow := ?hfpow
    hadLRDeltaMin_lt_one := ?hhad
    reduced_deltaMin_lt_one := ?hred }, ?realization⟩⟩
  case hprime => norm_num
  case hfpow => norm_num
  case hdim =>
    show 1 + 2 ≤ rmHadAssociatedHadamardDimension _
    unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
    decide
  case hfour =>
    show 4 ≤ rmHadAssociatedHadamardDimension _
    unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
    decide
  case hhad =>
    -- 2·(1/67)^{1/6} < 1, since 67 > 64.
    exact hadLRDeltaMin_lt_one_of_64_lt _ (by norm_num)
  case hred =>
    -- max(√(hadLRDeltaMin), 1/(Δ+1)^{1/2}) < 1
    show rightDegreeReductionDeltaMin rightDegreeReductionProfile 1 (hadLRDeltaMin _) < 1
    unfold rightDegreeReductionDeltaMin
    apply max_lt
    · -- √(hadLRDeltaMin) < 1 since 0 < hadLRDeltaMin < 1, and |L| = 67 > 64
      exact sqrt_hadLRDeltaMin_lt_one_of_64_lt _ (by norm_num)
    · -- 1 / T(Δ)^{1-α} = 1 / (1+1)^{1/2} = 1/√2 < 1
      have hα : rightDegreeReductionProfile.alpha = 1/2 := rfl
      have hT : rightDegreeReductionProfile.T 1 = 2 := rfl
      rw [hT, hα]
      have hbase : ((2:ℕ):ℝ) = (2:ℝ) := by norm_num
      rw [hbase]
      have hpow_pos : (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := Real.rpow_pos_of_pos (by norm_num) _
      have hpow_gt : (1:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := by
        have : Real.rpow (2:ℝ) (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) :=
          Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr (by norm_num)
        simpa using this
      rw [div_lt_one hpow_pos]; exact hpow_gt
  case realization =>
    refine
      { L := ZMod 67
        fieldL := inferInstance
        fintypeL := inferInstance
        decEqL := inferInstance
        fieldCard_eq := by norm_num
        sourceDomain_eq := ?_ }
    unfold rmHadAssociatedHadamardDimension rmHadMonomialCount
    rfl

/-- The input-only form of `lemma94Input_realized_inhabited`. -/
theorem lemma94Input_inhabited :
    Nonempty (Lemma94InputProfiled rightDegreeReductionProfile) := by
  obtain ⟨⟨input, _⟩⟩ := lemma94Input_realized_inhabited
  exact ⟨input⟩

/-- The concrete outer Reed-Muller domain `D = ⟨|F| = 11^16, m = 5, d = 1, d' = 17⟩`
used by the §9.1 realized non-vacuity witness. -/
def lemma91WitnessSource : ReedMullerDomainProfile where
  fieldCard := 45949729863572161
  dimension := 5
  encodingDegree := 1
  decodingDegree := 17
  one_lt_fieldCard := by norm_num
  encodingDegree_pos := by norm_num
  encodingDegree_le_decodingDegree := by norm_num
  decodingDegree_lt_fieldCard := by norm_num

/-- A concrete finite field of cardinality `11^16 = 45949729863572161` for the §9.1/§9.2
witnesses. -/
abbrev lemma91WitnessField : Type :=
  GaloisField 11 16

noncomputable instance instFintypeLemma91WitnessField : Fintype lemma91WitnessField :=
  Fintype.ofFinite lemma91WitnessField

noncomputable instance instDecidableEqLemma91WitnessField : DecidableEq lemma91WitnessField :=
  Classical.decEq lemma91WitnessField

/-- The concrete witness field has the cardinality advertised in `lemma91WitnessSource`. -/
theorem lemma91WitnessField_card :
    Fintype.card lemma91WitnessField = lemma91WitnessSource.fieldCard := by
  have hcard : Nat.card lemma91WitnessField = 11 ^ 16 := GaloisField.card 11 16 (by norm_num)
  rw [Nat.card_eq_fintype_card] at hcard
  norm_num [lemma91WitnessSource] at hcard ⊢
  exact hcard

/-- The concrete Reed-Muller function domain realizing `lemma91WitnessSource`. -/
def lemma91WitnessSourceDomain : FunctionDomain :=
  reedMullerFunctionDomain lemma91WitnessField 5 1 17
    (by show (1 : ℕ) ≤ 17; norm_num)

/-- The Lemma 8.2 RM-LR threshold of the §9.1 witness domain is `< 1`: the first term
`d'(k+1) = 34 < |F|-k` and the conservative-coefficient second term
`5·(8·(1/11^16)^{1/8} + 4·(85/11^16)^{1/4}) = 5·(8/121 + ≤4/100) < 1`
(the field `11^16` is large enough for the `(8,4)` coefficients). -/
theorem lemma91WitnessDeltaMin_lt_one :
    rmLeftReaderDeltaMin lemma91WitnessSource 45949729863572161 1 < 1 := by
  apply rmLeftReaderDeltaMin_lt_one
  · show ((17 * (1 + 1) : ℕ) : ℝ) < ((45949729863572161 - 1 : ℕ) : ℝ)
    norm_num
  · show (5 : ℝ) *
      (8 * Real.rpow ((1 : ℝ) / ((45949729863572161 : ℕ) : ℝ)) (1 / 8) +
        4 * Real.rpow (((5 * 17 : ℕ) : ℝ) / ((45949729863572161 : ℕ) : ℝ)) (1 / 4)) < 1
    have hK : Real.rpow ((1 : ℝ) / ((45949729863572161 : ℕ) : ℝ)) (1 / 8) = 1 / 121 := by
      rw [show ((45949729863572161 : ℕ) : ℝ) = (121:ℝ)^8 by norm_num,
          show (1/8 : ℝ) = 1 / ((8:ℕ):ℝ) by norm_num]
      exact rpow_one_div_pow 121 (by norm_num) 8 (by norm_num)
    have hF : Real.rpow (((5 * 17 : ℕ) : ℝ) / ((45949729863572161 : ℕ) : ℝ)) (1 / 4) ≤
        1 / 100 := by
      rw [show (1/4 : ℝ) = 1 / ((4:ℕ):ℝ) by norm_num]
      apply rpow_one_div_le_of_le _ (by positivity) 100 (by norm_num) 4 (by norm_num)
      norm_num
    rw [hK]; nlinarith [hF]

/-- §9.1 witness decoding condition (`d' ≥ 12·(k+1)·d·log((k+1)d)` at `k=1, d=1, d'=17`):
`17 ≥ 24·log 2`.  Side-condition for `section96OuterRMRRRealization`. -/
theorem lemma91WitnessDecodingCondition :
    (lemma91WitnessSource.decodingDegree : ℝ) ≥
      (12 : ℝ) * (((1 + 1) * lemma91WitnessSource.encodingDegree : ℕ) : ℝ) *
        PCP.logNatSize ((1 + 1) * lemma91WitnessSource.encodingDegree) := by
  have hsd : lemma91WitnessSource.decodingDegree = 17 := rfl
  have hse : lemma91WitnessSource.encodingDegree = 1 := rfl
  rw [hsd, hse]
  show (17:ℝ) ≥ 12 * (((1 + 1) * 1 : ℕ) : ℝ) * PCP.logNatSize ((1 + 1) * 1)
  norm_num [PCP.logNatSize]
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  nlinarith

/-- §9.1 witness power-reduction gap (`m̃·(k+1)d ≤ d'`): `8·2 ≤ 17` where
`m̃ = powerReductionTargetDimension = 4·⌈log 3⌉ = 8`.  Side condition for
`section96OuterRMRRRealization` and `section96InnerRMRPRRealization`. -/
theorem lemma91WitnessPowerReductionGap :
    powerReductionTargetDimension
        { fieldCard := lemma91WitnessSource.fieldCard, dimension := 4
          encodingDegree := (1 + 1) * lemma91WitnessSource.encodingDegree
          decodingDegree := lemma91WitnessSource.decodingDegree
          one_lt_fieldCard := lemma91WitnessSource.one_lt_fieldCard
          encodingDegree_pos :=
            Nat.mul_pos (Nat.succ_pos _) lemma91WitnessSource.encodingDegree_pos
          encodingDegree_le_decodingDegree := by show (1 + 1) * 1 ≤ 17; norm_num
          decodingDegree_lt_fieldCard := lemma91WitnessSource.decodingDegree_lt_fieldCard } *
      ((1 + 1) * lemma91WitnessSource.encodingDegree) ≤
        lemma91WitnessSource.decodingDegree := by
  have hse : lemma91WitnessSource.encodingDegree = 1 := rfl
  have hsd : lemma91WitnessSource.decodingDegree = 17 := rfl
  unfold powerReductionTargetDimension
  simp only [hse, hsd]
  decide

/-- §9.1 witness `c₀`-dimension bound (`m̃ ≤ 12·log((k+1)d)`): `8 ≤ 12·log 2`.
Side condition for `section96OuterRMRRRealization` and `section96InnerRMRPRRealization`. -/
theorem lemma91WitnessC0DimensionBound :
    ((4 * Nat.clog 2 ((1 + 1) * lemma91WitnessSource.encodingDegree + 1) : ℕ) : ℝ) ≤
      (12 : ℝ) *
        PCP.logNatSize ((1 + 1) * lemma91WitnessSource.encodingDegree) := by
  have hse : lemma91WitnessSource.encodingDegree = 1 := rfl
  rw [hse]
  have hclog : Nat.clog 2 ((1 + 1) * 1 + 1) = 2 := by decide
  show ((4 * Nat.clog 2 ((1 + 1) * 1 + 1) : ℕ) : ℝ) ≤
    12 * PCP.logNatSize ((1 + 1) * 1)
  rw [hclog]
  show ((8:ℕ):ℝ) ≤ 12 * PCP.logNatSize 2
  norm_num [PCP.logNatSize]
  have : (0.6931471803 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

/-- §9.1 witness post-right-degree-reduction threshold `< 1`:
`max(√δ_min, δ_min/T(Δ)^{1-α}) < 1` from `δ_min < 1` and `T(1)^{1/2} = 2^{1/2} > 1`.
Side condition for `section96OuterRMRRRealization`. -/
theorem lemma91WitnessReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin rightDegreeReductionProfile 1
      (rmLeftReaderDeltaMin lemma91WitnessSource lemma91WitnessSource.fieldCard 1) < 1 := by
  have hpos : (0:ℝ) ≤ rmLeftReaderDeltaMin lemma91WitnessSource 45949729863572161 1 :=
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hd1 := lemma91WitnessDeltaMin_lt_one
  unfold rightDegreeReductionDeltaMin
  apply max_lt
  · calc Real.sqrt (rmLeftReaderDeltaMin lemma91WitnessSource 45949729863572161 1) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hpos hd1
      _ = 1 := Real.sqrt_one
  · have hT : rightDegreeReductionProfile.T 1 = 2 := rfl
    have hα : rightDegreeReductionProfile.alpha = 1/2 := rfl
    rw [hT, hα, show ((2:ℕ):ℝ) = (2:ℝ) by norm_num]
    have hpow_pos : (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow_gt : (1:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := by
      have : Real.rpow (2:ℝ) (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) :=
        Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr (by norm_num)
      simpa using this
    rw [div_lt_one hpow_pos]; exact hpow_gt

/--
**Non-vacuity witness for Lemma 9.1.**

The profile-parameterized input record `Lemma91OuterRMRRConstructionInput c₀ profile`
carries the source-domain well-formedness conditions the five-step §9.1 chain reads.
This theorem proves the record is inhabited for the concrete global
constant `c₀ = 12` and the right-degree-reduction profile `rightDegreeReductionProfile`
(`T(Δ) = Δ+1`, `α = 1/2`): the concrete outer Reed-Muller domain `lemma91WitnessSource`
`D = ⟨|F| = 11^16 = 45949729863572161, m = 5, d = 1, d' = 17⟩` with subfield `|K| = 11^16`,
tuple arity `k = 1`, tuple count `N = 1` and `Δ = 1`.

It exhibits both an admissible input and a finite-field realization of its Reed-Muller source
domain at the profile `rightDegreeReductionProfile`. The profile chosen in
`lemma91_outerRMRR_construction` is that of the expander family from
`lemma53_bipartiteExpanders`, which this witness does not cover.

The two `δ_min < 1` requirements hold by `lemma91WitnessDeltaMin_lt_one`; the decoding
and `c₀` conditions hold because `12·log 2 ∈ [8.31, 8.32]` brackets both
`4·⌈log 3⌉ = 8` and `d' = 17 ≥ 24·log 2`.
-/
theorem lemma91Input_realized_inhabited :
    Nonempty (Σ input : Lemma91OuterRMRRConstructionInput 12 rightDegreeReductionProfile,
      Lemma91OuterRMRRDomainRealization input) :=
  ⟨section96OuterRMRRRealization 12 rightDegreeReductionProfile 11 16
    (by norm_num) (by norm_num) lemma91WitnessSource
    (by show (45949729863572161 : ℕ) = 11 ^ 16; norm_num)
    1 1 1
    (by show 4 < 5; norm_num) (le_refl 1) (by norm_num)
    (by show 1 ≤ 45949729863572161 / 2; norm_num)
    lemma91WitnessDecodingCondition
    (by show (1 + 1) * 1 ≤ 17; norm_num)
    lemma91WitnessPowerReductionGap
    lemma91WitnessC0DimensionBound
    lemma91WitnessDeltaMin_lt_one
    lemma91WitnessReducedDeltaMin_lt_one⟩

/-- The input-only form of `lemma91Input_realized_inhabited`. -/
theorem lemma91Input_inhabited :
    Nonempty (Lemma91OuterRMRRConstructionInput 12 rightDegreeReductionProfile) := by
  obtain ⟨⟨input, _⟩⟩ := lemma91Input_realized_inhabited
  exact ⟨input⟩

/-- The Lemma 8.1 RM-LPR threshold of the §9.2 witness domain `lemma91WitnessSource`
(`D = ⟨|F| = 11^16, m = 5, d = 1, d' = 17⟩`) is `< 1`.  Since `rmLeftPointReaderDeltaMin`
is `rmLeftReaderDeltaMin` at `subfieldCard = |F|`, this is `lemma91WitnessDeltaMin_lt_one`
with the subfield term collapsed into the field term `|F| = 11^16`. -/
theorem lemma92WitnessDeltaMin_lt_one :
    rmLeftPointReaderDeltaMin lemma91WitnessSource 1 < 1 :=
  lemma91WitnessDeltaMin_lt_one

/-- §9.2 witness post-right-degree-reduction threshold `< 1` (point-reader variant):
`max(√δ_min, δ_min/T(Δ)^{1-α}) < 1` from `δ_min < 1` (`lemma92WitnessDeltaMin_lt_one`).
Side-condition for `section96InnerRMRPRRealization`. -/
theorem lemma92WitnessReducedDeltaMin_lt_one :
    rightDegreeReductionDeltaMin rightDegreeReductionProfile 1
      (rmLeftPointReaderDeltaMin lemma91WitnessSource 1) < 1 := by
  have hpos : (0:ℝ) ≤ rmLeftPointReaderDeltaMin lemma91WitnessSource 1 :=
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hd1 := lemma92WitnessDeltaMin_lt_one
  unfold rightDegreeReductionDeltaMin
  apply max_lt
  · calc Real.sqrt (rmLeftPointReaderDeltaMin lemma91WitnessSource 1) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt hpos hd1
      _ = 1 := Real.sqrt_one
  · have hT : rightDegreeReductionProfile.T 1 = 2 := rfl
    have hα : rightDegreeReductionProfile.alpha = 1/2 := rfl
    rw [hT, hα, show ((2:ℕ):ℝ) = (2:ℝ) by norm_num]
    have hpow_pos : (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow_gt : (1:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) := by
      have : Real.rpow (2:ℝ) (0:ℝ) < Real.rpow (2:ℝ) (1 - 1/2) :=
        Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr (by norm_num)
      simpa using this
    rw [div_lt_one hpow_pos]; exact hpow_gt

/--
**Non-vacuity witness for Lemma 9.2.**

The profile-parameterized input record `Lemma92InnerRMRPRConstructionInput c₀ profile`
carries the source-domain well-formedness conditions the five-step §9.2 chain reads (no
subfield: the `δ_min` threshold uses `rmLeftPointReaderDeltaMin`, i.e. `|F|` in place of
`|K|`).  This theorem proves the record is inhabited for the concrete global
constant `c₀ = 12` and the right-degree-reduction profile `rightDegreeReductionProfile`
(`T(Δ) = Δ+1`, `α = 1/2`): the same concrete outer Reed-Muller domain `lemma91WitnessSource`
`D = ⟨|F| = 11^16 = 45949729863572161, m = 5, d = 1, d' = 17⟩`, tuple arity `k = 1`, tuple count
`N = 1` and `Δ = 1`.

It exhibits both an admissible input and a finite-field realization of its Reed-Muller source
domain at the profile `rightDegreeReductionProfile`. The profile chosen in
`lemma92_innerRMRPR_construction` is that of the expander family from
`lemma53_bipartiteExpanders`, which this witness does not cover.

The two `δ_min < 1` requirements hold by `lemma92WitnessDeltaMin_lt_one`; the decoding and
`c₀` conditions hold by the same numeric estimates used for the §9.1 witness.
-/
theorem lemma92Input_realized_inhabited :
    Nonempty (Σ input : Lemma92InnerRMRPRConstructionInput 12 rightDegreeReductionProfile,
      Lemma92InnerRMRPRDomainRealization input) :=
  ⟨section96InnerRMRPRRealization 12 rightDegreeReductionProfile 11 16
    (by norm_num) (by norm_num) lemma91WitnessSource
    (by show (45949729863572161 : ℕ) = 11 ^ 16; norm_num)
    1 1 1
    (by show 4 < 5; norm_num) (le_refl 1) (by norm_num)
    (by show 1 ≤ 45949729863572161 / 2; norm_num)
    lemma91WitnessDecodingCondition
    (by show (1 + 1) * 1 ≤ 17; norm_num)
    lemma91WitnessPowerReductionGap
    lemma91WitnessC0DimensionBound
    lemma92WitnessDeltaMin_lt_one
    lemma92WitnessReducedDeltaMin_lt_one⟩

/-- The input-only form of `lemma92Input_realized_inhabited`. -/
theorem lemma92Input_inhabited :
    Nonempty (Lemma92InnerRMRPRConstructionInput 12 rightDegreeReductionProfile) := by
  obtain ⟨⟨input, _⟩⟩ := lemma92Input_realized_inhabited
  exact ⟨input⟩

/-- The §9.4 source subfield card is at most the RM field card: `|K| ≤ |F|`, since
`|F| = |K|^d` with extension degree `d ≥ 1` and `|K| ≥ 1`. -/
theorem rmHad_subfieldCard_le_rmFieldCard
    {profile : RightDegreeReductionProfile} (input : Lemma94InputProfiled profile) :
    (input.source.subfieldCard : ℝ) ≤ (input.source.rm.fieldCard : ℝ) := by
  rw [input.fieldCard_eq_subfield_pow]
  have h1 : (1 : ℝ) ≤ (input.source.subfieldCard : ℝ) := by
    have := input.source.one_lt_subfieldCard
    exact_mod_cast Nat.one_le_of_lt this
  calc (input.source.subfieldCard : ℝ)
      = (input.source.subfieldCard : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (input.source.subfieldCard : ℝ) ^ input.source.extensionDegree :=
        pow_le_pow_right₀ h1 input.source.extensionDegree_pos

/-- The §9.4 inner size constant `C5·C3` is bounded by `(4·B)·|F|^e`, where `B` is the
family-uniform §8.5 reshape constant (`C5 ≤ B`) and `C3 ≤ 4·|K|^e` is the §8.3 absorbed
Hadamard constant with `|K| ≤ |F|`. -/
theorem section94_sizeC_uniformBound
    {C5 C3 B sub fld : ℝ} {e : ℕ}
    (hC3pos : 0 < C3) (hC5b : C5 ≤ B) (hBpos : 0 < B)
    (hc3 : C3 ≤ 4 * sub ^ e) (hsub_nn : 0 ≤ sub) (hsub_le : sub ≤ fld) :
    C5 * C3 ≤ (4 * B) * fld ^ e := by
  have hpow : sub ^ e ≤ fld ^ e := by gcongr
  have h1 : C3 ≤ 4 * fld ^ e := le_trans hc3 (by linarith)
  calc C5 * C3 ≤ B * (4 * fld ^ e) :=
        mul_le_mul hC5b h1 (le_of_lt hC3pos) (le_of_lt hBpos)
    _ = (4 * B) * fld ^ e := by ring

/--
Lemma 9.4 of the paper.  This assembles Lemma 8.3, Lemma 8.7, and
Lemma 8.5(2) into the right-regular inner RM-Hadamard LR construction used by
the final RM-RR/RM-Had composition.

The statement is the §9.4 three-step chain:

  Lemma 8.3 (Had-LR generation)  →  Lemma 8.7 (Had-LR ⇒ RM ⋄ Had-LR)
    →  Lemma 8.5(2) (right-degree reduction to right-regular RM ⋄ Had-LRs),

with every output bound derived from the chained §8 outputs (size/block/degLeft via
`size_bridge`/`block_helper`/`degLeft_bridge`, degRight via `degRight_helper`, `δ_min` via
`rmHadInnerDeltaWitness`, `l_max` via `listMax_helper`).

`lemma94Input_realized_inhabited` builds a concrete admissible input and its Hadamard-domain
realization, for the concrete profile `rightDegreeReductionProfile`.
-/
theorem lemma94_profiled_for (family : BipartiteExpanderFamily)
    (input : Lemma94InputProfiled family.toRightDegreeReductionProfile)
    (realization : Lemma94InputProfiledDomainRealization input) :
    Nonempty (Lemma94OutputProfiled family.toRightDegreeReductionProfile input) := by
  classical
  let _ := realization.fieldL
  let _ := realization.fintypeL
  let _ := realization.decEqL
  let profile := family.toRightDegreeReductionProfile
  set H : HadamardDomainProfile :=
    { fieldCard := input.source.subfieldCard
      dimension := rmHadAssociatedHadamardDimension input.source
      one_lt_fieldCard := input.source.one_lt_subfieldCard
      fieldCard_prime := input.subfieldCard_prime } with hH
  let hadInput : Lemma83HadLRConstructionInput :=
    { sourceDomain := input.sourceDomain, source := H
      tupleArity := input.tupleArity, tupleCount := input.tupleCount
      tupleArity_add_two_le_dimension := input.tupleArity_add_two_le_hadamardDimension
      four_le_dimension := input.four_le_hadamardDimension
      tupleCount_pos := input.tupleCount_pos
      deltaMin_lt_one := input.hadLRDeltaMin_lt_one }
  obtain ⟨out83⟩ := lemma83_hadLeftReader_construction hadInput
    { F := realization.L
      fieldCard_eq := by
        simpa [hadInput, hH] using realization.fieldCard_eq
      sourceDomain_eq := by
        simpa [hadInput, hH] using realization.sourceDomain_eq }
  obtain ⟨out87⟩ := lemma87_hadLeftReader_to_rmHadLeftReader
    { sourceDomain := input.sourceDomain, source := input.source
      hadAlgorithm := out83.algorithm
      had_fieldCard_eq := by rw [out83.source_eq]
      had_dimension_eq := by rw [out83.source_eq]
      had_sourceDomain_eq := out83.sourceDomain_eq }
  have hq87 : out87.algorithm.quality = out83.algorithm.quality := out87.quality_eq
  have hp87 : out87.algorithm.params = out83.algorithm.params := out87.params_eq
  have hdm87 : out87.algorithm.quality.deltaMin
      = 2 * Real.rpow ((1:ℝ)/(input.source.subfieldCard:ℝ)) (1/6) := by
    rw [hq87, out83.deltaMin_eq]; rfl
  have hredlt : rightDegreeReductionDeltaMin profile input.Delta
      out87.algorithm.quality.deltaMin < 1 := by
    rw [hdm87]; exact input.reduced_deltaMin_lt_one
  obtain ⟨out85⟩ := lemma85_rmHadRightDegreeReduction family
    { profile := profile, Delta := input.Delta, algorithm := out87.algorithm
      Delta_pos := input.Delta_pos
      reduced_deltaMin_lt_one := hredlt } rfl
  have hLlt : 1 < input.source.subfieldCard := input.source.one_lt_subfieldCard
  have hDeltaPos : 1 ≤ input.Delta := input.Delta_pos
  -- Canonical size data (exponent `c3` carried, not `∃`-packed), via `size_bridge_data`.
  obtain ⟨C5, hC5, h85size, hC5bound⟩ := out85.size_bound
  obtain ⟨C3, c3, hC3, hc3, hc3cap, hc3field, h83size⟩ := out83.size_bound_cap
  have hp87size : out87.algorithm.params.size = out83.algorithm.params.size := by rw [hp87]
  obtain ⟨out85_sizeCpos, out85_sizeExpNonneg, out85_sizeCanon0⟩ :=
    size_bridge_data out85.algorithm.params.size out83.algorithm.params.size
      input.tupleCount input.source.subfieldCard input.source.rm.fieldCard
      (rmHadMonomialCount input.source) input.source.extensionDegree
      C5 c3 C3 hC5 hC3 hc3 hLlt input.Delta input.fieldCard_eq_subfield_pow
      (by rw [hp87size] at h85size; exact h85size)
      (by simpa [hadInput, hH, rmHadAssociatedHadamardDimension, Nat.cast_mul, mul_assoc]
        using h83size)
  set out85_sizeC : ℝ := C5 * C3 with hout85_sizeC
  set out85_sizeExp : ℝ := c3 with hout85_sizeExp
  have out85_sizeCanon :
      ((out85.algorithm.params.size : ℕ) : ℝ) ≤
        out85_sizeC * (input.tupleCount : ℝ) *
          Real.rpow (input.source.rm.fieldCard : ℝ)
            (out85_sizeExp * (rmHadMonomialCount input.source : ℝ)) * (input.Delta : ℝ) := by
    rw [hout85_sizeC, hout85_sizeExp]; exact out85_sizeCanon0
  have hc3field' : C3 ≤ 4 * (input.source.subfieldCard : ℝ) ^ (input.tupleArity + 2) :=
    hc3field
  have out85_sizeCfp :
      out85_sizeC ≤ (4 * rightDegreeReductionSizeConst profile) *
        (input.source.rm.fieldCard : ℝ) ^ (input.tupleArity + 2) := by
    rw [hout85_sizeC]
    exact section94_sizeC_uniformBound hC3 hC5bound
      (rightDegreeReductionSizeConst_pos profile) hc3field' (by positivity)
      (rmHad_subfieldCard_le_rmFieldCard input)
  refine ⟨{ algorithm := out85.algorithm
            sourceDomain_eq := by rw [out85.sourceDomain_eq, out87.sourceDomain_eq]
            source_eq := by rw [out85.source_eq, out87.source_eq]
            tupleArity_eq := by rw [out85.tupleArity_eq, out87.tupleArity_eq, out83.tupleArity_eq]
            tupleCount_eq := by rw [out85.tupleCount_eq, out87.tupleCount_eq, out83.tupleCount_eq]
            rightAlphabet_card_eq := ?rightAlphabet
            leftAlphabet_logNatSize_le := ?leftAlphabet
            size_C := out85_sizeC
            size_exponent := out85_sizeExp
            size_C_pos := out85_sizeCpos
            size_uniformC := 4 * rightDegreeReductionSizeConst profile
            size_uniformC_pos := by
              have hp := rightDegreeReductionSizeConst_pos profile; linarith
            size_C_le_fieldpow := out85_sizeCfp
            size_exponent_nonneg := out85_sizeExpNonneg
            size_exponent_le_two := by rw [hout85_sizeExp]; exact hc3cap
            size_bound_canonical := out85_sizeCanon
            block_bound := ?block
            block_le_two_tupleArity := ?blockSmall
            degLeft_bound := ?degLeft
            degLeft_le_T_mul_subfield_pow_add_two := ?degLeftExact
            degRight_bound := ?degRight
            degRight_eq_T := ?degRight_eq_T
            deltaMin_bound := ?deltaMin
            listMax_polynomial := ?listMax }⟩
  case deltaMin =>
    exact rmHadInnerDeltaWitness profile input.source.subfieldCard input.Delta hLlt hDeltaPos
      out85.algorithm.quality.deltaMin (by rw [out85.deltaMin_eq, hdm87])
  case listMax =>
    have hlm87 : ∀ δ : ℝ, out87.algorithm.quality.listMax.bound δ = twoOverDeltaCubedListMax δ := by
      intro δ; rw [hq87]; exact out83.listMax_eq δ
    refine listMax_helper out85.algorithm.quality.listMax.bound (fun δ => ?_)
    rw [out85.listMax_eq δ, rightDegreeReductionListMax, rightDegreeReductionListMax, hlm87]
  case rightAlphabet =>
    calc
      @Fintype.card out85.algorithm.uniformStructure.SigmaB.Decoded inferInstance =
          @Fintype.card out87.algorithm.uniformStructure.SigmaB.Decoded inferInstance :=
        out85.rightAlphabet_card_eq
      _ = @Fintype.card out83.algorithm.uniformStructure.SigmaB.Decoded inferInstance :=
        out87.rightAlphabet_card_eq
      _ = input.source.subfieldCard := by
        simpa [hadInput, hH] using out83.rightAlphabet_card_eq
  case leftAlphabet =>
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    calc
      PCP.logNatSize
          (@Fintype.card out85.algorithm.uniformStructure.SigmaA.Decoded inferInstance)
          =
        PCP.logNatSize
          (@Fintype.card out83.algorithm.uniformStructure.SigmaA.Decoded inferInstance) := by
            rw [out85.uniformSigmaA_eq, out87.uniformSigmaA_eq]
      _ ≤ (out83.algorithm.params.block : ℝ) *
            (2 * PCP.logNatSize input.source.subfieldCard) := by
          simpa [hadInput, hH] using out83.leftAlphabet_logNatSize_le
      _ = (out85.algorithm.params.block : ℝ) *
            (2 * PCP.logNatSize input.source.subfieldCard) := by
          rw [hb85]
  case block =>
    obtain ⟨C3, hC3, h83block⟩ := out83.block_bound
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    have h85block : ((out85.algorithm.params.block : ℕ) : ℝ)
        ≤ C3 * ((input.tupleArity + 1 : ℕ) : ℝ) * PCP.logNatSize input.source.subfieldCard := by
      rw [hb85]; simpa [hH] using h83block
    exact block_helper out85.algorithm.params.block input.tupleArity input.source.subfieldCard
      C3 hC3 input.one_le_tupleArity h85block
  case blockSmall =>
    have hb85 : out85.algorithm.params.block = out83.algorithm.params.block := by
      rw [out85.block_eq, hp87]
    calc
      out85.algorithm.params.block = out83.algorithm.params.block := hb85
      _ = input.tupleArity + 1 := by
          rw [out83.block_eq]
      _ ≤ 2 * input.tupleArity := by
          have hk : 1 ≤ input.tupleArity := input.one_le_tupleArity
          omega
  case degLeft =>
    obtain ⟨C3, c3, hC3, hc3, h83dl⟩ := out83.degLeft_bound
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta (by omega)
    have hdl85 : ((out85.algorithm.params.degLeft : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((out83.algorithm.params.degLeft : ℕ) : ℝ) := by
      rw [out85.degLeft_eq, hp87]; push_cast; ring
    have h83dl' : ((out83.algorithm.params.degLeft : ℕ) : ℝ)
        ≤ C3 * Real.rpow (input.source.subfieldCard : ℝ) (c3 * (input.tupleArity : ℝ)) := by
      simpa [hH] using h83dl
    exact degLeft_bridge out85.algorithm.params.degLeft out83.algorithm.params.degLeft
      input.source.subfieldCard (profile.T input.Delta) input.tupleArity input.Delta
      CT C3 c3 hCT hC3 hc3 hLlt hdl85 hTle h83dl'
  case degLeftExact =>
    have hdl85 : ((out85.algorithm.params.degLeft : ℕ) : ℝ)
        = ((profile.T input.Delta : ℕ) : ℝ) * ((out83.algorithm.params.degLeft : ℕ) : ℝ) := by
      rw [out85.degLeft_eq, hp87]
      push_cast
      ring
    have h83 :
        ((out83.algorithm.params.degLeft : ℕ) : ℝ) ≤
          Real.rpow (input.source.subfieldCard : ℝ) ((input.tupleArity : ℝ) + 2) := by
      simpa [hadInput, hH] using out83.degLeft_le_field_pow_add_two
    calc
      ((out85.algorithm.params.degLeft : ℕ) : ℝ)
          = ((profile.T input.Delta : ℕ) : ℝ) *
              ((out83.algorithm.params.degLeft : ℕ) : ℝ) := hdl85
      _ ≤ ((profile.T input.Delta : ℕ) : ℝ) *
            Real.rpow (input.source.subfieldCard : ℝ) ((input.tupleArity : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left h83 (by positivity)
  case degRight =>
    obtain ⟨CT, hCT, hTle⟩ := degRight_helper profile input.Delta (by omega)
    exact ⟨CT, hCT, by rw [out85.degRight_eq]; exact hTle⟩
  case degRight_eq_T =>
    exact out85.degRight_eq

/-- Lemma 9.4 of the paper: there is a right-degree-reduction profile (from the Lemma 5.3
expander family `lemma53_bipartiteExpanders`) such that every profiled §9.4 input with a
domain realization admits the inner right-regular RM ⋄ Had-LR output of
`lemma94_profiled_for`. -/
theorem lemma94_profiled :
    ∃ profile : RightDegreeReductionProfile,
      ∀ input : Lemma94InputProfiled profile,
        Lemma94InputProfiledDomainRealization input →
          Nonempty (Lemma94OutputProfiled profile input) := by
  obtain ⟨family⟩ := lemma53_bipartiteExpanders
  exact ⟨family.toRightDegreeReductionProfile,
    fun input realization => lemma94_profiled_for family input realization⟩

/-- §9.1 `δ_min` **B-term** bound: the iterated-`√` second term
`√√√B` of `B = m·((1/|K|)^{1/8} + (m d'/|F|)^{1/4})` is at most
`m^{5/32}·((1/|K|)^{1/64} + (d'/|F|)^{1/32})`, via rpow subadditivity and `m ≥ 1`. -/
theorem B_term_bound (m K d' F : ℝ) (hm : 1 ≤ m) (hK : 0 ≤ (1 : ℝ) / K) (hdF : 0 ≤ d' / F) :
    Real.sqrt (Real.sqrt (Real.sqrt
      (m * (Real.rpow ((1 : ℝ) / K) (1 / 8) + Real.rpow (m * (d' / F)) (1 / 4)))))
    ≤ Real.rpow m (5 / 32) *
        (Real.rpow ((1 : ℝ) / K) (1 / 64) + Real.rpow (d' / F) (1 / 32)) := by
  have hmpos : (0 : ℝ) < m := by linarith
  have hmnn : (0 : ℝ) ≤ m := le_of_lt hmpos
  set P := Real.rpow ((1 : ℝ) / K) (1 / 8) with hP
  set Q := Real.rpow (m * (d' / F)) (1 / 4) with hQ
  have hPnn : 0 ≤ P := Real.rpow_nonneg hK _
  have hQnn : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  have hBnn : 0 ≤ m * (P + Q) := by positivity
  rw [sqrt_iterate_three (m * (P + Q)) hBnn,
      show Real.rpow (m * (P + Q)) (1 / 8) = Real.rpow m (1 / 8) * Real.rpow (P + Q) (1 / 8) from
        Real.mul_rpow hmnn (by positivity)]
  have hsub : Real.rpow (P + Q) (1 / 8) ≤ Real.rpow P (1 / 8) + Real.rpow Q (1 / 8) :=
    Real.rpow_add_le_add_rpow hPnn hQnn (by norm_num) (by norm_num)
  have hP8 : Real.rpow P (1 / 8) = Real.rpow ((1 : ℝ) / K) (1 / 64) := by
    rw [hP]
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [← Real.rpow_mul hK]; norm_num
  have hQ8 : Real.rpow Q (1 / 8) = Real.rpow m (1 / 32) * Real.rpow (d' / F) (1 / 32) := by
    rw [hQ]
    rw [show Real.rpow (Real.rpow (m * (d' / F)) (1 / 4)) (1 / 8)
          = Real.rpow (m * (d' / F)) (1 / 32) by
        simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
        rw [← Real.rpow_mul (by positivity)]; norm_num]
    exact Real.mul_rpow hmnn hdF
  have hm532 : Real.rpow m (5 / 32) = Real.rpow m (1 / 8) * Real.rpow m (1 / 32) := by
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [← Real.rpow_add hmpos]; norm_num
  have hm18pos : 0 < Real.rpow m (1 / 8) := Real.rpow_pos_of_pos hmpos _
  calc Real.rpow m (1 / 8) * Real.rpow (P + Q) (1 / 8)
      ≤ Real.rpow m (1 / 8) * (Real.rpow P (1 / 8) + Real.rpow Q (1 / 8)) :=
        mul_le_mul_of_nonneg_left hsub (le_of_lt hm18pos)
    _ = Real.rpow m (1 / 8) * (Real.rpow ((1 : ℝ) / K) (1 / 64) +
          Real.rpow m (1 / 32) * Real.rpow (d' / F) (1 / 32)) := by rw [hP8, hQ8]
    _ ≤ Real.rpow m (5 / 32) * (Real.rpow ((1 : ℝ) / K) (1 / 64) + Real.rpow (d' / F) (1 / 32)) := by
        rw [hm532]
        have hdFnn : 0 ≤ Real.rpow (d' / F) (1 / 32) := Real.rpow_nonneg hdF _
        have hKnn : 0 ≤ Real.rpow ((1 : ℝ) / K) (1 / 64) := Real.rpow_nonneg hK _
        have hm32ge : 1 ≤ Real.rpow m (1 / 32) := Real.one_le_rpow hm (by norm_num)
        nlinarith [mul_nonneg (le_of_lt hm18pos) hKnn, mul_nonneg (le_of_lt hm18pos) hdFnn,
          mul_le_mul_of_nonneg_left hm32ge (le_of_lt hm18pos)]

/-- §9.1 `δ_min` **B-term** bound, conservative-coefficient variant:
the `(8,4)`-weighted term loses at most `8^{1/8} = 64^{1/16}` against `B_term_bound`,
via `m·(8P+4Q) ≤ 8·(m·(P+Q))` and `√√√(8·Y) = 8^{1/8}·√√√Y`. -/
theorem B_term_bound_coeff (m K d' F : ℝ) (hm : 1 ≤ m)
    (hK : 0 ≤ (1 : ℝ) / K) (hdF : 0 ≤ d' / F) :
    Real.sqrt (Real.sqrt (Real.sqrt
      (m * (8 * Real.rpow ((1 : ℝ) / K) (1 / 8) +
        4 * Real.rpow (m * (d' / F)) (1 / 4)))))
    ≤ Real.rpow 64 (1 / 16) * (Real.rpow m (5 / 32) *
        (Real.rpow ((1 : ℝ) / K) (1 / 64) + Real.rpow (d' / F) (1 / 32))) := by
  have hmpos : (0 : ℝ) < m := by linarith
  set P := Real.rpow ((1 : ℝ) / K) (1 / 8) with hP
  set Q := Real.rpow (m * (d' / F)) (1 / 4) with hQ
  have hPnn : 0 ≤ P := Real.rpow_nonneg hK _
  have hQnn : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  have hle : m * (8 * P + 4 * Q) ≤ 8 * (m * (P + Q)) := by
    nlinarith [mul_nonneg hmpos.le hQnn]
  have hYnn : 0 ≤ m * (P + Q) :=
    mul_nonneg hmpos.le (add_nonneg hPnn hQnn)
  have h8Ynn : 0 ≤ 8 * (m * (P + Q)) := by linarith
  have h8 : Real.rpow (8 : ℝ) (1 / 8) = Real.rpow (64 : ℝ) (1 / 16) := by
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (8 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  calc Real.sqrt (Real.sqrt (Real.sqrt (m * (8 * P + 4 * Q))))
      ≤ Real.sqrt (Real.sqrt (Real.sqrt (8 * (m * (P + Q))))) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle))
    _ = Real.rpow (64 : ℝ) (1 / 16) *
          Real.sqrt (Real.sqrt (Real.sqrt (m * (P + Q)))) := by
        rw [sqrt_iterate_three (8 * (m * (P + Q))) h8Ynn,
          sqrt_iterate_three (m * (P + Q)) hYnn, ← h8]
        exact Real.mul_rpow (by norm_num) hYnn
    _ ≤ Real.rpow (64 : ℝ) (1 / 16) * (Real.rpow m (5 / 32) *
          (Real.rpow ((1 : ℝ) / K) (1 / 64) + Real.rpow (d' / F) (1 / 32))) :=
        mul_le_mul_of_nonneg_left (B_term_bound m K d' F hm hK hdF)
          (Real.rpow_nonneg (by norm_num) _)

/-- §9.1 `δ_min` **τ-term** bound: for the right-degree-reduction
profile `T(Δ) = Δ+1, α = 1/2`, the two degree terms `max(√√τ, τ)` with
`τ = 1/T(Δ)^{1-α}` are at most `(1/Δ)^{1/8}`. -/
theorem tau_term_bound (Delta : ℕ) (hΔ : 1 ≤ Delta)
    (hτlt : (1 : ℝ) / Real.rpow ((rightDegreeReductionProfile.T Delta : ℕ) : ℝ)
              (1 - rightDegreeReductionProfile.alpha) < 1) :
    max (Real.sqrt (Real.sqrt ((1 : ℝ) / Real.rpow ((rightDegreeReductionProfile.T Delta : ℕ) : ℝ)
              (1 - rightDegreeReductionProfile.alpha))))
        ((1 : ℝ) / Real.rpow ((rightDegreeReductionProfile.T Delta : ℕ) : ℝ)
              (1 - rightDegreeReductionProfile.alpha))
    ≤ Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 / 8) := by
  have hT : (rightDegreeReductionProfile.T Delta : ℕ) = Delta + 1 := rfl
  have hα : rightDegreeReductionProfile.alpha = 1 / 2 := rfl
  set τ := (1 : ℝ) / Real.rpow ((rightDegreeReductionProfile.T Delta : ℕ) : ℝ)
              (1 - rightDegreeReductionProfile.alpha) with hτdef
  have hDpos : (0 : ℝ) < (Delta : ℝ) := by exact_mod_cast hΔ
  have hD1pos : (0 : ℝ) < ((Delta + 1 : ℕ) : ℝ) := by positivity
  have hTrp : (0 : ℝ) < Real.rpow ((rightDegreeReductionProfile.T Delta : ℕ) : ℝ)
      (1 - rightDegreeReductionProfile.alpha) := by
    rw [hT]; exact Real.rpow_pos_of_pos hD1pos _
  have hτpos : 0 < τ := by rw [hτdef]; exact div_pos one_pos hTrp
  have hsqrt2 : Real.sqrt (Real.sqrt τ) = Real.rpow τ (1 / 4) := sqrt_iterate_two τ (le_of_lt hτpos)
  have hτle : τ ≤ Real.rpow τ (1 / 4) := by
    calc τ = Real.rpow τ 1 := (Real.rpow_one τ).symm
      _ ≤ Real.rpow τ (1 / 4) := Real.rpow_le_rpow_of_exponent_ge hτpos (le_of_lt hτlt) (by norm_num)
  rw [hsqrt2, max_eq_left hτle]
  have hτval : τ = Real.rpow ((Delta + 1 : ℕ) : ℝ) (-(1 / 2)) := by
    rw [hτdef, hT, hα]
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_neg (le_of_lt hD1pos), one_div]
  have hlhs : Real.rpow τ (1 / 4) = Real.rpow ((Delta + 1 : ℕ) : ℝ) (-(1 / 8)) := by
    rw [hτval]
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [← Real.rpow_mul (le_of_lt hD1pos)]; norm_num
  have hrhs : Real.rpow ((1 : ℝ) / (Delta : ℝ)) (1 / 8) = Real.rpow (Delta : ℝ) (-(1 / 8)) := by
    simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hDpos)]; norm_num
  rw [hlhs, hrhs]
  exact Real.rpow_le_rpow_of_nonpos hDpos (by exact_mod_cast Nat.le_succ Delta) (by norm_num)

/-- The §9.1 `δ_min` witness: the chained
`rdr(√(rdr (rmLeftReaderDeltaMin source |K| k)))` of the right-degree/switch/right-degree
sequence admits the displayed `OuterRMRRDeltaBoundWitness`, with the explicit positive
exponents `fieldExp = 1/16`, `dimExp = 5/32`, `subExp = 1/64`, `decExp = 1/32`,
`degExp = (1 - α)/4` and a profile-dependent constant coming from the lower
`Θ(Δ)` bound on `T(Δ)`.  The three `max3` terms are bounded by
`A_term_bound`, `B_term_bound`, and the generic `T(Δ)=Θ(Δ)` tau estimate. -/
noncomputable def lemma91_deltaMin_witness (source : ReedMullerDomainProfile) (K k Delta : ℕ)
    (profile : RightDegreeReductionProfile)
    (hk : 1 ≤ k) (hkF : k ≤ source.fieldCard / 2) (hFcard : 2 ≤ source.fieldCard)
    (hdim : 1 ≤ source.dimension) (hΔ : 1 ≤ Delta)
    (hτlt : (1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
              (1 - profile.alpha) < 1)
    (deltaMin : ℝ)
    (hdm : deltaMin =
      rightDegreeReductionDeltaMin profile Delta
        (Real.sqrt (rightDegreeReductionDeltaMin profile Delta
          (rmLeftReaderDeltaMin source K k)))) :
  OuterRMRRDeltaBoundWitness deltaMin
      source.decodingDegree k source.fieldCard K source.dimension Delta := by
  classical
  let cT : ℝ := Classical.choose profile.T_theta_linear
  let hCexists :
      ∃ C : ℝ, 0 < cT ∧ 0 < C ∧
        ∀ Δ : ℕ, 1 ≤ Δ →
          cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
            (profile.T Δ : ℝ) ≤ C * (Δ : ℝ) :=
    Classical.choose_spec profile.T_theta_linear
  let CT : ℝ := Classical.choose hCexists
  have hTlinear_spec : 0 < cT ∧ 0 < CT ∧
      ∀ Δ : ℕ, 1 ≤ Δ →
        cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
          (profile.T Δ : ℝ) ≤ CT * (Δ : ℝ) :=
    Classical.choose_spec hCexists
  have hcT : 0 < cT := hTlinear_spec.1
  have hTlinear :
      ∀ Δ : ℕ, 1 ≤ Δ →
        cT * (Δ : ℝ) ≤ (profile.T Δ : ℝ) ∧
          (profile.T Δ : ℝ) ≤ CT * (Δ : ℝ) :=
    hTlinear_spec.2.2
  set beta : ℝ := (1 - profile.alpha) / 4 with hbeta
  have hbeta_pos : 0 < beta := by
    rw [hbeta]
    linarith [profile.alpha_lt_one]
  set baseConstant : ℝ := Real.rpow 64 (1 / 16) with hbaseConstant
  set tauConstant : ℝ := Real.rpow cT (-beta) with htauConstant
  set C : ℝ := max baseConstant tauConstant with hC
  have hbaseConstant_pos : (0 : ℝ) < baseConstant := by
    rw [hbaseConstant]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have htauConstant_pos : (0 : ℝ) < tauConstant := by
    rw [htauConstant]
    exact Real.rpow_pos_of_pos hcT _
  have hCpos : (0 : ℝ) < C := by
    rw [hC]
    exact lt_of_lt_of_le hbaseConstant_pos (le_max_left _ _)
  have hCge1 : (1 : ℝ) ≤ C := by
    have hbase_ge : (1 : ℝ) ≤ baseConstant := by
      rw [hbaseConstant]
      exact Real.one_le_rpow (by norm_num) (by norm_num)
    rw [hC]
    exact le_trans hbase_ge (le_max_left _ _)
  have hbase_le_C : baseConstant ≤ C := by
    rw [hC]
    exact le_max_left _ _
  have htau_le_C : tauConstant ≤ C := by
    rw [hC]
    exact le_max_right _ _
  -- the three component bases
  set ratio := (((source.decodingDegree * (k + 1) : ℕ) : ℝ) / ((source.fieldCard - k : ℕ) : ℝ))
    with hratio
  set m : ℝ := (source.dimension : ℝ) with hm
  have hmge1 : (1 : ℝ) ≤ m := by
    rw [hm]; exact_mod_cast hdim
  refine
    { constant := C
      fieldExponent := 1 / 16
      subfieldExponent := 1 / 64
      decodingExponent := 1 / 32
      degreeExponent := beta
      dimensionExponent := 5 / 32
      constant_pos := hCpos
      fieldExponent_pos := by norm_num
      subfieldExponent_pos := by norm_num
      decodingExponent_pos := by norm_num
      degreeExponent_pos := hbeta_pos
      dimensionExponent_nonneg := by norm_num
      bound := ?_ }
  rw [hdm]
  -- decompose the chained δ_min into max3 form
  have hdecomp :
      rightDegreeReductionDeltaMin profile Delta
        (Real.sqrt (rightDegreeReductionDeltaMin profile Delta
          (rmLeftReaderDeltaMin source K k)))
      = max (max
          (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ratio))))
          (Real.sqrt (Real.sqrt (Real.sqrt
            (m * (8 * Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 8) +
              4 * Real.rpow (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4)))))))
          (max (Real.sqrt (Real.sqrt
              ((1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
                (1 - profile.alpha))))
            ((1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
                (1 - profile.alpha))) := by
    unfold rightDegreeReductionDeltaMin
    rw [show rmLeftReaderDeltaMin source K k =
          max (Real.sqrt ratio)
            (m * (8 * Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 8) +
              4 * Real.rpow (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
                (source.fieldCard : ℝ)) (1 / 4))) from rfl]
    simp only [sqrt_max]
    rw [max_assoc]
  rw [hdecomp, max3]
  -- bound each of the three terms
  -- term A
  have hratrange : ratio ≤ 4 * (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ)) := by
    rw [hratio]; exact ratio_bound_91 source.decodingDegree k source.fieldCard hk hkF hFcard
  have hratnn : 0 ≤ ratio := by rw [hratio]; positivity
  have hXnn : 0 ≤ (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ)) := by positivity
  have hA := A_term_bound ratio
    (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ)) hratnn hXnn hratrange
  -- term B
  have hKnn : 0 ≤ (1 : ℝ) / (K : ℝ) := by positivity
  have hdFnn : 0 ≤ (source.decodingDegree : ℝ) / (source.fieldCard : ℝ) := by positivity
  have hBbase : (((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard : ℝ))
      = m * ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) := by
    rw [hm]; push_cast; ring
  have hB := B_term_bound_coeff m (K : ℝ) (source.decodingDegree : ℝ) (source.fieldCard : ℝ)
    hmge1 hKnn hdFnn
  rw [← hBbase] at hB
  -- the three target terms and their `≤` bounds
  have hKnn0 : 0 ≤ Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) := Real.rpow_nonneg hKnn _
  have hdFnn0 : 0 ≤ Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32) :=
    Real.rpow_nonneg hdFnn _
  -- A ≤ C·T1
  have hAfin : Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ratio)))
      ≤ C * Real.rpow (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ))
          (1 / 16) := by
    have h4le : Real.rpow (4 : ℝ) (1 / 16) ≤ Real.rpow (64 : ℝ) (1 / 16) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    calc Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ratio)))
        ≤ Real.rpow (4 : ℝ) (1 / 16) *
            Real.rpow (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ))
              (1 / 16) := hA
      _ ≤ baseConstant *
            Real.rpow (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ))
              (1 / 16) := by
          rw [hbaseConstant]
          exact mul_le_mul_of_nonneg_right h4le (Real.rpow_nonneg hXnn _)
      _ ≤ C * Real.rpow (((source.decodingDegree * k : ℕ) : ℝ) / (source.fieldCard : ℝ))
            (1 / 16) :=
          mul_le_mul_of_nonneg_right hbase_le_C (Real.rpow_nonneg hXnn _)
  -- B ≤ C·m^{5/32}·(...)
  have hBfin : Real.sqrt (Real.sqrt (Real.sqrt
        (m * (8 * Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 8) +
          4 * Real.rpow (((source.dimension * source.decodingDegree : ℕ) : ℝ) /
            (source.fieldCard : ℝ)) (1 / 4)))))
      ≤ C * Real.rpow m (5 / 32) *
          (Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) +
            Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32)) := by
    have hmrp : 0 ≤ Real.rpow m (5 / 32) := Real.rpow_nonneg (by linarith) _
    have hsum : 0 ≤ Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) +
        Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32) := by linarith
    have hbase64_le : Real.rpow (64 : ℝ) (1 / 16) ≤ C := by
      rw [← hbaseConstant]
      exact hbase_le_C
    calc Real.sqrt (Real.sqrt (Real.sqrt _))
        ≤ Real.rpow (64 : ℝ) (1 / 16) * (Real.rpow m (5 / 32) *
            (Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) +
              Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32))) := hB
      _ ≤ C * (Real.rpow m (5 / 32) *
            (Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) +
              Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32))) :=
          mul_le_mul_of_nonneg_right hbase64_le (mul_nonneg hmrp hsum)
      _ = C * Real.rpow m (5 / 32) *
            (Real.rpow ((1 : ℝ) / (K : ℝ)) (1 / 64) +
              Real.rpow ((source.decodingDegree : ℝ) / (source.fieldCard : ℝ)) (1 / 32)) := by
          ring
  -- τ ≤ C·T3
  have hτfin : max (Real.sqrt (Real.sqrt
          ((1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
            (1 - profile.alpha))))
        ((1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
            (1 - profile.alpha))
      ≤ C * Real.rpow ((1 : ℝ) / (Delta : ℝ)) beta := by
    set τ := (1 : ℝ) / Real.rpow ((profile.T Delta : ℕ) : ℝ)
        (1 - profile.alpha) with hτdef
    have hDpos : (0 : ℝ) < (Delta : ℝ) := by exact_mod_cast hΔ
    have hTposNat : 0 < profile.T Delta := profile.T_pos Delta
    have hTpos : (0 : ℝ) < (profile.T Delta : ℝ) := by exact_mod_cast hTposNat
    have hTrp : (0 : ℝ) < Real.rpow ((profile.T Delta : ℕ) : ℝ)
        (1 - profile.alpha) := Real.rpow_pos_of_pos hTpos _
    have hτpos : 0 < τ := by
      rw [hτdef]
      exact div_pos one_pos hTrp
    have hsqrt2 : Real.sqrt (Real.sqrt τ) = Real.rpow τ (1 / 4) :=
      sqrt_iterate_two τ (le_of_lt hτpos)
    have hτle : τ ≤ Real.rpow τ (1 / 4) := by
      calc τ = Real.rpow τ 1 := (Real.rpow_one τ).symm
        _ ≤ Real.rpow τ (1 / 4) :=
            Real.rpow_le_rpow_of_exponent_ge hτpos (le_of_lt hτlt) (by norm_num)
    have hmax_le : max (Real.sqrt (Real.sqrt τ)) τ ≤ Real.rpow τ (1 / 4) := by
      rw [hsqrt2]
      exact max_le (le_refl _) hτle
    have hτval : τ = Real.rpow ((profile.T Delta : ℕ) : ℝ) (-(1 - profile.alpha)) := by
      rw [hτdef]
      simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
      rw [Real.rpow_neg (le_of_lt hTpos), one_div]
    have hquarter : Real.rpow τ (1 / 4) =
        Real.rpow ((profile.T Delta : ℕ) : ℝ) (-beta) := by
      rw [hτval]
      simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
      rw [← Real.rpow_mul (le_of_lt hTpos)]
      rw [hbeta]
      ring_nf
    have hTlower : cT * (Delta : ℝ) ≤ (profile.T Delta : ℝ) := (hTlinear Delta hΔ).1
    have hcDpos : (0 : ℝ) < cT * (Delta : ℝ) := mul_pos hcT hDpos
    have hpow_le :
        Real.rpow ((profile.T Delta : ℕ) : ℝ) (-beta) ≤
          Real.rpow (cT * (Delta : ℝ)) (-beta) :=
      Real.rpow_le_rpow_of_nonpos hcDpos hTlower (by linarith [hbeta_pos])
    have hmul :
        Real.rpow (cT * (Delta : ℝ)) (-beta) =
          tauConstant * Real.rpow (Delta : ℝ) (-beta) := by
      rw [htauConstant]
      exact Real.mul_rpow (le_of_lt hcT) (le_of_lt hDpos)
    have hDeltaInv :
        Real.rpow ((1 : ℝ) / (Delta : ℝ)) beta =
          Real.rpow (Delta : ℝ) (-beta) := by
      simp only [show ∀ x y : ℝ, Real.rpow x y = x ^ y from fun _ _ => rfl]
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (le_of_lt hDpos)]
      ring_nf
    have htarget_nonneg : 0 ≤ Real.rpow ((1 : ℝ) / (Delta : ℝ)) beta :=
      Real.rpow_nonneg (by positivity) _
    calc max (Real.sqrt (Real.sqrt τ)) τ
        ≤ Real.rpow τ (1 / 4) := hmax_le
      _ = Real.rpow ((profile.T Delta : ℕ) : ℝ) (-beta) := hquarter
      _ ≤ Real.rpow (cT * (Delta : ℝ)) (-beta) := hpow_le
      _ = tauConstant * Real.rpow (Delta : ℝ) (-beta) := hmul
      _ = tauConstant * Real.rpow ((1 : ℝ) / (Delta : ℝ)) beta := by rw [hDeltaInv]
      _ ≤ C * Real.rpow ((1 : ℝ) / (Delta : ℝ)) beta :=
          mul_le_mul_of_nonneg_right htau_le_C htarget_nonneg
  -- each LHS term is bounded by its `max3` component
  exact max_le
    (max_le (le_trans hAfin (le_max_left _ _))
      (le_trans hBfin (le_trans (le_max_left _ _) (le_max_right _ _))))
    (le_trans hτfin (le_trans (le_max_right _ _) (le_max_right _ _)))


end

end
end PCP.MRTwoQuery
