import PCP.HarshaSudan.AroraSudan.FrontierChecks
import PCP.HarshaSudan.AroraSudan.Sampling

/-!
# Lemma 5 of Harsha–Sudan with circuit size

Lemma 5 of Harsha–Sudan, *Small PCPs with low query complexity*, is Lemma 31 of Arora–Sudan,
*Improved low-degree testing and its applications*: a `p`-prover MIP verifier with perfect
completeness and soundness `ε` becomes a `(p+3)`-prover verifier with randomness
`r + O(log a)` and answer length polylogarithmic in the original answer length `a`. This file
combines the cube arithmetization (`exists_primeField_cube_factory_of_certificate`) with the
composed verifier of Arora–Sudan Appendix B to prove it for the circuit-size-bounded class
`MIPMembershipCS`, with soundness `α·ε^{1/(2p+2)}` (the paper omits the constant `α`,
`ERRATA.md` E166): `exists_composedVerifier_at_cubeScale` at one scale, then
`exists_composedMembershipCS` and `lemma5_cs` at all input lengths.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open PCP.HarshaSudan.AroraSafra

noncomputable section

/-- Over a nonempty finite sample space, probability-one acceptance is acceptance on every
sample.  This turns the input verifier's perfect-completeness witness into the pointwise answers
used by the honest cube proof. -/
theorem forall_of_eventProb_eq_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) (hE : Probability.eventProb E = 1) : ∀ ω, E ω := by
  classical
  intro ω₀
  by_contra hω₀
  have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hsum : (∑ ω : Ω, Probability.propIndicator (E ω)) < ∑ _ω : Ω, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun ω _ => ?_) ⟨ω₀, Finset.mem_univ _, ?_⟩
    · by_cases hω : E ω <;> simp [Probability.propIndicator, hω]
    · simp [Probability.propIndicator, hω₀]
  have hone : (∑ ω : Ω, Probability.propIndicator (E ω)) / (Fintype.card Ω : ℝ) = 1 := hE
  rw [div_eq_one_iff_eq (ne_of_gt hcard)] at hone
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hsum
  rw [hone] at hsum
  exact lt_irrefl _ hsum

/-- With `mv = (z+6)⌊M/c⌋ + 1`, `k = 2^(c+1)` and cube degree `d = 6·(4·mv·(k-1)) + 1`, the scale
`M` is at most the composed answer length `composedAnswerBitBudget cq d (d(5+p))`. This converts
a circuit-size bound polynomial in `M` into one polynomial in the output answer length, as
Arora–Sudan Definition 5 requires. -/
theorem cubeScale_le_composedAnswerBitBudget (p z M c cq : ℕ)
    (hM4 : 4 ≤ M) (hcdef : Nat.clog 2 M = c) (hcq : 0 < cq) :
    let mv := (z + 6) * (M / c) + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    M ≤ composedAnswerBitBudget cq d (d * (5 + p)) := by
  dsimp only
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  have hcpos : 0 < c := by
    rw [← hcdef]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hMpow : M ≤ 2 ^ c := by
    rw [← hcdef]
    exact Nat.le_pow_clog (b := 2) (by norm_num) M
  have hkM : M ≤ k := by
    calc
      M ≤ 2 ^ c := hMpow
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = k := rfl
  have hmvpos : 0 < mv := by dsimp only [mv]; omega
  have hkpos : 2 ≤ k := by
    dsimp only [k]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkd : k ≤ d := by
    dsimp only [d]
    have hpred : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    nlinarith
  have hcoeff : d ≤ composedAnswerCoeffCount d (d * (5 + p)) := by
    unfold composedAnswerCoeffCount
    have hsquare : d ≤ (d + 1) ^ 2 := by nlinarith
    exact hsquare.trans ((le_max_left _ _).trans (le_max_right _ _))
  unfold composedAnswerBitBudget
  have hmul : composedAnswerCoeffCount d (d * (5 + p)) ≤
      composedAnswerCoeffCount d (d * (5 + p)) * cq :=
    Nat.le_mul_of_pos_right _ hcq
  calc
    M ≤ k := hkM
    _ ≤ d := hkd
    _ ≤ composedAnswerCoeffCount d (d * (5 + p)) := hcoeff
    _ ≤ composedAnswerCoeffCount d (d * (5 + p)) * cq := hmul
    _ ≤ 2 + composedAnswerCoeffCount d (d * (5 + p)) * cq := by omega

/-- Randomness of the composed verifier. If `|F| ≤ 2^cq`, `m·cq ≤ X` and `N ≤ m`, and the inner
sampler and the composed sampler use `r₂ ≤ ⌈log₂ |F|^N⌉ + t` and
`r' ≤ ⌈log₂ |ComposedSample F m rr r₂ p 5|⌉ + t + 1` random bits, then
`r' ≤ rr + (p+7)X + 2t + 1`. -/
theorem composedSamplerRandomness_le
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m N rr r₂ r' p cq t X : ℕ) (hm : 0 < m) (hNm : N ≤ m)
    (hcard : Fintype.card F ≤ 2 ^ cq) (hmcq : m * cq ≤ X)
    (hr₂ : r₂ ≤ Nat.clog 2 (Fintype.card F ^ N) + t)
    (hr' : r' ≤ Nat.clog 2 (Fintype.card (ComposedSample F m rr r₂ p (3 + 2))) +
      (t + 1)) :
    r' ≤ rr + (p + 7) * X + 2 * t + 1 := by
  have hcq : Nat.clog 2 (Fintype.card F) ≤ cq := Nat.clog_le_of_le_pow hcard
  have hinnerClog : Nat.clog 2 (Fintype.card F ^ N) ≤ X := by
    calc
      Nat.clog 2 (Fintype.card F ^ N) ≤ N * Nat.clog 2 (Fintype.card F) :=
        clog_pow_le _ _
      _ ≤ N * cq := Nat.mul_le_mul_left N hcq
      _ ≤ m * cq := Nat.mul_le_mul_right cq hNm
      _ ≤ X := hmcq
  have hr₂X : r₂ ≤ X + t := hr₂.trans (Nat.add_le_add_right hinnerClog t)
  have hsample := clog_card_composedSample_le F m rr r₂ p (3 + 2) cq hcard
  have hcqX : cq ≤ X := by
    exact (Nat.le_mul_of_pos_left cq hm).trans hmcq
  have hcoords : cq * (p * m + 3 * m + 2 + 1) ≤ (p + 6) * X := by
    calc
      cq * (p * m + 3 * m + 2 + 1) = (p + 3) * (m * cq) + 3 * cq := by ring
      _ ≤ (p + 3) * X + 3 * X :=
        Nat.add_le_add (Nat.mul_le_mul_left (p + 3) hmcq) (Nat.mul_le_mul_left 3 hcqX)
      _ = (p + 6) * X := by ring
  have hsample' : Nat.clog 2
      (Fintype.card (ComposedSample F m rr r₂ p (3 + 2))) ≤
        rr + r₂ + (p + 6) * X := by
    exact hsample.trans (Nat.add_le_add_left hcoords (rr + r₂))
  calc
    r' ≤ Nat.clog 2 (Fintype.card (ComposedSample F m rr r₂ p (3 + 2))) +
        (t + 1) := hr'
    _ ≤ (rr + r₂ + (p + 6) * X) + (t + 1) := Nat.add_le_add_right hsample' _
    _ ≤ (rr + (X + t) + (p + 6) * X) + (t + 1) := by
      omega
    _ = rr + (p + 7) * X + 2 * t + 1 := by ring

/-- Lemma 31 of Arora–Sudan at one scale `M`. Let `V₁` be a `p`-prover verifier with perfect
completeness, soundness `ε ≤ 1` and decision circuits of size `s ≤ (aa+2)^z`, let the scale
parameters satisfy the hypotheses of `cubeCapacity_schedule`, let `t` satisfy
`1/2^t ≤ ρ²/2` with `ρ = ε^{1/(2p+2)}`, and let `h11` be the plane–point list-decoding bound
with constants `c₀, c₁`. Then there are a prime `q` with `⌈log₂ q⌉ ≤ A + B·c` and a
`(p+3)`-prover verifier over `ZMod q` with answer length `composedAnswerBitBudget ⌈log₂ q⌉ d D`,
bounded randomness and decision-circuit size, perfect completeness and soundness
`(14 + 4·2^p)·ρ`. -/
theorem exists_composedVerifier_at_cubeScale
    {p aa z M c c₀ c₁ rr : ℕ} [NeZero (p * aa)]
    {OrigStmt Q : Type} [Fintype Q] [DecidableEq Q]
    (hAaM : aa + 2 ≤ 2 ^ M)
    (hcdef : Nat.clog 2 M = c)
    (hM4 : 4 ≤ M) (hsq : c ^ 2 ≤ M) (hpM : p ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ)
    (ht : (1 : ℝ) / 2 ^ t ≤
      (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 / 2)
    (h11 : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 → 0 < d →
      (c₀ : ℝ) * d * ((m : ℝ) / δ) ^ c₁ ≤ (Fintype.card K : ℝ) →
      (4 : ℝ) * (d + 1) ≤ (δ / 2) * (Fintype.card K : ℝ) →
      ((degreeLEPolynomialFinset K m d).card : ℝ) *
          Real.exp (-((δ / 2) / 2 * (Fintype.card K : ℝ) ^ m) *
            (Real.log ((δ / 2) * (Fintype.card K : ℝ) / 2) - 1)) < 1 →
      ∀ (f : (Fin m → K) → K) (fp : PlanesOracle K m)
        (L : Finset (MvPolynomial (Fin m) K)),
        PlanesOracleDegreeLE fp d → IsHeavyList f d (δ / 2) L →
        Probability.eventProb (outsideListAccepts f fp L) ≤ δ)
    (V₁ : MIPVerifier p OrigStmt Q rr aa)
    (s : ℕ) (hsize : ∀ φ R, CubeDecisionCertificate (V₁.decisionFunction φ R) s)
    (hsPoly : s ≤ (aa + 2) ^ z)
    (Lang : OrigStmt → Prop)
    (hcomplete : V₁.CompletenessAtLeast 1 Lang)
    (hsound : V₁.SoundnessBelow ε Lang) :
    let u := (z + 6) * (M / c)
    let mv := u + 1
    let k := 2 ^ (c + 1)
    let m := 4 * mv + 4 * mv + 1
    let N := 4 * mv
    let d := 6 * (4 * mv * (k - 1)) + 1
    let D := d * (5 + p)
    let rho := ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))
    let Ceps := 1 + Nat.clog 2
      (⌈(42 + 16 * Real.exp 2) / rho ^ (c₁ + 4)⌉₊ + 1)
    let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
    let A := Ceps + (c₁ + 2) * (Cbase + 3)
    let B := 3 * (c₁ + 2)
    ∃ (q : ℕ) (hq : q.Prime),
      haveI hq0 : NeZero q := ⟨hq.ne_zero⟩
      haveI := Fact.mk hq
      haveI : Fintype (ZMod q) := @ZMod.fintype q hq0
      haveI : Fintype (ComposedQuestion (ZMod q) Q m rr (3 + 2 + p)) := inferInstance
      Fintype.card (ZMod q) = q ∧
      Nat.clog 2 q ≤ A + B * c ∧
      m * Nat.clog 2 q ≤ (8 * (z + 6) + 9) * (A + B) * M ∧
      d * Nat.clog 2 q ≤ 100 * (z + 7) * (A + B) * M ^ 3 ∧
      ∃ (r₂ r' : ℕ)
        (V : MIPVerifier (p + 3) OrigStmt
          (ComposedQuestion (ZMod q) Q m rr (3 + 2 + p)) r'
          (composedAnswerBitBudget (Nat.clog 2 q) d D)),
        r₂ ≤ Nat.clog 2 (Fintype.card (ZMod q) ^ N) + t ∧
        r' ≤ Nat.clog 2
          (Fintype.card (ComposedSample (ZMod q) m rr r₂ p (3 + 2))) + (t + 1) ∧
        (∀ φ R, CubeDecisionCertificate (V.decisionFunction φ R)
          (composedFrontierAcceptBound p (Nat.clog 2 q) d D)) ∧
        V.CompletenessAtLeast 1 Lang ∧
        V.SoundnessBelow ((14 + 4 * 2 ^ p) * rho) Lang := by
  classical
  dsimp only
  let u := (z + 6) * (M / c)
  let mv := u + 1
  let k := 2 ^ (c + 1)
  let m := 4 * mv + 4 * mv + 1
  let N := 4 * mv
  let h := 4 * mv * (k - 1)
  let d := 6 * h + 1
  let D := d * (5 + p)
  let E := errorDegree h d k
  let rho := ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))
  let Ceps := 1 + Nat.clog 2
    (⌈(42 + 16 * Real.exp 2) / rho ^ (c₁ + 4)⌉₊ + 1)
  let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
  let A := Ceps + (c₁ + 2) * (Cbase + 3)
  let B := 3 * (c₁ + 2)
  obtain ⟨q, hq, hcard, hqAffine, hrandom, hanswer, hsc, H, hH, tagAll, code, hHcard,
      hfactory⟩ :=
    exists_primeField_cube_factory_of_certificate
      (p := p) (aa := aa) (z := z) (M := M) (c := c) (c₀ := c₀) (c₁ := c₁)
      CubeDecisionCertificate (fun _ _ h => h)
      hAaM hcdef hM4 hsq hpM ε hε hε1 t ht
  let hq0 : NeZero q := ⟨hq.ne_zero⟩
  let : Fact q.Prime := Fact.mk hq
  let : Fintype (ZMod q) := @ZMod.fintype q hq0
  let tag : Fin p → H := fun i => tagAll i.castSucc
  let ρ : BlockProjection (ZMod q) m p := cubeBlockProjection tag
  have hdata : ∀ (φ : OrigStmt) (R : RandTape rr),
      ∃ (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
        (polB : Fin 3 → Cube.Addr H mv → Bool),
        (∀ P : MvPolynomial (Fin m) (ZMod q),
            (cubeCircuit H hH mv lit (fun j x => polVal (polB j x))).ValidProof P →
            V₁.decisionFunction φ R (answerFlatten p aa fun i b =>
              boolOf (MvPolynomial.eval (blockBitLoc code b) (ρ.pullback i P))) = true) ∧
        ∀ answers : Fin p → Answer aa,
          V₁.decisionFunction φ R (answerFlatten p aa answers) = true →
          ∃ P : MvPolynomial (Fin m) (ZMod q),
            P.totalDegree ≤ d ∧
            (cubeCircuit H hH mv lit (fun j x => polVal (polB j x))).ValidProof P ∧
            ∀ i, ρ.pullback i P = cubeBlockPolynomial H code (answers i) := by
    intro φ R
    simpa only [u, mv, m, h, d, tag, ρ, hHcard] using
      hfactory (V₁.decisionFunction φ R) s (hsize φ R) hsPoly
  choose lit polB harith honest using hdata
  let circuit :=
    fun φ R => cubeCircuit H hH mv (lit φ R) (fun j x => polVal (polB φ R j x))
  have hpointwise : ∀ (φ : OrigStmt), Lang φ →
      ∃ strat : MIPVerifier.Provers p Q aa, ∀ R, V₁.accepts φ strat R := by
    intro φ hφ
    obtain ⟨strat, hstrat⟩ := hcomplete φ hφ
    have heq : V₁.acceptanceProb φ strat = 1 :=
      le_antisymm (Probability.eventProb_le_one _) hstrat
    exact ⟨strat, forall_of_eventProb_eq_one _ heq⟩
  choose strat hstrat using hpointwise
  let blockPoly : OrigStmt → Fin p → Q → MvPolynomial (Fin m) (ZMod q) :=
    fun φ i question => if hφ : Lang φ then
      cubeBlockPolynomial H code (strat φ hφ i question) else 0
  have hhonest : ∀ (φ : OrigStmt) (hφ : Lang φ) (R : RandTape rr),
      ∃ P : MvPolynomial (Fin m) (ZMod q),
        P.totalDegree ≤ d ∧ (circuit φ R).ValidProof P ∧
        ∀ i, ρ.pullback i P = blockPoly φ i (V₁.query φ R i) := by
    intro φ hφ R
    have haccept : V₁.decisionFunction φ R
        (answerFlatten p aa fun i => strat φ hφ i (V₁.query φ R i)) = true := by
      rw [MIPVerifier.decisionFunction_apply]
      exact hstrat φ hφ R
    obtain ⟨P, hPdeg, hP, hpull⟩ :=
      honest φ R (fun i => strat φ hφ i (V₁.query φ R i)) haccept
    refine ⟨P, hPdeg, ?_, ?_⟩
    · exact hP
    · intro i
      simpa only [blockPoly, hφ, ↓reduceDIte] using hpull i
  choose P hPdeg hPvalid hPpull using hhonest
  let f : OrigStmt → RandTape rr → MvPolynomial (Fin m) (ZMod q) :=
    fun φ R => if hφ : Lang φ then P φ hφ R else 0
  have hblock : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape rr) (i : Fin p),
      blockPoly φ i (V₁.query φ R i) = ρ.pullback i (f φ R) := by
    intro φ hφ R i
    simpa only [blockPoly, f, hφ, ↓reduceDIte] using (hPpull φ hφ R i).symm
  have hsat : ∀ (φ : OrigStmt), Lang φ → ∀ R : RandTape rr,
      (circuit φ R).ValidProof (f φ R) := by
    intro φ hφ R
    simpa only [f, hφ, ↓reduceDIte] using hPvalid φ hφ R
  have hplanedeg : ∀ (φ : OrigStmt), Lang φ → ∀ (R : RandTape rr)
      (plane : HSPlane (ZMod q) m),
      (plane.restrict (f φ R)).totalDegree ≤ d := by
    intro φ hφ R plane
    exact (plane.totalDegree_restrict_le (f φ R)).trans (by
      simpa only [f, hφ, ↓reduceDIte] using hPdeg φ hφ R)
  have hqpow : Fintype.card (ZMod q) ≤ 2 ^ Nat.clog 2 q := by
    rw [hcard]
    exact Nat.le_pow_clog (by norm_num) q
  have hcq : 0 < Nat.clog 2 q := Nat.clog_pos (by norm_num) (hq.two_le)
  let : NeZero (Nat.clog 2 q) := ⟨hcq.ne'⟩
  have hsampleNonempty : Nonempty (Fin N → ZMod q) := ⟨fun _ => 0⟩
  let : Nonempty (Fin N → ZMod q) := hsampleNonempty
  let r₂ := Nat.clog 2 (q^N)+t
  let samp₂ := primePointSampler q N t
  have hr₂ : r₂ ≤ Nat.clog 2 (Fintype.card (Fin N → ZMod q))+t := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact le_rfl
  have hsamp₂ := primePointSampler_eventProb q N t
  let V₂ := tapeCircuitVerifier (m := m) (h := 4 * mv * (H.card - 1))
    (k := H.card) samp₂
  have hV₂spec : V₂.Spec d
      ((errorDegree (4 * mv * (H.card - 1)) d H.card : ℝ) /
          (Fintype.card (ZMod q) : ℝ) + 1 / 2 ^ t) := by
    exact tapeCircuitVerifier_spec hsamp₂ d
  have hcurvek : ∀ (φ : OrigStmt), Lang φ →
      ∀ (sample : ComposedSample (ZMod q) m rr r₂ p (3 + 2)) (j : Fin m),
      (composedCurve V₂ ρ (circuit φ) sample j).totalDegree ≤ 3 + 2 + p := by
    intro φ hφ sample j
    simpa only [composedCurve, composedCurvePoints, curvePoints, curveOf] using
      curveOf_totalDegree_le
        (Fin.append (V₂.queries (circuit φ sample.outer) sample.inner)
          (fun i => ρ.rho i (sample.anchors i)))
        ⟨sample.t₁, sample.t₁_nonForced⟩ sample.ldtPoint hsc.forced j
  have hcurveD : ∀ (φ : OrigStmt), Lang φ →
      ∀ sample : ComposedSample (ZMod q) m rr r₂ p (3 + 2),
      (MvPolynomial.bind₁ (composedCurve V₂ ρ (circuit φ) sample)
        (f φ sample.outer)).totalDegree ≤ D := by
    intro φ hφ sample
    have hcurve := bind₁_curveOf_totalDegree_le
        (Fin.append (V₂.queries (circuit φ sample.outer) sample.inner)
          (fun i => ρ.rho i (sample.anchors i)))
        ⟨sample.t₁, sample.t₁_nonForced⟩ sample.ldtPoint hsc.forced
        (f φ sample.outer) (by simpa only [f, hφ, ↓reduceDIte] using hPdeg φ hφ sample.outer)
    have hcurve' :
        (MvPolynomial.bind₁
          (curveOf
            (Fin.append (V₂.queries (circuit φ sample.outer) sample.inner)
              (fun i => ρ.rho i (sample.anchors i)))
            sample.t₁ sample.ldtPoint) (f φ sample.outer)).totalDegree ≤ D := by
      exact hcurve.trans_eq (by dsimp only [D])
    change
      (MvPolynomial.bind₁
        (PCP.MRAlmostLinear.ppcptoInterpolatingCoordinatePolynomial
          (Finset.univ : Finset (Fin (3 + 2 + p + 1)))
          (curveCoord (3 + 2 + p) sample.t₁)
          (Fin.snoc
            (Fin.append (V₂.queries (circuit φ sample.outer) sample.inner)
              (fun i => ρ.rho i (sample.anchors i)))
            sample.ldtPoint))
        (f φ sample.outer)).totalDegree ≤ D
    exact hcurve'
  let : Nonempty (NonForcedParam (ZMod q) (3 + 2 + p)) := hsc.nonempty
  have hnodes : 3+2+p < q := by simpa only [hcard] using hsc.card_gt
  let r' := Nat.clog 2 (primeComposedSampleCount q m rr r₂ p (3+2))+(t+1)
  let samp := primeComposedSampler q m rr r₂ p (3+2) (t+1) hnodes
  have hr' : r' ≤ Nat.clog 2
      (Fintype.card (ComposedSample (ZMod q) m rr r₂ p (3+2)))+(t+1) := by
    rw [card_primeComposedSample q m rr r₂ p (3+2) hnodes]
  have hsamp := primeComposedSampler_eventProb q m rr r₂ p (3+2) (t+1) hnodes
  let V := composedMIPVerifier V₂ ρ V₁.query circuit (Nat.clog 2 q) d D samp
  have hVcomplete : V.CompletenessAtLeast 1 Lang := by
    exact composedMIPVerifier_completenessAtLeast V₂
      (fun C P hP R => tapeCircuitVerifier_completeness samp₂ C P hP R)
      ρ V₁.query circuit (Nat.clog 2 q) d D samp hqpow blockPoly f Lang hblock
      (fun φ hφ R => hsat φ hφ R) hsc.forced hplanedeg hcurvek hcurveD
  have hB2 : ∀ (φ : OrigStmt), ¬ Lang φ →
      ∀ stratOut : MIPVerifier.Provers (p + 3)
        (ComposedQuestion (ZMod q) Q m rr (3 + 2 + p))
        (composedAnswerBitBudget (Nat.clog 2 q) d D),
      composedAcceptanceProb V₂ ρ (V₁.query φ) (circuit φ)
        (decodeComposedProvers (ZMod q) (Nat.clog 2 q) d D stratOut) ≤
          (13 + 4 * 2 ^ p) * rho := by
    intro φ hφ stratOut
    let π := decodeComposedProvers (ZMod q) (Nat.clog 2 q) d D stratOut
    have houter : ∀ σ : Fin p → Q → Answer aa,
        Probability.eventProb (fun R : RandTape rr =>
          V₁.accept φ R (fun i => σ i (V₁.query φ R i)) = true) ≤ ε := by
      intro σ
      exact le_of_lt (hsound φ hφ σ)
    have hgdeg : ∀ (R : RandTape rr)
        (forced : Fin (3 + 2 + p) → (Fin m → ZMod q))
        (t₀ : NonForcedParam (ZMod q) (3 + 2 + p)) (w : Fin m → ZMod q),
        (π.curves R (curveOf forced t₀.1 w)).totalDegree ≤ d * (3 + 2 + p) := by
      intro R forced t₀ w
      simpa only [π, decodeComposedProvers, D] using
        (ComposedAnswerAlphabet.curvePoly_totalDegree_le
          (decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D
            (stratOut (curveIdx p)
              (Sum.inr (Sum.inr (Sum.inr
                (R, curveCoeffs (3 + 2 + p) (curveOf forced t₀.1 w))))))))
    have hplanes : ∀ R : RandTape rr, PlanesOracleDegreeLE (π.planes R) d := by
      intro R plane
      dsimp only [π, decodeComposedProvers]
      generalize decodeComposedAnswerExact (ZMod q) (Nat.clog 2 q) d D
        (stratOut (planeIdx p) (Sum.inr (Sum.inr (Sum.inl (R, plane))))) = x
      rcases x with value | bounded | bounded
      · simp [ComposedAnswerAlphabet.planePoly]
      · exact (mem_degreeLEPolynomialFinset bounded.1).mp bounded.2
      · simp [ComposedAnswerAlphabet.planePoly]
    exact composedAcceptanceProb_le_of_outerSoundness c₀ c₁ h11 V₂ hV₂spec
      (by positivity) ρ (V₁.query φ) (circuit φ) (V₁.accept φ) ε hε houter π
      hsc.rho_le_one (by dsimp only [d, h]; positivity) hsc.nonempty.some hsc.forced
      hgdeg hplanes hsc.field hsc.mean hsc.union hsc.beta hsc.betab
      (fun _ P b => boolOf (MvPolynomial.eval (blockBitLoc code b) P))
      (by
        intro R j _ hvalid
        rw [← MIPVerifier.decisionFunction_apply]
        exact harith φ R j hvalid)
      hsc.curve (by simpa only [E, h, k, hHcard] using hsc.inner)
  have hsamplerSlack : (1 : ℝ) / 2 ^ (t + 1) < rho := by
    have hrhoSquare : rho ^ 2 / 4 < rho := by
      nlinarith [hsc.rho_pos, hsc.rho_le_one]
    calc
      (1 : ℝ) / 2 ^ (t + 1) = ((1 : ℝ) / 2 ^ t) / 2 := by
        rw [pow_succ]
        ring
      _ ≤ (rho ^ 2 / 2) / 2 := by gcongr
      _ = rho ^ 2 / 4 := by ring
      _ < rho := hrhoSquare
  have hVsound : V.SoundnessBelow ((14 + 4 * 2 ^ p) * rho) Lang := by
    intro φ hφ stratOut
    have hacceptance : V.acceptanceProb φ stratOut =
        Probability.eventProb (fun R' : RandTape r' =>
          composedAccept V₂ ρ (V₁.query φ) (circuit φ)
            (decodeComposedProvers (ZMod q) (Nat.clog 2 q) d D stratOut) (samp R')) := by
      apply congrArg Probability.eventProb
      funext R'
      exact propext
        (composedMIPVerifier_accepts_iff V₂ ρ V₁.query circuit
          (Nat.clog 2 q) d D samp φ stratOut R')
    rw [hacceptance]
    have hsample := hsamp (fun sample =>
      composedAccept V₂ ρ (V₁.query φ) (circuit φ)
        (decodeComposedProvers (ZMod q) (Nat.clog 2 q) d D stratOut) sample)
    have hbound := hB2 φ hφ stratOut
    rw [composedAcceptanceProb] at hbound
    nlinarith
  have hfrontier : ∀ φ R, CubeDecisionCertificate (V.decisionFunction φ R)
      (composedFrontierAcceptBound p (Nat.clog 2 q) d D) :=
    composedMIPVerifier_frontierDecision_tape hqpow samp₂ ρ V₁.query circuit samp
  refine ⟨q, hq, ?_⟩
  refine ⟨hcard, hqAffine, ?_, hanswer, r₂, r', V, ?_, hr', hfrontier,
    hVcomplete, hVsound⟩
  · convert hrandom using 1; ring
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hr₂

/-- Lemma 31 of Arora–Sudan for the circuit-size class, at all input lengths. A `p`-prover
`MIPMembershipCS` with perfect completeness and soundness `ε ∈ (0, 1]` yields a `(p+3)`-prover
`MIPMembershipCS` with soundness `(14 + 4·2^p)·ε^{1/(2p+2)}`, randomness at most
`r n + cRand·⌈log₂(a n + 2)⌉` and answer length at most `cAns·⌈log₂(a n + 2)⌉^eAns`, for
constants independent of `n`. -/
theorem exists_composedMembershipCS
    (p : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {Stmt : ℕ → Type} {Lang : ∀ n, Stmt n → Prop}
    {r a size : ℕ → ℕ}
    (M₁ : MIPMembership p Stmt Lang 1 ε r a)
    (answerNeZero : ∀ n, NeZero (p * a n))
    (z : ℕ) (size_le : ∀ n, size n ≤ (a n + 2) ^ z)
    (decision : ∀ n φ R, CubeDecisionCertificate ((M₁.verifier n).decisionFunction φ R)
      (size n)) :
    ∃ cRand cAns eAns : ℕ, 0 < cAns ∧
      ∃ (r' a' size' : ℕ → ℕ),
        (∀ n, r' n ≤ r n + cRand * Nat.clog 2 (a n + 2)) ∧
        (∀ n, a' n ≤ cAns * Nat.clog 2 (a n + 2) ^ eAns) ∧
        Nonempty (MIPMembershipCube.{0} (p + 3) Stmt Lang
          ((14 + 4 * 2 ^ p) * ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) r' a' size') := by
  classical
  obtain ⟨c₀, c₁, -, -, h11⟩ := Certificate.exists_planePointCertificate
  obtain ⟨K, hKpos, hscale⟩ := exists_cubeScaleFamily p
  let rho := ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))
  obtain ⟨t, ht⟩ := exists_slack_exponent (ρ := rho) (by
    dsimp only [rho]
    exact Real.rpow_pos_of_pos hε _)
  let Ceps := 1 + Nat.clog 2
    (⌈(42 + 16 * Real.exp 2) / rho ^ (c₁ + 4)⌉₊ + 1)
  let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
  let A := Ceps + (c₁ + 2) * (Cbase + 3)
  let B := 3 * (c₁ + 2)
  let R := (8 * (z + 6) + 9) * (A + B)
  let cRand := (p + 7) * R * K + 2 * t + 1
  let cAns := (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) * K ^ 5
  let eSize := 8 + 5 * B
  let CF := A + B + 100 * (p + 6) * (z + 7) + p + 5
  let cSize := 100 * CF ^ 4 * 2 ^ (5 * A) * 2 ^ (5 * B)
  have key : ∀ n, ∃ (Mscale Nq r₀ a₀ s₀ : ℕ)
      (V : MIPVerifier (p + 3) (Stmt n) (Fin Nq) r₀ a₀)
      (hne : NeZero ((p + 3) * a₀)),
      letI := hne
      Mscale ≤ K * Nat.clog 2 (a n + 2) ∧
      r₀ ≤ r n + (p + 7) * R * Mscale + 2 * t + 1 ∧
      a₀ ≤ (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) * Mscale ^ 5 ∧
      s₀ ≤ cSize * Mscale ^ eSize ∧ Mscale ≤ a₀ ∧
      (∀ φ R, CubeDecisionCertificate (V.decisionFunction φ R) s₀) ∧
      V.CompletenessAtLeast 1 (Lang n) ∧
      V.SoundnessBelow ((14 + 4 * 2 ^ p) * rho) (Lang n) := by
    intro n
    let hpa : NeZero (p * a n) := answerNeZero n
    have hp : 0 < p := by
      have hne : p * a n ≠ 0 := NeZero.ne _
      exact Nat.pos_of_ne_zero (fun hp0 => hne (by simp [hp0]))
    have ha : 0 < a n := by
      have hne : p * a n ≠ 0 := NeZero.ne _
      exact Nat.pos_of_ne_zero (fun ha0 => hne (by simp [ha0]))
    obtain ⟨Mscale, c, hAaM, hcdef, hM4, hsq, hpM, hMbound⟩ := hscale (a n) ha
    let eIn := Fintype.equivFin (M₁.Question n)
    let V₁ := (M₁.verifier n).transportQuestion eIn
    have hsize : ∀ φ R, CubeDecisionCertificate (V₁.decisionFunction φ R) (size n) :=
      decision n
    have hsPoly : size n ≤ (a n + 2) ^ z := size_le n
    have hcomplete : V₁.CompletenessAtLeast 1 (Lang n) := by
      exact MIPVerifier.transportQuestion_completenessAtLeast eIn _
        (M₁.completeness n)
    have hsound : V₁.SoundnessBelow ε (Lang n) := by
      exact MIPVerifier.transportQuestion_soundnessBelow eIn _
        (M₁.soundness n)
    obtain ⟨q, hq, hfixed⟩ := exists_composedVerifier_at_cubeScale
      (p := p) (aa := a n) (z := z) (M := Mscale) (c := c)
      (c₀ := c₀) (c₁ := c₁) (rr := r n) hAaM hcdef hM4 hsq hpM
      ε hε hε1 t ht h11 V₁ (size n) hsize hsPoly (Lang n) hcomplete hsound
    let hq0 : NeZero q := ⟨hq.ne_zero⟩
    let : Fact q.Prime := Fact.mk hq
    let : Fintype (ZMod q) := @ZMod.fintype q hq0
    rcases hfixed with
      ⟨hcard, hqAffine, hrandom, hanswer, r₂, r₃, V, hr₂, hr₃, hfrontier,
        hVcomplete, hVsound⟩
    let mv := (z + 6) * (Mscale / c) + 1
    let m := 4 * mv + 4 * mv + 1
    let N := 4 * mv
    let d := 6 * (4 * mv * (2 ^ (c + 1) - 1)) + 1
    let D := d * (5 + p)
    let cq := Nat.clog 2 q
    let a₀ := composedAnswerBitBudget cq d D
    let s₀ := composedFrontierAcceptBound p cq d D
    have hcqpos : 0 < cq := by
      dsimp only [cq]
      exact Nat.clog_pos (by norm_num) hq.one_lt
    have hqpow : Fintype.card (ZMod q) ≤ 2 ^ cq := by
      rw [hcard]
      dsimp only [cq]
      exact Nat.le_pow_clog (b := 2) (by norm_num) q
    have hmpos : 0 < m := by
      dsimp only [m, mv]
      omega
    have hNm : N ≤ m := by
      dsimp only [N, m]
      omega
    have hmcq : m * cq ≤ R * Mscale := by
      simpa only [m, mv, cq, R, A, B, Ceps, Cbase, rho] using hrandom
    have hrBound : r₃ ≤ r n + (p + 7) * R * Mscale + 2 * t + 1 := by
      simpa only [Nat.mul_assoc] using
        composedSamplerRandomness_le (ZMod q) m N (r n) r₂ r₃ p cq t
          (R * Mscale) hmpos hNm hqpow hmcq hr₂ hr₃
    have hcqAffine' : cq ≤ A + B * c := by
      simpa only [cq, A, B, Ceps, Cbase, rho] using hqAffine
    have haBound : a₀ ≤
        (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) * Mscale ^ 5 := by
      simpa only [a₀, d, D, mv] using
        cube_composedAnswerBitBudget_le p z Mscale c A B cq hM4 hcdef hcqAffine'
    have hsBound : s₀ ≤ cSize * Mscale ^ eSize :=
      cube_composedFrontierAcceptBound_le p z Mscale c A B cq
        hM4 hcdef hsq hcqAffine' hcqpos
    have hMa : Mscale ≤ a₀ := by
      simpa only [a₀, d, D, mv] using
        cubeScale_le_composedAnswerBitBudget p z Mscale c cq hM4 hcdef hcqpos
    let Nq := Fintype.card
      (ComposedQuestion (ZMod q) (Fin (Fintype.card (M₁.Question n)))
        m (r n) (3 + 2 + p))
    let eOut := Fintype.equivFin
      (ComposedQuestion (ZMod q) (Fin (Fintype.card (M₁.Question n)))
        m (r n) (3 + 2 + p))
    let Vf := V.transportQuestion eOut
    have hne : NeZero ((p + 3) * a₀) := ⟨Nat.mul_ne_zero (by omega) (by
      dsimp only [a₀, composedAnswerBitBudget]
      omega)⟩
    refine ⟨Mscale, Nq, r₃, a₀, s₀, Vf, hne, ?_⟩
    refine ⟨hMbound, hrBound, haBound, hsBound, hMa, ?_, ?_, ?_⟩
    · intro φ R
      exact hfrontier φ R
    · exact MIPVerifier.transportQuestion_completenessAtLeast eOut V hVcomplete
    · simpa only [rho] using
        MIPVerifier.transportQuestion_soundnessBelow eOut V hVsound
  choose Mscale Nq r' a' size' V hne hMscale hr' ha' hsize' hManswer hfrontier
    hcomplete hsound using key
  have hcAns : 0 < cAns := by
    dsimp only [cAns]
    positivity
  refine ⟨cRand, cAns, 5, hcAns, r', a', size', ?_, ?_, ?_⟩
  · intro n
    let L := Nat.clog 2 (a n + 2)
    let : NeZero (p * a n) := answerNeZero n
    have haPos : 0 < a n := by
      have hne' : p * a n ≠ 0 := NeZero.ne _
      exact Nat.pos_of_ne_zero (fun ha0 => hne' (by simp [ha0]))
    have hLpos : 0 < L := by
      dsimp only [L]
      exact Nat.clog_pos (by norm_num) (by omega)
    have hmain : (p + 7) * R * Mscale n ≤ (p + 7) * R * K * L := by
      simpa only [L, Nat.mul_assoc] using
        Nat.mul_le_mul_left ((p + 7) * R) (hMscale n)
    have hslack : 2 * t + 1 ≤ (2 * t + 1) * L :=
      Nat.le_mul_of_pos_right _ hLpos
    calc
      r' n ≤ r n + (p + 7) * R * Mscale n + 2 * t + 1 := hr' n
      _ ≤ r n + (p + 7) * R * K * L + (2 * t + 1) * L := by omega
      _ = r n + cRand * Nat.clog 2 (a n + 2) := by
        simp only [cRand, L]
        ring
  · intro n
    let L := Nat.clog 2 (a n + 2)
    have hpow : Mscale n ^ 5 ≤ (K * L) ^ 5 :=
      Nat.pow_le_pow_left (hMscale n) 5
    calc
      a' n ≤ (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) *
          Mscale n ^ 5 := ha' n
      _ ≤ (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) *
          (K * L) ^ 5 := Nat.mul_le_mul_left _ hpow
      _ = cAns * Nat.clog 2 (a n + 2) ^ 5 := by
        simp only [cAns, L]
        ring
  · refine ⟨{
      membership := {
        Question := fun n => Fin (Nq n)
        verifier := V
        completeness := hcomplete
        soundness := by simpa only [rho] using hsound }
      answerNeZero := hne
      sizeExponent := cSize + eSize
      size_le := ?_
      decision := hfrontier }⟩
    intro n
    have hself : ∀ x : ℕ, x ≤ 2 ^ x := by
      intro x
      induction x with
      | zero => simp
      | succ x ih =>
          rw [pow_succ]
          have hx : 1 ≤ 2 ^ x := Nat.one_le_two_pow
          omega
    have hbase : 2 ≤ a' n + 2 := by omega
    have hcoef : cSize ≤ (a' n + 2) ^ cSize := by
      exact (hself cSize).trans (Nat.pow_le_pow_left hbase cSize)
    have hscalePow : Mscale n ^ eSize ≤ (a' n + 2) ^ eSize := by
      exact Nat.pow_le_pow_left ((hManswer n).trans (by omega)) eSize
    calc
      size' n ≤ cSize * Mscale n ^ eSize := hsize' n
      _ ≤ (a' n + 2) ^ cSize * (a' n + 2) ^ eSize :=
        Nat.mul_le_mul hcoef hscalePow
      _ = (a' n + 2) ^ (cSize + eSize) := (pow_add _ _ _).symm

end

end AroraSudan
end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section

open AroraSudan

noncomputable section

/-- Lemma 5 of Harsha–Sudan (Lemma 31 of Arora–Sudan) for the circuit-size class
`MIPMembershipCS` of Arora–Sudan Definition 5, with the constant factor in the soundness that the
paper omits (`ERRATA.md` E166): there is `α > 0` such that for every `0 < ε ≤ 1`, a `p`-prover
verifier with perfect completeness and soundness `ε` yields a `(p+3)`-prover verifier with
soundness `α·ε^{1/(2p+2)}`, randomness at most `r n + c₁·⌈log₂(a n + 2)⌉` and answer length at most
`c₂·⌈log₂(a n + 2)⌉^{c₃}`. The hypothesis `ε ≤ 1` is used to choose the finite field. -/
theorem lemma5_cs (p : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (Stmt : ℕ → Type) (L : ∀ n, Stmt n → Prop)
        (r a size : ℕ → ℕ),
        Nonempty (MIPMembershipCube p Stmt L ε r a size) →
        ∃ c₁ c₂ c₃ : ℕ, 0 < c₂ ∧
          ∃ r' a' size' : ℕ → ℕ,
            (∀ n, r' n ≤ r n + c₁ * Nat.clog 2 (a n + 2)) ∧
            (∀ n, a' n ≤ c₂ * Nat.clog 2 (a n + 2) ^ c₃) ∧
            Nonempty (MIPMembershipCube.{0} (p + 3) Stmt L
              (α * ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)))
              r' a' size') := by
  refine ⟨14 + 4 * 2 ^ p, by positivity, ?_⟩
  intro ε hε hε1
  rintro Stmt L r a size ⟨M⟩
  exact exists_composedMembershipCS p ε hε hε1 M.membership
    M.answerNeZero M.sizeExponent M.size_le M.decision

end

end
end PCP.HarshaSudan
