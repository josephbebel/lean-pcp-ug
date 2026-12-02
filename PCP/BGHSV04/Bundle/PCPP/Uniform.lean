import PCP.BGHSV04.Bundle.PCPP.Completeness

/-!
# The circuit-uniform bundled §8.2–8.3 PCPP verifier

`exists_bundledPhysicalShort_weightedBinaryPCPPVerifier` builds a PCP of proximity (PCPP)
verifier for the bundled construction of §8.2–8.3 of Ben-Sasson, Goldreich, Harsha, Sudan and
Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, at a fixed circuit
`X : CircuitValueInput n`. Its proof length, query count and randomness type depend on `X` through
the route dimension `RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)`, whereas
Theorem 3.1 needs a single verifier for all circuits of a given size `n`.

Every padded Circuit Value instance has route dimension exactly `uniformRouteDimension n`
(`inputPaddedTranslatedCircuit_routeDimension_eq`), so that dependence disappears. This file
rewrites the fixed-circuit verifier along that equation and then combines the resulting family into
one verifier that takes the circuit as explicit input (`PCPPVerifier.ofPointwise`, whose query map,
local predicate, completeness and robust soundness are all those of the member at the given
input).

The last section shows that the robustness threshold
`bundledPhysicalShortWeightedRobustThresholdValid` of this dummy-padded verifier is strictly
below Theorem 3.1's expected robustness `(1 - γ/3)² · δ`
(`bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness`).
-/

namespace PCP.BGHSV04
section

open PCP
open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutRoute
open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### Gluing a family of fixed-instance verifiers -/

/-- Combine a family of PCPP verifiers, one per explicit input `x` (each with trivial explicit
input `Unit` and the specialized pair language `fun _ y => L x y`), into a single PCPP verifier
that takes `x` as its explicit input.

All the data is read off pointwise, so the queries, the local predicate and the valid-proof
predicate at `x` are definitionally those of the `x`-th member. -/
def PCPPVerifier.ofPointwise
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : ∀ x : X, PCPPVerifier Unit K proofLen answerBits queryCount Rand
      (fun _ y => L x y) δ s) :
    PCPPVerifier X K proofLen answerBits queryCount Rand L δ s where
  toQueryVerifier :=
    { query := fun x R q => (V x).toQueryVerifier.query () R q
      acceptLocal := fun x R w => (V x).toQueryVerifier.acceptLocal () R w
      validProof := fun x π => (V x).toQueryVerifier.validProof () π }
  completeness := by
    intro x y hy
    exact (V x).completeness () y hy
  soundness := by
    intro x y hfar π
    exact (V x).soundness () y hfar π

theorem PCPPVerifier.ofPointwise_acceptLocal
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : ∀ x : X, PCPPVerifier Unit K proofLen answerBits queryCount Rand
      (fun _ y => L x y) δ s)
    (x : X) (R : Rand) (w : Fin queryCount → Fin (2 ^ answerBits)) :
    (PCPPVerifier.ofPointwise V).toQueryVerifier.acceptLocal x R w ↔
      (V x).toQueryVerifier.acceptLocal () R w := Iff.rfl

theorem PCPPVerifier.ofPointwise_robustSoundness
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PairLanguage X K answerBits} {δ s ρ : ℝ}
    (V : ∀ x : X, PCPPVerifier Unit K proofLen answerBits queryCount Rand
      (fun _ y => L x y) δ s)
    (hV : ∀ x : X, (V x).RobustSoundness ρ) :
    (PCPPVerifier.ofPointwise V).RobustSoundness ρ := by
  intro x y hfar π
  exact hV x () y hfar π

/-! ### The route dimension is uniform -/

theorem uniformRouteDimension_le_self (n : ℕ) :
    Nat.clog 2 (5 * (3 * n + 19)) ≤ uniformRouteDimension n := le_rfl

/-! ### The fixed-circuit verifier, restated at an arbitrary equal route dimension -/

set_option maxHeartbeats 4000000 in
/-- `exists_bundledPhysicalShort_weightedBinaryPCPPVerifier` with every occurrence of the
instance's route dimension replaced by a parameter `B` equal to it (`hBeq`). In this form the
verifier's proof length, query count and randomness type do not mention the circuit `X`. -/
theorem exists_bundledPhysicalShort_weightedBinaryPCPPVerifier_of_routeDimension_eq
    {n B f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (X : CircuitValueInput n)
    (hBeq : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) = B)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin B → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * B) → (Fin 1 → F) → F)
    (constraint : Fin (5 * B) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * B) 1) ≤ 2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F (5 * B) 1) = 2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree : 1 * Fintype.card (Fin B → ZMod 2) ≤ assignmentDegree)
    (hrepairDegree : 1 * Fintype.card (Fin B → ZMod 2) ≤ repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * B)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) * (1 * Fintype.card (Fin B → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin B → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin B → ZMod 2) - 1) ≤ constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortWeightedRobustThresholdValid
      (F := F) (K := n)
      (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
      (h := Fintype.card (Fin B → ZMod 2)) (bundleBits := bundleBits)
      (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier Unit n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (factorialQueryCount (bundledPhysicalShortQueryCount F
              (Fintype.card (Fin B → ZMod 2))))
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * B) 0 (Fintype.card (Fin B → ZMod 2)) pivot)
        (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  subst hBeq
  exact exists_bundledPhysicalShort_weightedBinaryPCPPVerifier basis hh4 hBf hB
    hGateCardCommon X hn direction pivot hdir hsmall hlambda hsamplingDelta hε hinput_lt
    hinput_le_one hdegree_param hcardRepair hassignRepair hparam hproof_param hresDegree₀
    hresDegree₁ assignment constraint hcard hcardEq hA hInput hProof hroot hassignmentDegree
    hrepairDegree hconstraintDegree hthreshold

/-! ### The circuit-uniform verifier -/

set_option maxHeartbeats 4000000 in
/-- **The bundled §8.2–8.3 verifier, uniform in the circuit.**

There is a single PCP of proximity verifier for the Circuit Value pair language
`circuitValueLanguage n`, with proximity parameter `inputFarDelta`, soundness error `1 - rho` and
robust soundness `rho`, every local test of which has an accepting view. Its proof length, query
count and randomness type depend on the size parameter `n` alone (through
`B = uniformRouteDimension n`).

The only hypothesis that ranges over the circuit `X` is `hparam`, and it depends on `X` only through
the input-location density
`Probability.eventProb (inputLocationEvent (commonTwoIndexInputPoint …))`; all other side
conditions, including `hthreshold`, are circuit-independent. -/
theorem exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifier
    {n f bundleBits assignmentDegree constraintDegree repairDegree inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta lambda rho : ℝ}
    {F : Type} {Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : uniformRouteDimension n ≤ f)
    (hGateCardCommon : 10 * (3 * n + 19) + 5 ≤ Fintype.card F)
    (hn : 0 < n)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (hdir : ∀ line : PCP.BGHSV04.canonicalLineCarrier (F := F) pivot,
      direction line.1 (pivot line.1) ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((repairDegree + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcardRepair : repairDegree + 1 ≤ Fintype.card F)
    (hassignRepair : assignmentDegree ≤ repairDegree)
    (hparam : ∀ X : CircuitValueInput n,
      419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * Probability.eventProb (inputLocationEvent
          (commonTwoIndexInputPoint basis hBf (uniformRouteDimension_le_self n) X))) ≤
        samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12)
    (hresDegree₀ :
      max constraintDegree (Fintype.card (Fin 4 → ZMod 2) * assignmentDegree) ≤
        constraintDegree)
    (hresDegree₁ :
      max constraintDegree
          (((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
              max (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
                (max assignmentDegree (max assignmentDegree assignmentDegree))) ≤
        constraintDegree)
    (assignment : Fin (5 * uniformRouteDimension n) → (Fin 1 → F) → F)
    (constraint : Fin (5 * uniformRouteDimension n) → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (hcard : Fintype.card (bundledProofAlphabet F (5 * uniformRouteDimension n) 1) ≤
      2 ^ bundleBits)
    (hcardEq : Fintype.card (bundledProofAlphabet F (5 * uniformRouteDimension n) 1) =
      2 ^ bundleBits)
    (hA : 0 < bundleBits)
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hroot : (constraintDegree : ℝ) / (Fintype.card F : ℝ) ≤ ε)
    (hassignmentDegree :
      1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) ≤ assignmentDegree)
    (hrepairDegree :
      1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) ≤ repairDegree)
    (hconstraintDegree : ∀ (_i : Fin (5 * uniformRouteDimension n)) (j : Fin 2) (b : Fin 2),
      (if b = 0 then
          Fintype.card (Fin 4 → ZMod 2) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        else
          ((Fintype.card ConstantGateType - 1) +
            3 * (Fintype.card (Fin 4 → ZMod 2) - 1)) *
            (1 * Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))) +
        (j : ℕ) * (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2) - 1) ≤
        constraintDegree)
    (hthreshold : rho ≤ bundledPhysicalShortWeightedRobustThresholdValid
        (F := F) (K := n)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))
        (bundleBits := bundleBits) (inputRepeat := inputRepeat) (proofRepeat := proofRepeat)) :
    ∃ V : PCPPVerifier (CircuitValueInput n) n
        (binaryProofLength bundleBits (bundledProofLength F 1)) 1
        (binaryQueryCount bundleBits
          (weightedQueryCount
            (factorialQueryCount (bundledPhysicalShortQueryCount F

              (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))))
            inputRepeat proofRepeat))
        (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
          (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
        (circuitValueLanguage n) inputFarDelta (1 - rho),
      V.RobustSoundness rho := by
  classical
  have hall : ∀ X : CircuitValueInput n,
      ∃ V : PCPPVerifier Unit n
          (binaryProofLength bundleBits (bundledProofLength F 1)) 1
          (binaryQueryCount bundleBits
            (weightedQueryCount
              (factorialQueryCount (bundledPhysicalShortQueryCount F

                (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2))))
              inputRepeat proofRepeat))
          (AlgebraicTestRandom F Y (5 * uniformRouteDimension n) 0
            (Fintype.card (Fin (uniformRouteDimension n) → ZMod 2)) pivot)
          (fun _ W => circuitValueLanguage n X W) inputFarDelta (1 - rho),
        V.RobustSoundness rho := by
    intro X
    exact exists_bundledPhysicalShort_weightedBinaryPCPPVerifier_of_routeDimension_eq
      basis hh4 hBf (uniformRouteDimension_le_self n) hGateCardCommon X
      (inputPaddedTranslatedCircuit_routeDimension_eq X) hn direction pivot hdir hsmall
      hlambda hsamplingDelta hε hinput_lt hinput_le_one hdegree_param hcardRepair hassignRepair
      (hparam X) hproof_param hresDegree₀ hresDegree₁ assignment constraint hcard hcardEq hA
      hInput hProof hroot hassignmentDegree hrepairDegree hconstraintDegree hthreshold
  choose V hV using hall
  exact ⟨PCPPVerifier.ofPointwise V, PCPPVerifier.ofPointwise_robustSoundness V hV⟩

/-! ### The input branch of the threshold is too small

The uniform verifier above has the shape `exists_mainConstructExpectedRobust` needs, so it
remains to choose the parameters. The results below show that no choice of parameters works with
this robustness threshold: its input branch is `O(δ · n / |F|)`, whereas Theorem 3.1's expected
robustness is `(1 - γ/3)² · δ` and the construction forces `|F| ≥ 15 n`.

The loss comes from the §8.3 weighting, not from §8.1–8.2: `exactWeightedQuery` gives every base
query position both an `inputRepeat` block and a `proofRepeat` block, filling the block that does
not match the position's oracle with unconstrained dummy reads. The constrained input positions
are therefore only `inputRepeat · t · |I|` out of `t · N · (inputRepeat + proofRepeat)`, so the
input share of the local view is at most `|I| / N ≈ n / (7|F|)` however the repeats are chosen.
The weighting of the paper's Remark 7.3 repeats only each oracle's own queries, so its input share
`|I|·inputRepeat / (|I|·inputRepeat + P·proofRepeat)` can be made as large as `1 - γ/3`.

The verifier without dummy reads in `PCP.BGHSV04.Bundle.DummyFree.Uniform` implements that
weighting. -/

/-- The arithmetic of the input-branch bound: whatever the proof arm `A` of the `min` is, the
branch `min A (cF/C/(iR+pR) · (iR · (K/cF) · (δ - sd/324))) · (1 - sd/3)`, with
`C = 7·cF + hh`, is at most `K · δ / C`. -/
theorem inputBranch_arith_bound
    {A cF hh iR pR K δ sd : ℝ}
    (hcF : 0 < cF) (hh0 : 0 ≤ hh) (hiR : 0 < iR) (hpR : 0 < pR)
    (hK : 0 ≤ K) (hsd : 0 < sd) (hlt : sd < δ) (hδ1 : δ ≤ 1) :
    min A (cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324))) *
        (1 - sd / 3) ≤ K * δ / (7 * cF + hh) := by
  have hC : 0 < 7 * cF + hh := by linarith
  have hsum : 0 < iR + pR := by linarith
  have hlow : 0 < δ - sd / 324 := by linarith
  have hδ0 : 0 < δ := by linarith
  have hS0 : 0 ≤ 1 - sd / 3 := by linarith
  have hS1 : 1 - sd / 3 ≤ 1 := by linarith
  have hT0 : 0 ≤ cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324)) := by
    positivity
  have hstep : min A (cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324))) *
      (1 - sd / 3) ≤
      cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324)) := by
    nlinarith [min_le_right A (cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324)))]
  refine hstep.trans ?_
  have hrewrite : cF / (7 * cF + hh) / (iR + pR) * (iR * (K / cF) * (δ - sd / 324)) =
      iR / (iR + pR) * (δ - sd / 324) * K / (7 * cF + hh) := by
    field_simp
  rw [hrewrite]
  have hr1 : iR / (iR + pR) ≤ 1 := by
    rw [div_le_one hsum]
    linarith
  have hr0 : 0 ≤ iR / (iR + pR) := by positivity
  have hnum : iR / (iR + pR) * (δ - sd / 324) * K ≤ K * δ := by
    nlinarith [mul_nonneg hr0 hlow.le, mul_nonneg (mul_nonneg hr0 hlow.le) hK,
      mul_nonneg hK hlow.le, mul_nonneg hK hδ0.le]
  gcongr

theorem bundledPhysicalAlgebraicQuerySlot_card (F : Type*) [Fintype F] (h : ℕ) :
    Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) = 5 * Fintype.card F + h := by
  simp only [bundledPhysicalAlgebraicQuerySlot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  ring

/-- The five-way threshold `bundledPhysicalShortWeightedRobustThresholdValid` is at most its
input branch, and that branch is at most `K · δ / (7|F| + h)`, whatever the repeat counts. -/
theorem bundledPhysicalShortWeightedRobustThresholdValid_le_inputBound
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta : ℝ}
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hsd : 0 < samplingDelta)
    (hlt : samplingDelta < inputFarDelta)
    (hδ1 : inputFarDelta ≤ 1) :
    bundledPhysicalShortWeightedRobustThresholdValid
        (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
      (K : ℝ) * inputFarDelta / (7 * (Fintype.card F : ℝ) + (h : ℝ)) := by
  classical
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hcarrier :
      ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + 2 * Fintype.card F : ℕ) : ℝ) =
        7 * (Fintype.card F : ℝ) + (h : ℝ) := by
    rw [bundledPhysicalAlgebraicQuerySlot_card]
    push_cast
    ring
  have hIn : (0 : ℝ) < (inputRepeat : ℝ) := by exact_mod_cast hInput
  have hPr : (0 : ℝ) < (proofRepeat : ℝ) := by exact_mod_cast hProof
  have key :
      bundledPhysicalShortWeightedRobustThresholdValid
          (F := F) (K := K)
          (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
          (h := h) (bundleBits := bundleBits)
          (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) ≤
        min
          (spielmanRobustFactor bundleBits *
            ((Fintype.card F : ℝ) /
              ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) +
                2 * Fintype.card F : ℕ) : ℝ) /
              ((inputRepeat : ℝ) + (proofRepeat : ℝ)) * ((proofRepeat : ℝ) / 2)))
          ((Fintype.card F : ℝ) /
              ((Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) +
                2 * Fintype.card F : ℕ) : ℝ) /
              ((inputRepeat : ℝ) + (proofRepeat : ℝ)) *
            ((inputRepeat : ℝ) * ((K : ℝ) / (Fintype.card F : ℝ)) *
              (inputFarDelta - samplingDelta / 324))) *
          (1 - samplingDelta / 3) := by
    unfold bundledPhysicalShortWeightedRobustThresholdValid
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (min_le_right _ _) ?_
    refine le_trans (min_le_right _ _) ?_
    exact min_le_right _ _
  refine le_trans key ?_
  rw [hcarrier]
  exact inputBranch_arith_bound hFpos (Nat.cast_nonneg h)
    hIn hPr (Nat.cast_nonneg K) hsd hlt hδ1

/-- `K · δ / C` is strictly below `(1 - γ/3)² · δ` as soon as `C ≥ 105 · K` and `γ < 1/2`. -/
theorem linear_lt_expectedRobustness_arith
    {C K δ γ : ℝ} (hC : 0 < C) (h105 : 105 * K ≤ C)
    (hδ0 : 0 < δ) (hγ1 : γ < 1 / 2) :
    K * δ / C < (1 - γ / 3) ^ 2 * δ := by
  have h1 : K * δ / C ≤ δ / 105 := by
    rw [div_le_div_iff₀ hC (by norm_num : (0:ℝ) < 105)]
    nlinarith
  have hu : (5 : ℝ) / 6 < 1 - γ / 3 := by linarith
  have hu2 : (25 : ℝ) / 36 < (1 - γ / 3) ^ 2 := by nlinarith
  have h2 : δ / 105 < (1 - γ / 3) ^ 2 * δ := by
    nlinarith [mul_lt_mul_of_pos_right hu2 hδ0]
  linarith

/-- **The dummy-padded bundled robustness threshold is below Theorem 3.1's expected robustness.**
If `15 * K ≤ |F|`, `γ < 1/2` and `0 < samplingDelta < inputFarDelta ≤ 1`, then for all positive
repeat counts
`bundledPhysicalShortWeightedRobustThresholdValid < (1 - γ/3)² · inputFarDelta`.

The hypothesis `15 * K ≤ |F|` always holds in the Main Construct: the field must contain the whole
assignment-table index set, so `|F| = 2 ^ f ≥ 2 ^ uniformRouteDimension n ≥ 5 * (3n + 19) ≥ 15 n`,
while `K = n` is the number of input locations.

Consequently `exists_mainConstructExpectedRobust` cannot be obtained by choosing parameters in
`exists_uniformBundledPhysicalShort_weightedBinaryPCPPVerifier`: the §8.3 weighting must be
changed so that the input part is a `1 - γ/3` fraction of the local view (see the section
comment above). -/
theorem bundledPhysicalShortWeightedRobustThresholdValid_lt_expectedRobustness
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {K h bundleBits inputRepeat proofRepeat : ℕ}
    {ε samplingDelta inputFarDelta γ : ℝ}
    (hInput : 0 < inputRepeat)
    (hProof : 0 < proofRepeat)
    (hsd : 0 < samplingDelta)
    (hlt : samplingDelta < inputFarDelta)
    (hδ1 : inputFarDelta ≤ 1)
    (hcardF : 15 * K ≤ Fintype.card F)
    (hγ1 : γ < 1 / 2) :
    bundledPhysicalShortWeightedRobustThresholdValid
        (F := F) (K := K)
        (ε := ε) (samplingDelta := samplingDelta) (inputFarDelta := inputFarDelta)
        (h := h) (bundleBits := bundleBits)
        (inputRepeat := inputRepeat) (proofRepeat := proofRepeat) <
      (1 - γ / 3) ^ 2 * inputFarDelta := by
  have hFpos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hδ0 : (0 : ℝ) < inputFarDelta := lt_trans hsd hlt
  have hbound := bundledPhysicalShortWeightedRobustThresholdValid_le_inputBound
    (F := F) (K := K) (ε := ε) (h := h) (bundleBits := bundleBits) hInput hProof hsd hlt
    hδ1
  refine lt_of_le_of_lt hbound ?_
  have hCpos : (0 : ℝ) < 7 * (Fintype.card F : ℝ) + (h : ℝ) := by positivity
  have h105 : 105 * (K : ℝ) ≤ 7 * (Fintype.card F : ℝ) + (h : ℝ) := by
    have hcast : (15 : ℝ) * (K : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcardF
    have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  exact linear_lt_expectedRobustness_arith hCpos h105 hδ0 hγ1

end

end
end PCP.BGHSV04
