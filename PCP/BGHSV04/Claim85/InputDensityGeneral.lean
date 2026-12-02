import PCP.BGHSV04.General.CaseSplit
import PCP.BGHSV04.Claim85.InputDensity
import PCP.BGHSV04.Verifier.LinePolynomial
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Claim 8.5 input density in general dimension

In the general construction of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*, the route dimension `m * h` is split into `m`
blocks of `h` binary coordinates, and input `i` is stored at the point
`blockedGeneralInputPoint … i` of `F^m`. This file shows that the input-farness alternative of
Lemma 8.8 (`blockedGeneralInputFar`) gives the canonical-line repair event of Claim 8.5 with
probability at least `1 - samplingDelta/4` (`blockedGeneral_claim85_inputRepair`). It is the
general-dimension analogue of `commonTwoIndex_claim85_inputRepair`.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree
open PCP.RobustLTC
open PCP.BGHSV04.TwoIndex
open PCP.BGHSV04.TwoIndex.StraightLineBridge
open PCP.BGHSV04.TwoIndex.FanoutCircuit
open PCP.BGHSV04.TwoIndex.FanoutPadding
open PCP.BGHSV04.TwoIndex.FanoutRoute

noncomputable section

variable {padCount : ℕ} [Fact (17 ≤ padCount)]

/-- The point of `F^m` at which the general construction stores input variable `i`: the location
`twoIndexInputLocationBlocked` of the padded translated circuit, with its `m * h` route coordinates
grouped into `m` blocks of `h`. -/
def blockedGeneralInputPoint
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount)) :
    Fin n → (Fin m → F) :=
  twoIndexInputLocationBlocked (padTranslatedCircuitOf X padCount)
    basis hhf hmh (padTranslatedCircuitOf_oneInputNodePerVar X padCount)

omit [Fact (17 ≤ padCount)] in
theorem blockedGeneralInputPoint_injective
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount)) :
    Function.Injective (blockedGeneralInputPoint basis hhf X hmh) := by
  exact twoIndexInputLocationBlocked_injective
    (padTranslatedCircuitOf X padCount) basis hhf hmh
    (padTranslatedCircuitOf_oneInputNodePerVar X padCount)

/-- The Boolean word read from the zero-layer assignment polynomial `A 0`: bit `i` is coordinate `2`
(in the basis `basis` of `F` over `ZMod 2`) of the value of `A 0` at the grid point of input `i`. -/
def blockedGeneralCorrectedInputWord
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F) :
    Fin n → Fin 2 :=
  fun i =>
    if zmodTwoToBool
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hhf
              (twoIndexInputGridBlocked
                (padTranslatedCircuitOf X padCount) hmh
                (padTranslatedCircuitOf_oneInputNodePerVar X padCount) i q))
            (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
    then 1 else 0

/-- If the input `W` is `δ`-far (`blockedGeneralInputFar`) from the word read from `A`, then the
input points where `W` and that word disagree have density at least `δ` times the density of all
input points. -/
theorem blockedGeneralInputFar_globalMismatchDensity
    {n f m h : ℕ} {δ : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (hfar : blockedGeneralInputFar basis hh4 hhf X hmh W δ A) :
    δ * Probability.eventProb (inputLocationEvent (blockedGeneralInputPoint basis hhf X hmh)) ≤
      Probability.eventProb (inputMismatchEvent (blockedGeneralInputPoint basis hhf X hmh)
        W (blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A)) := by
  apply eventProb_inputMismatchEvent_le_of_relativeDistance_le
    (blockedGeneralInputPoint basis hhf X hmh)
    (blockedGeneralInputPoint_injective basis hhf X hmh) W
    (blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A)
  unfold blockedGeneralCorrectedInputWord
  simpa [blockedGeneralInputFar, MvPolynomial.aeval_eq_eval] using hfar

set_option maxHeartbeats 2400000 in
/-- **Claim 8.5, input part, in general dimension.** Under the stated parameter conditions, if the
zero-layer assignment is `8ε`-close to the degree-`≤ assignmentDegree` polynomial `A 0` and the
input `W` is `inputFarDelta`-far from the word read from `A`, then the canonical-line repair event
of Claim 8.5, with input threshold `inputFarDelta - samplingDelta/324`, has probability at least
`1 - samplingDelta/4` over the canonical lines of a `λ`-biased direction sampler. -/
theorem blockedGeneral_claim85_inputRepair
    {n f m h assignmentDegree : ℕ} {ε samplingDelta inputFarDelta lambda : ℝ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hn : 0 < n)
    (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (assignment : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → (Fin m → F) → F)
    (direction : Y → (Fin m → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 ≤ lambda) (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩).totalDegree ≤ assignmentDegree)
    (hcloseA : relativeDistance (assignment ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩)) < 8 * ε)
    (hinput : blockedGeneralInputFar basis hh4 hhf X hmh W inputFarDelta A)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((assignmentDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : assignmentDegree + 1 ≤ Fintype.card F)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
      (samplingDelta ^ 2 * ((n : ℝ) / (Fintype.card F : ℝ) ^ m)) ≤
        samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
      (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    let inputPoint := blockedGeneralInputPoint basis hhf X hmh
    let zeroLayer : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) :=
      ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
    let correctedPoly : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
      fun s => canonicalLineRestriction s.2.1 (direction s.1) (A zeroLayer)
    1 - samplingDelta / 4 ≤
      Probability.eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        claim85LocalRepairEvent
          (fun _ t => assignment zeroLayer
            (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t))
          correctedPoly
          (claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity
              (inputLocationEvent inputPoint) direction (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (inputMismatchEvent inputPoint W
                (blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A))
              direction (s.1, s.2.1)))
          assignmentDegree (inputFarDelta - samplingDelta / 324) s) := by
  classical
  dsimp only
  let inputPoint := blockedGeneralInputPoint basis hhf X hmh
  let zeroLayer : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) :=
    ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
  let corrected : (Fin m → F) → F := fun x => MvPolynomial.eval x (A zeroLayer)
  let correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
    fun s => canonicalLineRestriction s.2.1 (direction s.1) (A zeroLayer)
  let correctedWord := blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A
  let inputEvent : (Fin m → F) → Prop := inputLocationEvent inputPoint
  let mismatchEvent : (Fin m → F) → Prop :=
    inputMismatchEvent inputPoint W correctedWord
  have hinj : Function.Injective inputPoint := by
    exact blockedGeneralInputPoint_injective basis hhf X hmh
  have hmu : 0 < Probability.eventProb inputEvent := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    have hncard : 0 < Fintype.card (Fin n) :=
      Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩⟩
    have hdomain : 0 < Fintype.card (Fin m → F) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    positivity
  have hglobal : Probability.eventProb (fun x => assignment zeroLayer x ≠ corrected x) ≤ 1 / 4 := by
    have hclose : relativeDistance (assignment zeroLayer) corrected < 8 * ε := by
      simpa [corrected, zeroLayer] using hcloseA
    rw [Probability.eventProb_eq_filter_card_div]
    simpa [relativeDistance, hammingDistance] using hclose.le.trans hε
  have hglobalInput : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent := by
    simpa [inputEvent, mismatchEvent, inputPoint, correctedWord] using
      blockedGeneralInputFar_globalMismatchDensity basis hh4 hhf X hmh W A hinput
  have hsub : ∀ x, mismatchEvent x → inputEvent x := by
    intro x hx
    rcases hx with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  have hpoly : ∀ (s : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir)) (t : F),
      (correctedPoly s).eval t = corrected
        (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t) := by
    intro s t
    dsimp [correctedPoly, corrected]
    rw [canonicalLineRestriction_eval, MvPolynomial.aeval_eq_eval]
    congr 2
  have hdegree : ∀ s, (correctedPoly s).natDegree ≤ assignmentDegree := by
    intro s
    exact (canonicalLineRestriction_natDegree_le s.2.1 (direction s.1)
      (A zeroLayer)).trans hdegreeA
  have hparamEvent : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
      (samplingDelta ^ 2 * Probability.eventProb inputEvent) ≤ samplingDelta / 12 := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    simpa [inputEvent, Fintype.card_fun, Fintype.card_fin] using hparam
  exact claim85_canonical_line_repair_probability_ge_of_smallBias
    (actual := fun x => assignment zeroLayer x) (corrected := corrected)
    (direction := direction) hdir correctedPoly hpoly inputEvent mismatchEvent hsub
    lambda samplingDelta inputFarDelta hsmall hlambda hsamplingDelta hmu hglobal
    hglobalInput hinput_lt hinput_le_one hdegree hparamEvent hproof_param
    hdegree_param hcard

end

end
end PCP.BGHSV04
