import PCP.BGHSV04.Claim85.InputDensityGeneral
import PCP.BGHSV04.General.Edge.ShiftBridge
import PCP.BGHSV04.Fanout.PaddedInstance

/-!
# Claim 8.5 input density in the coordinates of the bundled proof

In the general construction of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*, the case split of Lemma 8.8 recovers the
zero-layer assignment polynomial in the coordinates of the Edge-Consistency Test, while the
verifier's proximity query reads the bundled proof oracle directly (the `bundledPhysical…`
construction). The two coordinate systems differ by one cyclic shift of `F^m`. This file restates
the Claim 8.5 input-repair bound of `PCP.BGHSV04.Claim85.InputDensityGeneral` in the oracle's
coordinates (`blockedGeneral_claim85_rawInputRepair`): the input points are shifted by
`leftCyclicShift` (`padGeneralRawInputPoint`) and the corrected polynomial is renamed by the
inverse shift (`blockedGeneralRawCorrectedPolynomial`).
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

/-- The input location of `blockedGeneralInputPoint` in the coordinates of the bundled oracle: its
image under `leftCyclicShift`. -/
def padGeneralRawInputPoint
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount)) :
    Fin n → (Fin m → F) :=
  fun i => leftCyclicShift (blockedGeneralInputPoint basis hhf X hmh i)

omit [Fact (17 ≤ padCount)] in
theorem padGeneralRawInputPoint_injective
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount)) :
    Function.Injective (padGeneralRawInputPoint basis hhf X hmh) := by
  intro i j hij
  apply blockedGeneralInputPoint_injective basis hhf X hmh
  have := congrArg rightCyclicShift hij
  simpa [padGeneralRawInputPoint, rightCyclicShift_leftCyclicShift] using this

/-- The polynomial `A i` with its variables renamed by the cyclic shift, so that its value at `x`
is the value of `A i` at `rightCyclicShift x` (`eval_blockedGeneralRawCorrectedPolynomial`). -/
def blockedGeneralRawCorrectedPolynomial
    {n m : ℕ} {F : Type} [CommSemiring F]
    (A : Fin n → MvPolynomial (Fin m) F) (i : Fin n) : MvPolynomial (Fin m) F :=
  MvPolynomial.rename (⇑(cyclicShiftPerm m 1)) (A i)

theorem eval_blockedGeneralRawCorrectedPolynomial
    {n m : ℕ} {F : Type} [CommSemiring F]
    (A : Fin n → MvPolynomial (Fin m) F) (i : Fin n) (x : Fin m → F) :
    MvPolynomial.eval x (blockedGeneralRawCorrectedPolynomial A i) =
      MvPolynomial.eval (rightCyclicShift x) (A i) := by
  simpa [blockedGeneralRawCorrectedPolynomial, rightCyclicShiftIterate] using
    eval_rename_cyclicShiftPerm (F := F) 1 (A i) x

theorem eval_blockedGeneralRawCorrectedPolynomial_rawInputPoint
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (i : Fin n) :
    MvPolynomial.eval (padGeneralRawInputPoint basis hhf X hmh i)
        (blockedGeneralRawCorrectedPolynomial A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩) =
      MvPolynomial.eval (blockedGeneralInputPoint basis hhf X hmh i)
        (A ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩) := by
  rw [eval_blockedGeneralRawCorrectedPolynomial]
  simp [padGeneralRawInputPoint, rightCyclicShift_leftCyclicShift]

set_option maxHeartbeats 1200000 in
/-- On a canonical line through the shifted input location of input `i`, the restriction of the
shifted corrected polynomial reads the same bit as `blockedGeneralCorrectedInputWord` at `i`. -/
theorem blockedGeneralRawCorrectedInputWord_eq_canonicalLineRestriction
    {inputN f n h : ℕ}
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (X : CircuitValueInput inputN)
    (hmh : (n + 1) * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1))
    (line : canonicalLineCarrier (F := F) pivot)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin (n + 1)) F)
    (i : Fin inputN) (t : F)
    (hpoint : padGeneralRawInputPoint basis hhf X hmh i =
      canonicalLinePoint direction pivot line t) :
    blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A i =
      if zmodTwoToBool (basis.repr
        ((canonicalLineRestriction line.2.1 (direction line.1)
          (blockedGeneralRawCorrectedPolynomial A
            ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩)).eval t)
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
      then 1 else 0 := by
  rw [canonicalLineRestriction_canonicalLinePoint_eval]
  rw [← hpoint]
  rw [MvPolynomial.aeval_eq_eval]
  rw [eval_blockedGeneralRawCorrectedPolynomial_rawInputPoint]
  unfold blockedGeneralCorrectedInputWord
  rw [MvPolynomial.aeval_eq_eval]
  congr 3

/-- If the input `W` is `δ`-far from the corrected word, then the shifted input points where they
disagree have density at least `δ` times the density of all shifted input points. -/
theorem blockedGeneralInputFar_rawGlobalMismatchDensity
    {n f m h : ℕ} {δ : ℝ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (padTranslatedCircuitOf X padCount))
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) → MvPolynomial (Fin m) F)
    (hfar : blockedGeneralInputFar basis hh4 hhf X hmh W δ A) :
    δ * Probability.eventProb (inputLocationEvent (padGeneralRawInputPoint basis hhf X hmh)) ≤
      Probability.eventProb (inputMismatchEvent (padGeneralRawInputPoint basis hhf X hmh)
        W (blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A)) := by
  apply eventProb_inputMismatchEvent_le_of_relativeDistance_le
    (padGeneralRawInputPoint basis hhf X hmh)
    (padGeneralRawInputPoint_injective basis hhf X hmh) W
    (blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A)
  unfold blockedGeneralCorrectedInputWord
  simpa [blockedGeneralInputFar, MvPolynomial.aeval_eq_eval] using hfar

set_option maxHeartbeats 2400000 in
/-- **Claim 8.5, input part, in the oracle's coordinates.** The statement of
`blockedGeneral_claim85_inputRepair` with the input points `padGeneralRawInputPoint` and the
corrected polynomial `blockedGeneralRawCorrectedPolynomial`: the canonical-line repair event has
probability at least `1 - samplingDelta/4`. -/
theorem blockedGeneral_claim85_rawInputRepair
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
    let inputPoint := padGeneralRawInputPoint basis hhf X hmh
    let zeroLayer : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) :=
      ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
    let rawPolynomial := blockedGeneralRawCorrectedPolynomial A zeroLayer
    let correctedPoly : canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
      fun s => canonicalLineRestriction s.2.1 (direction s.1) rawPolynomial
    1 - samplingDelta / 4 ≤
      Probability.eventProb (fun s : canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction hdir) =>
        claim85LocalRepairEvent
          (fun _ t => assignment zeroLayer
            (rightCyclicShift
              (s.2.1 + subfieldLineMap (K := F) (F := F) m (direction s.1) t)))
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
  let inputPoint := padGeneralRawInputPoint basis hhf X hmh
  let zeroLayer : Fin (5 * RouteDimension
      (padTranslatedCircuitOf X padCount)) :=
    ⟨0, padTranslatedCircuitOf_layerPos X padCount⟩
  let rawPolynomial := blockedGeneralRawCorrectedPolynomial A zeroLayer
  let actual : (Fin m → F) → F := fun x => assignment zeroLayer (rightCyclicShift x)
  let corrected : (Fin m → F) → F := fun x => MvPolynomial.eval x rawPolynomial
  let correctedPoly : canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdir) → Polynomial F :=
    fun s => canonicalLineRestriction s.2.1 (direction s.1) rawPolynomial
  let correctedWord := blockedGeneralCorrectedInputWord basis hh4 hhf X hmh A
  let inputEvent : (Fin m → F) → Prop := inputLocationEvent inputPoint
  let mismatchEvent : (Fin m → F) → Prop :=
    inputMismatchEvent inputPoint W correctedWord
  have hinj : Function.Injective inputPoint := by
    exact padGeneralRawInputPoint_injective basis hhf X hmh
  have hmu : 0 < Probability.eventProb inputEvent := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    have hncard : 0 < Fintype.card (Fin n) :=
      Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩⟩
    have hdomain : 0 < Fintype.card (Fin m → F) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    positivity
  have hglobal : Probability.eventProb (fun x => actual x ≠ corrected x) ≤ 1 / 4 := by
    have hclose : relativeDistance actual corrected < 8 * ε := by
      calc
        relativeDistance actual corrected =
            relativeDistance
              (fun x => assignment zeroLayer (rightCyclicShift x))
              (fun x => MvPolynomial.eval (rightCyclicShift x) (A zeroLayer)) := by
          congr 1
          funext x
          exact eval_blockedGeneralRawCorrectedPolynomial A zeroLayer x
        _ =
            relativeDistance (assignment zeroLayer)
              (fun x => MvPolynomial.eval x (A zeroLayer)) := by
          exact PCP.RobustLTC.Proximity.relativeDistance_comp_equiv
            (F := F) (leftCyclicShiftEquiv (F := F) (m := m)).symm
            (assignment zeroLayer) (fun x => MvPolynomial.eval x (A zeroLayer))
        _ < 8 * ε := by simpa [zeroLayer] using hcloseA
    rw [Probability.eventProb_eq_filter_card_div]
    simpa [relativeDistance, hammingDistance] using hclose.le.trans hε
  have hglobalInput : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent := by
    simpa [inputEvent, mismatchEvent, inputPoint, correctedWord] using
      blockedGeneralInputFar_rawGlobalMismatchDensity basis hh4 hhf X hmh W A hinput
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
      rawPolynomial).trans
        ((totalDegree_rename_cyclicShiftPerm_le 1 (A zeroLayer)).trans hdegreeA)
  have hparamEvent : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
      (samplingDelta ^ 2 * Probability.eventProb inputEvent) ≤ samplingDelta / 12 := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
    simpa [inputEvent, Fintype.card_fun, Fintype.card_fin] using hparam
  exact claim85_canonical_line_repair_probability_ge_of_smallBias
    (actual := actual) (corrected := corrected)
    (direction := direction) hdir correctedPoly hpoly inputEvent mismatchEvent hsub
    lambda samplingDelta inputFarDelta hsmall hlambda hsamplingDelta hmu hglobal
    hglobalInput hinput_lt hinput_le_one hdegree hparamEvent hproof_param
    hdegree_param hcard


/-! ### Specialization to `inputPaddedTranslatedCircuit`

The statements above are about `padTranslatedCircuitOf X padCount`; the following declarations
restate them for `inputPaddedTranslatedCircuit`, the circuit padded to the route dimension
`uniformRouteDimension n` used by the circuit-uniform verifiers. -/

/-- `padGeneralRawInputPoint` for the circuit `inputPaddedTranslatedCircuit X.2.1 X.1.2`. -/
def blockedGeneralRawInputPoint
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) :
    Fin n → (Fin m → F) :=
  padGeneralRawInputPoint basis hhf X hmh

theorem blockedGeneralRawInputPoint_injective
    {n f m h : ℕ} {F : Type} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hhf : h ≤ f) (X : CircuitValueInput n)
    (hmh : m * h = RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2)) :
    Function.Injective (blockedGeneralRawInputPoint basis hhf X hmh) :=
  padGeneralRawInputPoint_injective basis hhf X hmh

end

end
end PCP.BGHSV04
