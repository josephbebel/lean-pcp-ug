import PCP.BGHSV04.Common.CaseSplit
import PCP.BGHSV04.Claim85.RepairDensity
import PCP.BGHSV04.Verifier.LinePolynomial
import PCP.BGHSV04.Common.UniformCarrier

/-!
# §8.1 Claim 8.5: input mismatch density

The proximity argument of Claim 8.5 needs the density of the input mismatch set inside the whole
space `F¹` of evaluation points, not only the relative distance of the input oracle on its
domain `Fin n`.  For an injective map placing the inputs in the space, the mismatch density is
the input density `n / |F|` times the relative distance
(`eventProb_inputMismatchEvent_eq_inputDensity_mul_relativeDistance`).  The file specializes
this to the common two-index verifier, whose input word is read off coordinate `2` (in a
`ZMod 2`-basis of `F`) of the first assignment polynomial, and derives the input-repair form of
Claim 8.5 (`commonTwoIndex_claim85_inputRepair`).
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

/-- The point `x` is the location of some input. -/
def inputLocationEvent
    {I Ω : Type*} (inputPoint : I → Ω) (x : Ω) : Prop :=
  ∃ i, inputPoint i = x

/-- The point `x` is the location of an input `i` on which `actual` and `corrected` differ. -/
def inputMismatchEvent
    {I Ω Alphabet : Type*} [DecidableEq Alphabet]
    (inputPoint : I → Ω) (actual corrected : I → Alphabet) (x : Ω) : Prop :=
  ∃ i, inputPoint i = x ∧ actual i ≠ corrected i

theorem eventProb_inputLocationEvent_eq_card_ratio
    {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]
    (inputPoint : I → Ω) (hinj : Function.Injective inputPoint) :
    Probability.eventProb (inputLocationEvent inputPoint) =
      (Fintype.card I : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  rw [Probability.eventProb_eq_filter_card_div]
  have hfilter :
      (Finset.univ.filter (inputLocationEvent inputPoint)) =
        Finset.univ.image inputPoint := by
    ext x
    simp [inputLocationEvent]
  rw [hfilter, Finset.card_image_of_injective _ hinj]
  simp

theorem commonTwoIndex_inputLocationEvent_prob
    {n B f : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (X : CircuitValueInput n) :
    Probability.eventProb (inputLocationEvent
      (commonTwoIndexInputPoint basis hBf hB X)) =
      (n : ℝ) / (Fintype.card F : ℝ) := by
  rw [eventProb_inputLocationEvent_eq_card_ratio
    (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X)]
  simp

/-- For an injective input placement, the density of the mismatch set equals the density of the
input locations times the fraction of inputs on which the two words differ. -/
theorem eventProb_inputMismatchEvent_eq_inputDensity_mul_relativeDistance
    {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (inputPoint : I → Ω) (hinj : Function.Injective inputPoint)
    (actual corrected : I → Alphabet) :
    Probability.eventProb (inputMismatchEvent inputPoint actual corrected) =
      Probability.eventProb (inputLocationEvent inputPoint) *
        ((Finset.univ.filter (fun i : I => actual i ≠ corrected i)).card : ℝ) /
          (Fintype.card I : ℝ) := by
  classical
  have hfilter :
      (Finset.univ.filter (inputMismatchEvent inputPoint actual corrected)) =
        (Finset.univ.filter (fun i : I => actual i ≠ corrected i)).image inputPoint := by
    ext x
    constructor
    · intro hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨i, hix, hneq⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩, hix⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hix, (Finset.mem_filter.mp hi).2⟩⟩
  have hcardMismatch :
      ((Finset.univ.filter (fun i : I => actual i ≠ corrected i)).image inputPoint).card =
        (Finset.univ.filter (fun i : I => actual i ≠ corrected i)).card := by
    exact Finset.card_image_of_injective _ hinj
  rw [Probability.eventProb_eq_filter_card_div, hfilter, hcardMismatch,
    eventProb_inputLocationEvent_eq_card_ratio inputPoint hinj]
  by_cases hIcard : Fintype.card I = 0
  · have hMcard :
        (Finset.univ.filter (fun i : I => actual i ≠ corrected i)).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      calc
        (Finset.univ.filter (fun i : I => actual i ≠ corrected i)).card ≤
            (Finset.univ : Finset I).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card I := by simp
        _ = 0 := hIcard
    simp [hIcard, hMcard]
  · field_simp [hIcard]

theorem eventProb_inputMismatchEvent_le_of_relativeDistance_le
    {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (inputPoint : I → Ω) (hinj : Function.Injective inputPoint)
  (actual corrected : I → Alphabet) {δ : ℝ}
    (hδ : δ ≤ PCP.RobustLTC.relativeDistance actual corrected) :
    δ * Probability.eventProb (inputLocationEvent inputPoint) ≤
      Probability.eventProb (inputMismatchEvent inputPoint actual corrected) := by
  classical
  have hI : 0 ≤ Probability.eventProb (inputLocationEvent inputPoint) :=
    Probability.eventProb_nonneg _
  calc
    δ * Probability.eventProb (inputLocationEvent inputPoint) ≤
        PCP.RobustLTC.relativeDistance actual corrected *
          Probability.eventProb (inputLocationEvent inputPoint) :=
      mul_le_mul_of_nonneg_right hδ hI
    _ = Probability.eventProb (inputLocationEvent inputPoint) *
        PCP.RobustLTC.relativeDistance actual corrected := by ring
    _ = Probability.eventProb (inputMismatchEvent inputPoint actual corrected) := by
      rw [eventProb_inputMismatchEvent_eq_inputDensity_mul_relativeDistance
        inputPoint hinj actual corrected]
      simp [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance,
        div_eq_mul_inv, mul_left_comm, mul_comm]

/-- The Boolean input word read off the first assignment polynomial `A ⟨0, _⟩`: for each input `i`,
coordinate `2` (in `basis`) of its value at the grid points of input node `i`. -/
def commonTwoIndexCorrectedInputWord
    {n f : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (X : CircuitValueInput n)
    (hh : RouteDimension (inputPaddedTranslatedCircuit X.2.1 X.1.2) ≤ f)
    (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F) :
    Fin n → Fin 2 :=
  fun i =>
    if zmodTwoToBool
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis hh
              (twoIndexInputGrid
                (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                (commonTwoIndexOneInputNodePerVar X) i q))
            (A ⟨0, commonTwoIndexLayerPos X⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
    then 1 else 0

/-- The input mismatch event for the common two-index verifier: an input location at which the
implicit input `W` differs from `commonTwoIndexCorrectedInputWord`. -/
def commonTwoIndexInputMismatchEvent
    {n B f : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f) (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hh4 : 4 ≤ f) (X : CircuitValueInput n) (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (x : Fin 1 → F) : Prop :=
  inputMismatchEvent
    (commonTwoIndexInputPoint basis hBf hB X) W
    (commonTwoIndexCorrectedInputWord basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) A) x

theorem commonTwoIndexInputMismatchEvent_le_inputLocationEvent
    {n B f : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f) (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hh4 : 4 ≤ f) (X : CircuitValueInput n) (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    {x : Fin 1 → F} (hx : commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A x) :
    inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X) x := by
  rcases hx with ⟨i, hi, _⟩
  exact ⟨i, hi⟩

/-- If `W` is `δ`-far from the word read off `A`, the mismatch event has probability at least `δ`
times the input density. -/
theorem commonTwoIndexInputFar_globalMismatchDensity
    {n B f : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hBf : B ≤ f) (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hh4 : 4 ≤ f) (X : CircuitValueInput n) (W : ImplicitInput n 1)
    (δ : ℝ) (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (hfar : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W δ
      (commonTwoIndexLayerPos X) A) :
    δ * Probability.eventProb (inputLocationEvent
      (commonTwoIndexInputPoint basis hBf hB X)) ≤
      Probability.eventProb (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A) := by
  unfold commonTwoIndexInputFar at hfar
  apply eventProb_inputMismatchEvent_le_of_relativeDistance_le
    (commonTwoIndexInputPoint basis hBf hB X)
    (commonTwoIndexInputPoint_injective basis hBf hB X) W
    (commonTwoIndexCorrectedInputWord basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) A)
  change δ ≤ PCP.RobustLTC.relativeDistance W (fun i : Fin n =>
    if zmodTwoToBool
        (basis.repr
          (MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode basis
              ((commonTwoIndexRouteDimension_le X hB).trans hBf)
              (twoIndexInputGrid
                (inputPaddedTranslatedCircuit X.2.1 X.1.2)
                (commonTwoIndexOneInputNodePerVar X) i q))
            (A ⟨0, commonTwoIndexLayerPos X⟩))
          ⟨2, lt_of_lt_of_le (by decide) hh4⟩)
    then 1 else 0)
  exact hfar

set_option maxHeartbeats 1200000 in
/-- The input-repair form of Claim 8.5 for the common two-index verifier: if the first assignment is
`8ε`-close to a low-degree polynomial `A ⟨0, _⟩` whose input word is `inputFarDelta`-far from
`W`, and the directions are nonzero and `λ`-biased, then with probability at least
`1 - samplingDelta / 4` over a random line the local repair event `claim85LocalRepairEvent` holds
with threshold `inputFarDelta - samplingDelta / 324` (under the stated parameter bounds). -/
theorem commonTwoIndex_claim85_inputRepair
    {n B f assignmentDegree : ℕ} {ε samplingDelta inputFarDelta lambda : ℝ}
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    [Nonempty Y] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f)
    (hBf : B ≤ f)
    (hB : Nat.clog 2 (5 * (3 * n + 19)) ≤ B)
    (hn : 0 < n)
    (X : CircuitValueInput n)
    (W : ImplicitInput n 1)
    (A : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → MvPolynomial (Fin 1) F)
    (assignment : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (hdir : ∀ y : Y, direction y ≠ 0)
    (hsmall : finiteFieldSmallBias direction lambda)
    (hlambda : 0 < lambda)
    (hsamplingDelta : 0 < samplingDelta)
    (hdegreeA : (A ⟨0, commonTwoIndexLayerPos X⟩).totalDegree ≤ assignmentDegree)
    (hcloseA : relativeDistance (assignment ⟨0, commonTwoIndexLayerPos X⟩)
      (fun x => MvPolynomial.eval x (A ⟨0, commonTwoIndexLayerPos X⟩)) < 8 * ε)
    (hinput : commonTwoIndexInputFar basis hh4 X
      ((commonTwoIndexRouteDimension_le X hB).trans hBf) W inputFarDelta
      (commonTwoIndexLayerPos X) A)
    (hε : 8 * ε ≤ (1 / 4 : ℝ))
    (hinput_lt : samplingDelta < inputFarDelta)
    (hinput_le_one : inputFarDelta ≤ 1)
    (hdegree_param : ((assignmentDegree + 1 : ℕ) : ℝ) /
      (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : assignmentDegree + 1 ≤ Fintype.card F)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 * ((n : ℝ) / (Fintype.card F : ℝ))) ≤ samplingDelta / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ samplingDelta / 12) :
    1 - samplingDelta / 4 ≤
      Probability.eventProb (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F)
          (nonzeroDirectionPivot (F := F) direction (fun y => hdir y)) =>
        claim85LocalRepairEvent
          (fun _ t => assignment ⟨0, commonTwoIndexLayerPos X⟩
            (s.2.1 + subfieldLineMap (K := F) (F := F) 1
              (direction s.1) t))
          (fun s => canonicalLineRestriction s.2.1 (direction s.1)
            (A ⟨0, commonTwoIndexLayerPos X⟩))
          (claim85InputRepairDistance
            (fun s => finiteFieldLineEventDensity
              (inputLocationEvent (commonTwoIndexInputPoint basis hBf hB X))
              direction (s.1, s.2.1))
            (fun s => finiteFieldLineEventDensity
              (commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A)
              direction (s.1, s.2.1)))
          assignmentDegree (inputFarDelta - samplingDelta / 324) s) := by
  let zeroLayer : Fin (5 * RouteDimension
      (inputPaddedTranslatedCircuit X.2.1 X.1.2)) :=
    ⟨0, commonTwoIndexLayerPos X⟩
  let inputPoint := commonTwoIndexInputPoint basis hBf hB X
  let inputEvent : (Fin 1 → F) → Prop := inputLocationEvent inputPoint
  let mismatchEvent : (Fin 1 → F) → Prop :=
    commonTwoIndexInputMismatchEvent basis hBf hB hh4 X W A
  let corrected : (Fin 1 → F) → F :=
    fun x => MvPolynomial.eval x (A zeroLayer)
  let correctedPoly : PCP.BGHSV04.canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction (fun y => hdir y)) → Polynomial F :=
    fun s => canonicalLineRestriction s.2.1 (direction s.1) (A zeroLayer)
  have hmu : 0 < Probability.eventProb inputEvent := by
    rw [eventProb_inputLocationEvent_eq_card_ratio inputPoint
      (commonTwoIndexInputPoint_injective basis hBf hB X)]
    have hncard : 0 < Fintype.card (Fin n) := by
      exact Fintype.card_pos_iff.mpr ⟨⟨0, hn⟩⟩
    have hΩcard : 0 < Fintype.card (Fin 1 → F) := by
      exact Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    positivity
  have hglobal : Probability.eventProb (fun x =>
      assignment zeroLayer x ≠ corrected x) ≤ 1 / 4 := by
    have hclose : relativeDistance (assignment zeroLayer) corrected < 8 * ε := by
      simpa [corrected] using hcloseA
    rw [Probability.eventProb_eq_filter_card_div]
    simpa [PCP.RobustLTC.relativeDistance, PCP.RobustLTC.hammingDistance] using
      hclose.le.trans hε
  have hglobal_input : inputFarDelta * Probability.eventProb inputEvent ≤
      Probability.eventProb mismatchEvent := by
    simpa [inputEvent, mismatchEvent] using
      (commonTwoIndexInputFar_globalMismatchDensity basis hBf hB hh4 X W
        inputFarDelta A hinput)
  have hsub : ∀ x, mismatchEvent x → inputEvent x := by
    intro x hx
    exact commonTwoIndexInputMismatchEvent_le_inputLocationEvent basis hBf hB hh4 X W A hx
  have hdirCanonical : ∀ y : Y, direction y ≠ 0 := hdir
  have hpoly : ∀ (s : PCP.BGHSV04.canonicalLineCarrier (F := F)
      (nonzeroDirectionPivot (F := F) direction hdirCanonical)) (t : F),
      (correctedPoly s).eval t = corrected
        (s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t) := by
    intro s t
    dsimp [correctedPoly, corrected]
    rw [canonicalLineRestriction_canonicalLinePoint_eval]
    rfl
  have hdegree : ∀ s, (correctedPoly s).natDegree ≤ assignmentDegree := by
    intro s
    exact (canonicalLineRestriction_natDegree_le s.2.1 (direction s.1)
      (A zeroLayer)).trans hdegreeA
  have hparamEvent : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (samplingDelta ^ 2 *
          Probability.eventProb (inputLocationEvent
            (commonTwoIndexInputPoint basis hBf hB X))) ≤ samplingDelta / 12 := by
    rw [commonTwoIndex_inputLocationEvent_prob basis hBf hB X]
    exact hparam
  change 1 - samplingDelta / 4 ≤
    Probability.eventProb (fun s : PCP.BGHSV04.canonicalLineCarrier (F := F)
        (nonzeroDirectionPivot (F := F) direction hdirCanonical) =>
      claim85LocalRepairEvent
        (fun _ t => assignment zeroLayer
          (s.2.1 + subfieldLineMap (K := F) (F := F) 1 (direction s.1) t))
        correctedPoly
        (claim85InputRepairDistance
          (fun s => finiteFieldLineEventDensity inputEvent direction
            (s.1, s.2.1))
          (fun s => finiteFieldLineEventDensity mismatchEvent direction
            (s.1, s.2.1))) assignmentDegree (inputFarDelta - samplingDelta / 324) s)
  exact claim85_canonical_line_repair_probability_ge_of_smallBias
    (actual := fun x => assignment zeroLayer x) (corrected := corrected)
    (direction := direction) hdirCanonical correctedPoly hpoly inputEvent mismatchEvent
    hsub lambda samplingDelta inputFarDelta hsmall (le_of_lt hlambda) hsamplingDelta hmu
    hglobal hglobal_input
    hinput_lt hinput_le_one hdegree hparamEvent hproof_param hdegree_param hcard

end
end
end PCP.BGHSV04
