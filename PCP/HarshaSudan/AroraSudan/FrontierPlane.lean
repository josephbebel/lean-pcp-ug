import PCP.HarshaSudan.AroraSudan.FrontierHorner

namespace PCP.HarshaSudan.AroraSudan

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Evaluate the raw rectangular plane payload using two levels of Frontier Horner circuits. -/
theorem exists_frontierPlaneRawValueCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (coords : Fin 2 → K) :
    ∃ c : Cslib.Circuits.Circuit signature (composedAnswerBitBudget f d D) f,
      (∀ bits : Answer (composedAnswerBitBudget f d D),
        c.eval interpretation bits = encodeFieldBits hK
          (MvPolynomial.eval coords
            (decodeCoefficientBox (rawDecodedPlaneCoefficients K f d D bits)))) ∧
      c.size ≤ (d + 1) ^ 2 * ((f + 4) * 2 ^ (2 + f)) +
        (d + 2) * (d * ((f + 4) * 2 ^ (f + f))) := by
  let decode := frontierTableCircuit (guardedFieldBitFunction hK (fun _ => true))
  let select (slot : Fin ((d + 1) ^ 2)) :=
    composedAnswerTagAndSlotWires (f := f) (Fin.castLE (planeCoeffCount_le d D) slot)
  let coefficientCircuit := frontierSelectedBlocks decode select
  let inner := frontierHornerCircuit hK (coords 1) d
  let rows := frontierSelectedBlocks inner (bivariateInnerHornerWires d f)
  let outer := frontierHornerCircuit hK (coords 0) d
  refine ⟨outer.comp (rows.comp coefficientCircuit), ?_, ?_⟩
  · intro bits
    let coeffs := rawDecodedPlaneCoefficients K f d D bits
    have hcoeff : coefficientCircuit.eval interpretation bits =
        answerFlatten ((d + 1) ^ 2) f (fun slot =>
          encodeFieldBits hK (coeffs ((coeffBoxFinEquiv 2 d).symm slot))) := by
      rw [eval_frontierSelectedBlocks]
      apply congrArg (answerFlatten ((d + 1) ^ 2) f)
      funext slot
      rw [eval_frontierTableCircuit]
      change guardedFieldBitFunction hK (fun _ => true) (fun j => bits (select slot j)) = _
      rw [show (fun j => bits (select slot j)) =
        answerTagAndSlot (Fin.castLE (planeCoeffCount_le d D) slot) bits from
          composedAnswerTagAndSlotWires_apply _ _]
      exact rawPlaneCoefficientSlotBits_eq hK bits slot
    have hrows : rows.eval interpretation
        (answerFlatten ((d + 1) ^ 2) f (fun slot =>
          encodeFieldBits hK (coeffs ((coeffBoxFinEquiv 2 d).symm slot)))) =
      answerFlatten (d + 1) f (fun row => encodeFieldBits hK
        (fieldHornerValue (coords 1) d fun j => coeffs (bivariateCoeffBox d row j))) := by
      rw [eval_frontierSelectedBlocks]
      apply congrArg (answerFlatten (d + 1) f)
      funext row
      rw [bivariateInnerHornerWires_flatten, eval_frontierHornerCircuit]
    simp only [circuit_simps, hcoeff, hrows, outer, eval_frontierHornerCircuit]
    apply congrArg (encodeFieldBits hK)
    exact nestedFieldHornerValue_eq_eval_decodeCoefficientBox_two coords d coeffs
  · have hdecode : decode.size ≤ (f + 4) * 2 ^ (2 + f) := size_frontierTableCircuit_le _
    simp only [coefficientCircuit, rows, outer, circuit_simps, size_frontierSelectedBlocks]
    calc
      _ ≤ (d + 1) ^ 2 * ((f + 4) * 2 ^ (2 + f)) +
          (d + 1) * (d * ((f + 4) * 2 ^ (f + f))) + d * ((f + 4) * 2 ^ (f + f)) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hdecode)
          (Nat.mul_le_mul_left _ (size_frontierHornerCircuit_le hK (coords 1) d)))
          (size_frontierHornerCircuit_le hK (coords 0) d)
      _ = _ := by ring

/-- Check every listed high-degree coefficient and the plane-answer tag. -/
theorem exists_frontierPlaneChecksCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f d D : ℕ}
    (checks : List (PolynomialCoeffBox 2 d)) :
    ∃ c : Cslib.Circuits.Circuit signature (composedAnswerBitBudget f d D) 1,
      (∀ bits : Answer (composedAnswerBitBudget f d D),
        c.eval interpretation bits 0 =
          (checks.all (fun e => decide (rawDecodedPlaneCoefficients K f d D bits e = 0)) &&
            planeTagGuard (splitTape 2 (composedAnswerCoeffCount d D * f) bits).1)) ∧
      c.size ≤ checks.length * (5 * 2 ^ (2 + f) + 20) := by
  induction checks with
  | nil =>
    refine ⟨Circuit.wiring signature (fun _ => firstComposedAnswerTagWire
      (f := f) (d := d) (D := D)), ?_, ?_⟩
    · intro bits
      simpa [circuit_simps, planeTagGuard] using firstComposedAnswerTagWire_apply bits
    · simp [circuit_simps]
  | cons e checks ih =>
    obtain ⟨tail, htail, htailSize⟩ := ih
    let test := frontierTableCircuit (rawFieldZeroBitFunction K f)
    let check := test.comp (Circuit.wiring signature
      (composedAnswerTagAndSlotWires (f := f)
        (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e))))
    let both := frontierTableCircuit (m := 1) fun (bits : Answer 2) _ => bits 0 && bits 1
    refine ⟨both.comp (check.append tail), ?_, ?_⟩
    · intro bits
      have hcheck : check.eval interpretation bits 0 =
          decide (rawDecodedPlaneCoefficients K f d D bits e = 0) := by
        simp only [check, test, circuit_simps, eval_frontierTableCircuit]
        change rawFieldZeroBitFunction K f (fun i =>
          bits (composedAnswerTagAndSlotWires
            (Fin.castLE (planeCoeffCount_le d D) (coeffBoxFinEquiv 2 d e)) i)) 0 = _
        rw [composedAnswerTagAndSlotWires_apply]
        exact rawFieldZeroBitFunction_planeSlot bits e
      simp only [both, circuit_simps, eval_frontierTableCircuit]
      change (check.eval interpretation bits 0 && tail.eval interpretation bits 0) = _
      rw [hcheck, htail, List.all_cons, Bool.and_assoc]
    · have htest : test.size ≤ 5 * 2 ^ (2 + f) := size_frontierTableCircuit_le _
      have hboth : both.size ≤ 20 := size_frontierTableCircuit_le _
      simp only [check, circuit_simps, Nat.zero_add, List.length_cons]
      rw [Nat.succ_mul checks.length]
      omega

/-- Evaluate a tagged plane answer with the semantic decoder's zero fallback. -/
theorem exists_frontierPlaneValueCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (coords : Fin 2 → K) :
    ∃ c : Cslib.Circuits.Circuit signature (composedAnswerBitBudget f d D) f,
      (∀ bits : Answer (composedAnswerBitBudget f d D),
        c.eval interpretation bits = encodeFieldBits hK
          (MvPolynomial.eval coords
            (ComposedAnswerAlphabet.planePoly (decodeComposedAnswerExact K f d D bits)))) ∧
      c.size ≤ (d + 1) ^ 2 * ((f + 4) * 2 ^ (2 + f)) +
        (d + 2) * (d * ((f + 4) * 2 ^ (f + f))) +
        (planeHighDegreeExponents d).length * (5 * 2 ^ (2 + f) + 20) +
        (f + 4) * 2 ^ (1 + f) := by
  obtain ⟨raw, hraw, hrawSize⟩ := exists_frontierPlaneRawValueCircuit (d := d) (D := D) hK coords
  obtain ⟨valid, hvalid, hvalidSize⟩ :=
    exists_frontierPlaneChecksCircuit (K := K) (f := f) (D := D) (planeHighDegreeExponents d)
  let select := frontierTableCircuit (fieldValiditySelectBitFunction hK)
  refine ⟨select.comp (valid.append raw), ?_, ?_⟩
  · intro bits
    have hvalid' : valid.eval interpretation bits = fun _ => decodedPlaneBoxValid K f d D bits := by
      funext i
      rw [Fin.eq_zero i, hvalid]
      exact planeBoxValidityCheck_eq_decodedPlaneBoxValid bits
    simp only [select, circuit_simps, eval_frontierTableCircuit, hvalid', hraw]
    rw [show ∀ (x : Answer 1) (y : Answer f), Fin.append x y = (splitTape 1 f).symm (x, y) by
      intro x y
      funext i
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [Fin.append_left, splitTape]
      · intro j
        rw [Fin.append_right]
        simp [splitTape, finSumFinEquiv_symm_apply_natAdd]]
    rw [fieldValiditySelectBitFunction_encode, planePoly_decodeComposedAnswerExact_eq_if]
    split <;> simp_all
  · have hselect : select.size ≤ (f + 4) * 2 ^ (1 + f) := size_frontierTableCircuit_le _
    simp only [circuit_simps]
    omega

/-- Compare the point prover's field value with the guarded plane evaluation. -/
theorem exists_frontierStep6cCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p f d D : ℕ} [NeZero f] (hK : Fintype.card K ≤ 2 ^ f)
    (coords : Fin 2 → K) :
    ∃ c : Cslib.Circuits.Circuit signature
        ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
          c.eval interpretation (PCP.HarshaSudan.answerFlatten (p + 3)
            (composedAnswerBitBudget f d D) answers) 0 =
          decide
            (ComposedAnswerAlphabet.field
                (decodeComposedAnswerExact K f d D (answers (pointIdx p))) =
              MvPolynomial.eval coords
                (ComposedAnswerAlphabet.planePoly
                  (decodeComposedAnswerExact K f d D (answers (planeIdx p)))))) ∧
      c.size ≤ (d + 1) ^ 2 * ((f + 4) * 2 ^ (2 + f)) +
        (d + 2) * (d * ((f + 4) * 2 ^ (f + f))) +
        (planeHighDegreeExponents d).length * (5 * 2 ^ (2 + f) + 20) +
        (f + 4) * 2 ^ (1 + f) + (f + 4) * 2 ^ (2 + f) + 5 * 2 ^ (f + f) := by
  obtain ⟨value, heval, hsize⟩ := exists_frontierPlaneValueCircuit (d := d) (D := D) hK coords
  obtain ⟨c, hc, hbound⟩ :=
    exists_frontierFieldComparisonCircuit hK (pointIdx p) (planeIdx p) _ value heval
  exact ⟨c, hc, hbound.trans (by omega)⟩

end PCP.HarshaSudan.AroraSudan
