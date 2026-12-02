import PCP.HarshaSudan.AroraSudan.Lemma5
import PCP.HarshaSudan.FrontierTableCircuit
import CslibFrontier.Computability.Circuit.Replication

namespace PCP.HarshaSudan.AroraSudan

open Cslib.Circuits Cslib.Circuits.Boolean

noncomputable section

/-- The local Horner step computes `x + t*y` on two field blocks. -/
def frontierHornerStep {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (t : K) :
    Cslib.Circuits.Circuit signature (f + f) f :=
  frontierTableCircuit fun bits => encodeFieldBits hK
    (decodeFieldBits K f (fun i => bits (Fin.castAdd f i)) +
      t * decodeFieldBits K f (fun i => bits (Fin.natAdd f i)))

/-- Horner evaluation, compiling only the local two-field-block operation at each stage. -/
def frontierHornerCircuit {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (t : K) :
    (D : ℕ) → Cslib.Circuits.Circuit signature ((D + 1) * f) f
  | 0 => Circuit.wiring signature (firstCoefficientWires 0 f)
  | D + 1 =>
    (frontierHornerStep hK t).comp
      ((Circuit.wiring signature (firstCoefficientWires (D + 1) f)).append
        ((frontierHornerCircuit hK t D).comp (Circuit.wiring signature (tailCoefficientWires D f))))

theorem eval_frontierHornerCircuit {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (t : K) (D : ℕ) (coeffs : Fin (D + 1) → K) :
    (frontierHornerCircuit hK t D).eval interpretation
      (answerFlatten (D + 1) f (fun i => encodeFieldBits hK (coeffs i))) =
      encodeFieldBits hK (fieldHornerValue t D coeffs) := by
  induction D with
  | zero =>
    simp only [frontierHornerCircuit, circuit_simps, Function.comp_def,
      firstCoefficientWires_flatten, fieldHornerValue]
  | succ D ih =>
    simp only [frontierHornerCircuit, circuit_simps, Function.comp_def,
      firstCoefficientWires_flatten, tailCoefficientWires_flatten, ih, frontierHornerStep,
      eval_frontierTableCircuit, Fin.append_left, Fin.append_right, decodeFieldBits_encode,
      fieldHornerValue]

theorem size_frontierHornerCircuit_le {K : Type} [Field K] [Fintype K] {f : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (t : K) (D : ℕ) :
    (frontierHornerCircuit hK t D).size ≤ D * ((f + 4) * 2 ^ (f + f)) := by
  have hstep : (frontierHornerStep hK t).size ≤ (f + 4) * 2 ^ (f + f) :=
    size_frontierTableCircuit_le _
  induction D with
  | zero => simp [frontierHornerCircuit, circuit_simps]
  | succ D ih =>
    simp only [frontierHornerCircuit, circuit_simps, Nat.zero_add]
    rw [Nat.succ_mul D ((f + 4) * 2 ^ (f + f))]
    exact Nat.add_le_add ih hstep

/-- Decode a tagged curve answer and evaluate it at the prescribed field point. Each
coefficient decoder reads the common tag and one payload block. -/
theorem exists_frontierCurveValueCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (t : K) :
    ∃ c : Cslib.Circuits.Circuit signature (composedAnswerBitBudget f d D) f,
      (∀ bits : Answer (composedAnswerBitBudget f d D),
        c.eval interpretation bits = encodeFieldBits hK
          (MvPolynomial.eval (fun _ : Fin 1 => t)
            (ComposedAnswerAlphabet.curvePoly (decodeComposedAnswerExact K f d D bits)))) ∧
      c.size ≤ (D + 1) * ((f + 4) * 2 ^ (2 + f)) + D * ((f + 4) * 2 ^ (f + f)) := by
  let localCircuit := frontierTableCircuit (guardedFieldBitFunction hK curveTagGuard)
  let select (i : Fin (D + 1)) :=
    composedAnswerTagAndSlotWires (f := f) (curveCoefficientSlot d D i)
  let coeffCircuit := frontierSelectedBlocks localCircuit select
  refine ⟨(frontierHornerCircuit hK t D).comp coeffCircuit, ?_, ?_⟩
  · intro bits
    let P := ComposedAnswerAlphabet.curvePoly (decodeComposedAnswerExact K f d D bits)
    let coeffs : Fin (D + 1) → K := fun i =>
      P.coeff (coeffBoxMonomial ((univariateCoeffBoxEquiv D).symm i))
    have hcoeff : coeffCircuit.eval interpretation bits =
        answerFlatten (D + 1) f (fun i => encodeFieldBits hK (coeffs i)) := by
      funext j
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [coeffCircuit, eval_frontierSelectedBlocks, localCircuit,
        eval_frontierTableCircuit, answerFlatten_apply]
      have hinput : (fun j => bits (select i j)) =
          answerTagAndSlot (curveCoefficientSlot d D i) bits :=
        composedAnswerTagAndSlotWires_apply _ _
      rw [hinput]
      exact congrFun (by simpa [curveCoefficientSlot, coeffs, P] using
        curveComponentCoeffBits_eq hK bits ((univariateCoeffBoxEquiv D).symm i)) k
    simp only [circuit_simps, hcoeff, eval_frontierHornerCircuit]
    apply congrArg (encodeFieldBits hK)
    exact fieldHornerValue_coeff_eq_eval t D P (ComposedAnswerAlphabet.curvePoly_totalDegree_le _)
  · have hlocal : localCircuit.size ≤ (f + 4) * 2 ^ (2 + f) := size_frontierTableCircuit_le _
    simp only [coeffCircuit, circuit_simps, size_frontierSelectedBlocks]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hlocal) (size_frontierHornerCircuit_le hK t D)

/-- Compare the decoded point answer with a field-valued circuit on another prover's answer. -/
theorem exists_frontierFieldComparisonCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {p f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (fieldProver other : Fin (p + 3))
    (g : Answer (composedAnswerBitBudget f d D) → K)
    (value : Cslib.Circuits.Circuit signature (composedAnswerBitBudget f d D) f)
    (hvalue : ∀ bits, value.eval interpretation bits = encodeFieldBits hK (g bits)) :
    ∃ c : Cslib.Circuits.Circuit signature ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
        c.eval interpretation (answerFlatten (p + 3) (composedAnswerBitBudget f d D) answers) 0 =
          decide (ComposedAnswerAlphabet.field
            (decodeComposedAnswerExact K f d D (answers fieldProver)) = g (answers other))) ∧
      c.size ≤ value.size + (f + 4) * 2 ^ (2 + f) + 5 * 2 ^ (f + f) := by
  let A := composedAnswerBitBudget f d D
  let pointTable := frontierTableCircuit (guardedFieldBitFunction hK fieldTagGuard)
  let pointWire := composedAnswerTagAndSlotWires (f := f) (firstComposedCoeffSlot d D)
  let point := pointTable.comp (Circuit.wiring signature pointWire)
  let eqTable := frontierTableCircuit (m := 1) fun (bits : Answer (f + f)) _ =>
    decide (decodeFieldBits K f (fun i => bits (Fin.castAdd f i)) =
      decodeFieldBits K f (fun i => bits (Fin.natAdd f i)))
  let ps := Circuit.wiring signature (proverAnswerWires p A fieldProver)
  let cs := Circuit.wiring signature (proverAnswerWires p A (other))
  refine ⟨eqTable.comp ((point.comp ps).append (value.comp cs)), ?_, ?_⟩
  · intro answers
    have hread (j : Fin (p + 3)) :
        answerFlatten (p + 3) A answers ∘ proverAnswerWires p A j = answers j :=
      proverAnswerWires_flatten answers j
    simp only [eqTable, ps, cs, circuit_simps,
      eval_frontierTableCircuit, Fin.append_left, Fin.append_right]
    change decide (decodeFieldBits K f (point.eval interpretation
      (answerFlatten (p + 3) A answers ∘ proverAnswerWires p A fieldProver)) =
      decodeFieldBits K f (value.eval interpretation
        (answerFlatten (p + 3) A answers ∘ proverAnswerWires p A (other)))) = _
    have hp : point.eval interpretation (answers fieldProver) =
        encodeFieldBits hK
          (ComposedAnswerAlphabet.field (decodeComposedAnswerExact K f d D (answers fieldProver))) := by
      simp only [point, pointTable, circuit_simps, eval_frontierTableCircuit]
      rw [show (answers fieldProver ∘ pointWire) =
        answerTagAndSlot (firstComposedCoeffSlot d D) (answers fieldProver) from
          composedAnswerTagAndSlotWires_apply _ _]
      exact fieldComponentBits_eq hK _
    rw [hread, hread, hp, hvalue, decodeFieldBits_encode, decodeFieldBits_encode]
  · have hp : pointTable.size ≤ (f + 4) * 2 ^ (2 + f) := size_frontierTableCircuit_le _
    have he : eqTable.size ≤ 5 * 2 ^ (f + f) := size_frontierTableCircuit_le _
    simp only [point, ps, cs, circuit_simps, Nat.zero_add]
    omega

/-- Compare the point prover's field value with the curve at the prescribed anchor. -/
theorem exists_frontierStep6bCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {p f d D : ℕ} [NeZero f] (hK : Fintype.card K ≤ 2 ^ f) (t : K) :
    ∃ c : Cslib.Circuits.Circuit signature
        ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
          c.eval interpretation (PCP.HarshaSudan.answerFlatten (p + 3)
            (composedAnswerBitBudget f d D) answers) 0 =
          decide
            (ComposedAnswerAlphabet.field
                (decodeComposedAnswerExact K f d D (answers (pointIdx p))) =
              MvPolynomial.eval (fun _ : Fin 1 => t)
                (ComposedAnswerAlphabet.curvePoly
                  (decodeComposedAnswerExact K f d D (answers (curveIdx p)))))) ∧
        c.size ≤ (D + 2) * ((f + 4) * 2 ^ (2 + f)) +
          D * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ (f + f) := by
  obtain ⟨value, heval, hsize⟩ := exists_frontierCurveValueCircuit (d := d) (D := D) hK t
  obtain ⟨c, hc, hbound⟩ :=
    exists_frontierFieldComparisonCircuit hK (pointIdx p) (curveIdx p) _ value heval
  refine ⟨c, hc, hbound.trans ?_⟩
  calc
    _ ≤ ((D + 1) * ((f + 4) * 2 ^ (2 + f)) + D * ((f + 4) * 2 ^ (f + f))) +
        (f + 4) * 2 ^ (2 + f) + 5 * 2 ^ (f + f) := by omega
    _ = _ := by ring

end
end PCP.HarshaSudan.AroraSudan
