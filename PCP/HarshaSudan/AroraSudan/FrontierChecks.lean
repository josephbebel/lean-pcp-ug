import ForMathlib.Complexity.BooleanConjunction
import PCP.HarshaSudan.AroraSudan.FrontierPlane
import PCP.HarshaSudan.AroraSudan.FrontierCubeFactory

namespace PCP.HarshaSudan.AroraSudan

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Conjunction of a finite list of Boolean outputs. -/
def frontierAllCircuit (k : ℕ) : Cslib.Circuits.Circuit signature k 1 :=
  ForMathlib.allBitsCircuit k

theorem eval_frontierAllCircuit {k : ℕ} (bits : Answer k) :
    (frontierAllCircuit k).eval interpretation bits 0 = true ↔ ∀ j, bits j = true :=
  ForMathlib.eval_allBitsCircuit bits

theorem size_frontierAllCircuit_le (k : ℕ) : (frontierAllCircuit k).size ≤ k + 1 :=
  ForMathlib.size_allBitsCircuit_le k

/-- Check every block prover against the curve evaluation at its anchor. -/
theorem exists_frontierStep6aCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {p f d D : ℕ}
    (hK : Fintype.card K ≤ 2 ^ f) (nodes : Fin p → K) :
    ∃ c : Cslib.Circuits.Circuit signature ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
        c.eval interpretation (answerFlatten (p + 3) (composedAnswerBitBudget f d D) answers) 0 =
          decide (∀ i : Fin p,
            ComposedAnswerAlphabet.field
                (decodeComposedAnswerExact K f d D (answers (blockIdx p i))) =
              MvPolynomial.eval (fun _ : Fin 1 => nodes i)
                (ComposedAnswerAlphabet.curvePoly
                  (decodeComposedAnswerExact K f d D (answers (curveIdx p)))))) ∧
      c.size ≤ p * (((D + 1) * ((f + 4) * 2 ^ (2 + f)) + D * ((f + 4) * 2 ^ (f + f))) +
        (f + 4) * 2 ^ (2 + f) + 5 * 2 ^ (f + f)) + (p + 1) := by
  classical
  have hlocal (i : Fin p) :
      ∃ c : Cslib.Circuits.Circuit signature ((p + 3) * composedAnswerBitBudget f d D) 1,
        (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
          c.eval interpretation (answerFlatten (p + 3) (composedAnswerBitBudget f d D) answers) 0 =
            decide (ComposedAnswerAlphabet.field
                (decodeComposedAnswerExact K f d D (answers (blockIdx p i))) =
              MvPolynomial.eval (fun _ : Fin 1 => nodes i)
                (ComposedAnswerAlphabet.curvePoly
                  (decodeComposedAnswerExact K f d D (answers (curveIdx p)))))) ∧
        c.size ≤ ((D + 1) * ((f + 4) * 2 ^ (2 + f)) + D * ((f + 4) * 2 ^ (f + f))) +
          (f + 4) * 2 ^ (2 + f) + 5 * 2 ^ (f + f) := by
    obtain ⟨value, heval, hsize⟩ :=
      exists_frontierCurveValueCircuit (d := d) (D := D) hK (nodes i)
    obtain ⟨c, hc, hbound⟩ :=
      exists_frontierFieldComparisonCircuit hK (blockIdx p i) (curveIdx p) _ value heval
    exact ⟨c, hc, hbound.trans (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _)⟩
  choose checks hchecks hsizes using hlocal
  refine ⟨(frontierAllCircuit p).comp (Circuit.pi checks), ?_, ?_⟩
  · intro answers
    apply Bool.eq_iff_iff.mpr
    simp only [circuit_simps, eval_frontierAllCircuit, hchecks, decide_eq_true_eq]
  · rw [Circuit.size_comp, Circuit.size_pi]
    apply Nat.add_le_add _ (size_frontierAllCircuit_le p)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsizes i)

/-- Evaluate the curve at the five verifier nodes and apply the fixed-arity field predicate. -/
theorem exists_frontierStep6dCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m N h k r₂ p f d D : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f)
    (samp : PCP.HarshaSudan.RandTape r₂ → (Fin N → K))
    (C : PCP.HarshaSudan.AroraSafra.ArithCircuit K m N h k)
    (R : PCP.HarshaSudan.RandTape r₂) (nodes : Fin (3 + 2) → K) :
    ∃ c : Cslib.Circuits.Circuit signature
        ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
          c.eval interpretation (PCP.HarshaSudan.answerFlatten (p + 3)
            (composedAnswerBitBudget f d D) answers) 0 =
          (PCP.HarshaSudan.AroraSafra.tapeCircuitVerifier samp).accept C R
            (fun i => MvPolynomial.eval (fun _ : Fin 1 => nodes i)
              (ComposedAnswerAlphabet.curvePoly
                (decodeComposedAnswerExact K f d D (answers (curveIdx p)))))) ∧
      c.size ≤ 5 * ((D + 1) * ((f + 4) * 2 ^ (2 + f)) +
        D * ((f + 4) * 2 ^ (f + f))) + 5 * 2 ^ (5 * f) := by
  classical
  choose curves hcurves hsizes using
    (fun i : Fin 5 => exists_frontierCurveValueCircuit (d := d) (D := D) hK (nodes i))
  let A := composedAnswerBitBudget f d D
  let wires (_ : Fin 5) := proverAnswerWires p A (curveIdx p)
  let curveBundle := ForMathlib.selectedBlockCircuits curves wires
  let verdict := frontierTableCircuit (m := 1) fun (bits : Answer (5 * f)) _ =>
    decide (C.acceptTuple (samp R) (fun i => decodeFieldBits K f ((answerFlatten 5 f).symm bits i)))
  refine ⟨verdict.comp curveBundle, ?_, ?_⟩
  · intro answers
    let input := answerFlatten (p + 3) A answers
    let value (i : Fin 5) := MvPolynomial.eval (fun _ : Fin 1 => nodes i)
      (ComposedAnswerAlphabet.curvePoly (decodeComposedAnswerExact K f d D (answers (curveIdx p))))
    have hbundle : curveBundle.eval interpretation input =
        answerFlatten 5 f (fun i => encodeFieldBits hK (value i)) := by
      funext i
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp only [curveBundle, ForMathlib.eval_selectedBlockCircuits_apply, answerFlatten_apply]
      have hblock : input ∘ wires j = answers (curveIdx p) :=
        proverAnswerWires_flatten answers (curveIdx p)
      rw [hblock, hcurves]
    change (verdict.comp curveBundle).eval interpretation input 0 = _
    simp only [verdict, circuit_simps, hbundle, eval_frontierTableCircuit, Equiv.symm_apply_apply,
      decodeFieldBits_encode]
    rfl
  · have hv : verdict.size ≤ 5 * 2 ^ (5 * f) := size_frontierTableCircuit_le _
    simp only [curveBundle, circuit_simps, ForMathlib.size_selectedBlockCircuits]
    apply Nat.add_le_add _ hv
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hsizes i)

/-- Bounds for all four checks and their final conjunction. -/
noncomputable def composedFrontierAcceptBound (p f d D : ℕ) : ℕ :=
  let U := (f + 4) * 2 ^ (2 + f)
  let B := (f + 4) * 2 ^ (f + f)
  let E := 5 * 2 ^ (f + f)
  p * (((D + 1) * U + D * B) + U + E) + (p + 1) +
    ((D + 2) * U + D * B + E) +
    ((d + 1) ^ 2 * U + (d + 2) * (d * B) +
      (planeHighDegreeExponents d).length * (5 * 2 ^ (2 + f) + 20) +
      (f + 4) * 2 ^ (1 + f) + U + E) +
    (5 * ((D + 1) * U + D * B) + 5 * 2 ^ (5 * f)) + 5

/-- Assemble the four Frontier checks over the same flattened tape. -/
theorem exists_frontierComposedChecksCircuit
    {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {m N h k r r₂ p f d D : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f)
    (samp₂ : PCP.HarshaSudan.RandTape r₂ → (Fin N → K))
    (circuit : PCP.HarshaSudan.RandTape r → PCP.HarshaSudan.AroraSafra.ArithCircuit K m N h k)
    (s : ComposedSample K m r r₂ p (3 + 2)) :
    ∃ c : Cslib.Circuits.Circuit signature
        ((p + 3) * composedAnswerBitBudget f d D) 1,
      (∀ answers : Fin (p + 3) → Answer (composedAnswerBitBudget f d D),
          c.eval interpretation (PCP.HarshaSudan.answerFlatten (p + 3)
            (composedAnswerBitBudget f d D) answers) 0 =
          decide
            ((∀ i : Fin p,
                ComposedAnswerAlphabet.field
                    (decodeComposedAnswerExact K f d D (answers (blockIdx p i))) =
                  MvPolynomial.eval (fun _ : Fin 1 =>
                    curveCoord ((3 + 2) + p) s.t₁
                      (Fin.castSucc (Fin.natAdd (3 + 2) i)))
                    (ComposedAnswerAlphabet.curvePoly
                      (decodeComposedAnswerExact K f d D (answers (curveIdx p))))) ∧
              ComposedAnswerAlphabet.field
                    (decodeComposedAnswerExact K f d D (answers (pointIdx p))) =
                  MvPolynomial.eval (fun _ : Fin 1 => s.t₁)
                    (ComposedAnswerAlphabet.curvePoly
                      (decodeComposedAnswerExact K f d D (answers (curveIdx p)))) ∧
              ComposedAnswerAlphabet.field
                    (decodeComposedAnswerExact K f d D (answers (pointIdx p))) =
                  MvPolynomial.eval s.coords
                    (ComposedAnswerAlphabet.planePoly
                      (decodeComposedAnswerExact K f d D (answers (planeIdx p)))) ∧
              (PCP.HarshaSudan.AroraSafra.tapeCircuitVerifier samp₂).accept
                  (circuit s.outer) s.inner
                  (fun i => MvPolynomial.eval (fun _ : Fin 1 =>
                    curveCoord ((3 + 2) + p) s.t₁
                      (Fin.castSucc (Fin.castAdd p i)))
                    (ComposedAnswerAlphabet.curvePoly
                      (decodeComposedAnswerExact K f d D (answers (curveIdx p))))) = true)) ∧
        c.size ≤ composedFrontierAcceptBound p f d D := by
  classical
  let blockNodes : Fin p → K := fun i =>
    curveCoord ((3 + 2) + p) s.t₁ (Fin.castSucc (Fin.natAdd (3 + 2) i))
  let verifierNodes : Fin (3 + 2) → K := fun i =>
    curveCoord ((3 + 2) + p) s.t₁ (Fin.castSucc (Fin.castAdd p i))
  obtain ⟨ca, ha, hsa⟩ := exists_frontierStep6aCircuit (d := d) (D := D) hK blockNodes
  obtain ⟨cb, hb, hsb⟩ := exists_frontierStep6bCircuit (p := p) (d := d) (D := D) hK s.t₁
  obtain ⟨cc, hc, hsc⟩ := exists_frontierStep6cCircuit (p := p) (d := d) (D := D) hK s.coords
  obtain ⟨cd, hd, hsd⟩ := exists_frontierStep6dCircuit (p := p) (d := d) (D := D)
    hK samp₂ (circuit s.outer) s.inner verifierNodes
  let checks : Fin 4 → Cslib.Circuits.Circuit signature ((p + 3) * composedAnswerBitBudget f d D) 1 :=
    ![ca, cb, cc, cd]
  refine ⟨(frontierAllCircuit 4).comp (Circuit.pi checks), ?_, ?_⟩
  · intro answers
    apply Bool.eq_iff_iff.mpr
    simp only [circuit_simps, eval_frontierAllCircuit, Fin.forall_fin_succ, Fin.forall_fin_zero,
      checks, Matrix.cons_val_zero, Matrix.cons_val_succ, ha, hb, hc, hd, decide_eq_true_eq,
      and_true, blockNodes, verifierNodes]
  · rw [Circuit.size_comp, Circuit.size_pi]
    apply Nat.add_le_add _ (size_frontierAllCircuit_le 4)
    simp only [checks, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Nat.add_zero]
    omega

/-- The native decision circuit supplies a cube certificate for each fixed tape. -/
theorem composedMIPVerifier_frontierDecision_tape
    {K : Type} [Field K] [Fintype K] [DecidableEq K] {OrigStmt Q : Type} [Fintype Q]
    {m N h k r r₂ p f d D r' : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f)
    (samp₂ : RandTape r₂ → (Fin N → K))
    (ρ : AroraSafra.BlockProjection K m p)
    (question : OrigStmt → RandTape r → Fin p → Q)
    (circuit : OrigStmt → RandTape r → AroraSafra.ArithCircuit K m N h k)
    (samp : RandTape r' → ComposedSample K m r r₂ p (3 + 2))
    (φ : OrigStmt) (R' : RandTape r') :
    CubeDecisionCertificate
      ((composedMIPVerifier (AroraSafra.tapeCircuitVerifier samp₂)
        ρ question circuit f d D samp).decisionFunction φ R')
      (composedFrontierAcceptBound p f d D) := by
  classical
  obtain ⟨c, hc, hsize⟩ := exists_frontierComposedChecksCircuit (d := d) (D := D)
    hK samp₂ (circuit φ) (samp R')
  apply cubeDecisionCertificate_of_frontier c hsize
  intro bits
  let answers := (answerFlatten (p + 3) (composedAnswerBitBudget f d D)).symm bits
  have hbits : answerFlatten (p + 3) (composedAnswerBitBudget f d D) answers = bits :=
    Equiv.apply_symm_apply _ _
  rw [← hbits, MIPVerifier.decisionFunction_apply, hc]
  apply Bool.eq_iff_iff.mpr
  simp only [composedMIPVerifier, decide_eq_true_eq, composedAccept,
    constComposedProvers, curveValue, planeValue]
  constructor
  · intro hP
    exact @decide_eq_true _ (Classical.propDecidable _) hP
  · intro hP
    exact @of_decide_eq_true _ (Classical.propDecidable _) hP

theorem composedFrontierAcceptBound_le_envelope (p f d D : ℕ) (hf : 0 < f) :
    composedFrontierAcceptBound p f d D ≤ 100 * (p + f + d + D + 5) ^ 4 * 2 ^ (5 * f) := by
  let T := p + f + d + D + 5
  let X := 2 ^ (5 * f)
  have hX : 1 ≤ X := one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  have hT : 1 ≤ T := by dsimp [T]; omega
  have h₂ : 2 ^ (2 + f) ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : 2 ^ (1 + f) ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2 ^ (f + f) ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
  have hchecks : (planeHighDegreeExponents d).length ≤ T ^ 2 := by
    have h : (planeHighDegreeExponents d).length ≤ (d + 1) ^ 2 := by
      unfold planeHighDegreeExponents
      rw [Finset.length_toList]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact h.trans (Nat.pow_le_pow_left (by dsimp [T]; omega) 2)
  calc
    composedFrontierAcceptBound p f d D ≤
        T * (T * (T * X) + T * (T * X) + T * X + 5 * X) + T +
        (T * (T * X) + T * (T * X) + 5 * X) +
        (T ^ 2 * (T * X) + T * (T * (T * X)) +
          T ^ 2 * (5 * X + 20 * X) + T * X + T * X + 5 * X) +
        (5 * (T * (T * X) + T * (T * X)) + 5 * X) + 5 * X := by
      unfold composedFrontierAcceptBound
      dsimp only
      gcongr <;> first | exact Nat.le_mul_of_pos_right _ (by omega) | (dsimp [T]; omega)
    _ ≤ 100 * T ^ 4 * X := by
      have h14 : T ≤ T ^ 4 := Nat.le_self_pow (by decide) T
      have h24 : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by decide)
      have h34 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by decide)
      have h04 : 1 ≤ T ^ 4 := one_le_pow₀ hT
      have hTX : T ≤ T ^ 4 * X := h14.trans (Nat.le_mul_of_pos_right _ (by omega))
      have h1X := Nat.mul_le_mul_right X h14
      have h2X := Nat.mul_le_mul_right X h24
      have h3X := Nat.mul_le_mul_right X h34
      have h0X := Nat.mul_le_mul_right X h04
      ring_nf at h1X h2X h3X h0X ⊢
      omega

theorem cube_composedFrontierAcceptBound_le (p z M c A B f : ℕ)
    (hM : 4 ≤ M) (hc : Nat.clog 2 M = c) (hsq : c ^ 2 ≤ M)
    (hf : f ≤ A + B * c) (hfpos : 0 < f) :
    let d := 6 * (4 * ((z + 6) * (M / c) + 1) * (2 ^ (c + 1) - 1)) + 1
    let C := A + B + 100 * (p + 6) * (z + 7) + p + 5
    composedFrontierAcceptBound p f d (d * (5 + p)) ≤
      (100 * C ^ 4 * 2 ^ (5 * A) * 2 ^ (5 * B)) * M ^ (8 + 5 * B) := by
  dsimp only
  let v := (z + 6) * (M / c) + 1
  let d := 6 * (4 * v * (2 ^ (c + 1) - 1)) + 1
  let C := A + B + 100 * (p + 6) * (z + 7) + p + 5
  have hcM : c ≤ M := (show c ≤ c ^ 2 by nlinarith).trans hsq
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hv : v ≤ (z + 7) * M := by
    have h := Nat.mul_le_mul_left (z + 6) (Nat.div_le_self M c)
    dsimp [v]
    nlinarith
  have hpow : 2 ^ c ≤ 2 * M := by
    simpa only [hc] using two_pow_clog_le M (by omega)
  have hk : 2 ^ (c + 1) - 1 ≤ 4 * M := by
    rw [pow_succ]
    omega
  have hd : d ≤ 100 * (z + 7) * M ^ 2 := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hv) hk
    dsimp [d]
    nlinarith
  have hfM : f ≤ (A + B) * M ^ 2 := by
    calc
      f ≤ A + B * c := hf
      _ ≤ A * M + B * M := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.mul_le_mul_left _ hcM)
      _ = (A + B) * M := by ring
      _ ≤ (A + B) * M ^ 2 := Nat.mul_le_mul_left _ hM2
  have hT : p + f + d + d * (5 + p) + 5 ≤ C * M ^ 2 := by
    have hdeg := Nat.mul_le_mul_left (p + 6) hd
    have hp := Nat.le_mul_of_pos_right (p + 5) (show 0 < M ^ 2 by positivity)
    dsimp [C]
    linarith
  have hfield : 2 ^ (5 * f) ≤ 2 ^ (5 * A) * 2 ^ (5 * B) * M ^ (5 * B) := by
    calc
      _ ≤ 2 ^ (5 * (A + B * c)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 hf)
      _ = 2 ^ (5 * A) * (2 ^ c) ^ (5 * B) := by
        rw [show 5 * (A + B * c) = 5 * A + c * (5 * B) by ring, pow_add,
          pow_mul 2 c (5 * B)]
      _ ≤ 2 ^ (5 * A) * (2 * M) ^ (5 * B) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ 100 * (p + f + d + d * (5 + p) + 5) ^ 4 * 2 ^ (5 * f) :=
      composedFrontierAcceptBound_le_envelope _ _ _ _ hfpos
    _ ≤ 100 * (C * M ^ 2) ^ 4 * (2 ^ (5 * A) * 2 ^ (5 * B) * M ^ (5 * B)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hT 4)) hfield
    _ = _ := by rw [mul_pow, ← pow_mul, show 2 * 4 = 8 by decide, pow_add]; ring

end PCP.HarshaSudan.AroraSudan
