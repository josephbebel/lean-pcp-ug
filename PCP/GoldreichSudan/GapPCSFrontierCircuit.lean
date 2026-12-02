import PCP.GoldreichSudan.GapPCS
import PCP.HarshaSudan.FrontierAlgCircuit
import PCP.HarshaSudan.CircuitSubstitution

namespace PCP.GoldreichSudan

open PCP.HarshaSudan
open Cslib.Circuits Cslib.Circuits.Boolean

noncomputable section

/-- The selected constraint with each lifted-node value replaced by evaluation of the
input coefficient box. -/
def rGapPCSConstraintCoefficientCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r m b q : ℕ}
    (I : RGapPCSInstance F r m b q) (j : Fin I.t) :
    PCP.BGHSV05.AlgCircuit F ((r * I.d + 1) ^ 3) :=
  algCircuitSubstitute
    (fun u => hsFixedPointEvalAlgCircuit (hsCoefficientBoxFinEquiv 3 (r * I.d))
      (rGapPCSLiftedNode I j u)) (I.A j)

theorem size_rGapPCSConstraintCoefficientCircuit_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r m b q : ℕ}
    (I : RGapPCSInstance F r m b q) (j : Fin I.t) :
    (rGapPCSConstraintCoefficientCircuit I j).size ≤ I.s * (4 * (r * I.d + 1) ^ 3 + 1) := by
  apply (algCircuitSubstitute_size_le _ _ _ (by omega) (fun u =>
    hsFixedPointEvalAlgCircuit_size_le _ (rGapPCSLiftedNode I j u))).trans
  exact Nat.mul_le_mul_right _ (I.A_size_le j)

theorem eval_rGapPCSConstraintCoefficientCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r m b q : ℕ}
    (I : RGapPCSInstance F r m b q) (j : Fin I.t)
    (values : Fin ((r * I.d + 1) ^ 3) → F) :
    (rGapPCSConstraintCoefficientCircuit I j).eval values = (I.A j).eval (fun u =>
      MvPolynomial.eval (rGapPCSLiftedNode I j u)
        (decodeHSCoefficientBox fun e => values (hsCoefficientBoxFinEquiv 3 (r * I.d) e))) := by
  simp only [rGapPCSConstraintCoefficientCircuit, algCircuitSubstitute_eval,
    hsFixedPointEvalAlgCircuit_eval]

/-- The selected GapPCS constraint compiled to Frontier gates on the encoded coefficient box. -/
theorem exists_rGapPCSConstraintFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r m b q f : ℕ}
    (I : RGapPCSInstance F r m b q) (j : Fin I.t) (hF : Fintype.card F = 2 ^ f) :
    let N := (r * I.d + 1) ^ 3
    let S := I.s * (4 * N + 1)
    ∃ c : Cslib.Circuits.Circuit signature (N * f) 1,
      (∀ bits : Answer (N * f), c.eval interpretation bits 0 =
        decide ((I.A j).eval (fun u =>
          MvPolynomial.eval (rGapPCSLiftedNode I j u)
            (decodeHSCoefficientBox fun e => algBitDecodeField F f
              ((answerFlatten N f).symm bits (hsCoefficientBoxFinEquiv 3 (r * I.d) e)))) = 0)) ∧
      c.size ≤ S * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ f := by
  let N := (r * I.d + 1) ^ 3
  let C := rGapPCSConstraintCoefficientCircuit I j
  let zeroTest := frontierTableCircuit (m := 1) fun bits _ =>
    decide (algBitDecodeField F f bits = 0)
  refine ⟨zeroTest.comp (frontierAlgCircuit hF.le C), ?_, ?_⟩
  · intro bits
    let values : Fin N → F := fun i => algBitDecodeField F f ((answerFlatten N f).symm bits i)
    have hbits : answerFlatten N f (fun i => algBitEncodeField hF.le (values i)) = bits := by
      rw [show (fun i => algBitEncodeField hF.le (values i)) = (answerFlatten N f).symm bits by
        funext i
        exact algBitEncodeField_decode_of_card_eq hF _, Equiv.apply_symm_apply]
    have heval := eval_frontierAlgCircuit hF.le C values
    rw [hbits] at heval
    simp only [zeroTest, circuit_simps, heval, eval_frontierTableCircuit,
      algBitDecodeField_encode, C, eval_rGapPCSConstraintCoefficientCircuit, values, N]
  · simp only [circuit_simps]
    exact Nat.add_le_add ((size_frontierAlgCircuit_le hF.le C).trans
      (Nat.mul_le_mul_right _ (size_rGapPCSConstraintCoefficientCircuit_le I j)))
      (size_frontierTableCircuit_le _)

theorem frontierFixedPointEval_allBits
    {F : Type*} [Field F] [Fintype F] {n d N f : ℕ}
    (hF : Fintype.card F = 2 ^ f)
    (slot : HSCoefficientBox n d → Fin N) (x : Fin n → F)
    (c : Cslib.Circuits.Circuit signature (N * f) f)
    (hc : ∀ v : Fin N → F,
      c.eval interpretation (answerFlatten N f (fun i => algBitEncodeField hF.le (v i))) =
        algBitEncodeField hF.le (MvPolynomial.eval x (decodeHSCoefficientBox fun e => v (slot e))))
    (bits : Answer (N * f)) :
    c.eval interpretation bits = algBitEncodeField hF.le
      (MvPolynomial.eval x (decodeHSCoefficientBox fun e =>
        algBitDecodeField F f ((answerFlatten N f).symm bits (slot e)))) := by
  let v : Fin N → F := fun i => algBitDecodeField F f ((answerFlatten N f).symm bits i)
  have hv : (fun i => algBitEncodeField hF.le (v i)) = (answerFlatten N f).symm bits := by
    funext i
    exact algBitEncodeField_decode_of_card_eq hF _
  simpa only [hv, Equiv.apply_symm_apply] using hc v

open scoped Classical in
/-- For a fixed random string `R`, there is a Boolean circuit on `f + (d + 1)²·f` bits (a point
answer followed by the coefficients of a degree-`d` bivariate polynomial) that decides the
predicate `V₁` of `rGapPCSModuloVerifier`, the plane-value comparison, on every input, with the
stated size bound. -/
theorem exists_rGapPCSComponentOneFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q f selectorBits : ℕ} [NeZero f]
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    (R : RGapPCSModuloRand F m selectorBits)
    (hF : Fintype.card F = 2 ^ f) :
    let N := (I.d + 1) ^ 2
    let T := N * f
    ∃ c : Cslib.Circuits.Circuit signature (f + T) 1,
      (∀ bits : Answer (f + T), c.eval interpretation bits 0 =
        decide ((rGapPCSModuloVerifier I ht hr selectorBits).V₁ R
          (algBitDecodeField F f (fun i => bits (Fin.castAdd T i)))
          ⟨decodeHSCoefficientBox (fun e : HSCoefficientBox 2 I.d =>
            algBitDecodeField F f
              ((answerFlatten N f).symm (fun i => bits (Fin.natAdd f i))
                (hsCoefficientBoxFinEquiv 2 I.d e))),
            (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩)) ∧
      c.size ≤ (4 * N + 1) * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ (f + f) := by
  dsimp only
  let N := (I.d + 1) ^ 2
  let T := N * f
  obtain ⟨cp, hp, hpsize⟩ :=
    exists_frontierFixedPointEvalCircuit hF.le (hsCoefficientBoxFinEquiv 2 I.d) R.1.1.2
  let verdict := frontierTableCircuit (m := 1) fun (bits : Answer (f + f)) _ =>
    decide (algBitDecodeField F f (fun i => bits (Fin.natAdd f i)) =
      algBitDecodeField F f (fun i => bits (Fin.castAdd f i)))
  let point := Cslib.Circuits.Circuit.wiring signature (Fin.castAdd T : Fin f → Fin (f + T))
  let suffix := Cslib.Circuits.Circuit.wiring signature (Fin.natAdd f : Fin T → Fin (f + T))
  refine ⟨verdict.comp (point.append (cp.comp suffix)), ?_, ?_⟩
  · intro bits
    simp only [verdict, point, suffix, circuit_simps, eval_frontierTableCircuit,
      Fin.append_left, Fin.append_right, Function.comp_def]
    rw [frontierFixedPointEval_allBits hF _ _ cp hp, algBitDecodeField_encode]
    exact Bool.decide_congr Iff.rfl
  · simpa only [point, suffix, circuit_simps, Nat.zero_add, Nat.add_zero, N] using
      Nat.add_le_add hpsize (size_frontierTableCircuit_le _)

open scoped Classical in
/-- For a fixed random string `R`, there is a Boolean circuit on `f + N·f` bits (a point answer
followed by the coefficients of a degree-`r·d` three-variable polynomial) that decides the
predicate `V₂` of `rGapPCSModuloVerifier`, including its automatic acceptance when
`R.1.2 0 = 1`, on every input, with the stated size bound. -/
theorem exists_rGapPCSComponentTwoFrontierCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m b q f selectorBits : ℕ} [NeZero f]
    (I : RGapPCSInstance F r m b q) (ht : 0 < I.t) (hr : 1 ≤ r)
    (R : RGapPCSModuloRand F m selectorBits)
    (hF : Fintype.card F = 2 ^ f) :
    let N := (r * I.d + 1) ^ 3
    let T := N * f
    let S := I.s * (4 * N + 1)
    ∃ c : Cslib.Circuits.Circuit signature (f + T) 1,
      (∀ bits : Answer (f + T), c.eval interpretation bits 0 =
        decide ((rGapPCSModuloVerifier I ht hr selectorBits).V₂ R
          (algBitDecodeField F f (fun i => bits (Fin.castAdd T i)))
          ⟨decodeHSCoefficientBox (fun e : HSCoefficientBox 3 (r * I.d) =>
            algBitDecodeField F f
              ((answerFlatten N f).symm (fun i => bits (Fin.natAdd f i))
                (hsCoefficientBoxFinEquiv 3 (r * I.d) e))),
            (mem_degreeLEPolynomialFinset _).mpr (totalDegree_decodeHSCoefficientBox_le _)⟩)) ∧
      c.size ≤ (4 * N + 1) * ((f + 4) * 2 ^ (f + f)) +
        (S * ((f + 4) * 2 ^ (f + f)) + 5 * 2 ^ f) + 5 * 2 ^ (f + f + 1) := by
  dsimp only
  let N := (r * I.d + 1) ^ 3
  let T := N * f
  obtain ⟨cp, hp, hpsize⟩ :=
    exists_frontierFixedPointEvalCircuit hF.le (hsCoefficientBoxFinEquiv 3 (r * I.d)) R.1.2
  obtain ⟨cz, hz, hzsize⟩ :=
    exists_rGapPCSConstraintFrontierCircuit I (rGapPCSModuloIndex I ht selectorBits R) hF
  let verdict := frontierTableCircuit (m := 1) fun (bits : Answer (f + f + 1)) _ =>
    decide (R.1.2 0 = 1 ∨
      (algBitDecodeField F f (fun i => bits (Fin.castAdd 1 (Fin.natAdd f i))) =
        algBitDecodeField F f (fun i => bits (Fin.castAdd 1 (Fin.castAdd f i))) ∧
          bits (Fin.natAdd (f + f) 0) = true))
  let point := Cslib.Circuits.Circuit.wiring signature (Fin.castAdd T : Fin f → Fin (f + T))
  let suffix := Cslib.Circuits.Circuit.wiring signature (Fin.natAdd f : Fin T → Fin (f + T))
  refine ⟨verdict.comp ((point.append (cp.comp suffix)).append (cz.comp suffix)), ?_, ?_⟩
  · intro bits
    simp only [verdict, point, suffix, circuit_simps, eval_frontierTableCircuit,
      Fin.append_left, Fin.append_right, Function.comp_def]
    rw [frontierFixedPointEval_allBits hF _ _ cp hp, algBitDecodeField_encode, hz]
    simp only [decide_eq_true_eq]
    exact Bool.decide_congr Iff.rfl
  · have hvsize : verdict.size ≤ 5 * 2 ^ (f + f + 1) := size_frontierTableCircuit_le _
    have h := Nat.add_le_add (Nat.add_le_add hpsize hzsize) hvsize
    simpa only [point, suffix, circuit_simps, Nat.zero_add, Nat.add_zero, N] using h

end
end PCP.GoldreichSudan
