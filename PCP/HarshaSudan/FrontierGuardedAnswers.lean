import PCP.HarshaSudan.Lemma4Verifier
import PCP.HarshaSudan.FrontierAlgCircuit
import PCP.HarshaSudan.AroraSudan.CubeDecisionCertificate

namespace PCP.HarshaSudan

open Cslib.Circuits Cslib.Circuits.Boolean

/-- Canonicalize every coefficient slot in parallel.  Each copy reads only the common tag and
its own `f`-bit payload, so the size is linear in the coefficient count. -/
theorem exists_hsFrontierGuardedCoefficientArrayCircuit
    {K : Type*} [Field K] [Fintype K]
    {f r d gridSize : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (guard : Answer 2 → Bool) :
    ∃ c : Cslib.Circuits.Circuit signature
        (hsAnswerBitBudget f r d gridSize)
        (hsAnswerCoeffCount r d gridSize * f),
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = answerFlatten (hsAnswerCoeffCount r d gridSize) f
          (fun slot => algBitEncodeField hK
            (if guard (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 then
              fieldBits
                ((answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm
                  (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).2 slot)
            else 0))) ∧
      c.size ≤ hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f)) := by
  let localCircuit := frontierTableCircuit (hsGuardedCoefficientFunction hK fieldBits guard)
  let select := fun slot : Fin (hsAnswerCoeffCount r d gridSize) =>
    hsTagAndCoefficientWires f r d gridSize slot
  refine ⟨frontierSelectedBlocks localCircuit select, ?_, ?_⟩
  · intro bits
    rw [eval_frontierSelectedBlocks]
    apply congrArg (answerFlatten (hsAnswerCoeffCount r d gridSize) f)
    funext slot
    dsimp only [localCircuit]
    rw [eval_frontierTableCircuit, hsTagAndCoefficientWires_apply]
    simp only [hsTagAndCoefficient]
    rw [hsGuardedCoefficientFunction_apply]
  · rw [size_frontierSelectedBlocks]
    exact Nat.mul_le_mul_left _ (size_frontierTableCircuit_le _)

/-- A raw tagged answer is decoded coefficientwise and evaluated at one hardwired point. -/
theorem exists_hsFrontierGuardedFixedPointCircuit
    {K : Type*} [Field K] [Fintype K]
    {f r d gridSize n dd : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (guard : Answer 2 → Bool)
    (slot : HSCoefficientBox n dd → Fin (hsAnswerCoeffCount r d gridSize))
    (coords : Fin n → K) :
    ∃ c : Cslib.Circuits.Circuit signature
        (hsAnswerBitBudget f r d gridSize) f,
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = algBitEncodeField hK
          (MvPolynomial.eval coords
            (decodeHSCoefficientBox fun e =>
              if guard
                  (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).1 then
                fieldBits
                  ((answerFlatten (hsAnswerCoeffCount r d gridSize) f).symm
                    (splitTape 2 (hsAnswerCoeffCount r d gridSize * f) bits).2 (slot e))
              else 0))) ∧
      c.size ≤ hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f)) +
        (4 * (dd + 1) ^ n + 1) * ((f + 4) * 2 ^ (f + f)) := by
  let count := hsAnswerCoeffCount r d gridSize
  obtain ⟨decodeCircuit, hdecode, hdecodeSize⟩ :=
    exists_hsFrontierGuardedCoefficientArrayCircuit hK fieldBits guard
  obtain ⟨evalCircuit, heval, hevalSize⟩ :=
    exists_frontierFixedPointEvalCircuit hK slot coords
  let result := evalCircuit.comp decodeCircuit
  refine ⟨result, ?_, ?_⟩
  · intro bits
    rw [Circuit.eval_comp, hdecode bits]
    rw [heval (fun i =>
      if guard (splitTape 2 (count * f) bits).1 then
        fieldBits
          ((answerFlatten count f).symm (splitTape 2 (count * f) bits).2 i)
      else 0)]
  · rw [Circuit.size_comp]
    exact Nat.add_le_add hdecodeSize hevalSize

/-- Evaluate the polynomial encoded by a raw plane answer at fixed coordinates. -/
theorem exists_hsFrontierPlaneValueCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (coords : Fin 2 → K) :
    ∃ c : Cslib.Circuits.Circuit signature (hsAnswerBitBudget f r d gridSize) f,
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = algBitEncodeField hK
          (MvPolynomial.eval coords
            (decodeHSPlanePolynomialRaw K fieldBits r d gridSize bits))) ∧
      c.size ≤ hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f)) +
        (4 * (d + 1) ^ 2 + 1) * ((f + 4) * 2 ^ (f + f)) := by
  obtain ⟨c, heval, hsize⟩ :=
    exists_hsFrontierGuardedFixedPointCircuit hK fieldBits hsPlaneAnswerGuard
      (hsPlaneCoefficientSlot r d gridSize) coords
  refine ⟨c, ?_, hsize⟩
  intro bits
  rw [heval bits]
  congr 2
  rw [decodeHSPlanePolynomialRaw_eq]
  simp [hsPlaneCoefficientSlot]

/-- Evaluate the polynomial encoded by a raw variety answer at fixed coordinates. -/
theorem exists_hsFrontierVarietyValueCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (coords : Fin r → K) :
    ∃ c : Cslib.Circuits.Circuit signature (hsAnswerBitBudget f r d gridSize) f,
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = algBitEncodeField hK
          (MvPolynomial.eval coords
            (decodeHSVarietyPolynomialRaw K fieldBits r d gridSize bits))) ∧
      c.size ≤ hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f)) +
        (4 * (r * gridSize * d + 1) ^ r + 1) * ((f + 4) * 2 ^ (f + f)) := by
  obtain ⟨c, heval, hsize⟩ :=
    exists_hsFrontierGuardedFixedPointCircuit hK fieldBits hsVarietyAnswerGuard
      (hsVarietyCoefficientSlot r d gridSize) coords
  refine ⟨c, ?_, hsize⟩
  intro bits
  rw [heval bits]
  congr 2
  rw [decodeHSVarietyPolynomialRaw_eq]
  simp [hsVarietyCoefficientSlot]

/-- Return the canonical encoding of the point prover's answer. -/
theorem exists_hsFrontierPointValueCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f r d gridSize : ℕ} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K) :
    ∃ c : Cslib.Circuits.Circuit signature (hsAnswerBitBudget f r d gridSize) f,
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = algBitEncodeField hK
          (decodeHSPointValueRaw K fieldBits r d gridSize bits)) ∧
      c.size ≤ (f + 4) * 2 ^ (2 + f) := by
  let table := frontierTableCircuit (hsGuardedCoefficientFunction hK fieldBits hsFieldAnswerGuard)
  let wires := hsTagAndCoefficientWires f r d gridSize (hsFieldAnswerSlot r d gridSize)
  refine ⟨table.comp (Cslib.Circuits.Circuit.wiring signature wires), ?_, ?_⟩
  · intro bits
    simp only [table, wires, circuit_simps, eval_frontierTableCircuit, Function.comp_def]
    rw [hsTagAndCoefficientWires_apply]
    simp only [hsTagAndCoefficient]
    rw [hsGuardedCoefficientFunction_apply, decodeHSPointValueRaw_eq]
  · simpa only [table, circuit_simps, Nat.zero_add] using
      size_frontierTableCircuit_le (hsGuardedCoefficientFunction hK fieldBits hsFieldAnswerGuard)

/-- Evaluate the selected constraint on the decoded variety polynomial at the interpolation nodes. -/
theorem exists_hsFrontierVarietyConstraintCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f k r d gridSize : ℕ} {S : Finset K} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (A : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S)) :
    ∃ c : Cslib.Circuits.Circuit signature (hsAnswerBitBudget f r d gridSize) f,
      (∀ bits : Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation bits = algBitEncodeField hK
          (A.eval (fun i => MvPolynomial.eval (node E i)
            (decodeHSVarietyPolynomialRaw K fieldBits r d gridSize bits)))) ∧
      c.size ≤ hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f)) +
        A.size * (4 * (r * gridSize * d + 1) ^ r + 1) * ((f + 4) * 2 ^ (f + f)) := by
  obtain ⟨decodeCircuit, hdecode, hdecodeSize⟩ :=
    exists_hsFrontierGuardedCoefficientArrayCircuit hK fieldBits hsVarietyAnswerGuard
  let constraint := hsVarietyConstraintAlgCircuit (d := d) (gridSize := gridSize) A E
  refine ⟨(frontierAlgCircuit hK constraint).comp decodeCircuit, ?_, ?_⟩
  · intro bits
    rw [Circuit.eval_comp, hdecode bits, eval_frontierAlgCircuit]
    rw [show constraint = hsVarietyConstraintAlgCircuit (d := d) (gridSize := gridSize) A E
      from rfl, hsVarietyConstraintAlgCircuit_eval]
    congr 3
    rw [decodeHSVarietyPolynomialRaw_eq]
    simp [hsVarietyCoefficientSlot]
  · rw [Circuit.size_comp]
    exact Nat.add_le_add hdecodeSize ((size_frontierAlgCircuit_le hK constraint).trans
      (Nat.mul_le_mul_right _ (hsVarietyConstraintAlgCircuit_size_le A E)))

/-- Gate bound for the off-grid check, including its final four-field verdict. -/
def hsFrontierOffGridCircuitBound (f r d gridSize constraintSize : ℕ) : ℕ :=
  (f + 4) * 2 ^ (2 + f) +
    3 * (hsAnswerCoeffCount r d gridSize * ((f + 4) * 2 ^ (2 + f))) +
    ((4 * (d + 1) ^ 2 + 1) +
      (1 + constraintSize) * (4 * (r * gridSize * d + 1) ^ r + 1)) *
      ((f + 4) * 2 ^ (f + f)) +
    5 * 2 ^ (4 * f)

open scoped Classical in
/-- Combine the four decoded field values to decide the exact off-grid predicate. -/
theorem exists_hsFrontierExactOffGridAcceptCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f k r d gridSize : ℕ} {S : Finset K} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (Aconstraint : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S))
    (planeCoords : Fin 2 → K) (varietyCoords : Fin r → K) :
    ∃ c : Cslib.Circuits.Circuit signature (3 * hsAnswerBitBudget f r d gridSize) 1,
      (∀ answers : Fin 3 → Answer (hsAnswerBitBudget f r d gridSize),
        c.eval interpretation (answerFlatten 3 (hsAnswerBitBudget f r d gridSize) answers) 0 =
          decide (hsExactOffGridPredicate K fieldBits d gridSize Aconstraint E
            planeCoords varietyCoords answers)) ∧
      c.size ≤ hsFrontierOffGridCircuitBound f r d gridSize Aconstraint.size := by
  let A := hsAnswerBitBudget f r d gridSize
  obtain ⟨point, hpoint, hp⟩ :=
    exists_hsFrontierPointValueCircuit (r := r) (d := d) (gridSize := gridSize) hK fieldBits
  obtain ⟨plane, hplane, hl⟩ :=
    exists_hsFrontierPlaneValueCircuit (r := r) (d := d) (gridSize := gridSize)
      hK fieldBits planeCoords
  obtain ⟨variety, hvariety, hv⟩ :=
    exists_hsFrontierVarietyValueCircuit (d := d) (gridSize := gridSize)
      hK fieldBits varietyCoords
  obtain ⟨constraint, hconstraint, hc⟩ :=
    exists_hsFrontierVarietyConstraintCircuit (d := d) (gridSize := gridSize)
      hK fieldBits Aconstraint E
  let checks : Fin 4 → Cslib.Circuits.Circuit signature A f :=
    ![point, plane, variety, constraint]
  let prover : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  let select (j : Fin 4) := hsThreeAnswerBlockWires A (prover j)
  let bundle := ForMathlib.selectedBlockCircuits checks select
  let verdict := frontierTableCircuit (hsFourFieldVerdictFunction K f)
  refine ⟨verdict.comp bundle, ?_, ?_⟩
  · intro answers
    let values : Fin 4 → K := ![
      decodeHSPointValueRaw K fieldBits r d gridSize (answers 0),
      MvPolynomial.eval planeCoords (decodeHSPlanePolynomialRaw K fieldBits r d gridSize (answers 1)),
      MvPolynomial.eval varietyCoords (decodeHSVarietyPolynomialRaw K fieldBits r d gridSize (answers 2)),
      Aconstraint.eval (fun i => MvPolynomial.eval (node E i)
        (decodeHSVarietyPolynomialRaw K fieldBits r d gridSize (answers 2)))]
    have hcheck (j : Fin 4) : (checks j).eval interpretation (answers (prover j)) =
        algBitEncodeField hK (values j) := by
      fin_cases j
      · exact hpoint _
      · exact hplane _
      · exact hvariety _
      · exact hconstraint _
    have hvalues : bundle.eval interpretation
        (answerFlatten 3 A answers) =
          answerFlatten 4 f (fun j => algBitEncodeField hK (values j)) := by
      funext i
      obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp only [bundle, ForMathlib.eval_selectedBlockCircuits_apply, answerFlatten_apply]
      have hblock : answerFlatten 3 A answers ∘ select j = answers (prover j) :=
        hsThreeAnswerBlockWires_flatten A answers (prover j)
      rw [hblock, hcheck]
    rw [Circuit.eval_comp, hvalues, eval_frontierTableCircuit, hsFourFieldVerdictFunction_encode]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  · have hb := size_frontierTableCircuit_le (hsFourFieldVerdictFunction K f)
    simp only [bundle, circuit_simps, ForMathlib.size_selectedBlockCircuits, Fin.sum_univ_four]
    change point.size + plane.size + variety.size + constraint.size + verdict.size ≤ _
    dsimp only [verdict, hsFrontierOffGridCircuitBound]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at *
    omega

open scoped Classical in
/-- Read the exact prefixes of the three padded answers using zero-gate wiring. -/
theorem exists_hsFrontierPaddedOffGridAcceptCircuit
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {f k r d gridSize a : ℕ} {S : Finset K} [NeZero f]
    (hK : Fintype.card K ≤ 2 ^ f) (fieldBits : Answer f ≃ K)
    (Aconstraint : PCP.BGHSV05.AlgCircuit K k) (E : Fin k ↪ (Fin r → S))
    (planeCoords : Fin 2 → K) (varietyCoords : Fin r → K)
    (hbits : hsAnswerBitBudget f r d gridSize ≤ a) :
    ∃ c : Cslib.Circuits.Circuit signature (3 * a) 1,
      (∀ answers : Fin 3 → Answer a,
        c.eval interpretation (answerFlatten 3 a answers) 0 =
          decide (hsExactOffGridPredicate K fieldBits d gridSize Aconstraint E
            planeCoords varietyCoords (fun i => answerPrefix hbits (answers i)))) ∧
      c.size ≤ hsFrontierOffGridCircuitBound f r d gridSize Aconstraint.size := by
  obtain ⟨exactCircuit, heval, hsize⟩ :=
    exists_hsFrontierExactOffGridAcceptCircuit hK fieldBits Aconstraint E planeCoords varietyCoords
  let wires := hsThreeAnswerPrefixWires (hsAnswerBitBudget f r d gridSize) a hbits
  refine ⟨exactCircuit.comp (Circuit.wiring signature wires), ?_, ?_⟩
  · intro answers
    simp only [wires, circuit_simps, Function.comp_def, hsThreeAnswerPrefixWires_flatten]
    exact heval _
  · simpa only [circuit_simps, Nat.zero_add] using hsize

/-- The Frontier gate budget is controlled by the existing uniform polynomial estimate. -/
theorem hsFrontierOffGridCircuitBound_le_uniform
    {f r d gridSize s : ℕ} [NeZero f] :
    max (hsFrontierOffGridCircuitBound f r d gridSize s) 1 ≤
      5 * hsUniformFullAcceptCircuitBound f r d gridSize s := by
  have hf : 1 ≤ f := NeZero.pos f
  let D := (f + 4) * 2 ^ (2 + f)
  let B := (f + 4) * 2 ^ (f + f)
  let C := hsAnswerCoeffCount r d gridSize
  let cost := (f * 2 ^ (2 + f)) * (2 + f) + 2 * (f * 2 ^ (2 + f)) + 2 * f
  have hD : D ≤ cost := by
    have h := Nat.mul_le_mul_right ((2 + f) + 2) (Nat.mul_le_mul_right (2 ^ (2 + f)) hf)
    dsimp [D, cost]
    rw [Nat.mul_add] at h
    simp only [Nat.one_mul] at h
    nlinarith only [h, Nat.zero_le f]
  have hB : B ≤ 2 * algBitBinaryTableBound f := by
    have hcoef : f + 4 ≤ 2 * (f * (f + f) + 2 * f) := by nlinarith
    have h := Nat.mul_le_mul_right (2 ^ (f + f)) hcoef
    dsimp [B, algBitBinaryTableBound]
    nlinarith only [h, Nat.zero_le f]
  have hpoint : D ≤ 5 * hsPointValueCircuitBound f := by
    have h := Nat.mul_le_mul_right (2 ^ (2 + f)) (show f + 4 ≤ 5 * f by omega)
    dsimp [D, hsPointValueCircuitBound]
    nlinarith only [h, Nat.zero_le ((f * 2 ^ (2 + f)) * (2 + f))]
  have hfixed (n dd : ℕ) :
      C * D + (4 * (dd + 1) ^ n + 1) * B ≤
        5 * hsGuardedFixedPointEvalBitBound C f n dd := by
    let q := (dd + 1) ^ n
    have hq : 1 ≤ q := Nat.succ_le_of_lt (by dsimp [q]; positivity)
    have h1 := Nat.mul_le_mul_left C hD
    have h2 := Nat.mul_le_mul_left (4 * q + 1) hB
    have h3 := Nat.mul_le_mul_right (2 * algBitBinaryTableBound f)
      (show 4 * q + 1 ≤ 5 * q by omega)
    have h4 : 2 * algBitBinaryTableBound f ≤
        f + (f + algBitUnaryTableBound f) +
          2 * (algBitBinaryTableBound f + 2 * (C * f) + 3 * f) := by omega
    have h5 := Nat.mul_le_mul_left q h4
    dsimp only [hsGuardedFixedPointEvalBitBound, hsFixedPointEvalBitBound]
    change C * D + (4 * q + 1) * B ≤
      5 * (C * cost + (q * _ + (f + algBitUnaryTableBound f)))
    nlinarith only [h1, h2, h3, h5, Nat.zero_le (C * cost),
      Nat.zero_le (f + algBitUnaryTableBound f)]
  let q := 4 * (r * gridSize * d + 1) ^ r + 1
  have hc : C * D + s * q * B ≤ 5 * hsUniformVarietyConstraintBitBound f r d gridSize s := by
    have h1 := Nat.mul_le_mul_left C hD
    have h2 := Nat.mul_le_mul_left (s * q) hB
    have h3 := Nat.mul_le_mul_left (2 * (s * q))
      (show algBitBinaryTableBound f ≤ algCircuitBitCost f (C + s * q) by
        unfold algCircuitBitCost
        omega)
    change C * D + s * q * B ≤ 5 * (C * cost + 2 * (s * q) * _)
    nlinarith only [h1, h2, h3, Nat.zero_le (C * cost),
      Nat.zero_le (2 * (s * q) * algCircuitBitCost f (C + s * q))]
  have hv : 5 * 2 ^ (4 * f) ≤
      5 * ((2 ^ (4 * f)) * (4 * f) + 2 * (2 ^ (4 * f)) + 2) := by
    have h := Nat.le_mul_of_pos_right (2 ^ (4 * f)) (show 0 < 4 * f by omega)
    omega
  have hsum := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpoint (hfixed 2 d))
      (hfixed r (r * gridSize * d))) hc) hv
  unfold hsUniformFullAcceptCircuitBound
  apply max_le
  · refine le_trans ?_ (Nat.mul_le_mul_left 5 (le_max_left _ _))
    unfold hsFrontierOffGridCircuitBound
    change D + 3 * (C * D) + ((4 * (d + 1) ^ 2 + 1) + (1 + s) * q) * B +
      5 * 2 ^ (4 * f) ≤ _
    simp only [C, q, Nat.add_mul, Nat.one_mul, Nat.mul_add] at hsum ⊢
    omega
  · exact (show 1 ≤ 5 * 1 by decide).trans (Nat.mul_le_mul_left 5 (le_max_right _ _))

open Probability

open scoped Classical in
/-- Build the Frontier verdict at a fixed full-field sample, including the on-grid case. -/
theorem exists_hsFrontierFullAcceptCircuit
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k s t r : ℕ}
    (fBits : ℕ) [NeZero fBits] (I : GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (d a : ℕ) (hfield : Fintype.card F = 2 ^ fBits) (fieldBits : Answer fBits ≃ F)
    (hbits : hsAnswerBitBudget fBits r d S.card ≤ a) (omega : FullMIPRand F m r) :
    ∃ c : Cslib.Circuits.Circuit signature (3 * a) 1,
      (∀ answers : Fin 3 → Answer a,
        c.eval interpretation (answerFlatten 3 a answers) 0 =
          decide (hsFullAccepts I S E jSel
            (hsProversOfAnswers fieldBits S d a hbits answers) omega)) ∧
      c.size ≤ max (hsFrontierOffGridCircuitBound fBits r d S.card s) 1 := by
  by_cases hoff : omega.OffGrid S
  · let sample := fullMIPRandOffGridEquiv S ⟨omega, hoff⟩
    let j := jSel.index sample.1.1.2.1
    obtain ⟨c, heval, hsize⟩ := exists_hsFrontierPaddedOffGridAcceptCircuit
      hfield.le fieldBits (I.A j) E sample.1.2 (sample.2 : Fin r → F) hbits
    refine ⟨c, ?_, hsize.trans (?_ : _ ≤ _)⟩
    · intro answers
      rw [heval]
      apply decide_eq_decide.mpr
      rw [hsExactOffGridPredicate_iff_mipAccepts]
      simp [hsFullAccepts, fullMIPAccepts, hoff, sample]
    · refine le_trans ?_ (le_max_left _ _)
      unfold hsFrontierOffGridCircuitBound
      gcongr
      exact I.A_size_le j
  · refine ⟨(Formula.const true : Formula signature (3 * a)).toCircuit, ?_, ?_⟩
    · intro answers
      simp [circuit_simps, hsFullAccepts, fullMIPAccepts, hoff]
    · simp [circuit_simps]

/-- At each statement and random tape, the Boolean verifier has a bounded Frontier circuit. -/
theorem hsBooleanVerifier_frontierDecision
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k s t r : ℕ}
    {Stmt : Type*} (fBits : ℕ) [NeZero fBits]
    (hfield : Fintype.card F = 2 ^ fBits) (fieldBits : Answer fBits ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (d a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (phi : Stmt) (R : Answer (fBits * (3 * m + 2 + r))) :
    ∃ c : Cslib.Circuits.Circuit signature (3 * a) 1,
      c.size ≤ max (hsFrontierOffGridCircuitBound fBits r d S.card s) 1 ∧
      ∀ x, c.eval interpretation x 0 =
        (hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).decisionFunction phi R x := by
  let sample := fullMIPRandTapeEquiv fBits m r fieldBits R
  obtain ⟨c, heval, hsize⟩ := exists_hsFrontierFullAcceptCircuit
    fBits (inst phi) S E jSel d a hfield fieldBits hbits sample
  refine ⟨c, hsize, ?_⟩
  intro x
  let answers := (answerFlatten 3 a).symm x
  have hx : answerFlatten 3 a answers = x := Equiv.apply_symm_apply _ x
  rw [← hx, MIPVerifier.decisionFunction_apply]
  simpa only [hsBooleanVerifier, sample] using heval answers

/-- Produce the bounded 3CNF certificate for the Boolean verifier's decision function. -/
theorem hsBooleanVerifier_cubeDecision
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m k s t r : ℕ}
    {Stmt : Type*} (fBits : ℕ) [NeZero fBits]
    (hfield : Fintype.card F = 2 ^ fBits) (fieldBits : Answer fBits ≃ F)
    (inst : Stmt → GapPCSInstance F m k s t) (S : Finset F)
    (E : Fin k ↪ (Fin r → S)) (jSel : UniformConstraintSelector F m t)
    (d a : ℕ) (hbits : hsAnswerBitBudget fBits r d S.card ≤ a)
    (phi : Stmt) (R : Answer (fBits * (3 * m + 2 + r))) :
    AroraSudan.CubeDecisionCertificate
      ((hsBooleanVerifier fBits fieldBits inst S E jSel d a hbits).decisionFunction phi R)
      (max (hsFrontierOffGridCircuitBound fBits r d S.card s) 1) := by
  have ha : 0 < a := (by simp [hsAnswerBitBudget] :
    0 < hsAnswerBitBudget fBits r d S.card).trans_le hbits
  let : NeZero (3 * a) := ⟨by omega⟩
  obtain ⟨c, hsize, heval⟩ :=
    hsBooleanVerifier_frontierDecision fBits hfield fieldBits inst S E jSel d a hbits phi R
  exact AroraSudan.cubeDecisionCertificate_of_frontier c hsize heval

end PCP.HarshaSudan
