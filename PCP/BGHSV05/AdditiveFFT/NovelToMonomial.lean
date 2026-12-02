import PCP.BGHSV05.AdditiveFFT.MonomialToNovel

/-!
# Fast novel-to-monomial-basis conversion circuit

This is the inverse of `monomialToNovelSharedCircuit` (`PCP.BGHSV05.AdditiveFFT.MonomialToNovel`):
given the `2^i` novel-basis coefficients of a polynomial (relative to the subspace polynomials of
`v`), it computes its `2^i` monomial coefficients, with a circuit of quasi-linear size.

The recursion runs in the opposite order. `monomialToNovelSharedCircuit` first divides the
level-`(i+1)` input by the sparse subspace polynomial `S_i`, obtaining a remainder and a quotient of
degree `< 2^i`, and then recurses on each. Here one first converts the low and high halves of the
novel-basis input recursively, and then recombines them: the level-`(i+1)` polynomial is
`low + S_i · high` (`novelToMonomialCoefficients`). The multiplication by the sparse `S_i` is a
sequence of field updates `x ← x + c · y` (`FieldAddConstMulStep`) built from the same data as the
sparse division (`sparseDivisionEliminationData`, `sharedSourceFieldUpdateSteps`), and it is
compiled by `fieldAddConstMulProgramSharedCircuit`.

## Main results

* `monomialPolynomialPrefix_novelToMonomialCoefficients`: `novelToMonomialCoefficients` gives the
  monomial coefficients of the polynomial with the given novel-basis coefficients.
* `novelToMonomialSharedCircuit_eval`: in characteristic two, the circuit computes the encoded
  monomial coefficients.
* `novelToMonomialSharedCircuit_size_le`: at level `i` it has at most
  `2^i · (i + 1)² · b · 2b` gates, the same bound as `monomialToNovelSharedCircuit_size_le`.
-/

namespace PCP.BGHSV05
section

noncomputable section

open Codes.Spielman
open Codes.Spielman.SharedBinaryEncoderCircuit

/-! ## The conversion map on coefficients -/

/-- Recursively convert novel-basis coefficients back to monomial coefficients: the inverse of
`monomialToNovelCoefficients`. -/
noncomputable def novelToMonomialCoefficients
    {F : Type} [Field F] (v : ℕ → F) : (i : ℕ) → (ℕ → F) → ℕ → F
  | 0, coeff => coeff
  | i + 1, coeff => fun k =>
      (monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff) +
        additiveSubspacePolynomial v i *
          monomialPolynomialPrefix i
            (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i)))).coeff k

theorem novelToMonomialCoefficients_poly_natDegree_lt
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff) +
        additiveSubspacePolynomial v i *
          monomialPolynomialPrefix i
            (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i)))).natDegree <
      2 ^ (i + 1) := by
  have hlow := monomialPolynomialPrefix_natDegree_lt i (novelToMonomialCoefficients v i coeff)
  have hhigh := monomialPolynomialPrefix_natDegree_lt i
    (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i)))
  have hS := (additiveSubspacePolynomial_isMonicOfDegree v i).natDegree_eq
  have hmulle := Polynomial.natDegree_mul_le (p := additiveSubspacePolynomial v i)
    (q := monomialPolynomialPrefix i
      (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i))))
  have haddle := Polynomial.natDegree_add_le
    (monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff))
    (additiveSubspacePolynomial v i *
        monomialPolynomialPrefix i
          (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i))))
  rw [hS] at hmulle
  rw [pow_succ]
  omega

/-- `novelToMonomialCoefficients` inverts the novel-basis expansion: the polynomial with monomial
coefficients `novelToMonomialCoefficients v i coeff` (below `2^i`) is the polynomial with
novel-basis coefficients `coeff`. -/
theorem monomialPolynomialPrefix_novelToMonomialCoefficients
    {F : Type} [Field F] (v : ℕ → F) :
    ∀ (i : ℕ) (coeff : ℕ → F),
      monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff) =
        novelPolynomialPrefix v i coeff := by
  intro i
  induction i with
  | zero =>
      intro coeff
      simp [novelToMonomialCoefficients, monomialPolynomialPrefix, novelPolynomialPrefix,
        additiveNovelPolynomial]
  | succ i ih =>
      intro coeff
      have hshow :
          monomialPolynomialPrefix (i + 1) (novelToMonomialCoefficients v (i + 1) coeff) =
            monomialPolynomialPrefix (i + 1)
              (fun k => (monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff) +
                additiveSubspacePolynomial v i *
                  monomialPolynomialPrefix i
                    (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i)))).coeff k) :=
        rfl
      rw [hshow, monomialPolynomialPrefix_coeffs_eq (i + 1) _
        (novelToMonomialCoefficients_poly_natDegree_lt v i coeff),
        novelPolynomialPrefix_succ, ih, ih]

/-! ## The multiplication program

The program reuses the index layout of `MonomialToNovel` (`sparseDivisionEliminationData`,
`sharedSourceFieldUpdateSteps`, `sparseDivisionWorkIndex`, `sparseDivisionQuotientIndex`): a
register of `3 · 2^i` field elements whose low `2 · 2^i` slots hold the work (monomial)
coefficients and whose high `2^i` slots hold the converted high half. The round for a fixed `r`
adds `state(quotIdx r) · Sᵢ.coeff(2^e)` to work position `r + 2^e` for every `e ≤ i`. Unlike the
sparse division, a round has no initial copy step: the source value is given, not solved for. -/

/-- One scatter round for source position `r`. -/
noncomputable def novelToMonomialRound
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    List (FieldAddConstMulStep F (3 * 2 ^ i)) :=
  sharedSourceFieldUpdateSteps (sparseDivisionQuotientIndex i r) (sparseDivisionEliminationData v i r)

/-- The full scatter sweep, over every high-half source position. -/
noncomputable def novelToMonomialProgram {F : Type} [Field F] (v : ℕ → F) (i : ℕ) :
    List (FieldAddConstMulStep F (3 * 2 ^ i)) :=
  (List.ofFn (fun r : Fin (2 ^ i) => r)).flatMap (novelToMonomialRound v i)

theorem novelToMonomialRound_length
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) :
    (novelToMonomialRound v i r).length = i + 1 := by
  simp [novelToMonomialRound, sharedSourceFieldUpdateSteps_length, sparseDivisionEliminationData]

theorem novelToMonomialProgram_length {F : Type} [Field F] (v : ℕ → F) (i : ℕ) :
    (novelToMonomialProgram v i).length = 2 ^ i * (i + 1) := by
  rw [novelToMonomialProgram, List.length_flatMap]
  simp only [novelToMonomialRound_length]
  rw [List.map_const', List.sum_replicate, List.length_ofFn, smul_eq_mul, Nat.mul_comm]

/-- An elimination target `r + 2^e` never coincides with a source position of any round: all
elimination targets lie below `2 · 2^i` and all source positions at or above it. -/
theorem sparseDivisionEliminationIndex_ne_sparseDivisionQuotientIndex
    (i : ℕ) (r r' : Fin (2 ^ i)) (e : Fin (i + 1)) :
    sparseDivisionEliminationIndex i r e ≠ sparseDivisionQuotientIndex i r' := by
  intro h
  have hval := congrArg Fin.val h
  simp only [sparseDivisionEliminationIndex, sparseDivisionQuotientIndex] at hval
  have he : (e : ℕ) ≤ i := by omega
  have hpow : 2 ^ (e : ℕ) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) he
  have hr : (r : ℕ) < 2 ^ i := r.isLt
  omega

/-- A round leaves every source position unchanged. -/
theorem novelToMonomialRound_preserves_quotient
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r r' : Fin (2 ^ i)) (state : Fin (3 * 2 ^ i) → F) :
    runFieldAddConstMulProgram (novelToMonomialRound v i r) state
        (sparseDivisionQuotientIndex i r') = state (sparseDivisionQuotientIndex i r') := by
  rw [novelToMonomialRound, run_sharedSourceFieldUpdateSteps_apply _ _
    (sparseDivisionEliminationData_target_ne_quotient v i r) state]
  have hzero :
      ((sparseDivisionEliminationData v i r).map fun step =>
          if sparseDivisionQuotientIndex i r' = step.2 then
            step.1 * state (sparseDivisionQuotientIndex i r)
          else 0) =
        (sparseDivisionEliminationData v i r).map (fun _ => (0 : F)) := by
    apply List.map_congr_left
    intro step hstep
    rw [sparseDivisionEliminationData, List.mem_ofFn] at hstep
    obtain ⟨e, rfl⟩ := hstep
    rw [ite_eq_right]
    exact fun h => sparseDivisionEliminationIndex_ne_sparseDivisionQuotientIndex i r r' e h.symm
  rw [hzero]
  simp

/-- One round adds the corresponding weighted elimination polynomial to the work polynomial (the
computation of `sparseDivisionWorkPolynomial_run_round` without its copy step). -/
theorem sparseDivisionWorkPolynomial_run_novelToMonomialRound
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (r : Fin (2 ^ i)) (state : Fin (3 * 2 ^ i) → F) :
    sparseDivisionWorkPolynomial i (runFieldAddConstMulProgram (novelToMonomialRound v i r) state) =
      sparseDivisionWorkPolynomial i state +
        sparseDivisionEliminationPolynomial v i (r : ℕ) (state (sparseDivisionQuotientIndex i r)) := by
  ext k
  rw [Polynomial.coeff_add, sparseDivisionWorkPolynomial_coeff, sparseDivisionWorkPolynomial_coeff]
  by_cases hk : k < 2 ^ (i + 1)
  · simp only [hk, dite_eq_left]
    rw [novelToMonomialRound, run_sharedSourceFieldUpdateSteps_apply _ _
        (sparseDivisionEliminationData_target_ne_quotient v i r) state,
      sparseDivisionEliminationData_sum, sparseDivisionEliminationPolynomial_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    have heq :
        sparseDivisionWorkIndex i ⟨k, hk⟩ = sparseDivisionEliminationIndex i r e ↔
          k = (r : ℕ) + 2 ^ (e : ℕ) := by
      constructor
      · intro h; exact congrArg Fin.val h
      · intro h; apply Fin.ext; exact h
    simp only [heq]
  · simp [hk]
    rw [sparseDivisionEliminationPolynomial_coeff]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have heBound : (e : ℕ) ≤ i := by omega
    have hePow : 2 ^ (e : ℕ) ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by omega) heBound
    have hr : (r : ℕ) < 2 ^ i := r.isLt
    have htotal : (r : ℕ) + 2 ^ (e : ℕ) < 2 ^ (i + 1) := by
      rw [pow_succ]
      omega
    have hne : k ≠ (r : ℕ) + 2 ^ (e : ℕ) := by
      intro h
      apply hk
      rw [h]
      exact htotal
    simp [hne]

/-- Running any list of rounds adds the sum of their elimination polynomials, each evaluated at the
original source values. -/
theorem sparseDivisionWorkPolynomial_run_novelToMonomialRounds
    {F : Type} [Field F] (v : ℕ → F) (i : ℕ) (rounds : List (Fin (2 ^ i)))
    (state : Fin (3 * 2 ^ i) → F) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (rounds.flatMap (novelToMonomialRound v i)) state) =
      sparseDivisionWorkPolynomial i state +
        (rounds.map (fun r : Fin (2 ^ i) =>
          sparseDivisionEliminationPolynomial v i (r : ℕ)
            (state (sparseDivisionQuotientIndex i r)))).sum := by
  induction rounds generalizing state with
  | nil => simp [runFieldAddConstMulProgram]
  | cons r rounds ih =>
      rw [List.flatMap_cons, runFieldAddConstMulProgram_append,
        ih (runFieldAddConstMulProgram (novelToMonomialRound v i r) state)]
      have hpreserve :
          (rounds.map (fun r' : Fin (2 ^ i) =>
              sparseDivisionEliminationPolynomial v i (r' : ℕ)
                ((runFieldAddConstMulProgram (novelToMonomialRound v i r) state)
                  (sparseDivisionQuotientIndex i r')))) =
            rounds.map (fun r' : Fin (2 ^ i) =>
              sparseDivisionEliminationPolynomial v i (r' : ℕ)
                (state (sparseDivisionQuotientIndex i r'))) := by
        apply List.map_congr_left
        intro r' _
        rw [novelToMonomialRound_preserves_quotient v i r r' state]
      rw [hpreserve, sparseDivisionWorkPolynomial_run_novelToMonomialRound v i r state]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- The full scatter sweep adds exactly `Sᵢ * quotientPolynomial` to the work polynomial. -/
theorem sparseDivisionWorkPolynomial_run_novelToMonomialProgram
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) (state : Fin (3 * 2 ^ i) → F) :
    sparseDivisionWorkPolynomial i (runFieldAddConstMulProgram (novelToMonomialProgram v i) state) =
      sparseDivisionWorkPolynomial i state +
        additiveSubspacePolynomial v i * sparseDivisionQuotientPolynomial i state := by
  rw [novelToMonomialProgram, sparseDivisionWorkPolynomial_run_novelToMonomialRounds,
    List.map_ofFn, List.sum_ofFn]
  congr 1
  have hterm : ∀ r : Fin (2 ^ i),
      sparseDivisionEliminationPolynomial v i (r : ℕ) (state (sparseDivisionQuotientIndex i r)) =
        additiveSubspacePolynomial v i *
          (Polynomial.C (state (sparseDivisionQuotientIndex i r)) * Polynomial.X ^ (r : ℕ)) := by
    intro r
    rw [sparseDivisionEliminationPolynomial_eq]
    ring
  simp only [Function.comp]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [sparseDivisionQuotientPolynomial, monomialPolynomialPrefix]
  rw [show (∑ r : Fin (2 ^ i),
        Polynomial.C (state (sparseDivisionQuotientIndex i r)) * Polynomial.X ^ (r : ℕ)) =
      ∑ r : Fin (2 ^ i),
        Polynomial.C (sparseDivisionQuotientCoeff i state (r : ℕ)) * Polynomial.X ^ (r : ℕ) from
    Finset.sum_congr rfl (fun r _ => by rw [sparseDivisionQuotientCoeff, dite_eq_left r.isLt])]
  exact Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C (sparseDivisionQuotientCoeff i state k) * Polynomial.X ^ k) (2 ^ i)

/-! ## One recursive combine step

The converted low half `remLow` is placed in the work register, padded by zeros above `2^i`, and
the converted high half `remHigh` in the source register; the program then adds `Sᵢ · remHigh` to
`remLow`, producing the level-`(i+1)` monomial coefficients. -/

/-- Place `remLow` at the low work half, zero at the high work half, and `remHigh` at the source
register. -/
noncomputable def novelToMonomialCombineInitialState
    {F : Type} [Field F] (i : ℕ) (remLow remHigh : ℕ → F) : Fin (3 * 2 ^ i) → F :=
  fun x =>
    if _h : (x : ℕ) < 2 ^ i then remLow (x : ℕ)
    else if _h2 : (x : ℕ) < 2 * 2 ^ i then 0
    else remHigh ((x : ℕ) - 2 * 2 ^ i)

theorem novelToMonomialCombineInitialState_work
    {F : Type} [Field F] (i : ℕ) (remLow remHigh : ℕ → F) (k : Fin (2 ^ (i + 1))) :
    novelToMonomialCombineInitialState i remLow remHigh (sparseDivisionWorkIndex i k) =
      (if _h : (k : ℕ) < 2 ^ i then remLow (k : ℕ) else 0) := by
  have hklt : (k : ℕ) < 2 ^ (i + 1) := k.isLt
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  unfold novelToMonomialCombineInitialState sparseDivisionWorkIndex
  dsimp only
  by_cases hk : (k : ℕ) < 2 ^ i
  · simp [hk]
  · simp [hk, show (k : ℕ) < 2 * 2 ^ i by omega]

theorem novelToMonomialCombineInitialState_quotient
    {F : Type} [Field F] (i : ℕ) (remLow remHigh : ℕ → F) (r : Fin (2 ^ i)) :
    novelToMonomialCombineInitialState i remLow remHigh (sparseDivisionQuotientIndex i r) =
      remHigh (r : ℕ) := by
  have hr : (r : ℕ) < 2 ^ i := r.isLt
  have hval : (sparseDivisionQuotientIndex i r : ℕ) = 2 * 2 ^ i + (r : ℕ) := rfl
  unfold novelToMonomialCombineInitialState
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1
  omega

theorem sparseDivisionWorkPolynomial_novelToMonomialCombineInitialState
    {F : Type} [Field F] (i : ℕ) (remLow remHigh : ℕ → F) :
    sparseDivisionWorkPolynomial i (novelToMonomialCombineInitialState i remLow remHigh) =
      monomialPolynomialPrefix i remLow := by
  ext k
  rw [sparseDivisionWorkPolynomial_coeff, monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ (i + 1)
  · rw [dite_eq_left hk, novelToMonomialCombineInitialState_work]
    by_cases hk2 : k < 2 ^ i <;> simp [hk2]
  · have hpow : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ i)
    have hk2 : ¬ k < 2 ^ i := fun h => hk (by omega)
    simp [hk, hk2]

theorem sparseDivisionQuotientPolynomial_novelToMonomialCombineInitialState
    {F : Type} [Field F] (i : ℕ) (remLow remHigh : ℕ → F) :
    sparseDivisionQuotientPolynomial i (novelToMonomialCombineInitialState i remLow remHigh) =
      monomialPolynomialPrefix i remHigh := by
  ext k
  rw [sparseDivisionQuotientPolynomial_coeff, monomialPolynomialPrefix_coeff]
  by_cases hk : k < 2 ^ i
  · rw [dite_eq_left hk, novelToMonomialCombineInitialState_quotient]
    simp [hk]
  · simp [hk]

/-- Running the program on the combine initial state, with `remLow` and `remHigh` the level-`i`
conversions of the two halves of `coeff`, gives the work polynomial with the level-`(i+1)` monomial
coefficients `novelToMonomialCoefficients v (i + 1) coeff`. -/
theorem sparseDivisionWorkPolynomial_run_novelToMonomialProgram_combine
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    sparseDivisionWorkPolynomial i
        (runFieldAddConstMulProgram (novelToMonomialProgram v i)
          (novelToMonomialCombineInitialState i
            (novelToMonomialCoefficients v i coeff)
            (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i))))) =
      monomialPolynomialPrefix i (novelToMonomialCoefficients v i coeff) +
        additiveSubspacePolynomial v i *
          monomialPolynomialPrefix i
            (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i))) := by
  rw [sparseDivisionWorkPolynomial_run_novelToMonomialProgram,
    sparseDivisionWorkPolynomial_novelToMonomialCombineInitialState,
    sparseDivisionQuotientPolynomial_novelToMonomialCombineInitialState]

/-- Reading off one work-register coordinate after the scatter sweep gives exactly the
corresponding level-`(i+1)` `novelToMonomialCoefficients` value. -/
theorem runFieldAddConstMulProgram_novelToMonomialProgram_combine_eq
    {F : Type} [Field F] [CharP F 2] (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) (k : Fin (2 ^ (i + 1))) :
    runFieldAddConstMulProgram (novelToMonomialProgram v i)
        (novelToMonomialCombineInitialState i
          (novelToMonomialCoefficients v i coeff)
          (novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i))))
        (sparseDivisionWorkIndex i k) =
      novelToMonomialCoefficients v (i + 1) coeff k := by
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff (k : ℕ))
    (sparseDivisionWorkPolynomial_run_novelToMonomialProgram_combine v i coeff)
  rw [sparseDivisionWorkPolynomial_coeff, dite_eq_left k.isLt] at hcoeff
  rw [hcoeff]
  rfl

/-! ## The combine circuit

The circuit places two converted `2^i`-coefficient blocks into the `3 · 2^i`-slot register (low
work half from the first block, high work half zero, source register from the second block), runs
`fieldAddConstMulProgramSharedCircuit` on `novelToMonomialProgram`, and reads the `2^(i+1)` work
slots back as the result. -/

/-- Route the concatenated two-block input into the scatter register: low work half copies the
first block, high work half is a constant `false`, and the source register copies the second
block. -/
def novelToMonomialCombineInitialBitIndex (b i : ℕ) :
    Fin ((3 * 2 ^ i) * b) → Fin (1 + ((2 ^ i * b) + (2 ^ i * b))) :=
  fun z =>
    let xj := finProdFinEquiv.symm z
    if h : (xj.1 : ℕ) < 2 ^ i then
      Fin.natAdd 1 (Fin.castAdd (2 ^ i * b) (finProdFinEquiv (⟨xj.1, h⟩, xj.2)))
    else if _h2 : (xj.1 : ℕ) < 2 * 2 ^ i then
      Fin.castAdd ((2 ^ i * b) + (2 ^ i * b)) (0 : Fin 1)
    else
      Fin.natAdd 1 (Fin.natAdd (2 ^ i * b)
        (finProdFinEquiv (⟨(xj.1 : ℕ) - 2 * 2 ^ i, by
            have hlt := xj.1.isLt
            omega⟩, xj.2)))

/-- Zero-cost circuit embedding the two-block input into the combine register. -/
noncomputable def novelToMonomialCombineInitialSharedCircuit (b i : ℕ) :
    SharedBinaryEncoderCircuit ((2 ^ i * b) + (2 ^ i * b)) ((3 * 2 ^ i) * b) :=
  compose (parallel (constFalseSharedCircuit ((2 ^ i * b) + (2 ^ i * b))) (wireCircuit id))
    (wireCircuit (novelToMonomialCombineInitialBitIndex b i))

theorem novelToMonomialCombineInitialSharedCircuit_eval
    {F : Type} [Field F] {b : ℕ} (enc : F → Fin b → Bool)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (i : ℕ) (remLow remHigh : ℕ → F) :
    (novelToMonomialCombineInitialSharedCircuit b i).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => remLow k))
          (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => remHigh k))) =
      additiveEncodedFieldBlock enc (novelToMonomialCombineInitialState i remLow remHigh) := by
  rw [novelToMonomialCombineInitialSharedCircuit, compose_evalOutputs, parallel_evalOutputs,
    constFalseSharedCircuit_eval, wireCircuit_evalOutputs, wireCircuit_evalOutputs]
  simp only [id_eq]
  funext z
  obtain ⟨xj, rfl⟩ := finProdFinEquiv.surjective z
  unfold novelToMonomialCombineInitialBitIndex
  simp only [Equiv.symm_apply_apply]
  by_cases h : (xj.1 : ℕ) < 2 ^ i
  · rw [dite_eq_left h, Fin.append_right, Fin.append_left]
    unfold additiveEncodedFieldBlock novelToMonomialCombineInitialState
    simp only [Equiv.symm_apply_apply]
    rw [dite_eq_left h]
  · by_cases h2 : (xj.1 : ℕ) < 2 * 2 ^ i
    · rw [dite_eq_right h, dite_eq_left h2, Fin.append_left]
      unfold additiveEncodedFieldBlock novelToMonomialCombineInitialState
      simp only [Equiv.symm_apply_apply]
      rw [dite_eq_right h, dite_eq_left h2]
      exact (congrFun (additiveEncoding_zero enc hadd) xj.2).symm
    · rw [dite_eq_right h, dite_eq_right h2, Fin.append_right, Fin.append_right]
      unfold additiveEncodedFieldBlock novelToMonomialCombineInitialState
      simp only [Equiv.symm_apply_apply]
      rw [dite_eq_right h, dite_eq_right h2]

theorem novelToMonomialCombineInitialSharedCircuit_size (b i : ℕ) :
    (novelToMonomialCombineInitialSharedCircuit b i).size = 0 := by
  rw [novelToMonomialCombineInitialSharedCircuit, compose_size, parallel_size,
    constFalseSharedCircuit_size, wireCircuit_size, wireCircuit_size]

/-- Select the level-`(i+1)` monomial coefficient bit from the scatter register's work half. -/
def novelToMonomialCombineResultBitIndex (b i : ℕ) :
    Fin ((2 ^ (i + 1)) * b) → Fin ((3 * 2 ^ i) * b) :=
  fun z =>
    let kj := finProdFinEquiv.symm z
    finProdFinEquiv (sparseDivisionWorkIndex i kj.1, kj.2)

/-- The full combine circuit: embed, scatter-sweep, and read back the work register. -/
noncomputable def novelToMonomialCombineSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    SharedBinaryEncoderCircuit ((2 ^ i * b) + (2 ^ i * b)) ((2 ^ (i + 1)) * b) :=
  compose (novelToMonomialCombineInitialSharedCircuit b i)
    (compose (fieldAddConstMulProgramSharedCircuit enc hinj hcard (novelToMonomialProgram v i))
      (wireCircuit (novelToMonomialCombineResultBitIndex b i)))

theorem novelToMonomialCombineSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) (remLow remHigh : ℕ → F) :
    (novelToMonomialCombineSharedCircuit enc hinj hcard v i).evalOutputs
        (Fin.append (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => remLow k))
          (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => remHigh k))) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) =>
          runFieldAddConstMulProgram (novelToMonomialProgram v i)
            (novelToMonomialCombineInitialState i remLow remHigh) (sparseDivisionWorkIndex i k)) := by
  rw [novelToMonomialCombineSharedCircuit, compose_evalOutputs, compose_evalOutputs,
    novelToMonomialCombineInitialSharedCircuit_eval enc hadd,
    fieldAddConstMulProgramSharedCircuit_eval_encode_block enc hinj hadd hcard,
    wireCircuit_evalOutputs]
  funext z
  obtain ⟨kj, rfl⟩ := finProdFinEquiv.surjective z
  unfold novelToMonomialCombineResultBitIndex additiveEncodedFieldBlock
  simp only [Equiv.symm_apply_apply]

theorem novelToMonomialCombineSharedCircuit_eval_correct
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) (coeff : ℕ → F) :
    (novelToMonomialCombineSharedCircuit enc hinj hcard v i).evalOutputs
        (Fin.append
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ i) => novelToMonomialCoefficients v i coeff k))
          (additiveEncodedFieldBlock enc
            (fun k : Fin (2 ^ i) =>
              novelToMonomialCoefficients v i (fun n => coeff (n + 2 ^ i)) k))) =
      additiveEncodedFieldBlock enc
        (fun k : Fin (2 ^ (i + 1)) => novelToMonomialCoefficients v (i + 1) coeff k) := by
  rw [novelToMonomialCombineSharedCircuit_eval enc hinj hadd hcard]
  congr 1
  funext k
  exact runFieldAddConstMulProgram_novelToMonomialProgram_combine_eq v i coeff k

theorem novelToMonomialCombineSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    (novelToMonomialCombineSharedCircuit enc hinj hcard v i).size ≤
      (2 ^ i * (i + 1)) * (b * (b + b)) := by
  rw [novelToMonomialCombineSharedCircuit, compose_size, compose_size,
    novelToMonomialCombineInitialSharedCircuit_size, wireCircuit_size, Nat.add_zero, Nat.zero_add]
  calc (fieldAddConstMulProgramSharedCircuit enc hinj hcard (novelToMonomialProgram v i)).size ≤
        (novelToMonomialProgram v i).length * (b * (b + b)) :=
      fieldAddConstMulProgramSharedCircuit_size_le enc hinj hcard _
    _ = (2 ^ i * (i + 1)) * (b * (b + b)) := by rw [novelToMonomialProgram_length]

/-! ## The recursive circuit -/

/-- The Boolean circuit for novel-to-monomial conversion at level `i`: convert the low and high
halves recursively, then combine with `novelToMonomialCombineSharedCircuit`. -/
noncomputable def novelToMonomialSharedCircuit
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    (i : ℕ) → SharedBinaryEncoderCircuit ((2 ^ i) * b) ((2 ^ i) * b)
  | 0 => wireCircuit id
  | i + 1 =>
      let lower := compose (wireCircuit (additiveFFTLowerInputIndex b i))
        (novelToMonomialSharedCircuit enc hinj hcard v i)
      let upper := compose (wireCircuit (additiveFFTUpperInputIndex b i))
        (novelToMonomialSharedCircuit enc hinj hcard v i)
      let children := parallel lower upper
      compose children (novelToMonomialCombineSharedCircuit enc hinj hcard v i)

/-- In characteristic two, on the encoded novel-basis coefficients the circuit outputs the encoded
monomial coefficients `novelToMonomialCoefficients v i coeff`. -/
theorem novelToMonomialSharedCircuit_eval
    {F : Type} [Field F] [Fintype F] [CharP F 2] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hadd : ∀ (x z : F) (j : Fin b), enc (x + z) j = xor (enc x j) (enc z j))
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ (i : ℕ) (coeff : ℕ → F),
      (novelToMonomialSharedCircuit enc hinj hcard v i).evalOutputs
          (additiveEncodedFieldBlock enc (fun k : Fin (2 ^ i) => coeff k)) =
        additiveEncodedFieldBlock enc
          (fun k : Fin (2 ^ i) => novelToMonomialCoefficients v i coeff k) := by
  intro i
  induction i with
  | zero =>
      intro coeff
      rw [novelToMonomialSharedCircuit, wireCircuit_evalOutputs]
      funext j
      simp [additiveEncodedFieldBlock, novelToMonomialCoefficients, finProdFinEquiv]
  | succ i ih =>
      intro coeff
      rw [novelToMonomialSharedCircuit, compose_evalOutputs, parallel_evalOutputs]
      simp only [compose_evalOutputs, wireCircuit_evalOutputs]
      rw [additiveFFTLowerInputIndex_encode enc coeff, additiveFFTUpperInputIndex_encode enc coeff,
        ih coeff, ih (fun n => coeff (n + 2 ^ i))]
      exact novelToMonomialCombineSharedCircuit_eval_correct enc hinj hadd hcard v i coeff

theorem novelToMonomialSharedCircuit_size_succ
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) (i : ℕ) :
    (novelToMonomialSharedCircuit enc hinj hcard v (i + 1)).size ≤
      2 * (novelToMonomialSharedCircuit enc hinj hcard v i).size +
        (novelToMonomialCombineSharedCircuit enc hinj hcard v i).size := by
  rw [novelToMonomialSharedCircuit, compose_size, parallel_size, compose_size, compose_size,
    wireCircuit_size, wireCircuit_size]
  omega

/-- At level `i` the conversion circuit has at most `2^i · (i + 1)² · b · 2b` gates, the bound of
`monomialToNovelSharedCircuit_size_le`. -/
theorem novelToMonomialSharedCircuit_size_le
    {F : Type} [Field F] [Fintype F] {b : ℕ}
    (enc : F → Fin b → Bool) (hinj : Function.Injective enc)
    (hcard : 2 ^ b = Fintype.card F) (v : ℕ → F) :
    ∀ i : ℕ,
      (novelToMonomialSharedCircuit enc hinj hcard v i).size ≤
        (2 ^ i * (i + 1) ^ 2) * (b * (b + b)) := by
  intro i
  induction i with
  | zero =>
      simp [novelToMonomialSharedCircuit, wireCircuit_size]
  | succ i ih =>
      have hstep := novelToMonomialSharedCircuit_size_succ enc hinj hcard v i
      have hcomb := novelToMonomialCombineSharedCircuit_size_le enc hinj hcard v i
      calc
        (novelToMonomialSharedCircuit enc hinj hcard v (i + 1)).size ≤
            2 * (novelToMonomialSharedCircuit enc hinj hcard v i).size +
              (novelToMonomialCombineSharedCircuit enc hinj hcard v i).size := hstep
        _ ≤ 2 * ((2 ^ i * (i + 1) ^ 2) * (b * (b + b))) + (2 ^ i * (i + 1)) * (b * (b + b)) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 ih) hcomb
        _ ≤ (2 ^ i * (i + 2)) * (b * (b + b)) + 2 * ((2 ^ i * (i + 1) ^ 2) * (b * (b + b))) := by
            have hle : (2 ^ i * (i + 1)) * (b * (b + b)) ≤ (2 ^ i * (i + 2)) * (b * (b + b)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 ^ i) (by omega))
            omega
        _ ≤ ((2 * 2 ^ i) * (i + 2) ^ 2) * (b * (b + b)) :=
            monomialToNovelSizeRecurrenceBound (2 ^ i) i (b * (b + b))
        _ = (2 ^ (i + 1) * (i + 1 + 1) ^ 2) * (b * (b + b)) := by
            rw [pow_succ]; ring

end
end
end PCP.BGHSV05
