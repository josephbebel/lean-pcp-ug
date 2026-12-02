import PCP.HarshaSudan.Encoded.Composition.Interpolation

/-!
# The coefficient matrix of the composed curve

The curve question of the composed verifier consists of the outer random string and the
coefficients of the curve through the interpolation points, coordinate by coordinate.
`primeCurveColumnProgram` extracts one coordinate of all `n` points from a table of point codes,
and `primeCurveCoefficientsProgram` interpolates each coordinate with
`primeCurveInterpolationProgram` and writes the coefficient matrix. Both are in `FP`, and
`primeCurveCoefficientsProgram_composed` shows that on the points of the composed curve they output
`curveCoeffs` of `composedCurve`. `primeCurveQuestionBits`, the code of a curve question, is
injective.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- Column `j` of a table of `n` points of `(ZMod q)^m`. The input is
`wirePair qword (wirePair mword (wirePair jword table))`, where `q`, `m`, `j` are the lengths of the unary words
and `table` concatenates the codes of the points; the output is the code of the vector of `j`-th
coordinates of the `n` points (`primeCurveColumnProgram_eq`). -/
def primeCurveColumnProgram (n : ℕ) (bits : List Bool) : List Bool :=
  let q := (wirePairPrefix bits).length
  let m := (wirePairPrefix (wirePairSuffix bits)).length
  let j := (wirePairPrefix (wirePairSuffix (wirePairSuffix bits))).length
  let table := wirePairSuffix (wirePairSuffix (wirePairSuffix bits))
  let width := m*Nat.clog 2 (max 2 q)
  (List.range n).flatMap fun slot => primeEncodeValue q
    (primeCoordinateValue q ((table.drop (slot*width)).take width) j)

theorem frontierCurveColumn_eq_program (n : ℕ) (q m : List Bool) (j : ℕ) (table : List Bool) :
    frontierCurveColumn n q m j table =
      primeCurveColumnProgram n (wirePair q (wirePair m (wirePair (List.replicate j false) table))) := by
  simp only [frontierCurveColumn, primeCurveColumnProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate, frontierPrimeEncodeValue_eq, frontierPrimeCoordinateValue_eq]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeCurveColumnProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q m table : α → List Bool} {j : α → ℕ}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hj : ComputableInPolyTime j enc Turing.MultiTapeTM.encUnary)
    (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime (fun x => primeCurveColumnProgram n
      (wirePair (q x) (wirePair (m x) (wirePair (List.replicate (j x) false) (table x))))) enc encBits :=
  (frontierCurveColumn_computableInPolyTime n hq hm hj ht).of_enc_eq fun x =>
    congrArg encBits (frontierCurveColumn_eq_program n (q x) (m x) (j x) (table x)).symm

theorem primeCurveColumnProgram_eq {q m n : ℕ} [Fact q.Prime]
    (qword mword : List Bool) (hq : qword.length=q) (hm : mword.length=m)
    (point : Fin n → Fin m → ZMod q) (j : Fin m) :
    primeCurveColumnProgram n (wirePair qword (wirePair mword (wirePair (List.replicate j.val false)
      (List.ofFn (fun slot => primeVectorBits (point slot))).flatten))) =
        primeVectorBits (fun slot => point slot j) := by
  let width := m*Nat.clog 2 (max 2 q)
  have hblock (slot : Fin n) :
      (((List.ofFn fun i => primeVectorBits (point i)).flatten.drop (slot.val*width)).take width) =
        primeVectorBits (point slot) := by
    have h := BinaryPolynomial.take_drop_flatten_of_length width
      (List.ofFn fun i => primeVectorBits (point i))
      (by
        intro b hb
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
        simp only [primeVectorBits_length,List.length_replicate,width,
          max_eq_right (Fact.out : q.Prime).two_le]) slot.val
      (by simpa only [List.length_ofFn] using slot.isLt)
    simpa only [List.getElem_ofFn] using h
  have hrows : (List.range n).map (fun slot => primeEncodeValue q
      (primeCoordinateValue q
        (((List.ofFn fun i => primeVectorBits (point i)).flatten.drop (slot*width)).take width) j.val)) =
      List.ofFn (fun slot : Fin n => primeEncodeValue q (point slot j).val) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [hblock ⟨i,by simpa only [List.length_ofFn] using hi'⟩,primeCoordinateValue_encode]
  simp only [primeCurveColumnProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,List.length_replicate,hq,hm,
    primeVectorBits,List.flatMap_def]
  exact congrArg List.flatten hrows

theorem primeCurveColumnProgram_length (n : ℕ) (bits : List Bool) :
    (primeCurveColumnProgram n bits).length = n*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp [primeCurveColumnProgram,primeEncodeValue_length,List.length_flatMap]

/-- The coefficient matrix of the curve through `n` points. On
`wirePair qword (wirePair mword (wirePair nodes table))` it outputs, for each coordinate `j < m` in turn, the
coefficients of the Lagrange interpolant at the nodes of the `j`-th coordinates of the points
(`primeCurveCoefficientsProgram_eq`). -/
def primeCurveCoefficientsProgram (n : ℕ) (bits : List Bool) : List Bool :=
  let qword := wirePairPrefix bits
  let mword := wirePairPrefix (wirePairSuffix bits)
  let nodes := wirePairPrefix (wirePairSuffix (wirePairSuffix bits))
  let table := wirePairSuffix (wirePairSuffix (wirePairSuffix bits))
  (List.range mword.length).flatMap fun j =>
    primeCurveInterpolationProgram n (wirePair qword (wirePair nodes
      (primeCurveColumnProgram n (wirePair qword (wirePair mword (wirePair (List.replicate j false) table))))))

theorem frontierCurveCoefficients_eq_program (n : ℕ) (q m nodes table : List Bool) :
    frontierCurveCoefficients n q m nodes table =
      primeCurveCoefficientsProgram n (wirePair q (wirePair m (wirePair nodes table))) := by
  simp only [frontierCurveCoefficients, primeCurveCoefficientsProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    frontierCurveInterpolation_eq_program, frontierCurveColumn_eq_program]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeCurveCoefficientsProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (n : ℕ) {q m nodes table : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hn : ComputableInPolyTime nodes enc encBits) (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime (fun x => primeCurveCoefficientsProgram n
      (wirePair (q x) (wirePair (m x) (wirePair (nodes x) (table x))))) enc encBits :=
  (frontierCurveCoefficients_computableInPolyTime n hq hm hn ht).of_enc_eq fun x =>
    congrArg encBits (frontierCurveCoefficients_eq_program n (q x) (m x) (nodes x) (table x)).symm

attribute [local irreducible] primeCurveColumnProgram primeCurveInterpolationProgram

theorem primeCurveCoefficientsProgram_eq {q m n : ℕ} [Fact q.Prime]
    (qword mword : List Bool) (hq : qword.length=q) (hm : mword.length=m)
    (node : Fin n → ZMod q) (point : Fin n → Fin m → ZMod q) :
    primeCurveCoefficientsProgram n (wirePair qword (wirePair mword (wirePair (primeVectorBits node)
      (List.ofFn (fun slot => primeVectorBits (point slot))).flatten))) =
      (List.ofFn (fun j : Fin m => primeVectorBits
        (fun e : Fin n => (Lagrange.interpolate Finset.univ node (fun slot => point slot j)).coeff e.val))).flatten := by
  have hrows : (List.range m).map (fun j => primeCurveInterpolationProgram n
      (wirePair qword (wirePair (primeVectorBits node)
        (primeCurveColumnProgram n (wirePair qword (wirePair mword (wirePair (List.replicate j false)
          (List.ofFn (fun slot => primeVectorBits (point slot))).flatten))))))) =
      List.ofFn (fun j : Fin m => primeVectorBits
        (fun e : Fin n => (Lagrange.interpolate Finset.univ node (fun slot => point slot j)).coeff e.val)) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,List.length_ofFn]
    · intro j hj hj'
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [primeCurveColumnProgram_eq qword mword hq hm point ⟨j,by simpa only [List.length_ofFn] using hj'⟩,
        primeCurveInterpolationProgram_eq qword hq]
  simp only [primeCurveCoefficientsProgram,wirePairPrefix_wirePair,wirePairSuffix_wirePair,hm,List.flatMap_def]
  exact congrArg List.flatten hrows

theorem primeCurveCoefficientsProgram_length (n : ℕ) (bits : List Bool) :
    (primeCurveCoefficientsProgram n bits).length =
      (wirePairPrefix (wirePairSuffix bits)).length*(n*Nat.clog 2 (max 2 (wirePairPrefix bits).length)) := by
  simp [primeCurveCoefficientsProgram,primeCurveInterpolationProgram_length,List.length_flatMap]

theorem primeCurveCoefficientsProgram_composed
    {q m p r r₂ : ℕ} [Fact q.Prime] {Stmt : Type*}
    (V : CircuitVerifier (ZMod q) Stmt m 5 r₂) (rho : BlockProjection (ZMod q) m p)
    (circuit : RandTape r → Stmt) (s : ComposedSample (ZMod q) m r r₂ p 5)
    (qword mword : List Bool) (hq : qword.length=q) (hm : mword.length=m) :
    primeCurveCoefficientsProgram (5+p+1) (wirePair qword (wirePair mword
      (wirePair (primeVectorBits (curveCoord (5+p) s.t₁))
        (List.ofFn (fun slot => primeVectorBits (composedCurvePoints V rho circuit s slot))).flatten))) =
      (List.ofFn (fun j : Fin m => primeVectorBits
        (curveCoeffs (5+p) (composedCurve V rho circuit s) j))).flatten := by
  rw [primeCurveCoefficientsProgram_eq qword mword hq hm]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  apply congrArg primeVectorBits
  funext e
  exact (primeToMvPolynomial_coeff _ e.val).symm

/-- The code of a curve question: the outer random string paired with the coefficient vectors of
the `m` coordinates of the curve. -/
def primeCurveQuestionBits {q m r n : ℕ}
    (question : RandTape r × (Fin m → Fin n → ZMod q)) : List Bool :=
  wirePair (List.ofFn question.1) (List.ofFn (fun j => primeVectorBits (question.2 j))).flatten

theorem primeCurveQuestionBits_injective {q m r n : ℕ} [Fact q.Prime] :
    Function.Injective (primeCurveQuestionBits (q := q) (m := m) (r := r) (n := n)) := by
  intro x y h
  have hout := congrArg wirePairPrefix h
  have hmatrix := congrArg wirePairSuffix h
  simp only [primeCurveQuestionBits,wirePairPrefix_wirePair] at hout
  simp only [primeCurveQuestionBits,wirePairSuffix_wirePair] at hmatrix
  apply Prod.ext
  · exact List.ofFn_injective hout
  · funext j e
    have hcol := congrArg (fun table => primeCurveColumnProgram m
      (wirePair (List.replicate q false) (wirePair (List.replicate n false)
        (wirePair (List.replicate e.val false) table)))) hmatrix
    rw [primeCurveColumnProgram_eq _ _ (by simp) (by simp) x.2 e,
      primeCurveColumnProgram_eq _ _ (by simp) (by simp) y.2 e] at hcol
    have hentry := congrArg (fun bits => primeCoordinateValue q bits j.val) hcol
    rw [primeCoordinateValue_encode,primeCoordinateValue_encode] at hentry
    exact ZMod.val_injective q hentry

theorem primeCurveQuestionBits_composed_eq_iff
    {q m p r r₂ a₂ : ℕ} [Fact q.Prime] {Stmt : Type*} {Q : Type}
    (V : CircuitVerifier (ZMod q) Stmt m a₂ r₂) (rho : BlockProjection (ZMod q) m p)
    (question : RandTape r → Fin p → Q) (circuit : RandTape r → Stmt)
    (s s' : ComposedSample (ZMod q) m r r₂ p a₂) (qword : List Bool) :
    wirePair qword (primeCurveQuestionBits (s.outer,curveCoeffs (a₂+p) (composedCurve V rho circuit s))) =
        wirePair qword (primeCurveQuestionBits (s'.outer,curveCoeffs (a₂+p) (composedCurve V rho circuit s'))) ↔
      composedQuestionAt V rho question circuit s (curveIdx p) =
        composedQuestionAt V rho question circuit s' (curveIdx p) := by
  rw [composedQuestionAt_curve,composedQuestionAt_curve]
  constructor
  · intro h
    have hp := primeCurveQuestionBits_injective (by
      simpa only [wirePairSuffix_wirePair] using congrArg wirePairSuffix h)
    exact congrArg (fun x : RandTape r × (Fin m → Fin (a₂+p+1) → ZMod q) =>
      (Sum.inr (Sum.inr (Sum.inr x)) : ComposedQuestion (ZMod q) Q m r (a₂+p))) hp
  · intro h
    have hp := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))
    exact congrArg (fun x => wirePair qword (primeCurveQuestionBits x)) hp

end PCP.HarshaSudan
