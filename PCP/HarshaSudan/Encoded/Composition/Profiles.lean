import PCP.HarshaSudan.Encoded.Composition.Decision

/-!
# Composed provers from answer functions on words

`primeWordComposedProvers` turns `p+3` answer functions on question words into provers of the
composed verifier: each prover encodes its question with `primeComposedQuestionBits`, prefixed by
the field ruler `qword`, and decodes the answer bits with `primeComposedAnswerDecode`. The
construction is generic in the number `p` of outer provers.
`primeWordComposedProvers_accepts_flatten` shows that at every sample the composed acceptance
predicate for these provers equals the predicate for the constant provers that read the
corresponding slices of the concatenated answers.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The composed provers given by answer functions on words: prover `i` answers a question with
`answer i` applied to `wirePair qword` of the question's code, decoded by
`primeComposedAnswerDecode`. -/
noncomputable def primeWordComposedProvers (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r a₂ p : ℕ}
    (answer : Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D)) :
    ComposedProvers (ZMod qword.length) (List Bool) m r a₂ p :=
  decodeComposedProvers (ZMod qword.length) (Nat.clog 2 qword.length) d D
    (fun i query => answer i (wirePair qword (primeComposedQuestionBits id query)))
    (fun bits => primeComposedAnswerDecode d D (List.ofFn bits))

theorem primeWordComposedProvers_accepts (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r r₂ a₂ p : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m a₂ r₂)
    (rho : BlockProjection (ZMod qword.length) m p)
    (question : RandTape r → Fin p → List Bool) (circuit : RandTape r → Stmt)
    (answer : Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D))
    (s : ComposedSample (ZMod qword.length) m r r₂ p a₂) :
    composedAccept V rho question circuit
      (constComposedProvers (ZMod qword.length) d D (fun i => primeComposedAnswerDecode d D
        (List.ofFn (answer i (wirePair qword (primeComposedQuestionBits id
          (composedQuestionAt V rho question circuit s i))))))) s ↔
      composedAccept V rho question circuit (primeWordComposedProvers qword d D answer) s := by
  apply composedAccept_congr
  · intro i
    simp only [constComposedProvers,primeWordComposedProvers,decodeComposedProvers,composedQuestionAt_block]
  · simp only [constComposedProvers,primeWordComposedProvers,decodeComposedProvers,composedQuestionAt_point]
  · simp only [constComposedProvers,primeWordComposedProvers,decodeComposedProvers,composedQuestionAt_plane]
  · simp only [constComposedProvers,primeWordComposedProvers,decodeComposedProvers,composedQuestionAt_curve]

theorem composedAccept_circuit_congr {F : Type} [Field F] {m r r₂ p a₂ : ℕ} {Stmt : Type*} {Q : Type}
    (V : CircuitVerifier F Stmt m a₂ r₂) (rho : BlockProjection F m p)
    (question : RandTape r → Fin p → Q) (circuit circuit' : RandTape r → Stmt)
    (provers : ComposedProvers F Q m r a₂ p) (s : ComposedSample F m r r₂ p a₂)
    (hcircuit : circuit s.outer = circuit' s.outer) :
    composedAccept V rho question circuit provers s ↔ composedAccept V rho question circuit' provers s := by
  have hcurve : composedCurve V rho circuit s = composedCurve V rho circuit' s := by
    unfold composedCurve composedCurvePoints
    rw [hcircuit]
  simp only [composedAccept,curveValue,hcurve,hcircuit]

/-- The provers `primeWordComposedProvers qword d D answer` answer every plane question with a
polynomial of degree at most `d` (`PlanesOracleDegreeLE`) and every curve question with a
polynomial of total degree at most `D`. -/
theorem primeWordComposedProvers_degreeLE (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r a₂ p : ℕ}
    (answer : Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D)) :
    (∀ R, PlanesOracleDegreeLE
      ((primeWordComposedProvers (m := m) (r := r) (a₂ := a₂) qword d D answer).planes R) d) ∧
    (∀ R curve, ((primeWordComposedProvers (m := m) (r := r) (a₂ := a₂) qword d D answer).curves
      R curve).totalDegree ≤ D) := by
  constructor
  · intro R plane
    dsimp only [primeWordComposedProvers,decodeComposedProvers]
    generalize primeComposedAnswerDecode (q := qword.length) d D _ = x
    rcases x with value | bounded | bounded
    · simp [ComposedAnswerAlphabet.planePoly]
    · exact (mem_degreeLEPolynomialFinset bounded.1).mp bounded.2
    · simp [ComposedAnswerAlphabet.planePoly]
  · intro R curve
    exact ComposedAnswerAlphabet.curvePoly_totalDegree_le _

attribute [local irreducible] primeWordComposedProvers primeComposedAnswerDecode primeAnswerAt

theorem primeWordComposedProvers_accepts_flatten (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r r₂ a₂ p : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m a₂ r₂)
    (rho : BlockProjection (ZMod qword.length) m p)
    (question : RandTape r → Fin p → List Bool) (circuit : RandTape r → Stmt)
    (answer : Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D))
    (s : ComposedSample (ZMod qword.length) m r r₂ p a₂)
    (queries : Fin (p+3) → List Bool)
    (hqueries : ∀ i, queries i = wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho question circuit s i))) :
    let bits := (List.ofFn fun i => List.ofFn (answer i (queries i))).flatten
    composedAccept V rho question circuit (constComposedProvers (ZMod qword.length) d D
      (fun i => primeComposedAnswerDecode d D (primeAnswerAt qword.length d D bits i.val))) s ↔
      composedAccept V rho question circuit (primeWordComposedProvers qword d D answer) s := by
  dsimp only
  have hslice (i : Fin (p+3)) := primeAnswerAt_flatten (q := qword.length) d D
    (fun j => List.ofFn (answer j (queries j))) (fun _ => List.length_ofFn) i
  simp only [hslice]
  simp only [hqueries]
  exact primeWordComposedProvers_accepts qword d D V rho question circuit answer s

end PCP.HarshaSudan.BinaryPolynomial

