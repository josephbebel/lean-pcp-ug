import PCP.HarshaSudan.Encoded.Composition.Profiles
import PCP.HarshaSudan.Encoded.Composition.Strategies

/-!
# Honest word strategies for the composed verifier

The composed verifier of Arora–Sudan §B.2 asks its `p + 3` provers questions encoded as bit
strings. `primeWordStrategy` turns a strategy on typed questions into one on bit-string
questions, by extending it along the injective question encoding; decoding its answers gives back
the original strategy (`primeWordStrategy_decode`). `primeWordStrategy_honest` then shows that
for a polynomial `f R` of total degree at most `d` satisfying the circuit for every random string
`R`, the honest provers built from `f` are accepted at every sample; the degree bounds on planes
and curves needed by the honest answers are derived here.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open UniqueGames.DKKMS AroraSudan AroraSafra

/-- The bit-string strategy obtained from a typed strategy for the `p + 3` provers: on an input
`wirePair qword (primeComposedQuestionBits id query)` prover `i` answers with the encoding
`primeComposedAnswerEncode` of the decoded typed answer to `query`; on all other strings it
answers with zeros. -/
noncomputable def primeWordStrategy (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r a₂ p : ℕ}
    (strategy : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod qword.length) (List Bool) m r (a₂+p))
      (composedAnswerBitBudget (Nat.clog 2 qword.length) d D)) :
    Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d D) :=
  fun i => Function.extend (fun query => wirePair qword (primeComposedQuestionBits id query))
    (fun query bit => (primeComposedAnswerEncode (decodeComposedAnswerExact (ZMod qword.length)
      (Nat.clog 2 qword.length) d D (strategy i query))).getD bit.val false)
    (fun _ _ => false)

/-- Decoding the bit-string strategy `primeWordStrategy` recovers the decoded typed strategy. -/
theorem primeWordStrategy_decode (qword : List Bool) [Fact qword.length.Prime]
    (d D : ℕ) {m r a₂ p : ℕ}
    (strategy : MIPVerifier.Provers (p+3) (ComposedQuestion (ZMod qword.length) (List Bool) m r (a₂+p))
      (composedAnswerBitBudget (Nat.clog 2 qword.length) d D)) :
    primeWordComposedProvers qword d D (primeWordStrategy qword d D strategy) =
      decodeComposedProvers (ZMod qword.length) (Nat.clog 2 qword.length) d D strategy := by
  have hinj : Function.Injective (fun query : ComposedQuestion (ZMod qword.length) (List Bool) m r (a₂+p) =>
      wirePair qword (primeComposedQuestionBits id query)) := by
    intro x y h
    have h' := congrArg wirePairSuffix h
    simp only [wirePairSuffix_wirePair] at h'
    exact primeComposedQuestionBits_injective id Function.injective_id h'
  have hdecode (i : Fin (p+3)) (query : ComposedQuestion (ZMod qword.length) (List Bool) m r (a₂+p)) :
      primeComposedAnswerDecode d D (List.ofFn (primeWordStrategy qword d D strategy i
        (wirePair qword (primeComposedQuestionBits id query)))) =
      decodeComposedAnswerExact (ZMod qword.length) (Nat.clog 2 qword.length) d D (strategy i query) := by
    rw [primeWordStrategy,hinj.extend_apply]
    rw [primeComposedAnswerEncode_ofFn,primeComposedAnswerDecode_encode]
  unfold primeWordComposedProvers decodeComposedProvers
  congr 1
  · funext i q x
    simp only [hdecode]
  · funext R x
    simp only [hdecode]
  · funext R plane
    simp only [hdecode]
  · funext R curve
    simp only [hdecode]

/-- Completeness of the composed verifier on bit-string questions: if for every random string `R`
the polynomial `f R` has total degree at most `d`, satisfies the circuit `circuit R`, and its
block restrictions are the block oracles `blockPoly i (question R i)`, then some bit-string
prover strategy is accepted at every sample. -/
theorem primeWordStrategy_honest (qword : List Bool) [Fact qword.length.Prime]
    (d : ℕ) {m r r₂ a₂ p : ℕ} {Stmt : Type*}
    (V : CircuitVerifier (ZMod qword.length) Stmt m a₂ r₂)
    (hV : ∀ (c : Stmt) (P : MvPolynomial (Fin m) (ZMod qword.length)), V.Satisfies c P →
      ∀ R : RandTape r₂, V.accept c R (V.transcript c R P) = true)
    (rho : BlockProjection (ZMod qword.length) m p)
    (question : RandTape r → Fin p → List Bool) (circuit : RandTape r → Stmt)
    (blockPoly : Fin p → List Bool → MvPolynomial (Fin m) (ZMod qword.length))
    (f : RandTape r → MvPolynomial (Fin m) (ZMod qword.length))
    (hdeg : ∀ R, (f R).totalDegree ≤ d)
    (hblock : ∀ R i, blockPoly i (question R i) = rho.pullback i (f R))
    (hsat : ∀ R, V.Satisfies (circuit R) (f R))
    (hforced : Function.Injective (forcedCoord (ZMod qword.length) (a₂+p))) :
    ∃ answer : Fin (p+3) → List Bool → Answer (composedAnswerBitBudget (Nat.clog 2 qword.length) d ((a₂+p)*d)),
      ∀ s : ComposedSample (ZMod qword.length) m r r₂ p a₂,
        composedAccept V rho question circuit (primeWordComposedProvers qword d ((a₂+p)*d) answer) s := by
  have hfield : Fintype.card (ZMod qword.length) ≤ 2^(Nat.clog 2 qword.length) := by
    rw [ZMod.card]
    exact Nat.le_pow_clog (by decide) _
  let strategy := honestComposedStrategy (ZMod qword.length) (Nat.clog 2 qword.length) d ((a₂+p)*d)
    (a₂ := a₂) hfield blockPoly f
  refine ⟨primeWordStrategy qword d ((a₂+p)*d) strategy,fun s => ?_⟩
  rw [primeWordStrategy_decode]
  have hplanedeg : ∀ R (plane : HSPlane (ZMod qword.length) m),
      (plane.restrict (f R)).totalDegree ≤ d := fun R plane =>
    (plane.totalDegree_restrict_le (f R)).trans (hdeg R)
  have hcurvek (s : ComposedSample (ZMod qword.length) m r r₂ p a₂) (j : Fin m) :
      (composedCurve V rho circuit s j).totalDegree ≤ a₂+p := by
    simpa only [composedCurve,composedCurvePoints,curvePoints,curveOf] using
      curveOf_totalDegree_le
        (Fin.append (V.queries (circuit s.outer) s.inner) (fun i => rho.rho i (s.anchors i)))
        ⟨s.t₁,s.t₁_nonForced⟩ s.ldtPoint hforced j
  have hcurveD (s : ComposedSample (ZMod qword.length) m r r₂ p a₂) :
      (MvPolynomial.bind₁ (composedCurve V rho circuit s) (f s.outer)).totalDegree ≤ (a₂+p)*d := by
    unfold composedCurve composedCurvePoints curvePoints
    simpa only [curveOf,Nat.mul_comm] using
      bind₁_curveOf_totalDegree_le
        (Fin.append (V.queries (circuit s.outer) s.inner) (fun i => rho.rho i (s.anchors i)))
        ⟨s.t₁,s.t₁_nonForced⟩ s.ldtPoint hforced (f s.outer) (hdeg s.outer)
  obtain ⟨hb,hpoint,hplane,hcurve⟩ := decodeComposedProvers_honest V rho circuit
    (Nat.clog 2 qword.length) d ((a₂+p)*d) hfield blockPoly f hplanedeg hcurvek hcurveD s
  refine (composedAccept_congr V rho question circuit _ (honestProvers blockPoly f a₂) s
    (fun i => hb i _ _) (hpoint _ _) (hplane _ _) hcurve).2 ?_
  exact composedAccept_honest V hV rho question circuit blockPoly f hblock hsat s
    (curveCoord_injOn hforced ⟨s.t₁,s.t₁_nonForced⟩)

end PCP.HarshaSudan.BinaryPolynomial
