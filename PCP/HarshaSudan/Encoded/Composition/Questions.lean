import PCP.HarshaSudan.Encoded.Composition.Curve

/-!
# Codes of the composed questions

`primeComposedQuestionBits` encodes a question of the composed verifier (a block, point, plane or
curve question) by a tag word followed by the question's data: the code of the outer question for
a block question, the outer random string otherwise, and every field element of the question.
The code is injective (`primeComposedQuestionBits_injective`).
`primeComposedQuestionBits_composed_eq_iff` shows that composed questions built from outer-question
keys have equal codes exactly when the composed questions built from the outer questions are
equal, provided the keys and the questions have the same coincidences.
-/

namespace PCP.HarshaSudan
open UniqueGames.DKKMS AroraSudan AroraSafra

theorem primeVectorBits_injective {q m : ℕ} [Fact q.Prime] :
    Function.Injective (primeVectorBits (q := q) (m := m)) := by
  intro x y h
  funext i
  have hi := congrArg (fun bits => primeCoordinateValue q bits i.val) h
  rw [primeCoordinateValue_encode,primeCoordinateValue_encode] at hi
  exact ZMod.val_injective q hi

/-- The code of a point question: the outer random string paired with the code of the point. -/
def primePointQuestionBits {q m r : ℕ} (question : RandTape r × (Fin m → ZMod q)) : List Bool :=
  wirePair (List.ofFn question.1) (primeVectorBits question.2)

theorem primePointQuestionBits_injective {q m r : ℕ} [Fact q.Prime] :
    Function.Injective (primePointQuestionBits (q := q) (m := m) (r := r)) := by
  intro x y h
  apply Prod.ext
  · exact List.ofFn_injective (by simpa only [primePointQuestionBits,wirePairPrefix_wirePair] using congrArg wirePairPrefix h)
  · exact primeVectorBits_injective (by simpa only [primePointQuestionBits,wirePairSuffix_wirePair] using congrArg wirePairSuffix h)

/-- The code of a plane question: the outer random string paired with the codes of the three
vectors of the plane. -/
def primePlaneQuestionBits {q m r : ℕ} (question : RandTape r × HSPlane (ZMod q) m) : List Bool :=
  wirePair (List.ofFn question.1) (wirePair (primeVectorBits question.2.1)
    (wirePair (primeVectorBits question.2.2.1) (primeVectorBits question.2.2.2)))

theorem primePlaneQuestionBits_injective {q m r : ℕ} [Fact q.Prime] :
    Function.Injective (primePlaneQuestionBits (q := q) (m := m) (r := r)) := by
  intro x y h
  have hout := congrArg wirePairPrefix h
  have ha := congrArg (fun w => wirePairPrefix (wirePairSuffix w)) h
  have hb := congrArg (fun w => wirePairPrefix (wirePairSuffix (wirePairSuffix w))) h
  have hc := congrArg (fun w => wirePairSuffix (wirePairSuffix (wirePairSuffix w))) h
  simp only [primePlaneQuestionBits,wirePairPrefix_wirePair,wirePairSuffix_wirePair] at hout ha hb hc
  exact Prod.ext (List.ofFn_injective hout)
    (Prod.ext (primeVectorBits_injective ha)
      (Prod.ext (primeVectorBits_injective hb) (primeVectorBits_injective hc)))

/-- The code of a composed question: tag `[]` for a block question (outer question coded by
`encode`, and the point), `[false]` for a point question, `[true]` for a plane question and
`[false, false]` for a curve question, paired with the code of the question's data. -/
def primeComposedQuestionBits {q m r n : ℕ} {Q : Type} (encode : Q → List Bool)
    (question : ComposedQuestion (ZMod q) Q m r n) : List Bool :=
  match question with
  | Sum.inl block => wirePair [] (wirePair (encode block.1) (primeVectorBits block.2))
  | Sum.inr (Sum.inl point) => wirePair [false] (primePointQuestionBits point)
  | Sum.inr (Sum.inr (Sum.inl plane)) => wirePair [true] (primePlaneQuestionBits plane)
  | Sum.inr (Sum.inr (Sum.inr curve)) => wirePair [false,false] (primeCurveQuestionBits curve)

theorem primeComposedQuestionBits_injective {q m r n : ℕ} [Fact q.Prime] {Q : Type}
    (encode : Q → List Bool) (he : Function.Injective encode) :
    Function.Injective (primeComposedQuestionBits (q := q) (m := m) (r := r) (n := n) encode) := by
  intro x y h
  have htag := congrArg wirePairPrefix h
  have hpayload := congrArg wirePairSuffix h
  rcases x with x | x | x | x <;> rcases y with y | y | y | y <;>
    simp only [primeComposedQuestionBits,wirePairPrefix_wirePair,wirePairSuffix_wirePair] at htag hpayload
  · have hx := congrArg wirePairPrefix hpayload
    have hy := congrArg wirePairSuffix hpayload
    simp only [wirePairPrefix_wirePair,wirePairSuffix_wirePair] at hx hy
    exact congrArg Sum.inl (Prod.ext (he hx) (primeVectorBits_injective hy))
  · cases htag
  · cases htag
  · cases htag
  · cases htag
  · exact congrArg (fun p => Sum.inr (Sum.inl p)) (primePointQuestionBits_injective hpayload)
  · cases htag
  · cases htag
  · cases htag
  · cases htag
  · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inl p))) (primePlaneQuestionBits_injective hpayload)
  · cases htag
  · cases htag
  · cases htag
  · cases htag
  · exact congrArg (fun p => Sum.inr (Sum.inr (Sum.inr p))) (primeCurveQuestionBits_injective hpayload)

theorem primeComposedQuestionBits_composed_eq_iff
    {q m r p a₂ r₂ : ℕ} [Fact q.Prime] {Stmt : Type*} {Q : Type}
    (V : CircuitVerifier (ZMod q) Stmt m a₂ r₂) (rho : BlockProjection (ZMod q) m p)
    (key : RandTape r → Fin p → List Bool) (question : RandTape r → Fin p → Q)
    (hkey : ∀ R T i j, key R i = key T j ↔ question R i = question T j)
    (circuit : RandTape r → Stmt) (s s' : ComposedSample (ZMod q) m r r₂ p a₂)
    (i j : Fin (p+3)) (qword : List Bool) :
    wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho key circuit s i)) =
        wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho key circuit s' j)) ↔
      composedQuestionAt V rho question circuit s i = composedQuestionAt V rho question circuit s' j := by
  have hcode : wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho key circuit s i)) =
        wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho key circuit s' j)) ↔
      composedQuestionAt V rho key circuit s i = composedQuestionAt V rho key circuit s' j := by
    constructor
    · intro h
      apply primeComposedQuestionBits_injective id Function.injective_id
      simpa only [wirePairSuffix_wirePair] using congrArg wirePairSuffix h
    · intro h
      exact congrArg (fun x => wirePair qword (primeComposedQuestionBits id x)) h
  rw [hcode]
  simp only [composedQuestionAt]
  split_ifs <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
    Prod.mk.injEq,hkey]

end PCP.HarshaSudan
