import PCP.HarshaSudan.Encoded.VerifierSource.QuerySelected
import PCP.HarshaSudan.Encoded.APPrimeSource.Completeness
import PCP.HarshaSudan.AroraSudan.Lemma5CS
import PCP.HarshaSudan.Encoded.FrontierSourceCNF

/-!
# Strategies for the source-driven Harsha–Sudan verifier

The acceptance program `sourceHSFullAcceptProgram` sees provers as functions from question words
(computed by `sourceHSQuestionKeyProgram`) to answers. This file shows that these word
strategies and the typed provers of the finite Harsha–Sudan verifier selected from the source
produce the same acceptance events on every outer random tape, so the two have the same set of
acceptance probabilities. From this it derives completeness and soundness (Claim 12 of
Harsha–Sudan, TR00-061) for the acceptance program.

## Main results

* `sourceHSWordProfiles_selected`: the correspondence between word strategies and typed provers
  at the selected fields, with the completeness and soundness facts of the selected instance.
* `sourceHSFullAcceptProgram_completeness`: a satisfiable source has a word strategy accepted on
  every tape.
* `sourceHSFullAcceptProgram_soundness`: Claim 12 for the acceptance program.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open PCP.HarshaSudan Polynomial UniqueGames.DKKMS
open scoped Classical

/-- If two question maps have the same fibres in each coordinate
(`key R i = key T i ↔ query R i = query T i`), then provers answering by `key` and provers
answering by `query` realise the same answer transcripts. -/
theorem wordProfiles_same_transcripts {Ω Q : Type*} {p a : ℕ}
    (key : Ω → Fin p → List Bool) (query : Ω → Fin p → Q)
    (hfiber : ∀ R T i, key R i = key T i ↔ query R i = query T i) :
    (∀ word : Fin p → List Bool → Answer a,
      ∃ typed : MIPVerifier.Provers p Q a,
        ∀ R i, typed i (query R i) = word i (key R i)) ∧
    (∀ typed : MIPVerifier.Provers p Q a,
      ∃ word : Fin p → List Bool → Answer a,
        ∀ R i, word i (key R i) = typed i (query R i)) := by
  constructor
  · intro word
    let typed := fun i => Function.extend (fun R => query R i)
      (fun R => word i (key R i)) (fun _ _ => false)
    refine ⟨typed,fun R i => ?_⟩
    have hf : (fun T => word i (key T i)).FactorsThrough (fun T => query T i) :=
      fun {R T} h => congrArg (word i) ((hfiber R T i).2 h)
    exact hf.extend_apply (fun _ _ => false) R
  · intro typed
    let word := fun i => Function.extend (fun R => key R i)
      (fun R => typed i (query R i)) (fun _ _ => false)
    refine ⟨word,fun R i => ?_⟩
    have hf : (fun T => typed i (query T i)).FactorsThrough (fun T => key T i) :=
      fun {R T} h => congrArg (typed i) ((hfiber R T i).1 h)
    exact hf.extend_apply (fun _ _ => false) R

attribute [local irreducible] sourceHSFullAcceptProgram sourceHSPredicateRowProgram
  hsFullAccepts hsProversOfAnswers fullMIPCoeffTapeEquiv sourceHSAnswerWidthProgram hsFullQuestions

/-- At the fields selected from the source (an inner field of degree `e` and an outer field of
degree `e * u`, with a root `beta` of the inner modulus in the outer field), word strategies for
`sourceHSFullAcceptProgram` and typed provers of the finite Harsha–Sudan verifier `V` built from
the color `AP′` instance correspond, with equal acceptance events on every tape and equal sets of
acceptance probabilities. The statement also records completeness for a satisfiable source,
the `IsNo` gap property of the instance for an unsatisfiable one, and that every word strategy
has the acceptance probability of degree-`d` Harsha–Sudan provers. -/
theorem sourceHSWordProfiles_selected
    (C scale c₁ u L : ℕ) (source : List Bool) (mm e : ℕ)
    [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e)
    (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u)
    (heUpper : e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (hgraph : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW (wirePair beta
          (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
      letI : NeZero (mm * e) :=
        ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
      letI : Fintype (AdjoinRoot (modulus innerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
      letI : Fintype (AdjoinRoot (modulus outerW)) :=
        Module.fintypeOfFintype
          (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let innerCA := colorPsiCanonicalCA innerW
        (by simpa [innerW] using hcolor)
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
      let phi : PCP.SizedThreeSAT n :=
        ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
      let T := frontierThreeSATColorTable phi (mm * e) hcapacity
      let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
        (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
      let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
        fun i => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)
      let I := colorAPPrimeInstance TH tag innerCA
        (AdjoinRoot.root (modulus innerW)) L
      let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
        (modulus_monic outerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
      let gridSize := Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
      let d := 2067 * (mm + 2) * 2 ^ e + (mm + 3)
      let E := canonicalGridTupleEmbedding outerBits
        (by
          have hc := selectedHSGridCapacity
            (Nat.clog 2 (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source)))
            scale c₁ e u hL hscale heScale houterTarget
          simpa [outerW] using hc.le)
        (by
          have hc : (gridOf iota).card = 2 ^ e := by
            rw [card_gridOf]
            rw [← Fintype.card_congr
              (quotientCoeffEquiv (modulus innerW) innerW.length
                (modulus_monic innerW)
                (Polynomial.natDegree_eq_of_degree_eq_some
                  (modulus_degree innerW)))]
            simp [innerW]
          rw [hc]
          exact selectedHSQueryCapacity
            (Nat.clog 2 (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source)))
            scale 2066 mm e hL hscale hlarge hmmLe hroute)
      let S := canonicalGrid outerBits
        (by
          have hc := selectedHSGridCapacity
            (Nat.clog 2 (C * PCP.threeSATSize
              (PCP.DHK.EncodedThreeSAT.decode source)))
            scale c₁ e u hL hscale heScale houterTarget
          simpa [outerW] using hc.le)
      let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
        (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      let pointIndex := selectedPointEquiv outerBits
        (by rw [← Fintype.card_congr outerBits]; simp)
      let enum := canonicalPrimeGridEnum iota innerW.length innerBits
        (by rw [← Fintype.card_congr innerBits]; simp)
      let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
        fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
      let J := colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum
      let jSel := UniformConstraintSelector.dropHead
        (AdjoinRoot (modulus outerW)) (mm + 2) (tailEquiv := pointIndex)
      let a := (sourceHSAnswerWidthProgram C scale u true source).length
      let decodeTape := fun R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)) =>
        fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm + 3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          (fun i => R ⟨i.val, by simpa [outerW] using i.isLt⟩)
      let accept := fun (R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)))
          (paddedAnswers : Fin 3 → Answer a) =>
          let hwidth := sourceHSAnswerWidthProgram_le C scale u source
            hlarge (by
              rw [sourceMMProgram_length, sourceSizeRuler_length]
              rw [← hmm]
              exact hmmLe) (by
              rw [sourceEProgram_length, sourceSizeRuler_length]
              rw [← hmm, ← he]
              exact hroute)
          let hExact := sourceHSAnswerWidthProgram_selected C scale u mm e source outer
            (by
              simp only [hgraph, wirePairPrefix_wirePair]
              rfl) hmm he hroute
          let answers : Fin 3 → Answer (hsAnswerBitBudget outerW.length scale d gridSize) :=
            fun i => Eq.mp (congrArg Answer hExact)
              (answerPrefix hwidth (paddedAnswers i))
          let hScard : S.card = gridSize := by
            dsimp only [S]
            exact canonicalGrid_card outerBits _
          let answersS : Fin 3 → Answer
              (hsAnswerBitBudget outerW.length scale d S.card) :=
            fun i => Eq.mp (congrArg
              (fun N => Answer (hsAnswerBitBudget outerW.length scale d N))
                hScard.symm) (answers i)
          decide (hsFullAccepts J S E jSel
                (hsProversOfAnswers outerBits S d
                  (hsAnswerBitBudget outerW.length scale d S.card)
                  (le_refl _) answersS) (decodeTape R))
      letI : Fintype (HSBoundedQuestion (AdjoinRoot (modulus outerW))
        (mm + 3) scale S.card) := Fintype.ofFinite _
      let V : MIPVerifier 3 Unit
          (HSBoundedQuestion (AdjoinRoot (modulus outerW)) (mm + 3) scale S.card)
          ((e * u) * (3 * (mm + 3) + 2 + scale)) a :=
        { query := fun _ R => hsFullQuestions J S E jSel (decodeTape R)
          accept := fun _ R => accept R }
      (∀ word : Fin 3 → List Bool → Answer a,
        ∃ typed : MIPVerifier.Provers 3
            (HSBoundedQuestion (AdjoinRoot (modulus outerW)) (mm + 3) scale S.card) a,
          ∀ R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)),
            sourceHSFullAcceptProgram C scale u
              (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true] ↔
              V.accepts () typed R) ∧
      (∀ typed : MIPVerifier.Provers 3
          (HSBoundedQuestion (AdjoinRoot (modulus outerW)) (mm + 3) scale S.card) a,
        ∃ word : Fin 3 → List Bool → Answer a,
          ∀ R : RandTape ((e * u) * (3 * (mm + 3) + 2 + scale)),
            sourceHSFullAcceptProgram C scale u
              (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true] ↔
              V.accepts () typed R) ∧
      Set.range (fun word : Fin 3 → List Bool → Answer a =>
        Probability.eventProb (fun R : RandTape (sourceHSOuterRandomRuler C scale u source).length =>
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
              (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true])) =
        Set.range (fun typed => V.acceptanceProb () typed) ∧
      (PCP.sizedThreeSATSatisfiable phi →
        ∃ word : Fin 3 → List Bool → Answer a,
          ∀ R : RandTape (sourceHSOuterRandomRuler C scale u source).length,
            sourceHSFullAcceptProgram C scale u
              (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true]) ∧
      (¬ PCP.sizedThreeSATSatisfiable phi →
        J.IsNo d ((max (2066*d) (d+2^e) : ℕ) / (2^(e*u) : ℕ))) ∧
      ∀ word : Fin 3 → List Bool → Answer a,
        ∃ Prov : HSProvers (AdjoinRoot (modulus outerW)) (mm+3) scale,
          HSProversDegreeLE S d scale Prov ∧
          Probability.eventProb (fun R : RandTape (sourceHSOuterRandomRuler C scale u source).length =>
            sourceHSFullAcceptProgram C scale u
              (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true]) =
            hsFullAcceptanceProb J S E jSel Prov := by
  classical
  obtain ⟨inner,outer,hirr,horr,hgraph,hroot,hkeys,hrows⟩ :=
    sourceHSQueryProgram_selected_common C scale c₁ u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  have : Fact (Irreducible (modulus (List.ofFn inner))) := ⟨hirr⟩
  have : Fact (Irreducible (modulus (List.ofFn outer))) := ⟨horr⟩
  have : NeZero (mm * e) :=
    ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  let : Fintype (AdjoinRoot (modulus (List.ofFn inner))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).basis
  let : Fintype (AdjoinRoot (modulus (List.ofFn outer))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).basis
  refine ⟨inner,outer,hirr,horr,hgraph,hroot,?_⟩
  intro iota innerCA n phi sourceT TH tag I outerBits gridSize d E
    S innerBits pointIndex enum fs J jSel a decodeTape accept V
  let : Fintype (HSBoundedQuestion (AdjoinRoot (modulus (List.ofFn outer)))
    (mm + 3) scale S.card) := Fintype.ofFinite _
  let r := (e * u) * (3 * (mm + 3) + 2 + scale)
  let key := fun (R : RandTape r) (i : Fin 3) =>
    sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))
  dsimp only at hkeys hrows
  change ∀ (R T : RandTape r) (i j : Fin 3),
    key R i = key T j ↔ V.query () R i = V.query () T j at hkeys
  have houter := encodedOuterPrimitiveModulusInput_degree C scale u source mm e hmm he
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at houter
  have hmmSrc : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length,sourceSizeRuler_length,← hmm]
  have hr : (sourceHSOuterRandomRuler C scale u source).length = r := by
    rw [sourceHSOuterRandomRuler_length,houter,hmmSrc]
  have hn := sourceHSPredicateRowProgram_reflect C scale u source
  dsimp only at hn
  rw [hr] at hn
  have hlocal (R : RandTape r) (answers : Fin 3 → Answer a) :
      sourceHSFullAcceptProgram C scale u
        (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i => List.ofFn (answers i)).flatten)) = [true] ↔
        V.accept () R answers = true := by
    let total := (splitTape r (PCP.HarshaSudan.innerBits 3 a)).symm (R,fun _ => false)
    have hrow := (hrows total).2.1
    rw [hn total] at hrow
    have hentry := (List.map_inj_left.mp hrow) answers (Encodable.mem_sortedUniv answers)
    change decide (sourceHSFullAcceptProgram C scale u
      (wirePair source (wirePair (List.ofFn ((splitTape r (PCP.HarshaSudan.innerBits 3 a) total).1))
        (List.ofFn fun i => List.ofFn (answers i)).flatten)) = [true]) =
      V.accept () ((splitTape r (PCP.HarshaSudan.innerBits 3 a) total).1) answers at hentry
    simp only [total,Equiv.apply_symm_apply] at hentry
    rw [← hentry]
    simp only [decide_eq_true_eq]
  obtain ⟨hfrom,hto⟩ := wordProfiles_same_transcripts key (V.query ()) (fun R T i => hkeys R T i i)
  have hfromEvent (word : Fin 3 → List Bool → Answer a) :
      ∃ typed : MIPVerifier.Provers 3
          (HSBoundedQuestion (AdjoinRoot (modulus (List.ofFn outer))) (mm + 3) scale S.card) a,
        ∀ R : RandTape r,
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i (key R i))).flatten)) =
              [true] ↔ V.accepts () typed R := by
    obtain ⟨typed,heq⟩ := hfrom word
    refine ⟨typed,fun R => ?_⟩
    rw [hlocal]
    simp only [MIPVerifier.accepts,heq]
  have htoEvent (typed : MIPVerifier.Provers 3
      (HSBoundedQuestion (AdjoinRoot (modulus (List.ofFn outer))) (mm + 3) scale S.card) a) :
      ∃ word : Fin 3 → List Bool → Answer a,
        ∀ R : RandTape r,
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i (key R i))).flatten)) =
              [true] ↔ V.accepts () typed R := by
    obtain ⟨word,heq⟩ := hto typed
    refine ⟨word,fun R => ?_⟩
    rw [hlocal]
    simp only [MIPVerifier.accepts,heq]
  refine ⟨hfromEvent,htoEvent,?_,?_,?_,?_⟩
  ·
    have hprob (word : Fin 3 → List Bool → Answer a) (typed)
        (hevent : ∀ R : RandTape r,
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i (key R i))).flatten)) =
              [true] ↔ V.accepts () typed R) :
        Probability.eventProb (fun R : RandTape (sourceHSOuterRandomRuler C scale u source).length =>
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
              (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true]) =
          V.acceptanceProb () typed := by
      rw [congrArg (fun n => Probability.eventProb (fun R : RandTape n =>
        sourceHSFullAcceptProgram C scale u
          (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
            (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true])) hr]
      simp_rw [show ∀ R, sourceHSFullAcceptProgram C scale u
        (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
          (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true] ↔
            V.accepts () typed R from hevent]
      rfl
    ext value
    constructor
    · rintro ⟨word,rfl⟩
      obtain ⟨typed,hevent⟩ := hfromEvent word
      exact ⟨typed,(hprob word typed hevent).symm⟩
    · rintro ⟨typed,rfl⟩
      obtain ⟨word,hevent⟩ := htoEvent typed
      exact ⟨word,hprob word typed hevent⟩

  · intro hsat
    have hyes : J.IsYes d := by
      have hy := sourceColorPsiGapPCSInstance_correct C scale c₁ u source mm e
        hmm he hepos hroute hpad hcapacity hcolor hscale hlarge hmmLe heScale houterTarget
        inner outer hgraph hroot pointIndex enum
      simpa only [J, I, colorAPPrimeInstance] using hy.1 hsat
    let b := hsAnswerBitBudget (List.ofFn outer).length scale d S.card
    obtain ⟨typed,htyped⟩ := hsBooleanVerifier_completeness (List.ofFn outer).length outerBits
      (fun _ : Unit => J) S E jSel d b (le_refl _) (by omega) () hyes
    rw [hsBooleanVerifier_acceptanceProb_eq] at htyped
    have hall := AroraSudan.forall_of_eventProb_eq_one
      (hsFullAccepts J S E jSel (decodeBoundedHSProvers outerBits S d b (le_refl _) typed))
      (le_antisymm (Probability.eventProb_le_one _) htyped)
    let padded := fun i q => @answerPad b a (typed i q)
    have hcastPad {n₀ N₀ N₁ a : ℕ} (budget : ℕ → ℕ) (h : n₀ ≤ a)
        (h₀ : n₀ = budget N₀) (h₁ : N₀ = N₁) (bits : Answer (budget N₁)) :
        Eq.mp (congrArg (fun N => Answer (budget N)) h₁) (Eq.mp (congrArg Answer h₀)
          (answerPrefix h (@answerPad (budget N₁) a bits))) = bits := by
      subst N₁
      subst n₀
      exact answerPrefix_pad h bits
    have hwidth := sourceHSAnswerWidthProgram_le C scale u source hlarge
      (by rw [sourceMMProgram_length,sourceSizeRuler_length,← hmm]; exact hmmLe)
      (by rw [sourceEProgram_length,sourceSizeRuler_length,← hmm,← he]; exact hroute)
    have hExact := sourceHSAnswerWidthProgram_selected C scale u mm e source outer
      (by
        simp only [hgraph, wirePairPrefix_wirePair]) hmm he hroute
    have hScard : S.card = gridSize := canonicalGrid_card outerBits _
    have hpadding (bits : Answer b) :
        Eq.mp (congrArg (fun N => Answer (hsAnswerBitBudget (List.ofFn outer).length scale d N)) hScard.symm)
          (Eq.mp (congrArg Answer hExact) (answerPrefix hwidth (@answerPad b a bits))) = bits :=
      hcastPad (fun N => hsAnswerBitBudget (List.ofFn outer).length scale d N) hwidth hExact hScard.symm bits
    have hVaccept (R : RandTape r) : V.accepts () padded R := by
      let exactTape := (fullMIPRandTapeEquiv (List.ofFn outer).length (mm+3) scale outerBits).symm (decodeTape R)
      have ho := (hsBooleanVerifier_accepts_iff (List.ofFn outer).length outerBits
        (fun _ : Unit => J) S E jSel d b (le_refl _) () typed exactTape).2
        (hall (fullMIPRandTapeEquiv (List.ofFn outer).length (mm+3) scale outerBits exactTape))
      dsimp only [V,MIPVerifier.accepts,accept]
      simp only [padded]
      simp only [hpadding]
      simpa only [MIPVerifier.accepts,hsBooleanVerifier,exactTape,Equiv.apply_symm_apply] using ho
    obtain ⟨word,hword⟩ := htoEvent padded
    refine ⟨word,fun R => ?_⟩
    let T := fun j : Fin r => R (Fin.cast hr.symm j)
    have hbits : List.ofFn T = List.ofFn R := (List.ofFn_congr hr R).symm
    rw [← hbits]
    exact (hword T).2 (hVaccept T)

  · have hy := sourceColorPsiGapPCSInstance_correct C scale c₁ u source mm e
      hmm he hepos hroute hpad hcapacity hcolor hscale hlarge hmmLe heScale houterTarget
      inner outer hgraph hroot pointIndex enum
    simpa only [J, I, colorAPPrimeInstance] using hy.2
  · intro word
    obtain ⟨typed,hword⟩ := hfromEvent word
    have hwidth := sourceHSAnswerWidthProgram_le C scale u source hlarge
      (by rw [sourceMMProgram_length,sourceSizeRuler_length,← hmm]; exact hmmLe)
      (by rw [sourceEProgram_length,sourceSizeRuler_length,← hmm,← he]; exact hroute)
    have hExact := sourceHSAnswerWidthProgram_selected C scale u mm e source outer
      (by
        simp only [hgraph, wirePairPrefix_wirePair]) hmm he hroute
    have hScard : S.card = gridSize := canonicalGrid_card outerBits _
    let b := hsAnswerBitBudget (List.ofFn outer).length scale d S.card
    let decodeAnswer := fun bits : Answer a =>
      Eq.mp (congrArg (fun N => Answer (hsAnswerBitBudget (List.ofFn outer).length scale d N)) hScard.symm)
        (Eq.mp (congrArg Answer hExact) (answerPrefix hwidth bits))
    let exactStrategy := fun i q => decodeAnswer (typed i q)
    let Prov := decodeBoundedHSProvers outerBits S d b (le_refl _) exactStrategy
    have hdegree : HSProversDegreeLE S d scale Prov :=
      decodeBoundedHSProvers_degreeLE outerBits S d scale b (le_refl _) exactStrategy
    have hVevent (R : RandTape r) :
        V.accepts () typed R ↔ hsFullAccepts J S E jSel Prov (decodeTape R) := by
      let exactTape := (fullMIPRandTapeEquiv (List.ofFn outer).length (mm+3) scale outerBits).symm (decodeTape R)
      have hsem := hsBooleanVerifier_accepts_iff (List.ofFn outer).length outerBits (fun _ : Unit => J)
        S E jSel d b (le_refl _) () exactStrategy exactTape
      simpa only [V,MIPVerifier.accepts,accept,hsBooleanVerifier,exactStrategy,decodeAnswer,
        exactTape,Equiv.apply_symm_apply] using hsem
    have hVprob : V.acceptanceProb () typed = hsFullAcceptanceProb J S E jSel Prov := by
      let coeffEquiv := fullMIPCoeffTapeEquiv (modulus (List.ofFn outer)) (List.ofFn outer).length (mm+3) scale
        (modulus_monic (List.ofFn outer))
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn outer)))
      have hlength : r = (List.ofFn outer).length * (3*(mm+3)+2+scale) := by
        simp only [r,List.length_ofFn]
      let tapeEq := Equiv.arrowCongr (finCongr hlength) (Equiv.refl Bool)
      let eTape := tapeEq.trans coeffEquiv
      have heq (R : RandTape r) : eTape R = decodeTape R := by
        apply congrArg coeffEquiv
        funext i
        apply congrArg R
        apply Fin.ext
        rfl
      exact Probability.eventProb_equiv
        eTape (fun R => V.accepts () typed R) (hsFullAccepts J S E jSel Prov)
        (fun R => by rw [heq]; exact hVevent R)
    refine ⟨Prov,hdegree,?_⟩
    rw [congrArg (fun n => Probability.eventProb (fun R : RandTape n =>
      sourceHSFullAcceptProgram C scale u
        (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
          (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true])) hr]
    apply Eq.trans ?_ hVprob
    apply congrArg (fun E : RandTape r → Prop => Probability.eventProb E)
    funext R
    exact propext (hword R)

/-- Completeness of `sourceHSFullAcceptProgram`: for a satisfiable 3SAT source there is a word
strategy accepted on every outer random tape. -/
theorem sourceHSFullAcceptProgram_completeness
    (C scale c₁ u : ℕ) (source : List Bool) (mm e : ℕ)
    [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e)
    (hscale : 2 ≤ scale)
    (hL : 2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hlarge : max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale + 9 + c₁ ≤ scale * u)
    (heUpper : e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1) :
    source ∈ frontierThreeSATLanguage →
      ∃ word : Fin 3 → List Bool → Answer (sourceHSAnswerWidthProgram C scale u true source).length,
        ∀ R : RandTape (sourceHSOuterRandomRuler C scale u source).length,
          sourceHSFullAcceptProgram C scale u
            (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
              (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true] := by
  obtain ⟨inner,outer,hirr,horr,hgraph,hroot,_,_,_,hcomplete,_,_⟩ :=
    sourceHSWordProfiles_selected C scale c₁ u (5*(mm*e)) source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  intro hsat
  exact hcomplete ((mem_frontierThreeSATLanguage_iff_decode source).1 hsat)

/-- Claim 12 of TR00-061 for the source acceptance program. The constants `c₀`, `c₁` are chosen
before the source. Under the stated numerical side conditions on the parameters
(`mm`, `e` computed from `L = ⌈log₂ (C * |source|)⌉`, and `δ`), if the source is unsatisfiable
then every word strategy is accepted with probability at most
`δ + 4η/δ + 4·scale·N·d/(δ(q − N)) + scale·N/q`, where `q = 2 ^ (e * u)` is the outer field size,
`N = L ^ 3` the grid size and `d` the degree bound. -/

theorem sourceHSFullAcceptProgram_soundness :
    ∃ c₀ c₁ : ℕ, ∀ (C scale u : ℕ) (source : List Bool) (mm e : ℕ)
    [NeZero mm],
      mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))) →
      e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm →
      0 < e →
      0 < u →
      2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale →
      1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) →
      mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm →
      40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e) →
      2049 ≤ 2 ^ e →
      2 ≤ scale →
      2 ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) →
      max 12 (2 * (2066 + 1) * 2 ^ (scale + 1) + 2) ≤
      Nat.clog 2
        (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) →
      mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) →
      scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e →
      scale + 9 + c₁ ≤ scale * u →
      e ≤ scale * Nat.clog 2 (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) + 1 →
      let m := mm+3
      let q : ℕ := 2^(e*u)
      let N := (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))^3
      let d := 2067*(mm+2)*2^e+(mm+3)
      let η : ℝ := (max (2066*d) (d+2^e) : ℕ) / q
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (c₀ : ℝ)*d*((m : ℝ)/δ)^c₁ ≤ (q : ℝ) →
        (4 : ℝ)*(d+1) ≤ (δ/2)*(q : ℝ) →
        (q : ℝ)^((d+1)^m) *
          Real.exp (-((δ/2)/2*(q : ℝ)^m)*(Real.log ((δ/2)*(q : ℝ)/2)-1)) < 1 →
        16*((d : ℝ)/(q : ℝ)) ≤ δ^2 →
        source ∉ frontierThreeSATLanguage →
        ∀ word : Fin 3 → List Bool → Answer (sourceHSAnswerWidthProgram C scale u true source).length,
          Probability.eventProb (fun R : RandTape (sourceHSOuterRandomRuler C scale u source).length =>
            sourceHSFullAcceptProgram C scale u
              (wirePair source (wirePair (List.ofFn R) (List.ofFn fun i : Fin 3 => List.ofFn (word i
                (sourceHSQuestionKeyProgram C scale u i (wirePair source (List.ofFn R))))).flatten)) = [true]) ≤
              δ+4*η/δ+4*((scale*N*d : ℕ) : ℝ)/(δ*((q : ℝ)-(N : ℝ)))+
                (scale : ℝ)*(N : ℝ)/(q : ℝ) := by
  classical
  obtain ⟨c₀,c₁,hsound⟩ := claim12_full_soundness
  refine ⟨c₀,c₁,?_⟩
  intro C scale u source mm e _ hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
    hmmLe heScale houterTarget heUpper m q N d η δ hδ hδ1 hfield hmean hunion hjohnson hreject word
  obtain ⟨inner,outer,hirr,horr,hgraph,hroot,_,_,_,_,hno,hprofile⟩ :=
    sourceHSWordProfiles_selected C scale c₁ u (5*(mm*e)) source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor hscale hL hlarge
      hmmLe heScale houterTarget heUpper
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  let : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  let : NeZero (mm*e) := ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  let : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  let : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  let innerCA := colorPsiCanonicalCA innerW
    (by simpa [innerW] using hcolor)
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
  let phi : PCP.SizedThreeSAT n :=
    ⟨PCP.DHK.EncodedThreeSAT.decode source, rfl⟩
  let T := frontierThreeSATColorTable phi (mm * e) hcapacity
  let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T
    (modulus innerW) (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
  let tag : Fin 4 → AdjoinRoot (modulus innerW) :=
    fun i => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)
  let I := colorAPPrimeInstance TH tag innerCA
    (AdjoinRoot.root (modulus innerW)) (5*(mm*e))
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  let gridSize := Nat.clog 2
    (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) ^ 3
  let S := canonicalGrid outerBits
    (by
      have hc := selectedHSGridCapacity
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)))
        scale c₁ e u hL hscale heScale houterTarget
      simpa [outerW] using hc.le)
  let E : Fin (gapPCSQueryCount (mm+2) (gridOf iota).card) ↪ (Fin scale → S) := canonicalGridTupleEmbedding outerBits
    (by
      have hc := selectedHSGridCapacity
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)))
        scale c₁ e u hL hscale heScale houterTarget
      simpa [outerW] using hc.le)
    (by
      have hc : (gridOf iota).card = 2 ^ e := by
        rw [card_gridOf]
        rw [← Fintype.card_congr
          (quotientCoeffEquiv (modulus innerW) innerW.length
            (modulus_monic innerW)
            (Polynomial.natDegree_eq_of_degree_eq_some
              (modulus_degree innerW)))]
        simp [innerW]
      rw [hc]
      exact selectedHSQueryCapacity
        (Nat.clog 2 (C * PCP.threeSATSize
          (PCP.DHK.EncodedThreeSAT.decode source)))
        scale 2066 mm e hL hscale hlarge hmmLe hroute)
  let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
    (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let pointIndex : (Fin (mm+2) → AdjoinRoot (modulus outerW)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outerW))^(mm+2)) := selectedPointEquiv outerBits
    (by rw [← Fintype.card_congr outerBits]; simp)
  let enum := canonicalPrimeGridEnum iota innerW.length innerBits
    (by rw [← Fintype.card_congr innerBits]; simp)
  let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
    fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
  let J := colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum
  let jSel := UniformConstraintSelector.dropHead
    (AdjoinRoot (modulus outerW)) (mm + 2) (tailEquiv := pointIndex)
  let F := AdjoinRoot (modulus outerW)
  have hcard : Fintype.card F = q := by
    rw [← Fintype.card_congr outerBits]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,outerW,List.length_ofFn,q]
  have hScard : S.card = N := canonicalGrid_card outerBits _
  have hS : S.card < Fintype.card F := by
    rw [hScard,hcard]
    exact selectedHSGridCapacity (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
      scale c₁ e u hL hscale heScale houterTarget
  have hnoJ : J.IsNo d η := hno (fun hsat => hreject
    ((mem_frontierThreeSATLanguage_iff_decode source).2 hsat))
  obtain ⟨Prov,hdeg,hprob⟩ := hprofile word
  change _ = hsFullAcceptanceProb J S E jSel Prov at hprob
  have hcount : ((degreeLEPolynomialFinset F m d).card : ℝ) ≤ (q : ℝ)^((d+1)^m) := by
    have hc := degreeLEPolynomialFinset_card_le_pow_box F m d
    have hc' : ((degreeLEPolynomialFinset F m d).card : ℝ) ≤
        (Fintype.card F : ℝ)^((d+1)^m) := by exact_mod_cast hc
    simpa only [hcard] using hc'
  have hunionF : ((degreeLEPolynomialFinset F m d).card : ℝ) *
      Real.exp (-((δ/2)/2*(Fintype.card F : ℝ)^m)*
        (Real.log ((δ/2)*(Fintype.card F : ℝ)/2)-1)) < 1 := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_right hcount (le_of_lt (Real.exp_pos _))).trans_lt hunion
  let : NeZero (Fintype.card F^(mm+2)) := ⟨pow_ne_zero _ Fintype.card_ne_zero⟩
  have hresult := hsound F (mm+3) _ _ _ scale d inferInstance J S E jSel η δ
    hδ hδ1 (by dsimp only [η]; positivity) (by omega) (by dsimp only [d]; positivity)
    (by simpa only [hcard] using hfield) (by simpa only [hcard] using hmean)
    hunionF (by simpa only [hcard] using hjohnson) hS hnoJ
    Prov.pointOracle Prov.planesOracle Prov.varietiesOracle hdeg.1 hdeg.2
  rw [hprob]
  unfold hsFullAcceptanceProb hsFullAccepts
  simpa only [hScard,hcard] using hresult

end PCP.HarshaSudan.BinaryPolynomial
