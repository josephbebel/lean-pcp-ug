import PCP.HarshaSudan.Encoded.Composition.Questions
import PCP.HarshaSudan.Encoded.VerifierSource.VarietyKeySemantic

/-!
# Composed question codes from the source question keys

The composed verifier addresses its proof by the codes of its questions, and the block questions
contain outer-question keys computed from the source by `sourceHSQuestionKeyProgram`.
`sourceComposedQuestionBits_selected` shows that these codes collide exactly when the composed
questions built from the Harsha–Sudan outer questions `hsFullQuestions` are equal. The binary
fields, the root `beta`, the grid and the constraint data are the ones the source search finds
(`sourceHSVarietyKeyProgram_selected`); the theorem asserts their existence rather than taking
them as hypotheses.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open PCP.HarshaSudan Polynomial PCP.HarshaSudan.AroraSudan PCP.HarshaSudan.AroraSafra

/-- Under the parameter conditions on `C`, `scale`, `u`, `mm` and `e`, there are irreducible
binary moduli `inner` (degree `e`) and `outer` (degree `e u`) and a root `beta`, all found by the
source search (`graphSourceSearchInput`), together with the field-size, root and capacity facts,
such that for every composed verifier and every two samples `s, s'` and question indices `i, j`:
the codes of the `i`-th and `j`-th composed questions built from the source's question keys are
equal exactly when the composed questions built from the outer questions `hsFullQuestions` of the
Harsha–Sudan instance are equal. -/
theorem sourceComposedQuestionBits_selected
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
    (hcolor : 2049 ≤ 2 ^ e) (hscale : 2 ≤ scale)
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
        (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source []) =
        UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePair outerW (UniqueGames.DKKMS.wirePair beta
          (UniqueGames.DKKMS.wirePair innerW (List.replicate mm false))))
          (UniqueGames.DKKMS.wirePair [] (List.replicate (5 * (mm * e)) false)))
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
      letI : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
      letI : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
      ∃ hroot : Polynomial.aeval
        (AdjoinRoot.mk (modulus outerW) (decode beta)) (modulus innerW) = 0,
      ∃ hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) = 2 ^ e,
      ∃ houterCard : Fintype.card (AdjoinRoot (modulus outerW)) = 2 ^ (e * u),
      let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
        (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
      let ctrl := sourceHSControlProgram C scale source
      let N := (UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix ctrl)).length
      let k := gapPCSQueryCount (mm + 2) (gridOf iota).card
      ∃ hcap : N ≤ 2 ^ outerW.length,
      ∃ hk : k ≤ N ^ scale,
      let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
        (modulus_monic outerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
      let S := canonicalGrid outerBits hcap
      let E := canonicalGridTupleEmbedding outerBits hcap hk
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
      let fs : Fin (mm + 4) → AdjoinRoot (modulus outerW) :=
        fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1)
      let pointIndex := selectedPointEquiv outerBits
        (by simpa [outerW] using houterCard)
      let enum := canonicalPrimeGridEnum iota innerW.length
        (quotientCoeffEquiv (modulus innerW) innerW.length
          (modulus_monic innerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
        (by simpa [innerW] using hinnerCard)
      let J := colorPsiGapPCSInstance innerW outerW beta iota I fs
        pointIndex enum
      let rr := (e*u)*(3*(mm+3)+2+scale)
      let jSel := UniformConstraintSelector.dropHead (AdjoinRoot (modulus outerW)) (mm+2)
        (tailEquiv := pointIndex)
      let question := fun R : RandTape rr =>
        hsFullQuestions J S E jSel (fullMIPCoeffTapeEquiv (modulus outerW) outerW.length
          (mm+3) scale (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
          (fun t => R ⟨t.val,by simpa [outerW,rr] using t.isLt⟩))
      ∀ (q m r₂ : ℕ) [Fact q.Prime] (Stmt : Type)
        (V : CircuitVerifier (ZMod q) Stmt m 5 r₂) (rho : BlockProjection (ZMod q) m 3)
        (circuit : RandTape rr → Stmt) (s s' : ComposedSample (ZMod q) m rr r₂ 3 5)
        (i j : Fin 6) (qword : List Bool),
        UniqueGames.DKKMS.wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho
            (fun R i => sourceHSQuestionKeyProgram C scale u i (UniqueGames.DKKMS.wirePair source (List.ofFn R))) circuit s i)) =
          UniqueGames.DKKMS.wirePair qword (primeComposedQuestionBits id (composedQuestionAt V rho
            (fun R i => sourceHSQuestionKeyProgram C scale u i (UniqueGames.DKKMS.wirePair source (List.ofFn R))) circuit s' j)) ↔
          composedQuestionAt V rho question circuit s i = composedQuestionAt V rho question circuit s' j := by
  classical
  obtain ⟨inner,outer,hirr,horr,hgraph,hroot,hinnerCard,houterCard,hcap,hk,hdata⟩ :=
    sourceHSVarietyKeyProgram_selected C scale c₁ u L source mm e hmm he hepos hupos hroute
      hQ hpad hcapacity hcolor hscale hL hlarge hmmLe heScale houterTarget heUpper
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  let : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  let : NeZero (mm*e) := ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
  let : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  let : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  let : DecidableEq (AdjoinRoot (modulus innerW)) := Classical.decEq _
  let : DecidableEq (AdjoinRoot (modulus outerW)) := Classical.decEq _
  refine ⟨inner,outer,hirr,horr,hgraph,hroot,hinnerCard,houterCard,hcap,hk,?_⟩
  dsimp only at hdata ⊢
  intro q m r₂ hq Stmt V rho circuit s s' i j qword
  let : Fact q.Prime := hq
  exact primeComposedQuestionBits_composed_eq_iff V rho
    (fun R i => sourceHSQuestionKeyProgram C scale u i (UniqueGames.DKKMS.wirePair source (List.ofFn R))) _
    hdata.2.2 circuit s s' i j qword

end PCP.HarshaSudan.BinaryPolynomial
