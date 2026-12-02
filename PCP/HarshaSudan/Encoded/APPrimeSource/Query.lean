import PCP.HarshaSudan.Encoded.APPrime.QueryDispatch

/-!
# Every source question decodes to the paper's query point

`sourceGapPCSQueryProgram_reflect`: for the fields selected from the encoded 3SAT source, every
question of the `AP'` verifier (Harsha–Sudan Definition 22) generated from the source (node,
matrix, update and unused query slots), at every outer point, decodes to the corresponding query
point of the constraint `C_x`. The proof dispatches on the query index and applies the
reflection lemmas for the node, matrix and update query programs.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

set_option linter.style.haveILetI false in
/-- With `mm` and `e` given by the source parameter formulas, there are irreducible inner and
outer moduli of lengths `e` and `e * u` and a root `beta` of the inner modulus in the outer field,
with `graphSourceSearchInput` returning exactly these words, such that for every `AP'` instance
`colorAPPrimeInstance TH tag CA _ L` over the inner field, every outer point rank `c`, every
query index `a` and every row, the row-th output word of `sourceGapPCSQueryProgram` decodes to
the row-th coordinate of `queryPoint … a` at the point of rank `c`. -/
theorem sourceGapPCSQueryProgram_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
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
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (wirePair source []) =
        wirePair (wirePair (wirePair outerW
          (wirePair beta (wirePair innerW (List.replicate mm false))))
          (wirePair [] (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source)),
      letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
      letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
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
      let enum := canonicalPrimeGridEnum iota innerW.length
        (quotientCoeffEquiv (modulus innerW) innerW.length
          (modulus_monic innerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
        (by simpa [innerW] using hinnerCard)
      let pointIndex := selectedPointEquiv
        (quotientCoeffEquiv (modulus outerW) outerW.length
          (modulus_monic outerW)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW)))
        (by simpa [outerW] using houterCard)
      ∀ {P : DeBruijnColorProblem}
        (TH : (Fin (mm + 1) → AdjoinRoot (modulus innerW)) →
          AdjoinRoot (modulus innerW))
        (tag : Fin 4 → AdjoinRoot (modulus innerW))
        (CA : ColorArithmetization P (AdjoinRoot (modulus innerW)))
        (L : ℕ)
        (c : Fin (Fintype.card (AdjoinRoot (modulus outerW)) ^ (mm + 2)))
        (a : QueryIdx (mm + 2) (gridOf iota).card)
        (row : Fin (mm + 3)),
        AdjoinRoot.mk (modulus outerW) (decode (frontierFieldSlot outerW.length
          (sourceGapPCSQueryProgram C scale u
            (wirePair source (wirePair (List.replicate c.val true)
              (List.replicate
                (queryIdxEquiv (mm + 2) (gridOf iota).card a).val false))))
          row.val)) =
        queryPoint (mm + 2) (gridOf iota).card
          (fun i => (AdjoinRoot.mk (modulus outerW) (decode beta)) ^ (i.val + 1))
          (fun l => (enum l : AdjoinRoot (modulus outerW)))
          (apPrimeQueryRhoHat iota
            (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus innerW)) L))
          (pointIndex.symm c) a row := by
  classical
  obtain ⟨inner, outer, hirr, horr, hroot, _, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  letI : Fact (Irreducible (modulus (List.ofFn inner))) := ⟨hirr⟩
  letI : Fact (Irreducible (modulus (List.ofFn outer))) := ⟨horr⟩
  letI : Fintype (AdjoinRoot (modulus (List.ofFn inner))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).basis
  letI : Fintype (AdjoinRoot (modulus (List.ofFn outer))) :=
    Module.fintypeOfFintype
      (AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).basis
  letI : DecidableEq (AdjoinRoot (modulus (List.ofFn inner))) := Classical.decEq _
  letI : DecidableEq (AdjoinRoot (modulus (List.ofFn outer))) := Classical.decEq _
  have hinnerRank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn inner))) = (List.ofFn inner).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn inner)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn inner))]
  have houterRank : Module.finrank (ZMod 2)
      (AdjoinRoot (modulus (List.ofFn outer))) = (List.ofFn outer).length := by
    rw [(AdjoinRoot.powerBasis (modulus_monic (List.ofFn outer)).ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,
      Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree (List.ofFn outer))]
  have hinnerCard : Fintype.card (AdjoinRoot (modulus (List.ofFn inner))) =
      2 ^ e := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hinnerRank]
    simp
  have houterCard : Fintype.card (AdjoinRoot (modulus (List.ofFn outer))) =
      2 ^ (e * u) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), houterRank]
    simp
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, hinnerCard, houterCard, ?_⟩
  intro iota enum pointIndex P TH tag CA L c a row
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let qOuter := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))
  have houterCap : 2 ^ outerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hc := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      outerW, List.length_ofFn] using hc
  have hqOuter : qOuter.length = 2 ^ outerW.length := by
    change (orderRulerProgram
      (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))).length = _
    rw [orderRulerProgram_replicate outerW
      (sourceOuterCapProgram C scale u source) houterCap]
    simp
  have hinnerCap : 2 ^ innerW.length ≤ 2 ^ outerW.length := by
    have hexp : e ≤ e * u := by
      simpa using Nat.mul_le_mul_left e hupos
    simpa [innerW, outerW] using
      Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hexp
  have hinnerCard' : Fintype.card (AdjoinRoot (modulus innerW)) =
      2 ^ innerW.length := by
    simpa [innerW] using hinnerCard
  have houterCard' : Fintype.card (AdjoinRoot (modulus outerW)) =
      2 ^ outerW.length := by
    simpa [outerW] using houterCard
  have houterPos : 0 < outerW.length := by
    simp [outerW, Nat.mul_pos hepos hupos]
  have hgridCard : (gridOf iota).card = 2 ^ e := by
    rw [card_gridOf, hinnerCard]
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  cases a with
  | inl j =>
      have href := selectedNodeQueryProgram_reflect outerW beta qOuter
        houterCard' hqOuter houterPos (mm + 2) (gridOf iota).card
        (fun l => (enum l : AdjoinRoot (modulus outerW)))
        (apPrimeQueryRhoHat iota
          (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus innerW)) L))
        c j row
      simp only [queryIdxEquiv_node]
      erw [sourceGapPCSQueryProgram_node C scale u source
        (List.replicate c.val true) mm hmm j]
      simp only [sourceNodeQueryProgram,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair, hgraph]
      rw [hdim]
      exact href
  | inr a =>
      cases a with
      | inl k =>
          have href := selectedMatrixQueryProgram_reflect k innerW outerW beta
            mm hroot TH tag CA L houterCard' qOuter hqOuter c
            (gridOf iota).card
            (fun l => (enum l : AdjoinRoot (modulus outerW))) row
          simp only [queryIdxEquiv_matrix]
          erw [sourceGapPCSQueryProgram_matrix C scale u source
            (List.replicate c.val true) mm hmm k]
          simp only [sourceMatrixQueryProgram,
            wirePairPrefix_wirePair, wirePairSuffix_wirePair,
            hgraph]
          exact href
      | inr a =>
          cases a with
          | inl jl =>
              rcases jl with ⟨j, l⟩
              let lE : Fin (2 ^ e) := Fin.cast hgridCard l
              have href := selectedUpdateQueryPoint_reflect innerW outerW beta
                (mm + 2) qOuter hinnerCard' houterCard'
                (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
                (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
                houterPos hqOuter hinnerCap hroot
                (apPrimeQueryRhoHat iota
                  (colorAPPrimeInstance TH tag CA
                    (AdjoinRoot.root (modulus innerW)) L)) c j l row
              have hindex :
                  (queryIdxEquiv (mm + 2) (gridOf iota).card
                    (Sum.inr (Sum.inr (Sum.inl (j, l))))).val =
                    mm + 4 + 6 + (lE.val + 2 ^ e * j.val) := by
                rw [queryIdxEquiv_update]
                simp only [hgridCard, lE, Fin.val_cast]
              rw [hindex]
              erw [sourceGapPCSQueryProgram_update C scale u source
                (List.replicate c.val true) mm e hmm he hepos hupos
                hroute hQ hpad j lE]
              simp only [sourceUpdateQueryProgram,
                wirePairPrefix_wirePair, wirePairSuffix_wirePair,
                hgraph]
              rw [hdim]
              exact href
          | inr unitVal =>
              cases unitVal
              let j0 : Fin (mm + 4) := ⟨0, by omega⟩
              have href := selectedNodeQueryProgram_reflect outerW beta qOuter
                houterCard' hqOuter houterPos (mm + 2) (gridOf iota).card
                (fun l => (enum l : AdjoinRoot (modulus outerW)))
                (apPrimeQueryRhoHat iota
                  (colorAPPrimeInstance TH tag CA
                    (AdjoinRoot.root (modulus innerW)) L))
                c j0 row
              have hindex :
                  (queryIdxEquiv (mm + 2) (gridOf iota).card
                    (Sum.inr (Sum.inr (Sum.inr ())))).val =
                    mm + 4 + 6 + (mm + 2) * 2 ^ e := by
                rw [queryIdxEquiv_unused]
                simp only [hgridCard]
              rw [hindex]
              erw [sourceGapPCSQueryProgram_unused C scale u source
                (List.replicate c.val true) mm e hmm he hepos hupos
                hroute hQ hpad]
              simp only [sourceNodeQueryProgram,
                wirePairPrefix_wirePair, wirePairSuffix_wirePair,
                hgraph]
              rw [hdim]
              exact href

end BinaryPolynomial
end
end PCP.HarshaSudan
