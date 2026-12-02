import PCP.HarshaSudan.Lemma4
import PCP.HarshaSudan.AP.FrontierHardness
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedCapacity
import PCP.HarshaSudan.Encoded.APPrimeSource.AcceptanceSelected
import PCP.HarshaSudan.Encoded.Graph.SourceSearch

/-!
# Completeness and soundness of the source-selected `GapPCS` instance

`sourceColorPsiGapPCSInstance_correct` combines Proposition 23 (3SAT reduces to `AP′`, via
`exists_frontierAPPrime_reduction`) with Proposition 30 (`AP′` reduces to `GapPCS`, via
`apPrimeProp30_completeness` and `apPrimeProp30_soundness`) on the binary fields selected by the
encoded 3SAT source, for the instance `colorPsiGapPCSInstance` with the explicit `ψ` circuit.  The
degree bound `d` and the soundness bound `η` are explicit in the source parameters.
-/

namespace PCP.HarshaSudan.BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

attribute [local irreducible] graphSourceSearchInput colorPsiGapPCSInstance colorAPPrimeInstance
  sourceHSControlProgram

/-- Propositions 23 and 30 on the source-selected fields.  Let the fields be those selected by
`graphSourceSearchInput` (`hgraph`), with the block-schedule hypotheses on the source.  Then, with
`d = 2067·(mm+2)·2^e + (mm+3)` and `η = max(2066·d, d + 2^e) / 2^(e·u)`, for every enumeration of
the points and of the grid: if the 3SAT formula `φ` decoded from the source is satisfiable, the
instance `colorPsiGapPCSInstance … I …` is a YES instance with degree `d`; if `φ` is
unsatisfiable, it is a NO instance with degree `d` and soundness `η`. -/
theorem sourceColorPsiGapPCSInstance_correct
    (C scale c₁ u : ℕ) (source : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
      (scale * Nat.clog 2 (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm-1))/mm)
    (hepos : 0 < e)
    (hroute : 2^e ≤ 2^(scale+1) *
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))^scale)
    (hpad : mm*e < Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2^(mm*e))
    (hcolor : 2049 ≤ 2^e) (hscale : 2 ≤ scale)
    (hlarge : max 12 (2*(2066+1)*2^(scale+1)+2) ≤
      Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (hmmLe : mm ≤ Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))
    (heScale : scale * Nat.clog 2
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))) ≤ e)
    (houterTarget : scale+9+c₁ ≤ scale*u)
    (inner : Fin e → Bool) (outer : Fin (e*u) → Bool)
    [Fact (Irreducible (modulus (List.ofFn inner)))]
    [Fact (Irreducible (modulus (List.ofFn outer)))]
    [Fintype (AdjoinRoot (modulus (List.ofFn inner)))]
    [Fintype (AdjoinRoot (modulus (List.ofFn outer)))]
    (hgraph : graphSourceSearchInput C scale u (wirePair source []) =
      wirePair (wirePair (wirePair (List.ofFn outer) (wirePair
        (rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner)) (sourceOuterCapProgram C scale u source)))
        (wirePair (List.ofFn inner) (List.replicate mm false))))
        (wirePair [] (List.replicate (5*(mm*e)) false))) (graphSourceFuelProgram C source))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus (List.ofFn outer)) (decode
        (rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner)) (sourceOuterCapProgram C scale u source)))))
      (modulus (List.ofFn inner)) = 0) :
    let innerW := List.ofFn inner
    let outerW := List.ofFn outer
    let beta := rootSearchProgram (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
    let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
      (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
    let innerCA := colorPsiCanonicalCA innerW (by simpa [innerW] using hcolor)
      (modulus_monic innerW) (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    let n := PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)
    let phi : PCP.SizedThreeSAT n := ⟨PCP.DHK.EncodedThreeSAT.decode source,rfl⟩
    letI : NeZero (mm*e) := ⟨Nat.mul_ne_zero (NeZero.ne mm) (Nat.ne_of_gt hepos)⟩
    let T := frontierThreeSATColorTable phi (mm*e) hcapacity
    let TH := colorAPPrimeSourceTable booleanRuleColorProblem none T (modulus innerW)
      (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA
    let tag : Fin 4 → AdjoinRoot (modulus innerW) := fun i => (AdjoinRoot.root (modulus innerW))^(i.val+1)
    let I := colorAPPrimeInstance TH tag innerCA (AdjoinRoot.root (modulus innerW)) (5*(mm*e))
    let fs : Fin (mm+4) → AdjoinRoot (modulus outerW) :=
      fun i => (AdjoinRoot.mk (modulus outerW) (decode beta))^(i.val+1)
    let d := 2067*(mm+2)*2^e+(mm+3)
    let η : ℝ := (max (2066*d) (d+2^e) : ℕ) / (2^(e*u) : ℕ)
    ∀ (pointIndex : (Fin (mm+2) → AdjoinRoot (modulus outerW)) ≃
        Fin (Fintype.card (AdjoinRoot (modulus outerW))^(mm+2)))
      (enum : Fin (gridOf iota).card ≃ gridOf iota),
      (PCP.sizedThreeSATSatisfiable phi →
        (colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).IsYes d) ∧
      (¬ PCP.sizedThreeSATSatisfiable phi →
        (colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).IsNo d η) := by
  classical
  intro innerW outerW beta iota innerCA n phi T TH tag I fs d η pointIndex enum
  let : NeZero e := ⟨Nat.ne_of_gt hepos⟩
  let L := Nat.clog 2 (C*n)
  have hL : 16 ≤ L := by
    have hcoef := (Nat.le_max_right _ _).trans hlarge
    have hpow : 1 ≤ 2^(scale+1) := Nat.one_le_pow _ _ (by decide)
    dsimp only [L,n]
    nlinarith
  have he2 : 2*Nat.clog 2 L ≤ e :=
    (Nat.mul_le_mul_right _ hscale).trans heScale
  have hmargin := primitiveMargin_of_routeBounds hL hpad hmmLe he2
  have hsearch := encodedPrimitiveModulusSourceSearch_reflect C scale source mm e hmm he hepos hroute
  obtain ⟨bits,hbits,_,_,_,_,horder⟩ := primitiveModulusSearch_spec e hepos
  have heSrc : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
    rw [sourceEProgram_length,sourceSizeRuler_length,← hmm,he]
  have hinner := congrArg (fun w => wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix w))))) hgraph
  simp only [wirePairPrefix_wirePair,wirePairSuffix_wirePair] at hinner
  rw [graphSourceSearchInput_eq_pair] at hinner
  simp only [wirePairPrefix_wirePair,wirePairSuffix_wirePair,heSrc,hsearch,hbits,Option.getD_some,
    primitiveModulusWord,List.take_append_of_le_length,List.length_ofFn,le_refl] at hinner
  rw [List.take_of_length_le (by simp)] at hinner
  have hmod : modulus innerW = primitiveModulusCandidate e bits := by
    rw [show innerW = List.ofFn bits from hinner.symm,modulus_ofFn_eq_candidate]
  have horder' : orderOf (AdjoinRoot.root (modulus innerW)) = 2^e-1 := by
    have hordEq := congrArg (fun p : Polynomial (ZMod 2) =>
      @orderOf (AdjoinRoot p) (AdjoinRoot.instCommRing p).toMonoid (AdjoinRoot.root p)) hmod
    exact hordEq.trans horder
  have hord : 5*(mm*e) < orderOf (AdjoinRoot.root (modulus innerW)) := by
    rw [horder']
    exact hmargin
  have htag : Function.Injective tag := selectedFirstRow_tag_injective innerW
    (by simpa [innerW] using selectedFirstRow_e6 e hcolor)
  have hn : 2 ≤ n := by
    dsimp only [n]
    unfold PCP.DHK.EncodedThreeSAT.decode
    cases hd : frontierCNFParse source with
    | none => decide
    | some clauses =>
      simp only [PCP.threeSATSize, PCP.DHK.EncodedThreeSAT.parsedFormula, List.length_cons,
        List.length_map]
      omega
  have hIff : PCP.sizedThreeSATSatisfiable phi ↔ I.Accepts := by
    have hred := exists_frontierAPPrime_reduction n hn phi mm e inferInstance inferInstance inferInstance
      hcapacity (modulus innerW) (modulus_monic innerW) Fact.out
      (by simpa [innerW] using (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))
      hord (AdjoinRoot (modulus innerW)) (RingHom.id _) innerCA tag htag
    dsimp only at hred
    simpa only [I,TH,T,RingHom.id_apply] using hred.2
  have hrootImage : iota (AdjoinRoot.root (modulus innerW)) =
      AdjoinRoot.mk (modulus outerW) (decode beta) := by
    exact AdjoinRoot.liftAlgHom_root (modulus innerW)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
      (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot
  have hfs : Function.Injective fs := by
    intro i j hij
    have hwidth : mm+4 ≤ 5*(mm*e) := by
      have hm := Nat.pos_of_ne_zero (NeZero.ne mm)
      nlinarith
    have hi : i.val+1 < orderOf (AdjoinRoot.root (modulus innerW)) := by omega
    have hj : j.val+1 < orderOf (AdjoinRoot.root (modulus innerW)) := by omega
    have hp : (AdjoinRoot.root (modulus innerW))^(i.val+1) =
        (AdjoinRoot.root (modulus innerW))^(j.val+1) := by
      apply iota.injective
      simpa only [map_pow,hrootImage] using hij
    exact Fin.ext (by have := pow_injOn_Iio_orderOf hi hj hp; omega)
  let innerBits := quotientCoeffEquiv (modulus innerW) innerW.length
    (modulus_monic innerW) (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW) (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  have hinnerCard : Fintype.card (AdjoinRoot (modulus innerW)) = 2^e := by
    rw [← Fintype.card_congr innerBits]
    simp [innerW]
  have houterCard : Fintype.card (AdjoinRoot (modulus outerW)) = 2^(e*u) := by
    rw [← Fintype.card_congr outerBits]
    simp [outerW]
  have hdegree : apPrimeBundleDegree I = 2067*(mm+2)*2^e+(mm+3) := by
    rw [colorAPPrimeBundle_degree_exact,hinnerCard]
  have hdb := routeBundleDegree_le_budget L scale 2066 2066 mm (2^e)
    hlarge (by decide) hmmLe hroute
  have houterPower : L^(scale+9+c₁) ≤ 2^(e*u) := by
    calc
      L^(scale+9+c₁) ≤ (2^Nat.clog 2 L)^(scale+9+c₁) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) L) _
      _ = 2^(Nat.clog 2 L * (scale+9+c₁)) := by rw [pow_mul]
      _ ≤ 2^(e*u) := Nat.pow_le_pow_right (by decide) (by
        calc
          Nat.clog 2 L * (scale+9+c₁) ≤ Nat.clog 2 L * (scale*u) :=
            Nat.mul_le_mul_left _ houterTarget
          _ = (scale*Nat.clog 2 L)*u := by ring
          _ ≤ e*u := Nat.mul_le_mul_right u heScale)
  have hfield : 2067*(mm+2)*2^e+(mm+3) < Fintype.card (AdjoinRoot (modulus outerW)) := by
    rw [houterCard]
    exact hdb.trans_lt ((Nat.pow_lt_pow_right (by omega : 2 ≤ L) (by omega)).trans_le houterPower)
  have hq : (I.psiDeg+1)*(mm+2)*Fintype.card (AdjoinRoot (modulus innerW)) <
      Fintype.card (AdjoinRoot (modulus outerW)) := by
    have hd : (I.psiDeg+1)*(mm+2)*Fintype.card (AdjoinRoot (modulus innerW)) + (mm+3) =
        2067*(mm+2)*2^e+(mm+3) := hdegree
    omega
  have hwire (P : MvPolynomial (Fin (mm+3)) (AdjoinRoot (modulus outerW)))
      (j : Fin (Fintype.card (AdjoinRoot (modulus outerW))^(mm+2))) :
      (colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).SatisfiesAt P j ↔
        (apPrimeGapPCSInstance iota I fs pointIndex enum).SatisfiesAt P j := by
    have hx : (colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).x =
        (apPrimeGapPCSInstance iota I fs pointIndex enum).x := by
      simp only [colorPsiGapPCSInstance,apPrimeGapPCSInstance]
    change ((colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).A j).eval
      (fun i => MvPolynomial.eval ((colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).x j i) P) = 0 ↔ _
    rw [hx]
    exact colorPsiGapPCSInstance_wire_iff innerW outerW beta
      (by simpa [innerW] using selectedFirstRow_e12 e hcolor)
      (by simpa [innerW] using hcolor) (modulus_monic innerW)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
      htag hroot TH (AdjoinRoot.root (modulus innerW)) (5*(mm*e)) fs pointIndex enum j
      (fun i => MvPolynomial.eval ((apPrimeGapPCSInstance iota I fs pointIndex enum).x j i) P)
  constructor
  · intro hsat
    obtain ⟨P,hdeg,hvalid⟩ := apPrimeProp30_completeness iota I fs pointIndex hfs hq (hIff.mp hsat) enum
    exact ⟨P,by simpa only [hdegree] using hdeg,fun j => (hwire P j).2 (hvalid j)⟩
  · intro hno P hp
    have hprob : (colorPsiGapPCSInstance innerW outerW beta iota I fs pointIndex enum).satisfiedFraction P =
        (apPrimeGapPCSInstance iota I fs pointIndex enum).satisfiedFraction P := by
      unfold GapPCSInstance.satisfiedFraction
      apply congrArg (fun E : Fin (Fintype.card (AdjoinRoot (modulus outerW))^(mm+2)) → Prop =>
        Probability.eventProb E)
      funext j
      exact propext (hwire P j)
    rw [hprob]
    by_contra hgt
    push Not at hgt
    have hHF : Fintype.card (AdjoinRoot (modulus innerW)) <
        Fintype.card (AdjoinRoot (modulus outerW)) := by
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hq
    have hmh : (mm+2)*Fintype.card (AdjoinRoot (modulus innerW)) ≤ d := by
      have hd : (I.psiDeg+1)*(mm+2)*Fintype.card (AdjoinRoot (modulus innerW)) + (mm+3) = d := hdegree
      have hmul := Nat.mul_le_mul_right ((mm+2)*Fintype.card (AdjoinRoot (modulus innerW)))
        (show 1 ≤ I.psiDeg+1 by omega)
      nlinarith
    have hthreshold : apPrimeUniformThreshold I d = max (2066*d) (d+2^e) := by
      simp only [apPrimeUniformThreshold,I,colorAPPrimeInstance,innerCA,colorPsiCanonicalCA_degree_exact,hinnerCard]
    have hε : ((apPrimeUniformThreshold I d : ℕ) : ℝ) /
        (Fintype.card (AdjoinRoot (modulus outerW)) : ℝ) ≤ η := by
      rw [hthreshold,houterCard]
    have hover := apPrimeProp30_soundness iota I fs pointIndex hHF d hmh η hε P hp enum hgt
    have hacc : I.Accepts :=
      colorAPPrimeInstance_accepts_of_acceptsOver iota tag htag innerCA TH
        (AdjoinRoot.root (modulus innerW)) (5*(mm*e)) hover
    exact hno (hIff.mpr hacc)

end PCP.HarshaSudan.BinaryPolynomial
