import PCP.HarshaSudan.Encoded.APPrimeSource.Acceptance
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.MIP.TapeSlot
import PCP.HarshaSudan.Encoded.APPrime.WeightedScanSelected

/-!
# The first evolution rule at source-selected fields

`sourceFirstEvolutionProgram_selected_reflect`: on the inner and outer binary fields and the root
selected by the encoded 3SAT source, `sourceFirstEvolutionProgram` accepts exactly when the first
evolution equation of the `AP′` instance (from Lemma 26) holds at the selected point:
node answer `1` equals `ψ̂(T̂(x), a₀, …, a₄, ρ̂_last(x))`, where `a₀, …, a₄` are the answers to
matrix questions `0`–`4`.  The helper lemmas compute each of these inputs: the tag powers of the
root are distinct, `ρ̂_last(x)` is the last coordinate of `x`, and `T̂` is the grid interpolation
of the theorem-color table.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

/-- For a modulus of degree at least `6`, the four powers `r, r², r³, r⁴` of the root are
distinct. -/
theorem selectedFirstRow_tag_injective (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    (he : 6 ≤ lower.length) :
    Function.Injective
      (fun i : Fin 4 => (AdjoinRoot.root (modulus lower)) ^ (i.val + 1)) := by
  intro i j hij
  let b := AdjoinRoot.powerBasis (modulus_monic lower).ne_zero
  have hdeg : (modulus lower).natDegree = lower.length :=
    Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)
  have hi : i.val + 1 < (modulus lower).natDegree := by rw [hdeg]; omega
  have hj : j.val + 1 < (modulus lower).natDegree := by rw [hdeg]; omega
  have hbi : b.basis ⟨i.val + 1, hi⟩ =
      (AdjoinRoot.root (modulus lower)) ^ (i.val + 1) := by
    simp [b]
  have hbj : b.basis ⟨j.val + 1, hj⟩ =
      (AdjoinRoot.root (modulus lower)) ^ (j.val + 1) := by
    simp [b]
  have hindex : (⟨i.val + 1, hi⟩ : Fin (modulus lower).natDegree) =
      ⟨j.val + 1, hj⟩ := b.basis.injective (hbi.trans (hij.trans hbj.symm))
  apply Fin.ext
  have hv := congrArg Fin.val hindex
  dsimp at hv
  omega

theorem selectedFirstRow_e6 (e : ℕ) (hcolor : 2049 ≤ 2 ^ e) : 6 ≤ e := by
  by_contra h
  have he : e ≤ 5 := by omega
  have hp : 2 ^ e ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) he
  norm_num at hp
  omega

theorem selectedFirstRow_e12 (e : ℕ) (hcolor : 2049 ≤ 2 ^ e) : 12 ≤ e := by
  by_contra h
  have he : e ≤ 11 := by omega
  have hp : 2 ^ e ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) he
  norm_num at hp
  omega

theorem selectedFirstRow_tagWord {F : Type*} [Fintype F]
    {E mm : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (lower q : List Bool) (hlower : lower.length = E)
    (hq : q.length = 2 ^ E)
    (j : Fin (Fintype.card F ^ (mm + 2))) :
    tapeFieldSlotProgram (wirePair (List.replicate lower.length false)
      (wirePair (List.replicate mm false ++ [false])
        (selectedPointVectorProgram
          (wirePair (wirePair lower (wirePair q (List.replicate j.val true)))
            (List.replicate (mm + 2) false))))) =
      List.ofFn (fieldBits.symm
        ((selectedPointEquiv fieldBits hcard).symm j (Fin.last (mm + 1)))) := by
  have hindex : List.replicate mm false ++ [false] =
      List.replicate (mm + 1) false := by
    rw [List.replicate_add]
    rfl
  rw [hindex]
  simp only [tapeFieldSlotProgram_eq_wire,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate]
  rw [Nat.mul_comm (mm + 1) lower.length]
  exact selectedPointVectorProgram_reflect_wire fieldBits hcard lower q
    hlower hq j (Fin.last (mm + 1))

theorem selectedFirstRow_selectedCoefficientPoint {F : Type*} [Fintype F]
    {E m : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (j : Fin ((2 ^ E) ^ m)) :
    (selectedPointEquiv fieldBits hcard).symm
      (Fin.cast (by rw [hcard]) j) =
      (coefficientPointEquiv fieldBits).symm j := by
  simp [selectedPointEquiv]

theorem selectedFirstRow_tagValue (lower q : List Bool)
    [Fintype (AdjoinRoot (modulus lower))]
    (hq : q.length = 2 ^ lower.length) (mm : ℕ)
    (j : Fin ((2 ^ lower.length) ^ (mm + 2))) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    AdjoinRoot.mk (modulus lower) (decode (tapeFieldSlotProgram
      (wirePair (List.replicate lower.length false)
        (wirePair (List.replicate mm false ++ [false])
          (selectedPointVectorProgram
            (wirePair (wirePair lower (wirePair q (List.replicate j.val true)))
              (List.replicate (mm + 2) false))))))) =
      (coefficientPointEquiv bits).symm j (Fin.last (mm + 1)) := by
  let bits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  have hcard : Fintype.card (AdjoinRoot (modulus lower)) =
      2 ^ lower.length := by
    rw [← Fintype.card_congr bits]
    simp
  let jr : Fin (Fintype.card (AdjoinRoot (modulus lower)) ^ (mm + 2)) :=
    Fin.cast (by rw [hcard]) j
  have hword := selectedFirstRow_tagWord bits hcard lower q rfl hq jr
  have hpoint := selectedFirstRow_selectedCoefficientPoint bits hcard j
  simp only [jr, Fin.val_cast] at hword
  dsimp only
  rw [hword]
  change bits (bits.symm ((selectedPointEquiv bits hcard).symm jr
    (Fin.last (mm + 1)))) = _
  rw [Equiv.apply_symm_apply]
  rw [hpoint]


end BinaryPolynomial
end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section

open scoped BigOperators

/-- When `ρ_last` is the tag projection `rhoTag`, `ρ̂_last(x)` is the last coordinate of `x`. -/
theorem selectedFirstRow_rhoLast {H F : Type*} [Field H] [Fintype H]
    [DecidableEq H] [Field F] [DecidableEq F]
    (mm : ℕ) (ι : H →+* F) (I : APPrimeInstance H (mm + 1))
    (hrho : I.rhoLast = rhoTag H mm)
    (x : Fin (mm + 2) → F) :
    MvPolynomial.eval x (apPrimeRhoLastHat ι I) =
      x (Fin.last (mm + 1)) := by
  simp [apPrimeRhoLastHat, hrho, rhoTag, Finset.sum_ite_eq']

/-- The interpolated value `T̂` of the color instance is the grid interpolation of `ι ∘ T_H`,
with the last coordinate dropped. -/
theorem selectedFirstRow_that {P : DeBruijnColorProblem} {H F : Type*}
    [Field H] [Fintype H] [DecidableEq H]
    [Field F] [DecidableEq F]
    (mm : ℕ) (ι : H →+* F)
    (TH : (Fin (mm + 1) → H) → H) (tag : Fin 4 → H)
    (CA : ColorArithmetization P H) (α : H) (L : ℕ) :
    apPrimeThat ι (colorAPPrimeInstance TH tag CA α L) =
      gridExtend ι (fun a => ι (TH (fun i => a i.castSucc))) := by
  simp [apPrimeThat, colorAPPrimeInstance, rhoProj_mulVec]

end
end PCP.HarshaSudan

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS Polynomial

set_option linter.style.haveILetI false in
/-- Lemma 26's first evolution equation at the source-selected point and answer tape.  Under the
block schedule there are irreducible moduli and a root `beta`, as selected by
`graphSourceSearchInput`, such that for every point rank and answer tape,
`sourceFirstEvolutionProgram` accepts iff node answer `1` equals
`ψ̂(T̂(x), a₀, …, a₄, ρ̂_last(x))`, with `a_j` the answer to matrix question `j`.  The answer to
matrix question `5` is not an input of `ψ`. -/
theorem sourceFirstEvolutionProgram_selected_reflect (C scale u L : ℕ)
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
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      ∃ hirr : Irreducible (modulus (List.ofFn inner)),
      ∃ horr : Irreducible (modulus (List.ofFn outer)),
      let innerW := List.ofFn inner
      let outerW := List.ofFn outer
      let beta := rootSearchProgram
        (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
      ∃ (_ : graphSourceSearchInput C scale u (wirePair source []) =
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
      ∀ pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2)),
        ∀ answers : RandTape
          (outerW.length * gapPCSQueryCount (mm + 2) (gridOf iota).card), ∀ frontier : Bool,
          let x := (coefficientPointEquiv outerBits).symm
            (Fin.cast (by simp [outerW]) pointRank)
          let node := tapeFieldSlotProgram
            (wirePair (List.replicate outerW.length false)
              (wirePair [false] (List.ofFn answers)))
          let slot (j : ℕ) := tapeFieldSlotProgram
            (wirePair (List.replicate outerW.length false)
              (wirePair (List.replicate mm false ++
                List.replicate (4 + j) false) (List.ofFn answers)))
          (bif frontier then [frontierSourceFirstEvolution C scale u source pointRank.val (List.ofFn answers)]
            else sourceFirstEvolutionProgram C scale u
              (wirePair source (wirePair (List.replicate pointRank.val true) (List.ofFn answers)))) =
              [true] ↔
            AdjoinRoot.mk (modulus outerW) (decode node) =
              MvPolynomial.eval
                (Fin.cons (MvPolynomial.eval x (apPrimeThat iota I))
                  (Fin.snoc (fun j : Fin 5 =>
                    AdjoinRoot.mk (modulus outerW) (decode (slot j.val)))
                    (MvPolynomial.eval x (apPrimeRhoLastHat iota I))))
                (apPrimePsiHat iota I) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hscan⟩ :=
    apPrimeWeightedScanProgram_selected_reflect C scale u source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  refine ⟨inner, outer, hirr, horr, hgraph, hroot, ?_⟩
  dsimp only at hscan ⊢
  intro pointRank answers frontier
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  let beta := rootSearchProgram
    (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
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
  have he12 : 12 ≤ innerW.length := by
    simp only [innerW, List.length_ofFn]
    exact selectedFirstRow_e12 e hcolor
  have htag : Function.Injective
      (fun i : Fin 4 => (AdjoinRoot.root (modulus innerW)) ^ (i.val + 1)) :=
    selectedFirstRow_tag_injective innerW (by
      simp only [innerW, List.length_ofFn]
      exact selectedFirstRow_e6 e hcolor)
  have hpoly := colorPsiOuterWordCircuit_poly innerW outerW beta he12
    (by simpa [innerW] using hcolor) (modulus_monic innerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW))
    htag hroot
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
  have hthat : apPrimeThat iota I =
      gridExtend iota (fun a => iota (TH (fun i => a i.castSucc))) :=
    selectedFirstRow_that mm iota TH tag innerCA (AdjoinRoot.root (modulus innerW)) L
  let outerBits := quotientCoeffEquiv (modulus outerW) outerW.length
    (modulus_monic outerW)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outerW))
  have hscan' : AdjoinRoot.mk (modulus outerW)
      (decode (bif frontier then frontierWeightedScan C scale u source pointRank.val
        else apPrimeWeightedScanProgram C scale u
          (wirePair source (List.replicate pointRank.val true)))) =
      MvPolynomial.eval
        ((coefficientPointEquiv outerBits).symm
          (Fin.cast (by simp [outerW]) pointRank))
        (apPrimeThat iota I) := by
    rw [hthat]
    exact hscan pointRank frontier
  let q := orderRulerProgram
    (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))
  have houterCap : 2 ^ outerW.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    have hc := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
    simpa only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair,
      outerW, List.length_ofFn] using hc
  have hq : q.length = 2 ^ outerW.length := by
    change (orderRulerProgram
      (UniqueGames.DKKMS.wirePair outerW (sourceOuterCapProgram C scale u source))).length = _
    rw [orderRulerProgram_replicate outerW
      (sourceOuterCapProgram C scale u source) houterCap]
    simp
  have htagValue := selectedFirstRow_tagValue outerW q hq mm
    (Fin.cast (by simp [outerW]) pointRank)
  simp only [q, Fin.val_cast] at htagValue
  have hrho : ∀ x : Fin (mm + 2) → AdjoinRoot (modulus outerW),
      MvPolynomial.eval x (apPrimeRhoLastHat iota I) =
        x (Fin.last (mm + 1)) := by
    intro x
    exact selectedFirstRow_rhoLast mm iota I
      (colorAPPrimeInstance_rhoLast TH tag innerCA
        (AdjoinRoot.root (modulus innerW)) L) x
  have hpsi : ∀ v,
      ((colorPsiOuterWordCircuit innerW outerW beta).toField outerW).eval v =
        MvPolynomial.eval v (apPrimePsiHat iota I) := by
    intro v
    rw [← PCP.BGHSV05.AlgCircuit.eval_poly, hpoly]
    rfl
  let x : Fin (mm + 2) → AdjoinRoot (modulus outerW) :=
    (coefficientPointEquiv outerBits).symm
    (Fin.cast (by simp [outerW]) pointRank)
  let slot (j : ℕ) := tapeFieldSlotProgram
    (wirePair (List.replicate outerW.length false)
      (wirePair (List.replicate mm false ++
        List.replicate (4 + j) false) (List.ofFn answers)))
  let node := tapeFieldSlotProgram
    (wirePair (List.replicate outerW.length false)
      (wirePair [false] (List.ofFn answers)))
  let tagWord := tapeFieldSlotProgram
    (wirePair (List.replicate outerW.length false)
      (wirePair (List.replicate mm false ++ [false])
        (selectedPointVectorProgram
          (wirePair (wirePair outerW (wirePair q
            (List.replicate pointRank.val true)))
            (List.replicate (mm + 2) false)))))
  let packed := wirePair (bif frontier then frontierWeightedScan C scale u source pointRank.val
    else apPrimeWeightedScanProgram C scale u (wirePair source (List.replicate pointRank.val true)))
    (wirePair (slot 0) (wirePair (slot 1) (wirePair (slot 2)
      (wirePair (slot 3) (wirePair (slot 4) (wirePair tagWord []))))))
  let values : Fin 7 → List Bool := colorEvalValueAt packed
  have hvalues : ∀ i : Fin 7,
      AdjoinRoot.mk (modulus outerW) (decode (values i)) =
        (Fin.cons (MvPolynomial.eval x (apPrimeThat iota I))
          (Fin.snoc (fun j : Fin 5 =>
            AdjoinRoot.mk (modulus outerW) (decode (slot j.val)))
            (MvPolynomial.eval x (apPrimeRhoLastHat iota I))) :
          Fin 7 → AdjoinRoot (modulus outerW)) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [values, packed, colorEvalValueAt,
        wirePairPrefix_wirePair, Fin.cons_zero]
      exact hscan'
    · refine Fin.lastCases ?_ (fun j5 => ?_) j
      · simp only [values, packed, colorEvalValueAt,
          wirePairPrefix_wirePair, wirePairSuffix_wirePair, Fin.cons_succ, Fin.snoc_last]
        change AdjoinRoot.mk (modulus outerW) (decode tagWord) =
          MvPolynomial.eval x (apPrimeRhoLastHat iota I)
        rw [htagValue, hrho]
      · simp only [values, packed, colorEvalValueAt,
          wirePairPrefix_wirePair, wirePairSuffix_wirePair, Fin.cons_succ, Fin.snoc_castSucc]
        fin_cases j5 <;> simp [colorEvalValueAt]
  have href := sourceFirstEvolutionProgram_reflect C scale u source
    (List.replicate pointRank.val true) (List.ofFn answers) frontier
  have houterGraph : wirePairPrefix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))) = outerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair]
    rfl
  have hinnerGraph : wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairPrefix (wirePairPrefix
      (graphSourceSearchInput C scale u (wirePair source [])))))) = innerW := by
    rw [hgraph]
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    rfl
  dsimp only at href
  have hgraphWire := hgraph
  have houterWire := congrArg (fun z => UniqueGames.DKKMS.wirePairPrefix
    (UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix z))) hgraphWire
  simp only [UniqueGames.DKKMS.wirePairPrefix_wirePair] at houterWire
  rw [houterWire] at href
  rw [hgraphWire] at href
  simp only [UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair] at href
  have hdim : List.replicate mm false ++ [false, false] =
      List.replicate (mm + 2) false := by
    rw [List.replicate_add]
    rfl
  simp only [hdim, List.length_replicate] at href
  have hvfun := funext hvalues
  cases frontier
  · simp only [Bool.cond_false]
    erw [href, hpsi, hvfun]
  · have hd : (sourceEProgram C scale (sourceSizeRuler source)).length = e := by
      rw [sourceEProgram_length, sourceSizeRuler_length, ← hmm, ← he]
    have hc := sourceCapProgram_covers C scale e source hroute
    have hfields := frontierSourceModuli_eq_legacy C scale u source (hd.symm ▸ hepos)
      hupos (hd.symm ▸ hc)
    simp only [graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at houterGraph hinnerGraph
    have hf : frontierSourceModuli C scale u source = (outerW, innerW) :=
      hfields.trans (Prod.ext houterGraph hinnerGraph)
    have hb := frontierRootSearch_eq_legacy outerW innerW
      (sourceOuterCapProgram C scale u source)
    have hm : frontierSourceMM C scale (frontierTotalSourceSize source) = mm := by
      simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, hmm]
    have heqtag :
        (Cslib.BitString.lowBits outerW.length
          (pointRank.val >>> (outerW.length * (mm + 1)))).reverse = tagWord := by
      let j : Fin ((2 ^ outerW.length) ^ (mm + 2)) := Fin.cast (by simp [outerW]) pointRank
      have hdegree : outerW.length = innerW.length * u := by simp [outerW, innerW]
      have ht := apPrimeSelectedOuterPoint_block C scale u source innerW outerW (mm + 2)
        j (Fin.last (mm + 1)) hdegree (by simpa [innerW] using hroute)
      have hindex : List.replicate mm false ++ [false] = List.replicate (mm + 1) false := by
        rw [List.replicate_add]
        rfl
      unfold tagWord
      rw [hindex]
      simp only [tapeFieldSlotProgram_eq_wire,
        wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
      rw [Nat.mul_comm (mm + 1) outerW.length]
      change _ = frontierFieldSlot outerW.length (selectedPointVectorProgram _) (mm + 1)
      rw [frontierGridDigit_eq_index]
      exact ht.symm
    have hslot (j : ℕ) : ((List.ofFn answers).drop (outerW.length * (mm + (4 + j)))).take
        outerW.length = slot j := by
      simp [slot, tapeFieldSlotProgram_eq_wire,
        Nat.mul_comm]
    have hnode : ((List.ofFn answers).drop (outerW.length * 1)).take outerW.length = node := by
      simp [node, tapeFieldSlotProgram_eq_wire]
    have hout : 0 < outerW.length := by simpa [outerW] using Nat.mul_pos hepos hupos
    letI : CharP (AdjoinRoot (modulus outerW)) 2 :=
      charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := modulus outerW)) 2
    have hres := frontierColorPsiResidual_reflect innerW outerW beta
      [frontierWeightedScan C scale u source pointRank.val, slot 0, slot 1, slot 2, slot 3, slot 4, tagWord]
      node he12 (by simpa [innerW] using hcolor) hout hroot
    let args := [frontierWeightedScan C scale u source pointRank.val,
      slot 0, slot 1, slot 2, slot 3, slot 4, tagWord]
    have henv : (fun i : Fin 7 => args[i.val]?.getD []) = values := by
      funext i
      fin_cases i <;> simp [args, values, packed, colorEvalValueAt]
    have hcheck : frontierSourceFirstEvolution C scale u source pointRank.val (List.ofFn answers) =
        frontierColorPsiResidual innerW outerW beta args node := by
      dsimp only [frontierSourceFirstEvolution]
      rw [hf]
      simp only [Prod.fst, Prod.snd, hm, hb, heqtag, hnode, args]
      rw [← hslot 0, ← hslot 1, ← hslot 2, ← hslot 3, ← hslot 4]
    simp only [Bool.cond_true, List.cons.injEq, and_true]
    rw [hcheck]
    change frontierColorPsiResidual innerW outerW beta args node = true ↔ _
    rw [hres, hpsi]
    exact Iff.of_eq (congrArg (fun env => (AdjoinRoot.mk (modulus outerW) (decode node) =
      MvPolynomial.eval env (apPrimePsiHat iota I))) ((congrArg (fun w i =>
        AdjoinRoot.mk (modulus outerW) (decode (w i))) henv).trans hvfun))

attribute [local irreducible] frontierSourceFirstEvolution

theorem frontierSourceFirstEvolution_eq_legacy (C scale u L : ℕ)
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
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (hcapacity : 40 * PCP.threeSATSize
      (PCP.DHK.EncodedThreeSAT.decode source) ≤ 2 ^ (mm * e))
    (hcolor : 2049 ≤ 2 ^ e)
    (pointRank : Fin ((2 ^ (e * u)) ^ (mm + 2))) (answers : List Bool)
    (hlen : answers.length = (e * u) * gapPCSQueryCount (mm + 2) (2 ^ e)) :
    [frontierSourceFirstEvolution C scale u source pointRank.val answers] =
      sourceFirstEvolutionProgram C scale u (wirePair source (wirePair (List.replicate pointRank.val true) answers)) := by
  classical
  obtain ⟨inner, outer, hirr, horr, hgraph, hroot, hcheck⟩ :=
    sourceFirstEvolutionProgram_selected_reflect C scale u L source mm e
      hmm he hepos hupos hroute hQ hpad hcapacity hcolor
  dsimp only at hcheck
  let innerW := List.ofFn inner
  let outerW := List.ofFn outer
  letI : Fact (Irreducible (modulus innerW)) := ⟨hirr⟩
  letI : Fact (Irreducible (modulus outerW)) := ⟨horr⟩
  letI : Fintype (AdjoinRoot (modulus innerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic innerW).ne_zero).basis
  letI : Fintype (AdjoinRoot (modulus outerW)) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis (modulus_monic outerW).ne_zero).basis
  let beta := rootSearchProgram (wirePair (wirePair outerW innerW) (sourceOuterCapProgram C scale u source))
  let iota := (AdjoinRoot.liftAlgHom (modulus innerW)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outerW)))
    (AdjoinRoot.mk (modulus outerW) (decode beta)) hroot).toRingHom
  have hcard : (gridOf iota).card = 2 ^ e := by
    rw [card_gridOf, ← Fintype.card_congr
      (quotientCoeffEquiv (modulus innerW) innerW.length (modulus_monic innerW)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree innerW)))]
    simp [innerW]
  have ha : answers.length = outerW.length * gapPCSQueryCount (mm + 2) (gridOf iota).card := by
    simpa only [outerW, List.length_ofFn, hcard] using hlen
  let tape : RandTape (outerW.length * gapPCSQueryCount (mm + 2) (gridOf iota).card) :=
    fun i => answers.get (Fin.cast ha.symm i)
  have ht : List.ofFn tape = answers := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using ha.symm)
    intro i hi hj
    simp only [List.getElem_ofFn, tape, List.get_eq_getElem, Fin.val_cast]
  have hnew := hcheck pointRank tape true
  have hold := hcheck pointRank tape false
  have h := hnew.trans hold.symm
  simp only [Bool.cond_true, Bool.cond_false, ht] at h
  let input := wirePair source (wirePair (List.replicate pointRank.val true) answers)
  have hb : ∃ b, sourceFirstEvolutionProgram C scale u input = [b] := by
    simp only [sourceFirstEvolutionProgram, colorPsiResidualProgram, zeroProgram_eq]
    exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hb
  change [frontierSourceFirstEvolution C scale u source pointRank.val answers] =
    sourceFirstEvolutionProgram C scale u input
  change _ ↔ sourceFirstEvolutionProgram C scale u input = [true] at h
  rw [hb] at h ⊢
  simp only [List.cons.injEq, and_true] at h ⊢
  exact Bool.eq_iff_iff.mpr h

end BinaryPolynomial
end
end PCP.HarshaSudan
