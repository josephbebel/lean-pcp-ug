import PCP.HarshaSudan.Encoded.Graph.Search
import PCP.HarshaSudan.Encoded.Graph.FrontierSourceSearch
import PCP.HarshaSudan.Encoded.Graph.FrontierGeometry
import PCP.HarshaSudan.Encoded.Graph.SourceFuel
import PCP.HarshaSudan.Encoded.BinaryField.OuterModulusSearch
import PCP.HarshaSudan.Encoded.BinaryField.RootSearch

/-!
# The graph search on the source

`graphSourceSearchProgram` runs the Galois graph search `graphSearchProgram` on the input
`wirePair source query`, where `source` is an encoded 3SAT instance and `query` a target vector. All
other inputs of the search are computed from `source`: the irreducible moduli of the inner field
`𝔽_{2^e}` and the outer field `𝔽_{2^(e u)}`, a root of the inner modulus in the outer field, the
block dimension `mm`, the layer count `5 mm e` and the number of search steps. It is in `FP`, and
`graphSourceSearchProgram_field_reflect` shows that it returns the first vertex found by
`activeVertexSearch` for the embedding of the extended de Bruijn graph of dimension `mm · e` into
`𝔽_{2^(e u)}^(mm+1)`, with `mm` and `e` the parameters of Harsha–Sudan, *Small PCPs with low query
complexity*.
-/

namespace PCP.HarshaSudan
section

open Polynomial BinaryPolynomial UniqueGames.DKKMS

theorem BinaryPolynomial.frontierRootSearch_eq_legacy (outer inner cap : List Bool) :
    frontierRootSearch outer inner cap.length = rootSearchProgram (wirePair (wirePair outer inner) cap) :=
  (rootSearchProgram_wirePair outer inner cap).symm

/-- The input of the graph search on `wirePair source query`: the outer and inner moduli, the root
`beta` of the inner modulus in the outer field, the unary block dimension `mm`, the target `query`,
`5 mm e` unary layers, and the number of steps `graphSourceFuelProgram C source`, all computed from
`source`. -/
def graphSourceSearchInput (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let query := wirePairSuffix z
  let inner := (encodedPrimitiveModulusSourceSearch C scale source).take
    (sourceEProgram C scale (sourceSizeRuler source)).length
  let outer := (encodedOuterPrimitiveModulusSearch C scale u source).take
    (sourceOuterDegreeProgram C scale u source).length
  let beta := frontierRootSearch outer inner (sourceOuterCapProgram C scale u source).length
  let mm := List.replicate
    (sourceMMProgram C scale (sourceSizeRuler source)).length false
  let layers := List.replicate (5 * (mm.length * inner.length)) false
  wirePair (wirePair (wirePair outer (wirePair beta (wirePair inner mm))) (wirePair query layers))
    (graphSourceFuelProgram C source)

/-- Expand the input packet for callers that still use the V1 wire projections. -/
theorem graphSourceSearchInput_eq_pair (C scale u : ℕ) (z : List Bool) :
    graphSourceSearchInput C scale u z =
      let source := wirePairPrefix z
      let query := wirePairSuffix z
      let inner := (encodedPrimitiveModulusSourceSearch C scale source).take
        (sourceEProgram C scale (sourceSizeRuler source)).length
      let outer := (encodedOuterPrimitiveModulusSearch C scale u source).take
        (sourceOuterDegreeProgram C scale u source).length
      let beta := rootSearchProgram
        (wirePair (wirePair outer inner) (sourceOuterCapProgram C scale u source))
      let mm := List.replicate
        (sourceMMProgram C scale (sourceSizeRuler source)).length false
      let layers := List.replicate (5 * (mm.length * inner.length)) false
      wirePair (wirePair (wirePair outer (wirePair beta (wirePair inner mm))) (wirePair query layers))
        (graphSourceFuelProgram C source) := by
  simp only [graphSourceSearchInput, frontierRootSearch_eq_legacy]

theorem frontierSourceGraphSearch_eq_legacy (C scale : ℕ)
    (source query outer beta inner : List Bool) :
    let m := (sourceMMProgram C scale (sourceSizeRuler source)).length
    let geometry := wirePair outer (wirePair beta (wirePair inner (List.replicate m false)))
    let layers := List.replicate (5 * (m * inner.length)) false
    frontierSourceGraphSearch C scale source query outer beta inner =
      graphSearchProgram (wirePair (wirePair geometry (wirePair query layers)) (graphSourceFuelProgram C source)) := by
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  simp only [frontierSourceGraphSearch, hm]
  exact frontierGraphSearch_eq_legacy outer beta inner query (graphSourceFuelProgram C source) _ _

/-- For the parameters `mm = ⌈log₂ Q⌉ / (scale · ⌈log₂ ⌈log₂ Q⌉⌉)` and `e = ⌈⌈log₂ Q⌉ / mm⌉`
(`Q = C · size(decode source)`), there are words `inner` of length `e` and `outer` of length
`e u` whose moduli are irreducible, the computed `beta` is a root of the inner modulus in the outer
field, the number of steps covers all candidate vertices, and `graphSourceSearchInput` is the input
built from `outer`, `beta`, `inner` and `mm`. -/
theorem graphSourceSearchInput_reflect (C scale u : ℕ) (source query : List Bool)
    (mm e : ℕ)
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
      Irreducible (modulus (List.ofFn inner)) ∧
      Irreducible (modulus (List.ofFn outer)) ∧
      aeval (AdjoinRoot.mk (modulus (List.ofFn outer))
        (decode (rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner))
          (sourceOuterCapProgram C scale u source)))))
        (modulus (List.ofFn inner)) = 0 ∧
      2 ^ (mm * e) * (5 * (mm * e)) ≤ (graphSourceFuelProgram C source).length ∧
      graphSourceSearchInput C scale u (wirePair source query) =
        wirePair (wirePair (wirePair (List.ofFn outer)
          (wirePair (rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner))
            (sourceOuterCapProgram C scale u source)))
            (wirePair (List.ofFn inner) (List.replicate mm false))))
          (wirePair query (List.replicate (5 * (mm * e)) false)))
          (graphSourceFuelProgram C source) := by
  have hi := encodedPrimitiveModulusSourceSearch_reflect C scale source mm e
    hmm he hepos hroute
  have ho := encodedOuterPrimitiveModulusSearch_reflect C scale u source mm e
    hmm he hepos hupos hroute
  obtain ⟨inner, hinner, _, hirr, _, _, _⟩ := primitiveModulusSearch_spec e hepos
  obtain ⟨outer, houter, _, horr, _, _, _⟩ :=
    primitiveModulusSearch_spec (e * u) (Nat.mul_pos hepos hupos)
  have hd := encodedPrimitiveModulusSourceInput_degree C scale source mm e hmm he
  have hod := encodedOuterPrimitiveModulusInput_degree C scale u source mm e hmm he
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length, hmm]
  have hirr' : Irreducible (modulus (List.ofFn inner)) := by
    rw [modulus_ofFn_eq_candidate]
    exact hirr
  have horr' : Irreducible (modulus (List.ofFn outer)) := by
    rw [modulus_ofFn_eq_candidate]
    exact horr
  have hcap := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair] at hcap
  have hbudget : 2 ^ (List.ofFn outer).length ≤
      (sourceOuterCapProgram C scale u source).length := by
    simpa only [List.length_ofFn] using hcap
  have hroot := frontierRootSearch_isRoot
    (List.ofFn outer) (List.ofFn inner) (sourceOuterCapProgram C scale u source).length
    hirr' horr' (by simp) hbudget
  rw [frontierRootSearch_eq_legacy _ _ _] at hroot
  have hmmBound : mm ≤ Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) := by
    rw [hmm]
    exact Nat.div_le_self _ _
  refine ⟨inner, outer, hirr', horr', hroot,
    graphSourceFuelProgram_covers C mm e source hQ hmmBound hpad, ?_⟩
  · simp only [encodedPrimitiveModulusSourceInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at hd
    simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairPrefix_wirePair] at hod
    simp [graphSourceSearchInput_eq_pair, hi, ho, hinner, houter, hd, hod, hm,
      primitiveModulusWord]

/-- The graph search on `wirePair source query`, with all its parameters computed from `source`. -/
def graphSourceSearchProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  frontierGraphSearchProgram (graphSourceSearchInput C scale u z)

theorem graphSourceSearchProgram_eq_search (C scale u : ℕ) (z : List Bool) :
    graphSourceSearchProgram C scale u z = graphSearchProgram (graphSourceSearchInput C scale u z) :=
  rfl

theorem frontierSourceGraphRoot_eq_legacy (C scale u : ℕ) (source : List Bool)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let fields := frontierSourceModuli C scale u source
    frontierRootSearch fields.1 fields.2 (sourceOuterCapProgram C scale u source).length =
      rootSearchProgram (wirePair (wirePair fields.1 fields.2) (sourceOuterCapProgram C scale u source)) := by
  exact frontierRootSearch_eq_legacy
    (frontierSourceModuli C scale u source).1 (frontierSourceModuli C scale u source).2
    (sourceOuterCapProgram C scale u source)
theorem frontierSourceGraphGeometry_eq_legacy (C scale u : ℕ) (source query : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let geometry := wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source query)))
    frontierSourceGraphGeometry C scale u source =
      (wirePairPrefix geometry, wirePairPrefix (wirePairSuffix geometry), wirePairPrefix (wirePairSuffix (wirePairSuffix geometry))) := by
  dsimp only [frontierSourceGraphGeometry]
  rw [frontierSourceGraphRoot_eq_legacy C scale u source hc]
  simp only [frontierSourceModuli_eq_legacy C scale u source he hu hc, graphSourceSearchInput_eq_pair,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]

theorem frontierSourceGraphSearchProgram_eq_legacy (C scale u : ℕ) (source query : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceGraphSearchProgram C scale u source query =
      graphSourceSearchProgram C scale u (wirePair source query) := by
  have hfields := frontierSourceModuli_eq_legacy C scale u source he hu hc
  dsimp only [frontierSourceGraphSearchProgram, frontierSourceGraphSearchWithModuli]
  rw [frontierSourceGraphRoot_eq_legacy C scale u source hc]
  simp only [
    hfields, frontierSourceGraphSearch_eq_legacy, graphSourceSearchProgram_eq_search,
    graphSourceSearchInput_eq_pair,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

attribute [local irreducible] graphSourceSearchInput graphSearchProgram

/-- The root search returns the same word for every cap of length at least `2 ^ |outer|`. -/
theorem rootSearchProgram_eq_native (outer inner cap : List Bool)
    (hcap : 2 ^ outer.length ≤ cap.length) :
    rootSearchProgram (wirePair (wirePair outer inner) cap) =
      rootSearchProgram (wirePair (wirePair outer inner)
        (List.replicate (2 ^ outer.length) false)) := by
  rw [← frontierRootSearch_eq_legacy outer inner cap,
    ← frontierRootSearch_eq_legacy outer inner (List.replicate (2 ^ outer.length) false)]
  simp [frontierRootSearch, Nat.min_eq_right hcap]

/-- Under the parameter choices of `graphSourceSearchInput_reflect` (with `0 < mm`), there are
irreducible inner and outer moduli and a root `beta` such that `graphSourceSearchProgram` on
`wirePair source y` returns the vertex found by `activeVertexSearch` for the embedding
`homogeneousExtendedEncode` mapped through `beta`, with its layer, or the not-found state when
there is no such vertex. -/
theorem graphSourceSearchProgram_field_reflect (C scale u : ℕ) (source : List Bool)
    (mm e : ℕ) (y : Fin (mm + 1) → Fin (e * u) → Bool)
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
    (hmmpos : 0 < mm) :
    ∃ inner : Fin e → Bool, ∃ outer : Fin (e * u) → Bool,
      Irreducible (modulus (List.ofFn inner)) ∧
      Irreducible (modulus (List.ofFn outer)) ∧
      let beta := rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner))
        (List.replicate (2 ^ (List.ofFn outer).length) false))
      ∃ hroot : aeval (AdjoinRoot.mk (modulus (List.ofFn outer)) (decode beta))
          (modulus (List.ofFn inner)) = 0,
      let n := mm * (List.ofFn inner).length
      let embed : ExtendedDeBruijnVertex n → Fin (mm + 1) →
          AdjoinRoot (modulus (List.ofFn outer)) := fun v i =>
        AdjoinRoot.liftAlgHom (modulus (List.ofFn inner))
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus (List.ofFn outer))))
          (AdjoinRoot.mk (modulus (List.ofFn outer)) (decode beta)) hroot
          (homogeneousExtendedEncode (modulus (List.ofFn inner)) mm (List.ofFn inner).length v i)
      graphSourceSearchProgram C scale u
          (wirePair source (List.ofFn (fun i => List.ofFn (y i))).flatten) =
        match PCP.HarshaSudan.activeVertexSearch n embed
            (fun i => AdjoinRoot.mk (modulus (List.ofFn outer)) (decode (List.ofFn (y i)))) with
        | some v => wirePair (wirePair [true] [true])
            (wirePair (List.ofFn v.1) (List.replicate v.2.val false))
        | none => wirePair (wirePair [false] [true])
            (wirePair (List.ofFn (PCP.BenSassonSudan.wordOfNat n
              ((2 ^ n * (5 * n) - 1) / (5 * n))))
              (List.replicate ((2 ^ n * (5 * n) - 1) % (5 * n)) false)) := by
  classical
  have hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm := by
    rw [he]
    have h := Nat.div_mul_le_self
      (Nat.clog 2 (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) +
        (mm - 1)) mm
    rw [Nat.mul_comm] at h
    omega
  obtain ⟨inner, outer, hirr, horr, hroot, hcap, hinput⟩ :=
    graphSourceSearchInput_reflect C scale u source
      (List.ofFn (fun i => List.ofFn (y i))).flatten mm e
      hmm he hepos hupos hroute hQ hpad
  have houterCap := encodedOuterPrimitiveModulusInput_covers C scale u e source hroute
  simp only [encodedOuterPrimitiveModulusInput, UniqueGames.DKKMS.wirePairSuffix_wirePair] at houterCap
  have hnative := rootSearchProgram_eq_native (List.ofFn outer) (List.ofFn inner)
    (sourceOuterCapProgram C scale u source)
    (by simp only [List.length_ofFn]; exact houterCap)
  rw [hnative] at hroot hinput
  refine ⟨inner, outer, hirr, horr, ?_⟩
  dsimp only
  refine ⟨hroot, ?_⟩
  let beta := rootSearchProgram (wirePair (wirePair (List.ofFn outer) (List.ofFn inner))
    (List.replicate (2 ^ (List.ofFn outer).length) false))
  let yy : Fin (mm + 1) → Fin (List.ofFn outer).length → Bool :=
    fun i j => y i ⟨j.val, by
      have hj := j.isLt
      simp only [List.length_ofFn] at hj
      exact hj⟩
  have hyy (i : Fin (mm + 1)) : List.ofFn (yy i) = List.ofFn (y i) := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [yy]
  have href := graphSearchProgram_field_reflect (List.ofFn outer) beta
    (List.ofFn inner) hroot mm (graphSourceFuelProgram C source).length
    (by simp only [List.length_ofFn]; exact Nat.mul_pos hmmpos hepos)
    (by simp only [List.length_ofFn]; exact hcap) yy
  dsimp only at href
  simp only [hyy] at href
  rw [graphSourceSearchProgram_eq_search]
  rw [hinput]
  have hfuel : List.replicate (graphSourceFuelProgram C source).length false =
      graphSourceFuelProgram C source := by
    simp [graphSourceFuelProgram]
  rw [hfuel] at href
  have hlayers : List.replicate (5 * (mm * (List.ofFn inner).length)) false =
      List.replicate (5 * (mm * e)) false := by
    simp
  rw [hlayers] at href
  exact href

namespace BinaryPolynomial

theorem frontierQuerySourceGeometry_eq_legacy (C scale u : ℕ) (source : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    let fields := frontierSourceModuli C scale u source
    let cap := sourceOuterCapProgram C scale u source
    let beta := frontierRootSearch fields.1 fields.2 cap.length
    let m := frontierSourceMM C scale (frontierTotalSourceSize source)
    wirePairPrefix (wirePairPrefix (graphSourceSearchInput C scale u (wirePair source []))) =
      wirePair fields.1 (wirePair beta (wirePair fields.2 (List.replicate m false))) ∧
      0 < fields.1.length ∧ fields.2.length ≤ fields.1.length ∧
      2 ^ fields.1.length ≤ cap.length ∧ 2 ^ fields.2.length ≤ (sourceCapProgram C scale source).length := by
  have hf : frontierSourceE C scale (frontierTotalSourceSize source) =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceE, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceEProgram_length]
  have houter : (frontierSourceModuli C scale u source).1.length =
      u * (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length, hf]
  have hinner : (frontierSourceModuli C scale u source).2.length =
      (sourceEProgram C scale (sourceSizeRuler source)).length := by
    simp only [frontierSourceModuli, frontierPrimitiveModulusSearch_length, hf]
  have hcap : 2 ^ (frontierSourceModuli C scale u source).1.length ≤
      (sourceOuterCapProgram C scale u source).length := by
    rw [houter, Nat.mul_comm u, pow_mul, sourceOuterCapProgram_length]
    exact Nat.pow_le_pow_left hc u
  have hfields := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hroot := frontierRootSearch_eq_legacy (frontierSourceModuli C scale u source).1
    (frontierSourceModuli C scale u source).2 (sourceOuterCapProgram C scale u source)
  rw [hfields] at hroot
  refine ⟨?_, by rw [houter]; exact Nat.mul_pos hu he, ?_, hcap, by simpa only [hinner] using hc⟩
  · simp only [hfields, hroot, graphSourceSearchInput_eq_pair,
      wirePairPrefix_wirePair, sourceMMProgram_length,
      frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceSizeRuler_length]
  · rw [hinner, houter]
    exact Nat.le_mul_of_pos_left _ hu

end BinaryPolynomial

end
end PCP.HarshaSudan
