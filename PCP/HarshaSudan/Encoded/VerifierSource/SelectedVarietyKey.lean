import PCP.HarshaSudan.Encoded.MIP.VarietyNodeMatrix
import PCP.HarshaSudan.Encoded.VerifierSource.FrontierVarietyKey
import PCP.HarshaSudan.Encoded.Verifier.AlphaVector
import PCP.HarshaSudan.Encoded.Verifier.SampleCoordinates
import PCP.HarshaSudan.Encoded.Verifier.VanishingProduct
import PCP.HarshaSudan.Encoded.Verifier.WeightedVZeroVector

/-!
# The variety question key

`sourceHSVarietyKeyProgram` computes the key of the third (variety) question from the source and
the random tape: the matrix of query nodes (`sourceMIPMatrixProgram`) together with the anchoring
correction vector `α = (a - v₀(z)) / Z_S(z)` (`hsAlphaVectorProgram`), where `a` is the sampled
plane point, `v₀` the interpolating variety through the nodes and `Z_S` the vanishing polynomial of
the grid. The program is in `FP`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS


/-- The variety question key on `pair source tape`: the pair of the node matrix
`sourceMIPMatrixProgram` and the correction vector `hsAlphaVectorProgram`, computed from the plane
point `a`, the weighted sums `v₀(z)` (`hsWeightedV0VectorProgram`) and the vanishing value
`Z_S(z)` (`vanishingProgram`) at the sampled coordinates `z`. -/
noncomputable def sourceHSVarietyKeyProgram (C scale u : ℕ)
    (input : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix input
  let tape := UniqueGames.DKKMS.wirePairSuffix input
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
  let geometry := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph)
  let outer := UniqueGames.DKKMS.wirePairPrefix geometry
  let mm := UniqueGames.DKKMS.wirePairSuffix
    (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix geometry))
  let M := List.replicate (mm.length + 3) false
  let aFlat := planePointVectorProgram (UniqueGames.DKKMS.wirePair outer
    (UniqueGames.DKKMS.wirePair M tape))
  let zFlat := UniqueGames.DKKMS.wirePairSuffix
    (hsSampleCoordinatesProgram scale (UniqueGames.DKKMS.wirePair outer
      (UniqueGames.DKKMS.wirePair M tape)))
  let matrix := sourceMIPMatrixProgram C scale u input
  let control := UniqueGames.DKKMS.wirePairSuffix (sourceHSControlProgram C scale source)
  let N := (UniqueGames.DKKMS.wirePairPrefix control).length
  let k := (UniqueGames.DKKMS.wirePairSuffix control).length
  let vFlat := HSArbitraryGridProduct.hsWeightedV0VectorProgram scale
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair (List.replicate N false)
      (UniqueGames.DKKMS.wirePair (List.replicate k false)
        (UniqueGames.DKKMS.wirePair M (UniqueGames.DKKMS.wirePair zFlat matrix)))))
  let Z := HSVanishingProduct.vanishingProgram scale
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair (List.replicate N true) zFlat))
  let alpha := hsAlphaVectorProgram
    (UniqueGames.DKKMS.wirePair outer (UniqueGames.DKKMS.wirePair M
      (UniqueGames.DKKMS.wirePair aFlat (UniqueGames.DKKMS.wirePair vFlat Z))))
  UniqueGames.DKKMS.wirePair matrix alpha

attribute [local irreducible] graphSourceSearchInput
  frontierMIPMatrix frontierHSAlphaVector frontierPlanePointVector
  HSArbitraryGridProduct.frontierHSWeightedVector HSVanishingProduct.frontierHSVanishing
  sourceMIPMatrixProgram sourceHSControlProgram
  HSArbitraryGridProduct.hsWeightedV0VectorProgram
  HSVanishingProduct.vanishingProgram hsAlphaVectorProgram

theorem frontierHSVarietyKey_eq_legacy (C scale u : ℕ) (source tape : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length)
    (hn : 0 < (frontierHSControl C scale source).2.1)
    (hgrid : (frontierHSControl C scale source).2.1 ≤
      2 ^ (frontierSourceModuli C scale u source).1.length)
    [Fact (Irreducible (modulus (frontierSourceModuli C scale u source).1))] :
    let key := frontierHSVarietyKey C scale u source tape
    wirePair key.1 key.2 = sourceHSVarietyKeyProgram C scale u (wirePair source tape) := by
  obtain ⟨hg, hp, _, _, _⟩ := frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  let lower := (frontierSourceModuli C scale u source).1
  let m := frontierSourceMM C scale (frontierTotalSourceSize source) + 3
  let size := (frontierHSControl C scale source).2.1
  let rows := (frontierHSControl C scale source).2.2
  let spatial := (tape.drop ((3 * m + 2) * lower.length)).take (scale * lower.length)
  let matrix := frontierMIPMatrix C scale u source tape
  have hmat : matrix = sourceMIPMatrixProgram C scale u (wirePair source tape) := by
    exact frontierMIPMatrix_eq_legacy C scale u source tape he hu hc
  have hctl := frontierHSControl_eq_legacy C scale source hc
  have hsize : (wirePairPrefix (wirePairSuffix (sourceHSControlProgram C scale source))).length = size :=
    (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) hctl).symm
  have hrows : (wirePairSuffix (wirePairSuffix (sourceHSControlProgram C scale source))).length = rows :=
    (congrArg (fun x : ℕ × ℕ × ℕ => x.2.2) hctl).symm
  have hspatial : UniqueGames.DKKMS.wirePairSuffix (hsSampleCoordinatesProgram scale
      (UniqueGames.DKKMS.wirePair lower
        (UniqueGames.DKKMS.wirePair (List.replicate m false) tape))) = spatial := by
    simp only [hsSampleCoordinatesProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
      UniqueGames.DKKMS.wirePairSuffix_wirePair, List.length_replicate, spatial, Nat.add_mul]
  have hv := HSArbitraryGridProduct.frontierHSWeightedVector_eq_legacy
    scale lower spatial matrix (List.replicate size false) rows m
    (by simpa only [List.length_replicate] using hn)
    (by simpa only [List.length_replicate] using hgrid)
  simp only [List.length_replicate] at hv
  have hZ := HSVanishingProduct.frontierHSVanishing_decode_eq_legacy scale lower spatial size hp hn hgrid
  simp only [frontierHSVarietyKey, sourceHSVarietyKeyProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hg, List.length_replicate, hsize, hrows]
  rw [← hmat, hspatial, ← frontierPlanePointVector_eq_program lower tape m, ← hv]
  congr 1
  exact frontierHSAlphaVector_eq_legacy lower _ _ _ _ m hZ

end BinaryPolynomial
end
end PCP.HarshaSudan
