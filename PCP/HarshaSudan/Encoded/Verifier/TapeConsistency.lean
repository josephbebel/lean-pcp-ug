import PCP.HarshaSudan.Encoded.Verifier.Consistency
import PCP.HarshaSudan.Encoded.Verifier.FrontierConsistency
import PCP.HarshaSudan.Encoded.Verifier.SampleCoordinates
import PCP.HarshaSudan.Encoded.VerifierSource.SelectedControl
import PCP.HarshaSudan.Encoded.Graph.SourceSearch
import PCP.HarshaSudan.Encoded.VerifierSource.AnswerPrefix
import PCP.HarshaSudan.Encoded.APPrime.AmplificationResidual

/-!
# Steps (a) and (b) on the source tape

`hsTapeConsistencyProgram` runs the consistency check of steps (a) and (b) with coordinates read
from the random tape, and `sourceHSConsistencyProgram` does so with the field, dimension and
degree selected from the encoded source.  Both are in `FP`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial
open PCP.HarshaSudan UniqueGames.DKKMS Polynomial
open UniqueGames.DKKMS

/-- The consistency check with coordinates read from the random tape. On input
`wirePair lower (wirePair m (wirePair D (wirePair N (wirePair tape answers))))`, it reads the plane and variety
coordinates with `hsSampleCoordinatesProgram` and runs `hsConsistencyProgram` on them. -/
def hsTapeConsistencyProgram (r : ℕ) (z : List Bool) : List Bool :=
  let lower := UniqueGames.DKKMS.wirePairPrefix z
  let m := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let D := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z))
  let N := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)))
  let tape := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z))))
  let answers := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z))))
  let coords := hsSampleCoordinatesProgram r (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair m tape))
  hsConsistencyProgram r
    (UniqueGames.DKKMS.wirePair lower (UniqueGames.DKKMS.wirePair D (UniqueGames.DKKMS.wirePair N
      (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePairPrefix coords) (UniqueGames.DKKMS.wirePair (UniqueGames.DKKMS.wirePairSuffix coords) answers)))))

attribute [local irreducible] hsSampleCoordinatesProgram hsConsistencyProgram

open Cslib Cslib.AffineDisperser.Li in
theorem frontierHSTapeConsistency_eq_legacy (r : ℕ) (lower tape answers : List Bool) (m d N : ℕ) :
    [frontierHSTapeConsistency r lower tape answers m d N] =
      hsTapeConsistencyProgram r (wirePair lower (wirePair (List.replicate m false)
        (wirePair (List.replicate d false) (wirePair (List.replicate N false) (wirePair tape answers))))) := by
  let φ := fun x => AdjoinRoot.mk (modulus lower) (decode x)
  have heq (a b : List Bool) : frontierQuotientZero lower (polyAdd a b) = true ↔ φ a = φ b := by
    rw [frontierQuotientZero_reflect]
    unfold φ
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, frontierPolyOfBits_eq_decode,
      frontierPolyOfBits_eq_decode, map_add, add_eq_zero_iff_eq_neg, ← map_neg, CharTwo.neg_eq]
  have heqFlag (a b : List Bool) :
      (hsWordEqualityProgram (wirePair lower (wirePair a b))).headD false = true ↔ φ a = φ b := by
    simpa only [hsWordEqualityProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.headD_cons]
      using heq a b
  let old := hsTapeConsistencyProgram r (wirePair lower (wirePair (List.replicate m false)
    (wirePair (List.replicate d false) (wirePair (List.replicate N false) (wirePair tape answers)))))
  have hflag : old = [true] ∨ old = [false] := by
    exact hsConsistencyProgram_flag _ _
  have htrue : frontierHSTapeConsistency r lower tape answers m d N = true ↔ old = [true] := by
    unfold old hsTapeConsistencyProgram hsSampleCoordinatesProgram hsConsistencyProgram
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair,
      List.cons.injEq, and_true, Bool.and_eq_true, heqFlag, List.length_replicate]
    unfold frontierHSTapeConsistency frontierHSSampleCoordinates
    dsimp only
    simp only [Bool.and_eq_true, heq, frontierHSRawPointValue_eq_legacy]
    let u := hsAnswerBitBudget lower.length r d N
    have hp := frontierHSRawPolynomialValue_eq_legacy 2 true lower (List.replicate d false)
      ((tape.drop (3 * m * lower.length)).take (2 * lower.length))
      (frontierFieldSlot u answers 1)
    have hv := frontierHSRawPolynomialValue_eq_legacy r false lower (List.replicate (r * N * d) false)
      ((tape.drop (3 * m * lower.length + 2 * lower.length)).take (r * lower.length))
      (frontierFieldSlot u answers 2)
    simp only [List.length_replicate] at hp hv
    dsimp only [φ]
    rw [hp, hv]
  change [_] = old
  rcases hflag with h | h
  · rw [htrue.mpr h, h]
  · have hf : frontierHSTapeConsistency r lower tape answers m d N = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hh := htrue.mp ht
      rw [h] at hh
      cases hh
    rw [hf, h]

set_option maxHeartbeats 800000 in
/-- Correctness of `hsTapeConsistencyProgram`: it accepts exactly when the decoded point value
equals the plane polynomial at the plane coordinates of the tape and the variety polynomial at
its variety coordinates. -/
theorem hsTapeConsistencyProgram_reflect (r m d N : ℕ) (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (R : RandTape (lower.length * (3 * m + 2 + r)))
    (answers : Fin 3 → Answer (hsAnswerBitBudget lower.length r d N)) :
    let bits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let omega := fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R
    let point := decodeHSPointValueRaw (AdjoinRoot (modulus lower)) bits r d N (answers 0)
    hsTapeConsistencyProgram r
      (wirePair lower (wirePair (List.replicate m false) (wirePair (List.replicate d false)
        (wirePair (List.replicate N false) (wirePair (List.ofFn R)
          (List.ofFn (fun i : Fin 3 => List.ofFn (answers i))).flatten))))) = [true] ↔
      point = MvPolynomial.eval omega.1.2
        (decodeHSPlanePolynomialRaw (AdjoinRoot (modulus lower)) bits r d N (answers 1)) ∧
      point = MvPolynomial.eval omega.2
        (decodeHSVarietyPolynomialRaw (AdjoinRoot (modulus lower)) bits r d N (answers 2)) := by
  dsimp only
  let coords := hsSampleCoordinatesProgram r
    (wirePair lower (wirePair (List.replicate m false) (List.ofFn R)))
  let t : Fin 2 → List Bool := fun i => frontierFieldSlot lower.length (wirePairPrefix coords) i.val
  let v : Fin r → List Bool := fun i => frontierFieldSlot lower.length (wirePairSuffix coords) i.val
  have ht : ∀ i, (t i).length = lower.length := by
    intro i
    dsimp only [t, coords]
    rw [hsSampleCoordinatesProgram_plane_block lower m r R i]
    simp
  have hv : ∀ i, (v i).length = lower.length := by
    intro i
    dsimp only [v, coords]
    rw [hsSampleCoordinatesProgram_variety_block lower m r R i]
    simp
  have h := hsConsistencyProgram_reflect r d N lower t v ht hv answers
  dsimp only at h
  have hlength := hsSampleCoordinatesProgram_length lower m r R
  have htflat : (List.ofFn t).flatten = wirePairPrefix coords :=
    frontierSampleSlots_flatten lower.length (wirePairPrefix coords) 2
      hlength.1
  have hvflat : (List.ofFn v).flatten = wirePairSuffix coords :=
    frontierSampleSlots_flatten lower.length (wirePairSuffix coords) r
      hlength.2
  rw [htflat, hvflat] at h
  have htcoord : (fun i => AdjoinRoot.mk (modulus lower) (decode (t i))) =
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).1.2 := by
    funext i
    exact hsSampleCoordinatesProgram_plane_reflect lower m r R i
  have hvcoord : (fun i => AdjoinRoot.mk (modulus lower) (decode (v i))) =
      (fullMIPCoeffTapeEquiv (modulus lower) lower.length m r
        (modulus_monic lower)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)) R).2 := by
    funext i
    exact hsSampleCoordinatesProgram_variety_reflect lower m r R i
  rw [htcoord, hvcoord] at h
  simp only [coords] at h
  simp only [hsTapeConsistencyProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact h

/-- Steps (a) and (b) of the Harsha–Sudan verifier on input `wirePair source (wirePair tape answers)`:
the field, the dimension `scale`, the degree and the grid size are selected from the encoded
source, and the coordinates are read from the random tape `tape`. -/
noncomputable def sourceHSConsistencyProgram (C scale u : ℕ)
    (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let tape := wirePairPrefix (wirePairSuffix z)
  let answers := wirePairSuffix (wirePairSuffix z)
  let graph := graphSourceSearchInput C scale u (wirePair source [])
  let outer := wirePairPrefix (wirePairPrefix (wirePairPrefix graph))
  let m := List.replicate
    ((sourceMMProgram C scale (sourceSizeRuler source)).length + 3) false
  let control := sourceHSControlProgram C scale source
  let d := wirePairPrefix control
  let N := wirePairPrefix (wirePairSuffix control)
  hsTapeConsistencyProgram scale
    (wirePair outer (wirePair m (wirePair d (wirePair N (wirePair tape answers)))))

attribute [local irreducible] graphSourceSearchInput
  sourceHSControlProgram hsTapeConsistencyProgram

theorem frontierSourceHSConsistency_eq_legacy (C scale u : ℕ) (source tape answers : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    [frontierSourceHSConsistency C scale u source tape answers] =
      sourceHSConsistencyProgram C scale u (wirePair source (wirePair tape answers)) := by
  have hf := frontierSourceModuli_eq_legacy C scale u source he hu hc
  have hs := frontierHSControl_eq_legacy C scale source hc
  have hm : frontierSourceMM C scale (frontierTotalSourceSize source) =
      (sourceMMProgram C scale (sourceSizeRuler source)).length := by
    simp [frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  have h := frontierHSTapeConsistency_eq_legacy scale (frontierSourceModuli C scale u source).1
    tape answers (frontierSourceMM C scale (frontierTotalSourceSize source) + 3)
    (frontierHSControl C scale source).1 (frontierHSControl C scale source).2.1
  unfold frontierSourceHSConsistency sourceHSConsistencyProgram
  simpa only [hf, hs, hm, graphSourceSearchInput_eq_pair, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    sourceHSControlProgram, sourceHSDegreeRuler, sourceHSGridRuler, List.length_replicate] using h

end BinaryPolynomial
end
end PCP.HarshaSudan

