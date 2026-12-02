import PCP.HarshaSudan.Encoded.Composition.Decode
import PCP.HarshaSudan.Encoded.Composition.FrontierGeometry
import PCP.HarshaSudan.Encoded.Cube.Queries
import PCP.HarshaSudan.Encoded.PrimeField.Affine

/-!
# The interpolation points of the composed curve in `FP`

The curve of the composed verifier (Arora–Sudan Lemma 31, as used by Harsha–Sudan) passes through
`5 + p + 1` points: the five query points of the cube verifier, the `p` projected block anchors,
and the low-degree-test point on the sampled plane. `primeComposedGeometryProgram p t slot`
computes the point in position `slot` from the sampler configuration and the encoded sample, and is
computable in polynomial time. `primeComposedGeometryProgram_eq` shows that on an encoded sample over `ZMod q` it outputs
the code of `composedCurvePoints` for the cube circuit verifier.
-/

namespace PCP.HarshaSudan
open AroraSudan AroraSafra
open UniqueGames.DKKMS

theorem frontierPrimePointSampler_eq_program (t : ℕ) (q m cap tape : List Bool) :
    frontierPrimePointSampler t q m cap tape =
      primePointSamplerProgram t (wirePair q (wirePair m (wirePair cap tape))) := by
  change frontierPrimePointSampler t q m cap tape =
    primePointSamplerProgram t
      (UniqueGames.DKKMS.wirePair q (UniqueGames.DKKMS.wirePair m (UniqueGames.DKKMS.wirePair cap tape)))
  simp only [primePointSamplerProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primePointSamplerProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (t : ℕ) {q m cap tape : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits)
    (hm : ComputableInPolyTime m enc encBits)
    (hc : ComputableInPolyTime cap enc encBits)
    (ht : ComputableInPolyTime tape enc encBits) :
    ComputableInPolyTime (fun x => primePointSamplerProgram t
      (wirePair (q x) (wirePair (m x) (wirePair (cap x) (tape x))))) enc encBits :=
  (frontierPrimePointSampler_computableInPolyTime t hq hm hc ht).of_enc_eq fun a =>
    congrArg encBits (frontierPrimePointSampler_eq_program t (q a) (m a) (cap a) (tape a)).symm

/-- The interpolation point in position `slot` of the composed curve: slots `0, …, 4` are the cube
verifier's query points, slots `5, …, 4 + p` the projected block anchors, and the last slot the
point of the sampled plane at the sampled coordinates. The input is
`wirePair config (wirePair gridSize (wirePair addressDimension sampleCode))`, where `config` is the sampler
configuration and the sizes are unary. -/
def primeComposedGeometryProgram (p t : ℕ) (slot : Fin (5+p+1)) (bits : List Bool) : List Bool :=
  frontierComposedGeometry p t slot (wirePairPrefix bits)
    (wirePairPrefix (wirePairSuffix bits))
    (wirePairPrefix (wirePairSuffix (wirePairSuffix bits)))
    (wirePairSuffix (wirePairSuffix (wirePairSuffix bits)))

open UniqueGames.DKKMS in
theorem frontierComposedGeometry_eq_program (p t : ℕ) (slot : Fin (5 + p + 1))
    (config k mv sample : List Bool) :
    frontierComposedGeometry p t slot config k mv sample =
      primeComposedGeometryProgram p t slot (wirePair config (wirePair k (wirePair mv sample))) := by
  simp only [primeComposedGeometryProgram, wirePairPrefix_wirePair,
    wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primeComposedGeometryProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (p t : ℕ) (slot : Fin (5 + p + 1)) {config k mv sample : α → List Bool}
    (hc : ComputableInPolyTime config enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hv : ComputableInPolyTime mv enc encBits) (hs : ComputableInPolyTime sample enc encBits) :
    ComputableInPolyTime (fun x => primeComposedGeometryProgram p t slot
      (wirePair (config x) (wirePair (k x) (wirePair (mv x) (sample x))))) enc encBits :=
  (frontierComposedGeometry_computableInPolyTime p t slot hc hk hv hs).of_enc_eq fun a =>
    congrArg encBits (frontierComposedGeometry_eq_program p t slot (config a) (k a) (mv a) (sample a)).symm


/-- On an encoded sample `s` over `ZMod q` with well-formed parameter words,
`primeComposedGeometryProgram` outputs the code of the `slot`-th point of `composedCurvePoints`
for the cube circuit verifier with block projection `cubeBlockProjection tag`. -/
theorem primeComposedGeometryProgram_eq {q u p r k : ℕ} [Fact q.Prime]
    (hcap : k ≤ q) (hH : (primeCubeGrid q k hcap).Nonempty) (hp : p < k) (t : ℕ)
    (qword mword rword r₂word cap kword mvword : List Bool)
    (hq : qword.length = q) (hm : mword.length = 4*(u+1)+4*(u+1)+1)
    (hk : kword.length = k) (hmv : mvword.length = u+1) (hc : q^(4*(u+1)) ≤ cap.length)
    (lit : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) (u+1) →
      Cube.Addr (primeCubeGrid q k hcap) (u+1))
    (pol : Fin 3 → Cube.Addr (primeCubeGrid q k hcap) (u+1) → ZMod q)
    (s : ComposedSample (ZMod q) (4*(u+1)+4*(u+1)+1) r
      (Nat.clog 2 (q^(4*(u+1)))+t) p 5) (slot : Fin (5+p+1)) :
    let tag : Fin p → primeCubeGrid q k hcap := fun j =>
      primeCubeGridEquiv q k hcap ⟨j.val,j.isLt.trans hp⟩
    primeComposedGeometryProgram p t slot
        (wirePair (wirePair qword (wirePair mword (wirePair rword (wirePair r₂word cap))))
          (wirePair kword (wirePair mvword (primeComposedSampleBits s)))) =
      primeVectorBits (composedCurvePoints
        (tapeCircuitVerifier (m := 4*(u+1)+4*(u+1)+1)
          (h := 4*(u+1)*((primeCubeGrid q k hcap).card-1)) (k := (primeCubeGrid q k hcap).card)
          (primePointSampler q (4*(u+1)) t))
        (cubeBlockProjection tag) (fun _ : RandTape r => cubeCircuit (primeCubeGrid q k hcap) hH (u+1) lit pol)
        s slot) := by
  dsimp only
  let tag : Fin p → primeCubeGrid q k hcap := fun j =>
    primeCubeGridEquiv q k hcap ⟨j.val,j.isLt.trans hp⟩
  let C := cubeCircuit (primeCubeGrid q k hcap) hH (u+1) lit pol
  let V := tapeCircuitVerifier (m := 4*(u+1)+4*(u+1)+1)
    (h := 4*(u+1)*((primeCubeGrid q k hcap).card-1)) (k := (primeCubeGrid q k hcap).card)
    (primePointSampler q (4*(u+1)) t)
  change _ = primeVectorBits (composedCurvePoints V (cubeBlockProjection tag)
    (fun _ : RandTape r => C) s slot)
  by_cases h₅ : slot.val < 5
  · let j : Fin 5 := ⟨slot.val,h₅⟩
    have hslot : slot = Fin.castSucc (Fin.castAdd p j) := Fin.ext rfl
    have hquery : composedCurvePoints V (cubeBlockProjection tag) (fun _ : RandTape r => C) s slot =
        C.queryTuple (primePointSampler q (4*(u+1)) t s.inner) j := by
      rw [hslot]
      exact curvePoints_query _ _ _ j
    rw [hquery]
    simp only [primeComposedGeometryProgram, frontierComposedGeometry,
      primeComposedSampleBits_eq_wirePair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierPrimePointSampler_eq_program, frontierCubeQuery_eq_program,
      frontierBlockProjection_eq_program, frontierPlanePoint_eq_program, h₅, ↓reduceDIte, hmv]
    have hsample := primePointSamplerProgram_zmod t qword (List.replicate (4*(u+1)) false) cap hq
      (by simp) hc s.inner
    rw [hsample]
    exact cubeQueryProgram_zmod hcap hH qword kword mvword hq hk hmv lit pol _ j
  · by_cases hb : slot.val < 5+p
    · let j : Fin p := ⟨slot.val-5,by omega⟩
      have hslot : slot = Fin.castSucc (Fin.natAdd 5 j) := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_natAdd]
        dsimp only [j]
        omega
      have hquery : composedCurvePoints V (cubeBlockProjection tag) (fun _ : RandTape r => C) s slot =
          (cubeBlockProjection tag).rho j (s.anchors j) := by
        rw [hslot]
        exact curvePoints_block _ _ _ j
      rw [hquery]
      have hword := BinaryPolynomial.take_drop_flatten_of_length
        ((4*(u+1)+4*(u+1)+1)*Nat.clog 2 q)
        (List.ofFn fun j : Fin p => primeVectorBits (s.anchors j))
        (by intro block hblock; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hblock
            simp only [primeVectorBits_length, List.length_replicate]) j.val
        (by simpa only [List.length_ofFn] using j.isLt)
      simp only [List.getElem_ofFn] at hword
      simp only [primeComposedGeometryProgram, frontierComposedGeometry,
      primeComposedSampleBits_eq_wirePair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierPrimePointSampler_eq_program, frontierCubeQuery_eq_program,
      frontierBlockProjection_eq_program, frontierPlanePoint_eq_program, h₅, hb, ↓reduceDIte, ↓reduceIte, hq, hm, max_eq_right (Fact.out : q.Prime).two_le]
      change primeBlockProjectionProgram j.val (wirePair qword (wirePair mword _)) = _
      rw [hword]
      change primeBlockProjectionProgram j.val
        (wirePair qword (wirePair mword (primeVectorBits (s.anchors j)))) = _
      have htag : (tag j).val.val = j.val := by
        change (j.val : ZMod q).val = j.val
        exact ZMod.val_natCast_of_lt ((j.isLt.trans hp).trans_le hcap)
      rw [← htag]
      exact
        primeBlockProjectionProgram_eq tag j qword mword hq hm (s.anchors j)
    · have hslot : slot = Fin.last (5+p) := by apply Fin.ext; have := slot.isLt; simp; omega
      have hquery : composedCurvePoints V (cubeBlockProjection tag) (fun _ : RandTape r => C) s slot =
          s.ldtPoint := by
        rw [hslot]
        exact curvePoints_anchor _ _ _
      rw [hquery]
      simp only [primeComposedGeometryProgram, frontierComposedGeometry,
      primeComposedSampleBits_eq_wirePair, wirePairPrefix_wirePair, wirePairSuffix_wirePair, frontierPrimePointSampler_eq_program, frontierCubeQuery_eq_program,
      frontierBlockProjection_eq_program, frontierPlanePoint_eq_program, h₅, hb, ↓reduceDIte, ↓reduceIte]
      simpa only [ComposedSample.ldtPoint] using
        primePlanePointProgram_eq qword mword hq hm s.plane s.coords

end PCP.HarshaSudan
