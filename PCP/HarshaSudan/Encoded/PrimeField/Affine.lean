import PCP.HarshaSudan.Encoded.PrimeField.Sampler
import PCP.HarshaSudan.AroraSafra.Arithmetization
import PCP.HarshaSudan.Encoded.PrimeField.FrontierAffine
import UniqueGames.DKKMS.WirePairReader

/-!
# Affine maps on encoded prime-field vectors

Two affine maps on vectors over `ZMod q`, `q` prime, in the compact canonical encoding
`primeVectorBits`, computed coordinate by coordinate in polynomial time: the evaluation of a plane
`a + t₀ b + t₁ c` at parameters `(t₀, t₁)` (`primePlanePointProgram`, equal to `HSPlane.pointAt` by
`primePlanePointProgram_eq`), and the block projection `rho j` of `cubeBlockProjection`
(`primeBlockProjectionProgram`, `primeBlockProjectionProgram_eq`).
-/

namespace PCP.HarshaSudan
open AroraSudan AroraSafra
open UniqueGames.DKKMS (wirePair wirePairPrefix wirePairSuffix wirePairPrefix_wirePair wirePairSuffix_wirePair)

/-- Coordinate `i` of the plane point `a + t₀ b + t₁ c` as a natural number, reduced modulo
`max 2 q`; `plane` encodes `(a, b, c)` and `coords` encodes `(t₀, t₁)`. -/
def primePlanePointValue (q : ℕ) (plane coords : List Bool) (i : ℕ) : ℕ :=
  (primeCoordinateValue q (wirePairPrefix plane) i +
    primeCoordinateValue q coords 0 * primeCoordinateValue q (wirePairPrefix (wirePairSuffix plane)) i +
    primeCoordinateValue q coords 1 * primeCoordinateValue q (wirePairSuffix (wirePairSuffix plane)) i)%(max 2 q)


theorem primePlanePointValue_zmod {q m : ℕ} [Fact q.Prime]
    (plane : HSPlane (ZMod q) m) (coords : Fin 2 → ZMod q) (i : Fin m) :
    primePlanePointValue q (wirePair (primeVectorBits plane.1)
      (wirePair (primeVectorBits plane.2.1) (primeVectorBits plane.2.2)))
      (primeVectorBits coords) i.val = (plane.pointAt coords i).val := by
  simp only [primePlanePointValue, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [primeCoordinateValue_encode plane.1 i, primeCoordinateValue_encode plane.2.1 i,
    primeCoordinateValue_encode plane.2.2 i, primeCoordinateValue_encode coords ⟨0,by decide⟩,
    primeCoordinateValue_encode coords ⟨1,by decide⟩]
  rw [show (⟨0,by decide⟩ : Fin 2) = (0 : Fin 2) by decide,
    show (⟨1,by decide⟩ : Fin 2) = (1 : Fin 2) by decide]
  have h : (((plane.1 i).val+(coords 0).val*(plane.2.1 i).val+
      (coords 1).val*(plane.2.2 i).val : ℕ) : ZMod q) = plane.pointAt coords i := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, HSPlane.pointAt]
  simpa only [ZMod.val_natCast, max_eq_right (Fact.out : q.Prime).two_le] using congrArg ZMod.val h

/-- The plane point `a + t₀ b + t₁ c` in `(ZMod q)^m`, encoded coordinatewise. The input is
`wirePair (unary q) (wirePair (unary m) (wirePair plane coords))`. -/
def primePlanePointProgram (bits : List Bool) : List Bool :=
  let q := wirePairPrefix bits
  let m := wirePairPrefix (wirePairSuffix bits)
  let plane := wirePairPrefix (wirePairSuffix (wirePairSuffix bits))
  let coords := wirePairSuffix (wirePairSuffix (wirePairSuffix bits))
  frontierPlanePoint q m plane coords

open UniqueGames.DKKMS in
theorem frontierPlanePoint_eq_program (q m plane coords : List Bool) :
    frontierPlanePoint q m plane coords =
      primePlanePointProgram (wirePair q (wirePair m (wirePair plane coords))) := by
  simp only [primePlanePointProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem primePlanePointProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {q m : α → List Bool} {plane coords : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hp : ComputableInPolyTime plane enc encBits) (hc : ComputableInPolyTime coords enc encBits) :
    ComputableInPolyTime (fun x => primePlanePointProgram
      (wirePair (q x) (wirePair (m x) (wirePair (plane x) (coords x))))) enc encBits :=
  (frontierPlanePoint_computableInPolyTime hq hm hp hc).of_enc_eq fun x =>
    congrArg encBits (frontierPlanePoint_eq_program (q x) (m x) (plane x) (coords x)).symm


theorem primePlanePointProgram_eq {q m : ℕ} [Fact q.Prime]
    (qword mword : List Bool) (hq : qword.length = q) (hm : mword.length = m)
    (plane : HSPlane (ZMod q) m) (coords : Fin 2 → ZMod q) :
    primePlanePointProgram (wirePair qword (wirePair mword
      (wirePair (wirePair (primeVectorBits plane.1)
        (wirePair (primeVectorBits plane.2.1) (primeVectorBits plane.2.2))) (primeVectorBits coords)))) =
      primeVectorBits (plane.pointAt coords) := by
  have hrows : (List.range m).map (fun i => primeEncodeValue q
      (primePlanePointValue q (wirePair (primeVectorBits plane.1)
        (wirePair (primeVectorBits plane.2.1) (primeVectorBits plane.2.2))) (primeVectorBits coords) i)) =
      List.ofFn (fun i : Fin m => primeEncodeValue q (plane.pointAt coords i).val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [primePlanePointValue_zmod plane coords ⟨i,by simpa using hi'⟩]
  simp only [primePlanePointProgram, frontierPlanePoint, frontierPlanePointValue,
    frontierPrimeEncodeValue_eq, frontierPrimeCoordinateValue_eq,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hm, List.flatMap_def,
    primeVectorBits]
  simp only [primePlanePointValue, wirePairPrefix_wirePair, wirePairSuffix_wirePair, primeVectorBits] at hrows
  exact congrArg List.flatten hrows

theorem primePlanePointProgram_length (bits : List Bool) :
    (primePlanePointProgram bits).length =
      (wirePairPrefix (wirePairSuffix bits)).length*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp [primePlanePointProgram,
    frontierPlanePoint, frontierPrimeEncodeValue_eq,
    List.length_flatMap, primeEncodeValue_length]

/-- Coordinate `i` of the block projection of `point`: the tag at coordinate `0`, `0` at the last
coordinate `m - 1` (the split selector), and coordinate `i` of `point` otherwise. -/
def primeBlockProjectionValue (q m tag : ℕ) (point : List Bool) (i : ℕ) : ℕ :=
  if i = 0 then tag else if i+1 = m then 0 else primeCoordinateValue q point i


theorem primeBlockProjectionValue_zmod {q u p : ℕ} [Fact q.Prime] {H : Finset (ZMod q)}
    (tag : Fin p → H) (j : Fin p)
    (x : Fin (4*(u+1)+4*(u+1)+1) → ZMod q) (i : Fin (4*(u+1)+4*(u+1)+1)) :
    primeBlockProjectionValue q (4*(u+1)+4*(u+1)+1) (tag j).val.val (primeVectorBits x) i.val =
      ((cubeBlockProjection tag).rho j x i).val := by
  have hlast : i = Fin.last (4*(u+1)+4*(u+1)) ↔ i.val+1 = 4*(u+1)+4*(u+1)+1 := by
    constructor
    · intro h; subst i; rfl
    · intro h; apply Fin.ext; simp only [Fin.val_last]; omega
  simp only [primeBlockProjectionValue, BlockProjection.rho, cubeBlockProjection, hlast]
  by_cases hz : i.val = 0
  · simp only [hz, ↓reduceIte, MvPolynomial.eval_C]
  · simp only [hz, ↓reduceIte]
    by_cases hl : i.val+1 = 4*(u+1)+4*(u+1)+1
    · simp only [hl, ↓reduceIte, map_zero, ZMod.val_zero]
    · simp only [hl, ↓reduceIte, MvPolynomial.eval_X]
      exact primeCoordinateValue_encode x i

/-- The block projection of `cubeBlockProjection` with prover tag `tag`, encoded coordinatewise. The
input is `wirePair (unary q) (wirePair (unary m) point)`. -/
def primeBlockProjectionProgram (tag : ℕ) (bits : List Bool) : List Bool :=
  let q := wirePairPrefix bits
  let m := wirePairPrefix (wirePairSuffix bits)
  let point := wirePairSuffix (wirePairSuffix bits)
  frontierBlockProjection tag q m point

theorem frontierBlockProjection_eq_program (tag : ℕ) (q m point : List Bool) :
    frontierBlockProjection tag q m point = primeBlockProjectionProgram tag (wirePair q (wirePair m point)) := by
  simp only [primeBlockProjectionProgram,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem primeBlockProjectionProgram_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (tag : ℕ) {q m point : α → List Bool}
    (hq : ComputableInPolyTime q enc encBits) (hm : ComputableInPolyTime m enc encBits)
    (hp : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => primeBlockProjectionProgram tag
      (wirePair (q x) (wirePair (m x) (point x)))) enc encBits :=
  (frontierBlockProjection_computableInPolyTime tag hq hm hp).of_enc_eq fun a =>
    congrArg encBits (frontierBlockProjection_eq_program tag (q a) (m a) (point a)).symm


theorem primeBlockProjectionProgram_eq {q u p : ℕ} [Fact q.Prime] {H : Finset (ZMod q)}
    (tag : Fin p → H) (j : Fin p) (qword mword : List Bool)
    (hq : qword.length = q) (hm : mword.length = 4*(u+1)+4*(u+1)+1)
    (x : Fin (4*(u+1)+4*(u+1)+1) → ZMod q) :
    primeBlockProjectionProgram (tag j).val.val (wirePair qword (wirePair mword (primeVectorBits x))) =
      primeVectorBits ((cubeBlockProjection tag).rho j x) := by
  have hrows : (List.range (4*(u+1)+4*(u+1)+1)).map (fun i => primeEncodeValue q
      (primeBlockProjectionValue q (4*(u+1)+4*(u+1)+1) (tag j).val.val (primeVectorBits x) i)) =
      List.ofFn (fun i : Fin (4*(u+1)+4*(u+1)+1) =>
        primeEncodeValue q ((cubeBlockProjection tag).rho j x i).val) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [primeBlockProjectionValue_zmod tag j x ⟨i,by simpa only [List.length_ofFn] using hi'⟩]
  simp only [primeBlockProjectionProgram,
    frontierBlockProjection, frontierBlockProjectionValue,
    frontierPrimeEncodeValue_eq, frontierPrimeCoordinateValue_eq,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, hq, hm, List.flatMap_def,
    primeVectorBits]
  exact congrArg List.flatten hrows

theorem primeBlockProjectionProgram_length (tag : ℕ) (bits : List Bool) :
    (primeBlockProjectionProgram tag bits).length =
      (wirePairPrefix (wirePairSuffix bits)).length*Nat.clog 2 (max 2 (wirePairPrefix bits).length) := by
  simp [primeBlockProjectionProgram,
    frontierBlockProjection, frontierPrimeEncodeValue_eq,
    List.length_flatMap, primeEncodeValue_length]


end PCP.HarshaSudan
