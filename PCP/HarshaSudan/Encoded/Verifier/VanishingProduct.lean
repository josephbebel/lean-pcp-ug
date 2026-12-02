import PCP.HarshaSudan.Encoded.Verifier.ArbitraryGridProduct
import PCP.HarshaSudan.Encoded.Verifier.FrontierVanishing
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.MIP.CanonicalGrid
import PCP.HarshaSudan.Varieties
import Mathlib.RingTheory.AdjoinRoot
import PCP.HarshaSudan.Encoded.APPrime.Amplification
import PCP.HarshaSudan.Encoded.APPrime.SelectedTensor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

/-!
# The vanishing polynomial on a prefix grid

A word program for the vanishing polynomial `zS S = ∏ i < r, ∏ s ∈ S, (yᵢ - s)` of the canonical
grid `S` of the first `N` field elements, in fixed dimension `r`, evaluated at a point read from
the random tape. `frontierHSVanishing_computableInPolyTime` gives the Frontier runtime bound, and
`vanishingProgram_eval_zS` that it computes `MvPolynomial.eval y (zS S)`.
-/

namespace PCP.HarshaSudan
section
namespace HSVanishingProduct

open PCP.HarshaSudan.BinaryPolynomial Polynomial UniqueGames.DKKMS

open Cslib.AffineDisperser.Li in
theorem frontierHSGridProduct_value (lower y : List Bool) (size skip : ℕ) :
    let phi := AdjoinRoot.mk (modulus lower)
    phi (decode (frontierHSGridProduct lower y size skip)) =
      ∏ i ∈ Finset.range size, if i = skip then 1 else
        phi (decode y) + phi (decode (Cslib.BitString.lowBits lower.length i).reverse) := by
  let phi := AdjoinRoot.mk (modulus lower)
  have hadd (a b : List Bool) : phi (decode (polyAdd a b)) = phi (decode a) + phi (decode b) := by
    rw [← frontierPolyOfBits_eq_decode, polyOfBits_polyAdd, map_add,
      frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  have hmul (a b : List Bool) :
      phi (decode (frontierGraphModularMul lower a b)) = phi (decode a) * phi (decode b) := by
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode,
      polyOfBits_polyMul, map_mul, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  change phi (decode (frontierHSGridProduct lower y size skip)) = _
  induction size with
  | zero => simp [frontierHSGridProduct, phi, decode, bit]
  | succ n ih =>
    unfold frontierHSGridProduct at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hmul, ih, Finset.prod_range_succ]
    by_cases h : n = skip
    · simp [h, phi, decode, bit]
    · simp only [h, ite_false, hadd, phi]

open Cslib.AffineDisperser.Li in
theorem frontierHSVanishing_value (r : ℕ) (lower tape : List Bool) (size : ℕ) :
    let phi := AdjoinRoot.mk (modulus lower)
    phi (decode (frontierHSVanishing r lower tape size)) =
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range size,
        (phi (decode (frontierFieldSlot lower.length tape i)) +
          phi (decode (Cslib.BitString.lowBits lower.length j).reverse)) := by
  let phi := AdjoinRoot.mk (modulus lower)
  have hmul (a b : List Bool) :
      phi (decode (frontierGraphModularMul lower a b)) = phi (decode a) * phi (decode b) := by
    unfold frontierGraphModularMul
    rw [frontierRemainder_decode, mk_mod, ← frontierPolyOfBits_eq_decode,
      polyOfBits_polyMul, map_mul, frontierPolyOfBits_eq_decode, frontierPolyOfBits_eq_decode]
  change phi (decode (frontierHSVanishing r lower tape size)) = _
  induction r with
  | zero => simp [frontierHSVanishing, phi, decode, bit]
  | succ n ih =>
    unfold frontierHSVanishing at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hmul, ih, Finset.prod_range_succ]
    dsimp only [phi]
    rw [frontierHSGridProduct_value]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hj))]

/-- The factor `∏ q < N, (y + s_q)` contributed by the field slot `y` of `tape` at `index`, where
`ctrl = wirePair lower (wirePair N tape)` and `s_q` runs over the canonical grid. -/
def vanishingFactor (ctrl : List Bool) (index : ℕ) : List Bool :=
  let lower := wirePairPrefix ctrl
  let N := wirePairPrefix (wirePairSuffix ctrl)
  let tape := wirePairSuffix (wirePairSuffix ctrl)
  let y := frontierFieldSlot lower.length tape index
  PCP.HarshaSudan.HSArbitraryGridProduct.gridProductProgram
    (wirePair lower (wirePair N (wirePair y N)))

/-- The `i`-th field slot of the tape in `ctrl`, as an element of `𝔽₂[X]/(modulus lower)`. -/
noncomputable def vanishingPoint (ctrl : List Bool) (i : ℕ) :
    AdjoinRoot (modulus (wirePairPrefix ctrl)) :=
  let lower := wirePairPrefix ctrl
  let tape := wirePairSuffix (wirePairSuffix ctrl)
  AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length tape i))

/-- The decoded value of `vanishingFactor` at coordinate `i`. -/
noncomputable def vanishingCoordinateFactor (ctrl : List Bool) (i : ℕ) :
    AdjoinRoot (modulus (wirePairPrefix ctrl)) :=
  AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
    (decode (vanishingFactor ctrl i))

/-- The product of the first `n` coordinate factors. -/
def vanishingWord (r : ℕ) (ctrl : List Bool) : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
      let lower := wirePairPrefix ctrl
      let factor := vanishingFactor ctrl n
      frontierGraphModularMul lower (vanishingWord r ctrl n) factor

/-- The vanishing product over the first `r` tape coordinates. -/
def vanishingProgram (r : ℕ) (ctrl : List Bool) : List Bool :=
  vanishingWord r ctrl r

theorem vanishingProgram_eq (r : ℕ) (ctrl : List Bool) :
    vanishingProgram r ctrl = vanishingWord r ctrl r :=
  rfl

theorem vanishingWord_length_le (r : ℕ) (ctrl : List Bool) (n : ℕ) :
    (vanishingWord r ctrl n).length ≤ max 1 (wirePairPrefix ctrl).length := by
  induction n with
  | zero => simp [vanishingWord]
  | succ n ih =>
      simp only [vanishingWord]
      have hm := frontierGraphModularMul_length_le (wirePairPrefix ctrl)
        (vanishingWord r ctrl n) (vanishingFactor ctrl n)
      exact hm.trans (le_max_of_le_right le_rfl)

theorem vanishingWord_value (r : ℕ) (ctrl : List Bool) (n : ℕ)
    [Fact (Irreducible (modulus (wirePairPrefix ctrl)))] :
    AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
        (decode (vanishingWord r ctrl n)) =
      ∏ i ∈ Finset.range n, vanishingCoordinateFactor ctrl i := by
  induction n with
  | zero => simp [vanishingWord, vanishingCoordinateFactor, decode, bit]
  | succ n ih =>
      rw [vanishingWord, frontierGraphModularMul_reflect, ih,
        Finset.prod_range_succ]
      rfl

theorem vanishingProgram_value (r : ℕ) (ctrl : List Bool)
    [Fact (Irreducible (modulus (wirePairPrefix ctrl)))] :
    AdjoinRoot.mk (modulus (wirePairPrefix ctrl))
        (decode (vanishingProgram r ctrl)) =
      ∏ i ∈ Finset.range r, vanishingCoordinateFactor ctrl i := by
  rw [vanishingProgram_eq, vanishingWord_value]

theorem frontierHSGridProduct_eq_legacy (lower y N : List Bool) (skip : ℕ)
    (hsize : 0 < N.length) (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSGridProduct lower y N.length skip)) =
      AdjoinRoot.mk (modulus lower) (decode (HSArbitraryGridProduct.gridProductProgram
        (wirePair lower (wirePair N (wirePair y (List.replicate skip true)))))) := by
  let ctrl := wirePair lower (wirePair N (wirePair y (List.replicate skip true)))
  let : Fact (Irreducible (modulus (UniqueGames.DKKMS.wirePairPrefix ctrl))) :=
    ⟨by simpa only [ctrl, wirePairPrefix_wirePair]
      using (Fact.out (p := Irreducible (modulus lower)))⟩
  have h := HSArbitraryGridProduct.gridProductProgram_value ctrl
  simp only [ctrl, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate] at h
  let P (lo : List Bool) : Prop :=
    AdjoinRoot.mk (modulus lo) (decode (HSArbitraryGridProduct.gridProductProgram ctrl)) =
      ∏ i ∈ Finset.range N.length, if i = skip then 1 else
        AdjoinRoot.mk (modulus lo) (decode (Cslib.AffineDisperser.Li.polyAdd y (frontierHSNodeDigit lower.length N.length i 0)))
  change P (UniqueGames.DKKMS.wirePairPrefix ctrl) at h
  have he : UniqueGames.DKKMS.wirePairPrefix ctrl = lower := by
    simp only [ctrl, wirePairPrefix_wirePair]
  have h' : P lower := he ▸ h
  dsimp only [P, ctrl] at h'
  rw [frontierHSGridProduct_value, h']
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp [frontierHSNodeDigit, Nat.mod_eq_of_lt hi', decode_frontierPolyAdd, map_add]

theorem frontierHSVanishing_eq_legacy (r : ℕ) (lower tape : List Bool) (size : ℕ)
    (hsize : 0 < size) (hcap : size ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower) (decode (frontierHSVanishing r lower tape size)) =
      AdjoinRoot.mk (modulus lower) (decode (vanishingProgram r
        (wirePair lower (wirePair (List.replicate size true) tape)))) := by
  let ctrl := wirePair lower (wirePair (List.replicate size true) tape)
  let : Fact (Irreducible (modulus (wirePairPrefix ctrl))) :=
    ⟨by simpa only [ctrl, wirePairPrefix_wirePair] using (Fact.out (p := Irreducible (modulus lower)))⟩
  have h := vanishingProgram_value r ctrl
  simp only [ctrl, vanishingCoordinateFactor, vanishingFactor, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_replicate] at h
  let P (lo : List Bool) : Prop :=
    AdjoinRoot.mk (modulus lo) (decode (vanishingProgram r ctrl)) =
      ∏ i ∈ Finset.range r, AdjoinRoot.mk (modulus lo)
        (decode (HSArbitraryGridProduct.gridProductProgram
          (wirePair lower (wirePair (List.replicate size true)
            (wirePair (frontierFieldSlot lower.length tape i) (List.replicate size true))))))
  change P (wirePairPrefix ctrl) at h
  have he : wirePairPrefix ctrl = lower := by simp [ctrl]
  have h' : P lower := he ▸ h
  dsimp only [P, ctrl] at h'
  rw [frontierHSVanishing_value, h']
  apply Finset.prod_congr rfl
  intro i _
  rw [← frontierHSGridProduct_eq_legacy lower _ (List.replicate size true) size
    (by simpa using hsize) (by simpa using hcap),
    frontierHSGridProduct_value]
  simp only [List.length_replicate]
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (ne_of_lt (Finset.mem_range.mp hj))]

theorem frontierHSVanishing_decode_eq_legacy (r : ℕ) (lower tape : List Bool) (size : ℕ)
    (houter : 0 < lower.length) (hsize : 0 < size) (hcap : size ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    decode (frontierHSVanishing r lower tape size) =
      decode (vanishingProgram r (wirePair lower (wirePair (List.replicate size true) tape))) := by
  have ha : (frontierHSVanishing r lower tape size).length ≤ lower.length := by
    unfold frontierHSVanishing
    cases r with
    | zero => simp; omega
    | succ n =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      unfold frontierGraphModularMul
      exact frontierRemainder_length_le lower _
  have hb : (vanishingProgram r (wirePair lower (wirePair (List.replicate size true) tape))).length ≤
      lower.length := by
    rw [vanishingProgram_eq]
    simpa only [wirePairPrefix_wirePair, max_eq_right (show 1 ≤ lower.length by omega)] using
      vanishingWord_length_le r (wirePair lower (wirePair (List.replicate size true) tape)) r
  exact decode_eq_of_mk_eq_of_length ha hb
    (frontierHSVanishing_eq_legacy r lower tape size hsize hcap)

theorem fullGridProduct_value (lower N x : List Bool)
    (hN : 0 < N.length)
    (hcap : N.length ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    AdjoinRoot.mk (modulus lower)
        (decode (HSArbitraryGridProduct.gridProductProgram
          (wirePair lower (wirePair N (wirePair x N))))) =
      Finset.univ.prod (fun q : Fin N.length =>
        AdjoinRoot.mk (modulus lower) (decode x) +
          PCP.HarshaSudan.canonicalGridEmbedding
            (BinaryPolynomial.quotientCoeffEquiv (modulus lower) lower.length
              (modulus_monic lower)
              (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower)))
            hcap q) := by
  let ctrl := wirePair lower (wirePair N (wirePair x N))
  have hirr : Irreducible (modulus (UniqueGames.DKKMS.wirePairPrefix ctrl)) := by
    simpa only [ctrl, wirePairPrefix_wirePair] using
      (Fact.out (p := Irreducible (modulus lower)))
  let : Fact (Irreducible (modulus (UniqueGames.DKKMS.wirePairPrefix ctrl))) := ⟨hirr⟩
  have hp := HSArbitraryGridProduct.gridProductProgram_value ctrl
  simp only [ctrl, wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hp
  let P (lo : List Bool) : Prop :=
    AdjoinRoot.mk (modulus lo)
        (decode (HSArbitraryGridProduct.gridProductProgram ctrl)) =
      ∏ q ∈ Finset.range N.length,
        if q = N.length then 1 else
          AdjoinRoot.mk (modulus lo)
            (decode (Cslib.AffineDisperser.Li.polyAdd x (frontierHSNodeDigit lower.length N.length q 0)))
  change P (UniqueGames.DKKMS.wirePairPrefix ctrl) at hp
  have hlo : UniqueGames.DKKMS.wirePairPrefix ctrl = lower := by
    simp only [ctrl, wirePairPrefix_wirePair]
  have hpLower : P lower := Eq.mp (congrArg P hlo) hp
  dsimp only [P, ctrl] at hpLower
  rw [hpLower, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro q hq
  have hneq : q ≠ N.length := by omega
  rw [ite_eq_right hneq]
  have hdigit : frontierHSNodeDigit lower.length N.length q.val 0 =
      List.ofFn ((boolFunIndex lower.length).symm (Fin.castLE hcap q)) := by
    simpa [Fin.castLE, frontierHSNodeDigit, Nat.mod_eq_of_lt q.isLt,
      Nat.mod_eq_of_lt (q.isLt.trans_le hcap)] using
      frontierGridDigit_eq_index lower.length q.val 0
  rw [hdigit, decode_frontierPolyAdd]
  change (AdjoinRoot.mk (modulus lower))
      (decode x + decode (List.ofFn ((boolFunIndex lower.length).symm
        (Fin.castLE hcap q)))) = _
  rw [map_add]
  rfl

/-- Correctness of `vanishingProgram`: on `wirePair lower (wirePair N R)` it decodes to the vanishing
polynomial `zS S` of the canonical grid `S` of size `N`, evaluated at the point whose coordinates
are the field slots of `R`. -/
theorem vanishingProgram_eval_zS (r : ℕ) (lower : List Bool) (N : ℕ)
    (R : RandTape (lower.length * r))
    (hN : 0 < N) (hcap : N ≤ 2 ^ lower.length)
    [Fact (Irreducible (modulus lower))] :
    let bits := BinaryPolynomial.quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let Nword := List.replicate N true
    let hcapWord : Nword.length ≤ 2 ^ lower.length := by simpa [Nword] using hcap
    let S := PCP.HarshaSudan.canonicalGrid bits hcapWord
    let y : Fin r → AdjoinRoot (modulus lower) := fun i =>
      AdjoinRoot.mk (modulus lower)
        (decode (List.ofFn (mipTapeSlots lower.length r R i)))
    AdjoinRoot.mk (modulus lower)
      (decode (vanishingProgram r
        (wirePair lower (wirePair (List.replicate N true) (List.ofFn R))))) =
      MvPolynomial.eval y (zS S) := by
  classical
  let bits := BinaryPolynomial.quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let tape := List.ofFn R
  let Nword := List.replicate N true
  have hcapWord : Nword.length ≤ 2 ^ lower.length := by simpa [Nword] using hcap
  let S := PCP.HarshaSudan.canonicalGrid bits hcapWord
  let ctrl := wirePair lower (wirePair Nword tape)
  have hctrl : wirePairPrefix ctrl = lower := by simp [ctrl]
  let : Fact (Irreducible (modulus (wirePairPrefix ctrl))) :=
    ⟨by simpa [ctrl] using (Fact.out (p := Irreducible (modulus lower)))⟩
  let : CharP (AdjoinRoot (modulus lower)) 2 :=
    charP_of_injective_algebraMap
      (AdjoinRoot.coe_injective' (f := modulus lower)) 2
  let y : Fin r → AdjoinRoot (modulus lower) := fun i =>
    AdjoinRoot.mk (modulus lower)
      (decode (List.ofFn (mipTapeSlots lower.length r R i)))
  have hv := vanishingProgram_value r ctrl
  let P (lo : List Bool) : Prop :=
    AdjoinRoot.mk (modulus lo)
        (decode (vanishingProgram r (wirePair lower (wirePair Nword tape)))) =
      ∏ i ∈ Finset.range r,
        AdjoinRoot.mk (modulus lo)
          (decode (vanishingFactor (wirePair lower (wirePair Nword tape)) i))
  change P (wirePairPrefix ctrl) at hv
  have hvLower : P lower := Eq.mp (congrArg P hctrl) hv
  dsimp only [P, Nword, tape] at hvLower
  dsimp only [bits, S, y]
  rw [hvLower]
  rw [← Fin.prod_univ_eq_prod_range]
  rw [eval_zS]
  apply Finset.prod_congr rfl
  intro i hi
  have hslot : AdjoinRoot.mk (modulus lower)
      (decode (frontierFieldSlot lower.length tape i.val)) = y i := by
    simp only [y]
    rw [frontierFieldSlot_reflect R i]
  change AdjoinRoot.mk (modulus lower)
      (decode (vanishingFactor ctrl i.val)) =
    ∏ a ∈ S, (y i - a)
  simp only [vanishingFactor, ctrl]
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  simp only [Nword, tape]
  rw [fullGridProduct_value lower Nword
    (frontierFieldSlot lower.length tape i.val) (by simpa [Nword] using hN)
      (by simpa [Nword] using hcap)]
  · rw [hslot]
    simp only [Nword, S, canonicalGrid, bits]
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro q hq
    change y i + bits ((boolFunIndex lower.length).symm
      (Fin.castLE hcapWord q)) = y i - bits ((boolFunIndex lower.length).symm
      (Fin.castLE hcapWord q))
    rw [CharTwo.sub_eq_add]

end HSVanishingProduct
end
end PCP.HarshaSudan
