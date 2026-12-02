import PCP.BGHSV05.CSP.Universality

/-!
# A `UniAlgCSP` for a generalized de Bruijn coloring on a low-power subspace

`ProperWitnessScratch.construct`: for every Generalized de Bruijn Graph Coloring problem `P` and
size parameter `t`, there is a `UniAlgCSP t 18` instance `R` (Definition 6.1 of Ben-Sasson,
Goldreich, Harsha, Sudan and Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*) such that,
for every input `y : Fin K → Bool` with `K < 2 ^ t`, `P.Accepts' t K y ↔ R.Accepts' K hK.le y`.
The field is `AdjoinRoot q` for an irreducible `q` over `GF(2)` whose degree is set from the
parameters given by `exists_univariateFieldChoice`, and the subspace `H_t` is
`lowPowerSubmodule q carrierDim`, spanned by the first `carrierDim` powers of the root of `q`. `ProperWitness.exists_at` in
`PCP.BGHSV05.CSP.Universality` builds an instance of the same shape.
-/

namespace PCP.BGHSV05
section

noncomputable section

open PCP.BenSassonSudan
open PCP.BGHSV05.FixedAffineEmbedding

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

namespace ProperWitnessScratch

/-- Every Generalized de Bruijn Graph Coloring problem `P` has, for each `t`, a univariate
algebraic CSP `R : UniAlgCSP t 18` with `P.Accepts' t K y ↔ R.Accepts' K hK.le y` for every input
`y : Fin K → Bool` of length `K < 2 ^ t`. -/
theorem construct
    (P : GeneralizedDeBruijnGraphColoring) (t : ℕ) :
    ∃ (R : UniAlgCSP t 18),
      ∀ (K : ℕ) (y : Fin K → Bool) (hK : K < 2 ^ t),
        P.Accepts' t K y ↔ R.Accepts' K hK.le y := by
  classical
  have succ_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          n + 1 + 1 ≤ 2 * (n + 1) := by omega
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; simp [Nat.mul_comm]
  obtain ⟨choice⟩ := exists_univariateFieldChoice t
  have hkt : choice.k = t + 3 := choice.hk
  have hs1 : 1 < choice.s := choice.hs
  have hs0 : 0 < choice.s := by omega
  let cBits := Fintype.card P.Color + 1
  obtain ⟨q, hq, hqdeg0, hqirr⟩ :=
    exists_irreduciblePolynomial (choice.s + choice.k + cBits + 2) (by omega)
  have hqdeg : choice.s + (t + 3) < q.natDegree := by
    have hst : choice.s + (t + 3) = choice.s + choice.k := by
      rw [choice.hk]
    rw [hst, hqdeg0]
    omega
  have hlbound : (t + 3) ^ 2 < 2 ^ choice.s - 1 := by
    simpa [choice.hk] using choice.hlbound
  let : Fact (Irreducible q) := ⟨hqirr⟩
  let fBasis : Module.Basis (Fin q.natDegree) (ZMod 2) (AdjoinRoot q) :=
    (@AdjoinRoot.powerBasis' (ZMod 2) _ q hq).basis
  let : Module.Finite (ZMod 2) (AdjoinRoot q) :=
    Module.Finite.of_basis fBasis
  let : Finite (AdjoinRoot q) := Module.finite_of_finite (ZMod 2)
  let : Fintype (AdjoinRoot q) := Fintype.ofFinite (AdjoinRoot q)
  let : CharP (AdjoinRoot q) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.coe_injective' (f := q)) 2
  let carrierDim := max (choice.s + (t + 3) + 2) (cBits + 1)
  have hcarrier : carrierDim ≤ q.natDegree := by
    dsimp [carrierDim]
    rw [hqdeg0, hkt]
    apply max_le
    · omega
    · dsimp [cBits]
      omega
  let H : Submodule (ZMod 2) (AdjoinRoot q) := lowPowerSubmodule q carrierDim
  let hBasis : Module.Basis (Fin carrierDim) (ZMod 2) H := by
    dsimp [H]
    exact lowPowerBasis hq carrierDim hcarrier
  let : Fintype H := Fintype.ofFinite H
  let Hset : Finset (AdjoinRoot q) :=
    Finset.univ.image (fun z : H => (z : AdjoinRoot q))
  have hHset_card : Hset.card = 2 ^ carrierDim := by
    have hcard : Hset.card = Fintype.card H := by
      dsimp [Hset]
      apply Finset.card_image_of_injective
      exact fun a b h => Subtype.ext h
    rw [hcard]
    exact lowPower_card hq hcarrier
  let frame := FixedAffineEmbedding.concreteFrame (k := t + 3) ((t + 3) ^ 2)
  let embed : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → AdjoinRoot q :=
    FixedAffineEmbedding.vertexEmbed (s := choice.s) (frame := frame) choice.S q
  let ζ : AdjoinRoot q := (AdjoinRoot.root q) ^ (choice.s + (t + 3) + 1)
  have hEmbedH (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : embed v ∈ H := by
    change deBruijnFieldEmbedding (s := choice.s) choice.S q
      (frame v.1 v.2) v.1.val ∈ lowPowerSubmodule q carrierDim
    unfold deBruijnFieldEmbedding
    apply mk_mem_lowPower (by
      dsimp [carrierDim]
      omega)
    have hrep := quotientRepresentative_natDegree_le choice.hS choice.hSdeg hs0
      (frame v.1 v.2) v.1.val
    apply hrep.trans_lt
    dsimp [carrierDim]
    omega
  have hZetaH : ζ ∈ H := by
    dsimp [ζ, H, carrierDim]
    exact root_pow_mem_lowPower (by omega)
  have hTranslateH (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
      ζ + embed v ∈ H := by
    exact H.add_mem hZetaH (hEmbedH v)
  have hEmbedMem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : embed v ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨embed v, hEmbedH v⟩, Finset.mem_univ _, rfl⟩
  have hTranslateMem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
      ζ + embed v ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨ζ + embed v, hTranslateH v⟩, Finset.mem_univ _, rfl⟩
  have hEmbed : Function.Injective embed := by
    simpa [embed, frame, hkt] using
      (uniVertexEmbed_injective (S := choice.S) (q := q) (s := choice.s) (t := t)
        choice.hprimitive choice.hs hq hqdeg hlbound)
  have hDisjoint : ∀ u v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
      embed u ≠ ζ + embed v := by
    intro u v
    simpa [ζ, embed, hkt] using
      (affineVertex_ne_rootPow_add_affineVertex (e := choice.s + choice.k + 1)
        choice.hS choice.hSdeg hs0 hq (by omega)
        (by rw [hqdeg0, hkt]; omega) frame u v)
  let inputVertex (i : Fin (2 ^ t)) : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
    (⟨0, by positivity⟩, inputBits t i)
  let headVertex := PCP.BGHSV05.headVertex t
  have hembedInput (i : Fin (2 ^ t)) :
      embed (inputVertex i) = uniPoint q choice.S choice.s t hq hqdeg i := by
    rw [uniPoint_eq_vertex hq hqdeg i]
    simp only [embed, inputVertex, frame, FixedAffineEmbedding.vertexEmbed,
      uniVertex]
    rw [concreteFrame_zero_inputBits]
  have hvertexIndex_injective {a b : ℕ}
      (ha : a < 2 ^ (t + 3)) (hb : b < 2 ^ (t + 3))
      (hab : deBruijnVertexOfIndex t a = deBruijnVertexOfIndex t b) : a = b := by
    have hbits := congrArg Prod.snd hab
    have hnatBits : natBits (t + 3) ⟨a, ha⟩ = natBits (t + 3) ⟨b, hb⟩ := by
      funext j
      have hj := congrFun hbits j
      change a.testBit j.val = b.testBit j.val at hj
      simpa [natBits] using hj
    exact congrArg Fin.val ((natBits_injective (t + 3)) hnatBits)
  have hheadIndex :
      deBruijnVertexOfIndex t (2 * 2 ^ t) = headVertex := by
    apply Prod.ext
    · rfl
    · exact (inputBits_completion t).symm
  have hextra_not_head {v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)}
      (hv : ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧
        2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
        v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)) :
      v ≠ headVertex := by
    intro hhead
    obtain ⟨m, hm, hmbound, hvindex⟩ := hv
    have hindex :
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m) =
          deBruijnVertexOfIndex t (2 * 2 ^ t) := by
      exact hvindex.symm.trans (hhead.trans hheadIndex.symm)
    have hmbound' : 2 * 2 ^ t + 1 + m < 2 ^ (t + 3) := by
      rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
      exact hmbound
    have hpow : 0 < 2 ^ t := by positivity
    have hheadbound : 2 * 2 ^ t < 2 ^ (t + 3) := by
      rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring]
      omega
    have hEq := hvertexIndex_injective hmbound' hheadbound hindex
    omega
  let tag : Fin carrierDim := ⟨cBits, by
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
  ⟩
  have hC : Fintype.card P.Color ≤ 2 ^ cBits := by
    dsimp [cBits]
    have hpow : 2 ^ Fintype.card P.Color ≤
        2 ^ (Fintype.card P.Color + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
    exact (Nat.le_succ _).trans ((succ_le_two_pow _).trans hpow)
  have hbitsCarrier : cBits ≤ carrierDim := by
    exact (Nat.le_succ cBits).trans (Nat.le_max_right
      (choice.s + (t + 3) + 2) (cBits + 1))
  let hOfBitsF (b : Fin carrierDim → Bool) : AdjoinRoot q :=
    (hOfBits hBasis b : AdjoinRoot q)
  let normalCode : P.Color → AdjoinRoot q :=
    PCP.BGHSV05.normalCode q hC hbitsCarrier tag hOfBitsF
  let headCode : P.Color → AdjoinRoot q :=
    PCP.BGHSV05.headCode q hC hbitsCarrier tag hOfBitsF
  let clearTag (b : Fin carrierDim → Bool) : Fin carrierDim → Bool :=
    Function.update b tag false
  let payloadFromBits (b : Fin carrierDim → Bool) : Option P.Color :=
    decodeBits hC hbitsCarrier (clearTag b)
  have hclear (c : P.Color) (hb : Bool) :
      clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag hb) =
        padBits hbitsCarrier (finBitEnc hC c) := by
    funext i
    by_cases hi : i = tag
    · subst i
      have hcode : padBits hbitsCarrier (finBitEnc hC c) tag = false := by
        simp [padBits, tag]
      simp [clearTag, hcode]
    · simp [clearTag, hi]
  have hpNormal (c : P.Color) :
      payloadFromBits (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false) =
        some c := by
    change decodeBits hC hbitsCarrier
      (clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false)) =
        some c
    rw [hclear c false]
    exact decodeBits_code hC hbitsCarrier c
  have hpHead (c : P.Color) :
      payloadFromBits (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true) =
        some c := by
    change decodeBits hC hbitsCarrier
      (clearTag (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true)) =
        some c
    rw [hclear c true]
    exact decodeBits_code hC hbitsCarrier c
  let bitsOf (z : AdjoinRoot q) : Fin carrierDim → Bool :=
    if hz : z ∈ H then hBitsOf hBasis ⟨z, hz⟩ else fun _ => false
  let colorOf (z : AdjoinRoot q) : Option P.Color := payloadFromBits (bitsOf z)
  let extractValue (z : AdjoinRoot q) : Option Bool :=
    match colorOf z with
    | some c => if bitsOf z tag then none else P.extract c
    | none => none
  have hbits_hOfBits (b : Fin carrierDim → Bool) : bitsOf (hOfBitsF b) = b := by
    simp [bitsOf, hOfBitsF, hBitsOf_hOfBits]
  have hcolorNormal (c : P.Color) : colorOf (normalCode c) = some c := by
    change payloadFromBits (bitsOf (hOfBitsF
      (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false))) = some c
    rw [hbits_hOfBits]
    exact hpNormal c
  have hcolorHead (c : P.Color) : colorOf (headCode c) = some c := by
    change payloadFromBits (bitsOf (hOfBitsF
      (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true))) = some c
    rw [hbits_hOfBits]
    exact hpHead c
  have hextractNormal (c : P.Color) : extractValue (normalCode c) = P.extract c := by
    dsimp [extractValue]
    rw [hcolorNormal]
    have htagfalse : bitsOf (normalCode c) tag = false := by
      change bitsOf (hOfBitsF
        (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag false)) tag = false
      rw [hbits_hOfBits]
      simp
    simp [htagfalse]
  have hextractHead (c : P.Color) : extractValue (headCode c) = none := by
    dsimp [extractValue]
    rw [hcolorHead]
    have htagtrue : bitsOf (headCode c) tag = true := by
      change bitsOf (hOfBitsF
        (Function.update (padBits hbitsCarrier (finBitEnc hC c)) tag true)) tag = true
      rw [hbits_hOfBits]
      simp
    simp [htagtrue]
  let colorSet : Finset (AdjoinRoot q) :=
    (Finset.univ.image normalCode) ∪ (Finset.univ.image headCode)
  let extraInputVertex
      (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) : Prop :=
    ∃ m : ℕ, 2 ^ t - 1 ≤ m ∧
      2 * 2 ^ t + 1 + m < 8 * 2 ^ t ∧
      v = deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
  let neighborIndex (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) : Fin 16 :=
    FixedAffineEmbedding.affineNeighborIndex frame choice.S v.1 v.2 branch
  let selectorZero := fun v => neighborIndex v false
  let selectorOne := fun v => neighborIndex v true
  let affine (j : Fin 16) : AffineMap (AdjoinRoot q) :=
    FixedAffineEmbedding.affineMaps
      (s := choice.s) (k := t + 3) (l := (t + 3) ^ 2) choice.S q j
  let : Fintype (DeBruijnVertex (t + 3) ((t + 3) ^ 2)) := by
    dsimp [DeBruijnVertex]
    infer_instance
  let codeFor : DeBruijnVertex (t + 3) ((t + 3) ^ 2) → P.Color → AdjoinRoot q :=
    PCP.BGHSV05.codeFor q t hC hbitsCarrier tag hOfBitsF
  let allowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (a : Fin 3 → AdjoinRoot q) : Prop :=
    ∃ c0 c1 c2 : P.Color,
      a 0 = codeFor v c0 ∧
      a 1 = codeFor (deBruijnSucc v false) c1 ∧
      a 2 = codeFor (deBruijnSucc v true) c2 ∧
      P.colorConstraint (P.vType t v) c0 c1 c2 = false ∧
      (if extraInputVertex v then P.extract c0 = none else True)
  let poly :=
    UniColorConstraint.bundledConstraintOfAllowed Hset embed ζ selectorZero selectorOne
      allowed colorSet
  let circuit := PolynomialCircuit.polynomialCircuit poly
  let graphSlopes : Fin 16 → AdjoinRoot q := fun j => (affine j).slope
  let graphOffsets : Fin 16 → AdjoinRoot q := fun j => (affine j).offset
  let slopes : Fin 18 → AdjoinRoot q :=
    Fin.cases 1 (fun i : Fin 17 =>
      Fin.lastCases 1 (fun j : Fin 16 => graphSlopes j) i)
  let offsets : Fin 18 → AdjoinRoot q :=
    Fin.cases 0 (fun i : Fin 17 =>
      Fin.lastCases ζ (fun j : Fin 16 => graphOffsets j) i)
  have hDcarrier : choice.s + (t + 3) + 2 ≤ carrierDim := by
    exact Nat.le_max_left _ _
  have hLowMono :
      lowPowerSubmodule q (choice.s + (t + 3) + 2) ≤ H := by
    simpa [H] using lowPower_mono hDcarrier
  have hSlin : uniSlin q choice.s t ≤ H := by
    intro x hx
    exact hLowMono (uniSlin_le_lowPower hx)
  have hSoffset : uniOffset q choice.S choice.s t hq hqdeg ∈ H := by
    exact hLowMono (uniOffset_mem_lowPower choice.hS choice.hSdeg hs1 hq hqdeg)
  let R : UniAlgCSP t 18 := {
    𝔹 := ZMod 2
    𝔽 := AdjoinRoot q
    instFintype𝔽 := inferInstance
    H := H
    h := carrierDim
    basis := hBasis
    slope := slopes
    offset := offsets
    C := circuit
    Soffset := uniOffset q choice.S choice.s t hq hqdeg
    Slin := uniSlin q choice.s t
    hSoffset_mem := hSoffset
    hSlin_le := hSlin
    Sbasis := uniSbasis q choice.s t hq hqdeg
    I := uniInputEquiv (S := choice.S) (q := q) hq hqdeg
    extract := extractValue
  }
  have hidentity (x : AdjoinRoot q) : R.neighborhood 0 x = x := by
    simp [R, UniAlgCSP.neighborhood, slopes, offsets]
  have hneighbor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
      R.neighborhood (Fin.succ (Fin.castSucc (neighborIndex v branch))) (embed v) =
        embed (deBruijnSucc v branch) := by
    change R.neighborhood
        (Fin.succ (Fin.castSucc (neighborIndex (v.1, v.2) branch)))
      (embed (v.1, v.2)) = embed (deBruijnSucc (v.1, v.2) branch)
    simpa [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
      affine, neighborIndex, embed, frame, FixedAffineEmbedding.affineNeighborMap,
      AffineMap.eval] using
      (FixedAffineEmbedding.affineNeighbor_covariance_concrete
        (S := choice.S) (q := q) choice.hs choice.hS choice.hSdeg choice.hperiod
        hlbound v.1 v.2 branch)
  refine ⟨R, ?_⟩
  have hI (i : Fin (2 ^ t)) :
      (R.I i).1 = uniPoint q choice.S choice.s t hq hqdeg i := rfl
  have hgraph (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (branch : Bool) :
      (affine (neighborIndex v branch)).eval (embed v) =
        embed (deBruijnSucc v branch) := by
    simpa [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
      affine, neighborIndex, embed, frame, FixedAffineEmbedding.affineNeighborMap,
      AffineMap.eval] using hneighbor v branch
  have hnormal_mem (c : P.Color) : normalCode c ∈ colorSet := by
    dsimp [colorSet]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hhead_mem (c : P.Color) : headCode c ∈ colorSet := by
    dsimp [colorSet]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hcodeFor_mem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      codeFor v c ∈ colorSet := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hhead_mem c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hnormal_mem c
  have hcolorCodeFor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      colorOf (codeFor v c) = some c := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hcolorHead c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hcolorNormal c
  have hextractCodeFor (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (c : P.Color) :
      extractValue (codeFor v c) =
        if v = headVertex then none else P.extract c := by
    by_cases hv : v = headVertex
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hextractHead c
    · simpa [codeFor, PCP.BGHSV05.codeFor, hv, headVertex] using hextractNormal c
  have hHset_of_H {x : AdjoinRoot q} (hx : x ∈ H) : x ∈ Hset := by
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  have hH_of_Hset {x : AdjoinRoot q} (hx : x ∈ Hset) : x ∈ H := by
    rcases Finset.mem_image.mp hx with ⟨z, -, hz⟩
    rw [← hz]
    exact z.property
  intro K y hK
  constructor
  · rintro ⟨C, hSat, hCons⟩
    let colorValue (z : AdjoinRoot q) : AdjoinRoot q :=
      if hz : ∃ v, embed v = z then
        let v := Classical.choose hz
        if v = headVertex then headCode (C v) else normalCode (C v)
      else 0
    let A : Polynomial (AdjoinRoot q) :=
      Lagrange.interpolate Hset id colorValue
    have hcolorValue (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        colorValue (embed v) =
          if v = headVertex then headCode (C v) else normalCode (C v) := by
      unfold colorValue
      split
      · rename_i hz
        have hchoose := Classical.choose_spec hz
        have hcv : Classical.choose hz = v := hEmbed hchoose
        simp [hcv]
      · rename_i hz
        exact False.elim (hz ⟨v, rfl⟩)
    have hA_embed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) =
          if v = headVertex then headCode (C v) else normalCode (C v) := by
      have hinj : Set.InjOn id (↑Hset : Set (AdjoinRoot q)) := by
        intro a _ b _ h
        exact h
      have hev := Lagrange.eval_interpolate_at_node
        (s := Hset) (v := id) (r := colorValue) hinj (hEmbedMem v)
      calc
        A.eval (embed v) = colorValue (embed v) := by simpa [A] using hev
        _ = _ := hcolorValue v
    have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        extractValue (A.eval (embed v)) =
          if v = headVertex then none else P.extract (C v) := by
      rw [hA_embed]
      by_cases hv : v = headVertex
      · simp only [ite_eq_left hv]
        exact hextractHead _
      · simp only [ite_eq_right hv]
        exact hextractNormal _
    have hargs0 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 0 =
          codeFor v (C v) := by
      rw [UniColorConstraint.localAssignmentArgs_zero]
      rw [hA_embed]
      rfl
    have hargs1 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 1 =
          codeFor (deBruijnSucc v false) (C (deBruijnSucc v false)) := by
      rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false,
        hA_embed]
      rfl
    have hargs2 (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        UniColorConstraint.localAssignmentArgs embed affine selectorZero selectorOne A v 2 =
          codeFor (deBruijnSucc v true) (C (deBruijnSucc v true)) := by
      rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true,
        hA_embed]
      rfl
    have hallowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        allowed v (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) := by
      refine ⟨C v, C (deBruijnSucc v false), C (deBruijnSucc v true),
        hargs0 v, hargs1 v, hargs2 v, hSat v, ?_⟩
      by_cases hv : extraInputVertex v
      · rw [ite_eq_left hv]
        obtain ⟨m, hm, hmbound, hvindex⟩ := hv
        have hKm : K ≤ 2 ^ t - 1 := by omega
        simpa [hvindex] using hCons.2 m (hKm.trans hm) hmbound
      · rw [ite_eq_right hv]
        trivial
    have hColor : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (i : Fin 3),
        UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v i ∈ colorSet := by
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hargs0 v]
        exact hcodeFor_mem v (C v)
      · refine Fin.cases ?_ (fun j => ?_) j
        · change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 1 ∈ colorSet
          rw [hargs1 v]
          exact hcodeFor_mem (deBruijnSucc v false) _
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 2 ∈ colorSet
          rw [hargs2 v]
          exact hcodeFor_mem (deBruijnSucc v true) _
    have hquery0 : ∀ (x : AdjoinRoot q),
        R.evalArgs A x 0 = x := by
      intro x
      simp [UniAlgCSP.evalArgs]
    have hqueryCentral : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.centralQuery = A.eval x := by
      intro x
      simp [UniColorConstraint.centralQuery, UniAlgCSP.evalArgs, hidentity]
    have hqueryReflect : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.reflectedQuery = A.eval (ζ - x) := by
      intro x
      change A.eval (R.neighborhood (Fin.last 17) x) = A.eval (ζ - x)
      have hreflection : R.neighborhood (Fin.last 17) x = ζ + x := by
        have hlast : (Fin.last 17 : Fin 18) = Fin.succ (Fin.last 16) := by
          apply Fin.ext
          rfl
        rw [hlast]
        simp only [R, UniAlgCSP.neighborhood, slopes, offsets, Fin.cases_succ,
          Fin.lastCases_last]
        ring
      rw [hreflection, CharTwo.sub_eq_add]
    have hqueryGraph : ∀ (x : AdjoinRoot q) (j : Fin 16),
        R.evalArgs A x (UniColorConstraint.graphQueryIndex j) =
          A.eval ((affine j).eval x) := by
      intro x j
      change A.eval (R.neighborhood (Fin.succ (Fin.castSucc j)) x) =
        A.eval ((affine j).eval x)
      simp [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
        affine, AffineMap.eval]
    have hA_mem (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) ∈ colorSet := by
      rw [hA_embed]
      by_cases hv : v = headVertex
      · simp [hv, colorSet]
      · simp [hv, colorSet]
    have hzeroPoly : ∀ x : AdjoinRoot q, x ∈ Hset →
        MvPolynomial.eval (R.evalArgs A x) poly = 0 := by
      intro x hx
      have hiff := UniColorConstraint.bundledConstraintOfAllowed_vanishes_on_H_iff
        Hset embed ζ selectorZero selectorOne affine allowed colorSet
        hEmbed hEmbedMem hTranslateMem hDisjoint A
        (fun x => R.evalArgs A x) hquery0 hqueryCentral hqueryReflect hqueryGraph hColor
      have hright := hiff.mpr (fun v => ⟨hallowed v, hA_mem v⟩)
      simpa [poly] using hright x hx
    have hpolyCircuit (z : Fin 19 → AdjoinRoot q) :
        circuit.eval z = MvPolynomial.eval z poly := by
      simpa [circuit] using PolynomialCircuit.eval_polynomialCircuit poly z
    have hsatA : R.SatisfiesConstraint A := by
      intro x hx
      rw [hpolyCircuit]
      exact hzeroPoly x (Finset.mem_image.mpr
        ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    have hAdeg : A.natDegree ≤ 2 ^ carrierDim := by
      have hinj : Set.InjOn id (↑Hset : Set (AdjoinRoot q)) := by
        intro a _ b _ h
        exact h
      have hle : A.natDegree ≤ Hset.card := by
        by_cases hzero : A = 0
        · rw [hzero]
          simp
        · have hdeg : A.degree < (Hset.card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt (s := Hset) (v := id)
              (r := colorValue) hinj
          have hlt : A.natDegree < Hset.card :=
            (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hdeg
          exact Nat.le_of_lt hlt
      simpa [hHset_card] using hle
    have hinput : R.ConsistentWithInput K hK.le y A := by
      intro i
      let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
      let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
      have hvinput : inputVertex j = v := by
        apply Prod.ext
        · rfl
        · simpa [inputVertex, v, deBruijnVertexOfIndex] using
            inputBits_index (t := t) (m := i.val) (by omega)
      have hvnothead : inputVertex j ≠ headVertex := by
        intro hh
        have hbits : inputBits t j = inputBits t
            ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
          calc
            inputBits t j = (inputVertex j).2 := rfl
            _ = (headVertex).2 := congrArg Prod.snd hh
            _ = inputBits t ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := rfl
        have hij : j = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := inputBits_injective t hbits
        have := congrArg Fin.val hij
        dsimp [j] at this
        omega
      have hpoint : (R.I j).1 = embed v := by
        rw [hI j, ← hembedInput j, hvinput]
      change extractValue (A.eval (R.I ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩).1) =
        some (y i)
      rw [show (⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩ : Fin (2 ^ t)) = j by rfl,
        hpoint, hextract_at v,
        ite_eq_right (by simpa [hvinput] using hvnothead)]
      exact hCons.1 i
    have hblank : ∀ k : Fin (2 ^ t), K ≤ (k : ℕ) →
        R.extract (A.eval (R.I k).1) = none := by
      intro k hk
      by_cases hdirect : k.val + 1 < 2 ^ t
      · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + k.val)
        have hvinput : inputVertex k = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := k.val) hdirect
        have hpoint : (R.I k).1 = embed v := by
          rw [hI k, ← hembedInput k, hvinput]
        have hblankv := hCons.2 k.val (by omega)
          (by omega : 2 * 2 ^ t + 1 + k.val < 8 * 2 ^ t)
        have hvnothead : v ≠ headVertex := by
          intro hvh
          have hbits : inputBits t k = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t k = (inputVertex k).2 := rfl
              _ = v.2 := congrArg Prod.snd hvinput
              _ = (headVertex).2 := congrArg Prod.snd hvh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hfin : k = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
          have hone : 1 ≤ 2 ^ t :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
            rw [Nat.sub_add_cancel hone]
          have hnot : ¬ ((2 ^ t - 1) + 1 < 2 ^ t) := Nat.not_lt_of_ge hle
          exact hnot (by omega)
        change extractValue (A.eval (R.I k).1) = none
        rw [hpoint, hextract_at v, ite_eq_right hvnothead]
        exact hblankv
      · have hlast : k = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := by
          apply Fin.ext
          have hs : k.val + 1 = 2 ^ t := Nat.le_antisymm
            (Nat.succ_le_of_lt k.isLt)
            (Nat.le_of_not_gt (a := k.val + 1) (b := 2 ^ t) hdirect)
          have hval := congrArg (fun n => n - 1) hs
          simpa [Nat.add_sub_cancel] using hval
        rw [hlast]
        change extractValue (A.eval (R.I ⟨2 ^ t - 1, by
          have hpow : 0 < 2 ^ t := by positivity
          omega⟩).1) = none
        rw [hI, ← hembedInput, hextract_at]
        have hinputHead : inputVertex ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ = headVertex := by
          rfl
        simp [hinputHead]
    exact ⟨A, hAdeg, hsatA, hinput, hblank⟩
  · rintro ⟨A, _hAdeg, hSat, hCons⟩
    have hquery0 : ∀ (x : AdjoinRoot q),
        R.evalArgs A x 0 = x := by
      intro x
      simp [UniAlgCSP.evalArgs]
    have hqueryCentral : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.centralQuery = A.eval x := by
      intro x
      simp [UniColorConstraint.centralQuery, UniAlgCSP.evalArgs, hidentity]
    have hqueryReflect : ∀ (x : AdjoinRoot q),
        R.evalArgs A x UniColorConstraint.reflectedQuery = A.eval (ζ - x) := by
      intro x
      change A.eval (R.neighborhood (Fin.last 17) x) = A.eval (ζ - x)
      have hreflection : R.neighborhood (Fin.last 17) x = ζ + x := by
        have hlast : (Fin.last 17 : Fin 18) = Fin.succ (Fin.last 16) := by
          apply Fin.ext
          rfl
        rw [hlast]
        simp only [R, UniAlgCSP.neighborhood, slopes, offsets, Fin.cases_succ,
          Fin.lastCases_last]
        ring
      rw [hreflection, CharTwo.sub_eq_add]
    have hqueryGraph : ∀ (x : AdjoinRoot q) (j : Fin 16),
        R.evalArgs A x (UniColorConstraint.graphQueryIndex j) =
          A.eval ((affine j).eval x) := by
      intro x j
      change A.eval (R.neighborhood (Fin.succ (Fin.castSucc j)) x) =
        A.eval ((affine j).eval x)
      simp [R, UniAlgCSP.neighborhood, slopes, offsets, graphSlopes, graphOffsets,
        affine, AffineMap.eval]
    have hpolyCircuit (z : Fin 19 → AdjoinRoot q) :
        circuit.eval z = MvPolynomial.eval z poly := by
      simpa [circuit] using PolynomialCircuit.eval_polynomialCircuit poly z
    have hzeroPoly : ∀ x : AdjoinRoot q, x ∈ Hset →
        MvPolynomial.eval (R.evalArgs A x) poly = 0 := by
      intro x hx
      have hzero := hSat x (hH_of_Hset hx)
      change circuit.eval (R.evalArgs A x) = 0 at hzero
      rw [hpolyCircuit] at hzero
      exact hzero
    have hiff := UniColorConstraint.bundledConstraint_vanishes_on_H_iff
      Hset embed ζ selectorZero selectorOne affine
      (localConstraintPolynomial colorSet allowed) colorSet
      hEmbed hEmbedMem hTranslateMem hDisjoint
      (fun v => charTwo_reflection ζ (embed v)) A
      (fun x => R.evalArgs A x) hquery0 hqueryCentral hqueryReflect hqueryGraph
    have hpair : ∀ v : DeBruijnVertex (t + 3) ((t + 3) ^ 2),
        MvPolynomial.eval
            (UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v)
            (localConstraintPolynomial colorSet allowed v) = 0 ∧
          (vanishingPolynomial colorSet).eval (A.eval (embed v)) = 0 := by
      apply hiff.mp
      intro x hx
      simpa [poly, UniColorConstraint.bundledConstraintOfAllowed] using
        hzeroPoly x hx
    have hcolorAt (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) ∈ colorSet :=
      (vanishingPolynomial_eval_eq_zero_iff_mem colorSet).mp (hpair v).2
    have hColor : ∀ (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) (i : Fin 3),
        UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v i ∈ colorSet := by
      intro v i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [UniColorConstraint.localAssignmentArgs_zero]
        exact hcolorAt v
      · refine Fin.cases ?_ (fun j => ?_) j
        · change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 1 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
          exact hcolorAt (deBruijnSucc v false)
        · have hj : j = 0 := Fin.eq_zero j
          subst j
          change UniColorConstraint.localAssignmentArgs
            embed affine selectorZero selectorOne A v 2 ∈ colorSet
          rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
          exact hcolorAt (deBruijnSucc v true)
    have hallowed (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        allowed v (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) :=
      (localConstraintPolynomial_eval_iff colorSet allowed v
        (UniColorConstraint.localAssignmentArgs
          embed affine selectorZero selectorOne A v) (hColor v)).mp (hpair v).1
    have hcolor_exists (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        ∃ c : P.Color, colorOf (A.eval (embed v)) = some c := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      refine ⟨c0, ?_⟩
      rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
    choose C hC using hcolor_exists
    have hcentral_code (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        A.eval (embed v) = codeFor v (C v) := by
      obtain ⟨c0, c1, c2, ha0, -, -, -, -⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      calc
        A.eval (embed v) =
            UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 0 :=
          (UniColorConstraint.localAssignmentArgs_zero
            embed affine selectorZero selectorOne A v).symm
        _ = codeFor v c0 := ha0
        _ = codeFor v (C v) := by rw [hc0]
    have hextract_at (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        extractValue (A.eval (embed v)) =
          if v = headVertex then none else P.extract (C v) := by
      rw [hcentral_code v]
      exact hextractCodeFor v (C v)
    have hlocal (v : DeBruijnVertex (t + 3) ((t + 3) ^ 2)) :
        P.colorConstraint (P.vType t v) (C v)
            (C (deBruijnSucc v false)) (C (deBruijnSucc v true)) = false ∧
          (if extraInputVertex v then P.extract (C v) = none else True) := by
      obtain ⟨c0, c1, c2, ha0, ha1, ha2, hconstraint, hblank⟩ := hallowed v
      have hcentral : colorOf (A.eval (embed v)) = some c0 := by
        rw [← UniColorConstraint.localAssignmentArgs_zero, ha0, hcolorCodeFor]
      have hc0 : C v = c0 := Option.some.inj ((hC v).symm.trans hcentral)
      have harg1 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 1 =
            A.eval (embed (deBruijnSucc v false)) := by
        rw [UniColorConstraint.localAssignmentArgs_one, hgraph v false]
      have hcentral1 :
          colorOf (A.eval (embed (deBruijnSucc v false))) = some c1 := by
        rw [← harg1, ha1, hcolorCodeFor]
      have hc1 : C (deBruijnSucc v false) = c1 :=
        Option.some.inj ((hC (deBruijnSucc v false)).symm.trans hcentral1)
      have harg2 :
          UniColorConstraint.localAssignmentArgs
              embed affine selectorZero selectorOne A v 2 =
            A.eval (embed (deBruijnSucc v true)) := by
        rw [UniColorConstraint.localAssignmentArgs_two, hgraph v true]
      have hcentral2 :
          colorOf (A.eval (embed (deBruijnSucc v true))) = some c2 := by
        rw [← harg2, ha2, hcolorCodeFor]
      have hc2 : C (deBruijnSucc v true) = c2 :=
        Option.some.inj ((hC (deBruijnSucc v true)).symm.trans hcentral2)
      constructor
      · simpa [hc0, hc1, hc2] using hconstraint
      · by_cases hv : extraInputVertex v
        · simpa [hv, hc0] using hblank
        · simp [hv]
    have hSatC : P.SatisfiesColoringConstraints t C := by
      intro v
      exact (hlocal v).1
    have hInputC : P.ConsistentWithInput t K y C := by
      intro i
      let j : Fin (2 ^ t) := ⟨i.val, lt_of_lt_of_le i.isLt hK.le⟩
      let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
        deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + i.val)
      have hvinput : inputVertex j = v := by
        apply Prod.ext
        · rfl
        · simpa [inputVertex, v, deBruijnVertexOfIndex] using
            inputBits_index (t := t) (m := i.val) (by omega)
      have hpoint : (R.I j).1 = embed v := by
        rw [hI j, ← hembedInput j, hvinput]
      have hz := hCons.1 i
      rw [hI j, ← hembedInput j, hvinput] at hz
      change extractValue (A.eval (embed v)) = some (y i) at hz
      have hvnothead : v ≠ headVertex := by
        intro hvh
        have hbits : inputBits t j = inputBits t
            ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := by
          calc
            inputBits t j = (inputVertex j).2 := rfl
            _ = v.2 := congrArg Prod.snd hvinput
            _ = (headVertex).2 := congrArg Prod.snd hvh
            _ = inputBits t ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := rfl
        have hij : j = ⟨2 ^ t - 1, by
            have hpow : 0 < 2 ^ t := by positivity
            omega⟩ := inputBits_injective t hbits
        have hval := congrArg Fin.val hij
        dsimp [j] at hval
        omega
      rw [hextract_at v, ite_eq_right hvnothead] at hz
      exact hz
    have hBlankC : ∀ m : ℕ, K ≤ m →
        2 * 2 ^ t + 1 + m < 8 * 2 ^ t →
          P.extract (C (deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m))) = none := by
      intro m hm hmbound
      by_cases hdirect : m + 1 < 2 ^ t
      · let k : Fin (2 ^ t) := ⟨m, by omega⟩
        let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
        have hvinput : inputVertex k = v := by
          apply Prod.ext
          · rfl
          · simpa [inputVertex, v, deBruijnVertexOfIndex] using
              inputBits_index (t := t) (m := m) hdirect
        have hpoint : (R.I k).1 = embed v := by
          rw [hI k, ← hembedInput k, hvinput]
        have hnone := hCons.2 k (by simpa [k] using hm)
        rw [hpoint] at hnone
        change extractValue (A.eval (embed v)) = none at hnone
        have hvnothead : v ≠ headVertex := by
          intro hvh
          have hbits : inputBits t k = inputBits t
              ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := by
            calc
              inputBits t k = (inputVertex k).2 := rfl
              _ = v.2 := congrArg Prod.snd hvinput
              _ = (headVertex).2 := congrArg Prod.snd hvh
              _ = inputBits t ⟨2 ^ t - 1, by
                have hpow : 0 < 2 ^ t := by positivity
                omega⟩ := rfl
          have hfin : k = ⟨2 ^ t - 1, by
              have hpow : 0 < 2 ^ t := by positivity
              omega⟩ := inputBits_injective t hbits
          have hval : k.val = 2 ^ t - 1 := congrArg Fin.val hfin
          have hone : 1 ≤ 2 ^ t :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hle : 2 ^ t ≤ (2 ^ t - 1) + 1 := by
            rw [Nat.sub_add_cancel hone]
          have hnot : ¬ ((2 ^ t - 1) + 1 < 2 ^ t) := Nat.not_lt_of_ge hle
          have hdirect' : k.val + 1 < 2 ^ t := by
            change m + 1 < 2 ^ t
            exact hdirect
          exact hnot (by omega)
        rw [hextract_at v, ite_eq_right hvnothead] at hnone
        simpa [v] using hnone
      · let v : DeBruijnVertex (t + 3) ((t + 3) ^ 2) :=
          deBruijnVertexOfIndex t (2 * 2 ^ t + 1 + m)
        have hmextra : 2 ^ t - 1 ≤ m := by
          have hge : 2 ^ t ≤ m + 1 :=
            Nat.le_of_not_gt (a := m + 1) (b := 2 ^ t) hdirect
          omega
        have hvextra : extraInputVertex v := ⟨m, hmextra, hmbound, rfl⟩
        have hguard := (hlocal v).2
        have hnothead := hextra_not_head hvextra
        simpa [hvextra, hnothead] using hguard
    exact ⟨C, hSatC, hInputC, hBlankC⟩

end ProperWitnessScratch

end
end
end PCP.BGHSV05
