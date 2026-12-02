import PCP.HarshaSudan.Encoded.Cube.FrontierLiteral
import PCP.HarshaSudan.Encoded.Cube.FrontierRank
import PCP.HarshaSudan.Encoded.PrimeField.FrontierInterpolation

namespace PCP.HarshaSudan

open UniqueGames.DKKMS
open scoped BigOperators

/-- Assemble the selected literal address from its base-grid digits. -/
def frontierCubeLiteralRank (j : Fin 3) (params k mv cap code : List Bool) (rank : ℕ)
    (reader : List Bool → List Bool := frontierCubeLiteral j) : ℕ :=
  let clause := cubeRankBlockValue k.length mv.length 0 rank cap.length
  ∑ i ∈ Finset.range mv.length,
    (wirePairPrefix (frontierCubeLiteralCoordinate j params k code (List.replicate clause true) (List.replicate i false) reader)).length *
      min (k.length ^ i) cap.length

theorem frontierCubeLiteralCoordinate_weight_le (j : Fin 3) (params k cap code : List Bool)
    (clause i : ℕ) (reader : List Bool → List Bool := frontierCubeLiteral j) :
    (wirePairPrefix (frontierCubeLiteralCoordinate j params k code (List.replicate clause true) (List.replicate i false) reader)).length *
      min (k.length ^ i) cap.length ≤ max (wirePairPrefix params).length k.length * cap.length := by
  unfold frontierCubeLiteralCoordinate
  rw [wirePairPrefix_wirePair]
  simp only [frontierCubeWireCoordinate, List.length_replicate]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    split_ifs with h
    · apply Nat.mul_le_mul _ (min_le_right _ _)
      apply le_trans _ (le_max_left _ _)
      have ha : 0 < (wirePairSuffix params).length := by
        by_contra! hn
        simp [Nat.eq_zero_of_le_zero hn] at h
      exact (Nat.div_lt_iff_lt_mul ha).2 h |>.le
    · exact Nat.mul_le_mul (le_max_left _ _) (min_le_right _ _)
  · rw [ite_eq_right hi]
    by_cases hk : k.length = 0
    · simp [hk, zero_pow hi]
    · exact Nat.mul_le_mul
        ((Nat.mod_lt _ (Nat.pos_of_ne_zero hk)).le.trans (le_max_right _ _)) (min_le_right _ _)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierCubeLiteralRank_withReader_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {reader : List Bool → List Bool} (hreader : ComputableInPolyTime reader encBits encBits)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime
      (fun a => frontierCubeLiteralRank j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader) enc encNat := by
  have hmv := length_bits.comp hm
  have hcap := length_bits.comp hc
  have hbase := unary_to_binary.comp (length_bits.comp hk)
  have hclause := cubeRankBlockValue_computableInPolyTime hbase hmv (const 0)
    (unary_to_binary.comp hr) (unary_to_binary.comp hcap)
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hword := (bitsReplicate true).comp (binary_min_unary'
    (unary_mul' hmv (unary_mul' hr hcap)) hclause)
  have hn := (bitsReplicate false).comp hi
  have hcoord := unary_to_binary.comp (length_bits.comp (wirePairPrefix_computableInPolyTime.comp
    (frontierCubeLiteralCoordinate_withReader_computableInPolyTime j hreader (hp.comp ha) (hk.comp ha)
      (hcode.comp ha) (hword.comp ha) hn)))
  have hpower := binary_min' (binary_pow' (hbase.comp ha) hi)
    (unary_to_binary.comp (hcap.comp ha))
  have hbound := binary_mul' (unary_to_binary.comp hmv)
    (binary_mul' (binary_max' (unary_to_binary.comp (length_bits.comp
      (wirePairPrefix_computableInPolyTime.comp hp))) hbase) (unary_to_binary.comp hcap))
  have ht : ComputableInPolyTime (fun p : α × ℕ =>
      (wirePairPrefix (frontierCubeLiteralCoordinate j (params p.1) (k p.1) (code p.1) (List.replicate (cubeRankBlockValue (k p.1).length (mv p.1).length 0 (rank p.1) (cap p.1).length) true) (List.replicate p.2 false) reader)).length * min ((k p.1).length ^ p.2) (cap p.1).length)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [Function.comp_def,
      min_eq_right (cubeRankBlockValue_le _ _ _ _ _)] using binary_mul' hcoord hpower
  have h := primeSum_computableInPolyTime (binary_add' hbound (const 1)) hmv
    (term := fun a i =>
      (wirePairPrefix (frontierCubeLiteralCoordinate j (params a) (k a) (code a) (List.replicate (cubeRankBlockValue (k a).length (mv a).length 0 (rank a) (cap a).length) true) (List.replicate i false) reader)).length * min ((k a).length ^ i) (cap a).length) ht
  apply h.of_enc_eq
  intro a
  have hb : frontierCubeLiteralRank j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader ≤
      (mv a).length * (max (wirePairPrefix (params a)).length (k a).length * (cap a).length) := by
    unfold frontierCubeLiteralRank
    calc
      _ ≤ ∑ i ∈ Finset.range (mv a).length,
          max (wirePairPrefix (params a)).length (k a).length * (cap a).length :=
        Finset.sum_le_sum (fun i _ => frontierCubeLiteralCoordinate_weight_le j _ _ _ _ _ i reader)
      _ = _ := by simp
  simp only [Function.comp_def]
  change encNat (frontierCubeLiteralRank j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader) =
    encNat (frontierCubeLiteralRank j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader % _)
  rw [Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hb).trans_le (le_max_right _ _))]


open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierCubeLiteralRank_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime
      (fun a => frontierCubeLiteralRank j (params a) (k a) (mv a) (cap a) (code a) (rank a)) enc encNat :=
  frontierCubeLiteralRank_withReader_computableInPolyTime j
    (frontierCubeLiteral_computableInPolyTime j) hp hk hm hc hcode hr

/-- The grid value of `ŝⱼ` at the cube point of rank `rank`: `1` if the `j`-th literal of its
clause, read with `frontierCubeLiteral`, is positive, and `0` otherwise. -/
def frontierCubePolarity (j : Fin 3)
    (params k mv cap code : List Bool) (rank : ℕ)
    (reader : List Bool → List Bool := frontierCubeLiteral j) : ℕ :=
  let clause := cubeRankBlockValue k.length mv.length 0 rank cap.length
  let literal := reader (wirePair params
    (wirePair code (List.replicate clause true)))
  if (wirePairSuffix literal)[0]?.getD false then 1 else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem frontierCubePolarity_withReader_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {reader : List Bool → List Bool} (hreader : ComputableInPolyTime reader encBits encBits)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hparams : ComputableInPolyTime params enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hmu : ComputableInPolyTime mv enc encBits)
    (hc : ComputableInPolyTime cap enc encBits) (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => frontierCubePolarity j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader)
      enc encNat := by
  have hm := length_bits.comp hmu
  have hcap := length_bits.comp hc
  have hclause := cubeRankBlockValue_computableInPolyTime
    (unary_to_binary.comp (length_bits.comp hk)) hm (const 0)
    (unary_to_binary.comp hr) (unary_to_binary.comp hcap)
  have hbound := unary_mul' hm (unary_mul' hr hcap)
  have hword := (bitsReplicate true).comp (binary_min_unary' hbound hclause)
  have pack := wirePair_computableInPolyTime
  have hlit := hreader.comp
    (pack.comp (hparams.prod (pack.comp (hcode.prod hword))))
  have h := ComputableInPolyTime.ite'
    (bitsGetDWithInput (wirePairSuffix_computableInPolyTime.comp hlit) (const 0) false)
    (const (encOut := encNat) 1) (const 0)
  apply h.of_enc_eq
  intro a
  have hb : cubeRankBlockValue (k a).length (mv a).length 0 (rank a) (cap a).length ≤
      (mv a).length * (rank a * (cap a).length) := cubeRankBlockValue_le _ _ _ _ _
  simp [frontierCubePolarity, Function.comp_def, min_eq_right hb,
    List.getD_eq_getElem?_getD]
open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierCubePolarity_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hparams : ComputableInPolyTime params enc encBits)
    (hk : ComputableInPolyTime k enc encBits) (hmu : ComputableInPolyTime mv enc encBits)
    (hc : ComputableInPolyTime cap enc encBits) (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => frontierCubePolarity j (params a) (k a) (mv a) (cap a) (code a) (rank a))
      enc encNat :=
  frontierCubePolarity_withReader_computableInPolyTime j
    (frontierCubeLiteral_computableInPolyTime j) hparams hk hmu hc hcode hr

/-- The indicator that the variable block equals the selected literal address. -/
def frontierCubeChi (j : Fin 3) (params k mv cap code : List Bool) (rank : ℕ)
    (reader : List Bool → List Bool := frontierCubeLiteral j) : ℕ :=
  if cubeRankBlockValue k.length mv.length (j.val + 1) rank cap.length =
      frontierCubeLiteralRank j params k mv cap code rank reader then 1 else 0

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeChi_withReader_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {reader : List Bool → List Bool} (hreader : ComputableInPolyTime reader encBits encBits)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => frontierCubeChi j (params a) (k a) (mv a) (cap a) (code a) (rank a) reader)
      enc encNat := by
  have hvar := cubeRankBlockValue_computableInPolyTime
    (unary_to_binary.comp (length_bits.comp hk)) (length_bits.comp hm) (const (j.val + 1))
    (unary_to_binary.comp hr) (unary_to_binary.comp (length_bits.comp hc))
  have hlit := frontierCubeLiteralRank_withReader_computableInPolyTime j hreader hp hk hm hc hcode hr
  simpa only [frontierCubeChi, Function.comp_def, decide_eq_true_eq] using
    ComputableInPolyTime.ite' (decide_eq' hvar hlit) (const (encOut := encNat) 1) (const 0)

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierCubeChi_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (j : Fin 3)
    {params k mv cap code : α → List Bool} {rank : α → ℕ}
    (hp : ComputableInPolyTime params enc encBits) (hk : ComputableInPolyTime k enc encBits)
    (hm : ComputableInPolyTime mv enc encBits) (hc : ComputableInPolyTime cap enc encBits)
    (hcode : ComputableInPolyTime code enc encBits)
    (hr : ComputableInPolyTime rank enc Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun a => frontierCubeChi j (params a) (k a) (mv a) (cap a) (code a) (rank a))
      enc encNat :=
  frontierCubeChi_withReader_computableInPolyTime j
    (frontierCubeLiteral_computableInPolyTime j) hp hk hm hc hcode hr

/-- Interpolate the literal address indicator or polarity over the capped cube grid. -/
def frontierCubeExtension (chi : Bool) (j : Fin 3) (z : List Bool)
    (reader : List Bool → List Bool := frontierCubeLiteral j) : List Bool :=
  let params := wirePairPrefix z
  let q := wirePairPrefix (wirePairSuffix z)
  let k := wirePairPrefix (wirePairSuffix (wirePairSuffix z))
  let mv := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))
  let cap := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z))))
  let code := wirePairPrefix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))))
  let point := wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix (wirePairSuffix z)))))
  let value := fun rank => if chi then frontierCubeChi j params k mv cap code rank reader
    else frontierCubePolarity j params k mv cap code rank reader
  frontierPrimeEncodeValue q.length (frontierPrimeGridSumValue q.length k.length (4*mv.length)
    cap.length point value)

attribute [local irreducible] frontierCubeChi frontierCubePolarity

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeExtension_withReader_computableInPolyTime (chi : Bool) (j : Fin 3)
    {reader : List Bool → List Bool} (hreader : ComputableInPolyTime reader encBits encBits) :
    ComputableInPolyTime (fun z => frontierCubeExtension chi j z reader) encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have suffix₂ := tail.comp tail
  have suffix₃ := tail.comp suffix₂
  have suffix₄ := tail.comp suffix₃
  have suffix₅ := tail.comp suffix₄
  have hq := length_bits.comp (head.comp tail)
  have hk := head.comp suffix₂
  have hm := head.comp suffix₃
  have hc := head.comp suffix₄
  have hcode := head.comp suffix₅
  have hpoint := tail.comp suffix₅
  have ha := fst encBits Turing.MultiTapeTM.encUnary
  have hr := snd encBits Turing.MultiTapeTM.encUnary
  let value (a : List Bool) (r : ℕ) :=
    let rest := wirePairSuffix a
    let grid := wirePairSuffix rest
    let dimension := wirePairSuffix grid
    let cap := wirePairSuffix dimension
    let code := wirePairSuffix cap
    if chi then
      frontierCubeChi j (wirePairPrefix a) (wirePairPrefix grid) (wirePairPrefix dimension)
        (wirePairPrefix cap) (wirePairPrefix code) r reader
    else
      frontierCubePolarity j (wirePairPrefix a) (wirePairPrefix grid) (wirePairPrefix dimension)
        (wirePairPrefix cap) (wirePairPrefix code) r reader
  have hv : ComputableInPolyTime (fun p : List Bool × ℕ => value p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits Turing.MultiTapeTM.encUnary) encNat := by
    cases chi
    · simpa only [value, Function.comp_def, Bool.false_eq_true, ↓reduceIte] using
        frontierCubePolarity_withReader_computableInPolyTime j hreader (head.comp ha) (hk.comp ha) (hm.comp ha)
          (hc.comp ha) (hcode.comp ha) hr
    · simpa only [value, Function.comp_def, ↓reduceIte] using
        frontierCubeChi_withReader_computableInPolyTime j hreader (head.comp ha) (hk.comp ha) (hm.comp ha)
          (hc.comp ha) (hcode.comp ha) hr
  have h := frontierPrimeEncodeValue_computableInPolyTime hq
    (frontierPrimeGridSumValue_computableInPolyTime hq (length_bits.comp hk)
      (unary_mul' (const 4) (length_bits.comp hm)) (length_bits.comp hc) hpoint (value := value) hv)
  exact h.of_enc_eq fun _ => by
    cases chi <;> simp only [frontierCubeExtension, value, Function.comp_def, Bool.false_eq_true,
      ↓reduceIte]

open Turing.MultiTapeTM ComputableInPolyTime in
theorem frontierCubeExtension_computableInPolyTime (chi : Bool) (j : Fin 3) :
    ComputableInPolyTime (frontierCubeExtension chi j) encBits encBits :=
  frontierCubeExtension_withReader_computableInPolyTime chi j
    (frontierCubeLiteral_computableInPolyTime j)

/-- Precompute the six interpolation values before the cube verifier reads its answers. -/
def frontierCubeContext (packet : List Bool)
    (reader : Fin 3 → List Bool → List Bool := frontierCubeLiteral) : List Bool :=
  let values (chi : Bool) :=
    frontierCubeExtension chi 0 packet (reader 0) ++
      (frontierCubeExtension chi 1 packet (reader 1) ++ frontierCubeExtension chi 2 packet (reader 2))
  wirePair (wirePairPrefix (wirePairSuffix packet)) (wirePair (values true) (values false))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierCubeContext_withReader_computableInPolyTime
    {reader : Fin 3 → List Bool → List Bool}
    (hreader : ∀ j, ComputableInPolyTime (reader j) encBits encBits) :
    ComputableInPolyTime (fun packet => frontierCubeContext packet reader) encBits encBits := by
  have hq := wirePairPrefix_computableInPolyTime.comp wirePairSuffix_computableInPolyTime
  have hext (chi : Bool) (j : Fin 3) :=
    frontierCubeExtension_withReader_computableInPolyTime chi j (hreader j)
  have hrow (chi : Bool) := bitsAppend (hext chi 0) (bitsAppend (hext chi 1) (hext chi 2))
  have pack := wirePair_computableInPolyTime
  exact (pack.comp (hq.prod (pack.comp ((hrow true).prod (hrow false))))).of_enc_eq fun _ => by
    simp only [frontierCubeContext, Function.comp_def]

open Turing.MultiTapeTM in
theorem frontierCubeContext_computableInPolyTime :
    ComputableInPolyTime frontierCubeContext encBits encBits :=
  frontierCubeContext_withReader_computableInPolyTime frontierCubeLiteral_computableInPolyTime

end PCP.HarshaSudan
