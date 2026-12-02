import Hardness.ThreeLin.Basic
import ForMathlib.Combinatorics.FiniteEnumeration
import UniqueGames.DKKMS.ThreeLinEncoding
import UniqueGames.DKKMS.WirePairReader
import UniqueGames.KMS.Encoding.Source

/-!
# Polynomial-time conversion to the Khot–Minzer–Safra input encoding

`UniqueGames.DKKMS.BundledThreeLin.encode I` is
`wirePair (unary n) (wirePair (unary m) (wirePair varsBits rhsBits))`, with `varsBits` the row-major `m × n`
incidence table.  The input encoding of the Khot–Minzer–Safra (KMS) reduction,
`UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputWire I`, is `1ⁿ0 1ᵐ0 1^{m(n+1)}0`
followed by the row-major `m × (n+1)` table whose last column is the right-hand side.  `conv`
interleaves the two tables row by row. `conv_computableInPolyTime` certifies the converter
using CSLib Frontier's multitape machine model.
-/

namespace Hardness.ThreeLin.KMSWire

open UniqueGames.DKKMS

noncomputable section

/-! ## One row -/

/-- On `wirePair (wirePair a (wirePair vb rb)) (unary e)`: the `e`-th row of `vb` (width `|a|`) followed by
the `e`-th bit of `rb`. -/
def rowFn (z : List Bool) : List Bool :=
  let source := wirePairPrefix z
  let index := (wirePairSuffix z).length
  let width := (wirePairPrefix source).length
  let table := wirePairSuffix source
  ((wirePairPrefix table).drop (index * width)).take width ++
    ((wirePairSuffix table).drop index).take 1

/-! ## The converter -/

/-- The converter from `bundledThreeLinEncoding` to the KMS input encoding: copy the two unary
headers, write the unary length `m(n+1)` of the table, then for each row `e` emit the `e`-th row of
the incidence table followed by the `e`-th right-hand side bit (`conv_encode`). -/
def conv (w : List Bool) : List Bool :=
  let cols := wirePairPrefix w
  let rows := wirePairPrefix (wirePairSuffix w)
  let table := wirePairSuffix (wirePairSuffix w)
  cols ++ [false] ++ (rows ++ [false]) ++
    (List.replicate (rows.length * (cols.length + 1)) true ++ [false]) ++
    (List.range rows.length).flatMap (fun i =>
      ((wirePairPrefix table).drop (i * cols.length)).take cols.length ++
        ((wirePairSuffix table).drop i).take 1)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem conv_computableInPolyTime : ComputableInPolyTime conv encBits encBits := by
  have head := wirePairPrefix_computableInPolyTime
  have tail := wirePairSuffix_computableInPolyTime
  have hn := length_bits.comp head
  have hrows := head.comp tail
  have hm := length_bits.comp hrows
  have htable := tail.comp tail
  have ha := fst encBits Turing.MultiTapeTM.encUnary
  have hi := snd encBits Turing.MultiTapeTM.encUnary
  have hwidth := hn.comp ha
  have hvars := bitsTakeWithInput (bitsDropWithInput (head.comp (htable.comp ha))
    (unary_mul' hi hwidth)) hwidth
  have hrhs := bitsTakeWithInput (bitsDropWithInput (tail.comp (htable.comp ha)) hi) (const 1)
  have hbody := flatMapToBitsWithInput (unary_range' hm)
    (f := fun w i =>
      let width := (wirePairPrefix w).length
      let table := wirePairSuffix (wirePairSuffix w)
      ((wirePairPrefix table).drop (i * width)).take width ++
        ((wirePairSuffix table).drop i).take 1)
    (bitsAppend hvars hrhs)
  have htableSize := unary_mul' hm (unary_add' hn (const 1))
  have hheader := bitsAppend (bitsAppend (bitsAppend head (const [false]))
    (bitsAppend hrows (const [false]))) (bitsAppend ((bitsReplicate true).comp htableSize) (const [false]))
  exact bitsAppend hheader hbody

/-! ## Correctness -/

theorem take_drop_eq_ofFn {k n : ℕ} (l : List Bool) (h : k + n ≤ l.length) :
    (l.drop k).take n = List.ofFn (fun i : Fin n => l[k + i]'(by omega)) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [List.getElem_take, List.getElem_drop]

theorem boolF2_symm (x : ZMod 2) : _root_.UniqueGames.KMS.boolF2Equiv.symm x = decide (x = 1) := by
  revert x; decide

/-- The `e`-th row of the KMS table. -/
theorem rowFn_eq (I : BundledThreeLin) (e : ℕ) (he : e < I.m) :
    rowFn (wirePair (wirePair (unary I.n) (wirePair I.varsBits I.rhsBits)) (List.replicate e true)) =
      List.ofFn (fun j : Fin (I.n + 1) =>
        UniqueGames.KMS.ExecutableSourceEncoding.encodeBundledThreeLinBits I (finProdFinEquiv (⟨e, he⟩, j))) := by
  have hvlen : I.varsBits.length = I.m * I.n := by simp [BundledThreeLin.varsBits]
  have hrlen : I.rhsBits.length = I.m := by simp [BundledThreeLin.rhsBits]
  simp only [rowFn, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, unary]
  have hle : e * I.n + I.n ≤ I.varsBits.length := by
    rw [hvlen]; nlinarith
  rw [take_drop_eq_ofFn _ hle, take_drop_eq_ofFn _ (by rw [hrlen]; omega)]
  have hsymm : ∀ i : Fin I.n, finProdFinEquiv.symm (⟨e * I.n + i, by nlinarith [i.isLt]⟩ :
      Fin (I.m * I.n)) = (⟨e, he⟩, i) := by
    intro i
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  have hv : ∀ i : Fin I.n, I.varsBits[e * I.n + i]'(by omega) =
      decide (i ∈ I.inst.vars ⟨e, he⟩) := by
    intro i
    simp only [BundledThreeLin.varsBits, List.getElem_ofFn]
    rw [hsymm i]
  have hr : I.rhsBits[e + (0 : Fin 1)]'(by simp; omega) = decide (I.inst.rhs ⟨e, he⟩ = 1) := by
    simp [BundledThreeLin.rhsBits]
  have hb1 : ∀ i : Fin I.n, UniqueGames.KMS.ExecutableSourceEncoding.encodeBundledThreeLinBits I
      (finProdFinEquiv (⟨e, he⟩, i.castSucc)) = decide (i ∈ I.inst.vars ⟨e, he⟩) := by
    intro i
    simp [UniqueGames.KMS.ExecutableSourceEncoding.encodeBundledThreeLinBits, UniqueGames.KMS.SourceEncoding.finsetBits]
  have hb2 : UniqueGames.KMS.ExecutableSourceEncoding.encodeBundledThreeLinBits I
      (finProdFinEquiv (⟨e, he⟩, Fin.last I.n)) = decide (I.inst.rhs ⟨e, he⟩ = 1) := by
    simp [UniqueGames.KMS.ExecutableSourceEncoding.encodeBundledThreeLinBits, boolF2_symm]
  conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
  rw [List.ofFn_succ, List.ofFn_zero, hb2, hr]
  congr 1
  congr 1
  funext i
  rw [hv i, hb1 i]

export ForMathlib (flatMap_range_eq_flatten_ofFn)

/-- **The converter is correct**: it maps `bundledThreeLinEncoding.encode I` to the KMS input
encoding of `I`. -/
theorem conv_encode (I : BundledThreeLin) :
    conv (bundledThreeLinEncoding.encode I) =
      _root_.UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding.encode I := by
  show conv (BundledThreeLin.encode I) = UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputWire I
  simp only [conv, BundledThreeLin.encode, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    unary, List.length_replicate]
  simp only [UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputWire,
    UniqueGames.KMS.ComputationalEncoding.rawSourceThinInputWord, PCP.BGHSV05.universalUnaryNat,
    PCP.BGHSV05.universalEncodeWord, List.length_ofFn, List.append_assoc]
  simp only [List.append_cancel_left_eq]
  rw [List.ofFn_mul]
  apply flatMap_range_eq_flatten_ofFn
  intro i
  have hrow := rowFn_eq I i i.isLt
  simp only [rowFn, wirePairPrefix_wirePair, wirePairSuffix_wirePair, unary,
    List.length_replicate] at hrow
  rw [hrow]
  congr 1
  funext j
  congr 1
  apply Fin.ext
  simp [finProdFinEquiv]
  ring

end

end Hardness.ThreeLin.KMSWire
