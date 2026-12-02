import PCP.MRTwoQuery.Encoded.Field
import PCP.MRTwoQuery.Section9.BinaryDomain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

/-!
# The reader's proof grid

The grid on which the source proof is placed: the first `b` reader-field elements in
little-endian coefficient order (`readerGridEmbedding`), proof cell `i` at its base-`b` digit
vector (`readerGridPoint`), the dimension schedule `readerGridDimension b L =
max 5 ⌈log_b L⌉`, and Frontier serializers for coordinates and complete grid points.
-/

namespace PCP.MRTwoQuery
attribute [local irreducible] readerLowerWord readerFieldEquiv

/-- The reader field `ReaderField b` has at least `b` elements: `b ≤ 2^(readerFieldDegree b)`. -/
theorem readerGridScale_le_card (b : ℕ) : b ≤ 2^(readerFieldDegree b) := by
  calc
    b ≤ max b 2 := Nat.le_max_left _ _
    _ ≤ 2^Nat.clog 2 (max b 2) := Nat.le_pow_clog (by decide) _
    _ ≤ 2^(readerFieldDegree b) := Nat.pow_le_pow_right (by decide) (by unfold readerFieldDegree; omega)

/-- The first `b` reader-field elements in little-endian coefficient order: `i` is sent to the
element whose coefficient word is the `readerFieldDegree b`-bit little-endian encoding of `i`. -/
noncomputable def readerGridEmbedding (b : ℕ) : Fin b ↪ ReaderField b where
  toFun i := readerFieldDecode b (Cslib.BitString.lowBits (readerFieldDegree b) i.val)
  inj' := readerFieldDecode_lowBits_injective b b (readerGridScale_le_card b)

/-- The grid alphabet: the `b` field elements in the image of `readerGridEmbedding b`. -/
noncomputable def readerGridAlphabet (b : ℕ) : Finset (ReaderField b) :=
  Finset.univ.map (readerGridEmbedding b)

theorem readerGridAlphabet_card (b : ℕ) : (readerGridAlphabet b).card=b := by
  simp only [readerGridAlphabet,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- The grid point of proof cell `i` (for `L ≤ b^m`): coordinate `j` is the `j`-th base-`b`
digit of `i`, embedded into the field by `readerGridEmbedding`. -/
noncomputable def readerGridPoint (b m L : ℕ) (hcap : L ≤ b^m)
    (i : Fin L) (j : Fin m) : ReaderField b :=
  readerGridEmbedding b ((finFunctionFinEquiv.symm (Fin.castLE hcap i)) j)

theorem readerGridPoint_mem (b m L : ℕ) (hcap : L ≤ b^m) (i : Fin L) (j : Fin m) :
    readerGridPoint b m L hcap i j ∈ readerGridAlphabet b := by
  exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem readerGridPoint_injective (b m L : ℕ) (hcap : L ≤ b^m) :
    Function.Injective (readerGridPoint b m L hcap) := by
  intro i k h
  have hdigits : finFunctionFinEquiv.symm (Fin.castLE hcap i) =
      finFunctionFinEquiv.symm (Fin.castLE hcap k) := by
    funext j
    exact (readerGridEmbedding b).injective (congrFun h j)
  exact Fin.ext (congrArg (fun z : Fin (b^m) => z.val) (finFunctionFinEquiv.symm.injective hdigits))

/-- The grid dimension `max 5 ⌈log_b L⌉`, with the base replaced by `max b 2` so that the
definition is total in `b`. -/
def readerGridDimension (b L : ℕ) : ℕ := max 5 (Nat.clog (max b 2) L)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem readerGridDimension_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {scale count : α → ℕ} (hs : ComputableInPolyTime scale enc encUnary)
    (hc : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => readerGridDimension (scale x) (count x)) enc encUnary := by
  let test := fun x j => decide ((max (scale x) 2)^j < count x)
  have hx := fst enc encUnary
  have hb := (unary_to_binary.comp (unary_max' hs (const 2))).comp hx
  have he := snd enc encUnary
  have hn := (unary_to_binary.comp hc).comp hx
  have ht : ComputableInPolyTime (fun p : α × ℕ => test p.1 p.2)
      (encPair enc encUnary) encBool := binary_lt' (binary_pow' hb he) hn
  have hfilter := filterWithInput (test := test) (unary_range' hc) ht
  have hlog : ComputableInPolyTime (fun x => Nat.clog (max (scale x) 2) (count x)) enc encUnary := by
    apply ((length_list encUnary).comp hfilter).of_enc_eq
    intro x
    have hb : 1 < max (scale x) 2 := lt_of_lt_of_le (by decide) (le_max_right _ _)
    have hle : Nat.clog (max (scale x) 2) (count x) ≤ count x :=
      (Nat.clog_le_iff_le_pow hb).2 (Nat.lt_pow_self hb).le
    have heq : (List.range (count x)).filter (test x) =
        List.range (Nat.clog (max (scale x) 2) (count x)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hle, List.range_add, List.filter_append]
      have ht' (j : ℕ) : test x j = true ↔ j < Nat.clog (max (scale x) 2) (count x) := by
        exact decide_eq_true_iff.trans (Nat.lt_clog_iff_pow_lt hb).symm
      rw [List.filter_eq_self.mpr (fun j hj => (ht' j).mpr (List.mem_range.mp hj))]
      have hnil : ((List.range (count x - Nat.clog (max (scale x) 2) (count x))).map
          (Nat.clog (max (scale x) 2) (count x) + ·)).filter (test x) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj hjt
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        have := (ht' _).mp hjt
        omega
      rw [hnil, List.append_nil]
    simp only [Function.comp_def, heq, List.length_range]
  exact unary_max' (const 5) hlog

theorem readerGridPower_le (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) :
    b^(readerGridDimension b L) ≤ b^5*L := by
  unfold readerGridDimension
  rw [max_eq_left hb]
  rcases le_total (Nat.clog b L) 5 with hsmall | hlarge
  · rw [max_eq_left hsmall]
    exact Nat.le_mul_of_pos_right _ hL
  · rw [max_eq_right hlarge]
    calc
      b^Nat.clog b L ≤ b*L := pow_clog_le_mul_self (by omega) hL
      _ ≤ b^5*L := Nat.mul_le_mul_right L (by
        calc b = b^1 := by simp
             _ ≤ b^5 := Nat.pow_le_pow_right (by omega) (by omega))

/-- The reader's coordinate digit on typed source, cell and coordinate inputs. -/
def frontierReaderGridCoordinate (scale count : List Bool → ℕ)
    (p : List Bool × (ℕ × ℕ)) : List Bool :=
  let b := max (scale p.1) 2
  let divisor := min (b^p.2.2) (b^5*max (count p.1) 1)
  Cslib.BitString.lowBits (readerFieldDegree (scale p.1)) (p.2.1/divisor%b)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderGridCoordinate_computableInPolyTime {scale count : List Bool → ℕ}
    (hscale : ComputableInPolyTime scale encBits encUnary)
    (hcount : ComputableInPolyTime count encBits encUnary) :
    ComputableInPolyTime (frontierReaderGridCoordinate scale count)
      (encPair encBits (encPair encUnary encUnary)) encBits := by
  have hs := fst encBits (encPair encUnary encUnary)
  have hp := snd encBits (encPair encUnary encUnary)
  have hb := unary_max' (hscale.comp hs) (const 2)
  have hb₂ := unary_to_binary.comp hb
  have hi := unary_to_binary.comp ((fst encUnary encUnary).comp hp)
  have hj := (snd encUnary encUnary).comp hp
  have hcap := unary_to_binary.comp (unary_mul' ((unary_pow 5).comp hb)
    (unary_max' (hcount.comp hs) (const 1)))
  have hdivisor := binary_min' (binary_pow' hb₂ hj) hcap
  have hwidth := unary_mul' (const 64) (binary_clog_two.comp hb₂)
  exact bitsLow hwidth
    (binary_mod' (binary_div' hi hdivisor) hb₂)

theorem frontierReaderGridCoordinate_reflect (scale count : List Bool → ℕ) (source : List Bool)
    (hb : 2 ≤ scale source) (hL : 1 ≤ count source)
    (hcap : count source ≤ (scale source)^(readerGridDimension (scale source) (count source)))
    (i : Fin (count source)) (j : Fin (readerGridDimension (scale source) (count source))) :
    frontierReaderGridCoordinate scale count (source,i.val,j.val) =
      readerFieldEncode (scale source)
        (readerGridPoint (scale source) _ (count source) hcap i j) := by
  have hpow : (scale source)^j.val ≤ (scale source)^5*count source :=
    (Nat.pow_le_pow_right (by omega) j.isLt.le).trans
      (readerGridPower_le (scale source) (count source) hb hL)
  simp only [frontierReaderGridCoordinate, max_eq_left hb, max_eq_left hL, min_eq_left hpow]
  change Cslib.BitString.lowBits _ _ = readerFieldEncode (scale source)
    (readerFieldDecode (scale source) (Cslib.BitString.lowBits _ _))
  exact (readerFieldEncode_decode _ _ (Cslib.BitString.length_lowBits _ _)).symm

/-- Serialize every coordinate of one proof cell's grid point. -/
def frontierReaderGridPoint (scale count : List Bool → ℕ) (p : List Bool × ℕ) : List Bool :=
  (List.range (readerGridDimension (scale p.1) (count p.1))).flatMap
    (fun j => frontierReaderGridCoordinate scale count (p.1,p.2,j))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderGridPoint_computableInPolyTime {scale count : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hc : ComputableInPolyTime count encBits encUnary) :
    ComputableInPolyTime (frontierReaderGridPoint scale count) (encPair encBits encUnary) encBits := by
  let input := encPair encBits encUnary
  have hprefix := fst input encUnary
  have hdimension := (readerGridDimension_computableInPolyTime hs hc).comp (fst encBits encUnary)
  have hentry : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ => frontierReaderGridCoordinate scale count (p.1.1,p.1.2,p.2))
      (encPair input encUnary) encBits :=
    (frontierReaderGridCoordinate_computableInPolyTime hs hc).comp
      (((fst encBits encUnary).comp hprefix).prod
        (((snd encBits encUnary).comp hprefix).prod (snd input encUnary)))
  have hpoint := flatMapToBitsWithInput
    (f := fun (p : List Bool × ℕ) (j : ℕ) => frontierReaderGridCoordinate scale count (p.1,p.2,j))
    (unary_range' hdimension) hentry
  apply hpoint.of_enc_eq
  intro p
  simp only [frontierReaderGridPoint, Function.comp_def]

end PCP.MRTwoQuery

