import PCP.HarshaSudan.Encoded.MIP.PlanePointVector
import PCP.HarshaSudan.BinaryField.FrontierCounter
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# The canonical grid of field elements

The MIP verifier `hsFullQuestions` built from a GapPCS instance needs a set `S ⊆ 𝔽` of `N` field
elements and an injection of the `k` constraint indices into `S^r`. Given a bijection
`fieldBits : (Fin E → Bool) ≃ 𝔽` between coefficient words and field elements, the canonical grid
`canonicalGrid` consists of the field elements whose coefficient word has rank below `N` in the
order of `boolFunIndex E`, and `canonicalGridTupleEmbedding` writes an index `j < k ≤ N^r` in base
`N` with digits in that grid. `canonicalGridRankFlag` tests grid membership of a coefficient word.
-/

namespace PCP.HarshaSudan
section

/-- The injection `Fin N ↪ 𝔽` sending `j` to the field element whose coefficient word has rank `j`
in the order of `boolFunIndex E`. -/
def canonicalGridEmbedding {F : Type*} {E N : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E) : Fin N ↪ F where
  toFun j := fieldBits ((boolFunIndex E).symm (Fin.castLE hcap j))
  inj' := by
    intro a b h
    have h' := fieldBits.injective h
    have h'' := (boolFunIndex E).symm.injective h'
    apply Fin.ext
    exact congrArg (fun x : Fin (2 ^ E) => x.val) h''

/-- The canonical grid: the `N` field elements whose coefficient words have rank below `N`. -/
def canonicalGrid {F : Type*} [DecidableEq F] {E N : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E) : Finset F :=
  Finset.univ.map (canonicalGridEmbedding fieldBits hcap)

theorem canonicalGrid_card {F : Type*} [DecidableEq F] {E N : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E) :
    (canonicalGrid fieldBits hcap).card = N := by
  simp [canonicalGrid]

theorem mem_canonicalGrid_iff {F : Type*} [DecidableEq F] {E N : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E) (β : F) :
    β ∈ canonicalGrid fieldBits hcap ↔
      ((boolFunIndex E) (fieldBits.symm β)).val < N := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    change fieldBits ((boolFunIndex E).symm (Fin.castLE hcap j)) = β at hj
    rw [← hj]
    simp
  · intro h
    let j : Fin N := ⟨((boolFunIndex E) (fieldBits.symm β)).val, h⟩
    apply Finset.mem_map.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    have hidx : Fin.castLE hcap j = boolFunIndex E (fieldBits.symm β) :=
      Fin.ext rfl
    change fieldBits ((boolFunIndex E).symm (Fin.castLE hcap j)) = β
    rw [hidx, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- A field element given by its coefficient word lies in the canonical grid exactly when its
big-endian value is below `N`. -/
theorem mem_canonicalGrid_coeff_iff {F : Type*} [DecidableEq F] {E N : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E)
    (bits : Fin E → Bool) :
    fieldBits bits ∈ canonicalGrid fieldBits hcap ↔
      Cslib.BitString.binaryValue (List.ofFn bits) < N := by
  rw [mem_canonicalGrid_iff]
  simp only [Equiv.symm_apply_apply, boolFunIndex_val_eq_binaryValue]

open UniqueGames.DKKMS in
/-- Compare the coefficient word with the unary grid bound. The threshold uses the low bits
visible to the comparison, capped by the field and coefficient word widths. -/
def canonicalGridRankFlag (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  let bound := wirePairPrefix rest
  let word := wirePairSuffix rest
  [decide (Cslib.BitString.binaryValue word < bound.length % 2 ^ min lower.length word.length)]

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem canonicalGridRankFlag_computableInPolyTime :
    ComputableInPolyTime canonicalGridRankFlag encBits encBits := by
  have readPrefix := wirePairPrefix_computableInPolyTime
  have readSuffix := wirePairSuffix_computableInPolyTime
  have word := readSuffix.comp readSuffix
  have width := unary_min' (length_bits.comp readPrefix) (length_bits.comp word)
  have modulus := binary_pow' (const 2) width
  have bound := unary_to_binary.comp (length_bits.comp (readPrefix.comp readSuffix))
  have compare := binary_lt' (bitsBinaryValue.comp word) (binary_mod' bound modulus)
  apply (ComputableInPolyTime.ite compare (const (encOut := encBits) [true])
    (const [false])).of_enc_eq
  intro z
  simp only [canonicalGridRankFlag, Function.comp_def]
  split <;> rename_i h
  · rw [h]
  · rw [Bool.eq_false_of_not_eq_true h]

open UniqueGames.DKKMS in
theorem canonicalGridRankFlag_wirePair (lower N word : List Bool)
    (hword : word.length = lower.length) (hN : N.length < 2 ^ lower.length) :
    canonicalGridRankFlag (wirePair lower (wirePair N word)) =
      [decide (Cslib.BitString.binaryValue word < N.length)] := by
  simp only [canonicalGridRankFlag, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    hword, min_self, Nat.mod_eq_of_lt hN]

/-- The injection of constraint indices `Fin k` into tuples `Fin r → canonicalGrid` for `k ≤ N^r`:
the base-`N` digits of the index (`finFunctionFinEquiv.symm`, computed by division and remainder),
each mapped into the grid by `canonicalGridEmbedding`. -/
def canonicalGridTupleEmbedding {F : Type*} [DecidableEq F] {E N k r : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E)
    (hk : k ≤ N ^ r) : Fin k ↪ (Fin r → canonicalGrid fieldBits hcap) where
  toFun j i :=
    let digit := (finFunctionFinEquiv.symm (Fin.castLE hk j)) i
    ⟨canonicalGridEmbedding fieldBits hcap digit,
      Finset.mem_map.mpr ⟨digit, Finset.mem_univ _, rfl⟩⟩
  inj' := by
    intro a b h
    have hdigits : finFunctionFinEquiv.symm (Fin.castLE hk a) =
        finFunctionFinEquiv.symm (Fin.castLE hk b) := by
      funext i
      have hi := congrFun h i
      have hv := congrArg Subtype.val hi
      exact (canonicalGridEmbedding fieldBits hcap).injective hv
    have hcast := finFunctionFinEquiv.symm.injective hdigits
    apply Fin.ext
    exact congrArg (fun x : Fin (N ^ r) => x.val) hcast

end
end PCP.HarshaSudan
