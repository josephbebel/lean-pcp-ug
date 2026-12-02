import PCP.HarshaSudan.Encoded.Proof.ReadBlock
import CslibFrontier.Computability.Complexity.Classes.PCP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace PCP.HarshaSudan

/-- The block of width `w` at `address` of `proof` lists the bits at positions `address·w + i`,
`i < w`, with `false` past the end of the proof. -/
theorem proofReadBlock_eq_ofFn (w address : ℕ) (proof : List Bool) :
    proofReadBlock w address proof =
      List.ofFn (fun i : Fin w => proof.getD (address*w+i.val) false) := by
  apply List.ext_getElem
  · simp only [proofReadBlock_length,List.length_ofFn]
  · intro i hi hj
    have hiw : i<w := by simpa only [proofReadBlock_length] using hi
    simp only [proofReadBlock,List.getElem_take,List.getElem_ofFn]
    by_cases hp : i < (proof.drop (address*w)).length
    · rw [List.getElem_append_left hp,List.getElem_drop]
      exact (List.getD_eq_getElem proof false (by
        simp only [List.length_drop] at hp
        omega)).symm
    · have hle : (proof.drop (address*w)).length ≤ i := by omega
      rw [List.getElem_append_right hle]
      simp only [List.getElem_replicate]
      exact (List.getD_eq_default proof false (by
        simp only [List.length_drop] at hle
        omega)).symm

namespace BinaryPolynomial

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Select a certified block address by its slot number, returning zero outside the slot range. -/
theorem proofBlockAddress_computableInPolyTime {α : Type} {enc : α ↪ List Bool} (slots : ℕ)
    (address : Fin slots → α → ℕ)
    (ha : ∀ i, ComputableInPolyTime (address i) enc encUnary) :
    ComputableInPolyTime (fun p : α × ℕ =>
      if h : p.2 < slots then address ⟨p.2, h⟩ p.1 else 0)
      (encPair enc encUnary) encUnary := by
  induction slots with
  | zero =>
    simpa only [Nat.not_lt_zero, dite_false] using
      (const (encIn := encPair enc encUnary) (encOut := encUnary) 0)
  | succ n ih =>
    have hx := fst enc encUnary
    have hi := snd enc encUnary
    have htail := (ih (fun i => address i.succ) (fun i => ha i.succ)).comp
      (hx.prod (unary_sub' hi (const 1)))
    have h := ComputableInPolyTime.ite (decide_eq' hi (const 0)) ((ha 0).comp hx) htail
    apply h.of_enc_eq
    rintro ⟨x, i⟩
    cases i with
    | zero => simp
    | succ j =>
      by_cases hj : j < n <;> simp [hj, Fin.succ]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
/-- Enumerate the queried bits of a fixed number of equally wide proof blocks. -/
theorem proofBlockPositions_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (slots : ℕ) {width : α → ℕ} {address : α × ℕ → ℕ}
    (hw : ComputableInPolyTime width enc Turing.MultiTapeTM.encUnary)
    (ha : ComputableInPolyTime address
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary) :
    ComputableInPolyTime (fun x => (List.range (slots * width x)).map fun i =>
      address (x, i / width x) * width x + i % width x) enc (encList encNat) := by
  have hx := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hwidth := hw.comp hx
  have haddress := ha.comp (hx.prod (unary_div' hi hwidth))
  have hpos := unary_to_binary.comp
    (unary_add' (unary_mul' haddress hwidth) (unary_mod' hi hwidth))
  exact mapWith hpos id' (unary_range' (unary_mul' (const slots) hw))

/-- Use a block-address verifier as a nonadaptive Frontier PCP verifier. -/
def proofBlockPCPVerifier {α : Type} (slots : ℕ) (coins width : α → ℕ)
    (address : (α × List Bool) × ℕ → ℕ)
    (verdict : (α × List Bool) × List Bool → Bool) : Cslib.Complexity.PCPVerifier α where
  coins := coins
  queries x := (List.range (slots * width x.1)).map fun i =>
    address (x, i / width x.1) * width x.1 + i % width x.1
  verdict := verdict

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem proofBlockPCPVerifier_polyTime {α : Type} {enc : α ↪ List Bool}
    (slots : ℕ) {coins width : α → ℕ}
    {address : (α × List Bool) × ℕ → ℕ}
    {verdict : (α × List Bool) × List Bool → Bool}
    (hc : ComputableInPolyTime coins enc encNat)
    (hw : ComputableInPolyTime width enc Turing.MultiTapeTM.encUnary)
    (ha : ComputableInPolyTime address
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair enc encBits)
        Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary)
    (hv : ComputableInPolyTime verdict
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair enc encBits) encBits) encBool) :
    (proofBlockPCPVerifier slots coins width address verdict).PolyTime enc where
  coins := hc
  queries := proofBlockPositions_computableInPolyTime slots (hw.comp (fst enc encBits)) ha
  verdict := hv


theorem proofBlockPCPVerifier_answers {α : Type} (slots : ℕ) (coins width : α → ℕ)
    (address : (α × List Bool) × ℕ → ℕ) (verdict : (α × List Bool) × List Bool → Bool)
    (x : α × List Bool) (proof : List Bool) :
    Cslib.Complexity.PCPVerifier.answers proof
      ((proofBlockPCPVerifier slots coins width address verdict).queries x) =
      (List.ofFn fun i : Fin slots => proofReadBlock (width x.1) (address (x, i.val)) proof).flatten := by
  have hlist (n : ℕ) (f : ℕ → Bool) :
      (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
    apply List.ext_getElem <;> simp
  simp only [Cslib.Complexity.PCPVerifier.answers, proofBlockPCPVerifier, List.map_map]
  rw [hlist, List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext slot
  rw [proofReadBlock_eq_ofFn]
  apply congrArg List.ofFn
  funext bit
  have hw : 0 < width x.1 := Nat.zero_lt_of_lt bit.isLt
  have hdiv : (slot.val * width x.1 + bit.val) / width x.1 = slot.val := by
    rw [Nat.mul_comm slot.val, Nat.mul_add_div hw, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
  have hmod : (slot.val * width x.1 + bit.val) % width x.1 = bit.val := by
    have hh := Nat.mod_add_div (slot.val * width x.1 + bit.val) (width x.1)
    rw [hdiv, Nat.mul_comm (width x.1) slot.val] at hh
    omega
  simp only [Function.comp_def, hdiv, hmod]

/-- If each queried block lies within the table, so does every bit the verifier reads. -/
theorem proofBlockPCPVerifier_queries_lt {α : Type} (slots : ℕ) (coins width : α → ℕ)
    (address : (α × List Bool) × ℕ → ℕ) (verdict : (α × List Bool) × List Bool → Bool)
    (x : α × List Bool) (count : ℕ)
    (ha : ∀ j < slots, address (x, j) < count)
    {i : ℕ} (hi : i ∈ (proofBlockPCPVerifier slots coins width address verdict).queries x) :
    i < count * width x.1 := by
  simp only [proofBlockPCPVerifier, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hw : 0 < width x.1 := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hj
  have hslot : j / width x.1 < slots := (Nat.div_lt_iff_lt_mul hw).mpr hj
  calc
    _ < (address (x, j / width x.1) + 1) * width x.1 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (Nat.mod_lt _ hw) _
    _ ≤ count * width x.1 := Nat.mul_le_mul_right _ (ha _ hslot)

end BinaryPolynomial
end PCP.HarshaSudan
