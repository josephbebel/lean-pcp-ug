import Hardness.BhangaleKhot.Sparsify.Spec
import Hardness.BhangaleKhot.Sparsify.FrontierBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot.Poly.Apps Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Read the little-endian coin block starting at `offset`, padding missing bits with zero. -/
def sampleCoinWord (ρ : List Bool) (offset width : ℕ) : List Bool :=
  (List.range width).map fun i => bitAt ρ (i + offset)

theorem sampleCoinWord_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {ρ : X → List Bool} {start width : X → ℕ}
    (hρ : ComputableInPolyTime ρ enc encBits)
    (hstart : ComputableInPolyTime start enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun x => sampleCoinWord (ρ x) (start x) (width x)) enc encBits := by
  apply mapToBitsWithInput (range.comp hwidth)
  have hx := fst enc encUnary
  have hi := snd enc encUnary
  have h := optionGetDWithInput
    (bitsGetElem? (hρ.comp hx) (unary_add' hi (hstart.comp hx))) (const false)
  exact h.of_enc_eq fun x => by
    simp [bitAt, List.getD_eq_getElem?_getD]

theorem ofBits_range_map (width : ℕ) (b : ℕ → Bool) :
    ofBits ((List.range width).map b) =
      ∑ i ∈ Finset.range width, (b i).toNat * 2 ^ i := by
  induction width generalizing b with
  | zero => simp [ofBits]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Finset.sum_range_succ']
    change Nat.bit (b 0) (ofBits ((List.range k).map (fun i => b (i + 1)))) = _
    rw [ih, Nat.bit, Nat.mul_comm 2, Finset.sum_mul]
    simp only [pow_succ, Nat.mul_assoc, pow_zero, Nat.mul_one]
    cases b 0 <;> simp [Nat.add_comm]

/-- Compute the residue without expanding the potentially exponential numeric value into unary.
A zero modulus is treated as one, so the result has a uniform unary bound. -/
def sampleCoinResidue (ρ : List Bool) (start width modulus : ℕ) : ℕ :=
  ofBits (sampleCoinWord ρ start width) % max modulus 1

theorem sampleCoinResidue_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {ρ : X → List Bool} {start width modulus : X → ℕ}
    (hρ : ComputableInPolyTime ρ enc encBits)
    (hstart : ComputableInPolyTime start enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hmod : ComputableInPolyTime modulus enc encUnary) :
    ComputableInPolyTime
      (fun x => sampleCoinResidue (ρ x) (start x) (width x) (modulus x)) enc encUnary := by
  have hbound := unary_max.comp (hmod.prod (const 1))
  have hcoin := bitsToNat.comp (sampleCoinWord_computableInPolyTime hρ hstart hwidth)
  have hres := binary_mod' hcoin (unary_to_binary.comp hbound)
  apply binary_to_unary_bounded hres hbound
  intro x
  exact (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le

theorem sampleCoinResidue_eq (P : Params) (T : WeightedTupleInstance) (ρ : List Bool)
    (t : Fin (nSamples P T)) (s : Fin 3) {n : ℕ} (hn : 0 < n) :
    sampleCoinResidue ρ (bitsPer P T * (s.val + 3 * t.val)) (bitsPer P T) n =
      (coinsOf P T ρ t s).val % n := by
  rw [sampleCoinResidue, max_eq_left hn, sampleCoinWord, ofBits_range_map,
    coinsOf_val]

/-- Read one of the three numbers in a sample from the encoded instance and coin stream. -/
def frontierSampleResidue (P : Params) (slot : ℕ) (w ρ : List Bool)
    (t modulus : ℕ) : ℕ :=
  let width := frontierCoinWidth P w
  sampleCoinResidue ρ (width * (slot + 3 * t)) width modulus

theorem frontierSampleResidue_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) (slot : ℕ) {w ρ : X → List Bool} {t modulus : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (hρ : ComputableInPolyTime ρ enc encBits)
    (ht : ComputableInPolyTime t enc encUnary)
    (hmod : ComputableInPolyTime modulus enc encUnary) :
    ComputableInPolyTime (fun x => frontierSampleResidue P slot (w x) (ρ x) (t x) (modulus x))
      enc encUnary :=
  let hwidth := (frontierCoinWidth_computableInPolyTime P).comp hw
  sampleCoinResidue_computableInPolyTime hρ
    (unary_mul' hwidth (unary_add' (const slot) (unary_mul' (const 3) ht))) hwidth hmod

theorem frontierSampleResidue_encode (P : Params) (T : WeightedTupleInstance) (ρ : List Bool)
    (t : Fin (nSamples P T)) (s : Fin 3) {n : ℕ} (hn : 0 < n) :
    frontierSampleResidue P s.val (weightedTupleEncoding.encode T) ρ t.val n =
      (coinsOf P T ρ t s).val % n := by
  unfold frontierSampleResidue
  rw [frontierCoinWidth_encode]
  exact sampleCoinResidue_eq P T ρ t s hn

/-- The first sample slot supplies the index into the list of constraint occurrences. -/
theorem frontierConstraintResidue_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) {w ρ : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits)
    (hρ : ComputableInPolyTime ρ enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime
      (fun x => frontierSampleResidue P 0 (w x) (ρ x) (t x) (frontierConstraintTotal (w x)))
      enc encUnary :=
  frontierSampleResidue_computableInPolyTime P 0 hw hρ ht
    (frontierConstraintTotal_computableInPolyTime.comp hw)

theorem frontierConstraintResidue_encode (P : Params) (T : WeightedTupleInstance) (ρ : List Bool)
    (t : Fin (nSamples P T)) :
    frontierSampleResidue P 0 (weightedTupleEncoding.encode T) ρ t.val
        (frontierConstraintTotal (weightedTupleEncoding.encode T)) =
      (coinsOf P T ρ t 0).val % ctot T := by
  rw [frontierConstraintTotal_encode]
  exact frontierSampleResidue_encode P T ρ t 0 (ctot_pos T)

end Hardness.BhangaleKhot.Sparsify
