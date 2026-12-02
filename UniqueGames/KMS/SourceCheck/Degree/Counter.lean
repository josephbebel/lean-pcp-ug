import UniqueGames.KMS.SourceCheck.Degree.FiveFold

/-!
# KMS: finite degree counter

The source promise requires every variable to occur in exactly five equations. The binary degree
machine keeps a variable's incidence count in finite control, as a counter saturating above five.
This file defines that counter and proves (`rawSourceDegreeVariableCounter_accept_iff`) that,
after counting the incidences of variable `i` over all rows, it accepts iff
`sourceVariableDegree bits i = 5`. The result concerns finite control only; it gives no runtime
bound.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding

noncomputable section

/-- The values of the saturating degree counter: `0, …, 5` and `many` (six or more). -/
inductive RawSourceDegreeCount where
  | zero
  | one
  | two
  | three
  | four
  | five
  | many
  deriving DecidableEq

instance : Fintype RawSourceDegreeCount where
  elems := {RawSourceDegreeCount.zero, RawSourceDegreeCount.one,
    RawSourceDegreeCount.two, RawSourceDegreeCount.three,
    RawSourceDegreeCount.four, RawSourceDegreeCount.five, RawSourceDegreeCount.many}
  complete := by
    intro count
    cases count <;> simp

/-- Increment of the saturating counter; `many` is fixed. -/
def rawSourceDegreeCountIncrement : RawSourceDegreeCount → RawSourceDegreeCount
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .four
  | .four => .five
  | .five => .many
  | .many => .many

/-- The counter value of a natural number: itself if at most `5`, `many` otherwise. -/
def rawSourceDegreeCountOfNat : ℕ → RawSourceDegreeCount
  | 0 => .zero
  | count + 1 => rawSourceDegreeCountIncrement (rawSourceDegreeCountOfNat count)

/-- Count the `true` entries of a bit list, starting from `count`. -/
def rawSourceDegreeCountFold : RawSourceDegreeCount → List Bool → RawSourceDegreeCount
  | count, [] => count
  | count, bit :: bits =>
      rawSourceDegreeCountFold
        (if bit then rawSourceDegreeCountIncrement count else count) bits

/-- The counter accepts exactly the value `5`. -/
def rawSourceDegreeCountAccept : RawSourceDegreeCount → Bool
  | .five => true
  | _ => false

theorem rawSourceDegreeCountIncrement_ofNat (count : ℕ) :
    rawSourceDegreeCountIncrement (rawSourceDegreeCountOfNat count) =
      rawSourceDegreeCountOfNat (count + 1) := by
  simp [rawSourceDegreeCountOfNat]

theorem rawSourceDegreeCountFold_ofNat (count : ℕ) (bits : List Bool) :
    rawSourceDegreeCountFold (rawSourceDegreeCountOfNat count) bits =
      rawSourceDegreeCountOfNat (count + (bits.filter id).length) := by
  induction bits generalizing count with
  | nil => rfl
  | cons bit bits ih =>
      cases bit with
      | false => simp [rawSourceDegreeCountFold, ih]
      | true =>
          simp [rawSourceDegreeCountFold, ih,
            rawSourceDegreeCountIncrement_ofNat,
            Nat.add_comm, Nat.add_left_comm]

theorem rawSourceDegreeCountOfNat_succ (count : ℕ) :
    rawSourceDegreeCountOfNat (Nat.succ count) =
      rawSourceDegreeCountIncrement (rawSourceDegreeCountOfNat count) := by
  rfl

theorem rawSourceDegreeCountOfNat_add_six (count : ℕ) :
    rawSourceDegreeCountOfNat (count + 6) = .many := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [show Nat.succ count + 6 = Nat.succ (count + 6) by omega]
      rw [rawSourceDegreeCountOfNat_succ, ih]
      rfl

theorem rawSourceDegreeCountAccept_ofNat_iff (count : ℕ) :
    rawSourceDegreeCountAccept (rawSourceDegreeCountOfNat count) = true ↔ count = 5 := by
  by_cases h : count < 6
  · have hcases : count = 0 ∨ count = 1 ∨ count = 2 ∨ count = 3 ∨
        count = 4 ∨ count = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rawSourceDegreeCountOfNat, rawSourceDegreeCountIncrement,
        rawSourceDegreeCountAccept]
  · have hle : 6 ≤ count := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, rawSourceDegreeCountOfNat_add_six]
    simp [rawSourceDegreeCountAccept]

theorem rawSourceDegreeFilter_map_id {α : Type*}
    (values : List α) (predicate : α → Bool) :
    ((values.map predicate).filter id).length = (values.filter predicate).length := by
  induction values with
  | nil => simp
  | cons value values ih =>
      cases h : predicate value <;> simp [h, ih]

/-- The counter, run over the incidence bits of variable `i` in all `m` rows, accepts iff the
variable occurs in exactly five equations. -/
theorem rawSourceDegreeVariableCounter_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (i : Fin n) :
    rawSourceDegreeCountAccept
        (rawSourceDegreeCountFold .zero
          ((ExecutableSourceEncoding.Raw.finList m).map
            (ExecutableSourceEncoding.Raw.sourceVarBit bits · i))) = true ↔
      ExecutableSourceEncoding.Raw.sourceVariableDegree bits i = 5 := by
  have hfold := rawSourceDegreeCountFold_ofNat 0
    ((ExecutableSourceEncoding.Raw.finList m).map
      (ExecutableSourceEncoding.Raw.sourceVarBit bits · i))
  rw [show rawSourceDegreeCountFold .zero
      ((ExecutableSourceEncoding.Raw.finList m).map
        (ExecutableSourceEncoding.Raw.sourceVarBit bits · i)) =
      rawSourceDegreeCountOfNat
        (((ExecutableSourceEncoding.Raw.finList m).map
          (ExecutableSourceEncoding.Raw.sourceVarBit bits · i)).filter id).length by
    simpa [rawSourceDegreeCountOfNat] using hfold]
  rw [rawSourceDegreeCountAccept_ofNat_iff]
  have hfilter := rawSourceDegreeFilter_map_id
    (values := ExecutableSourceEncoding.Raw.finList m)
    (predicate := fun e => ExecutableSourceEncoding.Raw.sourceVarBit bits e i)
  rw [hfilter]
  simp [ExecutableSourceEncoding.Raw.sourceVariableDegree]

end
end ComputationalEncoding
end UniqueGames.KMS
