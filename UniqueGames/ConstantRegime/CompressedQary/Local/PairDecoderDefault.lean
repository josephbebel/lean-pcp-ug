import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder

/-!
# Nonempty default wrapper for local pair-list decoders

The pair-list decoder interface only bounds list size.  Some downstream list-valued routes also
need nonempty candidate lists.  Adding a fixed default label preserves the same local soundness
threshold and increases the size bound by one.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace SmallLocalPairListDecoder

variable {A Table Edge : Type*} [Fintype A] [DecidableEq A]

/--
Add one fixed default label to every decoded list.

This is the safe way to obtain nonempty candidate lists from a pair-list decoder.  It is weaker
only in list size (`M + 1`), and keeps the same local value, transport, and threshold fields.
-/
def addDefault
    (D : SmallLocalPairListDecoder A Table Edge) (a0 : A) :
    SmallLocalPairListDecoder A Table Edge where
  M := D.M + 1
  M_pos := Nat.succ_pos D.M
  tau := D.tau
  tau_nonneg := D.tau_nonneg
  tau_lt_one := D.tau_lt_one
  decode := fun t => D.decode t ∪ ({a0} : Finset A)
  decode_card := by
    intro t
    calc
      (D.decode t ∪ ({a0} : Finset A)).card ≤
          (D.decode t).card + ({a0} : Finset A).card := by
            exact Finset.card_union_le (D.decode t) ({a0} : Finset A)
      _ ≤ D.M + 1 := by
            have hcard := D.decode_card t
            simpa using Nat.add_le_add_right hcard 1
  theta := D.theta
  localValue := D.localValue
  localValue_nonneg := D.localValue_nonneg
  localValue_le_one := D.localValue_le_one
  sound := by
    intro e t0 t1
    let old : Prop := ∃ a ∈ D.decode t0, D.theta e a ∈ D.decode t1
    let new : Prop :=
      ∃ a ∈ D.decode t0 ∪ ({a0} : Finset A),
        D.theta e a ∈ D.decode t1 ∪ ({a0} : Finset A)
    have hold_new : old → new := by
      rintro ⟨a, ha0, ha1⟩
      exact ⟨a, Finset.mem_union.mpr (Or.inl ha0), Finset.mem_union.mpr (Or.inl ha1)⟩
    have hind : (if old then (1 : ℝ) else 0) ≤ if new then (1 : ℝ) else 0 := by
      by_cases hold : old
      · have hnew : new := hold_new hold
        simp [old, new, hold, hnew]
      · by_cases hnew : new <;> simp [old, new, hold, hnew]
    have hcoef : 0 ≤ 1 - D.tau := by
      linarith [D.tau_lt_one]
    have hmul := mul_le_mul_of_nonneg_left hind hcoef
    have hsound := D.sound e t0 t1
    change
      D.localValue e t0 t1 ≤
        D.tau + (1 - D.tau) * (if new then (1 : ℝ) else 0)
    change
      D.localValue e t0 t1 ≤
        D.tau + (1 - D.tau) * (if old then (1 : ℝ) else 0) at hsound
    linarith

@[simp]
theorem addDefault_decode_default_mem
    (D : SmallLocalPairListDecoder A Table Edge) (a0 : A) (t : Table) :
    a0 ∈ (D.addDefault a0).decode t := by
  simp [addDefault]

theorem addDefault_decode_nonempty
    (D : SmallLocalPairListDecoder A Table Edge) (a0 : A) (t : Table) :
    ((D.addDefault a0).decode t).Nonempty := by
  exact ⟨a0, addDefault_decode_default_mem D a0 t⟩

@[simp]
theorem addDefault_M
    (D : SmallLocalPairListDecoder A Table Edge) (a0 : A) :
    (D.addDefault a0).M = D.M + 1 := rfl

theorem addDefault_decode_card_le
    (D : SmallLocalPairListDecoder A Table Edge) (a0 : A) (t : Table) :
    ((D.addDefault a0).decode t).card ≤ D.M + 1 := by
  exact (D.addDefault a0).decode_card t

end SmallLocalPairListDecoder

end

end UniqueGames.ConstantRegime
