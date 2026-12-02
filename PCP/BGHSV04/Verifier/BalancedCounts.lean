import PCP.BGHSV04.Verifier.BalancedArity

/-!
# Predicate counts at balanced query arity

Every slot contributes its full repetition block. The distinguished slot
receives the remaining queries, all of which have the same predicate value.
-/

namespace PCP.BGHSV04

open Finset

/-- Count every query whose slot satisfies `P`, including the remainder block. -/
theorem card_filter_cast_balanced {N t s Q : ℕ}
    (hN : 0 < N) (hQ : N * t + s = Q) (P : Fin N → Prop) [DecidablePred P] :
    (univ.filter (fun q : Fin Q =>
      P (balancedQuerySlot (t := t) (s := s) hN (Fin.cast hQ.symm q)))).card =
      t * (univ.filter P).card + (if P ⟨0, hN⟩ then s else 0) := by
  subst Q
  have hleft := card_filter_cast_repeated (N := N) (t := t) rfl P
  rw [Finset.card_filter] at hleft
  simp only [Fin.cast_eq_self] at hleft
  rw [Finset.card_filter, Fin.sum_univ_add]
  simp only [Fin.cast_eq_self, balancedQuerySlot_castAdd, balancedQuerySlot_natAdd]
  rw [hleft]
  by_cases h : P ⟨0, hN⟩ <;> simp [h]

/-- The population of a class of slots at the fixed query count `M * L`. -/
theorem card_filter_balancedQueryCountSlot {N : ℕ} (M L : ℕ)
    (hN : 0 < N) (P : Fin N → Prop) [DecidablePred P] :
    (univ.filter (fun q => P (balancedQueryCountSlot M L hN q))).card =
      balancedQueryRepeat M L N * (univ.filter P).card +
        (if P ⟨0, hN⟩ then balancedQueryRemainder M L N else 0) :=
  card_filter_cast_balanced hN (balancedQuery_spec M L N) P

/-- Within any nonempty category of slots, balanced repetition changes the
fraction satisfying `hit` by at most the fraction of that category's reads
belonging to the remainder. A category excluding slot zero has no distortion. -/
theorem abs_sub_balancedConditionalFrequency_le {N t s : ℕ} (hN : 0 < N) (ht : 0 < t)
    (category hit : Fin N → Prop) [DecidablePred category] [DecidablePred hit]
    (hcategory : 0 < (univ.filter category).card) :
    let slot := balancedQuerySlot (t := t) (s := s) hN
    let count := (univ.filter category).card
    let remainder := if category ⟨0, hN⟩ then s else 0
    |((univ.filter fun q => category (slot q) ∧ hit (slot q)).card : ℝ) /
        (univ.filter fun q => category (slot q)).card -
        ((univ.filter fun i => category i ∧ hit i).card : ℝ) / count| ≤
      (remainder : ℝ) / ((count : ℝ) * t + remainder) := by
  intro slot count remainder
  let d := (univ.filter fun i => category i ∧ hit i).card
  let D := t * d + (if category ⟨0, hN⟩ ∧ hit ⟨0, hN⟩ then s else 0)
  have hd : d ≤ count := by
    apply card_le_card
    intro i hi
    obtain ⟨hi', hc, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi', hc⟩
  have hDlo : t * d ≤ D := Nat.le_add_right _ _
  have hDhi : D ≤ t * d + remainder := by
    by_cases hcat : category ⟨0, hN⟩ <;> by_cases hh : hit ⟨0, hN⟩ <;>
      simp [D, remainder, hcat, hh]
  have hn : (0 : ℝ) < count := by exact_mod_cast hcategory
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hq : 0 < (count : ℝ) * t + remainder := by positivity
  have hdn : (d : ℝ) ≤ count := by exact_mod_cast hd
  have hlo : (t : ℝ) * d ≤ D := by exact_mod_cast hDlo
  have hhi : (D : ℝ) ≤ t * d + remainder := by exact_mod_cast hDhi
  have hs : (0 : ℝ) ≤ remainder := Nat.cast_nonneg _
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hc := card_filter_cast_balanced hN (t := t) (s := s) rfl category
  have hm := card_filter_cast_balanced hN (t := t) (s := s) rfl (fun i => category i ∧ hit i)
  simp only [Fin.cast_eq_self] at hc hm
  change |((univ.filter fun q => category (balancedQuerySlot hN q) ∧
        hit (balancedQuerySlot hN q)).card : ℝ) /
      (univ.filter fun q => category (balancedQuerySlot hN q)).card - (d : ℝ) / count| ≤ _
  rw [hm, hc]
  change |(D : ℝ) / ((t * count + remainder : ℕ) : ℝ) - (d : ℝ) / count| ≤ _
  simp only [Nat.cast_add, Nat.cast_mul, mul_comm (t : ℝ) (count : ℝ)]
  rw [abs_le]
  constructor
  · have h := balanced_div_sub_div_le_of_ge hn hq hs hdn hlo
    linarith only [h]
  · exact balanced_div_sub_div_le_of_le hn hq hs hd' hhi

end PCP.BGHSV04
