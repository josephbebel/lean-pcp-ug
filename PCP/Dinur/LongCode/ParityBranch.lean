import PCP.Dinur.LongCode.Tester
import Mathlib

/-!
# The parity branch of Dinur's modified long-code test (Prop 7.3, case b)

This file proves the quantitative lower bound on the parity-branch rejection
probability `parityReject σ A` when `A` is close to a dictator `Acode a'` but
`σ` disagrees with `a'` on many coordinates (Proposition 7.3, case b, of Dinur,
*The PCP theorem by gap amplification*).

The headline result is `parityReject_ge_of_dictator`, valid for every `σ`, `A` and `a'`:

`(#{i | σ i ≠ a' i} / s) * (1 - 2 * wordDist A (Acode a')) ≤ parityReject σ A`.

The proof:
* `dictator_parity`: for a dictator, `xor (Acode a' f) (Acode a' (addBasis i f)) = a' i`;
* `Good i`: the inputs where `A` agrees with the dictator at both `f` and `f+e_i`;
* on `Good i`, when `σ i ≠ a' i`, the parity check fails (`Good_subset_Fail_of_dis`);
* `card_Good_ge`: `|Good i| ≥ L - 2D` (each "bad" set has size `D = wordDist·L`,
  the `f+e_i` one via the involution `addBasis i`);
* sum over the disagreement coordinates and clear denominators.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-! ### Basic identities for `addBasis` and dictators -/

/-- `addBasis i` is an involution: adding the basis vector `e_i` twice is the
identity (`xor (xor b c) c = b`). -/
theorem addBasis_involutive {s : ℕ} (i : Fin s) :
    Function.Involutive (addBasis i) := by
  intro f
  funext x
  simp only [addBasis]
  cases f x <;> cases (decide (x i = true)) <;> simp

/-- The dictator value at `addBasis i f` differs from the value at `f` by exactly
`a' i`: `Acode a' (addBasis i f) = xor (Acode a' f) (a' i)`. -/
theorem Acode_addBasis {s : ℕ} (a' : Fin s → Bool) (i : Fin s)
    (f : LongCodeInput s) :
    Acode a' (addBasis i f) = xor (Acode a' f) (a' i) := by
  simp only [Acode_apply, addBasis]
  cases h : a' i <;> simp

/-- **The parity of a dictator.**  For the dictator codeword `Acode a'`,
`xor (Acode a' f) (Acode a' (addBasis i f)) = a' i`. -/
theorem dictator_parity {s : ℕ} (a' : Fin s → Bool) (i : Fin s)
    (f : LongCodeInput s) :
    xor (Acode a' f) (Acode a' (addBasis i f)) = a' i := by
  rw [Acode_addBasis]
  cases Acode a' f <;> cases (a' i) <;> simp

/-! ### The per-coordinate "good" set and the failure set -/

/-- The inputs `f` on which `A` agrees with the dictator `Acode a'` at both `f`
and its shift `addBasis i f`.  On this set the parity `xor (A f) (A (addBasis i f))`
equals the dictator's parity `a' i`. -/
noncomputable def Good {s : ℕ} (A : LongCodeWord s) (a' : Fin s → Bool) (i : Fin s) :
    Finset (LongCodeInput s) := by
  classical
  exact Finset.univ.filter
    (fun f => A f = Acode a' f ∧ A (addBasis i f) = Acode a' (addBasis i f))

/-- The inputs `f` on which the parity check `parityCheck σ A i f` fails. -/
noncomputable def Fail {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s) (i : Fin s) :
    Finset (LongCodeInput s) := by
  classical
  exact Finset.univ.filter (fun f => parityCheck σ A i f = false)

/-- On `Good i`, when `σ i ≠ a' i`, the parity check fails: the good inputs land in
the failure set. -/
theorem Good_subset_Fail_of_dis {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s)
    (a' : Fin s → Bool) (i : Fin s) (hdis : σ i ≠ a' i) :
    Good A a' i ⊆ Fail σ A i := by
  classical
  intro f hf
  simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  obtain ⟨h1, h2⟩ := hf
  simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and, parityCheck,
    decide_eq_false_iff_not]
  -- `xor (A f) (A (f + e_i)) = xor (Acode a' f) (Acode a' (f + e_i)) = a' i`
  rw [h1, h2, dictator_parity]
  exact hdis

/-! ### Lower bound on `|Good i|` -/

/-- The set where `A` disagrees with the dictator at the shifted input
`addBasis i f` has the same cardinality as the disagreement set at `f`, via the
involution `addBasis i`. -/
theorem card_Bad2_eq {s : ℕ} (A : LongCodeWord s) (a' : Fin s → Bool) (i : Fin s) :
    (Finset.univ.filter (fun f : LongCodeInput s =>
        A (addBasis i f) ≠ Acode a' (addBasis i f))).card
      = (Finset.univ.filter (fun f : LongCodeInput s => A f ≠ Acode a' f)).card := by
  classical
  apply Finset.card_nbij' (addBasis i) (addBasis i)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    exact hf
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    rw [addBasis_involutive i f]
    exact hf
  · intro f _; exact addBasis_involutive i f
  · intro f _; exact addBasis_involutive i f

/-- `Good i` is large: `L ≤ |Good i| + 2D` where `L = card (LongCodeInput s)` and
`D = #{f | A f ≠ Acode a' f}` is the disagreement count. -/
theorem card_Good_ge {s : ℕ} (A : LongCodeWord s) (a' : Fin s → Bool) (i : Fin s) :
    Fintype.card (LongCodeInput s)
      ≤ (Good A a' i).card
        + 2 * (Finset.univ.filter (fun f : LongCodeInput s => A f ≠ Acode a' f)).card := by
  classical
  set D := (Finset.univ.filter (fun f : LongCodeInput s => A f ≠ Acode a' f)) with hD
  set Bad2 := (Finset.univ.filter (fun f : LongCodeInput s =>
      A (addBasis i f) ≠ Acode a' (addBasis i f))) with hBad2
  -- The complement of Good (within univ) is contained in D ∪ Bad2.
  have hcompl : (Finset.univ : Finset (LongCodeInput s)) \ Good A a' i ⊆ D ∪ Bad2 := by
    intro f hf
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Good, Finset.mem_filter,
      not_and_or] at hf
    simp only [hD, hBad2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hf with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcard_compl : (Finset.univ \ Good A a' i).card ≤ (D ∪ Bad2).card :=
    Finset.card_le_card hcompl
  have hunion : (D ∪ Bad2).card ≤ D.card + Bad2.card := Finset.card_union_le _ _
  have hBad2eq : Bad2.card = D.card := card_Bad2_eq A a' i
  have hsdiff : (Finset.univ \ Good A a' i).card
      = Fintype.card (LongCodeInput s) - (Good A a' i).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hle : (Good A a' i).card ≤ Fintype.card (LongCodeInput s) := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  -- L - |Good| ≤ |D ∪ Bad2| ≤ 2D
  rw [hsdiff] at hcard_compl
  omega

/-! ### Decomposing the failure-pair count as a sum over coordinates -/

/-- The number of failing `(i, f)` pairs equals the sum over coordinates `i` of the
per-coordinate failure counts `|Fail i|`. -/
theorem card_fail_pairs_eq_sum {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s) :
    (Finset.univ.filter
        (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card
      = ∑ i : Fin s, (Fail σ A i).card := by
  classical
  rw [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fail, Finset.card_filter]

/-! ### The main lemma -/

/-- **Prop 7.3 case b (parity branch lower bound).**  For every source word `σ`, word `A`
and dictator `Acode a'`, the parity branch rejects with probability at least
`(#{i | σ i ≠ a' i} / s) * (1 - 2 * wordDist A (Acode a'))`.  The bound is informative when
`A` is close to `Acode a'` and `σ` disagrees with `a'` on many coordinates. -/
theorem parityReject_ge_of_dictator {s : ℕ} (σ : Fin s → Bool) (A : LongCodeWord s)
    (a' : Fin s → Bool) :
    ((Finset.univ.filter (fun i : Fin s => σ i ≠ a' i)).card : ℝ) / (Fintype.card (Fin s) : ℝ)
      * (1 - 2 * wordDist A (Acode a')) ≤ parityReject σ A := by
  classical
  rcases Nat.eq_zero_or_pos s with hs | hs
  · -- Case `s = 0`: the left side is `0` and `parityReject σ A ≥ 0`.
    subst hs
    have hle := parityReject_nonneg σ A
    have : (Finset.univ.filter (fun i : Fin 0 => σ i ≠ a' i)).card = 0 := by
      simp
    rw [this]
    simpa using hle
  -- Case `s > 0`.
  set L := Fintype.card (LongCodeInput s) with hL
  set D := (Finset.univ.filter (fun f : LongCodeInput s => A f ≠ Acode a' f)).card with hDdef
  set Dis := Finset.univ.filter (fun i : Fin s => σ i ≠ a' i) with hDis
  have hLpos : 0 < L := Fintype.card_pos
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hcardFin : (Fintype.card (Fin s) : ℝ) = (s : ℝ) := by simp
  have hwordDist : wordDist A (Acode a') = (D : ℝ) / (L : ℝ) := by
    unfold wordDist
    rfl
  -- The number of failing pairs is at least `|Dis| * (L - 2D)`.
  -- Step 1: card of failing pairs = ∑ i |Fail i|.
  have hsum := card_fail_pairs_eq_sum σ A
  -- Step 2: ∑_i |Fail i| ≥ ∑_{i ∈ Dis} |Fail i| ≥ ∑_{i ∈ Dis} |Good i|.
  have hsub : Dis ⊆ (Finset.univ : Finset (Fin s)) := Finset.subset_univ _
  have hsum_ge_dis :
      (∑ i ∈ Dis, (Fail σ A i).card) ≤ ∑ i : Fin s, (Fail σ A i).card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _; exact Nat.zero_le _
  have hgood_le_fail : ∀ i ∈ Dis, (Good A a' i).card ≤ (Fail σ A i).card := by
    intro i hi
    simp only [hDis, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.card_le_card (Good_subset_Fail_of_dis σ A a' i hi)
  have hdis_good :
      (∑ i ∈ Dis, (Good A a' i).card) ≤ ∑ i ∈ Dis, (Fail σ A i).card :=
    Finset.sum_le_sum hgood_le_fail
  -- Step 3: in ℝ, ∑_{i ∈ Dis} |Good i| ≥ ∑_{i ∈ Dis} (L - 2D) = Dis.card * (L - 2D).
  have hgood_ge : ∀ i ∈ Dis, ((L : ℝ) - 2 * (D : ℝ)) ≤ ((Good A a' i).card : ℝ) := by
    intro i _
    have := card_Good_ge A a' i
    rw [← hL, ← hDdef] at this
    have hR : (L : ℝ) ≤ ((Good A a' i).card : ℝ) + 2 * (D : ℝ) := by
      exact_mod_cast this
    linarith
  have hdis_sum_ge :
      (Dis.card : ℝ) * ((L : ℝ) - 2 * (D : ℝ))
        ≤ ∑ i ∈ Dis, ((Good A a' i).card : ℝ) := by
    have hconst : (Dis.card : ℝ) * ((L : ℝ) - 2 * (D : ℝ))
        = ∑ _i ∈ Dis, ((L : ℝ) - 2 * (D : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum hgood_ge
  -- Chain everything: Dis.card * (L - 2D) ≤ (failing-pairs : ℝ).
  have hchain_nat :
      (∑ i ∈ Dis, (Good A a' i).card)
        ≤ (Finset.univ.filter
            (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card := by
    rw [hsum]
    exact le_trans hdis_good hsum_ge_dis
  have hchainR :
      (Dis.card : ℝ) * ((L : ℝ) - 2 * (D : ℝ))
        ≤ ((Finset.univ.filter
            (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card : ℝ) := by
    have h1 : (∑ i ∈ Dis, ((Good A a' i).card : ℝ))
        ≤ ((Finset.univ.filter
            (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hchain_nat
    linarith [hdis_sum_ge, h1]
  -- Clear denominators.
  unfold parityReject
  rw [hcardFin, hwordDist, hDis]
  set N := ((Finset.univ.filter
      (fun p : Fin s × LongCodeInput s => parityCheck σ A p.1 p.2 = false)).card : ℝ) with hN
  have hDisN : ((Finset.univ.filter (fun i : Fin s => σ i ≠ a' i)).card : ℝ) = (Dis.card : ℝ) := by
    rw [hDis]
  rw [hDisN]
  have hsL : (0 : ℝ) < (s : ℝ) * (L : ℝ) := by positivity
  rw [le_div_iff₀ hsL]
  have hkey : (Dis.card : ℝ) / (s : ℝ) * (1 - 2 * ((D : ℝ) / (L : ℝ))) * ((s : ℝ) * (L : ℝ))
      = (Dis.card : ℝ) * ((L : ℝ) - 2 * (D : ℝ)) := by
    rw [mul_comm (s : ℝ) (L : ℝ), ← mul_assoc]
    field_simp
  rw [hkey]
  exact hchainR

end LongCode
end
end PCP.Dinur
