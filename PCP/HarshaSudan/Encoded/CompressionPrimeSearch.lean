import Mathlib.NumberTheory.Bertrand
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

namespace PCP.HarshaSudan

/-- The least prime `q > max 1 n`, found by a search over `[0, 2·max 1 n]`. By Bertrand's postulate
the search succeeds, so the default value `2` is never returned (`compressionPrimeSearch_spec`). -/
def compressionPrimeSearch (n : ℕ) : ℕ :=
  ((List.range (2 * max 1 n + 1)).find?
    (fun q => decide (max 1 n < q ∧ q.Prime))).getD 2

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionPrimeSearch_computableInPolyTime :
    ComputableInPolyTime compressionPrimeSearch
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  let enc := Turing.MultiTapeTM.encUnary
  have hb := unary_max' (const 1) (id' (encIn := enc))
  have hr := unary_range' (unary_add' (unary_mul' (const 2) hb) (const 1))
  have hi := snd enc enc
  have ht := bool_and' (unary_lt' (hb.comp (fst enc enc)) hi) (unary_decide_prime.comp hi)
  have hf := findWithInput (test := fun (n q : ℕ) =>
    decide (max 1 n < q) && decide (Nat.Prime q)) hr ht
  have h := optionElimWithInput (body := fun _ q => q) hf (const 2) hi
  have heq (n : ℕ) : ((List.range (2 * max 1 n + 1)).find?
      (fun q => decide (max 1 n < q) && decide q.Prime)).elim 2 id = compressionPrimeSearch n := by
    unfold compressionPrimeSearch
    have hp : (fun q => decide (max 1 n < q) && decide (Nat.Prime q)) =
        (fun q => decide (max 1 n < q ∧ Nat.Prime q)) := by
      funext q
      by_cases h : max 1 n < q <;> simp [h]
    rw [hp]
    cases (List.range (2 * max 1 n + 1)).find? _ <;> rfl
  rw [← funext heq]
  exact h

theorem compressionPrimeSearch_spec (n : ℕ) :
    (compressionPrimeSearch n).Prime ∧ max 1 n < compressionPrimeSearch n ∧
      compressionPrimeSearch n ≤ 2 * max 1 n ∧
      ∀ k < compressionPrimeSearch n, ¬ (max 1 n < k ∧ k.Prime) := by
  obtain ⟨q, hqp, hnq, hq⟩ := Nat.exists_prime_lt_and_le_two_mul (max 1 n) (by omega)
  have hex : ∃ q, max 1 n < q ∧ q.Prime := ⟨q, hnq, hqp⟩
  let c := Nat.find hex
  have hc := Nat.find_spec hex
  have hcle : c ≤ q := Nat.find_min' hex ⟨hnq, hqp⟩
  have hmin : ∀ k < c, ¬ (max 1 n < k ∧ k.Prime) :=
    fun k hk => Nat.find_min hex hk
  have hfind : (List.range (2 * max 1 n + 1)).find?
      (fun q => decide (max 1 n < q ∧ q.Prime)) = some c := by
    rw [List.find?_range_eq_some]
    simp only [decide_eq_true_eq, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨hc, by omega, hmin⟩
  have hvalue : compressionPrimeSearch n = c := by
    unfold compressionPrimeSearch
    rw [hfind]
    rfl
  rw [hvalue]
  exact ⟨hc.2, hc.1, by omega, hmin⟩

/-- The least prime greater than `max 1 |z|`, in unary. -/
def compressionPrimeProgram (z : List Bool) : List Bool :=
  List.replicate (compressionPrimeSearch z.length) true

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem compressionPrimeProgram_computableInPolyTime :
    ComputableInPolyTime compressionPrimeProgram encBits encBits :=
  (bitsReplicate true).comp (compressionPrimeSearch_computableInPolyTime.comp length_bits)

end PCP.HarshaSudan
