import Slice.SymmetricGroup.PBiased.MomentCore

/-!
# Support and multiplicities in fourth-moment configurations

The support of a configuration without singleton coordinates has at most
`2d` entries. Counting the entries of multiplicity three and four gives
the exact correction to twice the support size.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

theorem sum_pairConfigMult_support {d n : ℕ} (c : PairConfig d n) :
    ∑ q ∈ pairConfigSupport c, pairConfigMult c q = 4 * d := by
  rw [pairConfigSupport_eq_image]
  simpa only [pairConfigMult, card_univ, Fintype.card_prod, Fintype.card_fin] using
    (card_eq_sum_card_image (pairConfigCoord c) (univ : Finset (Fin 4 × Fin d))).symm

/-- Every support coordinate uses at least two of the `4d` slots. -/
theorem card_pairConfigSupport_le_two_mul_of_noSingleton {d n : ℕ} {c : PairConfig d n}
    (hc : c ∈ pairConfigNoSingleton d n) : #(pairConfigSupport c) ≤ 2 * d := by
  have h := calc
    2 * #(pairConfigSupport c) = ∑ _ ∈ pairConfigSupport c, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ pairConfigSupport c, pairConfigMult c q := by
      refine sum_le_sum fun q hq => ?_
      have h0 := (mem_pairConfigSupport c q).mp hq
      have h1 := (mem_pairConfigNoSingleton.mp hc) q
      omega
    _ = 4 * d := sum_pairConfigMult_support c
  omega

/-- The number of slots beyond two per support coordinate is the number of
triple coordinates plus twice the number of quadruple coordinates. -/
theorem pairConfig_support_multiplicity_identity {d n : ℕ} {c : PairConfig d n}
    (hc : c ∈ pairConfigNoSingleton d n) :
    4 * d = 2 * #(pairConfigSupport c) +
      #((pairConfigSupport c).filter (fun q => pairConfigMult c q = 3)) +
      2 * #((pairConfigSupport c).filter (fun q => pairConfigMult c q = 4)) := by
  rw [← sum_pairConfigMult_support c]
  calc
    _ = ∑ q ∈ pairConfigSupport c,
        (2 + (if pairConfigMult c q = 3 then 1 else 0) +
          2 * (if pairConfigMult c q = 4 then 1 else 0)) := by
      refine sum_congr rfl fun q hq => ?_
      have h0 := (mem_pairConfigSupport c q).mp hq
      have h1 := (mem_pairConfigNoSingleton.mp hc) q
      have h4 := pairConfigMult_le_four c q
      split <;> split <;> omega
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum]; simp [Nat.mul_comm]

end Slice.SymmetricGroup
