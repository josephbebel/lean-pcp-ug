import Slice.SymmetricGroup.Hypercontractivity
import Slice.SymmetricGroup.FiniteDimensionalEndpoint
import Slice.SymmetricGroup.PermutationDimension
import Slice.SymmetricGroup.PermutationGlobalAverage

/-!
# Theorem 2.9 in the range `n ≤ 2^(19 d)`

The space `permDegreeLE n d` of functions of degree at most `d` on `S_n` is invariant under
translation, and its dimension is at most `(d + 1) n^(2d)`, so the elementary bound on the
fourth moment of a function in a translation-invariant subspace of a finite group gives
Theorem 2.9 of Braverman–Khot–Minzer, *On Rich 2-to-1 Games*, whenever `n ≤ 2^(19 d)`
(`hypercontractivity_symmetricGroup_finite_dimensional`).
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open Finset
open scoped BigOperators

noncomputable section

/-- Theorem 2.9 for `0 < d ≤ n ≤ 2^(19 d)`: an `ε`-pseudo-random function `F` of degree at most `d`
on `S_n` satisfies `E[F⁴] ≤ 2^(40 d²) ε²`. -/
theorem hypercontractivity_symmetricGroup_finite_dimensional {n d : ℕ} {ε : ℝ}
    (hdn : d ≤ n) (hdpos : 0 < d) (hnpos : 0 < n) (hsize : n ≤ 2 ^ (19 * d))
    (F : Equiv.Perm (Fin n) → ℝ)
    (hdeg : F ∈ permDegreeLE n d) (hpr : IsPseudoRandomPerm d ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      2 ^ (40 * d ^ 2) * ε ^ 2 := by
  have hW : ∀ a : Equiv.Perm (Fin n), ∀ f : Equiv.Perm (Fin n) → ℝ,
      f ∈ permDegreeLE n d → (fun x => f (a * x)) ∈ permDegreeLE n d := by
    intro a f hf
    simpa [mul_one] using permDegreeLE_comp hf a 1
  have hfour := fourth_mean_le_of_groupInvariantSubmodule
    (W := permDegreeLE n d) hW hdeg
  have havg2 := avg_sq_le_of_isPseudoRandomPerm hdn F hpr
  have havg2_nonneg :
      0 ≤ (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    positivity
  have hεnonneg : 0 ≤ ε := havg2_nonneg.trans havg2
  have hsq :
      ((∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq₀ havg2_nonneg hεnonneg).2 havg2
  have hdimNat :
      Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))))) ≤
        (d + 1) * n ^ (2 * d) := by
    simpa using finrank_lpSubmodule_permDegreeLE_le_mul_pow n d hnpos
  have hdpow : d + 1 ≤ 2 ^ d := by
    have hdpow_aux : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
          rw [pow_succ]
          calc
            Nat.succ m + 1 ≤ 2 * (m + 1) := by omega
            _ ≤ 2 * (2 ^ m) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ m * 2 := by omega
    exact hdpow_aux d
  have hnpow : n ^ (2 * d) ≤ 2 ^ (38 * d ^ 2) := by
    calc
      n ^ (2 * d) ≤ (2 ^ (19 * d)) ^ (2 * d) :=
        Nat.pow_le_pow_left hsize _
      _ = 2 ^ (38 * d ^ 2) := by
        rw [← pow_mul]
        congr 1
        ring
  have hexp : d + 38 * d ^ 2 ≤ 40 * d ^ 2 := by
    have hdd : d ≤ d * d := Nat.le_mul_of_pos_left d hdpos
    nlinarith [hdd]
  have hdimPow :
      (d + 1) * n ^ (2 * d) ≤ 2 ^ (40 * d ^ 2) := by
    calc
      (d + 1) * n ^ (2 * d) ≤ (2 ^ d) * 2 ^ (38 * d ^ 2) :=
        Nat.mul_le_mul hdpow hnpow
      _ = 2 ^ (d + 38 * d ^ 2) := by rw [← pow_add]
      _ ≤ 2 ^ (40 * d ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hdimPowReal :
      (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))))) : ℝ) ≤
        (2 : ℝ) ^ (40 * d ^ 2) := by
    have hdimNat' :
        Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))))) ≤
          2 ^ (40 * d ^ 2) := hdimNat.trans hdimPow
    exact_mod_cast hdimNat'
  calc
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
        (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))))) : ℝ) *
          ((∑ π : Equiv.Perm (Fin n), F π ^ 2) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ^ 2 := hfour
    _ ≤ (Fintype.card (Fin (Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))))) : ℝ) *
          ε ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (2 : ℝ) ^ (40 * d ^ 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hdimPowReal (sq_nonneg ε)

end
end Slice.SymmetricGroup
