import Slice.SymmetricGroup.Hypercontractivity
import Slice.SymmetricGroup.FiniteDimensionalEndpoint

/-!
# Dimension of the permutation degree space

An upper bound `dim V_d(S_n) ≤ (d + 1) n^{2d}` for the space `permDegreeLE n d` of functions on
`S_n` of degree at most `d` (`TR19-141` Definition 2.7), and for its `L²` copy
`lpSubmodule (permDegreeLE n d)`.  The bound counts the spanning family of permutation monomials
`permMonomial S T` with `|S| = |T| ≤ d`; it does not use linear independence.  The bound supplies
the dimension `D` in the finite-group estimate `E F^4 ≤ D (E F^2)^2` of
`Slice.SymmetricGroup.FiniteDimensionalEndpoint`; the two are combined in
`Slice.SymmetricGroup.PermutationFiniteRange`.
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open Finset
open scoped BigOperators

noncomputable section

/-- Index set of the spanning family of `permDegreeLE n d`: a degree `k ≤ d` together with a pair
`(S, T)` of ordered `k`-tuples of distinct elements of `Fin n`. -/
def permDegreeGeneratorIndex (n d : ℕ) : Type :=
  Σ k : Fin (d + 1), OrderedTuple k.val n × OrderedTuple k.val n

instance permDegreeGeneratorIndexFintype (n d : ℕ) :
    Fintype (permDegreeGeneratorIndex n d) := by
  dsimp [permDegreeGeneratorIndex]
  infer_instance

/-- The permutation monomial `1_{π(S) = T}` indexed by `x = ⟨k, (S, T)⟩`. -/
def permDegreeGenerator {n d : ℕ} (x : permDegreeGeneratorIndex n d) :
    Equiv.Perm (Fin n) → ℝ :=
  permMonomial x.2.1 x.2.2

/-- The finite set of all permutation monomials of degree at most `d` on `S_n`. -/
noncomputable def permDegreeGeneratorFinset (n d : ℕ) :
    Finset (Equiv.Perm (Fin n) → ℝ) :=
  by
    classical
    exact (Finset.univ : Finset (permDegreeGeneratorIndex n d)).image permDegreeGenerator

theorem card_orderedTuple_le_pow (k n : ℕ) :
    Fintype.card (OrderedTuple k n) ≤ n ^ k := by
  apply (Fintype.card_le_of_injective (fun S : OrderedTuple k n => S.1) ?_).trans_eq
  · simp
  · intro S T h
    exact Subtype.ext h

theorem card_permDegreeGeneratorIndex (n d : ℕ) :
    Fintype.card (permDegreeGeneratorIndex n d) =
      ∑ k : Fin (d + 1), (Fintype.card (OrderedTuple k.val n)) ^ 2 := by
  simp [permDegreeGeneratorIndex, Fintype.card_sigma, Fintype.card_prod, pow_two]

theorem finrank_permDegreeLE_le_generatorCard (n d : ℕ) :
    Module.finrank ℝ (permDegreeLE n d) ≤
      (permDegreeGeneratorFinset n d).card := by
  classical
  let s := permDegreeGeneratorFinset n d
  have hle : permDegreeLE n d ≤
      Submodule.span ℝ (s : Set (Equiv.Perm (Fin n) → ℝ)) := by
    rw [permDegreeLE]
    refine Submodule.span_le.2 ?_
    intro F hF
    obtain ⟨k, hk, S, T, rfl⟩ := hF
    let i : permDegreeGeneratorIndex n d :=
      ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨S, T⟩⟩
    apply Submodule.subset_span
    apply Finset.mem_coe.mpr
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ _, rfl⟩
  calc
    Module.finrank ℝ (permDegreeLE n d) ≤
        Module.finrank ℝ (Submodule.span ℝ (s : Set (Equiv.Perm (Fin n) → ℝ))) :=
      Submodule.finrank_mono hle
    _ ≤ s.card := by
      simpa [s] using
        (finrank_span_le_card (s : Set (Equiv.Perm (Fin n) → ℝ)))
    _ = (permDegreeGeneratorFinset n d).card := by rfl

theorem card_permDegreeGeneratorFinset_le (n d : ℕ) :
    (permDegreeGeneratorFinset n d).card ≤
      Fintype.card (permDegreeGeneratorIndex n d) := by
  classical
  exact Finset.card_image_le

theorem finrank_permDegreeLE_le_sum_orderedTuple_sq (n d : ℕ) :
    Module.finrank ℝ (permDegreeLE n d) ≤
      ∑ k : Fin (d + 1), (Fintype.card (OrderedTuple k.val n)) ^ 2 := by
  classical
  calc
    Module.finrank ℝ (permDegreeLE n d) ≤
        (permDegreeGeneratorFinset n d).card :=
      finrank_permDegreeLE_le_generatorCard n d
    _ ≤ Fintype.card (permDegreeGeneratorIndex n d) :=
      card_permDegreeGeneratorFinset_le n d
    _ = ∑ k : Fin (d + 1), (Fintype.card (OrderedTuple k.val n)) ^ 2 :=
      card_permDegreeGeneratorIndex n d

/-- For `n > 0`, the space of functions on `S_n` of degree at most `d` has dimension at most
`(d + 1) n^{2d}`. -/
theorem finrank_permDegreeLE_le_mul_pow (n d : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (permDegreeLE n d) ≤ (d + 1) * n ^ (2 * d) := by
  classical
  calc
    Module.finrank ℝ (permDegreeLE n d) ≤
        ∑ k : Fin (d + 1), (Fintype.card (OrderedTuple k.val n)) ^ 2 :=
      finrank_permDegreeLE_le_sum_orderedTuple_sq n d
    _ ≤ ∑ k : Fin (d + 1), (n ^ k.val) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.pow_le_pow_left (card_orderedTuple_le_pow k.val n) 2
    _ = ∑ k : Fin (d + 1), n ^ (2 * k.val) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← pow_mul]
      congr 1
      omega
    _ ≤ ∑ _k : Fin (d + 1), n ^ (2 * d) := by
      apply Finset.sum_le_sum
      intro k hk
      apply Nat.pow_le_pow_right hn
      omega
    _ = (d + 1) * n ^ (2 * d) := by simp

/-- The bound `finrank_permDegreeLE_le_mul_pow` for the `L²` copy of `permDegreeLE n d` in
`EuclideanSpace`. -/
theorem finrank_lpSubmodule_permDegreeLE_le_mul_pow (n d : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))) ≤
      (d + 1) * n ^ (2 * d) := by
  let e := WithLp.linearEquiv 2 ℝ (Equiv.Perm (Fin n) → ℝ)
  have hmap :
      Submodule.map e.toLinearMap (lpSubmodule (permDegreeLE n d)) = permDegreeLE n d := by
    rw [show lpSubmodule (permDegreeLE n d) =
        (permDegreeLE n d).comap e.toLinearMap from rfl]
    rw [Submodule.map_comap_eq]
    rw [e.range]
    simp
  calc
    Module.finrank ℝ (↥(lpSubmodule (permDegreeLE n d))) =
        Module.finrank ℝ (↥(Submodule.map e.toLinearMap
          (lpSubmodule (permDegreeLE n d)))) :=
      (e.finrank_map_eq (lpSubmodule (permDegreeLE n d))).symm
    _ = Module.finrank ℝ (permDegreeLE n d) := by rw [hmap]
    _ ≤ (d + 1) * n ^ (2 * d) := finrank_permDegreeLE_le_mul_pow n d hn

end
end Slice.SymmetricGroup
