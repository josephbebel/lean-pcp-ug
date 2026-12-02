import Slice.SymmetricGroup.Hypercontractivity

/-!
# Global second moment from pseudo-randomness

The fibres of the map recording the images of a fixed ordered `d`-tuple partition `S_n`.
Summing the conditional second-moment bounds of an `ε`-pseudo-random function over this partition
gives `E[F²] ≤ ε` (`avg_sq_le_of_isPseudoRandomPerm`), the second-moment bound used in the
finite-dimensional range of Theorem 2.9.
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open Finset
open scoped BigOperators

noncomputable section

/-- `avg_sq_le_of_isPseudoRandomPerm` with `n` written as `d + k`. -/
theorem avg_sq_le_of_isPseudoRandomPerm_add {d k : ℕ} {ε : ℝ}
    (F : Equiv.Perm (Fin (d + k)) → ℝ)
    (hpr : IsPseudoRandomPerm d ε F) :
    (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) ≤ ε := by
  classical
  let S0 : OrderedTuple d (d + k) :=
    ⟨Fin.castAdd k, Fin.castAdd_injective d k⟩
  let f : Equiv.Perm (Fin (d + k)) → OrderedTuple d (d + k) := fun π =>
    ⟨fun i => π (Fin.castAdd k i), π.injective.comp (Fin.castAdd_injective d k)⟩
  let U (T : OrderedTuple d (d + k)) : Finset (Equiv.Perm (Fin (d + k))) :=
    univ.filter fun π => ∀ i, π (Fin.castAdd k i) = T.1 i
  have hfilter (T : OrderedTuple d (d + k)) :
      univ.filter (fun π : Equiv.Perm (Fin (d + k)) => f π = T) = U T := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U]
    constructor
    · intro h
      have hv := congrArg Subtype.val h
      exact fun i => congrFun hv i
    · intro h
      apply Subtype.ext
      funext i
      exact h i
  have hpartition_sum :
      (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 2) =
        ∑ T : OrderedTuple d (d + k), ∑ π ∈ U T, F π ^ 2 := by
    have h := Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin (d + k)))) f
      (fun π => F π ^ 2)
    simpa [hfilter] using h.symm
  have hpartition_card :
      ∑ T : OrderedTuple d (d + k), (U T).card =
        Fintype.card (Equiv.Perm (Fin (d + k))) := by
    have h := Finset.sum_fiberwise (univ : Finset (Equiv.Perm (Fin (d + k)))) f
      (fun _ : Equiv.Perm (Fin (d + k)) => (1 : ℕ))
    simpa [hfilter] using h
  have hU_nonempty (T : OrderedTuple d (d + k)) : (U T).Nonempty := by
    obtain ⟨π, hπ⟩ := exists_perm_apply_orderedTuple S0 T
    refine ⟨π, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i
    simpa [S0] using hπ i
  have hsum_bound (T : OrderedTuple d (d + k)) :
      (∑ π ∈ U T, F π ^ 2) ≤ ε * (U T).card := by
    have hcond :
        (∑ π ∈ U T, F π ^ 2) / ((U T).card : ℝ) ≤ ε := by
      have h := hpr S0 T
      simpa [permCondSq, U] using h
    have hcardpos : (0 : ℝ) < (U T).card := by
      exact_mod_cast Finset.card_pos.mpr (hU_nonempty T)
    exact (div_le_iff₀ hcardpos).mp hcond
  have hsum_bound_all :
      ∑ T : OrderedTuple d (d + k), ∑ π ∈ U T, F π ^ 2 ≤
        ∑ T : OrderedTuple d (d + k), ε * (U T).card :=
    Finset.sum_le_sum (fun T _ => hsum_bound T)
  have hsum_bound_real :
      (∑ π : Equiv.Perm (Fin (d + k)), F π ^ 2) ≤
        ε * (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) := by
    rw [hpartition_sum]
    calc
      (∑ T : OrderedTuple d (d + k), ∑ π ∈ U T, F π ^ 2) ≤
          ∑ T : OrderedTuple d (d + k), ε * (U T).card := hsum_bound_all
      _ = ε * ∑ T : OrderedTuple d (d + k), (U T).card := by
        rw [← Finset.mul_sum]
        simp only [Nat.cast_sum]
      _ = ε * (Fintype.card (Equiv.Perm (Fin (d + k))) : ℝ) := by
        congr 1
        exact_mod_cast hpartition_card
  have hcardpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (d + k))) := by
    positivity
  exact (div_le_iff₀ hcardpos).2 hsum_bound_real

/-- If `d ≤ n` and `F` is `ε`-pseudo-random at level `d`, then `E[F²] ≤ ε` over `S_n`. -/
theorem avg_sq_le_of_isPseudoRandomPerm {n d : ℕ} {ε : ℝ}
    (hdn : d ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (hpr : IsPseudoRandomPerm d ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
  exact avg_sq_le_of_isPseudoRandomPerm_add F hpr

end
end Slice.SymmetricGroup
