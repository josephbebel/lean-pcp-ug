import Slice.SymmetricGroup.DegreeTwo.Endpoint
import Slice.SymmetricGroup.DegreeSix
import Slice.SymmetricGroup.ThreeToFive

/-!
# Fourth moments on two-to-one maps

The permutation lift preserves uniform moments and pseudo-randomness, and doubles the
degree. This gives Braverman–Khot–Minzer Theorem 2.13 in degrees zero through three
and in the dimension range covered by the permutation dimension bound.
-/

namespace Slice.SymmetricGroup

open UniqueGames.RichGames
open scoped BigOperators

/-- The fourth-moment estimate of Theorem 2.13 on two-to-one maps. The
dimension condition ensures that the full pair tests in pseudo-randomness
are defined. -/
def TwoToOneFourthMomentBound (n d : ℕ) : Prop :=
  2 * d ≤ n → ∀ {ε : ℝ} (f : TwoToOne (Fin (2 * n)) (Fin n) → ℝ),
    f ∈ twoToOneDegreeLE n d → IsPseudoRandomTwoToOne d ε f →
      Probability.avg (fun π => f π ^ 4) ≤ 2 ^ (160 * d ^ 2) * ε ^ 2

/-- The fourth-moment bound of Theorem 2.13 for degree at most three, or when
`2n ≤ 2^(38d)`. The condition `2d ≤ n` makes the pseudo-randomness tests nonvacuous. -/
theorem hypercontractivity_twoToOne_of_degree_le_three_or_dimension {n d : ℕ} {ε : ℝ}
    (hdn : 2 * d ≤ n) (hsize : d ≤ 3 ∨ 2 * n ≤ 2 ^ (38 * d))
    (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ)
    (hdeg : F ∈ twoToOneDegreeLE n d) (hpr : IsPseudoRandomTwoToOne d ε F) :
    (∑ π, F π ^ 4) / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤
      2 ^ (160 * d ^ 2) * ε ^ 2 := by
  let G : Equiv.Perm (Fin (2 * n)) → ℝ := fun τ => F (liftMap n τ)
  have hGdeg : G ∈ permDegreeLE (2 * n) (2 * d) := liftFun_mem_permDegreeLE hdeg
  have hGpr : IsPseudoRandomPerm (2 * d) ε G := isPseudoRandomPerm_liftFun hdn F hpr
  have hfour : (∑ τ, G τ ^ 4) / (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) ≤
        2 ^ (40 * (2 * d) ^ 2) * ε ^ 2 := by
    rcases hsize with hd | hn
    · interval_cases d
      · exact hypercontractivity_symmetricGroup_degree_zero G hGdeg hGpr
      · exact DegreeTwo.hypercontractivity_symmetricGroup_degree_two (by omega) G hGdeg hGpr
      · exact hypercontractivity_symmetricGroup_three_to_five (by omega) (by omega)
          (by omega) G hGdeg hGpr
      · exact hypercontractivity_symmetricGroup_degree_six (by omega) G hGdeg hGpr
    · by_cases hd : d = 0
      · subst d
        exact hypercontractivity_symmetricGroup_degree_zero G hGdeg hGpr
      · apply hypercontractivity_symmetricGroup_finite_dimensional
          (by omega) (by omega) (by omega) _ G hGdeg hGpr
        simpa only [show 19 * (2 * d) = 38 * d by omega] using hn
  rw [show 40 * (2 * d) ^ 2 = 160 * d ^ 2 by ring] at hfour
  exact (avg_liftMap (n := n) (fun π => F π ^ 4)).symm.le.trans hfour

/-- The fourth-moment estimate in degrees at most two or in the finite dimension range. -/
theorem hypercontractivity_twoToOne_of_small_degree_or_dimension {n d : ℕ} {ε : ℝ}
    (hdn : 2 * d ≤ n) (hsize : d ≤ 2 ∨ 2 * n ≤ 2 ^ (38 * d))
    (F : TwoToOne (Fin (2 * n)) (Fin n) → ℝ)
    (hdeg : F ∈ twoToOneDegreeLE n d) (hpr : IsPseudoRandomTwoToOne d ε F) :
    (∑ π, F π ^ 4) / (Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) : ℝ) ≤
      2 ^ (160 * d ^ 2) * ε ^ 2 :=
  hypercontractivity_twoToOne_of_degree_le_three_or_dimension hdn
    (hsize.imp (fun hd => hd.trans (by decide)) id) F hdeg hpr

/-- The two-to-one fourth-moment bound in degrees at most three or in the finite dimension range. -/
theorem twoToOneFourthMomentBound_of_degree_le_three_or_dimension {n d : ℕ}
    (hsize : d ≤ 3 ∨ 2 * n ≤ 2 ^ (38 * d)) : TwoToOneFourthMomentBound n d := by
  intro hdn ε f
  exact hypercontractivity_twoToOne_of_degree_le_three_or_dimension hdn hsize f

/-- The verified moment bound in the finite range of the permutation comparison. -/
theorem twoToOneFourthMomentBound_of_small_degree_or_dimension {n d : ℕ}
    (hsize : d ≤ 2 ∨ 2 * n ≤ 2 ^ (38 * d)) : TwoToOneFourthMomentBound n d := by
  intro hdn ε f
  exact hypercontractivity_twoToOne_of_small_degree_or_dimension hdn hsize f

end Slice.SymmetricGroup
