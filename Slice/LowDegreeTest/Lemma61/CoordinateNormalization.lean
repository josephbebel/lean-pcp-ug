import Slice.LowDegreeTest.Lemma61.GraphExtraction
import Slice.LowDegreeTest.Lemma61.StarErrorAggregation
import Slice.LowDegreeTest.GridTester

/-!
# TR26-152 Lemma 6.1: normalization of a selected edge family

The coordinate permutations behind the paper's "without loss of generality" in the proof of
Lemma 6.1. A matching of `t` disjoint edges is sent to the pairs `(2i, 2i+1)` (0-indexed) used by
Claim 6.4 and `lemma61_matching_globalPolynomial_errorDensity_le`. A star with `t` leaves is
indexed by `Fin t` and sent to center `0` and leaves `1, …, t`, the position used by
`lemma61_star_globalPolynomial_errorDensity_le`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- A disjoint matching can be relabeled to the canonical pairs
`(2i, 2i+1)` used in Lemma 6.1. -/
theorem lemma61_exists_matchingCoordinateNormalization
    {n t : ℕ} (htn : t ≤ n)
    (a b : Fin t → Fin (2 * n))
    (hedge : ∀ i, a i ≠ b i)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (2 * n))) ({a j, b j})) :
    ∃ σ : Equiv.Perm (Fin (2 * n)),
      (∀ i, σ (a i) = claim64_pairCoordinate htn i 0) ∧
      ∀ i, σ (b i) = claim64_pairCoordinate htn i 1 := by
  let target : Fin t ⊕ Fin t → Fin (2 * n)
    | Sum.inl i => claim64_pairCoordinate htn i 0
    | Sum.inr i => claim64_pairCoordinate htn i 1
  have htarget : Function.Injective target := by
    intro u v huv
    cases u with
    | inl i =>
        cases v with
        | inl j =>
            have h := claim64_pairCoordinate_injective htn huv
            exact congrArg Sum.inl h.1
        | inr j =>
            have h := claim64_pairCoordinate_injective htn huv
            have hne : (0 : Fin 2) ≠ 1 := by decide
            exact (hne h.2).elim
    | inr i =>
        cases v with
        | inl j =>
            have h := claim64_pairCoordinate_injective htn huv
            have hne : (1 : Fin 2) ≠ 0 := by decide
            exact (hne h.2).elim
        | inr j =>
            have h := claim64_pairCoordinate_injective htn huv
            exact congrArg Sum.inr h.1
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (assMatchingEndpoint a b) target
    (assMatchingEndpoint_injective a b hedge hdisjoint) htarget
  refine ⟨σ, ?_, ?_⟩
  · intro i
    simpa [assMatchingEndpoint, target] using hσ (Sum.inl i)
  · intro i
    simpa [assMatchingEndpoint, target] using hσ (Sum.inr i)

/-- A star with `t` leaves can be indexed and relabeled to the canonical
center `0` and leaves `1, …, t` used in Lemma 6.1. -/
theorem lemma61_exists_starCoordinateNormalization
    {n t : ℕ} (htpos : 1 ≤ t) (htn : t ≤ n)
    (center : Fin (2 * n)) (leaves : Finset (Fin (2 * n)))
    (hcenter : center ∉ leaves) (hcard : leaves.card = t) :
    ∃ e : Fin t ≃ {leaf // leaf ∈ leaves},
      ∃ σ : Equiv.Perm (Fin (2 * n)),
        σ center = claim61_starCoordinate htn ⟨0, htpos⟩ 0 ∧
        ∀ i, σ (e i).1 = claim61_starCoordinate htn i 1 := by
  let e : Fin t ≃ {leaf // leaf ∈ leaves} :=
    (Finset.equivFinOfCardEq hcard).symm
  let first : Fin t := ⟨0, htpos⟩
  let source : Unit ⊕ Fin t → Fin (2 * n)
    | Sum.inl _ => center
    | Sum.inr i => (e i).1
  let target : Unit ⊕ Fin t → Fin (2 * n)
    | Sum.inl _ => claim61_starCoordinate htn first 0
    | Sum.inr i => claim61_starCoordinate htn i 1
  have hsource : Function.Injective source := by
    intro u v huv
    cases u with
    | inl u =>
        cases v with
        | inl v => congr
        | inr j =>
            exfalso
            apply hcenter
            rw [show center = (e j).1 by simpa [source] using huv]
            exact (e j).2
    | inr i =>
        cases v with
        | inl v =>
            exfalso
            apply hcenter
            rw [show center = (e i).1 by simpa [source] using huv.symm]
            exact (e i).2
        | inr j =>
            congr
            apply e.injective
            apply Subtype.ext
            simpa [source] using huv
  have htarget : Function.Injective target := by
    intro u v huv
    cases u with
    | inl u =>
        cases v with
        | inl v => congr
        | inr j =>
            exfalso
            have hv := congrArg Fin.val huv
            simp [target, claim61_starCoordinate] at hv
    | inr i =>
        cases v with
        | inl v =>
            exfalso
            have hv := congrArg Fin.val huv
            simp [target, claim61_starCoordinate] at hv
        | inr j =>
            congr
            apply Fin.ext
            have hv := congrArg Fin.val huv
            simp [target, claim61_starCoordinate] at hv
            omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    source target hsource htarget
  refine ⟨e, σ, ?_, ?_⟩
  · simpa [source, target, first] using hσ (Sum.inl ())
  · intro i
    simpa [source, target] using hσ (Sum.inr i)

end

end Slice.LowDegreeTest
