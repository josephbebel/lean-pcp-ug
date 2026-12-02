import Slice.LowDegreeTest.Lemma61.LocalErrorConversion
import Slice.LowDegreeTest.Lemma62.Claim66Matching

/-!
# TR26-152 Lemma 6.1: the matching case

For a matching in canonical position with a close degree-`d` local polynomial on each edge,
Claim 6.6 (`claim66_matching_globalPolynomial_of_claim65`) gives one global polynomial that
agrees with the lift of every local polynomial on its set `S_i`. The overlap-aware count
`claim61_matching_globalError_density_le` then bounds its error density.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Matching case of the corrected TR26-152 Lemma 6.1. Let `n₀ ≥ 4(d+2)`,
`d+2 ≤ t ≤ n₀/4` and `0 ≤ δ ≤ 2^(-(2d+6))`. If for each canonical matching edge
`(2i, 2i+1)`, `i < t`, the degree-`d` local polynomial `p i` has at most a `δ` fraction of
mismatches with the edge restriction of `f`, then some degree-`d` global polynomial has error
density at most `1/2^(t-1) + δ·t·n₀/(2n₀-1)` against `f` (`ERRATA.md`, E221). -/
theorem lemma61_matching_globalPolynomial_errorDensity_le
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 4 * (d + 2) ≤ n)
    (hdt : d + 2 ≤ t) (htn : t ≤ n / 4)
    (delta : ℝ) (hdelta_nonneg : 0 ≤ delta)
    (hdelta : delta ≤ (1 / 2 : ℝ) ^ (2 * d + 6))
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (p : Fin t → GroupPolynomial (EdgeVariable n₁ n) G)
    (hp : ∀ i, (p i).HasDegreeAtMost d)
    (hbad : ∀ i,
      (lemma61EdgeMismatchCount (by omega : 1 ≤ n) f
          (claim64_pairCoordinate (by omega : t ≤ n) i 0)
          (claim64_pairCoordinate (by omega : t ≤ n) i 1)
          (by simp [claim64_pairCoordinate]) (p i) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1)
                (claim64_pairCoordinate (by omega : t ≤ n) i 0)
                (claim64_pairCoordinate (by omega : t ≤ n) i 1))) : ℝ) ≤
        delta) :
    ∃ globalPoly : GroupPolynomial (Fin (n₁ + 2 * n)) G,
      globalPoly.HasDegreeAtMost d ∧
      let F : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
        GroupPolynomial.eval globalPoly (fun x k => x k)
          (flattenBooleanCube z.1
            (fun k => sourceCoordinate z (Sum.inr k)))
      ((globalErrorSet (fun x S => f (x, S)) F).card : ℝ) /
          (Fintype.card
            (BooleanCube n₁ × Slice (2 * n) n) : ℝ) ≤
        1 / (2 : ℝ) ^ (t - 1) +
          delta * (t : ℝ) * ((n : ℝ) / (2 * n - 1)) := by
  classical
  have hnpos : 1 ≤ n := by omega
  have hn₂ : 2 ≤ n := by omega
  have htn' : t ≤ n := by omega
  have htpos : 1 ≤ t := by omega
  let a : Fin t → Fin (2 * n) := fun i =>
    claim64_pairCoordinate htn' i 0
  let b : Fin t → Fin (2 * n) := fun i =>
    claim64_pairCoordinate htn' i 1
  have horder : ∀ i, a i < b i := by
    intro i
    simp [a, b, claim64_pairCoordinate]
  have hedge : ∀ i, a i ≠ b i := fun i => ne_of_lt (horder i)
  have hdisjoint : ∀ i j, i ≠ j →
      Disjoint ({a i, b i} : Finset (Fin (2 * n))) ({a j, b j}) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj
    all_goals
      subst x
      apply hij
      exact (claim64_pairCoordinate_injective htn' hxj).1
  have haEarly : ∀ i, (a i).val < 2 * n - 2 * d := by
    intro i
    have hi := i.isLt
    simp [a, claim64_pairCoordinate]
    omega
  have hbEarly : ∀ i, (b i).val < 2 * n - 2 * d := by
    intro i
    have hi := i.isLt
    simp [b, claim64_pairCoordinate]
    omega
  have hbad' : ∀ i,
      (lemma61EdgeMismatchCount hnpos f (a i) (b i)
          (hedge i) (p i) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1) (a i) (b i))) : ℝ) ≤
        delta := by
    intro i
    simpa [a, b] using hbad i
  have hbadFiber : ∀ i,
      (((claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i)).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift
            (a i) (b i) (hedge i) (by omega) (p i) z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber
        (n₁ := n₁) (a i) (b i)).card := by
    intro i
    exact lemma61_localError_card_le_mismatchFiber
      hnpos (a i) (b i) (hedge i) delta f (p i) (hbad' i)
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim66_matching_globalPolynomial_of_claim65
      hn₂ (by omega) hdt a b hedge horder hdisjoint
      haEarly hbEarly delta hdelta hdelta_nonneg f p hp hbadFiber
  let F : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
    GroupPolynomial.eval globalPoly (fun x k => x k)
      (flattenBooleanCube z.1
        (fun k => sourceCoordinate z (Sum.inr k)))
  let E := globalErrorSet (fun x S => f (x, S)) F
  have hlocal : ∀ i : Fin t,
      ((E ∩ claim61_matchingSet (n₁ := n₁) htn' i).card : ℝ) ≤
        delta * (claim61_matchingSet (n₁ := n₁) htn' i).card := by
    intro i
    have hcarrier :
        claim61_matchingSet (n₁ := n₁) htn' i =
          claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i) := by
      ext z
      simp [claim61_matchingSet, claim65_edgeMismatchFiber, a, b]
    rw [hcarrier]
    have hset :
        E ∩ claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i) =
          (claim65_edgeMismatchFiber (n₁ := n₁) (a i) (b i)).filter
            (fun z =>
              f z ≠ claim65_edgePolynomialLift
                (a i) (b i) (hedge i) (by omega) (p i) z) := by
      ext z
      constructor
      · intro hz
        have hzE := (Finset.mem_inter.mp hz).1
        have hzFiber := (Finset.mem_inter.mp hz).2
        have heq : F z = claim65_edgePolynomialLift
            (a i) (b i) (hedge i) (by omega) (p i) z := by
          simpa [F] using hglobal i z hzFiber
        apply Finset.mem_filter.mpr
        refine ⟨hzFiber, ?_⟩
        have hzE' : f z ≠ F z := by
          simpa [E, globalErrorSet] using hzE
        simpa [heq] using hzE'
      · intro hz
        have hzFiber := (Finset.mem_filter.mp hz).1
        have hzError := (Finset.mem_filter.mp hz).2
        have heq : F z = claim65_edgePolynomialLift
            (a i) (b i) (hedge i) (by omega) (p i) z := by
          simpa [F] using hglobal i z hzFiber
        apply Finset.mem_inter.mpr
        refine ⟨?_, hzFiber⟩
        have hzE' : f z ≠ F z := by
          simpa [heq] using hzError
        simpa [E, globalErrorSet] using hzE'
    rw [hset]
    exact hbadFiber i
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  change ((E.card : ℝ) /
      (Fintype.card (BooleanCube n₁ × Slice (2 * n) n) : ℝ) ≤ _)
  exact claim61_matching_globalError_density_le htpos htn E delta hlocal

end

end Slice.LowDegreeTest
