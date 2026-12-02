import Slice.LowDegreeTest.Lemma61.MatchingAssembly
import Slice.LowDegreeTest.Lemma62.Claim66Star

/-!
# TR26-152 Lemma 6.1: the star case

For a star in canonical position (center `0`, leaves `1, …, t`) with a close degree-`d` local
polynomial on each edge, the leaves are reindexed as the subtype used by
`claim66_star_globalPolynomial_of_claim65`, which gives one global polynomial agreeing with every
local lift on its set `S_i` (Claim 6.6). The count `claim61_star_globalError_density_le` then
bounds its error density.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Star case of the corrected TR26-152 Lemma 6.1. Let `n₀ ≥ 4(d+2)`, `d+2 ≤ t ≤ n₀/4` and
`0 ≤ δ ≤ 2^(-(2d+6))`. If for each canonical star edge `(0, i+1)`, `i < t`, the degree-`d` local
polynomial `p i` has at most a `δ` fraction of mismatches with the edge restriction of `f`, then
some degree-`d` global polynomial has error density at most `1/2^t + δ·t·n₀/(2n₀-1)` against `f`.
The first term `1/2^t` is smaller than the `1/2^(t-1)` of the matching case; the factor
`t·n₀/(2n₀-1)` on `δ` is the correction recorded in `ERRATA.md` (E221). -/
theorem lemma61_star_globalPolynomial_errorDensity_le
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
          (claim61_starCoordinate (by omega : t ≤ n)
            ⟨0, by omega⟩ 0)
          (claim61_starCoordinate (by omega : t ≤ n) i 1)
          (by simp [claim61_starCoordinate]) (p i) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1)
                (claim61_starCoordinate (by omega : t ≤ n)
                  ⟨0, by omega⟩ 0)
                (claim61_starCoordinate (by omega : t ≤ n) i 1))) : ℝ) ≤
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
        1 / (2 : ℝ) ^ t +
          delta * (t : ℝ) * ((n : ℝ) / (2 * n - 1)) := by
  classical
  have hnpos : 1 ≤ n := by omega
  have hn₂ : 2 ≤ n := by omega
  have htn' : t ≤ n := by omega
  have htpos : 1 ≤ t := by omega
  let first : Fin t := ⟨0, htpos⟩
  let center : Fin (2 * n) := claim61_starCoordinate htn' first 0
  let leafCoord : Fin t → Fin (2 * n) := fun i =>
    claim61_starCoordinate htn' i 1
  have hleafCoord : Function.Injective leafCoord := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp [leafCoord, claim61_starCoordinate] at hval
    omega
  let leaves : Finset (Fin (2 * n)) :=
    Finset.univ.image leafCoord
  have hcenter : center ∉ leaves := by
    simp only [leaves, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    simp [center, first, leafCoord, claim61_starCoordinate] at hval
  have hcard : leaves.card = t := by
    change (Finset.univ.image leafCoord).card = t
    rw [Finset.card_image_of_injective _ hleafCoord]
    simp
  have horder : ∀ leaf ∈ leaves, center < leaf := by
    intro leaf hleaf
    rcases Finset.mem_image.mp hleaf with ⟨i, hi, rfl⟩
    simp [center, first, leafCoord, claim61_starCoordinate]
  have hcenterEarly : center.val < 2 * n - 2 * d := by
    simp [center, first, claim61_starCoordinate]
    omega
  have hleafEarly : ∀ leaf ∈ leaves, leaf.val < 2 * n - 2 * d := by
    intro leaf hleaf
    rcases Finset.mem_image.mp hleaf with ⟨i, hi, rfl⟩
    have hit := i.isLt
    simp [leafCoord, claim61_starCoordinate]
    omega
  let leafMap : Fin t → {leaf // leaf ∈ leaves} := fun i =>
    ⟨leafCoord i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hleafMapInjective : Function.Injective leafMap := by
    intro i j hij
    apply hleafCoord
    exact congrArg Subtype.val hij
  have hleafMapSurjective : Function.Surjective leafMap := by
    intro leaf
    rcases Finset.mem_image.mp leaf.2 with ⟨i, hi, hvalue⟩
    refine ⟨i, ?_⟩
    apply Subtype.ext
    exact hvalue
  let leafEquiv : Fin t ≃ {leaf // leaf ∈ leaves} :=
    Equiv.ofBijective leafMap ⟨hleafMapInjective, hleafMapSurjective⟩
  let pLeaf : {leaf // leaf ∈ leaves} →
      GroupPolynomial (EdgeVariable n₁ n) G := fun leaf =>
    p (leafEquiv.symm leaf)
  have hleafValue : ∀ leaf : {leaf // leaf ∈ leaves},
      leaf.1 = leafCoord (leafEquiv.symm leaf) := by
    intro leaf
    have h := leafEquiv.apply_symm_apply leaf
    exact (congrArg Subtype.val h).symm
  have hpLeaf : ∀ leaf, (pLeaf leaf).HasDegreeAtMost d := by
    intro leaf
    exact hp (leafEquiv.symm leaf)
  have hbadLeaf : ∀ leaf,
      (lemma61EdgeMismatchCount hnpos f center leaf.1
          (by
            intro h
            apply hcenter
            rw [h]
            exact leaf.2)
          (pLeaf leaf) : ℝ) /
          (Fintype.card
            (BooleanCube n₁ ×
              (Bool × EdgeSlice (2 * n) (n - 1) center leaf.1)) : ℝ) ≤
        delta := by
    intro leaf
    convert hbad (leafEquiv.symm leaf) using 1
    all_goals
      simp [center, first, leafCoord, pLeaf, hleafValue leaf]
  have hbadFiber : ∀ leaf,
      (((claim65_edgeMismatchFiber (n₁ := n₁) center leaf.1).filter
        (fun z =>
          f z ≠ claim65_edgePolynomialLift center leaf.1
            (by
              intro h
              apply hcenter
              rw [h]
              exact leaf.2)
            (by omega) (pLeaf leaf) z)).card : ℝ) ≤
      delta * (claim65_edgeMismatchFiber
        (n₁ := n₁) center leaf.1).card := by
    intro leaf
    exact lemma61_localError_card_le_mismatchFiber
      hnpos center leaf.1
        (by
          intro h
          apply hcenter
          rw [h]
          exact leaf.2)
        delta f (pLeaf leaf) (hbadLeaf leaf)
  obtain ⟨globalPoly, hglobalDegree, hglobal⟩ :=
    claim66_star_globalPolynomial_of_claim65
      hn₂ (by omega) center leaves hcenter horder
      (by simpa [hcard] using hdt) hcenterEarly hleafEarly
      delta hdelta hdelta_nonneg f pLeaf hpLeaf hbadFiber
  let F : BooleanCube n₁ × Slice (2 * n) n → G := fun z =>
    GroupPolynomial.eval globalPoly (fun x k => x k)
      (flattenBooleanCube z.1
        (fun k => sourceCoordinate z (Sum.inr k)))
  let E := globalErrorSet (fun x S => f (x, S)) F
  have hlocal : ∀ i : Fin t,
      ((E ∩ claim61_starSet (n₁ := n₁) htn' i).card : ℝ) ≤
        delta * (claim61_starSet (n₁ := n₁) htn' i).card := by
    intro i
    let leaf := leafEquiv i
    have hleaf : leaf.1 = leafCoord i := by
      change (leafEquiv i).1 = leafCoord i
      rfl
    have hcarrier :
        claim61_starSet (n₁ := n₁) htn' i =
          claim65_edgeMismatchFiber (n₁ := n₁) center leaf.1 := by
      ext z
      simp [claim61_starSet, claim65_edgeMismatchFiber,
        center, first, leafCoord, leaf, hleaf, claim61_starCoordinate]
    rw [hcarrier]
    have hset :
        E ∩ claim65_edgeMismatchFiber (n₁ := n₁) center leaf.1 =
          (claim65_edgeMismatchFiber (n₁ := n₁) center leaf.1).filter
            (fun z =>
              f z ≠ claim65_edgePolynomialLift center leaf.1
                (by
                  intro h
                  apply hcenter
                  rw [h]
                  exact leaf.2)
                (by omega) (pLeaf leaf) z) := by
      ext z
      constructor
      · intro hz
        have hzE := (Finset.mem_inter.mp hz).1
        have hzFiber := (Finset.mem_inter.mp hz).2
        have heq : F z = claim65_edgePolynomialLift center leaf.1
            (by
              intro h
              apply hcenter
              rw [h]
              exact leaf.2)
            (by omega) (pLeaf leaf) z := by
          simpa [F] using hglobal leaf z hzFiber
        apply Finset.mem_filter.mpr
        refine ⟨hzFiber, ?_⟩
        have hzE' : f z ≠ F z := by
          simpa [E, globalErrorSet] using hzE
        simpa [heq] using hzE'
      · intro hz
        have hzFiber := (Finset.mem_filter.mp hz).1
        have hzError := (Finset.mem_filter.mp hz).2
        have heq : F z = claim65_edgePolynomialLift center leaf.1
            (by
              intro h
              apply hcenter
              rw [h]
              exact leaf.2)
            (by omega) (pLeaf leaf) z := by
          simpa [F] using hglobal leaf z hzFiber
        apply Finset.mem_inter.mpr
        refine ⟨?_, hzFiber⟩
        have hzE' : f z ≠ F z := by
          simpa [heq] using hzError
        simpa [E, globalErrorSet] using hzE'
    rw [hset]
    exact hbadFiber leaf
  refine ⟨globalPoly, hglobalDegree, ?_⟩
  change ((E.card : ℝ) /
      (Fintype.card (BooleanCube n₁ × Slice (2 * n) n) : ℝ) ≤ _)
  exact claim61_star_globalError_density_le htpos htn E delta hlocal

end

end Slice.LowDegreeTest
