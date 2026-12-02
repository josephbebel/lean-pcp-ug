import PCP.MRLowDegree.Section7.Interpolation.Polynomial
import PCP.MRLowDegree.Section7.Selection.RichFamilies

/-!
# Interpolating polynomial from selected rich families

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
interpolates a global polynomial from the local polynomials on two selected rich families of
parallel slices.
`PCP.MRLowDegree.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies`
proves this when the two families and a `(d + 1)`-element construction subfamily are given
explicitly. This file restates it for a `SelectedRichTransverseFamilies` structure, which is
what the large-clique averaging and transversality step of Lemma 7.3 provides.
-/

namespace PCP.MRLowDegree
section

noncomputable section

namespace SelectedRichTransverseFamilies

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

/--
MR Lemma 7.3 selected-family polynomial construction.

Given the two rich transverse families selected from a large clique (each with `2d + 1`
slices), injective coordinates on those families, local slice polynomials of degree `≤ d`, and
the pairwise clique-consistency equations on all selected intersections, there is an
interpolating polynomial of degree `≤ 2d` agreeing with every selected slice in both families.

The proof chooses `d + 1` construction slices inside the first family
(`SelectedRichTransverseFamilies.exists_first_construction_subfamily`).
-/
theorem exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
    [Fintype Direction] [Nonempty Direction] [DecidableEq Direction]
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice]
    [DecidableEq Rest] [Fintype K] [DecidableEq K]
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)}
    {d : ℕ} (F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d))
    (firstCoord secondCoord : Slice → K)
    (firstSlicePoly secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K)
    (hfirst_coord : Set.InjOn firstCoord F.firstSlices)
    (hsecond_coord : Set.InjOn secondCoord F.secondSlices)
    (hfirst_deg :
      ∀ i : Slice, i ∈ F.firstSlices → (firstSlicePoly i).totalDegree ≤ d)
    (hsecond_deg :
      ∀ j : Slice, j ∈ F.secondSlices → (secondSlicePoly j).totalDegree ≤ d)
    (hintersection :
      ∀ (i : Slice), i ∈ F.firstSlices →
        ∀ (j : Slice), j ∈ F.secondSlices →
          ∀ rest : Rest → K,
            MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                (firstSlicePoly i) =
              MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                (secondSlicePoly j)) :
    ∃ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K,
      Q.totalDegree ≤ 2 * d ∧
        (∀ (i : Slice), i ∈ F.firstSlices →
          ∀ (rest : Rest → K) (u : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest u) (firstCoord i)) Q =
              MvPolynomial.eval (largeCliquePoint rest u) (firstSlicePoly i)) ∧
        (∀ (j : Slice), j ∈ F.secondSlices →
          ∀ (rest : Rest → K) (t : K),
            MvPolynomial.eval
                (largeCliquePoint (largeCliquePoint rest (secondCoord j)) t) Q =
              MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly j)) := by
  classical
  rcases F.exists_first_construction_subfamily with
    ⟨constructNodes, hconstruct_subset, hconstruct_card⟩
  have hconstruct_coord : Set.InjOn firstCoord constructNodes :=
    hfirst_coord.mono (by
      intro i hi
      exact hconstruct_subset hi)
  exact PCP.MRLowDegree.exists_largeCliqueInterpolatingPolynomial_agrees_with_selectedFamilies
    (constructNodes := constructNodes) (allFirstNodes := F.firstSlices)
    (firstCoord := firstCoord) (secondNodes := F.secondSlices)
    (secondCoord := secondCoord) (firstSlicePoly := firstSlicePoly)
    (secondSlicePoly := secondSlicePoly) hconstruct_subset hconstruct_coord
    hconstruct_card hsecond_coord F.secondSlices_card
    (fun i hi => hfirst_deg i (hconstruct_subset hi))
    hfirst_deg hsecond_deg hintersection

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
