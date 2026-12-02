import PCP.MRLowDegree.Section7.Selection.AgreementExtractor

/-!
# Clique-coordinate models and transverse-line agreement (§7.3)

This file contains two ingredients of the random-frame interpolation / Schwartz–Zippel argument
in the proof of Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*:

* `mvPolynomial_eval_largeCliquePoint_eq_of_totalDegree_le_of_agree_on_finset`: two
  polynomials of total degree `≤ d` that agree at more than `d` points of a transverse line
  agree on the whole line;
* `SelectedRichTransverseFamilies.cliqueCoordinateAgreementModel_of_data`, which assembles a
  `CliqueCoordinateAgreementModel` from its eleven fields given as arguments: four data fields
  (`firstCoord`, `secondCoord`, `firstSlicePoly`, `secondSlicePoly`, which the paper obtains
  from the random frame and the restrictions of the oracle), two injectivity fields, three
  degree fields, and the two agreement fields `selected_intersection_of_consistent` and
  `target_cuts_of_component_consistency`.
-/

namespace PCP.MRLowDegree
section

noncomputable section

/-! ## Schwartz–Zippel transverse-line agreement

The two §7.3 Schwartz–Zippel fields (`hsel`, `hcut`) both reduce to the
same univariate principle: two `LargeCliqueCoord`-polynomials of total degree
`≤ d` that agree along a transverse line at more than `d` distinct values of the
transverse coordinate agree at every value of that coordinate. The univariate line
restriction has degree at most the total degree
(`largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree`). -/

/--
**Transverse-line Schwartz–Zippel agreement.**

If `P` and `Q` on `LargeCliqueCoord Base` both have total degree `≤ d`, and they
agree as functions of the transverse coordinate at every value in a finite set
`S` of size `> d` (for a fixed base point `base`), then they agree at every
transverse value `t`.

Proof: restrict both polynomials to the transverse line through `base`; each restriction has
`natDegree ≤ totalDegree ≤ d`; they agree on `S` with `|S| > d`, so they agree everywhere by
`polynomial_eval_eq_of_natDegree_le_of_eq_on_finset`.
-/
theorem mvPolynomial_eval_largeCliquePoint_eq_of_totalDegree_le_of_agree_on_finset
    {K Base : Type*} [Field K] [Fintype K] [DecidableEq K] [DecidableEq Base]
    {P Q : MvPolynomial (LargeCliqueCoord Base) K} {d : ℕ} {base : Base → K}
    {S : Finset K}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hcard : d < S.card)
    (hagree :
      ∀ t : K, t ∈ S →
        MvPolynomial.eval (largeCliquePoint base t) P =
          MvPolynomial.eval (largeCliquePoint base t) Q) :
    ∀ t : K,
      MvPolynomial.eval (largeCliquePoint base t) P =
        MvPolynomial.eval (largeCliquePoint base t) Q := by
  classical
  -- Restrict to the transverse line through `base`.
  have hPdeg :
      (largeCliqueLineRestrictionPolynomial base P).natDegree ≤ d :=
    (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree base P).trans hP
  have hQdeg :
      (largeCliqueLineRestrictionPolynomial base Q).natDegree ≤ d :=
    (largeCliqueLineRestrictionPolynomial_natDegree_le_totalDegree base Q).trans hQ
  have hagree' :
      ∀ t : K, t ∈ S →
        Polynomial.eval t (largeCliqueLineRestrictionPolynomial base P) =
          Polynomial.eval t (largeCliqueLineRestrictionPolynomial base Q) := by
    intro t ht
    rw [eval_largeCliqueLineRestrictionPolynomial,
      eval_largeCliqueLineRestrictionPolynomial]
    exact hagree t ht
  have hfull :=
    polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
      (p := largeCliqueLineRestrictionPolynomial base P)
      (q := largeCliqueLineRestrictionPolynomial base Q)
      (S := S) (d := d) hPdeg hQdeg hcard hagree'
  intro t
  have := hfull t
  rwa [eval_largeCliqueLineRestrictionPolynomial,
    eval_largeCliqueLineRestrictionPolynomial] at this

namespace SelectedRichTransverseFamilies

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]

/--
**The §7.3 clique-coordinate model from its fields.**

Assembles a `CliqueCoordinateAgreementModel` from the frame coordinates
(`firstCoord`/`secondCoord`), the slice polynomials (`firstSlicePoly`/`secondSlicePoly`), and:

* `hfc`, `hsc`: injectivity of the node coordinates;
* `hfd`, `hsd`: per-slice degree `≤ d`;
* `htd`: target degree `≤ d`;
* `hsel`: agreement on the intersection of consistent selected first/second slices;
* `hcut`: for each clique vertex consistent with the rest of `U`, agreement of its target
  polynomial with all first-family or all second-family cuts.
-/
def cliqueCoordinateAgreementModel_of_data
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (firstCoord secondCoord : Slice → K)
    (firstSlicePoly secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) K)
    (hfc : Set.InjOn firstCoord F.firstSlices)
    (hsc : Set.InjOn secondCoord F.secondSlices)
    (hfd : ∀ i : Slice, i ∈ F.firstSlices → (firstSlicePoly i).totalDegree ≤ d)
    (hsd : ∀ j : Slice, j ∈ F.secondSlices → (secondSlicePoly j).totalDegree ≤ d)
    (htd : ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d)
    (hsel :
      ∀ (i : Slice), i ∈ F.firstSlices →
        ∀ (j : Slice), j ∈ F.secondSlices →
          Consistent (F.first, i) (F.second, j) →
            ∀ rest : Rest → K,
              MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                  (firstSlicePoly i) =
                MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                  (secondSlicePoly j))
    (hcut :
      ∀ v : Direction × Slice, v ∈ U →
        (∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) →
          (∀ (i : Slice), i ∈ F.firstSlices →
            ∀ (rest : Rest → K) (inner : K),
              MvPolynomial.eval (largeCliquePoint rest inner) (firstSlicePoly i) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
                  (targetPoly v)) ∨
          (∀ (j : Slice), j ∈ F.secondSlices →
            ∀ (rest : Rest → K) (outer : K),
              MvPolynomial.eval (largeCliquePoint rest outer) (secondSlicePoly j) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
                  (targetPoly v))) :
    CliqueCoordinateAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent where
  firstCoord := firstCoord
  secondCoord := secondCoord
  firstSlicePoly := firstSlicePoly
  secondSlicePoly := secondSlicePoly
  first_coord_inj := hfc
  second_coord_inj := hsc
  first_degree := hfd
  second_degree := hsd
  target_degree := htd
  selected_intersection_of_consistent := hsel
  target_cuts_of_component_consistency := hcut

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
