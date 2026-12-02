import PCP.MRLowDegree.Section7.Frame.Selection

/-!
# §7.3 frame-coordinate extraction geometry

This file turns the §7.3 finite geometry (proof of Lemma 7.3 of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*) into a
`SelectedRichTransverseFamilies.CliqueCoordinateAgreementModel`, deriving those
of the eleven model fields that follow directly from the data.

Of the eleven model fields:

* `firstSlicePoly` / `secondSlicePoly` are oracle restrictions obtained by
  renaming a single family of degree-`≤ d` source decoders through the slice
  chart. The two per-slice degree fields `hfd` / `hsd` then follow
  from `totalDegree_rename_le_of_totalDegree_le` (no geometry needed beyond the
  source-degree bound).
* `hfc` / `hsc` (node-coordinate injectivity) are the injectivity of the scalar readouts
  `firstCoord` / `secondCoord` on the selected slices.

The hypotheses supply the §7.3 random-frame geometry: the frame coordinates
`firstCoord` / `secondCoord` together with their injectivity on the selected slices, the
source decoders together with their degree bound, the restricted-target degree bound `htd`
(each `targetPoly v` has degree `≤ d`), and the two Schwartz–Zippel agreement facts
`hsel` / `hcut` in the form of the model fields. Those agreement facts are where the §4
affine-subspace uniformity (`PCP.MRLowDegree.Section4.Uniformity`) enters: the intersection of
two represented carriers is a flat (Prop 4.6) whose cardinality (Prop 4.2
uniformity) exceeds `d` under the §7.3 density threshold, supplying the `> d`
agreement points that Schwartz–Zippel upgrades to agreement everywhere.

## Why `hsel` / `hcut` are not a generic Schwartz–Zippel reduction

Both fields compare evaluations of two polynomials of different ambient
coordinate types (`firstSlicePoly i : MvPolynomial (LargeCliqueCoord Rest) K`
versus `secondSlicePoly j` at a different transverse coordinate, and versus
`targetPoly v : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K`). A
naive "agree on one transverse line ⇒ agree at one point" reduction is false
for distinct polynomials at distinct coordinates; the §7.3 argument first
identifies the two sides through the represented-hyperplane chart (the
intersection geometry), then applies Schwartz–Zippel on the resulting comparison of
polynomials of the same type. So `hsel` / `hcut` are hypotheses of the construction.
-/

namespace PCP.MRLowDegree
section



noncomputable section

open scoped BigOperators

namespace SelectedRichTransverseFamilies

variable {K V Direction Slice Rest : Type*}
variable [Field K] [AddCommGroup V] [Module K V]
variable [Fintype K] [DecidableEq K] [DecidableEq Rest]

/-! ## The model from frame geometry -/

/--
**§7.3 frame-extraction model.**

The clique-coordinate model built from frame coordinates `firstCoord`/`secondCoord` injective on
the selected slices, degree-`≤ d` source decoders `firstSrc`/`secondSrc` renamed through the
slice-chart maps `fρ`/`sρ` (the per-slice oracle polynomials are `rename fρ ∘ firstSrc`, etc.),
the target degree bound `htd`, and the two Schwartz–Zippel agreement facts `hsel`/`hcut`. The
per-slice degree fields `hfd`/`hsd` follow from the source degree bounds, since renaming
variables does not raise total degree.
-/
def cliqueCoordinateAgreementModel_of_frameGeometry
    {σ : Type*}
    {dir : Direction → Submodule K V} {U : Finset (Direction × Slice)} {d : ℕ}
    {F : SelectedRichTransverseFamilies (K := K) (V := V) dir U (2 * d)}
    {targetPoly :
      Direction × Slice → MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) K}
    {Consistent : Direction × Slice → Direction × Slice → Prop}
    (firstCoord secondCoord : Slice → K)
    (firstSrc secondSrc : Slice → MvPolynomial σ K)
    (fρ sρ : σ → LargeCliqueCoord Rest)
    (hfci : Set.InjOn firstCoord F.firstSlices)
    (hsci : Set.InjOn secondCoord F.secondSlices)
    (hfsrc : ∀ i : Slice, i ∈ F.firstSlices → (firstSrc i).totalDegree ≤ d)
    (hssrc : ∀ j : Slice, j ∈ F.secondSlices → (secondSrc j).totalDegree ≤ d)
    (htd : ∀ v : Direction × Slice, v ∈ U → (targetPoly v).totalDegree ≤ d)
    (hsel :
      ∀ (i : Slice), i ∈ F.firstSlices →
        ∀ (j : Slice), j ∈ F.secondSlices →
          Consistent (F.first, i) (F.second, j) →
            ∀ rest : Rest → K,
              MvPolynomial.eval (largeCliquePoint rest (secondCoord j))
                  (MvPolynomial.rename fρ (firstSrc i)) =
                MvPolynomial.eval (largeCliquePoint rest (firstCoord i))
                  (MvPolynomial.rename sρ (secondSrc j)))
    (hcut :
      ∀ v : Direction × Slice, v ∈ U →
        (∀ u : Direction × Slice, u ∈ U → u ≠ v → Consistent u v) →
          (∀ (i : Slice), i ∈ F.firstSlices →
            ∀ (rest : Rest → K) (inner : K),
              MvPolynomial.eval (largeCliquePoint rest inner)
                  (MvPolynomial.rename fρ (firstSrc i)) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest inner) (firstCoord i))
                  (targetPoly v)) ∨
          (∀ (j : Slice), j ∈ F.secondSlices →
            ∀ (rest : Rest → K) (outer : K),
              MvPolynomial.eval (largeCliquePoint rest outer)
                  (MvPolynomial.rename sρ (secondSrc j)) =
                MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord j)) outer)
                  (targetPoly v))) :
    CliqueCoordinateAgreementModel
      (K := K) (V := V) (Rest := Rest) F targetPoly Consistent :=
  cliqueCoordinateAgreementModel_of_renamed_data
    (F := F) (targetPoly := targetPoly)
    (firstCoord := firstCoord) (secondCoord := secondCoord)
    (firstSrc := firstSrc) (secondSrc := secondSrc) (fρ := fρ) (sρ := sρ)
    (hfsrc := hfsrc) (hssrc := hssrc)
    (hfc := hfci)
    (hsc := hsci)
    (htd := htd) (hsel := hsel) (hcut := hcut)

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
