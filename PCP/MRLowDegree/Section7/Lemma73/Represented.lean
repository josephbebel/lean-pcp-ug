import PCP.MRLowDegree.Section7.Frame.SelectionDatum
import PCP.MRLowDegree.Section7.Lemma73.QuotientPropagation

/-!
# Lemma 7.3 candidate data from represented hyperplanes

This file builds `Lemma73QuotientCandidateData` (Lemma 7.3 of Moshkovitz–Raz, *Sub-constant
error low degree test of almost-linear size*) from represented-hyperplane data, without the
frame-incidence hypotheses `hselGeom`/`hcutGeom` of
`PlowDimLargeCliqueFrameSelectionDatum.ofGeometry`.

The two non-trivial fields of `Lemma73QuotientCandidateData` are obtained as follows:

* `selected_intersection` (the selected-line evaluation equation) follows from the consistency
  `plowDimFixedCoreSection8Consistent` of each selected pair, at a point of the intersection of
  the two carriers, through `eval_rename_eq_of_consistent_of_pointCoincidence`
  (`PCP.MRLowDegree.Section7.Frame.SelectionDatum`);
* `target_chosen_propagation` (the `Lemma73QuotientPropagationData` for each target) is a
  hypothesis. It can be built from the chart geometry, choosing the chart via
  `exists_selected_family_propagation_at_codim_target` and proving the per-cut equations with
  `eval_targetPoly_eq_of_consistent_of_chart_of_pointCoincidence`.

Injective node scalars `firstCoord`/`secondCoord` are provided by `exists_injOn_node_scalars`.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F]
variable {n : ℕ}

namespace SelectedRichTransverseFamilies

/--
Lemma 7.3 candidate data from represented hyperplanes.

The inputs are: the local polynomial family `localPolynomial` and the slice identifications
`sliceEquiv`; node scalars `firstCoord`/`secondCoord`, injective on the selected slices; rename
maps `fρ`/`sρ`; selected slice polynomials equal to the renamed local polynomials
`rename fρ (localPolynomial ((…).symm (Fsel.first, ·)))` (and likewise for the second family);
degree bounds; the consistency `hconsistentSel` of each selected pair together with a common
point `hselPoint` of the two carriers whose chart coordinates are the prescribed
large-clique points; and the target propagation `hpropagation`. The result is a
`Lemma73QuotientCandidateData` for the selected rich transverse families `Fsel`.

`selected_intersection` is proved from `hconsistentSel` and `hselPoint` through
`eval_rename_eq_of_consistent_of_pointCoincidence`; `target_chosen_propagation` is
`hpropagation`.
-/
def lemma73QuotientCandidateData_of_represented {Slice Rest : Type*}
    [Fintype Slice] [Nonempty Slice] [DecidableEq Slice] [DecidableEq Rest]
    (sliceEquiv :
      ∀ d : RepresentedHyperplaneDirection K F (n + 1),
        RepresentedHyperplaneDirectionFrameBaseFiber (K := K) (F := F) (k := n + 1) d ≃ Slice)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) → MvPolynomial (Fin (n + 1)) F)
    (polyDeg : ℕ)
    (rep :
      RepresentedHyperplaneDirection K F (n + 1) → Slice → ManifoldAmbient F (n + 1 + 1))
    (targetPoly :
      RepresentedHyperplaneDirection K F (n + 1) × Slice →
        MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F)
    (i : Finset (PlowDimRepresentedHyperplaneIndex K F (n + 1)))
    (Fsel : SelectedRichTransverseFamilies
        (K := F) (V := ManifoldAmbient F (n + 1 + 1))
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1))
        (i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding)
        (2 * polyDeg))
    (firstCoord secondCoord : Slice → F)
    (firstCoord_inj : Set.InjOn firstCoord Fsel.firstSlices)
    (secondCoord_inj : Set.InjOn secondCoord Fsel.secondSlices)
    (fρ sρ : Fin (n + 1) → LargeCliqueCoord Rest)
    -- The selected slice polynomials are renamed local polynomials.
    (firstSlicePoly secondSlicePoly : Slice → MvPolynomial (LargeCliqueCoord Rest) F)
    (hfirstSlicePoly :
      ∀ a : Slice,
        firstSlicePoly a =
          MvPolynomial.rename fρ
            (localPolynomial
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))))
    (hsecondSlicePoly :
      ∀ b : Slice,
        secondSlicePoly b =
          MvPolynomial.rename sρ
            (localPolynomial
              ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))))
    -- Degree bounds.
    (hfirst_deg :
      ∀ a : Slice, a ∈ Fsel.firstSlices → (firstSlicePoly a).totalDegree ≤ polyDeg)
    (hsecond_deg :
      ∀ b : Slice, b ∈ Fsel.secondSlices → (secondSlicePoly b).totalDegree ≤ polyDeg)
    (htarget_deg :
      ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
        v ∈ i.image
          (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
            (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
          (targetPoly v).totalDegree ≤ polyDeg)
    -- Consistency of each selected first/second pair on the intersection of their carriers.
    (hconsistentSel :
      ∀ (a : Slice), a ∈ Fsel.firstSlices →
        ∀ (b : Slice), b ∈ Fsel.secondSlices →
          plowDimFixedCoreSection8Consistent (K := K) (F := F) (k := n + 1) localPolynomial
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))
            ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
              (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b)))
    -- A common point of the two carriers whose chart coordinates are the renamed
    -- large-clique points.
    (hselPoint :
      ∀ (a : Slice), a ∈ Fsel.firstSlices →
        ∀ (b : Slice), b ∈ Fsel.secondSlices →
          ∀ rest : Rest → F,
            ∃ (x : ManifoldAmbient F (n + 1 + 1))
              (hxi : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.first, a))).carrier)
              (hxj : x ∈ (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).symm (Fsel.second, b))).carrier),
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.first, a))).coordinateEquivCarrier.symm ⟨x, hxi⟩ =
                (fun s => largeCliquePoint rest (secondCoord b) (fρ s)) ∧
              (plowDimFixedCoreSection8Hyperplane (K := K) (F := F)
                  ((plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                    (K := K) (F := F) (k := n + 1) sliceEquiv).symm
                    (Fsel.second, b))).coordinateEquivCarrier.symm ⟨x, hxj⟩ =
                (fun s => largeCliquePoint rest (firstCoord a) (sρ s)))
    -- Target propagation: for every candidate `Q` of degree `≤ 2·polyDeg` interpolating both
    -- families, propagation data from `Q` to each target `targetPoly v`.
    (hpropagation :
      ∀ Q : MvPolynomial (LargeCliqueCoord (LargeCliqueCoord Rest)) F,
        Q.totalDegree ≤ 2 * polyDeg →
          (∀ (a : Slice), a ∈ Fsel.firstSlices →
            ∀ (rest : Rest → F) (u : F),
              MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest u) (firstCoord a)) Q =
                MvPolynomial.eval (largeCliquePoint rest u) (firstSlicePoly a)) →
          (∀ (b : Slice), b ∈ Fsel.secondSlices →
            ∀ (rest : Rest → F) (t : F),
              MvPolynomial.eval
                  (largeCliquePoint (largeCliquePoint rest (secondCoord b)) t) Q =
                MvPolynomial.eval (largeCliquePoint rest t) (secondSlicePoly b)) →
            ∀ v : RepresentedHyperplaneDirection K F (n + 1) × Slice,
              v ∈ i.image
                (plowDimRepresentedHyperplaneIndexEquivDirectionProduct
                  (K := K) (F := F) (k := n + 1) sliceEquiv).toEmbedding →
              Lemma73QuotientPropagationData
                (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
                Fsel rep
                (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) v.1)
                (rep v.1 v.2) Q (targetPoly v)) :
    Lemma73QuotientCandidateData
      (K := F) (V := ManifoldAmbient F (n + 1 + 1)) (Rest := Rest)
      Fsel rep targetPoly where
  firstCoord := firstCoord
  secondCoord := secondCoord
  firstSlicePoly := firstSlicePoly
  secondSlicePoly := secondSlicePoly
  first_coord_inj := firstCoord_inj
  second_coord_inj := secondCoord_inj
  first_degree := hfirst_deg
  second_degree := hsecond_deg
  target_degree := htarget_deg
  selected_intersection := by
    intro a ha b hb rest
    rw [hfirstSlicePoly a, hsecondSlicePoly b]
    obtain ⟨x, hxi, hxj, hcoordi, hcoordj⟩ := hselPoint a ha b hb rest
    exact eval_rename_eq_of_consistent_of_pointCoincidence
      (K := K) (F := F) (n := n) localPolynomial _ _ fρ sρ rest
      (secondCoord b) (firstCoord a) (hconsistentSel a ha b hb) x hxi hxj hcoordi hcoordj
  target_chosen_propagation := hpropagation

end SelectedRichTransverseFamilies

end

end
end PCP.MRLowDegree
