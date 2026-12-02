import PCP.MRLowDegree.Section7.Carrier.Lagrange

/-!
# Second-family agreement in Lemma 7.3

This file proves the agreement of the candidate `Q` with the second family in the proof of
Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*:

> "For every line of the form `l = affine(Σ aᵢ yᵢ ; y_k) ⊆ s'ⱼ`, the polynomial
> `Q|l` has degree at most `d`.  Moreover, for every `0 ≤ i ≤ d`, `Q|l` and
> `A(s'ⱼ)` identify on `l ∩ sᵢ`.  By the Schwartz–Zippel lemma, `Q|l` and
> `A(s'ⱼ)` identify on the entire line `l`.  Thus, for every `0 ≤ j ≤ 2d`,
> `Q` and `A` identify on `s'ⱼ`."

The candidate `Q := largeCliqueAmbientCandidate …` is the ambient Lagrange
interpolant (module `PCP.MRLowDegree.Section7.Carrier.Lagrange`) built from the first
family `s₀, …, s_d`.  The lines `l` lie inside a second-family member `s'`, and
each `l` crosses the first family at the `d + 1` intersection points `l ∩ sᵢ`.

The proof combines three earlier results:

* the along-line degree bound `≤ d` (the paper's "`Q|l` has degree ≤ d", property (ii) of
  `Q`) is
  `largeCliqueAmbientCandidate_carrierDifference_coordinateLineRestriction_natDegree_le`;
* the identification of `Q|l` and `A(s'ⱼ)` at one point of `l ∩ sᵢ` is
  `eval_eq_eval_point_of_pairExplains_of_consistent`, applied to:
  * `Q` explains the first-family node `sᵢ` on its carrier (the point set of its flat;
    `largeCliqueAmbientCandidate_pairExplains_node`, property (iii)), and
  * the clique edge `plowDimFixedCoreSection8Consistent localPolynomial sᵢ s'`;
* the passage from the line Schwartz–Zippel step to agreement on all of `s'` is
  `plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`.

## Hypotheses on the frame geometry

The intersection geometry enters as explicit hypotheses (marked `frame` in the
statement), as in `PCP.MRLowDegree.Section7.Carrier.Lagrange`:

* a node index set `nodes` of size `> d` (the `d + 1` first-family members),
  with a node-scalar map `lineCoord` injective on `nodes` (the distinct line
  coordinates `c₀, …, c_d`, so the line-coordinate finset `S` has size `> d`);
* for each node `i` a first-family vertex `firstVertex i`;
* `hexplains`: `Q` explains each `firstVertex i` on its carrier (property (iii));
* `hconsistent`: the clique edge between `firstVertex i` and `s'`;
* `hpoint`: for each base point `b` and node `i`, the line point of `s'` at
  line coordinate `lineCoord i` is, as an ambient point, also a chart point of
  `firstVertex i`.  This is the geometric fact that the `y_k`-line `l ⊆ s'` crosses `sᵢ`
  at `l ∩ sᵢ`;
* `hdeg`: the along-line bound `≤ d` from property (ii).

These are facts about the shared basis `y₁, …, y_k` of the paper's frame
(each second-family line crosses each first-family member once, at the distinct
scalar `cᵢ`); the random-frame selection (Proposition 3.2) that constructs the
frame is not part of this file.
-/

namespace PCP.MRLowDegree
section

open DHK

noncomputable section

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {K : Type*} [Field K] [Algebra K F] [Fintype K] [Fintype Kˣ]
variable {k : ℕ}

omit [DecidableEq F] in
/--
**Identification at one point of `l ∩ sᵢ` (Lemma 7.3).**

Fix a base chart point `b` of the second-family member `s'`, a line coordinate `t`, and a
first-family vertex `firstVertex`.  If the point of `s'` at `Function.update b c t` is the
chart point `xi` of `firstVertex` (`hpt`), `Q` explains `firstVertex` (`hexpl`), and the
clique edge `hcons` holds, then `Q` and the local decoder of `s'` agree at that line point.

This is one instance of the hypothesis `hagree` of
`plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement`.
-/
theorem largeClique_lineNode_agreement
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Q : MvPolynomial (Fin (k + 1)) F)
    (s' firstVertex : PlowDimRepresentedHyperplaneIndex K F k)
    (c : Fin k) (b : Fin k → F) (t : F)
    (xi : Fin k → F)
    (hpt :
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point
          (Function.update b c t) =
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) firstVertex).point xi)
    (hexpl :
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial Q firstVertex)
    (hcons :
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial firstVertex s') :
    MvPolynomial.eval (Function.update b c t) (localPolynomial s') =
      MvPolynomial.eval
        ((plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point
          (Function.update b c t)) Q :=
  eval_eq_eval_point_of_pairExplains_of_consistent
    (K := K) (F := F) (k := k) localPolynomial Q firstVertex s'
    xi (Function.update b c t) hpt hexpl hcons

variable {Rest : Type*} [DecidableEq K] [DecidableEq Rest]

open ComponentLargeClique

omit [DecidableEq K] [DecidableEq Rest] in
/--
**Second-family agreement (Lemma 7.3).**

Let `Q := largeCliqueAmbientCandidate …` be the ambient Lagrange interpolant of the first
family and `s'` a second-family vertex, and fix its `y_k` chart direction `c`.  Suppose:

* `hdeg`: the difference of the local decoder of `s'` and the pullback of `Q`
  restricts on every chart `c`-line to univariate degree `≤ d` (property (ii)); and
* there is a node index set `nodes` of size `> d` (the `d + 1` first-family
  members) with line-coordinate map `lineCoord` injective on `nodes`, and
  * `hexplains`: `Q` explains each first-family vertex `firstVertex i`;
  * `hconsistent`: the clique edge between `firstVertex i` and `s'`; and
  * `hpoint`: for every base point, the line point at coordinate `lineCoord i` lies on
    `firstVertex i`.

Then `Q` explains `s'` on its entire carrier:
`plowDimFixedCoreSection8PairExplains localPolynomial Q s'`.
-/
theorem largeCliqueAmbientCandidate_pairExplains_secondFamily_of_intersections
    {Node ι : Type*} [DecidableEq Node] [DecidableEq ι]
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (coordEquiv : LargeCliqueCoord (LargeCliqueCoord Rest) ≃ Fin (k + 1))
    (firstNodes : Finset Node)
    (firstCoord : Node → K)
    (firstSlicePoly :
      Node →
        MvPolynomial (LargeCliqueCoord Rest) F)
    (s' : PlowDimRepresentedHyperplaneIndex K F k)
    (c : Fin k) {d : ℕ}
    (nodes : Finset ι)
    (lineCoord : ι → F)
    (firstVertex : ι → PlowDimRepresentedHyperplaneIndex K F k)
    -- node-set geometry (`frame`): the `d + 1` distinct line coordinates
    (hcard : d < nodes.card)
    (hlineInj : Set.InjOn lineCoord nodes)
    -- degree `≤ d` along the line (property (ii))
    (hdeg : ∀ b : Fin k → F,
      (coordinateLineRestriction (F := F) (k := k) c b
          (localPolynomial s' -
            plowDimRepresentedHyperplanePullbackPolynomial (K := K) (F := F) (k := k) s'
              (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
                coordEquiv firstNodes firstCoord firstSlicePoly))).natDegree ≤ d)
    -- interpolation: `Q` explains each first-family vertex (property (iii))
    (hexplains : ∀ i ∈ nodes,
      plowDimFixedCoreSection8PairExplains
        (K := K) (F := F) (k := k) localPolynomial
        (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
          coordEquiv firstNodes firstCoord firstSlicePoly)
        (firstVertex i))
    -- clique edges between the first family and `s'`
    (hconsistent : ∀ i ∈ nodes,
      plowDimFixedCoreSection8Consistent
        (K := K) (F := F) (k := k) localPolynomial (firstVertex i) s')
    -- intersection witnesses `l ∩ sᵢ` (`frame`): the `s'`-line point at coordinate
    -- `lineCoord i` is a chart point of `firstVertex i`
    (hpoint : ∀ (b : Fin k → F) (i : ι), i ∈ nodes →
      ∃ xi : Fin k → F,
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) s').point
            (Function.update b c (lineCoord i)) =
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k)
            (firstVertex i)).point xi) :
    plowDimFixedCoreSection8PairExplains
      (K := K) (F := F) (k := k) localPolynomial
      (largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
        coordEquiv firstNodes firstCoord firstSlicePoly) s' := by
  classical
  set Q := largeCliqueAmbientCandidate (F := F) (Rest := Rest) (k := k)
    coordEquiv firstNodes firstCoord firstSlicePoly with hQ
  -- The line-coordinate finset `S = image lineCoord nodes` has size `> d`.
  set S : Finset F := nodes.image lineCoord with hS
  have hScard : d < S.card := by
    rw [hS, Finset.card_image_of_injOn hlineInj]; exact hcard
  -- Each `t ∈ S` comes from a node `i ∈ nodes` with `lineCoord i = t`, so we can
  -- apply the per-node lemma at that line point.
  refine plowDimFixedCoreSection8PairExplains_of_coordinateLine_agreement
    (K := K) (F := F) (k := k) localPolynomial Q s' c (d := d) (S := S)
    hScard hdeg ?_
  intro b t ht
  rw [hS, Finset.mem_image] at ht
  obtain ⟨i, hi, hti⟩ := ht
  subst hti
  obtain ⟨xi, hpt⟩ := hpoint b i hi
  exact largeClique_lineNode_agreement
    (K := K) (F := F) (k := k) localPolynomial Q s' (firstVertex i) c b (lineCoord i)
    xi hpt (hexplains i hi) (hconsistent i hi)

end

end
end PCP.MRLowDegree
