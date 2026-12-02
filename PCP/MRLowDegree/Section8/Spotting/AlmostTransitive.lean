import PCP.MRLowDegree.Section8.GoingUp.ConsistencyGraph
import PCP.MRLowDegree.Section8.Spotting.Polynomial

/-!
# Almost-transitivity from polynomial spotting

This file proves the probabilistic step of Lemma 7.1 of Moshkovitz–Raz (MR), *Sub-constant
error low degree test of almost-linear size*.  For an inconsistent pair of local views, assume
there is a nonzero low-degree discrepancy polynomial.  If every common neighbor is either bad
geometry or forces that discrepancy to vanish at a sampled point, and that point sampler has
dominated uniform marginal, then Schwartz–Zippel gives the `β + d / |K|` almost-transitivity
bound.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {V K : Type*}

section OffDiagonal

variable [Fintype V]
variable [Field K] [Fintype K] [DecidableEq K]
variable {Consistent : V → V → Prop}

/--
MR Lemma 7.1 in spotting form for the off-diagonal consistency graph.

Suppose that for every inconsistent distinct pair `(u,v)`: the polynomial `discrepancy u v` is
nonzero of total degree `≤ d`; the point sampler `w ↦ spotPoint u v w` has dominated uniform
marginal; the bad third views `Bad u v` have probability `≤ β`; and every common neighbor `w`
is bad or has `discrepancy u v` vanishing at `spotPoint u v w`. Then
`offDiagonalRelation Consistent` is `(β + d/|K|)`-almost transitive.
-/
theorem almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
    {n d : ℕ} {β : ℝ}
    (Bad : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          Bad u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        eventProb (Bad u v) ≤ β)
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d) :
    AlmostTransitive (offDiagonalRelation Consistent)
      (β + (d : ℝ) / (Fintype.card K : ℝ)) := by
  let Zero : V → V → V → Prop := fun u v w =>
    MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0
  apply almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
    (Consistent := Consistent) Bad Zero hcover hBad
  intro u v hne hnon
  exact eventProb_polynomial_spotting_failure_le_degree_div_card
    (point := spotPoint u v)
    (hpoint u v hne hnon)
    (Zero u v)
    (discrepancy u v)
    (hdisc_ne u v hne hnon)
    (hdisc_deg u v hne hnon)
    (fun w hw => hw)

/--
Counting version of `almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting`: the
probability bound on `Bad u v` is replaced by the count bound `#{w | Bad u v w} ≤ β·|V|`.
-/
theorem almostTransitive_offDiagonalRelation_of_raw_bad_card_or_spotting
    [Nonempty V] [DecidableEq V]
    {n d : ℕ} {β : ℝ}
    (Bad : V → V → V → Prop)
    (spotPoint : V → V → V → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    (hcover :
      ∀ u v w : V, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v w →
          Bad u v w ∨
            MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBad :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (vertexEventCard (Bad u v) : ℝ) ≤
          β * (Fintype.card V : ℝ))
    (hpoint :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : V, u ≠ v → ¬ Consistent u v →
        (discrepancy u v).totalDegree ≤ d) :
    AlmostTransitive (offDiagonalRelation Consistent)
      (β + (d : ℝ) / (Fintype.card K : ℝ)) := by
  apply almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting
    (Consistent := Consistent)
    Bad spotPoint discrepancy hcover ?_ hpoint hdisc_ne hdisc_deg
  intro u v hne hnon
  exact eventProb_vertex_le_of_card_le (Bad u v) (hBad u v hne hnon)

end OffDiagonal

end

end
end PCP.MRLowDegree
