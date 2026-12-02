import PCP.MRLowDegree.Section8.Spotting.AlmostTransitive

/-!
# Almost-transitivity from incidence spotting

The proof of Lemma 7.1 of Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, samples a third vertex together with a point in the fixed intersection of
a pair, with uniform third-vertex marginal and dominated point marginal.  This file proves the
almost-transitivity bound for such an incidence sampler.  It generalizes
`almostTransitive_offDiagonalRelation_of_raw_bad_or_spotting`, in which the point is a function
of the third vertex.
-/

namespace PCP.MRLowDegree
section


open PCP.Graph Probability

noncomputable section

variable {V Ω K : Type*}

section OffDiagonal

variable [Fintype V] [Fintype Ω]
variable [Field K] [Fintype K] [DecidableEq K]
variable {Consistent : V → V → Prop}

/--
Lemma 7.1 of Moshkovitz–Raz in incidence-spotting form for an off-diagonal consistency graph.

For each inconsistent distinct pair `(u,v)`, the finite incidence sampler
`ω : Ω` supplies a third vertex `third u v ω` and a point
`spotPoint u v ω`.  Suppose the third-vertex marginal is exactly uniform on vertices (for every
pair), the point marginal is dominated by the uniform point distribution, the bad third vertices
have probability `≤ β`, and the discrepancy polynomial is nonzero of total degree `≤ d` and
vanishes at the point of every non-bad common-neighbor incidence. Then the off-diagonal graph is
`(β + d/|K|)`-almost transitive.
-/
theorem almostTransitive_offDiagonalRelation_of_raw_bad_or_incidence_spotting
    {n d : ℕ} {β : ℝ}
    (Bad : V → V → V → Prop)
    (third : V → V → Ω → V)
    (spotPoint : V → V → Ω → Fin n → K)
    (discrepancy : V → V → MvPolynomial (Fin n) K)
    (hthird_uniform :
      ∀ u v : V, ∀ E : V → Prop,
        eventProb (fun ω : Ω => E (third u v ω)) = eventProb E)
    (hcover :
      ∀ u v : V, ∀ ω : Ω, u ≠ v → ¬ Consistent u v →
        commonNeighborEvent (offDiagonalRelation Consistent) u v (third u v ω) →
          ¬ Bad u v (third u v ω) →
            MvPolynomial.eval (spotPoint u v ω) (discrepancy u v) = 0)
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
    commonNeighborEvent (offDiagonalRelation Consistent) u v w ∧ ¬ Bad u v w
  apply almostTransitive_offDiagonalRelation_of_raw_bad_or_zero
    (Consistent := Consistent) Bad Zero
  · intro u v w _hne _hraw hcommon
    by_cases hbad : Bad u v w
    · exact Or.inl hbad
    · exact Or.inr ⟨hcommon, hbad⟩
  · exact hBad
  · intro u v hne hraw
    let ZeroW : V → Prop := fun w =>
      commonNeighborEvent (offDiagonalRelation Consistent) u v w ∧ ¬ Bad u v w
    have hspot :
        eventProb (fun ω : Ω => ZeroW (third u v ω)) ≤
          (d : ℝ) / (Fintype.card K : ℝ) := by
      exact
        eventProb_polynomial_spotting_failure_le_degree_div_card
          (point := spotPoint u v)
          (hpoint u v hne hraw)
          (fun ω : Ω => ZeroW (third u v ω))
          (discrepancy u v)
          (hdisc_ne u v hne hraw)
          (hdisc_deg u v hne hraw)
          (fun ω hω => hcover u v ω hne hraw hω.1 hω.2)
    simpa [Zero, ZeroW] using
      (by
        rw [hthird_uniform u v ZeroW] at hspot
        exact hspot)

end OffDiagonal

end

end
end PCP.MRLowDegree
