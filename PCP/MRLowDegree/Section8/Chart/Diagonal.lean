import PCP.MRLowDegree.Section8.BadEvents

/-!
# Diagonal pairs in the Section 8 bad-polynomial bound

Section 8 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, bounds
the probability that two sampled hyperplanes both succeed although they are not adjacent in the
consistency graph. The graph `plowDimFixedCoreSection8OffDiagonalRelation` is loopless, so a
nonedge `(i, j)` may have `i = j`, while the intersection geometry used for the bound applies only
to distinct hyperplanes. This file splits off the diagonal pairs, which have probability
`1 / |V|` for `V` the set of represented hyperplanes, and bounds the successful-nonedge event by
that loss plus the bounds for distinct nonedges.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k : ℕ}

omit [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F] [Fintype Fˣ] in
/-- A random ordered pair is diagonal with probability `1 / |V|`. -/
theorem eventProb_section8PairDiagonal_eq_inv_card
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] :
    eventProb (fun p : V × V => p.1 = p.2) =
      1 / (Fintype.card V : ℝ) := by
  classical
  rw [eventProb_prod_eq_avg_right]
  have hfiber :
      ∀ v : V,
        eventProb (fun w : V => v = w) =
          1 / (Fintype.card V : ℝ) := by
    intro v
    calc
      eventProb (fun w : V => v = w)
          = (((Finset.univ : Finset V).filter (fun w : V => v = w)).card : ℝ) /
              (Fintype.card V : ℝ) := by
            unfold eventProb Probability.avg
            have hsum :
                (∑ x : V,
                    @ite ℝ (v = x) (Classical.propDecidable (v = x)) 1 0) = 1 := by
              rw [Finset.sum_eq_single v]
              · simp
              · intro x _hx hxv
                have hvx : v ≠ x := fun h => hxv h.symm
                simp [hvx]
              · intro hv
                exact False.elim (hv (Finset.mem_univ v))
            have hfilter :
                ((Finset.univ : Finset V).filter (fun w : V => v = w)) = {v} := by
              ext x
              by_cases hx : x = v
              · subst x
                simp
              · have hvx : v ≠ x := fun h => hx h.symm
                simp [hx, hvx]
            rw [hsum, hfilter]
            simp
      _ = 1 / (Fintype.card V : ℝ) := by
            have hfilter :
                ((Finset.univ : Finset V).filter (fun w : V => v = w)) = {v} := by
              ext w
              by_cases h : w = v
              · subst h
                simp
              · have hvw : v ≠ w := fun hvw => h hvw.symm
                simp [h, hvw]
            simp [hfilter]
  unfold Probability.avg
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  simp [hfiber, Finset.sum_const, nsmul_eq_mul, hcard]

omit [DecidableEq F] [Fintype Fˣ] in
/--
In the Section 8 line sample, the two sampled hyperplanes coincide with probability at most
`1 / |V|`, where `V` is the index type of represented hyperplanes.
-/
theorem eventProb_plowDimFixedCoreSection8DiagonalPair_le_inv_card :
    eventProb (fun sample : PlowDimFixedCoreSection8LineSample K F k =>
        sample.2.1 = sample.2.2) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  exact
    eventProb_prod_le_of_right_fiber_bound
      (A := PlowDimFixedCoreSection8PairFiber K F k)
      (B :=
        PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)
      (E := fun sample : PlowDimFixedCoreSection8LineSample K F k =>
        sample.2.1 = sample.2.2)
      (fun _fiber => by
        rw [eventProb_section8PairDiagonal_eq_inv_card])

omit [DecidableEq F] [Fintype Fˣ] in
/--
Suppose that, for every distinct nonedge `(i, j)`, every fiber on which both hyperplanes succeed
lies in `Bad i j` or `Zero i j`, and these events have probabilities at most `β` and `ζ`. Then
the successful-nonedge event has probability at most `1 / |V| + (β + ζ)`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_zero
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad Zero :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    {β ζ : ℝ}
    (hβ_nonneg : 0 ≤ β) (hζ_nonneg : 0 ≤ ζ)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨ Zero i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hZero :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Zero i j) ≤ ζ) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) + (β + ζ) := by
  classical
  let : Nonempty (PlowDimRepresentedHyperplaneIndex K F k) :=
    plowDimRepresentedHyperplaneIndex_nonempty (K := K) (F := F) (k := k)
  let Diag : PlowDimFixedCoreSection8LineSample K F k → Prop :=
    fun sample => sample.2.1 = sample.2.2
  let Strict : PlowDimFixedCoreSection8LineSample K F k → Prop :=
    fun sample =>
      plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
        (K := K) (F := F) (k := k) B localPolynomial sample ∧
        sample.2.1 ≠ sample.2.2
  have hsplit :
      eventProb
          (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
            (K := K) (F := F) (k := k) B localPolynomial) ≤
        eventProb (fun sample => Diag sample ∨ Strict sample) := by
    apply eventProb_mono
    intro sample hsample
    by_cases hdiag : sample.2.1 = sample.2.2
    · exact Or.inl hdiag
    · exact Or.inr ⟨hsample, hdiag⟩
  have hor :
      eventProb (fun sample => Diag sample ∨ Strict sample) ≤
        eventProb Diag + eventProb Strict :=
    eventProb_or_le Diag Strict
  have hdiag :
      eventProb Diag ≤
        1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) := by
    simpa [Diag] using
      eventProb_plowDimFixedCoreSection8DiagonalPair_le_inv_card
        (K := K) (F := F) (k := k)
  have hstrict :
      eventProb Strict ≤ β + ζ := by
    apply eventProb_prod_le_of_left_fiber_bound
      (A := PlowDimFixedCoreSection8PairFiber K F k)
      (B :=
        PlowDimRepresentedHyperplaneIndex K F k ×
          PlowDimRepresentedHyperplaneIndex K F k)
      (E := Strict)
    intro pair
    by_cases hne : pair.1 ≠ pair.2
    · by_cases hnonedge :
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial pair.1 pair.2
      · have hmono :
            eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
                Strict (fiber, pair)) ≤
              eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
                Bad pair.1 pair.2 fiber ∨ Zero pair.1 pair.2 fiber) := by
          apply eventProb_mono
          intro fiber hfiber
          exact hcover pair.1 pair.2 hne hnonedge fiber hfiber.1.1
        have hbadzero :
            eventProb (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
              Bad pair.1 pair.2 fiber ∨ Zero pair.1 pair.2 fiber) ≤
            eventProb (Bad pair.1 pair.2) + eventProb (Zero pair.1 pair.2) :=
          eventProb_or_le (Bad pair.1 pair.2) (Zero pair.1 pair.2)
        exact hmono.trans (hbadzero.trans (by
          nlinarith [hBad pair.1 pair.2 hne hnonedge,
            hZero pair.1 pair.2 hne hnonedge]))
      · have hfalse :
            (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
                Strict (fiber, pair)) =
              fun _fiber : PlowDimFixedCoreSection8PairFiber K F k => False := by
          funext fiber
          apply propext
          constructor
          · intro hfiber
            exact hnonedge hfiber.1.2
          · intro h
            exact False.elim h
        rw [hfalse, eventProb_false]
        nlinarith
    · have hfalse :
          (fun fiber : PlowDimFixedCoreSection8PairFiber K F k =>
              Strict (fiber, pair)) =
            fun _fiber : PlowDimFixedCoreSection8PairFiber K F k => False := by
        funext fiber
        apply propext
        constructor
        · intro hfiber
          exact hne hfiber.2
        · intro h
          exact False.elim h
      rw [hfalse, eventProb_false]
      nlinarith
  linarith

omit [Fintype Fˣ] in
/--
The bound of
`eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_zero` with the
second event a Schwartz–Zippel spotting event: if, for every distinct nonedge `(i, j)`, the spot point is marginally dominated by the
uniform distribution and the discrepancy polynomial is nonzero of total degree at most `d`, the
successful-nonedge event has probability at most `1 / |V| + (β + d / |F|)`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_degree_div_card
    {n d : ℕ}
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    {β : ℝ}
    (hβ_nonneg : 0 ≤ β)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨
                plowDimFixedCoreSection8FiberSpottingZero
                  (K := K) (F := F) (k := k) spotPoint discrepancy i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ β)
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
        (β + (d : ℝ) / (Fintype.card F : ℝ)) := by
  have hcardF_pos : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hzero_nonneg : 0 ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
    exact div_nonneg (Nat.cast_nonneg d) (le_of_lt hcardF_pos)
  apply
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_zero
      (K := K) (F := F) (k := k)
      B localPolynomial Bad
      (plowDimFixedCoreSection8FiberSpottingZero
        (K := K) (F := F) (k := k) spotPoint discrepancy)
      hβ_nonneg hzero_nonneg hcover hBad
  intro i j hne hnonedge
  exact
    eventProb_plowDimFixedCoreSection8FiberSpottingZero_le_degree_div_card
      (K := K) (F := F) (k := k)
      spotPoint discrepancy
      (hpoint i j hne hnonedge)
      (hdisc_ne i j hne hnonedge)
      (hdisc_deg i j hne hnonedge)

omit [Fintype Fˣ] in
/--
The bound of
`eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_degree_div_card`
with `β = 1 / |K|`: the successful-nonedge event has probability at most
`1 / |V| + (1 / |K| + d / |F|)`.
-/
theorem eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_inv_card_add_degree_div_card
    {n d : ℕ}
    (B : ManifoldAmbient F (k + 1) → F)
    (localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin k) F)
    (Bad :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Prop)
    (spotPoint :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k →
          PlowDimFixedCoreSection8PairFiber K F k → Fin n → F)
    (discrepancy :
      PlowDimRepresentedHyperplaneIndex K F k →
        PlowDimRepresentedHyperplaneIndex K F k → MvPolynomial (Fin n) F)
    (hcover :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          ∀ fiber : PlowDimFixedCoreSection8PairFiber K F k,
            plowDimFixedCoreSection8FiberSuccess
              (K := K) (F := F) (k := k) B localPolynomial i j fiber →
              Bad i j fiber ∨
                plowDimFixedCoreSection8FiberSpottingZero
                  (K := K) (F := F) (k := k) spotPoint discrepancy i j fiber)
    (hBad :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          eventProb (Bad i j) ≤ 1 / (Fintype.card K : ℝ))
    (hpoint :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          PointMarginalDomination (spotPoint i j))
    (hdisc_ne :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          discrepancy i j ≠ 0)
    (hdisc_deg :
      ∀ i j : PlowDimRepresentedHyperplaneIndex K F k, i ≠ j →
        ¬ plowDimFixedCoreSection8OffDiagonalRelation
          (K := K) (F := F) (k := k) localPolynomial i j →
          (discrepancy i j).totalDegree ≤ d) :
    eventProb
        (plowDimFixedCoreSection8SuccessfulNonedgeBadPoly
          (K := K) (F := F) (k := k) B localPolynomial) ≤
      1 / (Fintype.card (PlowDimRepresentedHyperplaneIndex K F k) : ℝ) +
        (1 / (Fintype.card K : ℝ) + (d : ℝ) / (Fintype.card F : ℝ)) := by
  have hcardK_pos : 0 < (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  exact
    eventProb_plowDimFixedCoreSection8SuccessfulNonedgeBadPoly_le_diag_add_bad_add_degree_div_card
      (K := K) (F := F) (k := k)
      B localPolynomial Bad spotPoint discrepancy
      (by positivity)
      hcover hBad hpoint hdisc_ne hdisc_deg

end

end
end PCP.MRLowDegree
