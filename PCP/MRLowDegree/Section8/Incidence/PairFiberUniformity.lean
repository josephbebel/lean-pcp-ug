import PCP.MRLowDegree.Section8.FiniteGeometrySteps
import PCP.MRLowDegree.Section8.Canonical.SamplerCounting

/-!
# Conditional pair-fiber uniformity

This file supplies finite-probability lemmas for deterministic maps from
third hyperplanes to Section 8 pair fibers, in the formalization of Moshkovitz–Raz (MR),
*Sub-constant error low degree test of almost-linear size*.  The paper statement is the MR
Lemma 7.1 bad/nonbad incidence bound

  `Pr_{s₃ ∈ V} [s₃ is bad] ≤ 1/|ℍ| = 1/|K|`,

where a third vertex `s₃` is *bad* when it contains the codimension-2 flat `a`
or misses it.  That statement is formalized by the localized
incidence theorem `Section8.CoreA.almostTransitive_offDiagonalRelation`
(in `PCP.MRLowDegree.Section8.Spotting.SuccessCoverWired`), not through a deterministic
singleton-uniform map over all pair fibers.

## Relation to the paper

It is false that *every* common-neighbor-to-pair-fiber map `fiber` (an
unconstrained function) has a uniform pushforward
`eventProb (fun third => fiber third = pairFiber) ≤ 1/|pairFiber|`: a constant map
is a counterexample.  The uniformity has to come from the geometry of the map.

The exact-product and singleton-uniform deterministic statements below are
conditional sufficient conditions.  The theorem
`PlowDimFixedCoreSection8PairFiberUniformMap.total_card_eq_pairFiber_mul_floor`
shows that the singleton-uniform condition is too strong to hold in general:
summing the singleton bounds forces exact divisibility of the represented sampler
cardinality by the pair-fiber cardinality.
The paper's proof instead samples an incidence point on `s₃ ∩ a`, removes the bad
case, and applies Schwartz--Zippel to the localized nonbad point marginal.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n : ℕ}

/-! ## Cardinality bookkeeping -/

omit [Field K] [Field F] [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/-- The Section 8 line core `ManifoldDirection K (k+1) = Fin (k+1) → K` has
`(card K) ^ (k+1)` elements. -/
theorem card_plowDimFixedCoreSection8LineCore (k : ℕ) :
    Fintype.card (PlowDimFixedCoreSection8LineCore K k) =
      (Fintype.card K) ^ (k + 1) := by
  classical
  simp [PlowDimFixedCoreSection8LineCore, ManifoldDirection, Fintype.card_fin]

omit [Field K] [Field F] [Algebra K F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The Section 8 chart point space `ManifoldAmbient F k = Fin k → F` has
`(card F) ^ k` elements. -/
theorem card_manifoldAmbient (k : ℕ) :
    Fintype.card (ManifoldAmbient F k) = (Fintype.card F) ^ k := by
  classical
  simp [ManifoldAmbient, Fintype.card_fin]

omit [DecidableEq F] [Fintype Fˣ] in
/-- Exact cardinality of the Section 8 pair fiber: independent ambient line
direction in `K^(k+1)` times a chart point in `F^k`. -/
theorem card_plowDimFixedCoreSection8PairFiber (k : ℕ) :
    Fintype.card (PlowDimFixedCoreSection8PairFiber K F k) =
      (Fintype.card K) ^ (k + 1) * (Fintype.card F) ^ k := by
  classical
  show
    Fintype.card
        (PlowDimFixedCoreSection8LineCore K k × ManifoldAmbient F k) =
      (Fintype.card K) ^ (k + 1) * (Fintype.card F) ^ k
  rw [Fintype.card_prod,
    card_plowDimFixedCoreSection8LineCore (K := K) k,
    card_manifoldAmbient (F := F) k]

/-! ## Floor uniformity multiplicity (MR Prop 4.2) -/

omit [DecidableEq F] [Fintype Fˣ] in
/--
Floor uniformity multiplicity (MR Prop 4.2, lower-bound half).

There is a multiplicity `m` with `|pair-fibers| · m ≤ |V_rep|`, namely the floor
`|V_rep| / |pair-fibers|` (by `Nat.mul_div_le`).  The exact factorization
`|V_rep| = |pair-fibers| · T(k, k-1)` of Prop 4.2 is not needed:
the dominated-marginal argument only uses this lower bound.
-/
theorem exists_pairFiber_multiplicity :
    ∃ multiplicity : ℕ,
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) *
          multiplicity ≤
        Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) :=
  ⟨Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) /
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)),
    Nat.mul_div_le _ _⟩

/-! ## Conditional exact-product pair-fiber factorization

This section records a strong sufficient condition: if a sampler has an exact
product decomposition over pair fibers, then the first projection has uniform
singleton fibers and dominated marginal.  The proof of
`Section8.CoreA.almostTransitive_offDiagonalRelation` does not assume that such a global
product decomposition exists for raw represented frame indices.
-/

/--
Exact-product pair-fiber factorization (conditional sufficient data).

For a fixed off-diagonal nonedge `(i, j)`, the represented third-hyperplane
sampler `PlowDimRepresentedHyperplaneIndex K F (n+1)` factors as a Section 8
pair fiber times a residual `Multiplicity` of represented frames per affine
pair fiber:

  `V_rep  ≃  pair-fiber × multiplicity`.

The canonical pair-fiber map of this factorization is first projection.  This
structure is stronger than the
hypotheses of `Section8.CoreA.almostTransitive_offDiagonalRelation`.
-/
structure PlowDimFixedCoreSection8PairFiberFrameFactorization
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) where
  /-- The residual frame multiplicity per affine pair fiber (§7.2 ≈ |K|). -/
  Multiplicity : Type
  multiplicityFintype : Fintype Multiplicity
  /-- The represented-frame quotient over affine pair fibers (Prop 4.2). -/
  equiv :
    PlowDimRepresentedHyperplaneIndex K F (n + 1) ≃
      PlowDimFixedCoreSection8PairFiber K F (n + 1) × Multiplicity

namespace PlowDimFixedCoreSection8PairFiberFrameFactorization

variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}

/-- The canonical pair-fiber map: first projection of the frame factorization. -/
def fiber
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j) :
    PlowDimRepresentedHyperplaneIndex K F (n + 1) →
      PlowDimFixedCoreSection8PairFiber K F (n + 1) :=
  fun third => (P.equiv third).1

/-- The preimage of a fixed pair fiber is exactly the residual multiplicity. -/
def preimageEquivMultiplicity
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j)
    (pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)) :
    {third : PlowDimRepresentedHyperplaneIndex K F (n + 1) //
        P.fiber third = pairFiber} ≃
      P.Multiplicity := by
  classical
  letI := P.multiplicityFintype
  refine
    { toFun := fun third => (P.equiv third.1).2
      invFun := fun m => ⟨P.equiv.symm (pairFiber, m), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · simp [fiber]
  · intro third
    apply Subtype.ext
    apply P.equiv.injective
    have hfst : (P.equiv third.1).1 = pairFiber := third.2
    ext <;> simp [hfst]
  · intro m
    simp

omit [DecidableEq F] [Fintype Fˣ] in
/-- Exact total cardinality of the represented-frame sampler under the
factorization. -/
theorem total_card
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j) :
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) =
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) *
        @Fintype.card P.Multiplicity P.multiplicityFintype := by
  let := P.multiplicityFintype
  calc
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) =
        Fintype.card
          (PlowDimFixedCoreSection8PairFiber K F (n + 1) × P.Multiplicity) :=
          Fintype.card_congr P.equiv
    _ =
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) *
          Fintype.card P.Multiplicity := by
          rw [Fintype.card_prod]

omit [DecidableEq F] [Fintype Fˣ] in
/-- Each pair-fiber preimage has exactly the residual frame multiplicity. -/
theorem finiteFiberPreimageFinset_card_eq
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j)
    (pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)) :
    (finiteFiberPreimageFinset P.fiber pairFiber).card =
      @Fintype.card P.Multiplicity P.multiplicityFintype := by
  classical
  let := P.multiplicityFintype
  unfold finiteFiberPreimageFinset
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (P.preimageEquivMultiplicity pairFiber)

omit [DecidableEq F] [Fintype Fˣ] in
/--
The §7.2 uniform pushforward statement for the canonical map.

For the canonical pair-fiber map of the represented-frame factorization, every
fixed pair fiber is hit with probability *exactly* the uniform pair-fiber mass
`1/|pair-fibers|`, hence at most that mass.  This is the eq. (3) statement for
the geometric map (MR Prop 3.2/4.2); unlike the corresponding claim for an
arbitrary map, it follows from the factorization.
-/
theorem eventProb_fiber_singleton_le_inv_card
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j)
    (pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1)) :
    eventProb
        (fun third : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
          P.fiber third = pairFiber) ≤
      1 / (Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) : ℝ) := by
  classical
  let := P.multiplicityFintype
  -- The pushforward equals the uniform pair-fiber mass exactly, via the equiv.
  rw [eventProb_eq_card_subtype_div
    (fun third : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
      P.fiber third = pairFiber)]
  have hpre :
      Fintype.card
          {third : PlowDimRepresentedHyperplaneIndex K F (n + 1) //
            P.fiber third = pairFiber} =
        Fintype.card P.Multiplicity :=
    Fintype.card_congr (P.preimageEquivMultiplicity pairFiber)
  have htot :
      Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) =
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) *
          Fintype.card P.Multiplicity := P.total_card
  rw [hpre, htot]
  rw [one_div]
  by_cases hM : Fintype.card P.Multiplicity = 0
  · rw [hM]
    simp only [Nat.cast_zero, mul_zero, zero_div]
    positivity
  · by_cases hPF :
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) = 0
    · simp [hPF]
    · have hPF_pos : (0 : ℝ) <
          (Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hPF
      have hM_pos : (0 : ℝ) < (Fintype.card P.Multiplicity : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hM
      rw [Nat.cast_mul]
      rw [le_iff_lt_or_eq]
      right
      field_simp

omit [DecidableEq F] [Fintype Fˣ] in
/--
The dominated pair-fiber marginal for the canonical map.

The canonical pair-fiber map of the represented-frame factorization has
pushforward distribution dominated by the uniform pair-fiber distribution
(the `fiber_marginal` hypothesis of the Section 8 fiber-distribution bounds).
-/
theorem pointMarginalDomination_fiber
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j) :
    PointMarginalDomination P.fiber := by
  classical
  let := P.multiplicityFintype
  exact
    pointMarginalDomination_of_card_fiber_le_expected
      (sample := P.fiber)
      (N := @Fintype.card P.Multiplicity P.multiplicityFintype)
      P.total_card.ge
      (fun pairFiber => by
        rw [P.finiteFiberPreimageFinset_card_eq pairFiber])

omit [DecidableEq F] [Fintype Fˣ] in
/-- Cardinal form: each pair fiber receives exactly the frame multiplicity, so
in particular at most it. -/
theorem fiber_card_le_multiplicity
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorization
        (K := K) (F := F) (n := n) i j) :
    ∀ pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
      (finiteFiberPreimageFinset P.fiber pairFiber).card ≤
        @Fintype.card P.Multiplicity P.multiplicityFintype :=
  fun pairFiber => (P.finiteFiberPreimageFinset_card_eq pairFiber).le

end PlowDimFixedCoreSection8PairFiberFrameFactorization

/-! ## Frame-factorization family and the canonical counting family -/

/--
A represented-frame product factorization for every ordered pair of represented
hyperplanes.  This is a strong sufficient condition for uniformity;
`Section8.CoreA.almostTransitive_offDiagonalRelation` uses the weaker localized incidence
bound instead.
-/
abbrev PlowDimFixedCoreSection8PairFiberFrameFactorizationFamily :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    PlowDimFixedCoreSection8PairFiberFrameFactorization
      (K := K) (F := F) (n := n) i j

/--
The canonical pair-fiber map induced by a frame-factorization family: at each distinct
nonedge `(i, j)`, the first projection of the factorization of `(i, j)`.
-/
def plowDimFixedCoreSection8PairFiberCanonicalMap
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorizationFamily
        (K := K) (F := F) (n := n)) :
    PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
      (K := K) (F := F) (n := n) localPolynomial :=
  fun i j _hne _hnonedge => (P i j).fiber

omit [DecidableEq F] [Fintype Fˣ] in
/--
A frame-factorization family yields the
`PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily` for its induced
pair-fiber map, with multiplicity the cardinality of the residual `Multiplicity` type.
-/
def pairFiberCountingFamily_of_frameFactorizationFamily
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorizationFamily
        (K := K) (F := F) (n := n)) :
    PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
      (K := K) (F := F) (n := n) localPolynomial
      (plowDimFixedCoreSection8PairFiberCanonicalMap
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial) P) :=
  fun i j hne hnonedge =>
    { multiplicity := @Fintype.card (P i j).Multiplicity (P i j).multiplicityFintype
      total_card := by
        rw [(P i j).total_card]
      fiber_card_le := fun pairFiber =>
        (P i j).fiber_card_le_multiplicity (K := K) (F := F) (n := n) pairFiber }

omit [DecidableEq F] [Fintype Fˣ] in
/--
The pair-fiber map of a frame-factorization family has dominated pair-fiber
marginal at every distinct nonedge.
-/
theorem pointMarginalDomination_pairFiberCanonicalMap
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberFrameFactorizationFamily
        (K := K) (F := F) (n := n))
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PointMarginalDomination
      (plowDimFixedCoreSection8PairFiberCanonicalMap
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial) P
        i j hne hnonedge) :=
    (P i j).pointMarginalDomination_fiber (K := K) (F := F) (n := n)

/-! ## Conditional singleton-uniform deterministic maps -/

/--
A strong sufficient deterministic datum for one fixed ordered pair: a map from
the sampled third hyperplane to the Section 8 pair fiber, together with the
singleton bound `Pr[fiber = p] ≤ 1 / |pairFiber|`.

This is a sufficient condition, not the paper's statement.
The theorem `total_card_eq_pairFiber_mul_floor` below shows that such a datum
forces exact divisibility/equidistribution across all pair fibers.
-/
structure PlowDimFixedCoreSection8PairFiberUniformMap
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)) where
  /-- The deterministic pair-fiber map for the fixed ordered pair. -/
  fiber :
    PlowDimRepresentedHyperplaneIndex K F (n + 1) →
      PlowDimFixedCoreSection8PairFiber K F (n + 1)
  /-- Singleton-uniformity bound for every target pair fiber. -/
  singleton_uniform :
    ∀ pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
      eventProb (fun third : PlowDimRepresentedHyperplaneIndex K F (n + 1) =>
        fiber third = pairFiber) ≤
          1 / (Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) : ℝ)

namespace PlowDimFixedCoreSection8PairFiberUniformMap

variable {i j : PlowDimRepresentedHyperplaneIndex K F (n + 1)}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The singleton bound implies the full dominated pair-fiber marginal.
This is pure finite probability; no geometry remains in this step.
-/
theorem pointMarginalDomination
    (U :
      PlowDimFixedCoreSection8PairFiberUniformMap
        (K := K) (F := F) (n := n) i j) :
    PointMarginalDomination U.fiber := by
  have : Nonempty (PlowDimFixedCoreSection8PairFiber K F (n + 1)) := by
    infer_instance
  exact pointMarginalDomination_of_singleton_eventProb_le_uniform U.fiber U.singleton_uniform

omit [DecidableEq F] [Fintype Fˣ] in
/--
Singleton-uniformity is an exact-divisibility statement in disguise.

Summing the singleton bounds over all target pair fibers forces
`|third sampler| = |pairFiber| * (|third sampler| / |pairFiber|)`.  So the
existence of such a map is a strong assumption unless the affine-incidence count
proves exact uniform pushforward.
The MR §7.2 argument proceeds through an incidence sampler and a
bad/nonbad split, not an arbitrary deterministic map from third hyperplanes to
pair fibers.
-/
theorem total_card_eq_pairFiber_mul_floor
    (U :
      PlowDimFixedCoreSection8PairFiberUniformMap
        (K := K) (F := F) (n := n) i j) :
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) =
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) *
        (Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) /
          Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1))) := by
  classical
  have : Nonempty (PlowDimFixedCoreSection8PairFiber K F (n + 1)) := by
    infer_instance
  let N :=
    Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) /
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1))
  have hfiber :
      ∀ pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
        Fintype.card
            {third : PlowDimRepresentedHyperplaneIndex K F (n + 1) //
              U.fiber third = pairFiber} ≤ N := by
    intro pairFiber
    have hfinset :
        (finiteFiberPreimageFinset U.fiber pairFiber).card ≤ N := by
      simpa [N] using
        finiteFiberPreimageFinset_card_le_of_eventProb_fiber_le_inv_card
          (Point := PlowDimFixedCoreSection8PairFiber K F (n + 1))
          (sample := U.fiber) pairFiber (U.singleton_uniform pairFiber)
    unfold finiteFiberPreimageFinset at hfinset
    rw [← Fintype.card_subtype] at hfinset
    exact hfinset
  have hupper :
      Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) ≤
        Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) * N := by
    calc
      Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) =
          ∑ pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1),
            Fintype.card
              {third : PlowDimRepresentedHyperplaneIndex K F (n + 1) //
                U.fiber third = pairFiber} := by
            exact card_eq_sum_fiber_cards U.fiber
      _ ≤ ∑ _pairFiber : PlowDimFixedCoreSection8PairFiber K F (n + 1), N := by
            apply Finset.sum_le_sum
            intro pairFiber _hpairFiber
            exact hfiber pairFiber
      _ = Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) * N := by
            simp [Finset.sum_const]
  have hlower :
      Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1)) * N ≤
        Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) := by
    simp [N, Nat.mul_div_le]
  exact le_antisymm hupper hlower

end PlowDimFixedCoreSection8PairFiberUniformMap

/--
A singleton-uniform canonical pair-fiber map for every ordered pair of
represented hyperplanes.
-/
abbrev PlowDimFixedCoreSection8PairFiberUniformMapFamily :=
  ∀ i j : PlowDimRepresentedHyperplaneIndex K F (n + 1),
    PlowDimFixedCoreSection8PairFiberUniformMap
      (K := K) (F := F) (n := n) i j

/-- The canonical pair-fiber map induced by a singleton-uniform map family. -/
def plowDimFixedCoreSection8PairFiberUniformCanonicalMap
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n)) :
    PlowDimFixedCoreSection8CommonNeighborToPairFiberMap
      (K := K) (F := F) (n := n) localPolynomial :=
  fun i j _hne _hnonedge => (P i j).fiber

omit [DecidableEq F] [Fintype Fˣ] in
/--
A singleton-uniform map family yields the
`PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily` for its induced pair-fiber map,
with the floor multiplicity `|V_rep| / |pair-fibers|`.
-/
def pairFiberCountingFamily_of_uniformMapFamily
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n)) :
    PlowDimFixedCoreSection8CommonNeighborPairFiberCountingFamily
      (K := K) (F := F) (n := n) localPolynomial
      (plowDimFixedCoreSection8PairFiberUniformCanonicalMap
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial) P) :=
  fun i j hne hnonedge =>
    { multiplicity :=
        Fintype.card (PlowDimRepresentedHyperplaneIndex K F (n + 1)) /
          Fintype.card (PlowDimFixedCoreSection8PairFiber K F (n + 1))
      total_card := by
        exact Nat.mul_div_le _ _
      fiber_card_le := fun pairFiber => by
        have : Nonempty (PlowDimFixedCoreSection8PairFiber K F (n + 1)) := by
          infer_instance
        exact
          finiteFiberPreimageFinset_card_le_of_eventProb_fiber_le_inv_card
            (Point := PlowDimFixedCoreSection8PairFiber K F (n + 1))
            (sample := (P i j).fiber) pairFiber
            ((P i j).singleton_uniform pairFiber) }

omit [DecidableEq F] [Fintype Fˣ] in
/--
The canonical pair-fiber map of a singleton-uniform family has dominated
pair-fiber marginal at every distinct nonedge.
-/
theorem pointMarginalDomination_pairFiberUniformCanonicalMap
    {localPolynomial :
      PlowDimRepresentedHyperplaneIndex K F (n + 1) →
        MvPolynomial (Fin (n + 1)) F}
    (P :
      PlowDimFixedCoreSection8PairFiberUniformMapFamily
        (K := K) (F := F) (n := n))
    (i j : PlowDimRepresentedHyperplaneIndex K F (n + 1))
    (hne : i ≠ j)
    (hnonedge :
      ¬ plowDimFixedCoreSection8OffDiagonalRelation
        (K := K) (F := F) (k := n + 1) localPolynomial i j) :
    PointMarginalDomination
      (plowDimFixedCoreSection8PairFiberUniformCanonicalMap
        (K := K) (F := F) (n := n) (localPolynomial := localPolynomial) P
        i j hne hnonedge) :=
  (P i j).pointMarginalDomination (K := K) (F := F) (n := n)

end

end
end PCP.MRLowDegree
