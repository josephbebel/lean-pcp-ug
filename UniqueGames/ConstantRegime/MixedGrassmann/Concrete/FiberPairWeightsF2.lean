import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberWeightsF2

/-!
# Component-facing concrete same-fiber weights

The canonical same-dual fiber sampler is dual-first: choose an observed dual image, then two
patches in that fiber.  The concrete component edge surface uses the lighter `LeftFiberPair` and
`RightFiberPair` records, which remember only the two patches and their same-dual proof.

This file supplies finite instances for those component-facing pair types and pushes the
dual-first distribution forward along `toFiberPair`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteFiberPairWeights :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteFiberPairWeights : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

namespace LeftFiberPair

instance instFintype (u : G.U) :
    Fintype (LeftFiberPair (G := G) (r := r) u) := by
  classical
  refine Fintype.ofInjective
    (fun p : LeftFiberPair (G := G) (r := r) u => (p.p₁, p.p₂))
    ?_
  intro p q h
  cases p
  cases q
  simp at h
  rcases h with ⟨rfl, rfl⟩
  congr

end LeftFiberPair

namespace RightFiberPair

instance instFintype (v : G.V) :
    Fintype (RightFiberPair (G := G) (r := r) v) := by
  classical
  refine Fintype.ofInjective
    (fun p : RightFiberPair (G := G) (r := r) v => (p.p₁, p.p₂))
    ?_
  intro p q h
  cases p
  cases q
  simp at h
  rcases h with ⟨rfl, rfl⟩
  congr

end RightFiberPair

namespace LeftInterPair

instance instFintype (u : G.U) :
    Fintype (LeftInterPair (G := G) (r := r) u) := by
  classical
  refine Fintype.ofInjective
    (fun p : LeftInterPair (G := G) (r := r) u => (p.p₁, p.p₂, p.span))
    ?_
  intro p q h
  cases p
  cases q
  simp at h
  rcases h with ⟨rfl, rfl, rfl⟩
  congr

end LeftInterPair

namespace RightInterPair

instance instFintype (v : G.V) :
    Fintype (RightInterPair (G := G) (r := r) v) := by
  classical
  refine Fintype.ofInjective
    (fun p : RightInterPair (G := G) (r := r) v => (p.p₁, p.p₂, p.span))
    ?_
  intro p q h
  cases p
  cases q
  simp at h
  rcases h with ⟨rfl, rfl, rfl⟩
  congr

end RightInterPair

/-- Push-forward of the canonical dual-first left fiber distribution to plain fiber pairs. -/
def leftFiberPairWeight {u : G.U}
    (p : LeftFiberPair (G := G) (r := r) u) : NNReal :=
  ∑ q : LeftFiberPairByDual (G := G) (r := r) u,
    if q.toFiberPair = p then
      leftFiberPairByDualWeight (G := G) (r := r) q
    else 0

/-- Push-forward of the canonical dual-first right fiber distribution to plain fiber pairs. -/
def rightFiberPairWeight {v : G.V}
    (p : RightFiberPair (G := G) (r := r) v) : NNReal :=
  ∑ q : RightFiberPairByDual (G := G) (r := r) v,
    if q.toFiberPair = p then
      rightFiberPairByDualWeight (G := G) (r := r) q
    else 0

theorem leftFiberPairWeight_sum_eq_one
    (u : G.U) [Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    (∑ p : LeftFiberPair (G := G) (r := r) u,
        (leftFiberPairWeight (G := G) (r := r) p : ℝ)) = 1 := by
  classical
  unfold leftFiberPairWeight
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [← leftFiberPairByDualWeight_sum_eq_one (G := G) (r := r) u]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [Finset.sum_eq_single (LeftFiberPairByDual.toFiberPair (G := G) (r := r) q)]
  · simp
  · intro p _hp hp
    have hneq :
        LeftFiberPairByDual.toFiberPair (G := G) (r := r) q ≠ p :=
      fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

theorem rightFiberPairWeight_sum_eq_one
    (v : G.V) [Nonempty (RightObservationPatch (G := G) (r := r) v)] :
    (∑ p : RightFiberPair (G := G) (r := r) v,
        (rightFiberPairWeight (G := G) (r := r) p : ℝ)) = 1 := by
  classical
  unfold rightFiberPairWeight
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [← rightFiberPairByDualWeight_sum_eq_one (G := G) (r := r) v]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [Finset.sum_eq_single (RightFiberPairByDual.toFiberPair (G := G) (r := r) q)]
  · simp
  · intro p _hp hp
    have hneq :
        RightFiberPairByDual.toFiberPair (G := G) (r := r) q ≠ p :=
      fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

theorem leftFiberPairAgreement_eq_byDualAgreement
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r) :
    leftFiberPairAgreement (G := G) (r := r) decoded
        (leftFiberPairWeight (G := G) (r := r)) =
      leftFiberPairByDualAgreement (G := G) (r := r) decoded
        (leftFiberPairByDualWeight (G := G) (r := r)) := by
  classical
  unfold leftFiberPairAgreement leftFiberPairByDualAgreement
    CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue leftFiberPairWeight
  simp_rw [NNReal.coe_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [Finset.sum_eq_single (LeftFiberPairByDual.toFiberPair (G := G) (r := r) q)]
  · simp
  · intro p _hp hp
    have hneq :
        LeftFiberPairByDual.toFiberPair (G := G) (r := r) q ≠ p :=
      fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

theorem rightFiberPairAgreement_eq_byDualAgreement
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r) :
    rightFiberPairAgreement (G := G) (r := r) decoded
        (rightFiberPairWeight (G := G) (r := r)) =
      rightFiberPairByDualAgreement (G := G) (r := r) decoded
        (rightFiberPairByDualWeight (G := G) (r := r)) := by
  classical
  unfold rightFiberPairAgreement rightFiberPairByDualAgreement
    CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue rightFiberPairWeight
  simp_rw [NNReal.coe_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _hq
  rw [Finset.sum_eq_single (RightFiberPairByDual.toFiberPair (G := G) (r := r) q)]
  · simp
  · intro p _hp hp
    have hneq :
        RightFiberPairByDual.toFiberPair (G := G) (r := r) q ≠ p :=
      fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

/-- Component-facing left same-fiber base distribution, averaged uniformly over left vertices. -/
def leftFiberBasePairWeight
    (e : Σ u : G.U, LeftFiberPair (G := G) (r := r) u) : NNReal :=
  uniformObservationWeight e.1 * leftFiberPairWeight (G := G) (r := r) e.2

/-- Component-facing right same-fiber base distribution, averaged uniformly over right vertices. -/
def rightFiberBasePairWeight
    (e : Σ v : G.V, RightFiberPair (G := G) (r := r) v) : NNReal :=
  uniformObservationWeight e.1 * rightFiberPairWeight (G := G) (r := r) e.2

theorem leftFiberBasePairWeight_sum_eq_one
    [Nonempty G.U]
    [∀ u : G.U, Nonempty (LeftObservationPatch (G := G) (r := r) u)] :
    (∑ e : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u),
        (leftFiberBasePairWeight (G := G) (r := r) e : ℝ)) = 1 := by
  classical
  unfold leftFiberBasePairWeight
  rw [Fintype.sum_sigma]
  conv_rhs =>
    rw [← uniformObservationWeight_sum_eq_one (Patch := G.U)]
  apply Finset.sum_congr rfl
  intro u _hu
  calc
    ∑ p : LeftFiberPair (G := G) (r := r) u,
        ((uniformObservationWeight u * leftFiberPairWeight (G := G) (r := r) p :
          NNReal) : ℝ)
        =
      (uniformObservationWeight u : ℝ) *
        ∑ p : LeftFiberPair (G := G) (r := r) u,
          (leftFiberPairWeight (G := G) (r := r) p : ℝ) := by
        simp [NNReal.coe_mul, Finset.mul_sum]
    _ = (uniformObservationWeight u : ℝ) := by
        rw [leftFiberPairWeight_sum_eq_one (G := G) (r := r) u]
        ring

theorem rightFiberBasePairWeight_sum_eq_one
    [Nonempty G.V]
    [∀ v : G.V, Nonempty (RightObservationPatch (G := G) (r := r) v)] :
    (∑ e : (Σ v : G.V, RightFiberPair (G := G) (r := r) v),
        (rightFiberBasePairWeight (G := G) (r := r) e : ℝ)) = 1 := by
  classical
  unfold rightFiberBasePairWeight
  rw [Fintype.sum_sigma]
  conv_rhs =>
    rw [← uniformObservationWeight_sum_eq_one (Patch := G.V)]
  apply Finset.sum_congr rfl
  intro v _hv
  calc
    ∑ p : RightFiberPair (G := G) (r := r) v,
        ((uniformObservationWeight v * rightFiberPairWeight (G := G) (r := r) p :
          NNReal) : ℝ)
        =
      (uniformObservationWeight v : ℝ) *
        ∑ p : RightFiberPair (G := G) (r := r) v,
          (rightFiberPairWeight (G := G) (r := r) p : ℝ) := by
        simp [NNReal.coe_mul, Finset.mul_sum]
    _ = (uniformObservationWeight v : ℝ) := by
        rw [rightFiberPairWeight_sum_eq_one (G := G) (r := r) v]
        ring

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
