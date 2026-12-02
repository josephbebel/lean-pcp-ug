import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.FiberPairWeightsF2

/-!
# Vertex-averaged concrete inter/fiber base weights

The concrete component games consume base distributions on sigma types
`Σ u, LeftInterPair u`, `Σ u, LeftFiberPair u`, and their right-side analogues.  The same-fiber
base weights are defined in `ConcreteFiberPairWeightsF2`; this file adds the matching inter base
weights and proves the generic vertex-averaging identities used by the decoded split route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteBaseWeights :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteBaseWeights : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- Vertex-averaged left inter-pair base distribution from per-vertex inter distributions. -/
def leftInterBasePairWeight
    (localWeight : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → NNReal)
    (e : Σ u : G.U, LeftInterPair (G := G) (r := r) u) : NNReal :=
  uniformObservationWeight e.1 * localWeight e.1 e.2

/-- Vertex-averaged right inter-pair base distribution from per-vertex inter distributions. -/
def rightInterBasePairWeight
    (localWeight : ∀ v : G.V, RightInterPair (G := G) (r := r) v → NNReal)
    (e : Σ v : G.V, RightInterPair (G := G) (r := r) v) : NNReal :=
  uniformObservationWeight e.1 * localWeight e.1 e.2

theorem leftInterBasePairWeight_sum_eq_one
    [Nonempty G.U]
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    (localWeight : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → NNReal)
    (hlocal :
      ∀ u : G.U,
        (∑ p : LeftInterPair (G := G) (r := r) u, (localWeight u p : ℝ)) = 1) :
    (∑ e : (Σ u : G.U, LeftInterPair (G := G) (r := r) u),
        (leftInterBasePairWeight (G := G) (r := r) localWeight e : ℝ)) = 1 := by
  classical
  unfold leftInterBasePairWeight
  rw [Fintype.sum_sigma]
  conv_rhs =>
    rw [← uniformObservationWeight_sum_eq_one (Patch := G.U)]
  apply Finset.sum_congr rfl
  intro u _hu
  calc
    (∑ p : LeftInterPair (G := G) (r := r) u,
        ((uniformObservationWeight u * localWeight u p : NNReal) : ℝ))
        =
      (uniformObservationWeight u : ℝ) *
        ∑ p : LeftInterPair (G := G) (r := r) u, (localWeight u p : ℝ) := by
        simp [NNReal.coe_mul, Finset.mul_sum]
    _ = (uniformObservationWeight u : ℝ) := by
        rw [hlocal u]
        ring

theorem rightInterBasePairWeight_sum_eq_one
    [Nonempty G.V]
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    (localWeight : ∀ v : G.V, RightInterPair (G := G) (r := r) v → NNReal)
    (hlocal :
      ∀ v : G.V,
        (∑ p : RightInterPair (G := G) (r := r) v, (localWeight v p : ℝ)) = 1) :
    (∑ e : (Σ v : G.V, RightInterPair (G := G) (r := r) v),
        (rightInterBasePairWeight (G := G) (r := r) localWeight e : ℝ)) = 1 := by
  classical
  unfold rightInterBasePairWeight
  rw [Fintype.sum_sigma]
  conv_rhs =>
    rw [← uniformObservationWeight_sum_eq_one (Patch := G.V)]
  apply Finset.sum_congr rfl
  intro v _hv
  calc
    (∑ p : RightInterPair (G := G) (r := r) v,
        ((uniformObservationWeight v * localWeight v p : NNReal) : ℝ))
        =
      (uniformObservationWeight v : ℝ) *
        ∑ p : RightInterPair (G := G) (r := r) v, (localWeight v p : ℝ) := by
        simp [NNReal.coe_mul, Finset.mul_sum]
    _ = (uniformObservationWeight v : ℝ) := by
        rw [hlocal v]
        ring

theorem leftInterBaseWeightedValue_eq_vertexAverage
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    (localWeight : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → NNReal)
    (localValue : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → ℝ) :
    CompatibleEdgeMass.weightedValue
        (leftInterBasePairWeight (G := G) (r := r) localWeight)
        (fun e : Σ u : G.U, LeftInterPair (G := G) (r := r) u =>
          localValue e.1 e.2) =
      ∑ u : G.U, (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedValue (localWeight u) (localValue u) := by
  classical
  unfold CompatibleEdgeMass.weightedValue leftInterBasePairWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  simp [NNReal.coe_mul]
  ring

theorem rightInterBaseWeightedValue_eq_vertexAverage
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    (localWeight : ∀ v : G.V, RightInterPair (G := G) (r := r) v → NNReal)
    (localValue : ∀ v : G.V, RightInterPair (G := G) (r := r) v → ℝ) :
    CompatibleEdgeMass.weightedValue
        (rightInterBasePairWeight (G := G) (r := r) localWeight)
        (fun e : Σ v : G.V, RightInterPair (G := G) (r := r) v =>
          localValue e.1 e.2) =
      ∑ v : G.V, (uniformObservationWeight v : ℝ) *
        CompatibleEdgeMass.weightedValue (localWeight v) (localValue v) := by
  classical
  unfold CompatibleEdgeMass.weightedValue rightInterBasePairWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  simp [NNReal.coe_mul]
  ring

theorem leftFiberBaseWeightedValue_eq_vertexAverage
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (localValue : ∀ u : G.U, LeftFiberPair (G := G) (r := r) u → ℝ) :
    CompatibleEdgeMass.weightedValue
        (leftFiberBasePairWeight (G := G) (r := r))
        (fun e : Σ u : G.U, LeftFiberPair (G := G) (r := r) u =>
          localValue e.1 e.2) =
      ∑ u : G.U, (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedValue
          (leftFiberPairWeight (G := G) (r := r)) (localValue u) := by
  classical
  unfold CompatibleEdgeMass.weightedValue leftFiberBasePairWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  simp [NNReal.coe_mul]
  ring

theorem rightFiberBaseWeightedValue_eq_vertexAverage
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (localValue : ∀ v : G.V, RightFiberPair (G := G) (r := r) v → ℝ) :
    CompatibleEdgeMass.weightedValue
        (rightFiberBasePairWeight (G := G) (r := r))
        (fun e : Σ v : G.V, RightFiberPair (G := G) (r := r) v =>
          localValue e.1 e.2) =
      ∑ v : G.V, (uniformObservationWeight v : ℝ) *
        CompatibleEdgeMass.weightedValue
          (rightFiberPairWeight (G := G) (r := r)) (localValue v) := by
  classical
  unfold CompatibleEdgeMass.weightedValue rightFiberBasePairWeight
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _hv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _hp
  simp [NNReal.coe_mul]
  ring

theorem leftInterBaseWeightedMass_eq_vertexAverage
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    (localWeight : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → NNReal)
    (pred : ∀ u : G.U, LeftInterPair (G := G) (r := r) u → Prop)
    [∀ u : G.U, DecidablePred (pred u)] :
    CompatibleEdgeMass.weightedMass
        (leftInterBasePairWeight (G := G) (r := r) localWeight)
        (fun e : Σ u : G.U, LeftInterPair (G := G) (r := r) u =>
          pred e.1 e.2) =
      ∑ u : G.U, (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedMass (localWeight u) (pred u) := by
  unfold CompatibleEdgeMass.weightedMass
  exact leftInterBaseWeightedValue_eq_vertexAverage
    (G := G) (r := r) localWeight
    (fun u p => if pred u p then (1 : ℝ) else 0)

theorem rightInterBaseWeightedMass_eq_vertexAverage
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    (localWeight : ∀ v : G.V, RightInterPair (G := G) (r := r) v → NNReal)
    (pred : ∀ v : G.V, RightInterPair (G := G) (r := r) v → Prop)
    [∀ v : G.V, DecidablePred (pred v)] :
    CompatibleEdgeMass.weightedMass
        (rightInterBasePairWeight (G := G) (r := r) localWeight)
        (fun e : Σ v : G.V, RightInterPair (G := G) (r := r) v =>
          pred e.1 e.2) =
      ∑ v : G.V, (uniformObservationWeight v : ℝ) *
        CompatibleEdgeMass.weightedMass (localWeight v) (pred v) := by
  unfold CompatibleEdgeMass.weightedMass
  exact rightInterBaseWeightedValue_eq_vertexAverage
    (G := G) (r := r) localWeight
    (fun v p => if pred v p then (1 : ℝ) else 0)

theorem leftFiberBaseWeightedMass_eq_vertexAverage
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (pred : ∀ u : G.U, LeftFiberPair (G := G) (r := r) u → Prop)
    [∀ u : G.U, DecidablePred (pred u)] :
    CompatibleEdgeMass.weightedMass
        (leftFiberBasePairWeight (G := G) (r := r))
        (fun e : Σ u : G.U, LeftFiberPair (G := G) (r := r) u =>
          pred e.1 e.2) =
      ∑ u : G.U, (uniformObservationWeight u : ℝ) *
        CompatibleEdgeMass.weightedMass
          (leftFiberPairWeight (G := G) (r := r)) (pred u) := by
  unfold CompatibleEdgeMass.weightedMass
  exact leftFiberBaseWeightedValue_eq_vertexAverage
    (G := G) (r := r)
    (fun u p => if pred u p then (1 : ℝ) else 0)

theorem rightFiberBaseWeightedMass_eq_vertexAverage
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (pred : ∀ v : G.V, RightFiberPair (G := G) (r := r) v → Prop)
    [∀ v : G.V, DecidablePred (pred v)] :
    CompatibleEdgeMass.weightedMass
        (rightFiberBasePairWeight (G := G) (r := r))
        (fun e : Σ v : G.V, RightFiberPair (G := G) (r := r) v =>
          pred e.1 e.2) =
      ∑ v : G.V, (uniformObservationWeight v : ℝ) *
        CompatibleEdgeMass.weightedMass
          (rightFiberPairWeight (G := G) (r := r)) (pred v) := by
  unfold CompatibleEdgeMass.weightedMass
  exact rightFiberBaseWeightedValue_eq_vertexAverage
    (G := G) (r := r)
    (fun v p => if pred v p then (1 : ℝ) else 0)

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
