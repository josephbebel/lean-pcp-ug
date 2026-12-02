import Probability.FDist.Information.PiRelativeEntropy

/-!
# Finite-index mixture tensorization

The conditioned-product theorem `conditioned_piFin_product_tv_sum_bound` in
`Probability.FDist.Information.PiRelativeEntropy` is indexed by `Fin n`, which suits inductive
proofs.  The estimates in Rao's parallel-repetition argument (Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*) often average over an arbitrary finite coordinate
set, such as the subtype of coordinates outside `S`.  This file states the mixture tensorization
bounds, combined with Cauchy--Schwarz, for an arbitrary finite index type `ι`.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {ι θ α : Type*} [Fintype ι] [Fintype θ] [Fintype α]

/-- Tensorization for a mixture of public fibers over an arbitrary finite coordinate type.

If every public fiber has coordinatewise TV budget bounded by
`sqrt (card ι * budget θ)`, then mixing the public fibers and revealing one coordinate keeps the
summed coordinate TV bounded by the square root of the averaged budget. -/
theorem mixed_coordinate_kernel_tv_sum_le_sqrt_budget_fintype
    (η : FDist θ)
    (K L : θ → ι → FDist α)
    (budget : θ → ℝ)
    (hbudget_nonneg : ∀ t, 0 ≤ budget t)
    (hfiber :
      ∀ t,
        (∑ i : ι, FDist.tv (K t i) (L t i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) * budget t)) :
    (∑ i : ι,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a)))
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
  classical
  let w : θ → ℝ := fun t => (η.p t : ℝ)
  have hw : ∀ t, 0 ≤ w t := fun t => NNReal.coe_nonneg _
  have hbind :
      ∀ i : ι,
        FDist.tv
          (η.bind fun t => (K t i).map fun a => (t, a))
          (η.bind fun t => (L t i).map fun a => (t, a))
          ≤ ∑ t, w t * FDist.tv (K t i) (L t i) := by
    intro i
    have hkernel :=
      FDist.tv_bind_kernels_le_sum_tv
        η
        (fun t => (K t i).map fun a => (t, a))
        (fun t => (L t i).map fun a => (t, a))
    have hmap :
        (∑ t,
          (η.p t : ℝ) *
            FDist.tv ((K t i).map fun a => (t, a)) ((L t i).map fun a => (t, a)))
          ≤ ∑ t, w t * FDist.tv (K t i) (L t i) := by
      refine Finset.sum_le_sum ?_
      intro t _ht
      exact mul_le_mul_of_nonneg_left
        (FDist.tv_map_le (K t i) (L t i) (fun a => (t, a)))
        (hw t)
    exact le_trans hkernel hmap
  have hsum_bind :
      (∑ i : ι,
        FDist.tv
          (η.bind fun t => (K t i).map fun a => (t, a))
          (η.bind fun t => (L t i).map fun a => (t, a)))
        ≤ ∑ t, w t * ∑ i : ι, FDist.tv (K t i) (L t i) := by
    calc
      (∑ i : ι,
        FDist.tv
          (η.bind fun t => (K t i).map fun a => (t, a))
          (η.bind fun t => (L t i).map fun a => (t, a)))
          ≤ ∑ i : ι, ∑ t, w t * FDist.tv (K t i) (L t i) := by
            exact Finset.sum_le_sum (by
              intro i _hi
              exact hbind i)
      _ = ∑ t, ∑ i : ι, w t * FDist.tv (K t i) (L t i) := by
            rw [Finset.sum_comm]
      _ = ∑ t, w t * ∑ i : ι, FDist.tv (K t i) (L t i) := by
            refine Finset.sum_congr rfl ?_
            intro t _ht
            rw [Finset.mul_sum]
  have hsum_sqrt :
      (∑ t, w t * ∑ i : ι, FDist.tv (K t i) (L t i))
        ≤ ∑ t, Real.sqrt (w t) *
          Real.sqrt (w t * ((Fintype.card ι : ℝ) * budget t)) := by
    refine Finset.sum_le_sum ?_
    intro t _ht
    calc
      w t * ∑ i : ι, FDist.tv (K t i) (L t i)
          ≤ w t * Real.sqrt ((Fintype.card ι : ℝ) * budget t) := by
            exact mul_le_mul_of_nonneg_left (hfiber t) (hw t)
      _ = Real.sqrt (w t) *
            Real.sqrt (w t * ((Fintype.card ι : ℝ) * budget t)) := by
            rw [Real.sqrt_mul (hw t) ((Fintype.card ι : ℝ) * budget t)]
            rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw t)]
  have hcauchy :
      (∑ t, Real.sqrt (w t) *
          Real.sqrt (w t * ((Fintype.card ι : ℝ) * budget t))) ≤
        Real.sqrt (∑ t, w t) *
          Real.sqrt (∑ t, w t * ((Fintype.card ι : ℝ) * budget t)) := by
    exact Real.sum_sqrt_mul_sqrt_le
      (s := (Finset.univ : Finset θ))
      (f := fun t => w t)
      (g := fun t => w t * ((Fintype.card ι : ℝ) * budget t))
      hw
      (by
        intro t
        exact mul_nonneg (hw t)
          (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (hbudget_nonneg t)))
  have hmass : (∑ t, w t) = 1 := by
    simpa [w] using η.sum_real_p_eq_one
  have hbudget_sum :
      (∑ t, w t * ((Fintype.card ι : ℝ) * budget t)) =
        (Fintype.card ι : ℝ) * ∑ t, w t * budget t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _ht
    ring
  calc
    (∑ i : ι,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a)))
        ≤ ∑ t, w t * ∑ i : ι, FDist.tv (K t i) (L t i) := hsum_bind
    _ ≤ ∑ t, Real.sqrt (w t) *
        Real.sqrt (w t * ((Fintype.card ι : ℝ) * budget t)) := hsum_sqrt
    _ ≤ Real.sqrt (∑ t, w t) *
        Real.sqrt (∑ t, w t * ((Fintype.card ι : ℝ) * budget t)) := hcauchy
    _ = Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
        rw [hmass, Real.sqrt_one, one_mul, hbudget_sum]

/-- Averaged finite-index mixture tensorization from an averaged budget bound. -/
theorem mixed_coordinate_kernel_tv_avg_le_of_budget_fintype
    (η : FDist θ)
    (K L : θ → ι → FDist α)
    (budget : θ → ℝ)
    (hbudget_nonneg : ∀ t, 0 ≤ budget t)
    (hfiber :
      ∀ t,
        (∑ i : ι, FDist.tv (K t i) (L t i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) * budget t))
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hbudget :
      (∑ t, (η.p t : ℝ) * budget t) ≤ β ^ 2 * (Fintype.card ι : ℝ)) :
    ((∑ i : ι,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let tvSum : ℝ :=
    ∑ i : ι,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a))
  have hsum :
      tvSum ≤
        Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
    simpa [tvSum] using
      FDist.mixed_coordinate_kernel_tv_sum_le_sqrt_budget_fintype
        η K L budget hbudget_nonneg hfiber
  have hbudget' :
      (Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t ≤
        (β * (Fintype.card ι : ℝ)) ^ 2 := by
    calc
      (Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t
          ≤ (Fintype.card ι : ℝ) *
              (β ^ 2 * (Fintype.card ι : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hbudget
              (Nat.cast_nonneg (Fintype.card ι))
      _ = (β * (Fintype.card ι : ℝ)) ^ 2 := by
            ring
  have hsqrt :
      Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) ≤
        β * (Fintype.card ι : ℝ) := by
    calc
      Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t)
          ≤ Real.sqrt ((β * (Fintype.card ι : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hbudget'
      _ = β * (Fintype.card ι : ℝ) := by
            exact Real.sqrt_sq
              (mul_nonneg hβ (Nat.cast_nonneg (Fintype.card ι)))
  have hcard_pos_nat : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_pos_nat
  have hsum_beta : tvSum ≤ β * (Fintype.card ι : ℝ) := le_trans hsum hsqrt
  calc
    tvSum / (Fintype.card ι : ℝ) ≤
        (β * (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) := by
      exact div_le_div_of_nonneg_right hsum_beta hcard_pos.le
    _ = β := by
      field_simp [ne_of_gt hcard_pos]

/-- Product-conditioning tensorization for a mixture of public fibers over an arbitrary finite
coordinate type. -/
theorem mixed_conditioned_pi_product_tv_sum_bound_fintype
    [DecidableEq ι]
    (η : FDist θ)
    (κ : θ → ι → FDist α)
    (E : θ → (ι → α) → Prop)
    [∀ t, DecidablePred (E t)]
    (hE : ∀ t, (FDist.pi (κ t)).probNNReal (E t) ≠ 0) :
    (∑ i : ι,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map
            fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a)))
      ≤
        Real.sqrt
          ((Fintype.card ι : ℝ) *
            ∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹)) := by
  classical
  let K : θ → ι → FDist α :=
    fun t i => ((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i
  let budget : θ → ℝ :=
    fun t => log2 (((FDist.pi (κ t)).prob (E t))⁻¹)
  have hbudget_nonneg : ∀ t, 0 ≤ budget t := by
    intro t
    exact FDist.log2_inv_prob_nonneg (FDist.pi (κ t)) (E t) (hE t)
  have hfiber :
      ∀ t,
        (∑ i : ι, FDist.tv (K t i) (κ t i)) ≤
          Real.sqrt ((Fintype.card ι : ℝ) * budget t) := by
    intro t
    exact FDist.conditioned_pi_product_tv_sum_bound_fintype (κ t) (E t) (hE t)
  have hmain :=
    mixed_coordinate_kernel_tv_sum_le_sqrt_budget_fintype
      (η := η) (K := K) (L := κ) (budget := budget)
      hbudget_nonneg hfiber
  simpa [K, budget] using hmain

/-- Averaged product-conditioning tensorization over an arbitrary finite coordinate type. -/
theorem mixed_conditioned_pi_product_tv_avg_le_of_budget_fintype
    [DecidableEq ι]
    (η : FDist θ)
    (κ : θ → ι → FDist α)
    (E : θ → (ι → α) → Prop)
    [∀ t, DecidablePred (E t)]
    (hE : ∀ t, (FDist.pi (κ t)).probNNReal (E t) ≠ 0)
    {β : ℝ}
    (hι : Fintype.card ι ≠ 0)
    (hβ : 0 ≤ β)
    (hbudget :
      (∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹)) ≤
        β ^ 2 * (Fintype.card ι : ℝ)) :
    ((∑ i : ι,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map
            fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a))) /
        (Fintype.card ι : ℝ)) ≤ β := by
  classical
  let budget : θ → ℝ :=
    fun t => log2 (((FDist.pi (κ t)).prob (E t))⁻¹)
  let tvSum : ℝ :=
    ∑ i : ι,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map
            fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a))
  have hsum :
      tvSum ≤
        Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
    simpa [tvSum, budget] using
      FDist.mixed_conditioned_pi_product_tv_sum_bound_fintype η κ E hE
  have hbudget' :
      (Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t ≤
        (β * (Fintype.card ι : ℝ)) ^ 2 := by
    calc
      (Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t
          ≤ (Fintype.card ι : ℝ) *
              (β ^ 2 * (Fintype.card ι : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hbudget
              (Nat.cast_nonneg (Fintype.card ι))
      _ = (β * (Fintype.card ι : ℝ)) ^ 2 := by
            ring
  have hsqrt :
      Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t) ≤
        β * (Fintype.card ι : ℝ) := by
    calc
      Real.sqrt ((Fintype.card ι : ℝ) * ∑ t, (η.p t : ℝ) * budget t)
          ≤ Real.sqrt ((β * (Fintype.card ι : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt hbudget'
      _ = β * (Fintype.card ι : ℝ) := by
            exact Real.sqrt_sq
              (mul_nonneg hβ (Nat.cast_nonneg (Fintype.card ι)))
  have hcard_pos_nat : 0 < Fintype.card ι := Nat.pos_of_ne_zero hι
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard_pos_nat
  have hsum_beta : tvSum ≤ β * (Fintype.card ι : ℝ) := le_trans hsum hsqrt
  calc
    tvSum / (Fintype.card ι : ℝ) ≤
        (β * (Fintype.card ι : ℝ)) / (Fintype.card ι : ℝ) := by
      exact div_le_div_of_nonneg_right hsum_beta hcard_pos.le
    _ = β := by
      field_simp [ne_of_gt hcard_pos]

end FDist

end

end Probability
