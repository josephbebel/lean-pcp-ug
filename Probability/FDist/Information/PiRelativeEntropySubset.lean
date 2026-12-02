import Probability.FDist.Information.PiRelativeEntropy

/-!
# Tensorization of conditioned products over a subset of coordinates

Let `E` be an event of positive probability under a product distribution `∏ᵢ κ i` on
`Fin n → α`. Summed over any finset `s` of coordinates, the total variation distances between the
coordinate marginals of the conditioned distribution and the `κ i` are at most
`√(|s| · log₂ (1 / Pr[E]))`. This is the subset form of the tensorization estimates in
`Probability.FDist.Information.PiRelativeEntropy`; it is used in the formalization of Rao's
parallel repetition theorem.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

/-- Product-conditioning total variation tensorization restricted to a coordinate finset `s`:
`∑_{i ∈ s} tv(law of xᵢ given E, κ i) ≤ √(|s| · log₂ (1 / Pr[E]))`.

The relative entropy bound runs over all coordinates; Pinsker's inequality and Cauchy–Schwarz are
applied only to the coordinates in `s`. -/
theorem conditioned_piFin_product_tv_sum_bound_finset_subset
    {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ}
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0)
    (s : Finset (Fin n)) :
    (∑ i : {i // i ∈ s},
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i.1) (κ i.1))
      ≤
        Real.sqrt
          ((Fintype.card {i // i ∈ s} : ℝ) *
            log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  let ν : Fin n → FDist α := fun i => ((FDist.pi κ).cond E hE).map fun xs => xs i
  let kl : Fin n → ℝ := fun i => relEnt (ν i) (κ i)
  have hsq :
      ∀ i : {i // i ∈ s},
        (FDist.tv (ν i.1) (κ i.1)) ^ 2 ≤ kl i.1 := by
    intro i
    exact pinsker_loose (ν i.1) (κ i.1) (conditioned_piFin_coord_ac κ E hE i.1)
  have hsum :=
    sum_le_sqrt_card_mul_sum_of_sq_le
      (f := fun i : {i // i ∈ s} => FDist.tv (ν i.1) (κ i.1))
      (e := fun i : {i // i ∈ s} => kl i.1)
      hsq
  have hkl_nonneg : ∀ i : Fin n, 0 ≤ kl i := by
    intro i
    exact relEnt_nonneg (ν i) (κ i) (conditioned_piFin_coord_ac κ E hE i)
  have hsubtype_sum :
      (∑ i : {i // i ∈ s}, kl i.1) = ∑ i ∈ s, kl i := by
    simpa using (Finset.sum_attach (s := s) (f := kl))
  have hsubset :
      (∑ i : {i // i ∈ s}, kl i.1) ≤ ∑ i : Fin n, kl i := by
    rw [hsubtype_sum]
    calc
      ∑ i ∈ s, kl i ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)), kl i := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by
            intro i _hi
            simp)
          (by
            intro i _huniv _his
            exact hkl_nonneg i)
      _ = ∑ i : Fin n, kl i := by
        simp
  have hKL :
      (∑ i : {i // i ∈ s}, kl i.1) ≤
        log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact le_trans hsubset (conditioned_piFin_coord_relEnt_sum_bound κ E hE)
  have hprod :
      (Fintype.card {i // i ∈ s} : ℝ) *
          (∑ i : {i // i ∈ s}, kl i.1) ≤
        (Fintype.card {i // i ∈ s} : ℝ) *
          log2 (((FDist.pi κ).prob E)⁻¹) := by
    exact mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg _)
  exact le_trans hsum (Real.sqrt_le_sqrt hprod)

end FDist

end

end Probability
