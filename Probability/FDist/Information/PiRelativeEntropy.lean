import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Probability.FDist.Equiv
import Probability.FDist.Pi.Basic
import Probability.FDist.Information.RelativeEntropy

/-!
# Relative entropy for coordinatewise finite products

This file extends relative-entropy tensorization from iid products to products `FDist.pi κ` whose
coordinate laws `κ i` vary with the coordinate. For an event `E` of positive probability, the sum
over coordinates of the relative entropies between the coordinate marginals of the product
conditioned on `E` and the `κ i` is at most `log₂ (1 / Pr[E])`
(`conditioned_piFin_coord_relEnt_sum_bound`); with Pinsker's inequality and Cauchy–Schwarz, the sum
of the total variation distances is at most `√(n · log₂ (1 / Pr[E]))`
(`conditioned_piFin_product_tv_sum_bound`). The last part of the file proves the same bounds for
mixtures over a parameter `t`, where the product and the event depend on `t`.

In Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, the coordinates are
independent once some shared data `t` is fixed, but their laws depend on `t`; this is the shape
these estimates are stated for.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

/-- Weighted Jensen inequality for `log₂ (1 / z)`: for weights `w` summing to one and `z > 0`,
`∑ w i · log₂ (1 / z i) ≤ log₂ (∑ w i / z i)`.

This is the numerical step in the relative entropy bound of Rao's Corollary 26: an average of
logarithmic conditioning costs is at most the logarithm of the average inverse probability. -/
theorem weighted_log2_inv_le_log2_sum_weighted_inv
    {ι : Type*} [Fintype ι]
    (w z : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hwsum : (∑ i, w i) = 1)
    (hz : ∀ i, 0 < z i) :
    (∑ i, w i * log2 ((z i)⁻¹)) ≤ log2 (∑ i, w i * (z i)⁻¹) := by
  have hlog :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := (Finset.univ : Finset ι))
      (w := w)
      (p := fun i => (z i)⁻¹)
      (by
        intro i _hi
        exact hw i)
      (by simpa using hwsum)
      (by
        intro i _hi
        exact Set.mem_Ioi.mpr (inv_pos.mpr (hz i)))
  unfold log2
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul :
      (∑ i, w i * Real.log ((z i)⁻¹)) / Real.log 2 ≤
        Real.log (∑ i, w i * (z i)⁻¹) / Real.log 2 := by
    exact div_le_div_of_nonneg_right (by simpa [smul_eq_mul] using hlog) hlog2pos.le
  calc
    (∑ i, w i * (Real.log ((z i)⁻¹) / Real.log 2)) =
        (∑ i, w i * Real.log ((z i)⁻¹)) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _hi
      ring
    _ ≤ Real.log (∑ i, w i * (z i)⁻¹) / Real.log 2 := hmul

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Splitting the last coordinate of a coordinatewise product over `Fin (n + 1)` gives the
product of the initial coordinatewise product and the last coordinate. -/
theorem piFin_succ_map_init_last
    (κ : Fin (n + 1) → FDist α) :
    (FDist.pi κ).map
        (fun xs : Fin (n + 1) → α =>
          (fun i : Fin n => xs i.castSucc, xs (Fin.last n))) =
      (FDist.pi (fun i : Fin n => κ i.castSucc)).prod (κ (Fin.last n)) := by
  classical
  apply FDist.ext
  intro z
  rw [FDist.map_apply, FDist.prod_apply]
  unfold FDist.probNNReal
  rw [Finset.sum_eq_single (FDist.finSnoc z.1 z.2)]
  · rw [FDist.pi_apply, FDist.pi_apply]
    rw [Fin.prod_univ_castSucc]
    simp [FDist.finSnoc]
  · intro ys _hys hys
    have hneq :
        (fun xs : Fin (n + 1) → α =>
            (fun i : Fin n => xs i.castSucc, xs (Fin.last n))) ys ≠ z := by
      intro hp
      apply hys
      funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simpa [FDist.finSnoc] using (Prod.ext_iff.mp hp).2
      · simpa [FDist.finSnoc] using congrFun (Prod.ext_iff.mp hp).1 i
    simp [hneq]
  · intro hmem
    simp at hmem

omit [DecidableEq α] in
/-- A positive mass under a coordinatewise product has positive mass under every coordinate
kernel at the corresponding coordinate value. -/
theorem piFin_coord_ne_zero_of_pi_ne_zero
    (κ : Fin n → FDist α) {xs : Fin n → α}
    (hxs : (FDist.pi κ).p xs ≠ 0) (i : Fin n) :
    (κ i).p (xs i) ≠ 0 := by
  classical
  rw [FDist.pi_apply] at hxs
  exact Finset.prod_ne_zero_iff.mp hxs i (Finset.mem_univ i)

/-- A distribution absolutely continuous with respect to a coordinatewise product has coordinate
marginals absolutely continuous with respect to the corresponding coordinate kernels. -/
theorem piFin_coord_ac
    (κ : Fin n → FDist α) (ν : FDist (Fin n → α))
    (hac : ∀ xs, ν.p xs ≠ 0 → (FDist.pi κ).p xs ≠ 0)
    (i : Fin n) :
    ∀ a, (ν.map fun xs => xs i).p a ≠ 0 → (κ i).p a ≠ 0 := by
  classical
  intro a hν hκ
  have hνsum : ν.probNNReal (fun xs => xs i = a) ≠ 0 := by
    simpa [FDist.map_apply] using hν
  have hzero :
      ν.probNNReal (fun xs => xs i = a) = 0 := by
    unfold probNNReal
    apply Finset.sum_eq_zero
    intro xs _hxs
    by_cases hxia : xs i = a
    · have hνxs : ν.p xs = 0 := by
        by_contra hpos
        have hprod := hac xs hpos
        have hcoord := piFin_coord_ne_zero_of_pi_ne_zero κ hprod i
        exact hcoord (by simpa [hxia] using hκ)
      simp [hxia, hνxs]
    · simp [hxia]
  exact hνsum hzero

/-- Tensorization of relative entropy against a coordinatewise product: if `ν` is absolutely
continuous with respect to `FDist.pi κ`, the sum over coordinates of the relative entropies of
the marginals of `ν` against `κ i` is at most the relative entropy of `ν` against the product. -/
theorem relEnt_piFin_marginals_sum_le
    (κ : Fin n → FDist α) (ν : FDist (Fin n → α))
    (hac : ∀ xs, ν.p xs ≠ 0 → (FDist.pi κ).p xs ≠ 0) :
    (∑ i : Fin n, relEnt (ν.map fun xs => xs i) (κ i)) ≤
      relEnt ν (FDist.pi κ) := by
  induction n with
  | zero =>
      simp
      exact relEnt_nonneg ν (FDist.pi κ) hac
  | succ n ih =>
      let φ : (Fin (n + 1) → α) → (Fin n → α) × α :=
        fun xs => (fun i : Fin n => xs i.castSucc, xs (Fin.last n))
      let νsplit : FDist ((Fin n → α) × α) := ν.map φ
      let κinit : Fin n → FDist α := fun i => κ i.castSucc
      let κlast : FDist α := κ (Fin.last n)
      have hbase_split :
          (FDist.pi κ).map φ = (FDist.pi κinit).prod κlast := by
        simpa [φ, κinit, κlast] using FDist.piFin_succ_map_init_last κ
      have hac_split :
          ∀ z, νsplit.p z ≠ 0 → ((FDist.pi κinit).prod κlast).p z ≠ 0 := by
        have hmap := map_ac ν (FDist.pi κ) hac φ
        intro z hz
        have hzbase := hmap z hz
        rw [hbase_split] at hzbase
        exact hzbase
      have hac_init :
          ∀ xs, ((νsplit.map Prod.fst).p xs) ≠ 0 → (FDist.pi κinit).p xs ≠ 0 := by
        have hmap := map_ac νsplit ((FDist.pi κinit).prod κlast) hac_split Prod.fst
        intro xs hxs
        have hxbase := hmap xs hxs
        simpa using hxbase
      have hih := ih κinit (νsplit.map Prod.fst) hac_init
      have hprod := relEnt_prod_marginals_sum_le νsplit (FDist.pi κinit) κlast hac_split
      have hsplit_le :
          relEnt νsplit ((FDist.pi κinit).prod κlast) ≤
            relEnt ν (FDist.pi κ) := by
        have hmap := relEnt_map_le ν (FDist.pi κ) hac φ
        simpa [νsplit, hbase_split] using hmap
      have hcast : ∀ i : Fin n,
          ν.map (fun xs : Fin (n + 1) → α => xs i.castSucc) =
            (νsplit.map Prod.fst).map (fun xs : Fin n → α => xs i) := by
        intro i
        dsimp [νsplit, φ]
        rw [FDist.map_map, FDist.map_map]
      have hlast :
          ν.map (fun xs : Fin (n + 1) → α => xs (Fin.last n)) =
            νsplit.map Prod.snd := by
        dsimp [νsplit, φ]
        rw [FDist.map_map]
      have hsum :
          (∑ i : Fin (n + 1), relEnt (ν.map fun xs => xs i) (κ i)) =
            (∑ i : Fin n,
                relEnt ((νsplit.map Prod.fst).map fun xs => xs i) (κinit i)) +
              relEnt (νsplit.map Prod.snd) κlast := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [hcast i]
        · rw [hlast]
      calc
        (∑ i : Fin (n + 1), relEnt (ν.map fun xs => xs i) (κ i))
            =
          (∑ i : Fin n, relEnt ((νsplit.map Prod.fst).map fun xs => xs i) (κinit i)) +
            relEnt (νsplit.map Prod.snd) κlast := hsum
        _ ≤ relEnt (νsplit.map Prod.fst) (FDist.pi κinit) +
              relEnt (νsplit.map Prod.snd) κlast := by
            exact add_le_add hih (le_refl _)
        _ ≤ relEnt νsplit ((FDist.pi κinit).prod κlast) := hprod
        _ ≤ relEnt ν (FDist.pi κ) := hsplit_le

/-- Coordinate marginals of a conditioned coordinatewise product remain absolutely continuous
with respect to the corresponding coordinate kernels. -/
theorem conditioned_piFin_coord_ac
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0)
    (i : Fin n) :
    ∀ a,
      (((FDist.pi κ).cond E hE).map fun xs => xs i).p a ≠ 0 →
        (κ i).p a ≠ 0 := by
  exact piFin_coord_ac κ ((FDist.pi κ).cond E hE)
    (cond_ac (FDist.pi κ) E hE) i

/-- For an event `E` of positive probability under a coordinatewise product, the sum over
coordinates of the relative entropies of the conditioned coordinate marginals against `κ i` is at
most `log₂ (1 / Pr[E])`. -/
theorem conditioned_piFin_coord_relEnt_sum_bound
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0) :
    (∑ i : Fin n,
      relEnt (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i))
      ≤ log2 (((FDist.pi κ).prob E)⁻¹) := by
  have hsum := relEnt_piFin_marginals_sum_le κ ((FDist.pi κ).cond E hE)
    (cond_ac (FDist.pi κ) E hE)
  simpa [relEnt_cond_eq_log_inv] using hsum

/-- Pinsker's inequality and Cauchy–Schwarz turn the bound `log₂ (1 / Pr[E])` on the sum of
coordinate relative entropies into the bound `√(n · log₂ (1 / Pr[E]))` on the sum of coordinate
total variation distances. -/
theorem conditioned_piFin_product_tv_sum_bound_of_relEnt_sum_bound
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0)
    (hKL :
      (∑ i : Fin n,
        relEnt (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i))
        ≤ log2 (((FDist.pi κ).prob E)⁻¹)) :
    (∑ i : Fin n,
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i))
      ≤ Real.sqrt ((n : ℝ) * log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  let ν : Fin n → FDist α := fun i => ((FDist.pi κ).cond E hE).map fun xs => xs i
  have hsq : ∀ i : Fin n, (FDist.tv (ν i) (κ i)) ^ 2 ≤ relEnt (ν i) (κ i) := by
    intro i
    exact pinsker_loose (ν i) (κ i) (conditioned_piFin_coord_ac κ E hE i)
  have hsum := sum_le_sqrt_card_mul_sum_of_sq_le
    (f := fun i : Fin n => FDist.tv (ν i) (κ i))
    (e := fun i : Fin n => relEnt (ν i) (κ i))
    hsq
  have hprod :
      (Fintype.card (Fin n) : ℝ) * (∑ i : Fin n, relEnt (ν i) (κ i)) ≤
        (n : ℝ) * log2 (((FDist.pi κ).prob E)⁻¹) := by
    simp only [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg n)
  exact le_trans hsum (Real.sqrt_le_sqrt hprod)

/-- Product-conditioning total variation estimate for coordinatewise products: the coordinate
marginals of `FDist.pi κ` conditioned on `E` satisfy
`∑ i, tv(law of xᵢ given E, κ i) ≤ √(n · log₂ (1 / Pr[E]))`. -/
theorem conditioned_piFin_product_tv_sum_bound
    (κ : Fin n → FDist α)
    (E : (Fin n → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0) :
    (∑ i : Fin n,
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i))
      ≤ Real.sqrt ((n : ℝ) * log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  exact conditioned_piFin_product_tv_sum_bound_of_relEnt_sum_bound κ E hE
    (conditioned_piFin_coord_relEnt_sum_bound κ E hE)

/-- Product-conditioning total variation estimate over an arbitrary finite coordinate type `ι`:
`∑ i, tv(law of xᵢ given E, κ i) ≤ √(|ι| · log₂ (1 / Pr[E]))`.

It is obtained from `conditioned_piFin_product_tv_sum_bound` through `Fintype.equivFin`, and is
needed because the coordinate set in Rao's argument is a subtype rather than a `Fin n`. -/
theorem conditioned_pi_product_tv_sum_bound_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → FDist α)
    (E : (ι → α) → Prop) [DecidablePred E]
    (hE : (FDist.pi κ).probNNReal E ≠ 0) :
    (∑ i : ι,
      FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i))
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * log2 (((FDist.pi κ).prob E)⁻¹)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let toFin : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    { toFun := fun xs j => xs (e.symm j)
      invFun := fun ys i => ys (e i)
      left_inv := by
        intro xs
        funext i
        simp
      right_inv := by
        intro ys
        funext j
        simp }
  let κFin : Fin (Fintype.card ι) → FDist α := fun j => κ (e.symm j)
  let EFin : (Fin (Fintype.card ι) → α) → Prop := fun ys => E (toFin.symm ys)
  have hpi : (FDist.pi κ).map toFin = FDist.pi κFin := by
    dsimp [toFin, κFin]
    simpa using FDist.pi_reindex_equiv e κ
  have hE_map : ((FDist.pi κ).map toFin).probNNReal EFin ≠ 0 := by
    rw [FDist.probNNReal_map_preimage]
    simpa [EFin, toFin] using hE
  have hEFin : (FDist.pi κFin).probNNReal EFin ≠ 0 := by
    rw [← hpi]
    exact hE_map
  have hfin :=
    FDist.conditioned_piFin_product_tv_sum_bound κFin EFin hEFin
  have hcond :
      (FDist.pi κFin).cond EFin hEFin =
        ((FDist.pi κ).cond E hE).map toFin := by
    apply FDist.ext
    intro ys
    by_cases hys : EFin ys
    · rw [FDist.cond_apply_of_mem _ EFin hEFin hys]
      conv_lhs =>
        rw [← hpi]
      conv_lhs =>
        rw [FDist.probNNReal_map_preimage (FDist.pi κ) toFin EFin]
      rw [FDist.map_equiv_apply]
      conv_rhs => rw [FDist.map_equiv_apply]
      rw [FDist.cond_apply_of_mem]
      · simp [EFin, toFin] at hys ⊢
      · simpa [EFin, toFin] using hys
    · rw [FDist.cond_apply_of_not_mem _ EFin hEFin hys]
      rw [FDist.map_equiv_apply]
      rw [FDist.cond_apply_of_not_mem]
      simpa [EFin, toFin] using hys
  have hterm :
      ∀ i : ι,
        FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i) =
          FDist.tv
            (((FDist.pi κFin).cond EFin hEFin).map fun ys => ys (e i))
            (κFin (e i)) := by
    intro i
    rw [hcond]
    rw [FDist.map_map]
    have heval :
        (fun x : ι → α => (fun ys : Fin (Fintype.card ι) → α => ys (e i)) (toFin x)) =
          fun xs : ι → α => xs i := by
      funext xs
      simp [toFin]
    rw [heval]
    simp [κFin]
  have hsum :
      (∑ i : ι,
        FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i)) =
        ∑ j : Fin (Fintype.card ι),
          FDist.tv (((FDist.pi κFin).cond EFin hEFin).map fun ys => ys j) (κFin j) := by
    let G : Fin (Fintype.card ι) → ℝ := fun j =>
      FDist.tv (((FDist.pi κFin).cond EFin hEFin).map fun ys => ys j) (κFin j)
    calc
      (∑ i : ι,
        FDist.tv (((FDist.pi κ).cond E hE).map fun xs => xs i) (κ i)) =
          ∑ i : ι, G (e i) := by
            apply Finset.sum_congr rfl
            intro i _hi
            exact hterm i
      _ = ∑ j : Fin (Fintype.card ι), G j := by
        exact Equiv.sum_comp e G
  have hprob :
      (FDist.pi κFin).prob EFin = (FDist.pi κ).prob E := by
    rw [← hpi]
    rw [FDist.prob_map_preimage]
    simp [EFin, toFin]
  rw [hsum]
  have hrhs :
      Real.sqrt ((Fintype.card ι : ℝ) * log2 (((FDist.pi κFin).prob EFin)⁻¹)) =
        Real.sqrt ((Fintype.card ι : ℝ) * log2 (((FDist.pi κ).prob E)⁻¹)) := by
    rw [hprob]
  rw [← hrhs]
  exact hfin

variable {θ : Type*} [Fintype θ]

omit [DecidableEq α] in
/-- Tensorization for a mixture over a parameter `t ∼ η`.

If for every `t` the coordinate total variation distances between `K t i` and `L t i` sum to at
most `√(n · budget t)`, with `budget t ≥ 0`, then the joint laws of `(t, aᵢ)` under the two
mixtures have coordinate total variation distances summing to at most
`√(n · ∑ t, η(t) · budget t)`, by Cauchy–Schwarz over `t`. -/
theorem mixed_coordinate_kernel_tv_sum_le_sqrt_budget
    (η : FDist θ)
    (K L : θ → Fin n → FDist α)
    (budget : θ → ℝ)
    (hbudget_nonneg : ∀ t, 0 ≤ budget t)
    (hfiber :
      ∀ t,
        (∑ i : Fin n, FDist.tv (K t i) (L t i)) ≤
          Real.sqrt ((n : ℝ) * budget t)) :
    (∑ i : Fin n,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a)))
      ≤ Real.sqrt ((n : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
  classical
  let w : θ → ℝ := fun t => (η.p t : ℝ)
  have hw : ∀ t, 0 ≤ w t := fun t => NNReal.coe_nonneg _
  have hweighted_nonneg : ∀ t, 0 ≤ w t * budget t := by
    intro t
    exact mul_nonneg (hw t) (hbudget_nonneg t)
  have hbind :
      ∀ i : Fin n,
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
      (∑ i : Fin n,
        FDist.tv
          (η.bind fun t => (K t i).map fun a => (t, a))
          (η.bind fun t => (L t i).map fun a => (t, a)))
        ≤ ∑ t, w t * ∑ i : Fin n, FDist.tv (K t i) (L t i) := by
    calc
      (∑ i : Fin n,
        FDist.tv
          (η.bind fun t => (K t i).map fun a => (t, a))
          (η.bind fun t => (L t i).map fun a => (t, a)))
          ≤ ∑ i : Fin n, ∑ t, w t * FDist.tv (K t i) (L t i) := by
            exact Finset.sum_le_sum (by
              intro i _hi
              exact hbind i)
      _ = ∑ t, ∑ i : Fin n, w t * FDist.tv (K t i) (L t i) := by
            rw [Finset.sum_comm]
      _ = ∑ t, w t * ∑ i : Fin n, FDist.tv (K t i) (L t i) := by
            refine Finset.sum_congr rfl ?_
            intro t _ht
            rw [Finset.mul_sum]
  have hsum_sqrt :
      (∑ t, w t * ∑ i : Fin n, FDist.tv (K t i) (L t i))
        ≤ ∑ t, Real.sqrt (w t) * Real.sqrt (w t * ((n : ℝ) * budget t)) := by
    refine Finset.sum_le_sum ?_
    intro t _ht
    calc
      w t * ∑ i : Fin n, FDist.tv (K t i) (L t i)
          ≤ w t * Real.sqrt ((n : ℝ) * budget t) := by
            exact mul_le_mul_of_nonneg_left (hfiber t) (hw t)
      _ = Real.sqrt (w t) * Real.sqrt (w t * ((n : ℝ) * budget t)) := by
            rw [Real.sqrt_mul (hw t) ((n : ℝ) * budget t)]
            rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw t)]
  have hcauchy :
      (∑ t, Real.sqrt (w t) * Real.sqrt (w t * ((n : ℝ) * budget t))) ≤
        Real.sqrt (∑ t, w t) *
          Real.sqrt (∑ t, w t * ((n : ℝ) * budget t)) := by
    exact Real.sum_sqrt_mul_sqrt_le
      (s := (Finset.univ : Finset θ))
      (f := fun t => w t)
      (g := fun t => w t * ((n : ℝ) * budget t))
      hw
      (by
        intro t
        exact mul_nonneg (hw t) (mul_nonneg (Nat.cast_nonneg n) (hbudget_nonneg t)))
  have hmass : (∑ t, w t) = 1 := by
    simpa [w] using η.sum_real_p_eq_one
  have hbudget_sum :
      (∑ t, w t * ((n : ℝ) * budget t)) =
        (n : ℝ) * ∑ t, w t * budget t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _ht
    ring
  calc
    (∑ i : Fin n,
      FDist.tv
        (η.bind fun t => (K t i).map fun a => (t, a))
        (η.bind fun t => (L t i).map fun a => (t, a)))
        ≤ ∑ t, w t * ∑ i : Fin n, FDist.tv (K t i) (L t i) := hsum_bind
    _ ≤ ∑ t, Real.sqrt (w t) * Real.sqrt (w t * ((n : ℝ) * budget t)) := hsum_sqrt
    _ ≤ Real.sqrt (∑ t, w t) *
        Real.sqrt (∑ t, w t * ((n : ℝ) * budget t)) := hcauchy
    _ = Real.sqrt ((n : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
        rw [hmass, Real.sqrt_one, one_mul, hbudget_sum]

omit [DecidableEq α] in
/-- Mixture form of `conditioned_piFin_product_tv_sum_bound`: for a parameter `t ∼ η` and, for
each `t`, a coordinatewise product `FDist.pi (κ t)` conditioned on an event `E t` of positive
probability, the coordinate total variation distances between the joint laws of `(t, xᵢ)` sum to
at most `√(n · ∑ t, η(t) · log₂ (1 / Pr[E t]))`. -/
theorem mixed_conditioned_piFin_product_tv_sum_bound
    (η : FDist θ)
    (κ : θ → Fin n → FDist α)
    (E : θ → (Fin n → α) → Prop)
    [∀ t, DecidablePred (E t)]
    (hE : ∀ t, (FDist.pi (κ t)).probNNReal (E t) ≠ 0) :
    (∑ i : Fin n,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a)))
      ≤
        Real.sqrt
          ((n : ℝ) *
            ∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹)) := by
  classical
  let K : θ → Fin n → FDist α :=
    fun t i => ((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i
  let budget : θ → ℝ :=
    fun t => log2 (((FDist.pi (κ t)).prob (E t))⁻¹)
  have hbudget_nonneg : ∀ t, 0 ≤ budget t := by
    intro t
    exact FDist.log2_inv_prob_nonneg (FDist.pi (κ t)) (E t) (hE t)
  have hfiber :
      ∀ t,
        (∑ i : Fin n, FDist.tv (K t i) (κ t i)) ≤
          Real.sqrt ((n : ℝ) * budget t) := by
    intro t
    exact FDist.conditioned_piFin_product_tv_sum_bound (κ t) (E t) (hE t)
  have hmain :=
    mixed_coordinate_kernel_tv_sum_le_sqrt_budget
      (η := η) (K := K) (L := κ) (budget := budget)
      hbudget_nonneg hfiber
  simpa [K, budget] using hmain

omit [DecidableEq α] in
/-- Averaged form of `mixed_conditioned_piFin_product_tv_sum_bound`: if `n ≠ 0`, `0 ≤ β` and
`∑ t, η(t) · log₂ (1 / Pr[E t]) ≤ β² n`, then the average over coordinates of the total variation
distance between the conditioned and unconditioned joint laws of `(t, xᵢ)` is at most `β`. -/
theorem mixed_conditioned_piFin_product_tv_avg_le_of_budget
    (η : FDist θ)
    (κ : θ → Fin n → FDist α)
    (E : θ → (Fin n → α) → Prop)
    [∀ t, DecidablePred (E t)]
    (hE : ∀ t, (FDist.pi (κ t)).probNNReal (E t) ≠ 0)
    {β : ℝ}
    (hn : n ≠ 0)
    (hβ : 0 ≤ β)
    (hbudget :
      (∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹)) ≤
        β ^ 2 * (n : ℝ)) :
    ((∑ i : Fin n,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a))) / (n : ℝ)) ≤ β := by
  classical
  let budget : θ → ℝ :=
    fun t => log2 (((FDist.pi (κ t)).prob (E t))⁻¹)
  let tvSum : ℝ :=
    ∑ i : Fin n,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a))
  have hsum :
      tvSum ≤
        Real.sqrt ((n : ℝ) * ∑ t, (η.p t : ℝ) * budget t) := by
    simpa [tvSum, budget] using
      FDist.mixed_conditioned_piFin_product_tv_sum_bound η κ E hE
  have hbudget' :
      (n : ℝ) * ∑ t, (η.p t : ℝ) * budget t ≤
        (β * (n : ℝ)) ^ 2 := by
    calc
      (n : ℝ) * ∑ t, (η.p t : ℝ) * budget t
          ≤ (n : ℝ) * (β ^ 2 * (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg n)
      _ = (β * (n : ℝ)) ^ 2 := by
            ring
  have hsqrt :
      Real.sqrt ((n : ℝ) * ∑ t, (η.p t : ℝ) * budget t) ≤
        β * (n : ℝ) := by
    calc
      Real.sqrt ((n : ℝ) * ∑ t, (η.p t : ℝ) * budget t)
          ≤ Real.sqrt ((β * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hbudget'
      _ = β * (n : ℝ) := by
            exact Real.sqrt_sq (mul_nonneg hβ (Nat.cast_nonneg n))
  have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero hn
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hsum_beta : tvSum ≤ β * (n : ℝ) := le_trans hsum hsqrt
  calc
    tvSum / (n : ℝ) ≤ (β * (n : ℝ)) / (n : ℝ) := by
      exact div_le_div_of_nonneg_right hsum_beta hn_pos.le
    _ = β := by
      field_simp [ne_of_gt hn_pos]

omit [DecidableEq α] in
/-- The conclusion of `mixed_conditioned_piFin_product_tv_avg_le_of_budget` under the pointwise
hypothesis `Pr[E t] ≥ 2^{-β² n}` for every `t` of positive `η`-probability; values of `t` with
`η(t) = 0` are unconstrained. -/
theorem mixed_conditioned_piFin_product_tv_avg_le_of_prob_lower
    (η : FDist θ)
    (κ : θ → Fin n → FDist α)
    (E : θ → (Fin n → α) → Prop)
    [∀ t, DecidablePred (E t)]
    (hE : ∀ t, (FDist.pi (κ t)).probNNReal (E t) ≠ 0)
    {β : ℝ}
    (hn : n ≠ 0)
    (hβ : 0 ≤ β)
    (hprob :
      ∀ t, η.p t ≠ 0 →
        pow2 (-(β ^ 2 * (n : ℝ))) ≤ (FDist.pi (κ t)).prob (E t)) :
    ((∑ i : Fin n,
      FDist.tv
        (η.bind fun t =>
          ((((FDist.pi (κ t)).cond (E t) (hE t)).map fun xs => xs i).map fun a => (t, a)))
        (η.bind fun t => (κ t i).map fun a => (t, a))) / (n : ℝ)) ≤ β := by
  classical
  have hbudget :
      (∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹)) ≤
        β ^ 2 * (n : ℝ) := by
    calc
      (∑ t, (η.p t : ℝ) * log2 (((FDist.pi (κ t)).prob (E t))⁻¹))
          ≤ ∑ t, (η.p t : ℝ) * (β ^ 2 * (n : ℝ)) := by
            refine Finset.sum_le_sum ?_
            intro t _ht
            by_cases ht : η.p t = 0
            · simp [ht]
            · have hprob_pos : 0 < (FDist.pi (κ t)).prob (E t) := by
                unfold FDist.prob
                exact_mod_cast (pos_iff_ne_zero.mpr (hE t))
              have hlog :
                  log2 (((FDist.pi (κ t)).prob (E t))⁻¹) ≤
                    β ^ 2 * (n : ℝ) :=
                log2_inv_le_of_pow2_neg_le hprob_pos (hprob t ht)
              exact mul_le_mul_of_nonneg_left hlog (NNReal.coe_nonneg _)
      _ = β ^ 2 * (n : ℝ) := by
            rw [← Finset.sum_mul]
            simp [η.sum_real_p_eq_one]
  exact
    FDist.mixed_conditioned_piFin_product_tv_avg_le_of_budget
      η κ E hE hn hβ hbudget

end FDist

end

end Probability
