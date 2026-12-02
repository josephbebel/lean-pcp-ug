import Mathlib.Algebra.Order.Chebyshev
import Grassmann.BilinearForms.PhaseKernel.ActiveRuling
import Grassmann.BilinearForms.Phase.Derivatives
import Grassmann.BilinearForms.PhaseKernel.FiberProductRounding
import Grassmann.BilinearForms.PhaseKernel.SubgroupVariance

/-!
# Row-plus-column approximation from side-ruling derivative energy

This file carries out the rounding step of the robust generalized-cross theorem (Phase K in the
outline of `Grassmann.BilinearForms.MainTheorem`) from a bound on side-ruling derivative energy.
Fix a distinguished row ruling `u` and a nonzero column direction `v`. Averaging every other
ruling along `ker v` approximates the rank-at-most-one projection by a function of the row
readout plus a function of the column readout, with error controlled by the derivative energy
of the other rulings along `ker v` (`sideRulingDerivativeEnergy`). Fiber-product rounding then
gives a generalized cross. The pairwise derivative-energy bounds of incidence rigidity (Phase J)
select a ruling `u` for which this energy is small
(`exists_cross_of_kernelPairwiseDerivativeEnergy_and_highRankTail_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- The total derivative energy of the rulings other than `u`: the sum over `r ≠ u` of the mean,
over directions `t ∈ ker ⟨v, ·⟩`, of `E_z[(Δ_t a_r z)²]`, where `a_r` is the `r`-th row-ruling
marginal of `f`. -/
def sideRulingDerivativeEnergy {p q : ℕ} (f : MatrixSpace p q → ℝ)
    (u : NonzeroVector p) (v : NonzeroVector q) : ℝ :=
  let K : AddSubgroup (Fin q → F2) :=
    (LinearMap.ker (dotFunctional v.1)).toAddSubgroup
  ∑ r ∈ Finset.univ.erase u, Probability.avg (fun t : K =>
    Probability.avg (fun z : Fin q → F2 =>
      (additiveDerivative t.1 (rowRulingMarginal f r) z) ^ 2))

/-- Row-plus-column approximation. There are `F` and `S` such that the rank-at-most-one
projection of `f` is approximated by `F(rowReadout u T) + S(columnReadout T v)` with mean squared
error at most `N_u · sideRulingDerivativeEnergy f u v / 2`, where `N_u` is the number of rulings
other than `u`. The function `S` comes from averaging every side ruling along `ker v`; the error
bound uses Cauchy–Schwarz over the side rulings. -/
theorem exists_rowColumn_approximation_of_sideRulingDerivativeEnergy {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (v : NonzeroVector q) :
    ∃ F : (Fin q → F2) → ℝ, ∃ S : (Fin p → F2) → ℝ,
      Probability.avg (fun T : MatrixSpace p q =>
        (rankAtMostOneProjection f T - F (rowReadout u.1 T) -
          S (columnReadout T v.1)) ^ 2) ≤
        (Finset.univ.erase u).card * sideRulingDerivativeEnergy f u v / 2 := by
  let K : AddSubgroup (Fin q → F2) :=
    (LinearMap.ker (dotFunctional v.1)).toAddSubgroup
  let a : NonzeroVector p → (Fin q → F2) → ℝ := fun r => rowRulingMarginal f r
  let A : NonzeroVector p → (Fin q → F2) → ℝ := fun r =>
    subgroupAverage K (a r)
  let representative : F2 → Fin q → F2 := fun b =>
    (Classical.choice (nonempty_dotFiber v b)).1
  let sideFactor : NonzeroVector p → F2 → ℝ := fun r b => A r (representative b)
  let F : (Fin q → F2) → ℝ := fun z => Probability.avg f + a u z
  let S : (Fin p → F2) → ℝ := fun c =>
    ∑ r ∈ Finset.univ.erase u, sideFactor r (dotProduct r.1 c)
  have hrepresentative (b : F2) : dotProduct v.1 (representative b) = b := by
    exact (Classical.choice (nonempty_dotFiber v b)).2
  have hfactor (r : NonzeroVector p) (z : Fin q → F2) :
      A r z = sideFactor r (dotProduct v.1 z) := by
    let z₀ := representative (dotProduct v.1 z)
    have hker : z₀ + z ∈ K := by
      change dotProduct v.1 (z₀ + z) = 0
      change dotFunctional v.1 (z₀ + z) = 0
      rw [map_add, dotFunctional_apply, dotFunctional_apply]
      rw [hrepresentative]
      exact f2_add_self _
    let t : K := ⟨z₀ + z, hker⟩
    have hadd := subgroupAverage_add K (a r) z₀ t
    change A r (z₀ + t.1) = A r z₀ at hadd
    have hz : z₀ + t.1 = z := by
      funext i
      dsimp [t]
      rw [← add_assoc, f2_add_self, zero_add]
    rw [hz] at hadd
    exact hadd
  have hside (T : MatrixSpace p q) :
      S (columnReadout T v.1) =
        ∑ r ∈ Finset.univ.erase u, A r (rowReadout r.1 T) := by
    unfold S
    apply Finset.sum_congr rfl
    intro r hr
    rw [hfactor]
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout r.1 v.1 T]
  have hdecomposition (T : MatrixSpace p q) :
      rankAtMostOneProjection f T - F (rowReadout u.1 T) - S (columnReadout T v.1) =
        ∑ r ∈ Finset.univ.erase u,
          (a r (rowReadout r.1 T) - A r (rowReadout r.1 T)) := by
    rw [rankAtMostOneProjection_eq_avg_add_sum_rowRulingMarginal]
    have hsplit :
        (∑ r : NonzeroVector p, a r (rowReadout r.1 T)) =
          a u (rowReadout u.1 T) +
            ∑ r ∈ Finset.univ.erase u, a r (rowReadout r.1 T) := by
      exact (Finset.add_sum_erase Finset.univ
        (fun r : NonzeroVector p => a r (rowReadout r.1 T))
        (Finset.mem_univ u)).symm
    change Probability.avg f + (∑ r : NonzeroVector p, a r (rowReadout r.1 T)) -
      F (rowReadout u.1 T) - S (columnReadout T v.1) = _
    rw [hsplit, hside, Finset.sum_sub_distrib]
    unfold F a
    ring
  refine ⟨F, S, ?_⟩
  have hpointwise (T : MatrixSpace p q) :
      (rankAtMostOneProjection f T - F (rowReadout u.1 T) -
        S (columnReadout T v.1)) ^ 2 ≤
        ((Finset.univ.erase u).card : ℝ) *
          ∑ r ∈ Finset.univ.erase u,
            (a r (rowReadout r.1 T) - A r (rowReadout r.1 T)) ^ 2 := by
    rw [hdecomposition]
    exact sq_sum_le_card_mul_sum_sq
  apply le_trans (Probability.avg_le_avg hpointwise)
  rw [Probability.avg_mul_left]
  have havgSum :
      Probability.avg (fun T : MatrixSpace p q =>
        ∑ r ∈ Finset.univ.erase u,
          (a r (rowReadout r.1 T) - A r (rowReadout r.1 T)) ^ 2) =
        ∑ r ∈ Finset.univ.erase u,
          Probability.avg (fun z : Fin q → F2 => (a r z - A r z) ^ 2) := by
    unfold Probability.avg
    rw [Finset.sum_comm]
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← div_eq_mul_inv]
    exact avg_comp_nonzeroRowReadout r (fun z => (a r z - A r z) ^ 2)
  rw [havgSum]
  have hvariance :
      sideRulingDerivativeEnergy f u v =
        2 * ∑ r ∈ Finset.univ.erase u,
          Probability.avg (fun z : Fin q → F2 => (a r z - A r z) ^ 2) := by
    unfold sideRulingDerivativeEnergy
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    exact avg_subgroup_sq_additiveDerivative K (a r)
  rw [hvariance]
  ring_nf
  exact le_rfl

/-- Rounding from Fourier tail and side-ruling energy (Phase K). If `0 ≤ d ≤ 1/2` and
`2 · tail(g) + N_u · sideRulingDerivativeEnergy g u v ≤ d²`, then `g` is within Hamming distance
`d² + 2d + √(12d)` of a generalized cross. -/
theorem exists_cross_of_highRankTail_add_sideRulingDerivativeEnergy_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u : NonzeroVector p) (v : NonzeroVector q)
    (d : ℝ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hsmall : 2 * highRankTail (fun T => (g T : ℝ)) +
      (Finset.univ.erase u).card *
        sideRulingDerivativeEnergy (fun T => (g T : ℝ)) u v ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  obtain ⟨F, S, happrox⟩ :=
    exists_rowColumn_approximation_of_sideRulingDerivativeEnergy f u v
  have hpointwise (T : MatrixSpace p q) :
      (f T - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2 ≤
        2 * (f T - rankAtMostOneProjection f T) ^ 2 +
          2 * (rankAtMostOneProjection f T - F (rowReadout u.1 T) -
            S (columnReadout T v.1)) ^ 2 := by
    nlinarith [sq_nonneg
      ((f T - rankAtMostOneProjection f T) -
        (rankAtMostOneProjection f T - F (rowReadout u.1 T) -
          S (columnReadout T v.1)))]
  have herror : Probability.avg (fun T : MatrixSpace p q =>
      ((g T : ℝ) - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2) ≤ d ^ 2 := by
    change Probability.avg (fun T : MatrixSpace p q =>
      (f T - F (rowReadout u.1 T) - S (columnReadout T v.1)) ^ 2) ≤ d ^ 2
    apply le_trans (Probability.avg_le_avg hpointwise)
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    rw [avg_sq_sub_rankAtMostOneProjection_eq_highRankTail]
    change 2 * highRankTail f + 2 * Probability.avg (fun T : MatrixSpace p q =>
      (rankAtMostOneProjection f T - F (rowReadout u.1 T) -
        S (columnReadout T v.1)) ^ 2) ≤ d ^ 2
    change 2 * highRankTail f +
      (Finset.univ.erase u).card * sideRulingDerivativeEnergy f u v ≤ d ^ 2 at hsmall
    nlinarith
  exact exists_cross_hammingDistance_le_of_matrix_twoSet u v g F S d hd hdHalf herror

/-- Side-ruling energy when `u` is strongly active. If every pair of distinct rulings satisfies
the pairwise bound `κ` in every direction and `u` is strongly active in some direction, then
`sideRulingDerivativeEnergy f u v ≤ N_u · 16κ`. -/
theorem sideRulingDerivativeEnergy_le_of_stronglyActive {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (v : NonzeroVector q)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hpairwise : ∀ t r r', r ≠ r' →
      min (additiveDerivativeEnergy (rowRulingMarginal f r) t)
          (additiveDerivativeEnergy (rowRulingMarginal f r') t) ≤ κ)
    (hu : ∃ s, RulingDerivativeStronglyActive
      (fun r => rowRulingMarginal f r) κ u s) :
    sideRulingDerivativeEnergy f u v ≤
      (Finset.univ.erase u).card * (16 * κ) := by
  let K : AddSubgroup (Fin q → F2) :=
    (LinearMap.ker (dotFunctional v.1)).toAddSubgroup
  let : Fintype K := Fintype.ofFinite K
  have hside := sum_side_avg_additiveDerivativeEnergy_le_of_stronglyActive
    (fun r => rowRulingMarginal f r) κ hκ hpairwise u hu K
  unfold sideRulingDerivativeEnergy
  change (∑ r ∈ Finset.univ.erase u,
    Probability.avg (fun t : K => additiveDerivativeEnergy (rowRulingMarginal f r) t.1)) ≤ _
  exact hside

/-- Side-ruling energy when no ruling is strongly active: then
`sideRulingDerivativeEnergy f u v ≤ N_u · 16κ` for every ruling `u`. -/
theorem sideRulingDerivativeEnergy_le_of_noStronglyActive {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u : NonzeroVector p) (v : NonzeroVector q)
    (κ : ℝ)
    (hnone : ∀ r t, ¬RulingDerivativeStronglyActive
      (fun r => rowRulingMarginal f r) κ r t) :
    sideRulingDerivativeEnergy f u v ≤
      (Finset.univ.erase u).card * (16 * κ) := by
  let K : AddSubgroup (Fin q → F2) :=
    (LinearMap.ker (dotFunctional v.1)).toAddSubgroup
  let : Fintype K := Fintype.ofFinite K
  have hside := sum_side_avg_additiveDerivativeEnergy_le_of_noStronglyActive
    (fun r => rowRulingMarginal f r) κ hnone u K
  unfold sideRulingDerivativeEnergy
  change (∑ r ∈ Finset.univ.erase u,
    Probability.avg (fun t : K => additiveDerivativeEnergy (rowRulingMarginal f r) t.1)) ≤ _
  exact hside

/-- Generalized cross when `u` is strongly active. Under the pairwise bound `κ`, if `u` is strongly
active in some direction, `0 ≤ d ≤ 1/2` and `2 · tail(g) + N_u² · 16κ ≤ d²`, then `g` is within
Hamming distance `d² + 2d + √(12d)` of a generalized cross. -/
theorem exists_cross_of_stronglyActive_and_highRankTail_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u : NonzeroVector p) (v : NonzeroVector q)
    (κ d : ℝ) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hpairwise : ∀ t r r', r ≠ r' →
      min (additiveDerivativeEnergy (rowRulingMarginal (fun T => (g T : ℝ)) r) t)
          (additiveDerivativeEnergy (rowRulingMarginal (fun T => (g T : ℝ)) r') t) ≤ κ)
    (hu : ∃ s, RulingDerivativeStronglyActive
      (fun r => rowRulingMarginal (fun T => (g T : ℝ)) r) κ u s)
    (hsmall : 2 * highRankTail (fun T => (g T : ℝ)) +
      ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  have henergy := sideRulingDerivativeEnergy_le_of_stronglyActive
    f u v κ hκ hpairwise hu
  have hcardNonneg : 0 ≤ ((Finset.univ.erase u).card : ℝ) := by positivity
  have henergyScaled := mul_le_mul_of_nonneg_left henergy hcardNonneg
  apply exists_cross_of_highRankTail_add_sideRulingDerivativeEnergy_le g u v d hd hdHalf
  change 2 * highRankTail f + ((Finset.univ.erase u).card : ℝ) *
    sideRulingDerivativeEnergy f u v ≤ d ^ 2
  nlinarith

/-- Generalized cross when no ruling is strongly active: if `0 ≤ d ≤ 1/2` and
`2 · tail(g) + N_u² · 16κ ≤ d²`, then `g` is within Hamming distance `d² + 2d + √(12d)` of a
generalized cross. -/
theorem exists_cross_of_noStronglyActive_and_highRankTail_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u : NonzeroVector p) (v : NonzeroVector q)
    (κ d : ℝ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hnone : ∀ r t, ¬RulingDerivativeStronglyActive
      (fun r => rowRulingMarginal (fun T => (g T : ℝ)) r) κ r t)
    (hsmall : 2 * highRankTail (fun T => (g T : ℝ)) +
      ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  have henergy := sideRulingDerivativeEnergy_le_of_noStronglyActive
    f u v κ hnone
  have hcardNonneg : 0 ≤ ((Finset.univ.erase u).card : ℝ) := by positivity
  have henergyScaled := mul_le_mul_of_nonneg_left henergy hcardNonneg
  apply exists_cross_of_highRankTail_add_sideRulingDerivativeEnergy_le g u v d hd hdHalf
  change 2 * highRankTail f + ((Finset.univ.erase u).card : ℝ) *
    sideRulingDerivativeEnergy f u v ≤ d ^ 2
  nlinarith

/-- Ruling selection (Phase J). Under the pairwise bound `κ` in every direction, some ruling `u`
has `sideRulingDerivativeEnergy f u v ≤ N_u · 16κ`: a strongly active ruling if there is one,
and `u₀` otherwise. -/
theorem exists_ruling_sideRulingDerivativeEnergy_le {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u₀ : NonzeroVector p) (v : NonzeroVector q)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hpairwise : ∀ t r r', r ≠ r' →
      min (additiveDerivativeEnergy (rowRulingMarginal f r) t)
          (additiveDerivativeEnergy (rowRulingMarginal f r') t) ≤ κ) :
    ∃ u : NonzeroVector p,
      sideRulingDerivativeEnergy f u v ≤
        (Finset.univ.erase u).card * (16 * κ) := by
  by_cases hactive : ∃ u s, RulingDerivativeStronglyActive
      (fun r => rowRulingMarginal f r) κ u s
  · obtain ⟨u, s, hs⟩ := hactive
    refine ⟨u, sideRulingDerivativeEnergy_le_of_stronglyActive
      f u v κ hκ hpairwise ⟨s, hs⟩⟩
  · push Not at hactive
    exact ⟨u₀, sideRulingDerivativeEnergy_le_of_noStronglyActive
      f u₀ v κ hactive⟩

/-- Version of `exists_ruling_sideRulingDerivativeEnergy_le` that needs the pairwise bound `κ` only
for directions `t` with `⟨v, t⟩ = 0`, which is what the complete phase-kernel theorem provides. -/
theorem exists_ruling_sideRulingDerivativeEnergy_le_of_kernelPairwise {p q : ℕ}
    (f : MatrixSpace p q → ℝ) (u₀ : NonzeroVector p) (v : NonzeroVector q)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hpairwise : ∀ t : Fin q → F2, dotProduct v.1 t = 0 →
      ∀ r r', r ≠ r' →
        min (additiveDerivativeEnergy (rowRulingMarginal f r) t)
          (additiveDerivativeEnergy (rowRulingMarginal f r') t) ≤ κ) :
    ∃ u : NonzeroVector p,
      sideRulingDerivativeEnergy f u v ≤
        (Finset.univ.erase u).card * (16 * κ) := by
  let K : AddSubgroup (Fin q → F2) :=
    (LinearMap.ker (dotFunctional v.1)).toAddSubgroup
  let : Fintype K := Fintype.ofFinite K
  let a : NonzeroVector p → (Fin q → F2) → ℝ :=
    fun r => rowRulingMarginal f r
  have hpairwiseK (t : K) (r r' : NonzeroVector p) (hne : r ≠ r') :
      min (additiveDerivativeEnergy (a r) t.1)
        (additiveDerivativeEnergy (a r') t.1) ≤ κ := by
    apply hpairwise t.1
    · change dotFunctional v.1 t.1 = 0
      exact t.2
    · exact hne
  by_cases hactive : ∃ u : NonzeroVector p, ∃ s : K,
      16 * κ < additiveDerivativeEnergy (a u) s.1
  · obtain ⟨u, s, hs⟩ := hactive
    have hside (r : NonzeroVector p) (hr : r ∈ Finset.univ.erase u) (t : K) :
        additiveDerivativeEnergy (a r) t.1 ≤ 16 * κ := by
      have hru : r ≠ u := Finset.ne_of_mem_erase hr
      by_contra hnot
      have ht : 16 * κ < additiveDerivativeEnergy (a r) t.1 := lt_of_not_ge hnot
      have hcrossAtS : additiveDerivativeEnergy (a r) s.1 ≤ κ := by
        by_contra hcross
        have huAbove : κ < additiveDerivativeEnergy (a u) s.1 := by
          nlinarith
        have hrAbove : κ < additiveDerivativeEnergy (a r) s.1 := lt_of_not_ge hcross
        exact (not_lt_of_ge (hpairwiseK s u r hru.symm)) (lt_min huAbove hrAbove)
      have hcrossAtT : additiveDerivativeEnergy (a u) t.1 ≤ κ := by
        by_contra hcross
        have huAbove : κ < additiveDerivativeEnergy (a u) t.1 := lt_of_not_ge hcross
        have hrAbove : κ < additiveDerivativeEnergy (a r) t.1 := by
          nlinarith
        exact (not_lt_of_ge (hpairwiseK t u r hru.symm)) (lt_min huAbove hrAbove)
      have huSum : 9 * κ < additiveDerivativeEnergy (a u) (s.1 + t.1) :=
        additiveDerivativeEnergy_add_gt_nine_mul (a u) s.1 t.1 κ hs hcrossAtT
      have hrSum : 9 * κ < additiveDerivativeEnergy (a r) (s.1 + t.1) := by
        have hpropagate :=
          additiveDerivativeEnergy_add_gt_nine_mul (a r) t.1 s.1 κ ht hcrossAtS
        rw [add_comm] at hpropagate
        exact hpropagate
      let st : K := s + t
      have hst : st.1 = s.1 + t.1 := rfl
      have huAbove : κ < additiveDerivativeEnergy (a u) st.1 := by
        rw [hst]
        nlinarith
      have hrAbove : κ < additiveDerivativeEnergy (a r) st.1 := by
        rw [hst]
        nlinarith
      exact (not_lt_of_ge (hpairwiseK st u r hru.symm)) (lt_min huAbove hrAbove)
    refine ⟨u, ?_⟩
    unfold sideRulingDerivativeEnergy
    change (∑ r ∈ Finset.univ.erase u,
      Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤ _
    calc
      (∑ r ∈ Finset.univ.erase u,
          Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
          ∑ r ∈ Finset.univ.erase u, 16 * κ := by
        apply Finset.sum_le_sum
        intro r hr
        calc
          Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1) ≤
              Probability.avg (fun _t : K => 16 * κ) := by
            apply Probability.avg_le_avg
            intro t
            exact hside r hr t
          _ = 16 * κ := Probability.avg_const _
      _ = (Finset.univ.erase u).card * (16 * κ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  · push Not at hactive
    refine ⟨u₀, ?_⟩
    unfold sideRulingDerivativeEnergy
    change (∑ r ∈ Finset.univ.erase u₀,
      Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤ _
    calc
      (∑ r ∈ Finset.univ.erase u₀,
          Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1)) ≤
          ∑ r ∈ Finset.univ.erase u₀, 16 * κ := by
        apply Finset.sum_le_sum
        intro r hr
        calc
          Probability.avg (fun t : K => additiveDerivativeEnergy (a r) t.1) ≤
              Probability.avg (fun _t : K => 16 * κ) := by
            apply Probability.avg_le_avg
            intro t
            exact hactive r t
          _ = 16 * κ := Probability.avg_const _
      _ = (Finset.univ.erase u₀).card * (16 * κ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Combination of Phases J and K with pairwise control on `ker v`. If the pairwise bound `κ`
holds for all directions `t` with `⟨v, t⟩ = 0`, `0 ≤ d ≤ 1/2`, and
`2 · tail(g) + N_u² · 16κ ≤ d²` for every ruling `u`, then `g` is within Hamming distance
`d² + 2d + √(12d)` of a generalized cross. -/
theorem exists_cross_of_kernelPairwiseDerivativeEnergy_and_highRankTail_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u₀ : NonzeroVector p) (v : NonzeroVector q)
    (κ d : ℝ) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hpairwise : ∀ t : Fin q → F2, dotProduct v.1 t = 0 →
      ∀ r r', r ≠ r' →
        min
          (additiveDerivativeEnergy
            (rowRulingMarginal (fun T => (g T : ℝ)) r) t)
          (additiveDerivativeEnergy
            (rowRulingMarginal (fun T => (g T : ℝ)) r') t) ≤ κ)
    (hsmall : ∀ u : NonzeroVector p,
      2 * highRankTail (fun T => (g T : ℝ)) +
        ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  obtain ⟨u, henergy⟩ :=
    exists_ruling_sideRulingDerivativeEnergy_le_of_kernelPairwise
      f u₀ v κ hκ hpairwise
  have hcardNonneg : 0 ≤ ((Finset.univ.erase u).card : ℝ) := by
    positivity
  have henergyScaled := mul_le_mul_of_nonneg_left henergy hcardNonneg
  apply exists_cross_of_highRankTail_add_sideRulingDerivativeEnergy_le
    g u v d hd hdHalf
  change 2 * highRankTail f + ((Finset.univ.erase u).card : ℝ) *
    sideRulingDerivativeEnergy f u v ≤ d ^ 2
  have hbudget := hsmall u
  change 2 * highRankTail f +
    ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2 at hbudget
  nlinarith

/-- Version of `exists_cross_of_kernelPairwiseDerivativeEnergy_and_highRankTail_le` with the
pairwise bound `κ` assumed in every direction. -/
theorem exists_cross_of_pairwiseDerivativeEnergy_and_highRankTail_le {p q : ℕ}
    (g : MatrixSpace p q → Sign) (u₀ : NonzeroVector p) (v : NonzeroVector q)
    (κ d : ℝ) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hdHalf : d ≤ 1 / 2)
    (hpairwise : ∀ t r r', r ≠ r' →
      min (additiveDerivativeEnergy (rowRulingMarginal (fun T => (g T : ℝ)) r) t)
          (additiveDerivativeEnergy (rowRulingMarginal (fun T => (g T : ℝ)) r') t) ≤ κ)
    (hsmall : ∀ u : NonzeroVector p,
      2 * highRankTail (fun T => (g T : ℝ)) +
        ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2) :
    ∃ G : Cross p q,
      hammingDistance g (fun T => G T) ≤
        d ^ 2 + 2 * d + Real.sqrt (12 * d) := by
  let f : MatrixSpace p q → ℝ := fun T => (g T : ℝ)
  obtain ⟨u, henergy⟩ := exists_ruling_sideRulingDerivativeEnergy_le
    f u₀ v κ hκ hpairwise
  have hcardNonneg : 0 ≤ ((Finset.univ.erase u).card : ℝ) := by positivity
  have henergyScaled := mul_le_mul_of_nonneg_left henergy hcardNonneg
  apply exists_cross_of_highRankTail_add_sideRulingDerivativeEnergy_le g u v d hd hdHalf
  change 2 * highRankTail f + ((Finset.univ.erase u).card : ℝ) *
    sideRulingDerivativeEnergy f u v ≤ d ^ 2
  have hbudget := hsmall u
  change 2 * highRankTail f +
    ((Finset.univ.erase u).card : ℝ) ^ 2 * (16 * κ) ≤ d ^ 2 at hbudget
  nlinarith

end
end Grassmann.BilinearForms
