import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.Smooth.LipschitzConsequences
import Invariance.FKMW.L2Invariance.Main
import Invariance.FKMW.Helpers.LinearArith
import Boolean.Cube.Influence
open Finset

namespace Invariance.FKMW
open Boolean Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-!
# Coarse cube-influence bound and slice invariance

Part of the formalization of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*.
For a degree-`d` function `f` on the slice with variance and squared mean at most `1`, every
`μ_p`-influence of its harmonic extension to the cube, `harmonicExtensionBool f`, is bounded by the
explicit constant

  `τ₀ = (2d/(p(1-p)(n-d)) + 8n/(p(1-p)(n-d))) · 2(1 + 4d²/(p(1-p)n))`

(`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`). The bound combines
`cube_influence_le_slice_influence` with the crude estimate "slice influence on the cube is at most
`4‖f‖²`" and the comparison of slice and cube `L²` norms; it does not use the slice influences of
`f`.

Substituting `τ₀` for the influence bound in the Lindeberg replacement error gives smooth and
Lipschitz slice invariance statements (`invariance_smooth_slice_raw_uniformInfluence_coarse`,
`invariance_Lipschitz_slice_uniformInfluence_coarse` and their `StageDomination` forms) whose error
terms contain `√((p(1-p))⁻ⁿ τ₀³)`. The file also names three forms of the slice invariance principle
(`invariance_CCC2016_slice_principle*`) and proves an affine transfer from slice influence to
cube influence.
-/

/-! ### Coarse bounds on cube influences -/

lemma sq_sub_le_two_mul_sq_add_two_mul_sq (a b : ℝ) :
    (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

/-- `cubeL2Sq` is invariant under swapping two coordinates in the input. -/
lemma cubeL2Sq_swapFn_eq (n : ℕ) (p : ℝ) (f : (Fin n → Bool) → ℝ) (i j : Fin n) :
    cubeL2Sq n p (MultilinearPoly.swapFn f i j) = cubeL2Sq n p f := by
  classical
  unfold cubeL2Sq MultilinearPoly.swapFn
  have hchange :
      (∑ x : Fin n → Bool,
          f (MultilinearPoly.swapBool i j x) ^ 2 * ∏ t : Fin n, (if x t then p else 1 - p)) =
        ∑ x : Fin n → Bool,
          f x ^ 2 * ∏ t : Fin n, (if (MultilinearPoly.swapBool i j x) t then p else 1 - p) := by
    refine (Fintype.sum_equiv (MultilinearPoly.swapBool i j)
      (fun x : Fin n → Bool =>
        f (MultilinearPoly.swapBool i j x) ^ 2 * ∏ t : Fin n, (if x t then p else 1 - p))
      (fun x : Fin n → Bool =>
        f x ^ 2 * ∏ t : Fin n, (if (MultilinearPoly.swapBool i j x) t then p else 1 - p))
      ?_)
    intro x
    have hswap :
        MultilinearPoly.swapBool i j (MultilinearPoly.swapBool i j x) = x := by
      ext t
      simp only [MultilinearPoly.swapBool, MultilinearPoly.permuteBool, Equiv.swap_inv, Equiv.coe_fn_mk,
        Equiv.swap_apply_self]
    simp only [hswap, mul_comm]
  rw [hchange]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hw := MultilinearPoly.cubeWeight_swap n p i j x
  have hw' :
      (∏ t : Fin n, (if (MultilinearPoly.swapBool i j x) t then p else 1 - p)) =
        ∏ t : Fin n, (if x t then p else 1 - p) := by
    simpa [MultilinearPoly.cubeWeight] using hw
  simp only [hw']

/-- Pointwise `L²` triangle bound on the biased cube:
`‖f-g‖₂² ≤ 2‖f‖₂² + 2‖g‖₂²`. -/
lemma cubeL2Sq_sub_le_two_mul_cubeL2Sq_add_two_mul_cubeL2Sq
    (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p (fun x => f x - g x) ≤
      2 * cubeL2Sq n p f + 2 * cubeL2Sq n p g := by
  classical
  unfold cubeL2Sq
  have hpoint :
      ∀ x : Fin n → Bool,
        (f x - g x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p)
          ≤
        (2 * (f x) ^ 2 + 2 * (g x) ^ 2) * ∏ i : Fin n, (if x i then p else 1 - p) := by
    intro x
    have hsq : (f x - g x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (g x) ^ 2 := by
      exact sq_sub_le_two_mul_sq_add_two_mul_sq (f x) (g x)
    have hw_nonneg : 0 ≤ ∏ i : Fin n, (if x i then p else 1 - p) := by
      simpa [MultilinearPoly.cubeWeight] using
        (MultilinearPoly.cubeWeight_nonneg n hp0 hp1 x)
    exact mul_le_mul_of_nonneg_right hsq hw_nonneg
  calc
    (∑ x : Fin n → Bool, (f x - g x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p))
        ≤
      ∑ x : Fin n → Bool, (2 * (f x) ^ 2 + 2 * (g x) ^ 2) *
          ∏ i : Fin n, (if x i then p else 1 - p) := by
            exact Finset.sum_le_sum (fun x hx => hpoint x)
    _ =
      ∑ x : Fin n → Bool,
        (2 * ((f x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p)) +
          2 * ((g x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p))) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            ring
    _ =
      (∑ x : Fin n → Bool, 2 * ((f x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p))) +
      (∑ x : Fin n → Bool, 2 * ((g x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p))) := by
        rw [Finset.sum_add_distrib]
    _ =
      2 * (∑ x : Fin n → Bool, (f x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p)) +
      2 * (∑ x : Fin n → Bool, (g x) ^ 2 * ∏ i : Fin n, (if x i then p else 1 - p)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * cubeL2Sq n p f + 2 * cubeL2Sq n p g := by
        simp only [cubeL2Sq]

/-- On the `μ_p` cube with `0 ≤ p ≤ 1`, the slice influence of coordinate `i` is at most
`4‖f‖₂²`: each swap influence `‖f - f ∘ (i j)‖₂²` is at most `2‖f‖₂² + 2‖f ∘ (i j)‖₂² = 4‖f‖₂²`. -/
lemma cubeSliceInfluenceBool_le_four_mul_cubeL2Sq
    (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    MultilinearPoly.cubeSliceInfluenceBool n p f i ≤ 4 * cubeL2Sq n p f := by
  classical
  have hn_pos : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact Fin.elim0 i
  have hsum :
      ∑ j : Fin n, MultilinearPoly.cubeSwapInfluenceBool n p f i j
        ≤ ∑ _j : Fin n, 4 * cubeL2Sq n p f := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hsub :
        MultilinearPoly.cubeSwapInfluenceBool n p f i j ≤ 4 * cubeL2Sq n p f := by
      unfold MultilinearPoly.cubeSwapInfluenceBool
      have htri :=
        cubeL2Sq_sub_le_two_mul_cubeL2Sq_add_two_mul_cubeL2Sq
          n p hp0 hp1 f (MultilinearPoly.swapFn f i j)
      calc
        cubeL2Sq n p (fun x => f x - MultilinearPoly.swapFn f i j x)
            ≤ 2 * cubeL2Sq n p f + 2 * cubeL2Sq n p (MultilinearPoly.swapFn f i j) := htri
        _ = 2 * cubeL2Sq n p f + 2 * cubeL2Sq n p f := by
              rw [cubeL2Sq_swapFn_eq n p f i j]
        _ = 4 * cubeL2Sq n p f := by ring
    exact hsub
  have hcoef_nonneg : 0 ≤ (1 : ℝ) / (n : ℝ) := by
    have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    positivity
  unfold MultilinearPoly.cubeSliceInfluenceBool
  calc
    ((1 : ℝ) / (n : ℝ)) * ∑ j : Fin n, MultilinearPoly.cubeSwapInfluenceBool n p f i j
        ≤ ((1 : ℝ) / (n : ℝ)) * ∑ _j : Fin n, 4 * cubeL2Sq n p f := by
            exact mul_le_mul_of_nonneg_left hsum hcoef_nonneg
    _ = ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * (4 * cubeL2Sq n p f)) := by simp
    _ = 4 * cubeL2Sq n p f := by
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hn_pos)]

set_option linter.unusedVariables false
/-- The cube `L²` norm of the harmonic extension satisfies
`‖harmonicExtensionBool f‖²_{μ_p} ≤ 2(1 + 4d²/(p(1-p)n))` when `f` has degree at most `d`,
`p = r/n ∈ (0, 1)`, `n ≥ d²/(p(1-p))`, and `f` has variance and squared mean at most `1` on the
slice. It follows from the norm comparison `harmonicExtension_norm_cube_comparable`. -/
lemma cubeL2Sq_harmonicExtensionBool_le {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n)
    (f : Slice n r → ℝ) (d : ℕ)
    (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    cubeL2Sq n p (harmonicExtensionBool f) ≤
      (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 := by
  classical
  -- Use `instDecidableEqFin n`, the instance the lemmas below are stated with.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) := by
    refine ⟨⟨Finset.image (Fin.castLE hrn) (Finset.univ : Finset (Fin r)), ?_⟩⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrn)]
    simp only [Finset.card_univ, Fintype.card_fin]
  let sliceL2sq : ℝ := avg (fun S : Slice n r => f S ^ 2)
  let cubeL2sq : ℝ := cubeL2Sq n p (harmonicExtensionBool f)
  have hcomp := harmonicExtension_norm_cube_comparable
    (n := n) (r := r) f d hd hdeg p hp
    (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large
  have hslice_bound : sliceL2sq ≤ 2 := by
    have heq :
        sliceL2sq = (avg (fun S : Slice n r => f S ^ 2) - (avg f)^2) + (avg f)^2 := by
      simp only [Slice, sub_add_cancel, sliceL2sq]
    calc
      sliceL2sq = (avg (fun S : Slice n r => f S ^ 2) - (avg f)^2) + (avg f)^2 := heq
      _ ≤ 1 + 1 := add_le_add hVar hMean
      _ = 2 := by norm_num
  have hδ_nonneg : 0 ≤ 4 * (d^2 : ℝ) / (p * (1 - p) * n) := by
    have hn_nonneg : (0 : ℝ) ≤ n := by exact_mod_cast (Nat.zero_le n)
    have hp1_nonneg : 0 ≤ 1 - p := le_of_lt (sub_pos.mpr hp_lt_one)
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg (d : ℝ)))
      (mul_nonneg (mul_nonneg (le_of_lt hp_pos) hp1_nonneg) hn_nonneg)
  -- `simp` does not unfold the unapplied `harmonicExtensionBool f`, while
  -- `harmonicExtension_norm_cube_comparable` states its conclusion in unfolded form, so we rewrite
  -- with the η-expanded equation `hheb` (which is `rfl`).
  have hheb : harmonicExtensionBool (n := n) (r := r) f =
      fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then (1 : ℝ) else 0) := rfl
  have habs :
      |sliceL2sq - cubeL2sq| ≤ (4 * ((d : ℝ)^2 / (p * (1 - p) * n))) * sliceL2sq := by
    simpa [sliceL2sq, cubeL2sq, hheb] using hcomp
  have habs' := abs_sub_le_iff.mp habs
  have hcube_le :
      cubeL2sq ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := by
    calc
      cubeL2sq ≤ sliceL2sq + (4 * ((d : ℝ)^2 / (p * (1 - p) * n))) * sliceL2sq := by
        have h := (sub_le_iff_le_add').mp habs'.2
        simpa [add_assoc, add_left_comm, add_comm] using h
      _ = (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := by ring
  calc
    cubeL2Sq n p (harmonicExtensionBool f) = cubeL2sq := rfl
    _ ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * sliceL2sq := hcube_le
    _ ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 := by
          have hfac_nonneg : 0 ≤ 1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n) := by
            exact add_nonneg (by norm_num) hδ_nonneg
          exact mul_le_mul_of_nonneg_left hslice_bound hfac_nonneg

/-- Every `μ_p`-influence of `harmonicExtensionBool f` is at most the explicit constant
`τ₀ = (2d/(p(1-p)(n-d)) + 8n/(p(1-p)(n-d))) · 2(1 + 4d²/(p(1-p)n))`.

Hypotheses: `f` has degree at most `d` (`hdeg`), `2d ≤ n`, `p = r/n` with `0 < p ≤ 1/2`,
`n ≥ d²/(p(1-p))`, and `f` has variance and squared mean at most `1`. -/
lemma cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (i : Fin n) :
    MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
          4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have hvar_bound :
      MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) ≤
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    exact cubeVarBool_harmonicExtensionBool_le
      (n := n) (r := r) (f := f) (d := d) hd hdeg
      (p := p) (hp := hp) hp_pos hp_lt_one hn_large hVar hMean
  have hl2_bound :
      cubeL2Sq n p (harmonicExtensionBool f) ≤
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    exact cubeL2Sq_harmonicExtensionBool_le
      (n := n) (r := r) hrn f d hd hdeg p hp hp_pos hp_lt_one hn_large hVar hMean
  have hslice_bound :
      MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i ≤
        4 * ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    have hslice0 :=
      cubeSliceInfluenceBool_le_four_mul_cubeL2Sq
        (n := n) (p := p) (hp0 := le_of_lt hp_pos) (hp1 := le_of_lt hp_lt_one)
        (f := harmonicExtensionBool f) i
    exact le_trans hslice0 (mul_le_mul_of_nonneg_left hl2_bound (by norm_num))
  have hd_lt_n : d < n := by
    omega
  have hcube :
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i := by
    have hheb : harmonicExtensionBool (n := n) (r := r) f =
        fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then (1 : ℝ) else 0) := rfl
    simpa [hheb] using
      (cube_influence_le_slice_influence
        (n := n) (r := r) (f := f) (d := d) hd hdeg hd_small
        (p := p) (hp := hp) hp_pos hp_le_half i)
  have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - d) := by
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hnd_pos : 0 < (n : ℝ) - d := by
      exact sub_pos.mpr (by exact_mod_cast hd_lt_n)
    exact mul_pos (mul_pos hp_pos hp1_pos) hnd_pos
  have hA_nonneg : 0 ≤ 2 * (d : ℝ) / (p * (1 - p) * (n - d)) := by
    have hnum_nonneg : 0 ≤ 2 * (d : ℝ) := by positivity
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  have hB_nonneg : 0 ≤ 2 * (n : ℝ) / (p * (1 - p) * (n - d)) := by
    have hnum_nonneg : 0 ≤ 2 * (n : ℝ) := by positivity
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  calc
    MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i
        ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
              MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) +
            (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
              MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i := hcube
    _ ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (4 * ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hvar_bound hA_nonneg)
            (mul_le_mul_of_nonneg_left hslice_bound hB_nonneg)
    _ = ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
            4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
          ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
          ring

/-- The constant `τ₀` of `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse` is
nonnegative for `0 < n`, `2d ≤ n` and `0 < p ≤ 1/2`. -/
lemma cubeInfluenceBool_harmonicExtensionBool_uniform_coarse_nonneg
    {n : ℕ} (hn_pos : 0 < n)
    (d : ℕ) (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) :
    0 ≤
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
          4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hd_lt_n : d < n := by
    omega
  have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - d) := by
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hnd_pos : 0 < (n : ℝ) - d := sub_pos.mpr (by exact_mod_cast hd_lt_n)
    exact mul_pos (mul_pos hp_pos hp1_pos) hnd_pos
  have hA_nonneg : 0 ≤ 2 * (d : ℝ) / (p * (1 - p) * (n - d)) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  have hB_nonneg : 0 ≤ 2 * (n : ℝ) / (p * (1 - p) * (n - d)) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  have hleft_nonneg :
      0 ≤ 2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d))) := by
    exact add_nonneg hA_nonneg (mul_nonneg (by norm_num) hB_nonneg)
  have hden2_pos : 0 < p * (1 - p) * (n : ℝ) := by
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    exact mul_pos (mul_pos hp_pos hp1_pos) hn_posR
  have hfrac_nonneg : 0 ≤ 4 * (d^2 : ℝ) / (p * (1 - p) * n) := by
    exact div_nonneg (by positivity) (le_of_lt hden2_pos)
  have hright_nonneg :
      0 ≤ (1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2 := by
    exact mul_nonneg (add_nonneg (by norm_num) hfrac_nonneg) (by norm_num)
  exact mul_nonneg hleft_nonneg hright_nonneg

/-- There is `τ ≥ 0` bounding `cubeInfluenceBool` of `harmonicExtensionBool f` at every coordinate
(namely the constant `τ₀` of `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`, under
the same hypotheses). -/
lemma exists_cubeInfluence_uniform_bound_coarse
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧
      (∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ τ) := by
  refine ⟨
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)),
    ?_, ?_⟩
  · exact cubeInfluenceBool_harmonicExtensionBool_uniform_coarse_nonneg
      (n := n) hn_pos d hd_small p hp_pos hp_le_half
  · intro i
    exact cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half
      hn_large hVar hMean i

/-- If `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`, then for
every `k` and every hybrid stage `s ∌ k`, the third moment `polySplitBStageThirdMoment f p k s`
is at most `√(((p(1-p))ⁿ)⁻¹ · (cubeInfluenceBool k)³)`, for `0 < p ≤ 1/2`. -/
lemma stage_cubeInfluence_bound_of_polySplitBThirdMomentSup_le_coarse
    {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (p : ℝ)
    (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (h_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ CubeGaussian.harmonicBoolDerivThirdMoment (n := n) (r := r) f p k) :
    ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
      CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (MultilinearPoly.cubeInfluenceBool n p
              (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  exact CubeGaussian.stage_cubeInfluence_bound_of_polySplitBThirdMomentSup_le_harmonicBoolDerivThirdMoment
    (n := n) (r := r) (f := f) (p := p) hp_pos
    (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_sup

/-- If `polySplitBThirdMomentSup f p k ≤ harmonicBoolDerivThirdMoment f p k` for every `k`, then
`polySplitBThirdMomentSup f p k ≤ √(((p(1-p))ⁿ)⁻¹ · τ₀³)` for every `k`, where `τ₀` is the coarse
influence constant of `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse` and the other
hypotheses are those of that lemma. -/
lemma polySplitBThirdMomentSup_le_uniform_all_coarse_of_harmonicBoolDerivThirdMoment
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (h_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ CubeGaussian.harmonicBoolDerivThirdMoment (n := n) (r := r) f p k) :
    ∀ k : Fin n,
      CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
                4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
              ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) ^ 3)) := by
  have h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact stage_cubeInfluence_bound_of_polySplitBThirdMomentSup_le_coarse
      (n := n) (r := r) (f := f) (p := p) hp_pos hp_le_half h_sup
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let τ : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
  have hτ_nonneg : 0 ≤ τ := by
    exact cubeInfluenceBool_harmonicExtensionBool_uniform_coarse_nonneg
      (n := n) hn_pos d hd_small p hp_pos hp_le_half
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) k ≤ τ := by
    intro k
    exact cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half
      hn_large hVar hMean k
  have hsup :=
    CubeGaussian.polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound
      (n := n) (r := r) (f := f) (p := p) (τ := τ)
      hp_pos (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_stage_cube h_infl_le
  simpa [τ] using hsup

/-- If every stage third moment `polySplitBStageThirdMoment f p k s` (`k ∉ s`) is at most
`√(((p(1-p))ⁿ)⁻¹ · (cubeInfluenceBool k)³)`, then `polySplitBThirdMomentSup f p k ≤
√(((p(1-p))ⁿ)⁻¹ · τ₀³)` for every `k`, with `τ₀` the coarse influence constant of
`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`. -/
lemma polySplitBThirdMomentSup_le_uniform_all_coarse_of_stage_cubeInfluence_bound
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)) :
    ∀ k : Fin n,
      CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
                4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
              ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) ^ 3)) := by
  -- Use `instDecidableEqFin n`, the instance the lemmas below are stated with.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let τ : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
  have hτ_nonneg : 0 ≤ τ := by
    exact cubeInfluenceBool_harmonicExtensionBool_uniform_coarse_nonneg
      (n := n) hn_pos d hd_small p hp_pos hp_le_half
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) k ≤ τ := by
    intro k
    exact cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half
      hn_large hVar hMean k
  have hsup :=
    CubeGaussian.polySplitBThirdMomentSup_le_uniform_all_of_stage_cubeInfluence_bound
      (n := n) (r := r) (f := f) (p := p) (τ := τ)
      hp_pos (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_stage_cube h_infl_le
  simpa [τ] using hsup

/-- The bound `polySplitBThirdMomentSup f p k ≤ √(((p(1-p))ⁿ)⁻¹ · τ₀³)` of
`polySplitBThirdMomentSup_le_uniform_all_coarse_of_stage_cubeInfluence_bound`, with the stage
hypothesis derived from `StageDomination f p` (each stage third moment is at most the third
moment of the Boolean derivative). -/
lemma polySplitBThirdMomentSup_le_uniform_all_coarse_of_stageDomination
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p) :
    ∀ k : Fin n,
      CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
        ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
            (((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
                4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
              ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) ^ 3)) := by
  have h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact CubeGaussian.stage_cubeInfluence_bound_of_stageDomination
      (n := n) (r := r) (f := f) (p := p)
      hp_pos (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_stage_dom
  exact polySplitBThirdMomentSup_le_uniform_all_coarse_of_stage_cubeInfluence_bound
    (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
    (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
    (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
    (hn_large := hn_large) (hVar := hVar) (hMean := hMean)
    h_stage_cube

/-- Smooth slice invariance with the coarse influence constant: for `ψ` of class `C³` with
`|ψ| ≤ 1` and `|ψ'''| ≤ M`,
`|E_slice ψ(f) - E_Gauss ψ(harmonicExtension f)| ≤ C√d(1/p + 1/(1-p))
  + (M/6)(1/√(p(1-p)) + 3) · n · √(((p(1-p))ⁿ)⁻¹ · τ₀³)`,
where `τ₀` is the constant of `cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`. The
Lindeberg stage terms are assumed bounded by the cube influences (`h_stage_cube`). -/
theorem invariance_smooth_slice_raw_uniformInfluence_coarse {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
              4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) ^ 3)))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let τ : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
  have h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_coarse_of_stage_cubeInfluence_bound
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
      (hn_large := hn_large) (hVar := hVar) (hMean := hMean)
      h_stage_cube
  have hmain :=
    invariance_smooth_slice_raw_polySplitBSup
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      (ψ := ψ) hψ M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd (τ := τ) h_polySplitB_sup
  simpa [τ] using hmain

/-- `invariance_smooth_slice_raw_uniformInfluence_coarse` with the stage hypothesis `h_stage_cube`
derived from `StageDomination f p`. -/
theorem invariance_smooth_slice_raw_uniformInfluence_coarse_of_stageDomination
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n p (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
          (((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
              4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) ^ 3)))) := by
  have h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact CubeGaussian.stage_cubeInfluence_bound_of_stageDomination
      (n := n) (r := r) (f := f) (p := p)
      hp_pos (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_stage_dom
  exact invariance_smooth_slice_raw_uniformInfluence_coarse
    (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half hp_lt_one
    hn_large (ψ := ψ) hψ M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
    A1 A2 hderiv_bdd hderiv2_bdd
    h_stage_cube

/-- The case `p = 1/2` (that is, `r/n = 1/2`) of smooth slice invariance under
`StageDomination`, with the coarse influence constant `τ₀` substituted for the influence bound. -/
theorem invariance_smooth_slice_raw_half_lowDegree_stageDomination_coarse
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))))
    (hp : (1 / 2 : ℝ) = r / n)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    (hM_nonneg : 0 ≤ M)
    (C : ℝ) (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2)
    (h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f (1 / 2 : ℝ)) :
    |avg (fun S : Slice n r => ψ (f S)) -
        gaussianMeanP n (1 / 2 : ℝ) (fun z => ψ (harmonicExtension (n := n) (r := r) f z))| ≤
      (C * ((2 + (1 - (1 / 2 : ℝ))⁻¹) * Real.sqrt d)) +
      (n * ((M / 6) * (Real.sqrt
        (((2 * (d : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (n - d)) +
            4 * (2 * (n : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (n - d)))) *
          ((1 + 4 * (d^2 : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * n)) * 2)) ^ 3) *
        ((Real.sqrt 2 * (Real.sqrt (1 - (1 / 2 : ℝ)))⁻¹ + 3) * Real.sqrt ((9 : ℝ) ^ d))))) := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let τ : ℝ :=
    ((2 * (d : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (n - d)) +
        4 * (2 * (n : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * n)) * 2))
  have hτ_nonneg : 0 ≤ τ := by
    exact cubeInfluenceBool_harmonicExtensionBool_uniform_coarse_nonneg
      (n := n) hn_pos d hd_small (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n (1 / 2 : ℝ)
          (harmonicExtensionBool (n := n) (r := r) f) k ≤ τ := by
    intro k
    exact cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse
      (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small
      (1 / 2 : ℝ) hp (by norm_num) (by norm_num)
      hn_large hVar hMean k
  have hmain :=
    invariance_smooth_slice_raw_half_lowDegree_stageDomination
      (n := n) (r := r) hrn hn_pos f d hd hdeg hp
      (ψ := ψ) hψ M hM hM_nonneg C hψ_bdd hVar hMean hd_pos hC_ge_one
      A1 A2 hderiv_bdd hderiv2_bdd (τ := τ) h_stage_dom h_infl_le
  simpa [τ] using hmain

/-- Lipschitz slice invariance with the coarse influence constant: for `C`-Lipschitz `ψ`
approximated by a `C³` function `ψs` to within `δs` on the slice values and `δg` on the Gaussian
values,
`|E_slice ψ(f) - E_Gauss ψ(harmonicExtension f)| ≤ C√d(1/p + 1/(1-p))
  + (M/6)(1/√(p(1-p)) + 3) · n · √(((p(1-p))ⁿ)⁻¹ · τ³) + δs + δg`,
where `τ` is the coarse influence constant of
`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse` and `M` bounds `|ψs'''|`. The Lindeberg
stage terms are assumed bounded by the cube influences (`h_stage_cube`). -/
theorem invariance_Lipschitz_slice_uniformInfluence_coarse {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3)) :
    let τ : ℝ :=
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
          4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) + δs + δg := by
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  let τ : ℝ :=
    ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
        4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
      ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
  have h_polySplitB_sup :
      ∀ k : Fin n,
        CubeGaussian.polySplitBThirdMomentSup (n := n) (r := r) f p k
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3) := by
    exact polySplitBThirdMomentSup_le_uniform_all_coarse_of_stage_cubeInfluence_bound
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos) (f := f)
      (d := d) (hd := hd) (hdeg := hdeg) (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
      (hn_large := hn_large) (hVar := hVar) (hMean := hMean)
      h_stage_cube
  have hmain :=
    invariance_Lipschitz_slice_polySplitBSup
      (n := n) (r := r) hrn hn_pos f d hd hdeg p hp hp_pos hp_lt_one
      ψ ψs C hC_pos hψ hψs hψ_bdd A1 A2 hderiv_bdd hderiv2_bdd
      δs δg hδs hδg hslice_pointwise hgauss_pointwise
      M hM hM_nonneg hVar hMean hd_pos hC_ge_one
      (τ := τ) h_polySplitB_sup
  simpa [τ] using hmain

/-- `invariance_Lipschitz_slice_uniformInfluence_coarse` with the stage hypothesis `h_stage_cube`
derived from `StageDomination f p`. -/
theorem invariance_Lipschitz_slice_uniformInfluence_coarse_of_stageDomination
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ ψs : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hψ : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hψs : ContDiff ℝ 3 ψs)
    (hψ_bdd : ∀ t : ℝ, |ψs t| ≤ 1)
    (A1 A2 : ℝ)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψs t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψs t| ≤ A2)
    (δs δg : ℝ) (hδs : 0 ≤ δs) (hδg : 0 ≤ δg)
    (hslice_pointwise : ∀ S : Slice n r, |ψ (f S) - ψs (f S)| ≤ δs)
    (hgauss_pointwise :
      ∀ x : Fin n → ℝ, |ψ (harmonicExtension f x) - ψs (harmonicExtension f x)| ≤ δg)
    (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψs z| ≤ M) (hM_nonneg : 0 ≤ M)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C)
    (h_stage_dom : CubeGaussian.StageDomination (n := n) (r := r) f p) :
    let τ : ℝ :=
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d)) +
          4 * (2 * (n : ℝ) / (p * (1 - p) * (n - d)))) *
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2))
    |avg (fun S : Slice n r => ψ (f S)) -
      gaussianMeanP n p (fun x => ψ (harmonicExtension f x))| ≤
      (C * Real.sqrt d * (1 / p + 1 / (1 - p))) +
      ((M / 6) * ((1 / Real.sqrt (p * (1 - p))) + 3) *
        ((n : ℝ) * Real.sqrt (((p * (1 - p)) ^ n)⁻¹ * τ ^ 3))) + δs + δg := by
  have h_stage_cube :
      ∀ k : Fin n, ∀ s : Finset (Fin n), k ∉ s →
        CubeGaussian.polySplitBStageThirdMoment (n := n) (r := r) f p k s
          ≤ Real.sqrt (((p * (1 - p)) ^ n)⁻¹ *
              (MultilinearPoly.cubeInfluenceBool n p
                (harmonicExtensionBool (n := n) (r := r) f) k) ^ 3) := by
    exact CubeGaussian.stage_cubeInfluence_bound_of_stageDomination
      (n := n) (r := r) (f := f) (p := p)
      hp_pos (Invariance.FKMW.hp_lt_one_of_le_half hp_le_half) h_stage_dom
  exact invariance_Lipschitz_slice_uniformInfluence_coarse
    (n := n) (r := r) hrn hn_pos f d hd hdeg hd_small p hp hp_pos hp_le_half hp_lt_one
    hn_large ψ ψs C hC_pos hψ hψs hψ_bdd A1 A2 hderiv_bdd hderiv2_bdd
    δs δg hδs hδg hslice_pointwise hgauss_pointwise
    M hM hM_nonneg hVar hMean hd_pos hC_ge_one
    h_stage_cube

/-- Slice invariance principle for Lipschitz test functions, coarse form: the name for
`invariance_Lipschitz_slice_uniformInfluence_coarse_of_stageDomination`, whose error term uses the
coarse influence constant `τ₀` under `StageDomination`. -/
abbrev invariance_CCC2016_slice_principle_coarse :=
  @invariance_Lipschitz_slice_uniformInfluence_coarse_of_stageDomination

/-- Slice invariance principle for Lipschitz test functions at `p = 1/2` with an explicit bound `τ`
on the cube influences of the harmonic extension: the name for
`invariance_Lipschitz_slice_half_lowDegree_lowInfluence`. -/
abbrev invariance_CCC2016_slice_principle :=
  @invariance_Lipschitz_slice_half_lowDegree_lowInfluence

/-- Slice invariance principle for Lipschitz test functions in affine-transfer form: the name for
`invariance_Lipschitz_slice_sliceInfluenceTransfer`. If the cube influences satisfy
`cubeInfluence ≤ a · sliceInfluence + b` and all slice influences are at most `τ`, the error term
uses the influence bound `a τ + b`. -/
abbrev invariance_CCC2016_slice_principle_affine :=
  @invariance_Lipschitz_slice_sliceInfluenceTransfer

/-- Affine transfer from slice to cube influence: if the cube slice influence of
`harmonicExtensionBool f` satisfies `cubeSliceInfluence_i ≤ α · sliceInfluence_i + β` for all `i`,
then `cubeInfluence_i ≤ Kₙ α · sliceInfluence_i + (K_d · 2(1 + 4d²/(p(1-p)n)) + Kₙ β)`, where
`Kₙ = 2n/(p(1-p)(n-d))` and `K_d = 2d/(p(1-p)(n-d))`. The other hypotheses are those of
`cubeInfluenceBool_harmonicExtensionBool_le_uniform_coarse`. -/
lemma cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_cubeSliceTransfer
    {n r : ℕ} [DecidableEq (Fin n)]
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hMean : (avg f)^2 ≤ 1)
    (α β : ℝ)
    (h_cubeSlice_from_slice :
      ∀ i : Fin n,
        MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i
          ≤ α * sliceInfluence (n := n) (r := r) f i + β) :
    ∀ i : Fin n,
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) * α) *
          sliceInfluence (n := n) (r := r) f i +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * β) := by
  intro i
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
  have hd_lt_n : d < n := by
    omega
  have hden_pos : 0 < p * (1 - p) * ((n : ℝ) - d) := by
    have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    have hnd_pos : 0 < (n : ℝ) - d := by
      exact sub_pos.mpr (by exact_mod_cast hd_lt_n)
    exact mul_pos (mul_pos hp_pos hp1_pos) hnd_pos
  have hKvar_nonneg : 0 ≤ 2 * (d : ℝ) / (p * (1 - p) * (n - d)) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  have hKslice_nonneg : 0 ≤ 2 * (n : ℝ) / (p * (1 - p) * (n - d)) := by
    exact div_nonneg (by positivity) (le_of_lt hden_pos)
  have hcube :
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i := by
    have hheb : harmonicExtensionBool (n := n) (r := r) f =
        fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then (1 : ℝ) else 0) := rfl
    simpa [hheb] using
      (cube_influence_le_slice_influence
        (n := n) (r := r) (f := f) (d := d) hd hdeg hd_small
        (p := p) (hp := hp) hp_pos hp_le_half i)
  have hvar_bound :
      MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) ≤
        ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) := by
    exact cubeVarBool_harmonicExtensionBool_le
      (n := n) (r := r) (f := f) (d := d) hd hdeg
      (p := p) (hp := hp) hp_pos hp_lt_one hn_large hVar hMean
  calc
    MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i
        ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
              MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f) +
            (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
              MultilinearPoly.cubeSliceInfluenceBool n p (harmonicExtensionBool f) i := hcube
    _ ≤ (2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (α * sliceInfluence (n := n) (r := r) f i + β) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hvar_bound hKvar_nonneg)
            (mul_le_mul_of_nonneg_left (h_cubeSlice_from_slice i) hKslice_nonneg)
    _ = ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) * α) *
          sliceInfluence (n := n) (r := r) f i +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2) +
          (2 * (n : ℝ) / (p * (1 - p) * (n - d))) * β) := by
          ring



end Invariance.FKMW
