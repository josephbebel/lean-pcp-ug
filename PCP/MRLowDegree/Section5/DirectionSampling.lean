import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import PCP.LinearAlgebra.LinearFunctionalAgreement
import PCP.MRLowDegree.ManifoldLDT.DegenerateSpan

/-!
# Subfield-direction linear functional sampling

The subfield-direction sampler analysis of Moshkovitz–Raz (MR), *Sub-constant error low degree
test of almost-linear size*, uses the elementary fact (their Proposition 3.1) that a nonzero
linear functional on a finite vector space takes each value on exactly a `1 / |K|` fraction of
vectors.  In the Fourier proof of the line-sampler variance theorem it is applied to the dot
product

`y ↦ ∑ i, ξ i * y i`.

This file proves the dot-product form (`coordinateDotLinearMap.eventProb_eq_of_coeff_ne_zero`)
from `HadLintest.linearMapFiber_eventProb`, and the version with coefficients `ξ ∈ F^m` in an
extension field and directions `y ∈ K^m`
(`embeddedCoordinateDotLinearMap.eventProb_eq_zero_le_inv_card_of_coeff_ne_zero`).
-/

namespace PCP.MRLowDegree
section



open scoped BigOperators
open Probability

noncomputable section

variable {K : Type*} [Field K]

/-- Dot product with a fixed coefficient vector, as a finite-field linear map. -/
def coordinateDotLinearMap (m : ℕ) (ξ : Fin m → K) :
    (Fin m → K) →ₗ[K] K where
  toFun y := ∑ i : Fin m, ξ i * y i
  map_add' x y := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

namespace coordinateDotLinearMap

/-- Evaluation of the dot-product map on a coordinate basis vector. -/
theorem apply_single {m : ℕ} (ξ : Fin m → K) (i : Fin m) :
    coordinateDotLinearMap (K := K) m ξ (Pi.single i (1 : K) : Fin m → K) = ξ i := by
  classical
  change (∑ j : Fin m, ξ j * (Pi.single i (1 : K) : Fin m → K) j) = ξ i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    have hsingle : (Pi.single i (1 : K) : Fin m → K) j = 0 := by
      simpa [Pi.single] using
        (Function.update_of_ne hji (1 : K) (0 : Fin m → K))
    rw [hsingle, mul_zero]
  · intro hi
    simp at hi

/-- A nonzero coefficient vector gives a nonzero dot-product linear map. -/
theorem ne_zero_of_coeff_ne_zero {m : ℕ} {ξ : Fin m → K} (hξ : ξ ≠ 0) :
    coordinateDotLinearMap (K := K) m ξ ≠ 0 := by
  classical
  have hex : ∃ i : Fin m, ξ i ≠ 0 := by
    by_contra hnone
    apply hξ
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  intro hmap
  have hvalue :
      coordinateDotLinearMap (K := K) m ξ (Pi.single i 1) = 0 := by
    rw [hmap]
    rfl
  exact hi (by
    rw [apply_single] at hvalue
    exact hvalue)

/--
MR Proposition 3.1 in dot-product form: for nonzero `ξ`, a random
subfield-direction vector `y` satisfies `∑ i, ξ i * y i = t` with probability
exactly `1 / |K|`.
-/
theorem eventProb_eq_of_coeff_ne_zero
    [Fintype K] [DecidableEq K] {m : ℕ} {ξ : Fin m → K} (hξ : ξ ≠ 0) (t : K) :
    eventProb (fun y : Fin m → K => ∑ i : Fin m, ξ i * y i = t) =
      1 / (Fintype.card K : ℝ) := by
  classical
  let f : (Fin m → K) →ₗ[K] K := coordinateDotLinearMap (K := K) m ξ
  have hf : ∃ y : Fin m → K, f y ≠ 0 := by
    by_contra hnone
    have hzero : f = 0 := by
      apply LinearMap.ext
      intro y
      by_contra hy
      exact hnone ⟨y, hy⟩
    exact ne_zero_of_coeff_ne_zero (K := K) hξ hzero
  rcases hf with ⟨y₀, hy₀⟩
  have hprob :=
    HadLintest.linearMapFiber_eventProb (K := K) (V := Fin m → K)
      (f := f) (x₀ := y₀) hy₀ t
  simpa [f, coordinateDotLinearMap] using hprob

/--
The zero-fiber version used in the MR line-sampler variance calculation.
-/
theorem eventProb_eq_zero_of_coeff_ne_zero
    [Fintype K] [DecidableEq K] {m : ℕ} {ξ : Fin m → K} (hξ : ξ ≠ 0) :
    eventProb (fun y : Fin m → K => ∑ i : Fin m, ξ i * y i = 0) =
      1 / (Fintype.card K : ℝ) :=
  eventProb_eq_of_coeff_ne_zero (K := K) hξ 0

/--
Inequality form of the dot-product zero-fiber estimate.
-/
theorem eventProb_eq_zero_le_inv_card_of_coeff_ne_zero
    [Fintype K] [DecidableEq K] {m : ℕ} {ξ : Fin m → K} (hξ : ξ ≠ 0) :
    eventProb (fun y : Fin m → K => ∑ i : Fin m, ξ i * y i = 0) ≤
      1 / (Fintype.card K : ℝ) := by
  rw [eventProb_eq_zero_of_coeff_ne_zero (K := K) hξ]

end coordinateDotLinearMap

/--
Dot product with large-field coefficients, restricted to subfield-valued
directions.  This is a `K`-linear map from `K^m` into the large field `F`.
-/
def embeddedCoordinateDotLinearMap
    (F : Type*) [Field F] [Algebra K F] (m : ℕ) (ξ : Fin m → F) :
    (Fin m → K) →ₗ[K] F where
  toFun y := ∑ i : Fin m, ξ i * algebraMap K F (y i)
  map_add' x y := by
    simp [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring

namespace embeddedCoordinateDotLinearMap

variable {F : Type*} [Field F] [Algebra K F]

/-- Evaluation of the embedded dot-product map on a coordinate basis vector. -/
theorem apply_single {m : ℕ} (ξ : Fin m → F) (i : Fin m) :
    embeddedCoordinateDotLinearMap (K := K) F m ξ
        (Pi.single i (1 : K) : Fin m → K) = ξ i := by
  classical
  change
    (∑ j : Fin m,
      ξ j * algebraMap K F ((Pi.single i (1 : K) : Fin m → K) j)) = ξ i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _hj hji
    have hsingle : (Pi.single i (1 : K) : Fin m → K) j = 0 := by
      simpa [Pi.single] using
        (Function.update_of_ne hji (1 : K) (0 : Fin m → K))
    rw [hsingle, map_zero, mul_zero]
  · intro hi
    simp at hi

/-- Nonzero large-field coefficients give a nonzero embedded dot-product map. -/
theorem ne_zero_of_coeff_ne_zero {m : ℕ} {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    embeddedCoordinateDotLinearMap (K := K) F m ξ ≠ 0 := by
  classical
  have hex : ∃ i : Fin m, ξ i ≠ 0 := by
    by_contra hnone
    apply hξ
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  rcases hex with ⟨i, hi⟩
  intro hmap
  have hvalue :
      embeddedCoordinateDotLinearMap (K := K) F m ξ
          (Pi.single i (1 : K) : Fin m → K) = 0 := by
    rw [hmap]
    rfl
  exact hi (by
    rw [apply_single] at hvalue
    exact hvalue)

/--
MR Proposition 3.1 in the extension-field form used by the Fourier sampler:
for nonzero large-field frequency `ξ`, a uniformly random subfield direction
`y : K^m` lies in the hyperplane
`∑ i, ξ i * y_i = 0` with probability at most `1 / |K|`.
-/
theorem eventProb_eq_zero_le_inv_card_of_coeff_ne_zero
    [Fintype K] [DecidableEq F] {m : ℕ} {ξ : Fin m → F} (hξ : ξ ≠ 0) :
    eventProb
        (fun y : Fin m → K =>
          ∑ i : Fin m, ξ i * algebraMap K F (y i) = 0) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let L : (Fin m → K) →ₗ[K] F :=
    embeddedCoordinateDotLinearMap (K := K) F m ξ
  have hL_ne : L ≠ 0 :=
    ne_zero_of_coeff_ne_zero (K := K) (F := F) hξ
  have hex : ∃ y : Fin m → K, L y ≠ 0 := by
    by_contra hnone
    apply hL_ne
    apply LinearMap.ext
    intro y
    by_contra hy
    exact hnone ⟨y, hy⟩
  rcases hex with ⟨y₀, hy₀⟩
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hy₀_mem : y₀ ∈ LinearMap.ker L := by
      rw [htop]
      exact Submodule.mem_top
    exact hy₀ hy₀_mem
  have hker_lt : Module.finrank K (LinearMap.ker L) < m := by
    simpa [Module.finrank_fin_fun] using
      (Submodule.finrank_lt (K := K) (V := Fin m → K) hker_ne_top)
  have hker_le : Module.finrank K (LinearMap.ker L) ≤ m - 1 :=
    Nat.le_pred_of_lt hker_lt
  have hprob :
      eventProb (fun y : Fin m → K => y ∈ LinearMap.ker L) ≤
        (Fintype.card K : ℝ) ^ (m - 1) /
          (Fintype.card (Fin m → K) : ℝ) :=
    PCP.ReedMuller.eventProb_mem_submodule_le_pow_finrank_div
      (K := K) (V := Fin m → K) (LinearMap.ker L) hker_le
  have hcardV :
      (Fintype.card (Fin m → K) : ℝ) = (Fintype.card K : ℝ) ^ m := by
    exact_mod_cast (by rw [Fintype.card_fun, Fintype.card_fin])
  have hm_pos : 0 < m := by
    rcases y₀ with y₀
    by_contra hm
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    have : Subsingleton (Fin m → K) := by
      rw [hm0]
      infer_instance
    have hzero : y₀ = 0 := Subsingleton.elim y₀ 0
    exact hy₀ (by simp [hzero, L, embeddedCoordinateDotLinearMap])
  have hratio :
      (Fintype.card K : ℝ) ^ (m - 1) /
          (Fintype.card (Fin m → K) : ℝ) =
        1 / (Fintype.card K : ℝ) := by
    rw [hcardV]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
    rw [Nat.succ_sub_one]
    rw [pow_succ]
    field_simp [hcard_ne]
  calc
    eventProb
        (fun y : Fin m → K =>
          ∑ i : Fin m, ξ i * algebraMap K F (y i) = 0)
        = eventProb (fun y : Fin m → K => y ∈ LinearMap.ker L) := by
          apply congrArg eventProb
          funext y
          rfl
    _ ≤ (Fintype.card K : ℝ) ^ (m - 1) /
          (Fintype.card (Fin m → K) : ℝ) := hprob
    _ = 1 / (Fintype.card K : ℝ) := hratio

end embeddedCoordinateDotLinearMap

end

end
end PCP.MRLowDegree
