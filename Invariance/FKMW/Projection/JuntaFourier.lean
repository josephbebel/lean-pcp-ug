import Boolean.Cube.JuntaCoeff
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer

/-!
# Fourier support of a junta

If `f` depends only on the coordinates in `coords`, its `p`-biased Fourier coefficients vanish off
`coords.powerset`, so its Fourier expansion is a sum over `coords.powerset`, and the restricted sum
of squared coefficients is at most `cubeL2Sq`.
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real MeasureTheory

namespace MultilinearPoly
open Boolean.MultilinearPoly Boolean

/-- If `f` depends only on the coordinates in `coords`, then every `p`-biased cube Fourier
coefficient on a set `S` not contained in `coords` vanishes. -/
lemma cubeFourierCoeff_eq_zero_of_dependsOnCoords {n : ℕ} {p : ℝ}
    (coords : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ)
    (hf_depends : ∀ x y : Fin n → Bool, (∀ i ∈ coords, x i = y i) → f x = f y)
    (S : Finset (Fin n)) (hS : ¬ S ⊆ coords) :
    0 < p → p < 1 → cubeFourierCoeff n p f S = 0 := by
  classical
  intro hp_pos hp_lt_one
  cases n with
  | zero =>
      -- `Fin 0` has no elements, so every `S ⊆ coords`; contradiction.
      exfalso
      refine hS ?_
      intro i hi
      exact (False.elim (Fin.elim0 i))
  | succ n =>
      rcases Finset.not_subset.mp hS with ⟨i, hiS, hiCoords⟩
      have hindep :
          ∀ (b1 b2 : Bool) (y : Fin n → Bool),
            f (i.insertNth b1 y) = f (i.insertNth b2 y) := by
        intro b1 b2 y
        refine hf_depends (x := i.insertNth b1 y) (y := i.insertNth b2 y) ?_
        intro j hj
        have hji : j ≠ i := by
          intro h
          exact hiCoords (h ▸ hj)
        rcases (Fin.eq_self_or_eq_succAbove i j) with rfl | ⟨j0, rfl⟩
        · cases (hji rfl)
        · simp [Fin.insertNth_apply_succAbove]
      exact cubeFourierCoeff_eq_zero_of_insertNth_indep (n := n) (p := p) hp_pos hp_lt_one f i hindep S hiS

/-- Fourier inversion for a junta: if `f` depends only on `coords`, then
`f x = ∑_{S ⊆ coords} f̂(S) χ_S(x)` in the `p`-biased basis, for `0 < p < 1`. -/
lemma cubeFourierInversion_powerset_of_dependsOnCoords {n : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (coords : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ)
    (hf_depends : ∀ x y : Fin n → Bool, (∀ i ∈ coords, x i = y i) → f x = f y)
    (x : Fin n → Bool) :
    f x =
      ∑ S ∈ coords.powerset,
        cubeFourierCoeff n p f S * cubeCharacter n p S x := by
  classical
  have hfull :
      f x =
        ∑ S : Finset (Fin n), cubeFourierCoeff n p f S * cubeCharacter n p S x := by
    simpa using (Boolean.cubeFourierInversion (n := n) (p := p) hp_pos hp_lt_one f x)
  -- Drop the terms `S ∉ coords.powerset` using coefficient-vanishing.
  have hcoeff0 :
      ∀ S : Finset (Fin n), S ∉ coords.powerset → cubeFourierCoeff n p f S = 0 := by
    intro S hSnot
    have hS : ¬ S ⊆ coords := by
      simpa [Finset.mem_powerset] using hSnot
    exact cubeFourierCoeff_eq_zero_of_dependsOnCoords (coords := coords) (f := f) (hf_depends := hf_depends)
      (S := S) hS hp_pos hp_lt_one
  -- Convert `univ` sum to `coords.powerset` sum.
  have hsum :
      (∑ S : Finset (Fin n), cubeFourierCoeff n p f S * cubeCharacter n p S x)
        =
      ∑ S ∈ coords.powerset,
        cubeFourierCoeff n p f S * cubeCharacter n p S x := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro S hS
      exact Finset.mem_univ S
    · intro S hSuniv hSnot
      have : cubeFourierCoeff n p f S = 0 := hcoeff0 S hSnot
      simp [this]
  calc
    f x = ∑ S : Finset (Fin n), cubeFourierCoeff n p f S * cubeCharacter n p S x := hfull
    _ = ∑ S ∈ coords.powerset, cubeFourierCoeff n p f S * cubeCharacter n p S x := hsum

/-- Parseval restricted to `coords.powerset`: `∑_{S ⊆ coords} f̂(S)² ≤ cubeL2Sq f`. -/
lemma sum_powerset_cubeFourierCoeff_sq_le_cubeL2Sq {n : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (coords : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    (∑ S ∈ coords.powerset, (cubeFourierCoeff n p f S) ^ 2) ≤ cubeL2Sq n p f := by
  classical
  -- Start from Parseval: `cubeL2Sq = ∑_S hat(S)^2`.
  have hParseval := Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq (n := n) (p := p) hp_pos hp_lt_one f
  -- Bound the restricted sum by the full sum, then rewrite via Parseval.
  have hle :
      (∑ S ∈ coords.powerset, (cubeFourierCoeff n p f S) ^ 2)
        ≤ ∑ S : Finset (Fin n), (cubeFourierCoeff n p f S) ^ 2 := by
    -- `coords.powerset ⊆ univ`, and the omitted terms are squares, hence nonnegative.
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro S hS
      exact Finset.mem_univ S
    · intro S _ _ 
      exact sq_nonneg _
  simpa [hParseval] using hle

end MultilinearPoly

end Invariance.FKMW
