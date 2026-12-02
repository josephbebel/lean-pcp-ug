import Invariance.FKMW.Projection.JuntaFourier
import Invariance.FKMW.Projection.Harmonic
import Invariance.FKMW.Projection.CharacterBound
import Invariance.FKMW.Projection.Aggregation

/-!
# Reassembly for the harmonic projection

The remaining steps of the character-family proof of `harmonic_projection_approximation`: the cube
function of a junta, its Fourier representation over `coords.powerset`, the existence of a slice
function `f̃` whose harmonic extension is the corresponding character sum, and the summation of the
per-character error bounds.
-/

open Finset

namespace Invariance.FKMW

open BigOperators Real

namespace MultilinearPoly
open Boolean.MultilinearPoly Slice Boolean

section

variable {n r d : ℕ}

lemma fCube_depends_bool_of_depends
    (f : (Fin n → ℝ) → ℝ) (coords : Finset (Fin n))
    (hf_depends : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → f x = f y) :
    let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then (1 : ℝ) else 0)
    ∀ x y : Fin n → Bool, (∀ i ∈ coords, x i = y i) → fCube x = fCube y := by
  intro fCube x y hxy
  refine hf_depends
    (x := fun i => if x i then (1 : ℝ) else 0)
    (y := fun i => if y i then (1 : ℝ) else 0) ?_
  intro i hi
  have := hxy i hi
  simp [this]

/-- If `f` depends only on the coordinates in `coords`, its restriction to `{0,1}ⁿ` has `p`-biased
Fourier expansion `∑_{S ⊆ coords} f̂(S) χ_S`. -/
lemma h_repr_cube_of_depends
    {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → ℝ) → ℝ)
    (coords : Finset (Fin n))
    (hf_depends : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → f x = f y) :
    let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then (1 : ℝ) else 0)
    let hat : Finset (Fin n) → ℝ := cubeFourierCoeff n p fCube
    ∀ x : Fin n → Bool,
      fCube x =
        ∑ S ∈ coords.powerset, hat S * cubeCharacter n p S x := by
  intro fCube hat x
  have hfCube_depends_bool :
      ∀ x y : Fin n → Bool, (∀ i ∈ coords, x i = y i) → fCube x = fCube y :=
    fCube_depends_bool_of_depends (n := n) (f := f) (coords := coords) hf_depends
  simpa [hat] using
    (cubeFourierInversion_powerset_of_dependsOnCoords (n := n) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (coords := coords) (f := fCube) (hf_depends := hfCube_depends_bool) x)

lemma exists_f_tilde_harmonicExtension_eq_sum_powerset
    (hrn : r ≤ n)
    (p : ℝ)
    (coords : Finset (Fin n))
    (hat : Finset (Fin n) → ℝ)
    (tilde : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (h_tilde :
      ∀ S x,
        tilde S x =
          harmonicExtension (n := n) (r := r)
              (fun T : Slice n r => cubeCharacter n p S (fun i => i ∈ T.1))
              (fun i => if x i then (1 : ℝ) else 0)) :
    ∃ f_tilde : Slice n r → ℝ,
      ∀ x : Fin n → Bool,
        harmonicExtension (n := n) (r := r) f_tilde (fun i => if x i then (1 : ℝ) else 0) =
          ∑ S ∈ coords.powerset, hat S * tilde S x := by
  simpa [smul_eq_mul] using
    (Invariance.FKMW.exists_harmonicExtension_eq_sum_powerset_cubeCharacter (n := n) (r := r) (p := p)
      (hrn := hrn) (coords := coords) (hat := hat) (tilde := tilde) h_tilde)

/-- For `S ⊆ coords` with `|coords| = d`, the character `χ_S` differs from the harmonic extension
of its slice restriction (`tilde S`) by at most `32 d² / (p(1-p) n)` in squared `μ_p`-norm, under
the hypotheses of `cubeCharacter_invariance_bound_of_card_le`. -/
lemma hε_of_mem_powerset
    {p : ℝ} (hn : 0 < n) (hrn : r ≤ n)
    (hd : d ≤ r) (hd' : d ≤ n - r)
    (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ (1 / 2 : ℝ))
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (S : Finset (Fin n)) (hS : S ∈ coords.powerset)
    (tilde : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (h_tilde :
      ∀ S x,
        tilde S x =
          harmonicExtension (n := n) (r := r)
              (fun T : Slice n r => cubeCharacter n p S (fun i => i ∈ T.1))
              (fun i => if x i then (1 : ℝ) else 0)) :
    cubeL2Sq n p (fun x => cubeCharacter n p S x - tilde S x) ≤
      (32 : ℝ) * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) := by
  have hSd : S.card ≤ d := by
    have hsub : S ⊆ coords := Finset.mem_powerset.mp hS
    have hle := Finset.card_le_card hsub
    simpa [hcoords] using hle
  simpa [h_tilde] using
    (cubeCharacter_invariance_bound_of_card_le (n := n) (r := r) (d := d)
      (hn := hn) (hrn := hrn) (hd := hd) (hd' := hd')
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
      (hn_large := hn_large) (S := S) hSd)

lemma hsum_bound_const_mul
    {p : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (coords : Finset (Fin n))
    (fCube : (Fin n → Bool) → ℝ)
    (c : ℝ) (hc : 0 ≤ c) :
    ((2 : ℕ) ^ coords.card : ℝ) *
        (∑ S ∈ coords.powerset, (cubeFourierCoeff n p fCube S) ^ 2) * c
      ≤
      ((2 : ℕ) ^ coords.card : ℝ) * cubeL2Sq n p fCube * c := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (pow2_card_mul_sum_powerset_cubeFourierCoeff_sq_mul_le (n := n) (p := p)
      (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (coords := coords) (c := c) hc (f := fCube))

end

end MultilinearPoly

end Invariance.FKMW
