import Invariance.FKMW.Wiring
import Invariance.FKMW.Applications.Defs

/-!
# Theorem 4.3 (harmonic projection), for both endpoints

Theorem 4.3 of Filmus–Kindler–Mossel–Wimmer (`harmonic_projection`): for a multilinear
polynomial `F` depending on `d` coordinates and `p = r/n ≤ 1/2`, the unique harmonic multilinear
polynomial `f̃` agreeing with `F` on the slice satisfies
`‖F - f̃‖²_π ≤ 32 · d² 2^d/(p(1-p)n) · ‖F‖²_π` for `π ∈ {μ_p, 𝒢_p}`. Here `f̃` is defined
explicitly as the harmonic extension of the slice function `S ↦ F(1_S)`. The Gaussian case follows
from the cube case because `‖P‖²_{μ_p} = ‖P‖²_{𝒢_p}` for every multilinear `P`
(`cubeL2Sq_eval_eq_gaussianMeanP_sq`).

The regime hypothesis `n ≥ d² 2^d / (p(1-p))` is kept: without it the `O(d² 2^d/(p(1-p)n))`
bound would assert `‖F - f̃‖² = O(‖F‖²)` for all `n`, and `‖f̃‖²_π` is not controlled outside the
regime `d² ≲ p(1-p) n` (the Gaussian/slice norm ratio of a degree-`s` harmonic polynomial is
`exp(Θ(s²/n))`).
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Boolean Slice

open scoped BigOperators
open MeasureTheory

noncomputable section

/-! ### `μ_p` and `𝒢_p` norms of an arbitrary multilinear polynomial agree -/

/-- The polynomial `Q` with `Q(w) = P(w + p)` (translation of a multilinear polynomial). -/
def shiftPoly {n : ℕ} (p : ℝ) (P : MultilinearPoly n) : MultilinearPoly n :=
  ⟨fun S => ∑ T : Finset (Fin n), if S ⊆ T then p ^ (T.card - S.card) * P.coeff T else 0⟩

lemma eval_shiftPoly {n : ℕ} (p : ℝ) (P : MultilinearPoly n) (w : Fin n → ℝ) :
    (shiftPoly p P).eval w = P.eval (fun i => w i + p) := by
  classical
  unfold shiftPoly MultilinearPoly.eval
  simp only
  -- Expand `∏_{i∈T}(w i + p)` over subsets.
  have h : ∀ T : Finset (Fin n), (∏ i ∈ T, (w i + p)) =
      ∑ S ∈ T.powerset, (∏ i ∈ S, w i) * p ^ (T.card - S.card) := by
    intro T
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hS' : S ⊆ T := Finset.mem_powerset.mp hS
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hS']
  have h2 : ∀ T : Finset (Fin n), P.coeff T * ∏ i ∈ T, (w i + p) =
      ∑ S : Finset (Fin n), if S ⊆ T then
        (p ^ (T.card - S.card) * P.coeff T) * ∏ i ∈ S, w i else 0 := by
    intro T
    rw [h T, Finset.mul_sum, ← Finset.sum_filter]
    have e1 : (Finset.univ.filter fun S : Finset (Fin n) => S ⊆ T) = T.powerset := by
      ext S; simp
    rw [e1]
    refine Finset.sum_congr rfl ?_
    intro S _
    ring
  rw [Finset.sum_congr rfl (fun T _ => h2 T), Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro T _
  split_ifs <;> ring

/-- For every multilinear polynomial `P`, `‖P‖²_{μ_p} = ‖P‖²_{𝒢_p}` (both equal the sum of squares of
the coefficients of `P` in the standardized monomial basis). -/
lemma cubeL2Sq_eval_eq_gaussianMeanP_sq {n : ℕ} (P : MultilinearPoly n) (p : ℝ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    cubeL2Sq n p (fun x => P.eval (fun i => if x i then 1 else 0)) =
      gaussianMeanP n p (fun x => (P.eval x) ^ 2) := by
  classical
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  set c : ℝ := Real.sqrt (p * (1 - p)) with hc
  have hc_ne : c ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
  set R : MultilinearPoly n := MultilinearPoly.scaleByCard c (shiftPoly p P) with hR
  have hRz : ∀ z : Fin n → ℝ, R.eval z = P.eval (fun i => c * z i + p) := by
    intro z
    rw [hR, MultilinearPoly.eval_scaleByCard, eval_shiftPoly]
  have hcube_fun : ∀ x : Fin n → Bool,
      P.eval (fun i => if x i then 1 else 0) =
        R.eval (fun i => ((if x i then 1 else 0) - p) / c) := by
    intro x
    rw [hRz]
    congr 1
    funext i
    field_simp
    ring
  have hparse : cubeL2Sq n p (fun x => R.eval (fun i => ((if x i then 1 else 0) - p) / c)) =
      ∑ S : Finset (Fin n), (R.coeff S) ^ 2 := by
    refine
      (Boolean.MultilinearPoly.cubeL2Sq_eq_sum_sq_of_eq_sum_cubeCharacter (n := n) (p := p)
        hp_pos hp_lt_one (g := fun x => R.eval (fun i => ((if x i then 1 else 0) - p) / c))
        (s := (Finset.univ : Finset (Finset (Fin n)))) (c := fun S => R.coeff S) ?_)
    intro x
    simp [MultilinearPoly.eval, Boolean.MultilinearPoly.cubeCharacter, hc]
  have hcube : cubeL2Sq n p (fun x => P.eval (fun i => if x i then 1 else 0)) =
      ∑ S : Finset (Fin n), (R.coeff S) ^ 2 := by
    rw [← hparse]
    unfold cubeL2Sq
    simp only [hcube_fun]
  have hgauss : gaussianMeanP n p (fun x => (P.eval x) ^ 2) =
      ∑ S : Finset (Fin n), (R.coeff S) ^ 2 := by
    unfold gaussianMeanP
    rw [← Slice.gaussianMean_eval_sq_eq_sum_coeff_sq R]
    congr 1
    funext z
    rw [hRz]
    congr 2
    funext i
    rw [hc]
    ring
  rw [hcube, hgauss]

/-! ### The cube bound with the explicit constant `32` -/

section Explicit

open Invariance.FKMW

/-- The cube case of Theorem 4.3 from a character decomposition: if `f = ∑_{S ⊆ coords} f̂(S) ω_S`
on the cube, the harmonic extension of `f_tilde` is `∑_S f̂(S) ω̃_S`, each `‖ω_S - ω̃_S‖²_{μ_p}` is
at most `εchar S`, and `2^{|coords|} ∑_S f̂(S)² εchar S ≤ 32 · d²2^d/(p(1-p)n) · ‖f‖²_{μ_p}`, then
`‖f - f̃‖²_{μ_p} ≤ 32 · d²2^d/(p(1-p)n) · ‖f‖²_{μ_p}`. -/
lemma harmonic_projection_approximation_of_character_family_explicit {n r d : ℕ}
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → ℝ) → ℝ)
    (coords : Finset (Fin n))
    (hat : Finset (Fin n) → ℝ)
    (tilde : Finset (Fin n) → (Fin n → Bool) → ℝ)
    (εchar : Finset (Fin n) → ℝ)
    (h_repr_cube :
      ∀ x : Fin n → Bool,
        f (fun i => if x i then 1 else 0) =
          ∑ S ∈ coords.powerset, hat S * Boolean.MultilinearPoly.cubeCharacter n p S x)
    (f_tilde : Slice n r → ℝ)
    (htilde :
      ∀ x : Fin n → Bool,
        harmonicExtension f_tilde (fun i => if x i then 1 else 0) =
          ∑ S ∈ coords.powerset, hat S * tilde S x)
    (hε :
      ∀ S ∈ coords.powerset,
        cubeL2Sq n p
          (fun x => Boolean.MultilinearPoly.cubeCharacter n p S x - tilde S x) ≤ εchar S)
    (hsum_bound :
      ((2 : ℕ) ^ coords.card : ℝ) *
        ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S
        ≤
      ((32 : ℝ) * ((d^2 * 2^d : ℝ) / (p * (1 - p) * n))) *
        cubeL2Sq n p (fun x => f (fun i => if x i then 1 else 0))) :
    let cubeL2sq_diff := cubeL2Sq n p (fun x =>
        (f (fun i => if x i then 1 else 0) -
         harmonicExtension f_tilde (fun i => if x i then 1 else 0)) )
    let cubeL2sq := cubeL2Sq n p (fun x => f (fun i => if x i then 1 else 0))
    cubeL2sq_diff ≤ ((32 : ℝ) * (d^2 * 2^d / (p * (1 - p) * n))) * cubeL2sq := by
  classical
  let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then 1 else 0)
  let fChar : (Fin n → Bool) → ℝ :=
    fun x => ∑ S ∈ coords.powerset, hat S * Boolean.MultilinearPoly.cubeCharacter n p S x
  let fTildeCube : (Fin n → Bool) → ℝ :=
    fun x => ∑ S ∈ coords.powerset, hat S * tilde S x
  have hfCube_eq : fCube = fChar := by
    funext x
    simpa [fCube, fChar] using h_repr_cube x
  have hfTilde_eq :
      (fun x : Fin n → Bool =>
        harmonicExtension f_tilde (fun i => if x i then 1 else 0)) = fTildeCube := by
    funext x
    simpa [fTildeCube] using htilde x
  have hcs :
      cubeL2Sq n p (fun x => fChar x - fTildeCube x) ≤
        ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S := by
    simpa [fChar, fTildeCube] using
      (Boolean.MultilinearPoly.cubeL2Sq_sum_cubeCharacter_sub_sum_le
        (n := n) (p := p) (hp0 := le_of_lt hp_pos)
        (hp1 := le_of_lt hp_lt_one) (coords := coords) (hat := hat) (tilde := tilde)
        (ε := εchar) hε)
  have hdiff :
      cubeL2Sq n p (fun x => fCube x - harmonicExtension f_tilde (fun i => if x i then 1 else 0))
        ≤ ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S := by
    rw [hfCube_eq]
    have hEq :
        cubeL2Sq n p (fun x => fChar x - harmonicExtension f_tilde (fun i => if x i then 1 else 0)) =
          cubeL2Sq n p (fun x => fChar x - fTildeCube x) := by
      congr 1
      funext x
      have hx : harmonicExtension f_tilde (fun i => if x i then 1 else 0) = fTildeCube x := by
        simpa using congrArg (fun g => g x) hfTilde_eq
      simp only [hx]
    rw [hEq]
    exact hcs
  calc
    cubeL2Sq n p (fun x => fCube x - harmonicExtension f_tilde (fun i => if x i then 1 else 0))
        ≤ ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S := hdiff
    _ ≤ ((32 : ℝ) * ((d^2 * 2^d : ℝ) / (p * (1 - p) * n))) * cubeL2Sq n p fCube := by
          simpa [fCube] using hsum_bound
    _ = ((32 : ℝ) * (d^2 * 2^d / (p * (1 - p) * n))) * cubeL2Sq n p fCube := by ring


/-- The cube case of Theorem 4.3 with constant `32`: for `f` depending only on the `d` coordinates
in `coords`, `p = r/n ≤ 1/2`, `d ≤ min(r, n-r)` and `n ≥ d²2^d/(p(1-p))`,
`‖f - f̃‖²_{μ_p} ≤ 32 · d²2^d/(p(1-p)n) · ‖f‖²_{μ_p}`, where `f̃` is the harmonic extension of
`S ↦ f(1_S)`. -/
lemma harmonic_projection_approximation_explicit {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n)
    (hd : d ≤ r) (hd' : d ≤ n - r)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d : ℝ)^2 * (2 : ℝ)^d / (p * (1 - p)))
    (f : (Fin n → ℝ) → ℝ)
    (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hf_depends : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → f x = f y) :
    let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then (1 : ℝ) else 0)
    let f_tilde : Slice n r → ℝ := fun T => f (fun i => if i ∈ T.1 then (1 : ℝ) else 0)
    cubeL2Sq n p (fun x =>
          fCube x - harmonicExtension f_tilde (fun i => if x i then (1 : ℝ) else 0)) ≤
        (32 : ℝ) * ((d : ℝ)^2 * (2 : ℝ)^d / (p * (1 - p) * n)) * cubeL2Sq n p fCube := by
  classical
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_lt_half (by norm_num)
  let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then (1 : ℝ) else 0)
  let hat : Finset (Fin n) → ℝ := Boolean.MultilinearPoly.cubeFourierCoeff n p fCube
  have h_repr_cube :
      ∀ x : Fin n → Bool,
        fCube x =
          ∑ S ∈ coords.powerset, hat S * Boolean.MultilinearPoly.cubeCharacter n p S x := by
    intro x
    simpa [fCube, hat] using
      (Invariance.FKMW.MultilinearPoly.h_repr_cube_of_depends (n := n) (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
        (f := f) (coords := coords) (hf_depends := hf_depends) x)
  let tilde : Finset (Fin n) → (Fin n → Bool) → ℝ :=
    fun S x =>
      harmonicExtension (fun T : Slice n r => Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1))
        (fun i => if x i then (1 : ℝ) else 0)
  have h_repr_tilde :
      ∃ f_tilde : Slice n r → ℝ,
        ∀ x : Fin n → Bool,
          harmonicExtension f_tilde (fun i => if x i then (1 : ℝ) else 0) =
            ∑ S ∈ coords.powerset, hat S * tilde S x := by
    simpa [tilde] using
      (Invariance.FKMW.MultilinearPoly.exists_f_tilde_harmonicExtension_eq_sum_powerset
        (n := n) (r := r) (hrn := hrn) (p := p)
        (coords := coords) (hat := hat) (tilde := tilde) (h_tilde := by intro S x; rfl))
  have hε :
      ∀ S ∈ coords.powerset,
        cubeL2Sq n p (fun x => Boolean.MultilinearPoly.cubeCharacter n p S x - tilde S x) ≤
          (32 : ℝ) * ((d : ℝ)^2 / (p * (1 - p) * n)) := by
    intro S hS
    simpa [tilde] using
      (Invariance.FKMW.MultilinearPoly.hε_of_mem_powerset (n := n) (r := r) (d := d) (p := p)
        (hn := hn) (hrn := hrn) (hd := hd) (hd' := hd')
        (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_lt_half) (hn_large := hn_large)
        (coords := coords) (hcoords := hcoords) (S := S) (hS := hS) (tilde := tilde)
        (h_tilde := by intro S x; rfl))
  let εchar : Finset (Fin n) → ℝ :=
    fun _S => (32 : ℝ) * ((d : ℝ)^2 / (p * (1 - p) * n))
  have hε' :
      ∀ S ∈ coords.powerset,
        cubeL2Sq n p (fun x => Boolean.MultilinearPoly.cubeCharacter n p S x - tilde S x) ≤ εchar S := by
    intro S hS
    simpa [εchar] using hε S hS
  have hsum_bound :
      ((2 : ℕ) ^ coords.card : ℝ) *
        ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S
        ≤
      ((32 : ℝ) * ((d^2 * 2^d : ℝ) / (p * (1 - p) * n))) *
        cubeL2Sq n p fCube := by
    -- Parseval restricted to `coords.powerset`.
    set c0 : ℝ := (32 : ℝ) * ((d : ℝ) ^ 2 / (p * (1 - p) * n))
    have hc0 : 0 ≤ c0 := by
      simpa [c0] using
        Invariance.FKMW.constantCoeffNonneg (n := n) (d := d) (p := p) (c := (32 : ℝ))
          hn hp_pos hp_lt_one (by norm_num)

    have hsum_eps :
        (∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S) =
          c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2) := by
      have hmul :
          c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2) =
            ∑ S ∈ coords.powerset, c0 * (hat S) ^ 2 := by
        simpa using
          (Finset.mul_sum (a := c0) (s := coords.powerset) (f := fun S => (hat S) ^ 2))
      calc
        (∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S)
            = ∑ S ∈ coords.powerset, (hat S) ^ 2 * c0 := by
                simp [εchar, c0]
        _ = ∑ S ∈ coords.powerset, c0 * (hat S) ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro S hS
              simp [mul_comm]
        _ = c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2) := by
              simpa using hmul.symm

    have hcoeff_le :
        (∑ S ∈ coords.powerset, (hat S) ^ 2) ≤ cubeL2Sq n p fCube := by
      simpa [hat] using
        (Invariance.FKMW.MultilinearPoly.sum_powerset_cubeFourierCoeff_sq_le_cubeL2Sq
          (n := n) (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (coords := coords) fCube)

    have hpow_nonneg : 0 ≤ ((2 : ℕ) ^ coords.card : ℝ) := by positivity
    have hmain :
        ((2 : ℕ) ^ coords.card : ℝ) * (c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2))
          ≤ ((2 : ℕ) ^ coords.card : ℝ) * (c0 * cubeL2Sq n p fCube) := by
      have hscale : c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2) ≤ c0 * cubeL2Sq n p fCube :=
        mul_le_mul_of_nonneg_left hcoeff_le hc0
      exact mul_le_mul_of_nonneg_left hscale hpow_nonneg

    have hpow : ((2 : ℕ) ^ coords.card : ℝ) = (2 : ℝ) ^ d := by
      simp [hcoords]
    calc
      ((2 : ℕ) ^ coords.card : ℝ) * ∑ S ∈ coords.powerset, (hat S) ^ 2 * εchar S
          = ((2 : ℕ) ^ coords.card : ℝ) * (c0 * (∑ S ∈ coords.powerset, (hat S) ^ 2)) := by
              simp [hsum_eps]
      _ ≤ ((2 : ℕ) ^ coords.card : ℝ) * (c0 * cubeL2Sq n p fCube) := hmain
      _ = ((32 : ℝ) * ((d^2 * 2^d : ℝ) / (p * (1 - p) * n))) * cubeL2Sq n p fCube := by
            have hconst :
                ((2 : ℕ) ^ coords.card : ℝ) * c0 =
                  (32 : ℝ) * ((d ^ 2 * 2 ^ d : ℝ) / (p * (1 - p) * n)) := by
              simp [hcoords, c0, div_eq_mul_inv]
              ring_nf
            have hconst_mul :
                (((2 : ℕ) ^ coords.card : ℝ) * c0) * cubeL2Sq n p fCube =
                  ((32 : ℝ) * ((d ^ 2 * 2 ^ d : ℝ) / (p * (1 - p) * n))) * cubeL2Sq n p fCube := by
              have :=
                congrArg (fun t => t * cubeL2Sq n p fCube) hconst
              simpa [mul_assoc] using this
            calc
              ((2 : ℕ) ^ coords.card : ℝ) * (c0 * cubeL2Sq n p fCube)
                  = (((2 : ℕ) ^ coords.card : ℝ) * c0) * cubeL2Sq n p fCube := by
                      simp [mul_assoc]
              _ = ((32 : ℝ) * ((d ^ 2 * 2 ^ d : ℝ) / (p * (1 - p) * n))) * cubeL2Sq n p fCube := hconst_mul
  have hft : ∀ x : Fin n → Bool,
      harmonicExtension (n := n) (r := r)
          (fun T : Slice n r => f (fun i => if i ∈ T.1 then (1 : ℝ) else 0))
          (fun i => if x i then (1 : ℝ) else 0) =
        ∑ S ∈ coords.powerset, hat S * tilde S x := by
    obtain ⟨g, hg⟩ := h_repr_tilde
    have hgeq : g = fun T : Slice n r => f (fun i => if i ∈ T.1 then (1 : ℝ) else 0) := by
      funext T
      have h1 := harmonicExtension_slice_eq (n := n) (r := r) g T
      have h2 := hg (fun i => decide (i ∈ T.1))
      have hind : (fun i => if (decide (i ∈ T.1)) = true then (1 : ℝ) else 0) =
          fun i => if i ∈ T.1 then (1 : ℝ) else 0 := by
        funext i; by_cases hi : i ∈ T.1 <;> simp [hi]
      have e1 : g T = ∑ S ∈ coords.powerset, hat S * tilde S (fun i => decide (i ∈ T.1)) := by
        rw [← h2, hind, h1]
      rw [e1]
      have hrep := h_repr_cube (fun i => decide (i ∈ T.1))
      simp only [fCube] at hrep
      rw [hind] at hrep
      rw [hrep]
      refine Finset.sum_congr rfl ?_
      intro S _
      congr 1
      simp only [tilde]
      rw [hind]
      simpa using harmonicExtension_slice_eq (n := n) (r := r)
        (fun T : Slice n r => Boolean.MultilinearPoly.cubeCharacter n p S (fun i => i ∈ T.1)) T
    subst hgeq
    exact hg
  intro fCube f_tilde
  exact harmonic_projection_approximation_of_character_family_explicit
      (n := n) (r := r) (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (f := f) (coords := coords)
      (hat := hat) (tilde := tilde) (εchar := εchar)
      (h_repr_cube := by
        intro x
        simpa [fCube] using h_repr_cube x)
      (f_tilde := f_tilde) (htilde := hft)
      (hε := hε') (hsum_bound := by simpa [εchar] using hsum_bound)


end Explicit

/-! ### Paper form -/

section PaperForm

open Invariance.FKMW

/-- The slice function `S ↦ F(1_S)`; `f̃` is its harmonic extension. -/
def sliceRestrict {n r : ℕ} (F : MultilinearPoly n) : Slice n r → ℝ :=
  fun S => F.eval (fun i => if i ∈ S.1 then 1 else 0)

/-- `f̃`: the unique harmonic multilinear polynomial (degree `≤ min r (n-r)`) agreeing with `F` on the
slice `([n] choose r)`. -/
def harmonicProjectionFn {n : ℕ} (r : ℕ) (F : MultilinearPoly n) : (Fin n → ℝ) → ℝ :=
  harmonicExtension (sliceRestrict (r := r) F)

/-- `‖G‖²_π` for `π = μ_p` (`Endpoint.cube`) or `π = 𝒢_p` (`Endpoint.gaussian`). -/
def endpointNormSq (n : ℕ) (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) : ℝ :=
  match ep with
  | Endpoint.gaussian => gaussianMeanP n p (fun x => (G x) ^ 2)
  | Endpoint.cube => cubeL2Sq n p (fun b => G (fun i => if b i then 1 else 0))

/-- The multilinear polynomial `F - f̃`. -/
def projectionError {n : ℕ} (r : ℕ) (F : MultilinearPoly n) : MultilinearPoly n :=
  ⟨fun S => F.coeff S - (toMultilinearPoly (harmonicProjectionFn r F)).coeff S⟩

lemma eval_projectionError {n : ℕ} (r : ℕ) (F : MultilinearPoly n) (x : Fin n → ℝ) :
    (projectionError r F).eval x = F.eval x - harmonicProjectionFn r F x := by
  classical
  have hmul : IsMultilinearFn (harmonicProjectionFn r F) :=
    (harmonicExtension_spec (sliceRestrict (r := r) F)).multilinear
  have h := toMultilinearPoly_eval_eq_of_multilinear (n := n) hmul x
  unfold MultilinearPoly.eval projectionError
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← h]
  rfl

/-- **Theorem 4.3** (both endpoints). There is an absolute `C > 0` (the proof gives `C = 32`) such
that for `p = r/n ∈ (0, 1/2]`, `d ≤ min(r, n-r)`, `n ≥ d²2^d/(p(1-p))` and a multilinear `F`
depending only on the `d` coordinates in `coords`,
`‖F - f̃‖²_π ≤ C · d²2^d/(p(1-p)n) · ‖F‖²_π` for `π ∈ {μ_p, 𝒢_p}`. -/
theorem harmonic_projection :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, 0 < n → r ≤ n → d ≤ r → d ≤ n - r →
      ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      ∀ ep : Endpoint,
        endpointNormSq n ep p (fun x => F.eval x - harmonicProjectionFn r F x) ≤
          C * ((d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p) * n)) *
            endpointNormSq n ep p F.eval := by
  refine ⟨32, by norm_num, ?_⟩
  intro n r d hn hrn hd hd' p hp hp_pos hp_half hn_large F coords hcoords hdep ep
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hcube := harmonic_projection_approximation_explicit (n := n) (r := r) (d := d) hn hrn hd hd'
    p hp hp_pos hp_half hn_large F.eval coords hcoords hdep
  simp only at hcube
  cases ep with
  | cube =>
    exact hcube
  | gaussian =>
    have e1 := cubeL2Sq_eval_eq_gaussianMeanP_sq (projectionError r F) p hp_pos hp_lt_one
    have e2 := cubeL2Sq_eval_eq_gaussianMeanP_sq F p hp_pos hp_lt_one
    simp only [endpointNormSq]
    have e1' : gaussianMeanP n p (fun x => (F.eval x - harmonicProjectionFn r F x) ^ 2) =
        cubeL2Sq n p (fun b => F.eval (fun i => if b i then 1 else 0) -
          harmonicProjectionFn r F (fun i => if b i then 1 else 0)) := by
      have : (fun x => (F.eval x - harmonicProjectionFn r F x) ^ 2) =
          fun x => ((projectionError r F).eval x) ^ 2 := by
        funext x; rw [eval_projectionError]
      rw [this, ← e1]
      unfold cubeL2Sq
      simp [eval_projectionError]
    rw [e1', ← e2]
    exact hcube

end PaperForm

end

end Applications

end

end Invariance.FKMW
