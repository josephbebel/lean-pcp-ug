import Invariance.FKMW.Lipschitz.Slice
import Invariance.FKMW.Projection.Reassembly
import Invariance.FKMW.Influence.SliceEnergy
import Invariance.FKMW.Helpers.CubeBudgetSigns

/-!
# Slice-to-cube, CDF-distance and projection-approximation steps

Auxiliary statements for the invariance principle on the slice of Filmus–Kindler–Mossel–Wimmer
(FKMW): the coarse slice-to-cube bound without a hypothesis on the mean of `f`
(`slice_to_cube_lipschitz_close_wiring`); the combination of two smoothing errors with a
smooth-test invariance estimate into a CDF-distance bound (`invariance_CDF_distance_of_smoothApprox`);
the approximation of a `d`-junta on the cube by the harmonic extension of a slice function, an
analogue of FKMW Theorem 5.3 (`harmonic_projection_approximation`); and the spectral formula for
the total slice influence (`total_slice_influence_spectral`).
-/

open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### Slice to cube without a mean hypothesis -/

/-- The coarse slice→cube bound `slice_to_cube_lipschitz_close` (for `|ψ| ≤ 1`) without a
hypothesis on the mean of `f`: `f` is centered and `ψ` translated, which leaves the left-hand
side unchanged. -/
lemma slice_to_cube_lipschitz_close_wiring {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ 1)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (hd_pos : 0 < d) (hC_ge_one : (1 : ℝ) ≤ C) :
    |avg (fun S : Slice n r => ψ (f S)) -
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x))| ≤
        C * Real.sqrt d * (1 / p + 1 / (1 - p)) := by
  classical
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  -- Normalize the `DecidableEq (Fin n)` instance to avoid definitional-equality blowups in goals.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  -- Center `f` and translate `ψ` so the LHS is unchanged.
  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  let ψμ : ℝ → ℝ := CenteredSlice.translateByAvg f ψ
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    have hr_pos : 0 < r := by
      -- `0 < p = r/n` forces `0 < r`.
      have hr0 : r ≠ 0 := by
        intro hr0
        have hp0 : p = 0 := by
          rw [hp, hr0]
          simp
        have hfalse : (0 : ℝ) < 0 := by simp [hp0] at hp_pos
        exact (lt_irrefl (0 : ℝ)) hfalse
      exact Nat.pos_of_ne_zero hr0
    have hr_lt_n : r < n := by
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hdiv : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
      have hrR : (r : ℝ) < (n : ℝ) := (div_lt_one hnR).1 hdiv
      exact_mod_cast hrR
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) hdeg)
  have hψμ_bdd : ∀ t : ℝ, |ψμ t| ≤ 1 := by
    intro t
    simpa [ψμ, show CenteredSlice.translateByAvg f ψ = fun t : ℝ => ψ (t + avg f) from rfl, μ] using hψ_bdd (t + μ)
  have havg0 : avg f0 = 0 := by
    simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))
  have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
    simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
  have hMean0 : (avg f0) ^ 2 ≤ 1 := by
    simp [havg0]
  have hLHS :
      avg (fun S : Slice n r => ψμ (f0 S)) = avg (fun S : Slice n r => ψ (f S)) := by
    have hfun :
        (fun S : Slice n r => ψμ (f0 S)) = fun S : Slice n r => ψ (f S) := by
      funext S
      simp [ψμ, f0, CenteredSlice.translateByAvg_def, CenteredSlice.centered_def]
    simp [hfun]
  have hRHS :
      cubeMeanP n p (fun x => ψμ (harmonicExtensionBool f0 x)) =
        cubeMeanP n p (fun x => ψ (harmonicExtensionBool f x)) := by
    simpa [f0, ψμ, μ] using
      (CenteredSlice.cubeMeanP_translate_centered_eq (hrn := hrn) (p := p) (f := f) (ψ := ψ))
  -- Apply `slice_to_cube_lipschitz_close` (the coarse bound for bounded `ψ`) to `f0, ψμ`.
  have h :=
    slice_to_cube_lipschitz_close (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f0) (d := d) hd (hdeg := hdeg0) (p := p) (hp := hp) (hp_pos := hp_pos)
      (hp_lt_one := hp_lt_one) (ψ := ψμ) (C := C) (hψ_bdd := hψμ_bdd)
      (hVar := hVar0) (hMean := hMean0) (hd_pos := hd_pos) (hC_ge_one := hC_ge_one)
  -- Rewrite back to the original `f, ψ`.
  simpa [hLHS, hRHS] using h

/-- The CDF-distance step: if the indicator `1[· ≤ σ]` is approximated by `ψs` within `δs` on the
slice and within `δg` under the Gaussian measure, the smooth test `ψs` satisfies the invariance
bound `C ε (1/p + 1/(1-p))`, and these three errors sum to at most `ε`, then the slice probability
of `f ≤ σ` and the Gaussian probability of `Hf ≤ σ` differ by at most `ε`. -/
lemma invariance_CDF_distance_of_smoothApprox {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ)
    (p : ℝ) (ε : ℝ)
    (σ : ℝ) (ψs : ℝ → ℝ) (C δs δg : ℝ)
    (hslice_err :
      |avg (fun S : Slice n r => (if f S ≤ σ then (1 : ℝ) else 0)) -
          avg (fun S : Slice n r => ψs (f S))| ≤ δs)
    (hgauss_err :
      |gaussianMeanP n p (fun x => ψs (harmonicExtension f x)) -
          gaussianMeanP n p (fun x => (if harmonicExtension f x ≤ σ then (1 : ℝ) else 0))| ≤ δg)
    (hsmooth :
      |avg (fun S : Slice n r => ψs (f S)) -
          gaussianMeanP n p (fun x => ψs (harmonicExtension f x))|
        ≤ C * ε * (1 / p + 1 / (1 - p)))
    (hbudget : C * ε * (1 / p + 1 / (1 - p)) + δs + δg ≤ ε) :
    |avg (fun S : Slice n r => if f S ≤ σ then 1 else 0) -
     gaussianMeanP n p (fun x => if harmonicExtension f x ≤ σ then 1 else 0)| ≤ ε := by
  have hmain :
      |avg (fun S : Slice n r => (if f S ≤ σ then (1 : ℝ) else 0)) -
          gaussianMeanP n p (fun x => (if harmonicExtension f x ≤ σ then (1 : ℝ) else 0))|
        ≤ C * ε * (1 / p + 1 / (1 - p)) + δs + δg := by
    exact invariance_Lipschitz_slice_from_smoothApprox
      (n := n) (r := r) (f := f) (p := p)
      (ψ := fun t : ℝ => if t ≤ σ then (1 : ℝ) else 0)
      (ψs := ψs) (C := C) (ε := ε) (δs := δs) (δg := δg)
      hslice_err hsmooth hgauss_err
  exact hmain.trans hbudget

/-- The step of FKMW Theorem 5.3 for a function written in cube characters. Suppose that on the
cube `f = ∑_{S ⊆ coords} hat S · χ_S`, that some slice function `f_tilde` has harmonic extension
`∑_{S ⊆ coords} hat S · tilde S`, that `‖χ_S - tilde S‖²_{μ_p} ≤ εchar S` for each `S`, and that
`2^{|coords|} ∑_S (hat S)² εchar S ≤ 32 (d² 2^d / (p(1-p)n)) ‖f‖²_{μ_p}`. Then some slice
function `f_tilde` satisfies `‖f - H f_tilde‖²_{μ_p} ≤ 32 (d² 2^d / (p(1-p)n)) ‖f‖²_{μ_p}` on the cube. -/
lemma harmonic_projection_approximation_of_character_family {n r d : ℕ}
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
    (h_repr_tilde :
      ∃ f_tilde : Slice n r → ℝ,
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
    ∃ (f_tilde : Slice n r → ℝ),
      let cubeL2sq_diff := cubeL2Sq n p (fun x =>
        (f (fun i => if x i then 1 else 0) -
         harmonicExtension f_tilde (fun i => if x i then 1 else 0)) )
      let cubeL2sq := cubeL2Sq n p (fun x => f (fun i => if x i then 1 else 0))
      cubeL2sq_diff ≤ ((32 : ℝ) * (d^2 * 2^d / (p * (1 - p) * n))) * cubeL2sq := by
  classical
  rcases h_repr_tilde with ⟨f_tilde, htilde⟩
  refine ⟨f_tilde, ?_⟩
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

/-- Non-harmonic function approximation, an analogue of FKMW Theorem 5.3. Let `p = r/n ≤ 1/2`,
`d ≤ min(r, n-r)`, `n ≥ d² 2^d / (p(1-p))`, and let `f` depend only on the `d` coordinates in
`coords`. Then there is a slice function `f_tilde` whose harmonic extension approximates `f` on the
`p`-biased cube: `‖f - H f_tilde‖²_{μ_p} ≤ 32 d² 2^d / (p(1-p)n) · ‖f‖²_{μ_p}`. -/
lemma harmonic_projection_approximation {n r d : ℕ}
    (hn : 0 < n) (hrn : r ≤ n)
    (hd : d ≤ r) (hd' : d ≤ n - r)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d : ℝ)^2 * (2 : ℝ)^d / (p * (1 - p)))
    (f : (Fin n → ℝ) → ℝ)
    (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hf_depends : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → f x = f y) :
    ∃ (f_tilde : Slice n r → ℝ),
      let fCube : (Fin n → Bool) → ℝ := fun x => f (fun i => if x i then (1 : ℝ) else 0)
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
    -- Bound the coefficient sum by Parseval (restricted to `coords.powerset`), then pull out constants.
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
  rcases harmonic_projection_approximation_of_character_family
      (n := n) (r := r) (d := d)
      (p := p) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (f := f) (coords := coords)
      (hat := hat) (tilde := tilde) (εchar := εchar)
      (h_repr_cube := by
        intro x
        simpa [fCube] using h_repr_cube x)
      (h_repr_tilde := h_repr_tilde)
      (hε := hε') (hsum_bound := by simpa [εchar] using hsum_bound) with
    ⟨f_tilde, hfinal⟩
  refine ⟨f_tilde, ?_⟩
  simpa [fCube] using hfinal

/-- **Total slice influence spectral formula.** For `0 < r < n`,
`∑ᵢ Inf^s_i[f] = ∑_{d=0}^{min(r,n-r)} 4 d (1 - (d-1)/n) ‖f^{=d}‖²`, where `‖f^{=d}‖²` is the slice
average of `(degreeProj d f)²`. The factor `4` comes from the ordered-edge and energy
normalizations of `sliceInfluence`. The statement is
`Invariance.FKMW.MultilinearPoly.total_sliceInfluence_spectral_four`. -/
lemma total_slice_influence_spectral {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∑ i : Fin n, sliceInfluence f i = ∑ d ∈ Finset.range (min r (n - r) + 1),
      (4 : ℝ) * ((d : ℝ) * (1 - (d - 1) / n)) * avg (fun S => (degreeProj d f S)^2) := by
  classical
  simpa using
    (Invariance.FKMW.MultilinearPoly.total_sliceInfluence_spectral_four (n := n) (r := r)
      (hr := hr) (hrn := hrn) f)



end Invariance.FKMW
