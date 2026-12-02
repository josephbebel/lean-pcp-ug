import Invariance.FKMW.Applications.HarmonicProjection.Bounds
import Invariance.FKMW.Applications.Dichotomy

/-!
# Corollary 4.4 (harmonic projection)

Corollary 4.4 of Filmus–Kindler–Mossel–Wimmer, which transfers properties of a multilinear
polynomial depending on few coordinates from the cube and Gaussian space to the slice.

Let `F` be a multilinear polynomial depending on `d` coordinates, `f̃ = harmonicProjectionFn r F` the
harmonic multilinear polynomial agreeing with `F` on the slice `([n] choose r)`, `p = r/n ≤ 1/2`,
`d ≤ r`, and `‖F‖²_{μ_p} ≤ 1` (this equals `‖F‖²_{𝒢_p}` for every multilinear `F`,
`cubeL2Sq_eval_eq_gaussianMeanP_sq`, so the paper's hypothesis `‖f‖²_{μ_p} = ‖f‖²_{𝒢_p}` is
automatic).
On the slice, `f̃` is the function `harmonicProjectionSlice r F` (`S ↦ f̃(1_S)`), which equals
`S ↦ F(1_S)` (`harmonicProjectionSlice_eq`).  The error unit is

  `hpErr n p d = d · 2^{d/2} / √(p(1-p) n)`,

i.e. the paper's `O_p(d 2^{d/2}/√n)` with the `p`-dependence `1/√(p(1-p))` made explicit; the
remaining constant is absolute.  The regime hypothesis `n ≥ d² 2^d/(p(1-p))` of
Theorem 4.3 is kept; it says exactly `hpErr n p d ≤ 1` (`hpErr_le_one`).

For `π ∈ {μ_p, 𝒢_p}` (`ep : Endpoint`):

1. `harmonic_projection_cor_mean`: `|E_π[F] - E_ν[f̃]| ≤ C·hpErr`.  Here `E_ν[f̃]` is the slice
   average of `f̃`, which is also `E_π[f̃]` exactly (`endpointExpect_harmonicProjectionFn`).
2. `harmonic_projection_cor_norm`: `|‖f̃‖_ν - ‖F‖_π| ≤ C·hpErr`; with `‖F‖_π = 1` this is the
   printed `‖f̃‖_ν = 1 ± O(·)` (`harmonic_projection_cor_norm_of_unit`).
3. `harmonic_projection_cor_var`: `|Var_ν[f̃] - Var_π[F]| ≤ C·hpErr`.
4. `harmonic_projection_cor_stab`: for `ρ ∈ [0,1]`,
   `|stab^c_ρ[f̃]_ν - stab^c_ρ[F]_π| ≤ C·hpErr`, where `stab^c_ρ[F]_π = ∑_ℓ ρ^ℓ ‖F^{=ℓ}‖²_π`
   (`endpointStab`, `F^{=ℓ}` the level-`ℓ` part in the `p`-biased characters, `charLevelPart`) and
   `stab^c_ρ[f̃]_ν = ∑_s ρ^s ‖f̃^{=s}‖²_ν` (`sliceStabC`, `f̃^{=s} = degreeProj s`), which is
   `‖T_{√ρ} f̃‖²_ν` (`sliceStabC_eq_sliceNormSq_heatOp`).
5. `harmonic_projection_cor_level`: for `ℓ ≤ d`, `|‖f̃^{=ℓ}‖_ν - ‖F^{=ℓ}‖_π| ≤ C·hpErr`.

`harmonic_projection_corollary` states all five with one constant (`C = 3000`).

## Proof

Everything is moved to `μ_p` Fourier coefficients.  For a multilinear polynomial, `E_π`, `‖·‖²_π`
and the level norms are the same for both endpoints and are read off the standardized
coefficients (`Invariance.FKMW.Applications.HarmonicProjection.Levels`). The structural fact
behind the proof is that the cube level-`ℓ` part of `f̃` is the harmonic extension of the slice
component `f̃^{=ℓ}` (`cubeFourierCoeff_harmonicExtension_eq_degreeProj`;
it rests on the homogeneity of the harmonic extension of `f^{=s}` and on translation invariance of
harmonic polynomials).  Hence slice damping `∑ c_s f̃^{=s}` corresponds to multiplying the level-`ℓ`
coefficients of `f̃` by `c_ℓ`.

Then, for any damping with `c_s² ≤ 1` (`hpcor_transfer`):
* Theorem 4.3 gives `‖F - f̃‖_{μ_p} ≤ √32 · hpErr`, and damping is a contraction on
  coefficients, so the damped `μ_p` norms of `F` and `f̃` differ by at most `6·hpErr`;
* L² invariance (`l2_invariance_plike`) moves the damped norm of `f̃` from `μ_p` to `ν`, with
  relative error `4 d²/(p(1-p)n) ≤ 4·hpErr`, once `‖f̃‖²_ν` is bounded; the bound `‖f̃‖²_ν ≤ 98`
  comes from the Gaussian diagonalization and `degreeDiagConst n r p s ≥ 1/2`
  (`half_le_degreeDiagConst`).
Item 1 is the `∅` coefficient, item 2 is `c ≡ 1`, item 4 is `c_s = √ρ^s` (the paper's
`stab_ρ = ‖T_{√ρ}·‖²` and contraction argument), item 5 is `c_s = 1_{s=ℓ}`, and item 3 combines 1
and 2.

## Discrepancies with the paper

* Item 2 as printed (`‖f̃‖_ν = 1 ± O(·)`) assumes `‖f‖_π = 1`, while the hypothesis is only
  `‖f‖² ≤ 1`; the proof (triangle inequality) gives `‖f̃‖_ν = ‖f‖_π ± O(·)`, which is what is
  formalized; the unit-norm reading is `harmonic_projection_cor_norm_of_unit`.
* Item 5's proof writes `f̃^{=ℓ} = (f^{=ℓ})~ + ∑_{|S|>ℓ} c_S (ω̃_S)^{=ℓ}`; the identity
  `∑_{|S|=ℓ} c_S (ω̃_S)^{=ℓ} = (f^{=ℓ})~` behind it is false in general (`ω̃_S` with `|S| = 2` has a
  nonzero constant part on the slice).  The statement survives: here it follows from the levelwise
  correspondence above and needs no `2^d` beyond the one in Theorem 4.3.
* The `O_p` hides a dependence `1/√(p(1-p))`, made explicit in `hpErr`; the regime hypothesis
  `n ≥ d² 2^d/(p(1-p))` is needed, as for Theorem 4.3.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice Boolean Probability

open scoped BigOperators
open Invariance.FKMW (Endpoint)

noncomputable section

/-! ### Definitions -/

/-- The error unit `d · 2^{d/2} / √(p(1-p) n)` of Corollary 4.4. -/
def hpErr (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * Real.sqrt (2 ^ d) / Real.sqrt (p * (1 - p) * n)

/-- `E_π[G]` for `π = μ_p` (`Endpoint.cube`) or `π = 𝒢_p` (`Endpoint.gaussian`). -/
def endpointExpect (n : ℕ) (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) : ℝ :=
  match ep with
  | Endpoint.gaussian => gaussianMeanP n p G
  | Endpoint.cube => cubeMeanP n p (fun b => G (fun i => if b i then 1 else 0))

/-- `Var_π[G] = ‖G‖²_π - E_π[G]²`. -/
def endpointVar (n : ℕ) (ep : Endpoint) (p : ℝ) (G : (Fin n → ℝ) → ℝ) : ℝ :=
  endpointNormSq n ep p G - endpointExpect n ep p G ^ 2

/-- `G^{=ℓ}`: the level-`ℓ` part of `G` in the `p`-biased characters
`ω_A(x) = ∏_{i∈A} (x_i - p)/√(p(1-p))`, with the `μ_p` Fourier coefficients of `G` on the cube. -/
def charLevelPart (n : ℕ) (p : ℝ) (ℓ : ℕ) (G : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = ℓ),
    Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => G (fun i => if b i then 1 else 0)) A *
      ∏ i ∈ A, (x i - p) / Real.sqrt (p * (1 - p))

/-- `stab^c_ρ[G]_π = ∑_ℓ ρ^ℓ ‖G^{=ℓ}‖²_π`. -/
def endpointStab (n : ℕ) (ep : Endpoint) (p ρ : ℝ) (G : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (n + 1), ρ ^ ℓ * endpointNormSq n ep p (charLevelPart n p ℓ G)

/-- `stab^c_ρ[f]_ν = ∑_s ρ^s ‖f^{=s}‖²_ν` for a slice function (the cube formula, applied to the
slice degree decomposition). -/
def sliceStabC {n r : ℕ} (ρ : ℝ) (f : Slice n r → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (maxDeg n r + 1), ρ ^ s * sliceNormSq (degreeProj s f)

/-- `f̃` on the slice: `S ↦ f̃(1_S)`. -/
def harmonicProjectionSlice {n : ℕ} (r : ℕ) (F : MultilinearPoly n) : Slice n r → ℝ :=
  fun S => harmonicProjectionFn r F (fun i => if i ∈ S.1 then 1 else 0)

/-! ### Basic identities -/

section Identities

variable {n : ℕ}

lemma harmonicProjectionSlice_eq (r : ℕ) (F : MultilinearPoly n) :
    harmonicProjectionSlice r F = sliceRestrict (r := r) F := by
  funext S
  exact harmonicExtension_slice_eq _ S

/-- `E_ν[f̃]` is the slice average of `F`. -/
lemma avg_harmonicProjectionSlice (r : ℕ) (F : MultilinearPoly n) :
    avg (harmonicProjectionSlice r F) = avg (sliceRestrict (r := r) F) := by
  rw [harmonicProjectionSlice_eq]

lemma endpointNormSq_eval (ep : Endpoint) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (P : MultilinearPoly n) :
    endpointNormSq n ep p P.eval =
      cubeL2Sq n p (fun b => P.eval (fun i => if b i then 1 else 0)) := by
  cases ep with
  | gaussian => exact (cubeL2Sq_eval_eq_gaussianMeanP_sq P p hp_pos hp_lt_one).symm
  | cube => rfl

lemma endpointExpect_eval (ep : Endpoint) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (P : MultilinearPoly n) :
    endpointExpect n ep p P.eval =
      Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => P.eval (fun i => if b i then 1 else 0)) ∅ := by
  cases ep with
  | gaussian =>
    simp only [endpointExpect]
    rw [gaussianMeanP_eval_eq_cubeMeanP p hp_pos hp_lt_one, cubeMeanP_eq_cubeFourierCoeff_empty]
  | cube => exact cubeMeanP_eq_cubeFourierCoeff_empty p _

/-- `G^{=ℓ}` as a multilinear polynomial. -/
def charLevelPoly (n : ℕ) (p : ℝ) (ℓ : ℕ) (G : (Fin n → ℝ) → ℝ) : MultilinearPoly n :=
  shiftPoly (-p) (MultilinearPoly.scaleByCard (1 / Real.sqrt (p * (1 - p)))
    ⟨fun A => if A.card = ℓ then
      Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => G (fun i => if b i then 1 else 0)) A
      else 0⟩)

lemma eval_charLevelPoly (p : ℝ) (ℓ : ℕ) (G : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    (charLevelPoly n p ℓ G).eval x = charLevelPart n p ℓ G x := by
  classical
  rw [charLevelPoly, eval_shiftPoly, MultilinearPoly.eval_scaleByCard]
  unfold charLevelPart MultilinearPoly.eval
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : A.card = ℓ
  · simp only [h, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  · simp [h]

/-- `‖G^{=ℓ}‖²_π = ∑_{|A| = ℓ} Ĝ(A)²` for both endpoints. -/
lemma endpointNormSq_charLevelPart (ep : Endpoint) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ℓ : ℕ) (G : (Fin n → ℝ) → ℝ) :
    endpointNormSq n ep p (charLevelPart n p ℓ G) =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => A.card = ℓ),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p
          (fun b => G (fun i => if b i then 1 else 0)) A) ^ 2 := by
  have e : charLevelPart n p ℓ G = (charLevelPoly n p ℓ G).eval :=
    (funext (eval_charLevelPoly p ℓ G)).symm
  rw [e, endpointNormSq_eval ep p hp_pos hp_lt_one, ← e]
  exact Boolean.MultilinearPoly.cubeL2Sq_eq_sum_sq_of_eq_sum_cubeCharacter n p hp_pos hp_lt_one _ _ _
    (fun b => rfl)

/-- `stab^c_ρ[G]_π = ∑_A ρ^{|A|} Ĝ(A)²` for both endpoints. -/
lemma endpointStab_eq (ep : Endpoint) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (ρ : ℝ)
    (G : (Fin n → ℝ) → ℝ) :
    endpointStab n ep p ρ G = ∑ A : Finset (Fin n), ρ ^ A.card *
      (Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => G (fun i => if b i then 1 else 0)) A) ^ 2 := by
  classical
  unfold endpointStab
  simp_rw [endpointNormSq_charLevelPart ep p hp_pos hp_lt_one, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := Finset.card) (fun A _ => by
      have := Finset.card_le_univ A
      simp only [Fintype.card_fin] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le this))]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun A hA => ?_
  rw [(Finset.mem_filter.mp hA).2]

lemma sliceStabC_eq_sliceNormSq_dampOp {r : ℕ} (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : Slice n r → ℝ) :
    sliceStabC ρ f = sliceNormSq (Invariance.FKMW.dampOp (fun s => Real.sqrt ρ ^ s) f) := by
  rw [sliceNormSq_dampOp hr hrn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hρ]

/-- `stab^c_ρ[f]_ν = ‖T_{√ρ} f‖²_ν` (the paper's `stab_ρ = ‖T_{√ρ}·‖²`). -/
lemma sliceStabC_eq_sliceNormSq_heatOp {r : ℕ} (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : Slice n r → ℝ) :
    sliceStabC ρ f = sliceNormSq (_root_.Slice.Fourier.heatOp (Real.sqrt ρ) f) := by
  rw [sliceStabC_eq_sliceNormSq_dampOp hr hrn ρ hρ, Invariance.FKMW.dampOp_heatOp]

lemma dampOp_indicator {r : ℕ} (ℓ : ℕ) (hℓ : ℓ ≤ maxDeg n r)
    (f : Slice n r → ℝ) :
    Invariance.FKMW.dampOp (fun s => if s = ℓ then 1 else 0) f = degreeProj ℓ f := by
  funext S
  unfold Invariance.FKMW.dampOp
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Nat.lt_succ_of_le hℓ]

end Identities

/-! ### Numerics of the regime -/

section Regime

variable {n r d : ℕ} {p : ℝ}

lemma hpErr_nonneg (n : ℕ) (p : ℝ) (d : ℕ) : 0 ≤ hpErr n p d := by
  unfold hpErr; positivity

lemma hpErr_sq (hp_pos : 0 < p) (hp_lt_one : p < 1) (hn : 0 < n) :
    hpErr n p d ^ 2 = (d : ℝ) ^ 2 * 2 ^ d / (p * (1 - p) * n) := by
  have hK : 0 < p * (1 - p) * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < 1 - p := by linarith
    positivity
  unfold hpErr
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hK.le]

/-- In the regime `n ≥ d² 2^d/(p(1-p))` the error unit is at most `1`. -/
lemma hpErr_le_one (hp_pos : 0 < p) (hp_lt_one : p < 1) (hn : 0 < n)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p))) : hpErr n p d ≤ 1 := by
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : hpErr n p d ^ 2 ≤ 1 := by
    rw [hpErr_sq hp_pos hp_lt_one hn, div_le_one (by positivity)]
    rw [ge_iff_le, div_le_iff₀ hp1p] at hn_large
    linarith
  nlinarith [hpErr_nonneg n p d]

lemma hpErr_ge_ratio (hp_pos : 0 < p) (hp_lt_one : p < 1) (hn : 0 < n)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p))) :
    (d : ℝ) ^ 2 / (p * (1 - p) * n) ≤ hpErr n p d := by
  have hK : 0 < p * (1 - p) * n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have : 0 < 1 - p := by linarith
    positivity
  have h1 : (d : ℝ) ^ 2 / (p * (1 - p) * n) ≤ hpErr n p d ^ 2 := by
    rw [hpErr_sq hp_pos hp_lt_one hn]
    apply div_le_div_of_nonneg_right _ hK.le
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (d : ℝ)]
  have h2 := hpErr_le_one hp_pos hp_lt_one hn hn_large
  have h3 := hpErr_nonneg n p d
  nlinarith

lemma eight_mul_sq_le (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p))) : 8 * d ^ 2 ≤ n := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h2 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  rw [ge_iff_le, div_le_iff₀ hp1p] at hn_large
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (8 * d ^ 2 : ℝ) ≤ n := by nlinarith [sq_nonneg (d : ℝ)]
  exact_mod_cast this

end Regime

/-! ### Core estimates -/

section Core

variable {n r d : ℕ}

lemma slice_params (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) :
    0 < n ∧ 0 < r ∧ r < n ∧ d ≤ n - r ∧ d ≤ maxDeg n r := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hp; linarith
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr_eq : (r : ℝ) = p * n := by rw [hp]; field_simp
  have hr : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr_eq]; positivity
    exact_mod_cast this
  have hr2 : 2 * r ≤ n := by
    have : (2 * r : ℝ) ≤ n := by rw [hr_eq]; nlinarith
    exact_mod_cast this
  refine ⟨hn, hr, by omega, by omega, ?_⟩
  unfold maxDeg
  exact le_min hdr (by omega)

lemma sliceRestrict_hasDegreeAtMost (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) :
    HasDegreeAtMost d (sliceRestrict (r := r) F) := by
  classical
  set Fc : (Fin n → Bool) → ℝ := fun b => F.eval (fun i => if b i then 1 else 0)
  have hFdep : ∀ x y : Fin n → Bool, (∀ i ∈ coords, x i = y i) → Fc x = Fc y := by
    intro x y hxy
    apply hdep
    intro i hi
    simp [hxy i hi]
  have e : sliceRestrict (r := r) F = sliceOfCube (r := r)
      (fun x => ∑ A ∈ coords.powerset, Boolean.MultilinearPoly.cubeFourierCoeff n p Fc A *
        Boolean.MultilinearPoly.cubeCharacter n p A x) := by
    funext T
    simp only [sliceOfCube]
    rw [← Invariance.FKMW.MultilinearPoly.cubeFourierInversion_powerset_of_dependsOnCoords hp_pos hp_lt_one
      coords Fc hFdep]
    simp [Fc, sliceRestrict]
  rw [e]
  refine hasDegreeAtMost_sliceOfCube_sum hr hrn p hp _ _ d ?_
  intro A hA
  rw [← hcoords]
  exact Finset.card_le_card (Finset.mem_powerset.mp hA)

/-- `‖F - f̃‖_{μ_p}` in Fourier coefficients: `√(∑ (F̂ - f̃̂)²) ≤ 6·hpErr`. -/
lemma hpcor_cube_err (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : cubeL2Sq n p (fun b => F.eval (fun i => if b i then 1 else 0)) ≤ 1) :
    Real.sqrt (∑ A : Finset (Fin n),
      (Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => F.eval (fun i => if b i then 1 else 0)) A -
        Boolean.MultilinearPoly.cubeFourierCoeff n p
          (fun b => harmonicExtension (sliceRestrict (r := r) F) (fun i => if b i then 1 else 0)) A) ^ 2)
      ≤ 6 * hpErr n p d := by
  obtain ⟨hn, hr, hrn, hdnr, -⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have hP := harmonic_projection_approximation_explicit hn hrn.le hdr hdnr p hp hp_pos hp_half
    hn_large F.eval coords hcoords hdep
  simp only at hP
  have hsum := Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one
    (fun x => F.eval (fun i => if x i then 1 else 0) -
      harmonicExtension (sliceRestrict (r := r) F) (fun i => if x i then 1 else 0))
  simp only [Boolean.MultilinearPoly.cubeFourierCoeff_sub] at hsum
  have hsl : (fun T : Slice n r => F.eval (fun i => if i ∈ T.1 then (1 : ℝ) else 0)) =
      sliceRestrict (r := r) F := rfl
  rw [hsl] at hP
  rw [← hsum]
  have hK : 0 ≤ (d : ℝ) ^ 2 * 2 ^ d / (p * (1 - p) * n) := by
    have : 0 < 1 - p := by linarith
    positivity
  have h1 : cubeL2Sq n p (fun x => F.eval (fun i => if x i then 1 else 0) -
      harmonicExtension (sliceRestrict (r := r) F) (fun i => if x i then 1 else 0)) ≤
      32 * hpErr n p d ^ 2 := by
    rw [hpErr_sq hp_pos hp_lt_one hn]
    refine le_trans hP ?_
    have := mul_le_mul_of_nonneg_left hF1 (by positivity : (0 : ℝ) ≤ 32 * ((d : ℝ) ^ 2 * 2 ^ d /
      (p * (1 - p) * n)))
    simpa using this
  have h6 : Real.sqrt (32 * hpErr n p d ^ 2) ≤ 6 * hpErr n p d := by
    rw [Real.sqrt_le_left (by have := hpErr_nonneg n p d; positivity)]
    nlinarith [sq_nonneg (hpErr n p d)]
  exact le_trans (Real.sqrt_le_sqrt h1) h6

/-- `‖f̃‖²_ν ≤ 98`: from `‖f̃‖²_ν ≤ 2‖f̃‖²_{𝒢_p} = 2‖f̃‖²_{μ_p}` and `‖f̃‖_{μ_p} ≤ 1 + 6·hpErr ≤ 7`. -/
lemma hpcor_sliceNormSq_le (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : cubeL2Sq n p (fun b => F.eval (fun i => if b i then 1 else 0)) ≤ 1) :
    sliceNormSq (sliceRestrict (r := r) F) ≤ 98 := by
  obtain ⟨hn, hr, hrn, hdnr, hdmax⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  set g := sliceRestrict (r := r) F with hg
  have hdeg := sliceRestrict_hasDegreeAtMost hr hrn p hp hp_pos hp_lt_one F coords hcoords hdep
  have h8 := eight_mul_sq_le hp_pos hp_lt_one hn_large
  have h1 := sliceNormSq_le_two_mul_gaussianMeanP hr hrn p hp hp_pos hp_lt_one d hdr hdnr h8 g hdeg
  have hG : gaussianMeanP n p (fun x => (harmonicExtension g x) ^ 2) =
      cubeL2Sq n p (fun b => harmonicExtension g (fun i => if b i then 1 else 0)) := by
    have := cubeL2Sq_eval_eq_gaussianMeanP_sq (toMultilinearPoly (harmonicExtension g)) p hp_pos
      hp_lt_one
    simp only [harmonicExtension_eval_toMultilinearPoly] at this
    exact this.symm
  set Fh := Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => F.eval (fun i => if b i then 1 else 0))
  set Th := Boolean.MultilinearPoly.cubeFourierCoeff n p
    (fun b => harmonicExtension g (fun i => if b i then 1 else 0))
  have hT : cubeL2Sq n p (fun b => harmonicExtension g (fun i => if b i then 1 else 0)) =
      ∑ A, Th A ^ 2 := Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one _
  have hF : ∑ A, Fh A ^ 2 ≤ 1 := by
    rw [← Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]; exact hF1
  have herr := hpcor_cube_err hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
  have hη := hpErr_le_one hp_pos hp_lt_one hn hn_large
  have htri := sqrt_wsum_le_add Finset.univ (fun _ => (1 : ℝ)) Th Fh (fun _ _ => zero_le_one)
  simp only [one_mul] at htri
  have hsym : ∑ A, (Th A - Fh A) ^ 2 = ∑ A, (Fh A - Th A) ^ 2 := by
    refine Finset.sum_congr rfl fun A _ => ?_; ring
  rw [hsym] at htri
  have hFs : Real.sqrt (∑ A, Fh A ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hF
  have hTs : Real.sqrt (∑ A, Th A ^ 2) ≤ 7 := by linarith
  have hT0 : 0 ≤ ∑ A, Th A ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT49 : ∑ A, Th A ^ 2 ≤ 49 := by
    have := Real.sq_sqrt hT0
    nlinarith [Real.sqrt_nonneg (∑ A, Th A ^ 2)]
  rw [hG, hT] at h1
  linarith

/-- **Transfer.** For a slice damping `c` with `c_s² ≤ 1`,
`|‖∑ c_s f̃^{=s}‖_ν - (∑_A c_{|A|}² F̂(A)²)^{1/2}| ≤ 46·hpErr`. -/
lemma hpcor_transfer (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : cubeL2Sq n p (fun b => F.eval (fun i => if b i then 1 else 0)) ≤ 1)
    (c : ℕ → ℝ) (hc : ∀ s, c s ^ 2 ≤ 1) :
    |Real.sqrt (sliceNormSq (Invariance.FKMW.dampOp c (sliceRestrict (r := r) F))) -
      Real.sqrt (∑ A : Finset (Fin n), c A.card ^ 2 *
        (Boolean.MultilinearPoly.cubeFourierCoeff n p
          (fun b => F.eval (fun i => if b i then 1 else 0)) A) ^ 2)| ≤ 46 * hpErr n p d := by
  classical
  obtain ⟨hn, hr, hrn, hdnr, hdmax⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  set g := sliceRestrict (r := r) F with hg
  set h := Invariance.FKMW.dampOp c g with hh
  have hdeg := sliceRestrict_hasDegreeAtMost hr hrn p hp hp_pos hp_lt_one F coords hcoords hdep
  have hdeg_h : ∀ s : ℕ, d < s → degreeProj (m := n) (k := r) s h = 0 := by
    intro s hs
    rw [hh, degreeProj_dampOp_all hr hrn, hdeg s hs]
    funext S; simp
  have hη := hpErr_le_one hp_pos hp_lt_one hn hn_large
  have hη0 := hpErr_nonneg n p d
  have hδ := hpErr_ge_ratio hp_pos hp_lt_one hn hn_large
  have hn_large' : (n : ℝ) ≥ (d : ℝ) ^ 2 / (p * (1 - p)) := by
    rw [ge_iff_le, div_le_iff₀ hp1p]
    rw [ge_iff_le, div_le_iff₀ hp1p] at hn_large
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (d : ℝ)]
  have hl2 := Invariance.FKMW.l2_invariance_plike h d (by unfold harmonicExtensionDegree; exact hdmax) hdeg_h
    p hp hp_pos hp_half hn_large'
  simp only at hl2
  -- slice side
  have hX : sliceNormSq h ≤ 98 := by
    have h98 := hpcor_sliceNormSq_le hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
    have e1 := sliceNormSq_dampOp hr hrn c g
    have e2 := sliceNormSq_dampOp hr hrn (fun _ => 1) g
    rw [dampOp_one hr hrn] at e2
    rw [hh, e1]
    refine le_trans ?_ (le_of_eq_of_le e2.symm h98)
    refine Finset.sum_le_sum fun s _ => ?_
    have h0 : 0 ≤ sliceNormSq (degreeProj (m := n) (k := r) s g) := by
      unfold sliceNormSq avg
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    simpa using mul_le_mul_of_nonneg_right (hc s) h0
  have hX0 : 0 ≤ sliceNormSq h := by
    unfold sliceNormSq avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- cube side of `h`
  set Fh := Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => F.eval (fun i => if b i then 1 else 0))
  set Th := Boolean.MultilinearPoly.cubeFourierCoeff n p
    (fun b => harmonicExtension g (fun i => if b i then 1 else 0))
  have hcube_h : cubeL2Sq n p (fun b => harmonicExtension h (fun i => if b i then 1 else 0)) =
      ∑ A : Finset (Fin n), c A.card ^ 2 * Th A ^ 2 := by
    rw [Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hh, cubeFourierCoeff_harmonicExtension_dampOp hr hrn p hp_pos hp_lt_one c g A, mul_pow]
  rw [hcube_h] at hl2
  have hY'0 : 0 ≤ ∑ A : Finset (Fin n), c A.card ^ 2 * Th A ^ 2 :=
    Finset.sum_nonneg fun A _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hstep1 := abs_sqrt_sub_sqrt_le_of_abs_sub_le hX0 hY'0 hl2
  have hsX : Real.sqrt (sliceNormSq h) ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hstep1' : |Real.sqrt (sliceNormSq h) -
      Real.sqrt (∑ A : Finset (Fin n), c A.card ^ 2 * Th A ^ 2)| ≤ 40 * hpErr n p d := by
    refine le_trans hstep1 ?_
    have h4 : 0 ≤ 4 * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) := by positivity
    calc 4 * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) * Real.sqrt (sliceNormSq h)
        ≤ 4 * ((d : ℝ) ^ 2 / (p * (1 - p) * n)) * 10 := mul_le_mul_of_nonneg_left hsX h4
      _ ≤ 40 * hpErr n p d := by linarith
  -- cube comparison `f̃` vs `F`
  have herr := hpcor_cube_err hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
  have hstep2 := abs_sqrt_wsum_sub_le Finset.univ (fun A => c A.card ^ 2) Th Fh
    (fun _ _ => sq_nonneg _) (fun A _ => hc A.card)
  have hsym : ∑ A, (Th A - Fh A) ^ 2 = ∑ A, (Fh A - Th A) ^ 2 := by
    refine Finset.sum_congr rfl fun A _ => ?_; ring
  rw [hsym] at hstep2
  have := abs_sub_le (Real.sqrt (sliceNormSq h))
    (Real.sqrt (∑ A : Finset (Fin n), c A.card ^ 2 * Th A ^ 2))
    (Real.sqrt (∑ A : Finset (Fin n), c A.card ^ 2 * Fh A ^ 2))
  linarith

/-- **Mean.** `|F̂(∅) - E_ν[f]| ≤ 6·hpErr`. -/
lemma hpcor_mean (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : cubeL2Sq n p (fun b => F.eval (fun i => if b i then 1 else 0)) ≤ 1) :
    |Boolean.MultilinearPoly.cubeFourierCoeff n p (fun b => F.eval (fun i => if b i then 1 else 0)) ∅ -
      avg (sliceRestrict (r := r) F)| ≤ 6 * hpErr n p d := by
  classical
  obtain ⟨hn, hr, hrn, -, -⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  rw [← cubeFourierCoeff_harmonicExtension_empty hr hrn p hp_pos hp_lt_one]
  refine le_trans ?_ (hpcor_cube_err hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1)
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum (f := fun A => (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A -
    Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => harmonicExtension (sliceRestrict (r := r) F) (fun i => if b i then 1 else 0)) A) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)

end Core

/-! ### The five items -/

section Items

variable {n r d : ℕ}

/-- `E_π[f̃] = E_ν[f̃]` exactly, for both endpoints. -/
lemma endpointExpect_harmonicProjectionFn (hr : 0 < r) (hrn : r < n) (ep : Endpoint) (p : ℝ)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (F : MultilinearPoly n) :
    endpointExpect n ep p (harmonicProjectionFn r F) = avg (harmonicProjectionSlice r F) := by
  have e : harmonicProjectionFn r F = (toMultilinearPoly (harmonicProjectionFn r F)).eval :=
    (funext (harmonicExtension_eval_toMultilinearPoly (sliceRestrict (r := r) F))).symm
  rw [e, endpointExpect_eval ep p hp_pos hp_lt_one, ← e, avg_harmonicProjectionSlice]
  exact cubeFourierCoeff_harmonicExtension_empty hr hrn p hp_pos hp_lt_one _

lemma abs_sub_le_of_abs_sqrt_sub_le {X Y η : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : |Real.sqrt X - Real.sqrt Y| ≤ 46 * η) :
    |X - Y| ≤ 2208 * η := by
  have hsY : Real.sqrt Y ≤ 1 := Real.sqrt_le_one.mpr hY1
  have hsX : Real.sqrt X ≤ 47 := by
    have := (abs_le.mp h).2
    linarith
  have e : X - Y = (Real.sqrt X - Real.sqrt Y) * (Real.sqrt X + Real.sqrt Y) := by
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hY
    nlinarith
  have hs0 : 0 ≤ Real.sqrt X + Real.sqrt Y := by positivity
  rw [e, abs_mul, abs_of_nonneg hs0]
  calc |Real.sqrt X - Real.sqrt Y| * (Real.sqrt X + Real.sqrt Y)
      ≤ (46 * η) * (Real.sqrt X + Real.sqrt Y) := mul_le_mul_of_nonneg_right h hs0
    _ ≤ (46 * η) * 48 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2208 * η := by ring

/-- Item 1 of Corollary 4.4 with explicit constant `6`. -/
lemma hpcor_item_mean (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : endpointNormSq n Endpoint.cube p F.eval ≤ 1) (ep : Endpoint) :
    |endpointExpect n ep p F.eval - avg (harmonicProjectionSlice r F)| ≤ 6 * hpErr n p d := by
  have hp_lt_one : p < 1 := by linarith
  rw [endpointExpect_eval ep p hp_pos hp_lt_one, avg_harmonicProjectionSlice]
  exact hpcor_mean hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1

/-- Item 2 of Corollary 4.4 with explicit constant `46`. -/
lemma hpcor_item_norm (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : endpointNormSq n Endpoint.cube p F.eval ≤ 1) (ep : Endpoint) :
    |Real.sqrt (sliceNormSq (harmonicProjectionSlice r F)) -
      Real.sqrt (endpointNormSq n ep p F.eval)| ≤ 46 * hpErr n p d := by
  obtain ⟨hn, hr, hrn, -, -⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have h := hpcor_transfer hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
    (fun _ => 1) (fun _ => by norm_num)
  rw [dampOp_one hr hrn] at h
  rw [harmonicProjectionSlice_eq, endpointNormSq_eval ep p hp_pos hp_lt_one,
    Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]
  simpa using h

/-- Item 3 of Corollary 4.4 with explicit constant `2256`. -/
lemma hpcor_item_var (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : endpointNormSq n Endpoint.cube p F.eval ≤ 1) (ep : Endpoint) :
    |sliceVar (harmonicProjectionSlice r F) - endpointVar n ep p F.eval| ≤ 2256 * hpErr n p d := by
  obtain ⟨hn, -, -, -, -⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have hη0 := hpErr_nonneg n p d
  have hη1 := hpErr_le_one hp_pos hp_lt_one hn hn_large
  have h2 := hpcor_item_norm hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
  have h1 := hpcor_item_mean hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
  set X := sliceNormSq (harmonicProjectionSlice r F)
  set Y := endpointNormSq n ep p F.eval
  set a := avg (harmonicProjectionSlice r F)
  set e := endpointExpect n ep p F.eval
  have hX0 : 0 ≤ X := by
    simp only [X]; unfold sliceNormSq avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hYeq : Y = ∑ A : Finset (Fin n), (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A) ^ 2 := by
    simp only [Y]
    rw [endpointNormSq_eval ep p hp_pos hp_lt_one,
      Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]
  have hY1 : Y ≤ 1 := by
    have : Y = endpointNormSq n Endpoint.cube p F.eval := by
      simp only [Y]; rw [endpointNormSq_eval ep p hp_pos hp_lt_one]; rfl
    rw [this]; exact hF1
  have hY0 : 0 ≤ Y := by rw [hYeq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he1 : e ^ 2 ≤ 1 := by
    have he : e = Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun b => F.eval (fun i => if b i then 1 else 0)) ∅ := endpointExpect_eval ep p hp_pos
          hp_lt_one F
    refine le_trans ?_ hY1
    rw [hYeq, he]
    exact Finset.single_le_sum (f := fun A => (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ ∅)
  have he_abs : |e| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr he1
  have hXY := abs_sub_le_of_abs_sqrt_sub_le hX0 hY0 hY1 hη0 hη1 h2
  have hae : |a ^ 2 - e ^ 2| ≤ 48 * hpErr n p d := by
    have hfac : a ^ 2 - e ^ 2 = (a - e) * (a + e) := by ring
    have h1' : |a - e| ≤ 6 * hpErr n p d := by rw [abs_sub_comm]; exact h1
    have hsum : |a + e| ≤ 8 := by
      have : |a + e| ≤ |a - e| + 2 * |e| := by
        calc |a + e| = |(a - e) + 2 * e| := by ring_nf
          _ ≤ |a - e| + |2 * e| := abs_add_le _ _
          _ = |a - e| + 2 * |e| := by rw [abs_mul]; norm_num
      linarith
    rw [hfac, abs_mul]
    calc |a - e| * |a + e| ≤ (6 * hpErr n p d) * 8 :=
          mul_le_mul h1' hsum (abs_nonneg _) (by positivity)
      _ = 48 * hpErr n p d := by ring
  have hvar : sliceVar (harmonicProjectionSlice r F) - endpointVar n ep p F.eval =
      (X - Y) - (a ^ 2 - e ^ 2) := by
    simp only [sliceVar, endpointVar, X, Y, a, e, sliceNormSq]
    ring
  rw [hvar]
  calc |(X - Y) - (a ^ 2 - e ^ 2)| ≤ |X - Y| + |a ^ 2 - e ^ 2| := abs_sub _ _
    _ ≤ 2208 * hpErr n p d + 48 * hpErr n p d := add_le_add hXY hae
    _ = 2256 * hpErr n p d := by ring

/-- Item 4 of Corollary 4.4 with explicit constant `2208`. -/
lemma hpcor_item_stab (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : endpointNormSq n Endpoint.cube p F.eval ≤ 1) (ep : Endpoint)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    |sliceStabC ρ (harmonicProjectionSlice r F) - endpointStab n ep p ρ F.eval| ≤
      2208 * hpErr n p d := by
  obtain ⟨hn, hr, hrn, -, -⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have hη0 := hpErr_nonneg n p d
  have hη1 := hpErr_le_one hp_pos hp_lt_one hn hn_large
  have hc : ∀ s, (Real.sqrt ρ ^ s) ^ 2 ≤ 1 := by
    intro s
    rw [← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hρ0]
    exact pow_le_one₀ hρ0 hρ1
  have h := hpcor_transfer hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
    (fun s => Real.sqrt ρ ^ s) hc
  have e1 : ∀ s : ℕ, (Real.sqrt ρ ^ s) ^ 2 = ρ ^ s := by
    intro s; rw [← pow_mul, mul_comm s 2, pow_mul, Real.sq_sqrt hρ0]
  simp only [e1] at h
  rw [← sliceStabC_eq_sliceNormSq_dampOp hr hrn ρ hρ0] at h
  rw [harmonicProjectionSlice_eq, endpointStab_eq ep p hp_pos hp_lt_one]
  have hX0 : 0 ≤ sliceStabC ρ (sliceRestrict (r := r) F) := by
    unfold sliceStabC
    refine Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg hρ0 _) ?_
    unfold sliceNormSq avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ ∑ A : Finset (Fin n), ρ ^ A.card * (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A) ^ 2 :=
    Finset.sum_nonneg fun A _ => mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
  have hY1 : ∑ A : Finset (Fin n), ρ ^ A.card * (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A) ^ 2 ≤ 1 := by
    refine le_trans ?_ (le_of_eq_of_le
      (Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one _).symm hF1)
    refine Finset.sum_le_sum fun A _ => ?_
    have := pow_le_one₀ hρ0 hρ1 (n := A.card)
    nlinarith [sq_nonneg (Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun b => F.eval (fun i => if b i then 1 else 0)) A)]
  exact abs_sub_le_of_abs_sqrt_sub_le hX0 hY0 hY1 hη0 hη1 h

/-- Item 5 of Corollary 4.4 with explicit constant `46`. -/
lemma hpcor_item_level (hdr : d ≤ r) (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hn_large : (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)))
    (F : MultilinearPoly n) (coords : Finset (Fin n)) (hcoords : coords.card = d)
    (hdep : ∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y)
    (hF1 : endpointNormSq n Endpoint.cube p F.eval ≤ 1) (ep : Endpoint) (ℓ : ℕ) (hℓ : ℓ ≤ d) :
    |Real.sqrt (sliceNormSq (degreeProj ℓ (harmonicProjectionSlice r F))) -
      Real.sqrt (endpointNormSq n ep p (charLevelPart n p ℓ F.eval))| ≤ 46 * hpErr n p d := by
  classical
  obtain ⟨hn, hr, hrn, -, hdmax⟩ := slice_params hdr p hp hp_pos hp_half
  have hp_lt_one : p < 1 := by linarith
  have h := hpcor_transfer hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
    (fun s => if s = ℓ then 1 else 0) (fun s => by split_ifs <;> norm_num)
  rw [dampOp_indicator ℓ (le_trans hℓ hdmax)] at h
  rw [harmonicProjectionSlice_eq, endpointNormSq_charLevelPart ep p hp_pos hp_lt_one,
    Finset.sum_filter]
  convert h using 4
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs <;> simp

end Items

/-! ### Paper statements (constants quantified first) -/

section Paper

/-- **Corollary 4.4 (1).** `|E_π[f] - E_ν[f̃]| = O(d 2^{d/2}/√(p(1-p)n))`. -/
theorem harmonic_projection_cor_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint,
        |endpointExpect n ep p F.eval - avg (harmonicProjectionSlice r F)| ≤ C * hpErr n p d :=
  ⟨6, by norm_num, fun hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep =>
    hpcor_item_mean hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep⟩

/-- **Corollary 4.4 (2)**, in the form the proof gives:
`‖f̃‖_ν = ‖f‖_π ± O(d 2^{d/2}/√(p(1-p)n))`. -/
theorem harmonic_projection_cor_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint,
        |Real.sqrt (sliceNormSq (harmonicProjectionSlice r F)) -
          Real.sqrt (endpointNormSq n ep p F.eval)| ≤ C * hpErr n p d :=
  ⟨46, by norm_num, fun hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep =>
    hpcor_item_norm hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep⟩

/-- **Corollary 4.4 (2) as printed**: when `‖f‖_π = 1`, `‖f̃‖_ν = 1 ± O(·)`. -/
theorem harmonic_projection_cor_norm_of_unit :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval = 1 →
        |Real.sqrt (sliceNormSq (harmonicProjectionSlice r F)) - 1| ≤ C * hpErr n p d := by
  refine ⟨46, by norm_num, ?_⟩
  intro n r d hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1
  have h := hpcor_item_norm hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1.le
    Endpoint.cube
  rwa [hF1, Real.sqrt_one] at h

/-- **Corollary 4.4 (3).** `Var_ν[f̃] = Var_π[f] ± O(·)`. -/
theorem harmonic_projection_cor_var :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint,
        |sliceVar (harmonicProjectionSlice r F) - endpointVar n ep p F.eval| ≤ C * hpErr n p d :=
  ⟨2256, by norm_num, fun hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep =>
    hpcor_item_var hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep⟩

/-- **Corollary 4.4 (4).** For `ρ ∈ [0,1]`,
`stab^c_ρ[f̃]_ν = stab^c_ρ[f]_π ± O(·)`. -/
theorem harmonic_projection_cor_stab :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        |sliceStabC ρ (harmonicProjectionSlice r F) - endpointStab n ep p ρ F.eval| ≤
          C * hpErr n p d :=
  ⟨2208, by norm_num, fun hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ρ hρ0 hρ1 =>
    hpcor_item_stab hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ρ hρ0 hρ1⟩

/-- **Corollary 4.4 (5).** For `ℓ ≤ d`, `‖f̃^{=ℓ}‖_ν = ‖f^{=ℓ}‖_π ± O(·)` (the paper
states it for `π = μ_p`; both endpoints give the same right-hand side). -/
theorem harmonic_projection_cor_level :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint, ∀ ℓ : ℕ, ℓ ≤ d →
        |Real.sqrt (sliceNormSq (degreeProj ℓ (harmonicProjectionSlice r F))) -
          Real.sqrt (endpointNormSq n ep p (charLevelPart n p ℓ F.eval))| ≤ C * hpErr n p d :=
  ⟨46, by norm_num, fun hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ℓ hℓ =>
    hpcor_item_level hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ℓ hℓ⟩

/-- **Corollary 4.4**, all five items with one constant (the proof gives
`C = 3000`), for both endpoints `π ∈ {μ_p, 𝒢_p}`, under `‖F‖²_{μ_p} ≤ 1`. -/
theorem harmonic_projection_corollary :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r d : ℕ}, d ≤ r → ∀ p : ℝ, p = (r : ℝ) / n → 0 < p → p ≤ 1 / 2 →
      (n : ℝ) ≥ (d : ℝ) ^ 2 * (2 : ℝ) ^ d / (p * (1 - p)) →
      ∀ (F : MultilinearPoly n) (coords : Finset (Fin n)), coords.card = d →
      (∀ x y : Fin n → ℝ, (∀ i ∈ coords, x i = y i) → F.eval x = F.eval y) →
      endpointNormSq n Endpoint.cube p F.eval ≤ 1 → ∀ ep : Endpoint,
        |endpointExpect n ep p F.eval - avg (harmonicProjectionSlice r F)| ≤ C * hpErr n p d ∧
        |Real.sqrt (sliceNormSq (harmonicProjectionSlice r F)) -
          Real.sqrt (endpointNormSq n ep p F.eval)| ≤ C * hpErr n p d ∧
        |sliceVar (harmonicProjectionSlice r F) - endpointVar n ep p F.eval| ≤ C * hpErr n p d ∧
        (∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
          |sliceStabC ρ (harmonicProjectionSlice r F) - endpointStab n ep p ρ F.eval| ≤
            C * hpErr n p d) ∧
        (∀ ℓ : ℕ, ℓ ≤ d →
          |Real.sqrt (sliceNormSq (degreeProj ℓ (harmonicProjectionSlice r F))) -
            Real.sqrt (endpointNormSq n ep p (charLevelPart n p ℓ F.eval))| ≤ C * hpErr n p d) := by
  refine ⟨3000, by norm_num, ?_⟩
  intro n r d hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
  have hη0 := hpErr_nonneg n p d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hpcor_item_mean hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
    linarith
  · have := hpcor_item_norm hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
    linarith
  · have := hpcor_item_var hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep
    linarith
  · intro ρ hρ0 hρ1
    have := hpcor_item_stab hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ρ hρ0 hρ1
    linarith
  · intro ℓ hℓ
    have := hpcor_item_level hdr p hp hp_pos hp_half hn_large F coords hcoords hdep hF1 ep ℓ hℓ
    linarith

end Paper

end

end Applications

end

end Invariance.FKMW
