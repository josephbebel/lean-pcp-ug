import Boolean.Fourier.Basic
import Boolean.Fourier.Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Function

/-!
# Kindler–O'Donnell §3.1: notation and definitions on the Boolean cube

Functions `f : {-1,1}^n → ℝ` are `f : PM n → ℝ` with
`PM n = Boolean.Cube.Ω (Fin n) = Fin n → Bool`, using the encoding `Boolean.Cube.sgn false = 1`,
`Boolean.Cube.sgn true = -1`, characters `Boolean.Cube.χ S`, uniform average `Boolean.Cube.avg`,
inner product `Boolean.Cube.ip`, Fourier coefficients `Boolean.Cube.fhat`, variance
`Boolean.Cube.var`, noise stability `Boolean.Cube.noiseStability` (from the modules
`Boolean.Cube.Basic`, `Boolean.Fourier.Basis` and `Boolean.Fourier.Basic`).

## Main definitions and results

* `W j f = W^j[f]`, `Wgt k f = W^{>k}[f]`, `W1 f = W^1[f]`, `omega f = ω[f] = ∑ f̂(i)⁴`.
* `NS δ f = NS_f(δ)` defined spectrally by (7); the probabilistic definition for `±1`-valued `f`
  (`y` obtained from `x` by flipping each coordinate independently with probability `δ`) is
  `noisyDisagree δ f`, and `NS_eq_noisyDisagree` shows the two agree.
* `NSderiv δ f = NS'_f(δ) = ∑_j j (1-2δ)^{j-1} W^j[f]` (see
  `Gaussian/KindlerODonnell/ERRATA.md`), `Stab ρ f = Stab_ρ[f]`.
* `D i f = D_i f`, `InfLe k i f = Inf_i^{≤k}[f]`, `InfNoisy ρ i f = Inf_i^{(ρ)}[f]`,
  `totInfNoisy ρ f = I^{(ρ)}[f]`.
* Restrictions: `restr R z f = f_{R|z}` (a function on the whole cube that ignores the coordinates
  outside `R`; its variance, Fourier coefficients and levels coincide with those of the subfunction
  on `{-1,1}^R`); `Vr R f = Vr_R[f]`.
* Random restrictions/subsets as finite weighted sums: `subsetWeight δ R = δ^{|R|}(1-δ)^{n-|R|}`,
  `subsetExpect δ F = 𝔼_{R δ-random}[F R]`,
  `restrExpect δ F = 𝔼_{(R,z) δ-random restriction}[F R z]`.
* `avgOut J f = Avg_{J̄} f = ∑_{S ⊆ J} f̂(S) χ_S`, `IsLinear L` (`L^{=1} = L`).
* Basic identities: `NS_eq_noisyDisagree`, `Vr_eq_fourier`, `D_eq_fourier`, `sum_W_eq`,
  `var_eq_Wgt_zero`, `NS_half`, `NS_monotoneOn`, `NS_concave_tangent`, `InfNoisy_mono`.

`Gaussian/KindlerODonnell/ERRATA.md` (§3.1):
* The paper defines `NS'_f(δ) = ∑_{j=1}^n (1-2δ)^{j-1} W^j[f]`; the derivative of (7) is
  `∑_j j (1-2δ)^{j-1} W^j[f]` (the factor `j` is missing). Fact 3.1
  (`𝔼[W^1[f_{R|z}]] = δ NS'(δ/2)`), the concavity step in Theorem 3.17 and Lemma 3.18 all need
  the corrected `NSderiv`. With the corrected definition the last line of the proof of Lemma 3.18
  reads `(γ/4) NS'(γ/2)`, which is `≤ (γ/2) NS'(γ/2)`, so Lemma 3.18 stands as stated.
* The paper writes `D_i f(x) = ∑_{S ∋ i} f̂(S) ∏_{j ∈ S} x_j`; the right side is `x_i D_i f(x)`.
  Correct: `D_i f(x) = ∑_{S ∋ i} f̂(S) ∏_{j ∈ S \ {i}} x_j` (`D_eq_fourier`).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace Gaussian.KindlerODonnell
namespace Cube

/-- The Boolean cube `{-1,1}^n` (`false ↦ +1`, `true ↦ -1`). -/
abbrev PM (n : ℕ) := Boolean.Cube.Ω (Fin n)

variable {n : ℕ}

/-- `f` is Boolean-valued (`±1`-valued). -/
def IsBooleanValued (f : PM n → ℝ) : Prop := ∀ x, f x = 1 ∨ f x = -1

/-- Fourier weight at level `j`: `W^j[f] = ∑_{|S| = j} f̂(S)²`. -/
def W (j : ℕ) (f : PM n → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card = j), Boolean.Cube.fhat f S ^ 2

/-- Fourier tail beyond level `k`: `W^{>k}[f] = ∑_{|S| > k} f̂(S)²`. -/
def Wgt (k : ℕ) (f : PM n → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => k < S.card), Boolean.Cube.fhat f S ^ 2

/-- Level-1 weight `W^1[f] = ∑_i f̂(i)²`. -/
abbrev W1 (f : PM n → ℝ) : ℝ := W 1 f

/-- `ω[f] = ∑_i f̂(i)⁴` (Theorem 3.10). -/
def omega (f : PM n → ℝ) : ℝ := ∑ i : Fin n, Boolean.Cube.fhat f {i} ^ 4

/-- Noise sensitivity, defined spectrally by formula (7):
`NS_f(δ) = ½ ∑_{j=0}^n (1 - (1-2δ)^j) W^j[f]`. -/
def NS (δ : ℝ) (f : PM n → ℝ) : ℝ :=
  (1 / 2) * ∑ j ∈ range (n + 1), (1 - (1 - 2 * δ) ^ j) * W j f

/-- Derivative of noise sensitivity (corrected, see `Gaussian/KindlerODonnell/ERRATA.md`):
`NS'_f(δ) = ∑_{j=1}^n j (1-2δ)^{j-1} W^j[f]`. -/
def NSderiv (δ : ℝ) (f : PM n → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (j : ℝ) * (1 - 2 * δ) ^ (j - 1) * W j f

/-- Noise stability `Stab_ρ[f] = ∑_S ρ^{|S|} f̂(S)²` (`Boolean.Cube.noiseStability`). -/
abbrev Stab (ρ : ℝ) (f : PM n → ℝ) : ℝ := Boolean.Cube.noiseStability ρ f

/-- The probabilistic noise sensitivity: `Pr[f(x) ≠ f(y)]`, `x` uniform and `y` obtained from `x`
by flipping each coordinate independently with probability `δ`. -/
def noisyDisagree (δ : ℝ) (f : PM n → ℝ) : ℝ :=
  ∑ x : PM n, ∑ y : PM n,
    (1 / 2 ^ n : ℝ) * (∏ i, if x i = y i then 1 - δ else δ) * (if f x ≠ f y then 1 else 0)

/-- Discrete derivative `D_i f(x) = (f(x^{i→1}) - f(x^{i→-1}))/2`
(recall `+1 ↔ false`, `-1 ↔ true`). -/
def D (i : Fin n) (f : PM n → ℝ) : PM n → ℝ :=
  fun x => (f (Function.update x i false) - f (Function.update x i true)) / 2

/-- Low-degree influence `Inf_i^{≤k}[f] = ∑_{|S| ≤ k, S ∋ i} f̂(S)²`. -/
def InfLe (k : ℕ) (i : Fin n) (f : PM n → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S ∧ S.card ≤ k), Boolean.Cube.fhat f S ^ 2

/-- Noisy influence `Inf_i^{(ρ)}[f] = ∑_{S ∋ i} ρ^{|S|-1} f̂(S)²` (the paper writes `ρ = 1-γ`). -/
def InfNoisy (ρ : ℝ) (i : Fin n) (f : PM n → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S), ρ ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2

/-- Total noisy influence `I^{(ρ)}[f] = ∑_i Inf_i^{(ρ)}[f]`. -/
def totInfNoisy (ρ : ℝ) (f : PM n → ℝ) : ℝ := ∑ i : Fin n, InfNoisy ρ i f

/-- The restriction `f_{R|z}`: coordinates in `R` free, the others fixed to `z`.  It is a function
on the whole cube that does not depend on the coordinates outside `R`. -/
def restr (R : Finset (Fin n)) (z : PM n) (f : PM n → ℝ) : PM n → ℝ :=
  fun x => f (Boolean.Cube.mix R x z)

/-- Variation of `f` on `R`: `Vr_R[f] = 𝔼_z[Var[f_{R|z}]]`. -/
def Vr (R : Finset (Fin n)) (f : PM n → ℝ) : ℝ :=
  Boolean.Cube.avg (fun z : PM n => Boolean.Cube.var (restr R z f))

/-- Probability that a `δ`-random subset (each coordinate independently with prob. `δ`) is `R`. -/
def subsetWeight (δ : ℝ) (R : Finset (Fin n)) : ℝ := δ ^ R.card * (1 - δ) ^ (n - R.card)

/-- Expectation over a `δ`-random subset `R ⊆ [n]`. -/
def subsetExpect (δ : ℝ) (F : Finset (Fin n) → ℝ) : ℝ :=
  ∑ R : Finset (Fin n), subsetWeight δ R * F R

/-- Expectation over a `δ`-random restriction `(R, z)` (`R` `δ`-random, `z` uniform). -/
def restrExpect (δ : ℝ) (F : Finset (Fin n) → PM n → ℝ) : ℝ :=
  ∑ R : Finset (Fin n), subsetWeight δ R * Boolean.Cube.avg (fun z : PM n => F R z)

/-- `Avg_{J̄} f = ∑_{S ⊆ J} f̂(S) χ_S` (average over the coordinates outside `J`). -/
def avgOut (J : Finset (Fin n)) (f : PM n → ℝ) : PM n → ℝ :=
  fun x => ∑ S ∈ J.powerset, Boolean.Cube.fhat f S * Boolean.Cube.χ S x

/-- `L` is linear: `L^{=1} = L`, i.e. `L̂(S) = 0` unless `|S| = 1`. -/
def IsLinear (L : PM n → ℝ) : Prop := ∀ S : Finset (Fin n), S.card ≠ 1 → Boolean.Cube.fhat L S = 0

/-! ### Spectral helpers -/

lemma card_PM_real : (Fintype.card (PM n) : ℝ) = 2 ^ n := by
  rw [Boolean.Cube.card_Omega_real, Fintype.card_fin]

lemma fhat_eq_sum (f : PM n → ℝ) (S : Finset (Fin n)) :
    Boolean.Cube.fhat f S = (1 / 2 ^ n : ℝ) * ∑ x : PM n, f x * Boolean.Cube.χ S x := by
  rw [Boolean.Cube.fhat, Boolean.Cube.ip, Boolean.Cube.avg, card_PM_real]

lemma ip_self_eq_sum (f : PM n → ℝ) :
    Boolean.Cube.ip f f = ∑ S : Finset (Fin n), Boolean.Cube.fhat f S ^ 2 := (Boolean.Cube.parseval_coeffs f).symm

/-- Averages commute with finite sums. -/
lemma avg_finset_sum {β : Type*} (s : Finset β) (g : β → PM n → ℝ) :
    Boolean.Cube.avg (fun x => ∑ b ∈ s, g b x) = ∑ b ∈ s, Boolean.Cube.avg (g b) := by
  unfold Boolean.Cube.avg
  rw [sum_comm, mul_sum]

lemma fhat_one (S : Finset (Fin n)) :
    Boolean.Cube.fhat (fun _ : PM n => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  have h := Boolean.Cube.chi_orthonormal (∅ : Finset (Fin n)) S
  have h1 : Boolean.Cube.χ (∅ : Finset (Fin n)) = fun _ => (1 : ℝ) := Boolean.Cube.χ_empty
  rw [h1] at h
  rw [Boolean.Cube.fhat, h]
  by_cases hS : S = ∅ <;> simp [hS, eq_comm]

/-- Level sums as sums over frequencies: `∑_j g(j) W^j[f] = ∑_S g(|S|) f̂(S)²`. -/
lemma sum_range_mul_W (g : ℕ → ℝ) (f : PM n → ℝ) :
    ∑ j ∈ range (n + 1), g j * W j f = ∑ S : Finset (Fin n), g S.card * Boolean.Cube.fhat f S ^ 2 := by
  classical
  have hmaps : ∀ S ∈ (univ : Finset (Finset (Fin n))), S.card ∈ range (n + 1) := by
    intro S _
    have := S.card_le_univ
    simp only [Fintype.card_fin] at this
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ => ?_
  rw [W, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_filter.mp hS).2]

lemma W_eq_sum (j : ℕ) (f : PM n → ℝ) :
    W j f = ∑ S : Finset (Fin n), (if S.card = j then 1 else 0) * Boolean.Cube.fhat f S ^ 2 := by
  classical
  rw [W, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

lemma Wgt_eq_sum (k : ℕ) (f : PM n → ℝ) :
    Wgt k f = ∑ S : Finset (Fin n), (if k < S.card then 1 else 0) * Boolean.Cube.fhat f S ^ 2 := by
  classical
  rw [Wgt, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

/-- (7) as a sum over frequencies. -/
lemma NS_eq_sum (δ : ℝ) (f : PM n → ℝ) :
    NS δ f = (1 / 2) * ∑ S : Finset (Fin n), (1 - (1 - 2 * δ) ^ S.card) * Boolean.Cube.fhat f S ^ 2 := by
  rw [NS, sum_range_mul_W (fun j => 1 - (1 - 2 * δ) ^ j)]

lemma NSderiv_eq_sum (δ : ℝ) (f : PM n → ℝ) :
    NSderiv δ f = ∑ S : Finset (Fin n),
      (S.card : ℝ) * (1 - 2 * δ) ^ (S.card - 1) * Boolean.Cube.fhat f S ^ 2 := by
  rw [NSderiv, sum_range_mul_W (fun j => (j : ℝ) * (1 - 2 * δ) ^ (j - 1))]

lemma var_eq_sum (f : PM n → ℝ) :
    Boolean.Cube.var f = ∑ S : Finset (Fin n), (if S = ∅ then 0 else 1) * Boolean.Cube.fhat f S ^ 2 := by
  classical
  rw [Boolean.Cube.var_fourier, ← sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n)))]
  simp only [ite_true, zero_mul, add_zero]
  refine sum_congr rfl fun S hS => ?_
  simp [ne_of_mem_erase hS]

/-! ### The flip kernel -/

/-- One coordinate of the flip kernel: `[b = c](1-δ) + [b ≠ c]δ = (1 + (1-2δ) sgn b sgn c)/2`. -/
lemma flip_kernel_coord (δ : ℝ) (b c : Bool) :
    (if b = c then 1 - δ else δ) = (1 + (1 - 2 * δ) * (Boolean.Cube.sgn b * Boolean.Cube.sgn c)) / 2 := by
  cases b <;> cases c <;> simp <;> ring

/-- The flip kernel diagonalises on characters with eigenvalue `(1-2δ)^{|S|}`. -/
lemma flip_kernel_eq (δ : ℝ) (x y : PM n) :
    (∏ i, if x i = y i then 1 - δ else δ) =
      (1 / 2 ^ n : ℝ) * ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * (Boolean.Cube.χ S x * Boolean.Cube.χ S y) := by
  simp_rw [flip_kernel_coord, div_eq_mul_inv, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← Boolean.Cube.sum_powerset_prod, powerset_univ]
  rw [mul_comm, inv_pow, one_mul]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_const, Boolean.Cube.χ, Boolean.Cube.χ, ← prod_mul_distrib]

/-- Bilinear form of the flip kernel: `𝔼_{x, y ~ δ-flip x}[u(x) v(y)] = ∑_S (1-2δ)^{|S|} û(S) v̂(S)`. -/
lemma flip_kernel_bilinear (δ : ℝ) (u v : PM n → ℝ) :
    ∑ x : PM n, ∑ y : PM n, (1 / 2 ^ n : ℝ) * (∏ i, if x i = y i then 1 - δ else δ) * (u x * v y) =
      ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * (Boolean.Cube.fhat u S * Boolean.Cube.fhat v S) := by
  have hR : ∀ S : Finset (Fin n), (1 - 2 * δ) ^ S.card * (Boolean.Cube.fhat u S * Boolean.Cube.fhat v S) =
      ∑ x : PM n, ∑ y : PM n, (1 / 2 ^ n : ℝ) * ((1 / 2 ^ n : ℝ) *
        ((1 - 2 * δ) ^ S.card * (Boolean.Cube.χ S x * Boolean.Cube.χ S y))) * (u x * v y) := by
    intro S
    rw [fhat_eq_sum, fhat_eq_sum, mul_mul_mul_comm, sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  simp_rw [hR, flip_kernel_eq, mul_sum, sum_mul]
  exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm

/-! ### Fourier expansion of a restriction -/

/-- `f_{R|z}(x) = ∑_S f̂(S) χ_{S\R}(z) χ_{S∩R}(x)`. -/
lemma restr_fourier (R : Finset (Fin n)) (z : PM n) (f : PM n → ℝ) (x : PM n) :
    restr R z f x = ∑ S : Finset (Fin n), Boolean.Cube.fhat f S * Boolean.Cube.χ (S \ R) z * Boolean.Cube.χ (S ∩ R) x := by
  rw [restr, congrFun (Boolean.Cube.fourier_expand f) (Boolean.Cube.mix R x z)]
  refine sum_congr rfl fun S _ => ?_
  rw [Boolean.Cube.chi_mix]
  ring

/-- Fourier coefficients of a restriction: `f̂_{R|z}(T) = ∑_{S ∩ R = T} f̂(S) χ_{S\R}(z)`
(an empty sum unless `T ⊆ R`). -/
lemma fhat_restr_eq_sum (R : Finset (Fin n)) (z : PM n) (f : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.fhat (restr R z f) T =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ R = T), Boolean.Cube.fhat f S * Boolean.Cube.χ (S \ R) z := by
  have e : (fun x => restr R z f x * Boolean.Cube.χ T x) = fun x => ∑ S : Finset (Fin n),
      (Boolean.Cube.fhat f S * Boolean.Cube.χ (S \ R) z) * (Boolean.Cube.χ (S ∩ R) x * Boolean.Cube.χ T x) := by
    funext x
    rw [restr_fourier, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    ring
  rw [Boolean.Cube.fhat, Boolean.Cube.ip, e, avg_finset_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [Boolean.Cube.avg_const_mul_left, Boolean.Cube.χ_orthonormal]
  split_ifs <;> simp

/-- `𝔼_z[f̂_{R|z}(T)²] = ∑_{S ∩ R = T} f̂(S)²`. -/
lemma avg_fhat_restr_sq (R : Finset (Fin n)) (f : PM n → ℝ) (T : Finset (Fin n)) :
    Boolean.Cube.avg (fun z => Boolean.Cube.fhat (restr R z f) T ^ 2) =
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S ∩ R = T), Boolean.Cube.fhat f S ^ 2 := by
  set F := univ.filter (fun S : Finset (Fin n) => S ∩ R = T)
  have e : (fun z => Boolean.Cube.fhat (restr R z f) T ^ 2) = fun z => ∑ S ∈ F, ∑ S' ∈ F,
      (Boolean.Cube.fhat f S * Boolean.Cube.fhat f S') * (Boolean.Cube.χ (S \ R) z * Boolean.Cube.χ (S' \ R) z) := by
    funext z
    rw [fhat_restr_eq_sum, sq, sum_mul_sum]
    refine sum_congr rfl fun S _ => sum_congr rfl fun S' _ => ?_
    ring
  rw [e, avg_finset_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [avg_finset_sum]
  rw [sum_eq_single S]
  · rw [Boolean.Cube.avg_const_mul_left, Boolean.Cube.χ_orthonormal]
    simp [sq]
  · intro S' hS' hne
    rw [Boolean.Cube.avg_const_mul_left, Boolean.Cube.χ_orthonormal]
    refine mul_eq_zero_of_right _ (ite_eq_right_iff.mpr fun hsd => absurd ?_ hne)
    have h1 := (mem_filter.mp hS).2
    have h2 := (mem_filter.mp hS').2
    rw [← sdiff_union_inter S R, ← sdiff_union_inter S' R, hsd, h1, h2]
  · intro h; exact absurd hS h

/-- Spectral averages of a restriction: for any weight `g` on frequencies,
`𝔼_z[∑_T g(T) f̂_{R|z}(T)²] = ∑_S g(S ∩ R) f̂(S)²`. -/
lemma avg_sum_fhat_restr_sq (R : Finset (Fin n)) (f : PM n → ℝ) (g : Finset (Fin n) → ℝ) :
    Boolean.Cube.avg (fun z => ∑ T : Finset (Fin n), g T * Boolean.Cube.fhat (restr R z f) T ^ 2) =
      ∑ S : Finset (Fin n), g (S ∩ R) * Boolean.Cube.fhat f S ^ 2 := by
  rw [avg_finset_sum]
  simp_rw [Boolean.Cube.avg_const_mul_left, avg_fhat_restr_sq, mul_sum]
  conv_rhs => rw [← sum_fiberwise (s := (univ : Finset (Finset (Fin n)))) (g := fun S => S ∩ R)]
  refine sum_congr rfl fun T _ => sum_congr rfl fun S hS => ?_
  rw [(mem_filter.mp hS).2]

/-! ### Discrete derivatives -/

lemma chi_update_mem (S : Finset (Fin n)) (x : PM n) (i : Fin n) (b : Bool) (hi : i ∈ S) :
    Boolean.Cube.χ S (Function.update x i b) = Boolean.Cube.sgn b * Boolean.Cube.χ (S.erase i) x := by
  unfold Boolean.Cube.χ
  rw [← mul_prod_erase S _ hi, Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-! ### Concavity of `NS` -/

/-- Tangent-line inequality for `t ↦ t^(k+1)` on `[0, ∞)`. -/
lemma pow_succ_tangent (k : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a ^ (k + 1) + (k + 1) * a ^ k * (x - a) ≤ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 : 0 ≤ ((k : ℝ) + 1) * a ^ k * (x - a) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ha _)) (sq_nonneg _)
    have e1 : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by ring
    have e2 : a ^ (k + 1 + 1) + ((↑(k + 1) : ℝ) + 1) * a ^ (k + 1) * (x - a)
        = x * (a ^ (k + 1) + (k + 1) * a ^ k * (x - a)) - ((k : ℝ) + 1) * a ^ k * (x - a) ^ 2 := by
      push_cast; ring
    rw [e1, e2]
    linarith

/-- One frequency of the concavity of `NS`. -/
lemma NS_term_tangent (k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (1 / 2) * (1 - (1 - 2 * b) ^ k) ≤
      (1 / 2) * (1 - (1 - 2 * a) ^ k) + (k : ℝ) * (1 - 2 * a) ^ (k - 1) * (b - a) := by
  rcases k with _ | k
  · simp
  · have := pow_succ_tangent k (x := 1 - 2 * b) (a := 1 - 2 * a) (by linarith [hb.2])
      (by linarith [ha.2])
    simp only [Nat.add_sub_cancel]
    push_cast
    nlinarith [this]

/-! ### Basic identities -/

/-- (7) agrees with the probabilistic definition for Boolean-valued `f`. -/
theorem NS_eq_noisyDisagree (f : PM n → ℝ) (hf : IsBooleanValued f) (δ : ℝ) :
    NS δ f = noisyDisagree δ f := by
  have hind : ∀ x y, (if f x ≠ f y then (1 : ℝ) else 0) = (1 * 1 - f x * f y) / 2 := by
    intro x y
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> simp [hx, hy] <;> norm_num
  have hsq : Boolean.Cube.ip f f = 1 := by
    have : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
      funext x; rcases hf x with hx | hx <;> simp [hx]
    rw [Boolean.Cube.ip, this]
    exact Boolean.Cube.avg_const_one
  have h1 := flip_kernel_bilinear (n := n) δ (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  have h2 := flip_kernel_bilinear δ f f
  have e : noisyDisagree δ f = (1 / 2) *
      ((∑ x : PM n, ∑ y : PM n, (1 / 2 ^ n : ℝ) * (∏ i, if x i = y i then 1 - δ else δ) * (1 * 1))
      - ∑ x : PM n, ∑ y : PM n, (1 / 2 ^ n : ℝ) * (∏ i, if x i = y i then 1 - δ else δ) *
          (f x * f y)) := by
    rw [noisyDisagree, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hind]; ring
  have hone : ∑ S : Finset (Fin n), (1 - 2 * δ) ^ S.card *
      (Boolean.Cube.fhat (fun _ : PM n => (1 : ℝ)) S * Boolean.Cube.fhat (fun _ : PM n => (1 : ℝ)) S) = 1 := by
    rw [sum_eq_single ∅ (fun S _ hS => by simp [fhat_one, hS]) (by simp)]
    simp [Boolean.Cube.avg_const_one]
  have hpar : ∑ S : Finset (Fin n), Boolean.Cube.fhat f S ^ 2 = 1 := by rw [← ip_self_eq_sum, hsq]
  rw [e, h1, h2, hone, NS_eq_sum]
  congr 1
  simp only [sub_mul, one_mul, sum_sub_distrib, hpar]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  ring

/-- Parseval by levels: `∑_j W^j[f] = 𝔼[f²]`. -/
theorem sum_W_eq (f : PM n → ℝ) : ∑ j ∈ range (n + 1), W j f = Boolean.Cube.ip f f := by
  have := sum_range_mul_W (fun _ => (1 : ℝ)) f
  simp only [one_mul] at this
  rw [this, ip_self_eq_sum]

/-- `Var[f] = ∑_{j ≥ 1} W^j[f] = W^{>0}[f]`. -/
theorem var_eq_Wgt_zero (f : PM n → ℝ) : Boolean.Cube.var f = Wgt 0 f := by
  rw [var_eq_sum, Wgt_eq_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S = ∅
  · simp [h]
  · simp [h, card_pos.mpr (nonempty_iff_ne_empty.mpr h)]

/-- `Vr_R[f] = ∑_{S ∩ R ≠ ∅} f̂(S)²`. -/
theorem Vr_eq_fourier (R : Finset (Fin n)) (f : PM n → ℝ) :
    Vr R f = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => (S ∩ R).Nonempty), Boolean.Cube.fhat f S ^ 2 := by
  rw [Vr]
  simp_rw [var_eq_sum]
  rw [avg_sum_fhat_restr_sq R f (fun T => if T = ∅ then 0 else 1), sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S ∩ R = ∅
  · simp [h]
  · simp [h, nonempty_iff_ne_empty.mpr h]

/-- `D_i f(x) = ∑_{S ∋ i} f̂(S) χ_{S \ {i}}(x)` (corrected formula, see
`Gaussian/KindlerODonnell/ERRATA.md`). -/
theorem D_eq_fourier (i : Fin n) (f : PM n → ℝ) (x : PM n) :
    D i f x = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => i ∈ S),
      Boolean.Cube.fhat f S * Boolean.Cube.χ (S.erase i) x := by
  have e : ∀ y, f y = ∑ S, Boolean.Cube.fhat f S * Boolean.Cube.χ S y := fun y =>
    congrFun (Boolean.Cube.fourier_expand f) y
  rw [D, e, e, ← sum_sub_distrib, sum_div, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, chi_update_mem S x i _ hi, Boolean.Cube.sgn_false, Boolean.Cube.sgn_true]
    ring
  · simp only [hi, ↓reduceIte, Boolean.Cube.chi_update_nmem S x i _ hi]
    ring

/-- `NS_f(½) = ½ Var[f]`. -/
theorem NS_half (f : PM n → ℝ) : NS (1 / 2) f = Boolean.Cube.var f / 2 := by
  have h : ∑ S : Finset (Fin n), (1 - (1 - 2 * (1 / 2 : ℝ)) ^ S.card) * Boolean.Cube.fhat f S ^ 2
      = ∑ S : Finset (Fin n), (if S = ∅ then 0 else 1) * Boolean.Cube.fhat f S ^ 2 := by
    refine sum_congr rfl fun S _ => ?_
    by_cases h : S = ∅
    · simp [h]
    · have : S.card ≠ 0 := by simpa [card_eq_zero] using h
      simp [h, zero_pow this]
  rw [NS_eq_sum, var_eq_sum, h]
  ring

/-- `NS_f` is monotone on `[0, ½]`. -/
theorem NS_monotoneOn (f : PM n → ℝ) : MonotoneOn (fun δ => NS δ f) (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  simp only [NS_eq_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => ?_) (by norm_num)
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : (1 - 2 * b) ^ S.card ≤ (1 - 2 * a) ^ S.card :=
    pow_le_pow_left₀ (by linarith [hb.2]) (by linarith) _
  linarith

/-- Concavity of `NS_f` on `[0, ½]` in tangent-line form:
`NS_f(b) ≤ NS_f(a) + NS'_f(a)(b - a)` for `a, b ∈ [0, ½]`. -/
theorem NS_concave_tangent (f : PM n → ℝ) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    NS b f ≤ NS a f + NSderiv a f * (b - a) := by
  rw [NS_eq_sum, NS_eq_sum, NSderiv_eq_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have h := mul_le_mul_of_nonneg_right (NS_term_tangent S.card ha hb) (sq_nonneg (Boolean.Cube.fhat f S))
  linarith

/-- `Inf_i^{(ρ)}` is monotone in `ρ ≥ 0`. -/
theorem InfNoisy_mono (i : Fin n) (f : PM n → ℝ) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') :
    InfNoisy ρ i f ≤ InfNoisy ρ' i f := by
  unfold InfNoisy
  refine Finset.sum_le_sum fun S _ => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h _) (sq_nonneg _)

end Cube
end Gaussian.KindlerODonnell
