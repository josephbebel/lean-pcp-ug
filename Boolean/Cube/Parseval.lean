import Slice.Harmonic.DegreeProjection
import Slice.Harmonic.L2Orthogonality
import Slice.Influence.Coordinate
import Slice.Harmonic.CharacterNorm.PLike
import Boolean.Cube.Influence
import Boolean.Cube.Completeness
import Invariance.FKMW.L2Invariance.Diagonalization
import Invariance.FKMW.SimilarSlices.StepC
import Slice.Harmonic.NormComparison
import Invariance.FKMW.L2Invariance.PLike
import Slice.Harmonic.Derivative
import ForMathlib.Algebra.Order.AbsSubConvexComb
import Invariance.FKMW.SimilarSlices.L2PLike
open Slice.MultilinearPoly
open Finset

namespace Boolean

open BigOperators Boolean.MultilinearPoly Real Boolean.MultilinearPoly Slice.Fourier Boolean.MultilinearPoly

variable {n : ℕ}

/-!
# Mean, Parseval and Fourier inversion on the biased cube

Results on the `p`-biased cube `({0,1}ⁿ, μ_p)`, `0 < p < 1`:

* `cubeMeanP`, the `μ_p`-expectation of an arbitrary function, with `|𝔼 h| ≤ 𝔼 |h|`,
  `𝔼 |h| ≤ √(𝔼 h²)`, and the Lipschitz bound `lipschitz_cs_cube`:
  `|𝔼 ψ(f) - 𝔼 ψ(g)| ≤ C ‖f - g‖₂` for `C`-Lipschitz `ψ`.
* `cubeL2Sq_eq_sum_cubeFourierCoeff_sq`: Parseval's identity `‖f‖² = ∑_S f̂(S)²`.
* `cubeFourierInversion`: `f = ∑_S f̂(S) ω_S`.
* `cubeFourierCoeff_discreteDerivativeBool`: the Fourier coefficients of the discrete derivative
  `D_i F`, and `cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool`: `‖D_i F‖² = Inf_i(F)`.
-/

/-! ### Cube mean for general functions -/

/-- Expectation of a function under the biased cube measure μ_p.
This is E_{μ_p}[g] = ∑_x g(x) · ∏_i (if x_i then p else 1-p). -/
noncomputable def cubeMeanP (n : ℕ) (p : ℝ) (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, g x * ∏ i : Fin n, if x i then p else (1 - p)

/-- The cube mean of `g²` equals `cubeL2Sq g`. -/
lemma cubeMeanP_sq_eq_cubeL2Sq (n : ℕ) (p : ℝ) (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n p (fun x => g x ^ 2) = cubeL2Sq n p g := by
  simp [cubeMeanP, cubeL2Sq]

/-- The cube weights are nonnegative. -/
lemma cubeWeight_nonneg (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (x : Fin n → Bool) :
    0 ≤ ∏ i : Fin n, if x i then p else (1 - p) := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> linarith

/-- A sum over `Bool` is `f true + f false`. -/
lemma sum_bool_eq (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true, false} from rfl]
  simp [Finset.sum_insert, Finset.sum_singleton]

/-- The cube weights sum to 1. -/
lemma cubeWeight_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i = true then p else (1 - p)) = 1 := by
  -- Product-sum interchange: `∑_x ∏_i f(x_i) = ∏_i ∑_b f(b)`.
  convert (Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b = true then p else 1 - p)).symm
  -- Each coordinate sum is `p + (1 - p) = 1`.
  have h_inner : ∑ b : Bool, (if b = true then p else 1 - p) = 1 := by
    rw [sum_bool_eq]
    simp only [ite_true, reduceCtorEq, ite_false]
    ring
  simp only [h_inner, Finset.prod_const_one]

/-- `|𝔼_{μ_p} h| ≤ 𝔼_{μ_p} |h|`. -/
lemma abs_cubeMeanP_le (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    |cubeMeanP n p h| ≤ cubeMeanP n p (fun x => |h x|) := by
  unfold cubeMeanP
  calc |∑ x, h x * ∏ i, if x i then p else (1 - p)|
      ≤ ∑ x, |h x * ∏ i, if x i then p else (1 - p)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |h x| * |∏ i, if x i then p else (1 - p)| := by simp only [abs_mul]
    _ = ∑ x, |h x| * ∏ i, if x i then p else (1 - p) := by
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        rw [abs_of_nonneg (cubeWeight_nonneg n p hp_pos hp_lt_one x)]

/-- `cubeMeanP` of the constant `1` is `1` (weights sum to `1`). -/
lemma cubeMeanP_const_one (n : ℕ) (p : ℝ) :
    cubeMeanP n p (fun _ : (Fin n → Bool) => (1 : ℝ)) = 1 := by
  classical
  unfold cubeMeanP
  -- Reduce to the fact that the cube weights sum to `1`.
  have hweight_eq :
      (∑ x : Fin n → Bool, ∏ i : Fin n, (if x i then p else (1 - p))) =
        ∑ x : Fin n → Bool, ∏ i : Fin n, (if x i = true then p else (1 - p)) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    refine Finset.prod_congr rfl ?_
    intro i hi
    cases hx' : x i <;> simp
  simpa [hweight_eq] using (cubeWeight_sum_eq_one (n := n) (p := p))

/-- If `|g| ≤ 1` pointwise, then `|cubeMeanP g| ≤ 1`. -/
lemma abs_cubeMeanP_le_one_of_forall_abs_le_one (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : (Fin n → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |cubeMeanP n p g| ≤ 1 := by
  have habs : |cubeMeanP n p g| ≤ cubeMeanP n p (fun x => |g x|) :=
    abs_cubeMeanP_le (n := n) (p := p) hp_pos hp_lt_one g
  have hle :
      cubeMeanP n p (fun x => |g x|) ≤ cubeMeanP n p (fun _ : (Fin n → Bool) => (1 : ℝ)) := by
    classical
    unfold cubeMeanP
    refine Finset.sum_le_sum ?_
    intro x hx
    have hw_nonneg : 0 ≤ (∏ i : Fin n, (if x i then p else (1 - p))) :=
      cubeWeight_nonneg (n := n) (p := p) hp_pos hp_lt_one x
    have : |g x| * (∏ i : Fin n, (if x i then p else (1 - p)))
        ≤ 1 * (∏ i : Fin n, (if x i then p else (1 - p))) :=
      mul_le_mul_of_nonneg_right (hg x) hw_nonneg
    simpa [mul_assoc] using this
  have hone : cubeMeanP n p (fun _ : (Fin n → Bool) => (1 : ℝ)) = 1 := cubeMeanP_const_one n p
  exact le_trans habs (le_trans hle (by simp only [hone, le_refl]))

/-- If both terms lie in `[-1,1]`, their difference has absolute value at most `2`. -/
lemma abs_sub_le_two_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 2 := by
  have h :
      |a - b| ≤ |a| + |b| := by
    -- `|a - b| = |a + (-b)| ≤ |a| + |b|`.
    simpa [sub_eq_add_neg] using (abs_add_le a (-b))
  calc
    |a - b| ≤ |a| + |b| := h
    _ ≤ 1 + 1 := add_le_add ha hb
    _ = 2 := by norm_num

/-- Cauchy–Schwarz for `cubeMeanP`: `𝔼_{μ_p} |h| ≤ √(𝔼_{μ_p} h²)`, since the weights are
nonnegative and sum to `1`. -/
lemma cubeMeanP_abs_le_sqrt_sq (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (h : (Fin n → Bool) → ℝ) :
    cubeMeanP n p (fun x => |h x|) ≤ Real.sqrt (cubeMeanP n p (fun x => h x ^ 2)) := by
  unfold cubeMeanP
  let w : (Fin n → Bool) → ℝ := fun x => ∏ i : Fin n, if x i then p else (1 - p)
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => cubeWeight_nonneg n p hp_pos hp_lt_one x
  have hw_sum : ∑ x, w x = 1 := cubeWeight_sum_eq_one n p
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |h x| * Real.sqrt (w x)) (fun x => Real.sqrt (w x))
  have h_prod : ∀ x, |h x| * Real.sqrt (w x) * Real.sqrt (w x) = |h x| * w x := fun x => by
    have : Real.sqrt (w x) * Real.sqrt (w x) = w x := Real.mul_self_sqrt (hw_nonneg x)
    rw [mul_assoc, this]
  have h_sq_g : ∀ x, Real.sqrt (w x) ^ 2 = w x := fun x => Real.sq_sqrt (hw_nonneg x)
  have h_sq_f : ∀ x, (|h x| * Real.sqrt (w x)) ^ 2 = h x ^ 2 * w x := fun x => by
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw_nonneg x)]
  simp_rw [h_prod, h_sq_g, h_sq_f] at hCS
  rw [hw_sum, mul_one] at hCS
  have h_lhs_nonneg : 0 ≤ ∑ x, |h x| * w x :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (abs_nonneg _) (hw_nonneg x))
  calc ∑ x, |h x| * w x
      ≤ Real.sqrt ((∑ x, |h x| * w x) ^ 2) := (Real.sqrt_sq h_lhs_nonneg).symm.le
    _ ≤ Real.sqrt (∑ x, h x ^ 2 * w x) := Real.sqrt_le_sqrt hCS

/-- Lipschitz–Cauchy–Schwarz for cube expectations: for `0 < p < 1`, a `C`-Lipschitz
`ψ : ℝ → ℝ` and `f, g` on the cube,
`|𝔼_{μ_p}[ψ ∘ f] - 𝔼_{μ_p}[ψ ∘ g]| ≤ C · √(cubeL2Sq (f - g))`. -/
lemma lipschitz_cs_cube (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hψ : ∀ x y, |ψ x - ψ y| ≤ C * |x - y|)
    (f g : (Fin n → Bool) → ℝ) :
    |cubeMeanP n p (fun x => ψ (f x)) - cubeMeanP n p (fun x => ψ (g x))| ≤
      C * Real.sqrt (cubeL2Sq n p (fun x => f x - g x)) := by
  -- Step 1: Rewrite difference as cubeMeanP of difference
  have h_diff : cubeMeanP n p (fun x => ψ (f x)) - cubeMeanP n p (fun x => ψ (g x)) =
      cubeMeanP n p (fun x => ψ (f x) - ψ (g x)) := by
    unfold cubeMeanP
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [h_diff]
  -- Step 2: |E[h]| ≤ E[|h|]
  have h_abs := abs_cubeMeanP_le n p hp_pos hp_lt_one (fun x => ψ (f x) - ψ (g x))
  -- Step 3: E[|ψ∘f - ψ∘g|] ≤ C * E[|f - g|] by Lipschitz
  have h_lipschitz : cubeMeanP n p (fun x => |ψ (f x) - ψ (g x)|) ≤
      C * cubeMeanP n p (fun x => |f x - g x|) := by
    unfold cubeMeanP
    have h_rw : C * ∑ x, (|f x - g x| * ∏ i, (if x i = true then p else (1 - p))) =
        ∑ x, C * (|f x - g x| * ∏ i, (if x i = true then p else (1 - p))) := by
      rw [Finset.mul_sum]
    rw [h_rw]
    apply Finset.sum_le_sum
    intro x _
    have hψ_bound := hψ (f x) (g x)
    have hw := cubeWeight_nonneg n p hp_pos hp_lt_one x
    calc |ψ (f x) - ψ (g x)| * ∏ i, (if x i = true then p else (1 - p))
        ≤ (C * |f x - g x|) * ∏ i, (if x i = true then p else (1 - p)) := by
          apply mul_le_mul_of_nonneg_right hψ_bound hw
      _ = C * (|f x - g x| * ∏ i, (if x i = true then p else (1 - p))) := by ring
  -- Step 4: E[|f - g|] ≤ √(E[(f-g)²]) by Cauchy–Schwarz
  have h_cs := cubeMeanP_abs_le_sqrt_sq n p hp_pos hp_lt_one (fun x => f x - g x)
  have h_eq : cubeL2Sq n p (fun x => f x - g x) = cubeMeanP n p (fun x => (f x - g x) ^ 2) := by
    unfold cubeL2Sq cubeMeanP
    rfl
  calc |cubeMeanP n p (fun x => ψ (f x) - ψ (g x))|
      ≤ cubeMeanP n p (fun x => |ψ (f x) - ψ (g x)|) := h_abs
    _ ≤ C * cubeMeanP n p (fun x => |f x - g x|) := h_lipschitz
    _ ≤ C * Real.sqrt (cubeMeanP n p (fun x => (f x - g x) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left h_cs hC
    _ = C * Real.sqrt (cubeL2Sq n p (fun x => f x - g x)) := by rw [h_eq]

/-! ### Cube Parseval identity -/

/-- Parseval's identity for the biased cube: for `0 < p < 1`,
`cubeL2Sq n p f = ∑_S (cubeFourierCoeff n p f S)²`.

With `g = ∑_S f̂(S) ω_S`, finite Parseval gives `‖g‖² = ∑_S f̂(S)²` and `⟨f, g⟩ = ∑_S f̂(S)²`, so
`‖f - g‖² = ‖f‖² - ∑_S f̂(S)²`. The reproducing-kernel identity
`sum_cubeCharacter_mul_cubeCharacter` shows `f = g` pointwise, hence `‖f - g‖² = 0`. -/
lemma cubeL2Sq_eq_sum_cubeFourierCoeff_sq (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p f = ∑ S : Finset (Fin n), (cubeFourierCoeff n p f S) ^ 2 := by
  classical
  let hat := cubeFourierCoeff n p f
  let χ := cubeCharacter n p
  -- Define the Fourier expansion g = ∑_S hat(S) * χ_S
  let g : (Fin n → Bool) → ℝ := fun x =>
    ∑ S : Finset (Fin n), hat S * χ S x
  -- g has ‖g‖² = ∑_S hat(S)² by finite Parseval (cubeL2Sq_sum_cubeCharacter)
  have hg_norm : cubeL2Sq n p g = ∑ S : Finset (Fin n), (hat S) ^ 2 := by
    simpa [g, pow_two] using
      (cubeL2Sq_sum_cubeCharacter (n := n) (p := p) hp_pos hp_lt_one
        Finset.univ (fun S => hat S))
  -- ⟪f, g⟩ = ∑_S hat(S)² by expanding and using orthonormality
  have hfg : ⟪f, g⟫cube[n,p] = ∑ S : Finset (Fin n), (hat S) ^ 2 := by
    -- Linearity: ⟪f, ∑_S hat(S) χ_S⟩ = ∑_S hat(S) ⟪f, χ_S⟩
    have hsum := cubeInner_sum_right (n := n) (p := p)
      (s := Finset.univ) (f := f)
      (G := fun S x => hat S * χ S x)
    -- Each term: hat(S) * ⟪f, χ_S⟩ = hat(S) * hat(S) = hat(S)²
    have hsum' :
        ⟪f, g⟫cube[n,p] = ∑ S : Finset (Fin n), hat S * ⟪f, χ S⟫cube[n,p] := by
      rw [hsum]
      refine Finset.sum_congr rfl ?_
      intro S _
      rw [cubeInner_smul_right]
    rw [hsum']
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [pow_two]
    rfl
  -- Compute `‖f - g‖²` with the subtraction formula.
  have hsub := cubeL2Sq_sub_eq (n := n) (p := p) (f := f) (g := g)
  -- ‖f - g‖² = ‖f‖² + ‖g‖² - 2⟪f, g⟩ = ‖f‖² - ∑_S hat(S)²
  have hdiff : cubeL2Sq n p (fun x => f x - g x) =
      cubeL2Sq n p f - ∑ S : Finset (Fin n), (hat S) ^ 2 := by
    calc cubeL2Sq n p (fun x => f x - g x)
        = cubeL2Sq n p f + cubeL2Sq n p g - 2 * ⟪f, g⟫cube[n,p] := hsub
      _ = cubeL2Sq n p f + (∑ S : Finset (Fin n), (hat S) ^ 2) -
            2 * (∑ S : Finset (Fin n), (hat S) ^ 2) := by rw [hg_norm, hfg]
      _ = cubeL2Sq n p f - ∑ S : Finset (Fin n), (hat S) ^ 2 := by ring
  have hnonneg : 0 ≤ cubeL2Sq n p (fun x => f x - g x) := by
    unfold cubeL2Sq
    refine Finset.sum_nonneg ?_
    intro x _
    have hw : 0 ≤ cubeWeight n p x := cubeWeight_nonneg n p hp_pos hp_lt_one x
    exact mul_nonneg (sq_nonneg _) hw
  -- So ‖f‖² ≥ ∑_S hat(S)² (Bessel)
  have hBessel : ∑ S : Finset (Fin n), (hat S) ^ 2 ≤ cubeL2Sq n p f := by
    linarith [hnonneg, hdiff]
  -- hat_{f-g}(S) = hat_f(S) - hat_g(S) = hat(S) - hat(S) = 0
  have hcoeff_zero : ∀ S : Finset (Fin n),
      cubeFourierCoeff n p (fun x => f x - g x) S = 0 := by
    intro S
    rw [cubeFourierCoeff_sub]
    -- hat_g(S) = hat(S) because g = ∑_T hat(T) χ_T
    have hg_coeff : cubeFourierCoeff n p g S = hat S := by
      simp only [g]
      rw [cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one]
      simp
    rw [hg_coeff]
    ring
  have hdiff_zero : cubeL2Sq n p (fun x => f x - g x) = 0 := by
    -- Fourier inversion `f(x) = ∑_S f̂(S) ω_S(x)` via the reproducing kernel
    -- `∑_S ω_S(y) ω_S(x) = 1[y = x] / weight(x)`.
    have hfg_eq : ∀ x, f x = g x := by
      intro x
      have hkernel := MultilinearPoly.sum_cubeCharacter_mul_cubeCharacter n p hp_pos hp_lt_one x x
      simp only [ite_true] at hkernel
      have hweight_pos := MultilinearPoly.cubeWeight_pos n p hp_pos hp_lt_one x
      have hweight_ne := MultilinearPoly.cubeWeight_ne_zero n p hp_pos hp_lt_one x
      simp only [g]
      have hinv : f x = ∑ S : Finset (Fin n), hat S * χ S x := by
        -- f(x) = ∑_y weight(y) * f(y) * kernel(y,x)
        -- where kernel(y,x) = ∑_S χ_S(y) * χ_S(x) = if y=x then 1/weight(y) else 0
        have h1 : f x = ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
            (if y = x then 1 / cubeWeight n p y else 0) := by
          -- Only the y = x term is nonzero
          have hsum : ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
              (if y = x then 1 / cubeWeight n p y else 0) =
              cubeWeight n p x * f x * (1 / cubeWeight n p x) := by
            have hmem : x ∈ (Finset.univ : Finset (Fin n → Bool)) := Finset.mem_univ x
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte]
            · intro y _ hy
              simp only [hy, ↓reduceIte, mul_zero]
            · intro hx
              exact (hx hmem).elim
          have hsimpl : cubeWeight n p x * f x * (1 / cubeWeight n p x) = f x := by
            field_simp
          rw [hsum, hsimpl]
        have h2 : ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
            (if y = x then 1 / cubeWeight n p y else 0) =
            ∑ y, cubeWeight n p y * f y *
              (∑ S : Finset (Fin n), χ S y * χ S x) := by
          congr 1
          ext y
          by_cases hy : y = x
          · subst hy
            have hk := MultilinearPoly.sum_cubeCharacter_mul_cubeCharacter n p hp_pos hp_lt_one y y
            simp only [↓reduceIte] at hk
            simp only [χ, ↓reduceIte]
            rw [hk]
          · have hk := MultilinearPoly.sum_cubeCharacter_mul_cubeCharacter n p hp_pos hp_lt_one y x
            simp only [hy, ↓reduceIte] at hk
            simp only [χ, hy, ↓reduceIte]
            rw [hk, mul_zero]
        have h3 : ∑ y, cubeWeight n p y * f y * (∑ S : Finset (Fin n), χ S y * χ S x) =
            ∑ S : Finset (Fin n), (∑ y, cubeWeight n p y * f y * χ S y) * χ S x := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          ext S
          rw [Finset.sum_mul]
          congr 1
          ext y
          ring
        have h4 : ∀ S, (∑ y, cubeWeight n p y * f y * χ S y) = hat S := by
          intro S
          simp only [hat, cubeFourierCoeff, cubeInner]
          congr 1
          ext y
          ring
        rw [h1, h2, h3]
        congr 1
        ext S
        rw [h4]
      exact hinv
    have hzero : (fun x => f x - g x) = (fun _ => 0) := by
      funext x
      simp [hfg_eq x]
    rw [hzero]
    simp [cubeL2Sq]
  linarith [hdiff, hdiff_zero]

/-- Fourier inversion on the `p`-biased cube: for `0 < p < 1`, every `f : {0,1}ⁿ → ℝ`
satisfies `f(x) = ∑_S f̂(S) ω_S(x)`, where `f̂(S) = cubeFourierCoeff n p f S` and
`ω_S = cubeCharacter n p S`. -/
lemma cubeFourierInversion (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), cubeFourierCoeff n p f S * cubeCharacter n p S x := by
  let hat := cubeFourierCoeff n p f
  let χ := cubeCharacter n p
  -- Use the reproducing kernel: ∑_S χ_S(y) χ_S(x) = δ_{xy} / weight(x)
  have hweight_ne := MultilinearPoly.cubeWeight_ne_zero n p hp_pos hp_lt_one x
  have h1 : f x = ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
      (if y = x then 1 / cubeWeight n p y else 0) := by
    -- Only the y = x term is nonzero
    have hsum : ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
        (if y = x then 1 / cubeWeight n p y else 0) =
        cubeWeight n p x * f x * (1 / cubeWeight n p x) := by
      have hmem : x ∈ (Finset.univ : Finset (Fin n → Bool)) := Finset.mem_univ x
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
      · intro y _ hy
        simp only [hy, ↓reduceIte, mul_zero]
      · intro hx
        exact (hx hmem).elim
    have hsimpl : cubeWeight n p x * f x * (1 / cubeWeight n p x) = f x := by
      field_simp
    rw [hsum, hsimpl]
  have h2 : ∑ y : (Fin n → Bool), cubeWeight n p y * f y *
      (if y = x then 1 / cubeWeight n p y else 0) =
      ∑ y, cubeWeight n p y * f y *
        (∑ S : Finset (Fin n), χ S y * χ S x) := by
    congr 1
    ext y
    by_cases hy : y = x
    · subst hy
      have hk := MultilinearPoly.sum_cubeCharacter_mul_cubeCharacter n p hp_pos hp_lt_one y y
      simp only [↓reduceIte] at hk
      simp only [χ, ↓reduceIte]
      rw [hk]
    · have hk := MultilinearPoly.sum_cubeCharacter_mul_cubeCharacter n p hp_pos hp_lt_one y x
      simp only [hy, ↓reduceIte] at hk
      simp only [χ, hy, ↓reduceIte]
      rw [hk, mul_zero]
  have h3 : ∑ y, cubeWeight n p y * f y * (∑ S : Finset (Fin n), χ S y * χ S x) =
      ∑ S : Finset (Fin n), (∑ y, cubeWeight n p y * f y * χ S y) * χ S x := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext S
    rw [Finset.sum_mul]
    congr 1
    ext y
    ring
  have h4 : ∀ S, (∑ y, cubeWeight n p y * f y * χ S y) = hat S := by
    intro S
    simp only [hat, cubeFourierCoeff, cubeInner]
    congr 1
    ext y
    ring
  rw [h1, h2, h3]
  congr 1
  ext S
  rw [h4]

/-- Fourier coefficients of the discrete derivative: for `0 < p < 1` and any `F` on the
`p`-biased cube, `(D_i F)^(S) = F̂(S ∪ {i}) / √(p(1-p))` when `i ∉ S`, and `0` when `i ∈ S`.

This follows from the derivative of a character: `D_i ω_S = ω_{S∖{i}} / √(p(1-p))` when `i ∈ S`,
and `D_i ω_S = 0` when `i ∉ S`. -/
lemma cubeFourierCoeff_discreteDerivativeBool {n : ℕ} (p : ℝ) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) (F : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    cubeFourierCoeff n p (discreteDerivativeBool F i) S =
      if i ∈ S then 0
      else cubeFourierCoeff n p F (insert i S) / Real.sqrt (p * (1 - p)) := by
  classical
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq_pos
  have hsqrt_ne : Real.sqrt (p * (1 - p)) ≠ 0 := ne_of_gt hsqrt_pos
  -- Character at x with x_i = true/false
  have hchar_true : ∀ T x, cubeCharacter n p T (Function.update x i true) =
      if i ∈ T then ((1 - p) / Real.sqrt (p * (1 - p))) * cubeCharacter n p (T.erase i) x
      else cubeCharacter n p T x := by
    intro T x
    simp only [cubeCharacter]
    split_ifs with hi
    · have hT : T = insert i (T.erase i) := (Finset.insert_erase hi).symm
      conv_lhs => rw [hT]
      rw [Finset.prod_insert (Finset.notMem_erase i T)]
      simp only [Function.update_self, ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hji]
    · apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [Function.update_of_ne hji]
  have hchar_false : ∀ T x, cubeCharacter n p T (Function.update x i false) =
      if i ∈ T then ((-p) / Real.sqrt (p * (1 - p))) * cubeCharacter n p (T.erase i) x
      else cubeCharacter n p T x := by
    intro T x
    simp only [cubeCharacter]
    split_ifs with hi
    · have hT : T = insert i (T.erase i) := (Finset.insert_erase hi).symm
      conv_lhs => rw [hT]
      rw [Finset.prod_insert (Finset.notMem_erase i T)]
      simp only [Function.update_self]
      have hfirst : ((if (false : Bool) = true then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p)) =
          -p / Real.sqrt (p * (1 - p)) := by simp
      rw [hfirst, neg_div]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hji]
    · apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp only [Function.update_of_ne hji]
  -- Derivative of a character
  have hderiv_char : ∀ T x, discreteDerivativeBool (cubeCharacter n p T) i x =
      if i ∈ T then (1 / Real.sqrt (p * (1 - p))) * cubeCharacter n p (T.erase i) x
      else 0 := by
    intro T x
    simp only [discreteDerivativeBool, hchar_true, hchar_false]
    split_ifs with hi
    · -- `(1-p)/√(p(1-p)) - (-p)/√(p(1-p)) = 1/√(p(1-p))`
      ring
    · ring
  -- Fourier coefficients of `D_i ω_T`, by orthonormality
  have hchar_coeff : ∀ T : Finset (Fin n),
      cubeFourierCoeff n p (discreteDerivativeBool (cubeCharacter n p T) i) S =
        if i ∈ S then 0 else if T = insert i S then 1 / Real.sqrt (p * (1 - p)) else 0 := by
    intro T
    -- `D_i ω_T = ω_{T∖{i}} / √(p(1-p))` if `i ∈ T`, else `0`
    by_cases hi : i ∈ T
    · -- i ∈ T case
      have hD : discreteDerivativeBool (cubeCharacter n p T) i =
          fun x => (1 / Real.sqrt (p * (1 - p))) * cubeCharacter n p (T.erase i) x := by
        funext x
        rw [hderiv_char T x, ite_eq_left hi]
      rw [hD, cubeFourierCoeff_smul]
      have horth := cubeFourierCoeff_cubeCharacter n p hp_pos hp_lt_one S (T.erase i)
      rw [horth]
      by_cases hiS : i ∈ S
      · -- `i ∈ S`: both sides are `0`
        have hneq : S ≠ T.erase i := by
          intro heq
          have := Finset.notMem_erase i T
          rw [← heq] at this
          exact this hiS
        simp [hiS, hneq]
      · -- `i ∉ S`
        simp only [hiS, ite_false]
        by_cases hST : S = T.erase i
        · -- S = T.erase i implies T = insert i S (since i ∈ T)
          have hTeq : T = insert i S := by
            rw [hST]
            exact (Finset.insert_erase hi).symm
          rw [ite_eq_left hST, ite_eq_left hTeq, mul_one]
        · -- S ≠ T.erase i implies T ≠ insert i S (since if T = insert i S, then T.erase i = S)
          have hTneq : T ≠ insert i S := by
            intro heq
            have h1 : T.erase i = (insert i S).erase i := by rw [heq]
            rw [Finset.erase_insert hiS] at h1
            exact hST h1.symm
          simp only [hST, hTneq, ite_false, mul_zero]
    · -- i ∉ T case: D_i χ_T = 0
      have hD : ∀ x, discreteDerivativeBool (cubeCharacter n p T) i x = 0 := by
        intro x
        rw [hderiv_char T x, ite_eq_right hi]
      simp only [cubeFourierCoeff, cubeInner]
      simp only [hD, zero_mul, Finset.sum_const_zero]
      split_ifs with hiS hT
      · rfl
      · -- `T = insert i S` contradicts `i ∉ T`
        exfalso; exact hi (hT ▸ Finset.mem_insert_self i S)
      · rfl
  -- Expand `F = ∑_T F̂(T) ω_T` and use linearity of `D_i` and of the coefficients.
  let hat := cubeFourierCoeff n p F
  let χ := cubeCharacter n p
  -- Step 1: F x = ∑_T hat(T) * χ_T(x) by Fourier inversion
  have hF_expand : ∀ x, F x = ∑ T : Finset (Fin n), hat T * χ T x := by
    intro x
    exact cubeFourierInversion n p hp_pos hp_lt_one F x
  -- Step 2: D_i F x = ∑_T hat(T) * D_i χ_T x (linearity of discrete derivative)
  have hDiF : ∀ x, discreteDerivativeBool F i x =
      ∑ T : Finset (Fin n), hat T * discreteDerivativeBool (χ T) i x := by
    intro x
    simp only [discreteDerivativeBool]
    rw [hF_expand (Function.update x i true), hF_expand (Function.update x i false)]
    simp only [← Finset.sum_sub_distrib]
    congr 1
    ext T
    ring
  -- Step 3: cubeFourierCoeff n p (D_i F) S = ∑_T hat(T) * cubeFourierCoeff n p (D_i χ_T) S
  have hcoeff_linear : cubeFourierCoeff n p (discreteDerivativeBool F i) S =
      ∑ T : Finset (Fin n), hat T * cubeFourierCoeff n p (discreteDerivativeBool (χ T) i) S := by
    have heq : discreteDerivativeBool F i = fun x =>
        ∑ T : Finset (Fin n), hat T * discreteDerivativeBool (χ T) i x := by
      funext x; exact hDiF x
    rw [heq]
    rw [cubeFourierCoeff_sum_left]
    congr 1
    ext T
    exact cubeFourierCoeff_smul n p (hat T) _ S
  rw [hcoeff_linear]
  have hsum_transform : (∑ T : Finset (Fin n), hat T *
      cubeFourierCoeff n p (discreteDerivativeBool (χ T) i) S) =
      ∑ T : Finset (Fin n), hat T *
        (if i ∈ S then 0 else if T = insert i S then 1 / Real.sqrt (p * (1 - p)) else 0) := by
    congr 1
    ext T
    rw [hchar_coeff T]
  rw [hsum_transform]
  split_ifs with hiS
  · -- Case i ∈ S: sum is 0
    simp only [mul_zero, Finset.sum_const_zero]
  · -- Case i ∉ S: only T = insert i S contributes
    have hsum_eq : (∑ T : Finset (Fin n), hat T *
        (if T = insert i S then 1 / Real.sqrt (p * (1 - p)) else 0)) =
        hat (insert i S) / Real.sqrt (p * (1 - p)) := by
      have hT_contrib : ∀ T : Finset (Fin n),
          hat T * (if T = insert i S then 1 / Real.sqrt (p * (1 - p)) else 0) =
            if T = insert i S then hat (insert i S) / Real.sqrt (p * (1 - p)) else 0 := by
        intro T
        split_ifs with hT
        · subst hT; ring
        · ring
      simp only [hT_contrib]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [hsum_eq]

/-- For `0 < p < 1`, the `L²(μ_p)` norm of the discrete derivative is the influence:
`‖D_i F‖²_{μ_p} = cubeInfluenceBool n p F i = (1/(p(1-p))) ∑_{T ∋ i} F̂(T)²`.

By Parseval and `cubeFourierCoeff_discreteDerivativeBool`, the left side is
`(1/(p(1-p))) ∑_{S ∌ i} F̂(S ∪ {i})²`; reindex by `T = S ∪ {i}`. -/
lemma cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool (n : ℕ) (p : ℝ) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) (F : (Fin n → Bool) → ℝ) (i : Fin n) :
    cubeL2Sq n p (discreteDerivativeBool F i) = MultilinearPoly.cubeInfluenceBool n p F i := by
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hsqrt_sq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (le_of_lt hpq_pos)
  rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]
  have hcoeff : ∀ S : Finset (Fin n),
      (cubeFourierCoeff n p (discreteDerivativeBool F i) S) ^ 2 =
        if i ∈ S then 0
        else (cubeFourierCoeff n p F (insert i S)) ^ 2 / (p * (1 - p)) := by
    intro S
    rw [cubeFourierCoeff_discreteDerivativeBool (n := n) (p := p) hp_pos hp_lt_one F i S]
    split_ifs with hi
    · simp
    · rw [div_pow, hsqrt_sq]
  simp only [hcoeff]
  -- Split sum: only S with i ∉ S contribute
  have hsplit : (∑ S : Finset (Fin n),
      if i ∈ S then (0 : ℝ) else (cubeFourierCoeff n p F (insert i S)) ^ 2 / (p * (1 - p))) =
    (1 / (p * (1 - p))) * ∑ S : Finset (Fin n),
      if i ∈ S then 0 else (cubeFourierCoeff n p F (insert i S)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro S _
    split_ifs
    · ring
    · ring
  rw [hsplit]
  -- Reindex: {S : i ∉ S} ↔ {T : i ∈ T} via S ↦ insert i S, T ↦ T.erase i
  have hreindex : (∑ S : Finset (Fin n),
      if i ∈ S then (0 : ℝ) else (cubeFourierCoeff n p F (insert i S)) ^ 2) =
    ∑ T : Finset (Fin n), if i ∈ T then (cubeFourierCoeff n p F T) ^ 2 else 0 := by
    have hlhs : (∑ S : Finset (Fin n),
        if i ∈ S then (0 : ℝ) else (cubeFourierCoeff n p F (insert i S)) ^ 2) =
      (Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).sum
        (fun S => (cubeFourierCoeff n p F (insert i S)) ^ 2) := by
      have hswap : ∀ S : Finset (Fin n),
          (if i ∈ S then (0 : ℝ) else (cubeFourierCoeff n p F (insert i S)) ^ 2) =
          (if i ∉ S then (cubeFourierCoeff n p F (insert i S)) ^ 2 else 0) := by
        intro S; split_ifs <;> simp_all
      simp_rw [hswap]
      rw [← Finset.sum_filter]
    have hrhs : (∑ T : Finset (Fin n),
        if i ∈ T then (cubeFourierCoeff n p F T) ^ 2 else 0) =
      (Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T)).sum
        (fun T => (cubeFourierCoeff n p F T) ^ 2) := by
      rw [← Finset.sum_filter]
    -- Bijection between the two filtered sets
    have hbij : (Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).sum
        (fun S => (cubeFourierCoeff n p F (insert i S)) ^ 2) =
      (Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T)).sum
        (fun T => (cubeFourierCoeff n p F T) ^ 2) := by
      refine Finset.sum_bij' (fun S _ => insert i S) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.mem_insert_self i S
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact Finset.notMem_erase i T
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.erase_insert hS
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact Finset.insert_erase hT
      · intro S _
        rfl
    rw [hlhs, hrhs, hbij]
  rw [hreindex]
  rfl


end Boolean
