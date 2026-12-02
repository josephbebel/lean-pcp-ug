import Boolean.Fourier.Basis
import Boolean.Fourier.Walsh
import Boolean.Fourier.NoiseDiagonalization

/-!
# The level-1 projection calculus on the Boolean cube

This file formalizes §5.1 ("Elementary identities") of Khot–O'Donnell, *SDP gaps and
UGC-hardness for Max-Cut-Gain*, specialized to the discrete cube.

The paper states these identities for an arbitrary probability measure `μ` on `ℝⁿ` and
functions `f : ℝⁿ → ℝ^d`.  We keep the vector-valued generality (`f : Boolean.Cube.Ω ι → H` for a
real inner product space `H`), which the SDP relaxation `sup_{f : X → B_d}` needs, but fix the
domain to the cube with the uniform measure.  The general-`μ` version is only needed for the
discretization of the Gaussian SDP gap in §6 of the paper, which is not formalized.

## Main definitions

* `UniqueGames.KhotODonnell.avgV`  — vector-valued uniform average `𝔼[f]`.
* `UniqueGames.KhotODonnell.ipV`   — the inner product `⟨f, g⟩ = 𝔼[⟪f(x), g(x)⟫]`.
* `UniqueGames.KhotODonnell.coeff1` — the orthogonal coefficient `f̂(i) = 𝔼[xᵢ · f(x)] ∈ H`.
* `UniqueGames.KhotODonnell.P1`    — the level-1 projection `(P₁f)(x) = ∑ᵢ f̂(i) xᵢ`.
* `UniqueGames.KhotODonnell.DR`    — the Davie–Reeds operator `R_λ f = P₁ f - λ · f`.

## Main results

The identities of the lemma of §5.1:

* `ipV_P1_right`        — `⟨f, P₁g⟩ = ∑ᵢ ⟪f̂(i), ĝ(i)⟫`.
* `ipV_P1_P1`           — `⟨P₁f, P₁g⟩ = ∑ᵢ ⟪f̂(i), ĝ(i)⟫`; hence `P₁` is an orthogonal projection
  and the "projection deficiency" `Δ₁ = P₁² - P₁` of the paper vanishes on the cube.
* `ipV_self_eq_add`     — `‖f‖² = ‖P₁f‖² + ‖f - P₁f‖²`, the paper's identity with `⟨Δ₁f, f⟩ = 0`.
* `ipV_DR_self`         — `⟨f, R_λ f⟩ = ∑ᵢ ‖f̂(i)‖² - λ ‖f‖²`.
* `ipV_DR_self_eq`      — `⟨f, R_{1-ε} f⟩ = ε ∑ᵢ ‖f̂(i)‖² - (1-ε) ‖P₁f - f‖²`, the identity every
  later bound is derived from.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ## Vector-valued averages and inner product -/

/-- Uniform average of a vector-valued function on the cube, `𝔼_{x}[f(x)]`. -/
def avgV (f : Ω ι → H) : H := ((1 : ℝ) / (Fintype.card (Ω ι) : ℝ)) • ∑ x : Ω ι, f x

/-- The inner product on vector-valued cube functions, `⟨f, g⟩ = 𝔼[⟪f(x), g(x)⟫]`.

For `H = ℝ` this is `Boolean.Cube.ip`; see `ipV_real`. -/
def ipV (f g : Ω ι → H) : ℝ := avg (fun x => (inner ℝ (f x) (g x) : ℝ))

lemma ipV_real (f g : Ω ι → ℝ) : ipV f g = ip f g := by
  simp [ipV, ip, RCLike.inner_apply, mul_comm]

lemma ipV_comm (f g : Ω ι → H) : ipV f g = ipV g f := by
  simp only [ipV]
  exact congrArg avg (funext fun x => real_inner_comm _ _)

/-- Constants pull out of a uniform average. -/
lemma avg_const_mul (c : ℝ) (g : Ω ι → ℝ) : avg (fun x => c * g x) = c * avg g := by
  have h : ∑ x : Ω ι, c * g x = c * ∑ x : Ω ι, g x := (Finset.mul_sum _ _ _).symm
  unfold avg
  rw [h]
  ring

lemma ipV_sub_left (f g h : Ω ι → H) :
    ipV (fun x => f x - g x) h = ipV f h - ipV g h := by
  simp only [ipV]
  rw [show (fun x : Ω ι => (inner ℝ (f x - g x) (h x) : ℝ))
      = (fun x : Ω ι => (-1 : ℝ) * (inner ℝ (g x) (h x) : ℝ)
          + (inner ℝ (f x) (h x) : ℝ)) from
    funext fun x => by rw [inner_sub_left]; ring]
  rw [avg_linear]
  ring

lemma ipV_sub_right (f g h : Ω ι → H) :
    ipV f (fun x => g x - h x) = ipV f g - ipV f h := by
  rw [ipV_comm, ipV_sub_left, ipV_comm f g, ipV_comm f h]

lemma ipV_self_nonneg (f : Ω ι → H) : 0 ≤ ipV f f := by
  simp only [ipV]
  refine le_trans ?_ (avg_le_avg (f := fun _ : Ω ι => (0 : ℝ))
    (g := fun x => (inner ℝ (f x) (f x) : ℝ)) (fun x => real_inner_self_nonneg))
  simp [avg]

/-- Pulling a vector-valued average out of the left slot of an inner product. -/
lemma inner_avgV_left (f : Ω ι → H) (v : H) :
    (inner ℝ (avgV f) v : ℝ) = avg (fun x => (inner ℝ (f x) v : ℝ)) := by
  rw [avgV, real_inner_smul_left, sum_inner, avg]

/-- Pulling a vector-valued average out of the right slot of an inner product. -/
lemma inner_avgV_right (v : H) (f : Ω ι → H) :
    (inner ℝ v (avgV f) : ℝ) = avg (fun x => (inner ℝ v (f x) : ℝ)) := by
  rw [real_inner_comm, inner_avgV_left]
  exact congrArg avg (funext fun x => real_inner_comm _ _)

/-! ## The coordinate functions

On the cube the `i`-th coordinate is the singleton Walsh character `χ_{i}`.  We record the two
facts about them the whole development rests on: they are `±1`-valued and orthonormal. -/

/-- The `i`-th coordinate function `xᵢ : Ω ι → ℝ`, i.e. the singleton character `χ_{i}`. -/
abbrev coord (i : ι) : Ω ι → ℝ := χ ({i} : Finset ι)

/-- Coordinates are orthonormal: `𝔼[xᵢ xⱼ] = δᵢⱼ`.  This is what makes the paper's projection
deficiency `⟨Δ₁f, f⟩` vanish on the cube. -/
lemma avg_coord_mul_coord (i j : ι) :
    avg (fun x => coord i x * coord j x) = if i = j then (1 : ℝ) else 0 := by
  rw [χ_orthonormal]
  simp [Finset.singleton_inj]

/-! ## The level-1 projection -/

/-- The orthogonal coefficient `f̂(i) = 𝔼[xᵢ · f(x)] ∈ H`. -/
def coeff1 (f : Ω ι → H) (i : ι) : H := avgV (fun x => coord i x • f x)

/-- The level-1 projection `(P₁ f)(x) = ∑ᵢ f̂(i) xᵢ`. -/
def P1 (f : Ω ι → H) : Ω ι → H := fun x => ∑ i : ι, coord i x • coeff1 f i

/-- The Davie–Reeds operator `R_λ f = P₁ f - λ · f`. -/
def DR (lam : ℝ) (f : Ω ι → H) : Ω ι → H := fun x => P1 f x - lam • f x

/-- For scalar functions the orthogonal coefficient is the level-1 Fourier coefficient. -/
lemma coeff1_real (f : Ω ι → ℝ) (i : ι) : coeff1 f i = fhat f ({i} : Finset ι) := by
  simp [coeff1, avgV, fhat, ip, avg, smul_eq_mul, Finset.mul_sum, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- The `i`-th coordinate function is the `±1` sign of the `i`-th bit. -/
@[simp] lemma coord_apply (i : ι) (x : Ω ι) : coord i x = sgn (x i) := by
  simp [coord, χ]

/-- The level-1 projection of a scalar function is the Rademacher sum
`(P₁f)(x) = ∑ᵢ f̂(i) xᵢ`.  This is the random variable to which the heavy-tail argument of the
cube Long Code theorem (Khot–O'Donnell §5.3) is applied. -/
lemma P1_real (f : Ω ι → ℝ) (x : Ω ι) :
    P1 f x = ∑ i : ι, fhat f ({i} : Finset ι) * sgn (x i) := by
  simp only [P1, coord_apply, coeff1_real, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `⟪f̂(i), v⟫ = 𝔼[xᵢ ⟪f(x), v⟫]`. -/
lemma inner_coeff1_left (f : Ω ι → H) (i : ι) (v : H) :
    (inner ℝ (coeff1 f i) v : ℝ) = avg (fun x => coord i x * (inner ℝ (f x) v : ℝ)) := by
  rw [coeff1, inner_avgV_left]
  exact congrArg avg (funext fun x => real_inner_smul_left _ _ _)

/-- Bilinear form of the first identity of §5.1: `⟨f, P₁g⟩ = ∑ᵢ ⟪f̂(i), ĝ(i)⟫`. -/
lemma ipV_P1_right (f g : Ω ι → H) :
    ipV f (P1 g) = ∑ i : ι, (inner ℝ (coeff1 f i) (coeff1 g i) : ℝ) := by
  have h : ∀ x : Ω ι, (inner ℝ (f x) (P1 g x) : ℝ)
      = ∑ i : ι, coord i x * (inner ℝ (f x) (coeff1 g i) : ℝ) := by
    intro x
    rw [P1, inner_sum]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  calc ipV f (P1 g)
      = avg (fun x => ∑ i : ι, coord i x * (inner ℝ (f x) (coeff1 g i) : ℝ)) := by
        simp only [ipV]; exact congrArg avg (funext h)
    _ = ∑ i : ι, avg (fun x => coord i x * (inner ℝ (f x) (coeff1 g i) : ℝ)) :=
        avg_sum Finset.univ _
    _ = ∑ i : ι, (inner ℝ (coeff1 f i) (coeff1 g i) : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_coeff1_left]

/-- The first identity of §5.1: `⟨f, P₁f⟩ = ∑ᵢ ‖f̂(i)‖²`. -/
lemma ipV_P1_self (f : Ω ι → H) : ipV f (P1 f) = ∑ i : ι, ‖coeff1 f i‖ ^ 2 := by
  rw [ipV_P1_right]
  exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _

/-- The level-1 coefficients of `P₁ f` are those of `f`: `P₁` is idempotent, so the paper's
projection deficiency operator `Δ₁ = P₁² - P₁` vanishes identically on the cube. -/
lemma coeff1_P1 (f : Ω ι → H) (i : ι) : coeff1 (P1 f) i = coeff1 f i := by
  have h : ∀ v : H, (inner ℝ (coeff1 (P1 f) i) v : ℝ) = (inner ℝ (coeff1 f i) v : ℝ) := by
    intro v
    rw [inner_coeff1_left (P1 f) i v]
    have hpt : ∀ x : Ω ι, coord i x * (inner ℝ (P1 f x) v : ℝ)
        = ∑ j : ι, (inner ℝ (coeff1 f j) v : ℝ) * (coord i x * coord j x) := by
      intro x
      rw [P1, sum_inner, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [real_inner_smul_left]; ring
    calc avg (fun x => coord i x * (inner ℝ (P1 f x) v : ℝ))
        = avg (fun x => ∑ j : ι, (inner ℝ (coeff1 f j) v : ℝ) * (coord i x * coord j x)) :=
          congrArg avg (funext hpt)
      _ = ∑ j : ι, avg (fun x => (inner ℝ (coeff1 f j) v : ℝ) * (coord i x * coord j x)) :=
          avg_sum Finset.univ _
      _ = ∑ j : ι, (inner ℝ (coeff1 f j) v : ℝ) * (if i = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [avg_const_mul, avg_coord_mul_coord]
      _ = (inner ℝ (coeff1 f i) v : ℝ) := by simp
  exact ext_inner_right ℝ h

/-- `P₁` is an orthogonal projection: `⟨P₁f, P₁g⟩ = ⟨f, P₁g⟩`.  Equivalently the paper's
`⟨Δ₁ f, f⟩ = ∑_{i,j} (𝔼[xᵢxⱼ] - δᵢⱼ) ⟪f̂(i), f̂(j)⟫` is `0`, because `𝔼[xᵢxⱼ] = δᵢⱼ` on the
cube. -/
lemma ipV_P1_P1 (f g : Ω ι → H) : ipV (P1 f) (P1 g) = ipV f (P1 g) := by
  rw [ipV_P1_right, ipV_P1_right]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff1_P1]

/-- `P₁f` is orthogonal to the residual `f - P₁f`. -/
lemma ipV_sub_P1_P1 (f : Ω ι → H) : ipV (fun x => f x - P1 f x) (P1 f) = 0 := by
  rw [ipV_sub_left, ipV_P1_P1]
  ring

/-- `‖f‖² = ‖P₁f‖² + ‖f - P₁f‖²` on the cube (§5.1).  The paper's `⟨Δ₁f, f⟩` term is absent
because `P₁` is an orthogonal projection here. -/
lemma ipV_self_eq_add (f : Ω ι → H) :
    ipV f f = ipV (P1 f) (P1 f) + ipV (fun x => f x - P1 f x) (fun x => f x - P1 f x) := by
  have hres : ipV (fun x => f x - P1 f x) (fun x => f x - P1 f x)
      = ipV f f - ipV f (P1 f) - (ipV (P1 f) f - ipV (P1 f) (P1 f)) := by
    rw [ipV_sub_left, ipV_sub_right, ipV_sub_right]
  have hcomm : ipV (P1 f) f = ipV f (P1 f) := ipV_comm _ _
  have hproj : ipV (P1 f) (P1 f) = ipV f (P1 f) := ipV_P1_P1 f f
  rw [hres, hcomm, hproj]
  ring

/-! ## The Davie–Reeds form -/

/-- Expanding the Davie–Reeds operator against a test function. -/
lemma ipV_DR_right (lam : ℝ) (f g : Ω ι → H) :
    ipV f (DR lam g) = ipV f (P1 g) - lam * ipV f g := by
  simp only [ipV, DR]
  rw [show (fun x : Ω ι => (inner ℝ (f x) (P1 g x - lam • g x) : ℝ))
      = (fun x : Ω ι => (-lam) * (inner ℝ (f x) (g x) : ℝ) + (inner ℝ (f x) (P1 g x) : ℝ)) from
    funext fun x => by rw [inner_sub_right, real_inner_smul_right]; ring]
  rw [avg_linear]
  ring

/-- `⟨f, R_λ f⟩ = ∑ᵢ ‖f̂(i)‖² - λ ‖f‖²` (§5.1). -/
lemma ipV_DR_self (lam : ℝ) (f : Ω ι → H) :
    ipV f (DR lam f) = (∑ i : ι, ‖coeff1 f i‖ ^ 2) - lam * ipV f f := by
  rw [ipV_DR_right, ipV_P1_self]

/-- The identity of §5.1 from which every bound in the paper is derived:
`⟨f, R_{1-ε} f⟩ = ε ∑ᵢ ‖f̂(i)‖² - (1-ε) ‖P₁f - f‖²`. -/
theorem ipV_DR_self_eq (eps : ℝ) (f : Ω ι → H) :
    ipV f (DR (1 - eps) f)
      = eps * (∑ i : ι, ‖coeff1 f i‖ ^ 2)
        - (1 - eps) * ipV (fun x => f x - P1 f x) (fun x => f x - P1 f x) := by
  have hP : ipV (P1 f) (P1 f) = ∑ i : ι, ‖coeff1 f i‖ ^ 2 := by
    rw [ipV_P1_P1, ipV_P1_self]
  rw [ipV_DR_self, ipV_self_eq_add f, hP]
  ring

end

end UniqueGames.KhotODonnell
