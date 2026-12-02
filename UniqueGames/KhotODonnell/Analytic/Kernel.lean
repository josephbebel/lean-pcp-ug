import UniqueGames.KhotODonnell.Analytic.NegProbOperator

/-!
# The kernel of `A_ε`

`UniqueGames.KhotODonnell.Analytic.NegProbOperator` defines the quadratic form `koForm` of the
Khot–O'Donnell operator `A_ε` by its Fourier expansion, which is all the analysis needs.  The
reduction to Max-Cut-Gain needs more: to produce a Max-Cut-Gain instance it must know that `-A_ε`
is a probability distribution on pairs, with non-negative entries summing to `1`.  This file
proves that.

Concretely, `A_ε = -(p·T_1 + (1-p)·T_{-1/2})` where `T_ρ` is the Bonami–Beckner operator, whose
kernel picks `y` from `x` by resampling each coordinate: `yᵢ = xᵢ` with probability `(1+ρ)/2` and
`yᵢ = ¬xᵢ` with probability `(1-ρ)/2`.  For `ρ = -1/2` those probabilities are `1/4` and `3/4`,
both non-negative, which is why the negative correlation parameter is harmless and `A_ε` is a
negative probability operator.

`T_ρ` is built here as an explicit kernel rather than reusing `Boolean.Cube.Tρ` (a `foldl` of
single-coordinate operators), because the reduction needs the kernel entries, not only the
operator.

## Main results

* `sum_corrTrans_mul_chi` — `T_ρ χ_T = ρ^{|T|} χ_T`, proved by factoring the sum over the cube
  into a product over coordinates (`Fintype.prod_sum`).
* `sum_sum_koKernel_mul` — `∑_{x,y} K_ε(x,y) f(x) g(y) = -⟨f, A_ε g⟩`, tying the kernel to the
  Fourier-side definition of `koForm`.
* `koKernel_nonneg`, `sum_sum_koKernel` — `-A_ε` is a probability distribution on pairs.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## One coordinate -/

/-- The per-coordinate transition weight of `T_ρ`: keep the bit with probability `(1+ρ)/2`, flip
it with probability `(1-ρ)/2`. -/
def coordKernel (ρ : ℝ) (a b : Bool) : ℝ := if a = b then (1 + ρ) / 2 else (1 - ρ) / 2

lemma coordKernel_nonneg {ρ : ℝ} (h : |ρ| ≤ 1) (a b : Bool) : 0 ≤ coordKernel ρ a b := by
  have h1 : -1 ≤ ρ := (abs_le.mp h).1
  have h2 : ρ ≤ 1 := (abs_le.mp h).2
  unfold coordKernel
  split_ifs <;> linarith

lemma coordKernel_comm (ρ : ℝ) (a b : Bool) : coordKernel ρ a b = coordKernel ρ b a := by
  unfold coordKernel
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

/-- Each row of the coordinate kernel is a probability distribution. -/
lemma sum_coordKernel (ρ : ℝ) (a : Bool) : ∑ b : Bool, coordKernel ρ a b = 1 := by
  cases a <;> simp [coordKernel] <;> ring

/-- The coordinate kernel contracts the `±1` sign by exactly `ρ`.  This single computation is the
source of the eigenvalue `ρ^{|T|}`. -/
lemma sum_coordKernel_mul_sgn (ρ : ℝ) (a : Bool) :
    ∑ b : Bool, coordKernel ρ a b * sgn b = ρ * sgn a := by
  cases a <;> simp [coordKernel] <;> ring

omit [Fintype ι] in
/-- One coordinate of the product formula for `T_ρ χ_T`: the coordinate kernel maps the factor
`sgn b` (for `i ∈ T`) to `ρ * sgn a` and the factor `1` (for `i ∉ T`) to `1`. -/
lemma sum_coordKernel_ite (ρ : ℝ) (T : Finset ι) (i : ι) (a : Bool) :
    ∑ b : Bool, coordKernel ρ a b * (if i ∈ T then sgn b else 1)
      = if i ∈ T then ρ * sgn a else 1 := by
  split_ifs with h
  · simpa using sum_coordKernel_mul_sgn ρ a
  · simpa using sum_coordKernel ρ a

/-! ## The transition kernel on the cube -/

/-- The `ρ`-correlated transition kernel `T_ρ(x, y) = ∏ᵢ k_ρ(xᵢ, yᵢ)`. -/
def corrTrans (ρ : ℝ) (x y : Ω ι) : ℝ := ∏ i : ι, coordKernel ρ (x i) (y i)

omit [DecidableEq ι] in
lemma corrTrans_nonneg {ρ : ℝ} (h : |ρ| ≤ 1) (x y : Ω ι) : 0 ≤ corrTrans ρ x y :=
  Finset.prod_nonneg fun _ _ => coordKernel_nonneg h _ _

omit [DecidableEq ι] in
lemma corrTrans_comm (ρ : ℝ) (x y : Ω ι) : corrTrans ρ x y = corrTrans ρ y x :=
  Finset.prod_congr rfl fun _ _ => coordKernel_comm ρ _ _

/-- Writing a character as a product over *all* coordinates, so that it can be absorbed into the
kernel's product. -/
lemma chi_eq_prod_ite (T : Finset ι) (y : Ω ι) :
    χ T y = ∏ i : ι, (if i ∈ T then sgn (y i) else 1) := by
  classical
  rw [Finset.prod_ite_mem, Finset.univ_inter, χ]

/-- `T_ρ χ_T = ρ^{|T|} χ_T` — the characters are the eigenvectors of the correlated-pair
kernel.  Proved by factoring the sum over the cube into a product over coordinates. -/
theorem sum_corrTrans_mul_chi (ρ : ℝ) (T : Finset ι) (x : Ω ι) :
    ∑ y : Ω ι, corrTrans ρ x y * χ T y = ρ ^ T.card * χ T x := by
  classical
  have hsummand : ∀ y : Ω ι, corrTrans ρ x y * χ T y
      = ∏ i : ι, (coordKernel ρ (x i) (y i) * (if i ∈ T then sgn (y i) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, corrTrans, chi_eq_prod_ite]
  rw [Finset.sum_congr rfl fun y _ => hsummand y]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    coordKernel ρ (x i) b * (if i ∈ T then sgn b else 1))]
  rw [Finset.prod_congr rfl fun i _ => sum_coordKernel_ite ρ T i (x i)]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const, χ]

/-- Each row of the transition kernel is a probability distribution. -/
lemma sum_corrTrans (ρ : ℝ) (x : Ω ι) : ∑ y : Ω ι, corrTrans ρ x y = 1 := by
  have h := sum_corrTrans_mul_chi ρ (∅ : Finset ι) x
  simpa using h

/-! ## The pair distribution -/

/-- The `ρ`-correlated pair distribution: pick `x` uniformly, then `y` from `x`. -/
def corrKernel (ρ : ℝ) (x y : Ω ι) : ℝ :=
  (1 / (Fintype.card (Ω ι) : ℝ)) * corrTrans ρ x y

lemma corrKernel_nonneg {ρ : ℝ} (h : |ρ| ≤ 1) (x y : Ω ι) : 0 ≤ corrKernel ρ x y := by
  refine mul_nonneg ?_ (corrTrans_nonneg h x y)
  positivity

lemma corrKernel_comm (ρ : ℝ) (x y : Ω ι) : corrKernel ρ x y = corrKernel ρ y x := by
  unfold corrKernel; rw [corrTrans_comm]

lemma sum_sum_corrKernel (ρ : ℝ) : ∑ x : Ω ι, ∑ y : Ω ι, corrKernel ρ x y = 1 := by
  have hcard : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
  have h : ∀ x : Ω ι, ∑ y : Ω ι, corrKernel ρ x y = 1 / (Fintype.card (Ω ι) : ℝ) := by
    intro x
    unfold corrKernel
    rw [← Finset.mul_sum, sum_corrTrans, mul_one]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-! ## Pairing the kernel against functions -/

/-- The operator form of the kernel, `(T_ρ g)(x) = ∑_y T_ρ(x,y) g(y)`. -/
def Trho (ρ : ℝ) (g : Ω ι → ℝ) : Ω ι → ℝ := fun x => ∑ y : Ω ι, corrTrans ρ x y * g y

/-- `T_ρ` in the Fourier basis. -/
lemma Trho_apply (ρ : ℝ) (g : Ω ι → ℝ) (x : Ω ι) :
    Trho ρ g x = ∑ T : Finset ι, ρ ^ T.card * fhat g T * χ T x := by
  classical
  have hg := fourier_expand g
  calc Trho ρ g x
      = ∑ y : Ω ι, corrTrans ρ x y * ∑ T : Finset ι, fhat g T * χ T y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show g y = ∑ T : Finset ι, fhat g T * χ T y from congrFun hg y]
    _ = ∑ y : Ω ι, ∑ T : Finset ι, fhat g T * (corrTrans ρ x y * χ T y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ T : Finset ι, ∑ y : Ω ι, fhat g T * (corrTrans ρ x y * χ T y) := Finset.sum_comm
    _ = ∑ T : Finset ι, fhat g T * ∑ y : Ω ι, corrTrans ρ x y * χ T y :=
        Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ T : Finset ι, ρ ^ T.card * fhat g T * χ T x := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [sum_corrTrans_mul_chi]
        ring

/-- Pairing `T_ρ` against a second function gives the `ρ`-weighted Fourier pairing. -/
lemma ip_Trho (ρ : ℝ) (f g : Ω ι → ℝ) :
    ip f (Trho ρ g) = ∑ T : Finset ι, ρ ^ T.card * fhat f T * fhat g T := by
  classical
  calc ip f (Trho ρ g)
      = avg (fun x => ∑ T : Finset ι, (ρ ^ T.card * fhat g T) * (f x * χ T x)) := by
        refine congrArg avg (funext fun x => ?_)
        show f x * Trho ρ g x = _
        rw [Trho_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T _ => by ring
    _ = ∑ T : Finset ι, avg (fun x => (ρ ^ T.card * fhat g T) * (f x * χ T x)) :=
        avg_sum Finset.univ _
    _ = ∑ T : Finset ι, ρ ^ T.card * fhat f T * fhat g T := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [avg_const_mul]
        show ρ ^ T.card * fhat g T * ip f (χ T) = _
        rw [← fhat]
        ring

/-- The double sum against the pair kernel is the inner product with `T_ρ`. -/
lemma sum_sum_corrKernel_mul (ρ : ℝ) (f g : Ω ι → ℝ) :
    ∑ x : Ω ι, ∑ y : Ω ι, corrKernel ρ x y * f x * g y
      = ∑ T : Finset ι, ρ ^ T.card * fhat f T * fhat g T := by
  rw [← ip_Trho]
  show _ = avg (fun x => f x * Trho ρ g x)
  rw [avg]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Trho, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold corrKernel
  ring

/-! ## The kernel of `A_ε` -/

/-- The kernel of `-A_ε`: the mixture `p·T_1 + (1-p)·T_{-1/2}` of two correlated-pair
distributions, with `p = koP ε`. -/
def koKernel (eps : ℝ) (x y : Ω ι) : ℝ :=
  koP eps * corrKernel 1 x y + (1 - koP eps) * corrKernel (-(1 / 2)) x y

lemma koP_nonneg {eps : ℝ} (h : eps ≤ 1 / 2) : 0 ≤ koP eps := by
  unfold koP; linarith

lemma koP_le_one {eps : ℝ} (h : 0 ≤ eps) : koP eps ≤ 1 := by
  unfold koP; linarith

/-- `-A_ε` has non-negative entries.  This is where `ρ = -1/2` being negative is shown
harmless: the coordinate weights `(1 ± ρ)/2` are `1/4` and `3/4`. -/
lemma koKernel_nonneg {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1 / 2) (x y : Ω ι) :
    0 ≤ koKernel eps x y := by
  have hp0 := koP_nonneg h1
  have hp1 := koP_le_one h0
  refine add_nonneg (mul_nonneg hp0 (corrKernel_nonneg ?_ x y))
    (mul_nonneg (by linarith) (corrKernel_nonneg ?_ x y))
  · rw [abs_one]
  · rw [abs_of_nonpos (by norm_num : (-(1 / 2) : ℝ) ≤ 0)]; norm_num

lemma koKernel_comm (eps : ℝ) (x y : Ω ι) : koKernel eps x y = koKernel eps y x := by
  unfold koKernel; rw [corrKernel_comm 1, corrKernel_comm (-(1 / 2))]

/-- `-A_ε` has total mass `1`. -/
lemma sum_sum_koKernel (eps : ℝ) : ∑ x : Ω ι, ∑ y : Ω ι, koKernel eps x y = 1 := by
  have h : ∀ x : Ω ι, ∑ y : Ω ι, koKernel eps x y
      = koP eps * (∑ y : Ω ι, corrKernel 1 x y)
        + (1 - koP eps) * ∑ y : Ω ι, corrKernel (-(1 / 2) : ℝ) x y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_sum_corrKernel, sum_sum_corrKernel]
  ring

/-- The kernel computes `-⟨f, A_ε g⟩`: the double sum `∑_{x,y} K_ε(x,y) f(x) g(y)` against the pair
distribution equals `-koForm ε f g`. -/
theorem sum_sum_koKernel_mul (eps : ℝ) (f g : Ω ι → ℝ) :
    ∑ x : Ω ι, ∑ y : Ω ι, koKernel eps x y * f x * g y = -koForm eps f g := by
  have h : ∀ x : Ω ι, ∑ y : Ω ι, koKernel eps x y * f x * g y
      = koP eps * (∑ y : Ω ι, corrKernel 1 x y * f x * g y)
        + (1 - koP eps) * ∑ y : Ω ι, corrKernel (-(1 / 2) : ℝ) x y * f x * g y := by
    intro x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold koKernel
    ring
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_sum_corrKernel_mul, sum_sum_corrKernel_mul, koForm,
    ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold koCoeff
  ring

end

end UniqueGames.KhotODonnell
