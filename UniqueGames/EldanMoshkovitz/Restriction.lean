import UniqueGames.EldanMoshkovitz.LowDegreeSpan
import Gaussian.Linear.Multivariate
import Invariance.Mossel.Borell.Orthogonal.GaussianInvariance
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Restriction of a Gaussian function to a subspace, and the low-degree projection

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§1.5 and §6 compare, for a function `f : ℝⁿ → ℝ` and a subspace `V ⊆ ℝⁿ`,

* `(f|_V)^{≤ d}` — the degree-`≤ d` Hermite part of the *restriction*, computed in `L²(γ_V)`, and
* `(f^{≤ d})|_V` — the *restriction of* the degree-`≤ d` Hermite part, computed in `L²(γⁿ)`.

## The two are not equal

Low-degree projection does not commute with restriction, already at `d = 0`.  Take `n = 2`,
`m = 1`, `V = span e₀`, and `f = H_{(0,2)}`, the normalized degree-2 Hermite polynomial in the
*second* variable, `f x = (x₁² - 1)/√2`.  Then `f̂(0) = ⟨H_0, H_{(0,2)}⟩ = 0` by orthonormality, so
`f^{≤0} = 0` and `(f^{≤0})|_V = 0`.  But `f|_V (y) = (0² - 1)/√2 = -1/√2` is a nonzero constant, so
`(f|_V)^{≤0} = -1/√2 ≠ 0`.  The defect is `1/√2` while `‖f‖₂ = 1`: it is `Θ(1)`, not small, for a
*fixed* subspace.  Theorem 1.8 is a statement about a *random* hyperplane and `0`-homogeneous `f`.

## The exact defect identity

Restriction maps polynomials of degree `≤ d` to polynomials of degree `≤ d`
(`totalDegree_restrictPoly`).  Consequently, writing `f = f^{≤d} + f^{>d}`,

`(f|_V)^{≤ d} - (f^{≤ d})|_V  =  ((f^{>d})|_V)^{≤ d}`,

exactly, with no error term: `lowDegreeProjL2_restrict_sub_lowDegreeTrunc`.  The analytic content
of Eldan–Moshkovitz Theorem 1.8 is then the assertion that, for `V` a *random* hyperplane and `f`
`0`-homogeneous, the right-hand side has `L²` norm `O_{d,ε}(‖f‖₂ / n)`; see
`concentration_degree_d`.

## Set-up

A subspace `V ⊆ ℝⁿ` of dimension `m` is presented by a matrix `A : Matrix (Fin m) (Fin n) ℝ`
whose *rows are orthonormal*, `A * Aᵀ = 1` (`IsCoIsometry`).  Then

* `embed A : ℝᵐ → ℝⁿ`, `y ↦ Aᵀ *ᵥ y`, is a linear isometry onto `V = row space of A`;
* `restrictFun A f := f ∘ embed A : ℝᵐ → ℝ` is `f|_V` read in the orthonormal coordinates `A`;
* `A *ᵥ · : ℝⁿ → ℝᵐ` is the orthogonal projection onto `V` in those coordinates, and it pushes
  `γⁿ` forward to `γᵐ` (`gaussianPi_map_mulVec`).  This is the rectangular pushforward of
  `Gaussian.Linear.Multivariate` specialised to a co-isometry.

## Integrability side conditions

Restriction to a subspace is not an operator on `L²`: `V` is `γⁿ`-null, so `f|_V` is not
determined by the class of `f`, and `‖f|_V‖_{L²(γᵐ)}` is not controlled by `‖f‖_{L²(γⁿ)}`.
Every statement below therefore takes functions (not `L²` classes) and assumes
`MemLp (restrictFun A f) 2 (gaussianPi m)`.  For polynomials this holds automatically
(`memLp_mvEval` applied to `restrictPoly A q`).
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

variable {m n : ℕ}

/-! ## Subspaces presented by co-isometries -/

/-- `A` has orthonormal rows.  Equivalently `embed A` is a linear isometry of `ℝᵐ` onto the
row space of `A`, and `A *ᵥ ·` is the orthogonal projection onto that subspace, written in the
orthonormal coordinates given by the rows. -/
def IsCoIsometry (A : Matrix (Fin m) (Fin n) ℝ) : Prop := A * A.transpose = 1

/-- The isometric embedding `ℝᵐ → ℝⁿ` onto the row space of `A`. -/
def embed (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Fin n → ℝ := A.transpose *ᵥ y

lemma embed_apply (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (j : Fin n) :
    embed A y j = ∑ i, A i j * y i := by
  simp [embed, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- `A *ᵥ ·` is a left inverse of `embed A` when the rows of `A` are orthonormal. -/
lemma mulVec_embed {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A) (y : Fin m → ℝ) :
    A *ᵥ embed A y = y := by
  have h : A *ᵥ (A.transpose *ᵥ y) = (A * A.transpose) *ᵥ y := Matrix.mulVec_mulVec _ _ _
  rw [embed, h, hA, Matrix.one_mulVec]

/-- `embed A` preserves inner products: the row space of `A` inherits the Euclidean structure. -/
lemma dotProduct_embed {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A) (y z : Fin m → ℝ) :
    embed A y ⬝ᵥ embed A z = y ⬝ᵥ z := by
  calc embed A y ⬝ᵥ embed A z
      = (embed A y ᵥ* A.transpose) ⬝ᵥ z := by
        rw [show embed A z = A.transpose *ᵥ z from rfl, Matrix.dotProduct_mulVec]
    _ = (A *ᵥ embed A y) ⬝ᵥ z := by rw [Matrix.vecMul_transpose]
    _ = y ⬝ᵥ z := by rw [mulVec_embed hA]

/-- The **restriction** of `f : ℝⁿ → ℝ` to the row space of `A`, read in the orthonormal
coordinates supplied by the rows of `A`. -/
def restrictFun (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) : (Fin m → ℝ) → ℝ :=
  fun y => f (embed A y)

@[simp]
lemma restrictFun_apply (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) (y : Fin m → ℝ) :
    restrictFun A f y = f (embed A y) := rfl

lemma restrictFun_add (A : Matrix (Fin m) (Fin n) ℝ) (f g : (Fin n → ℝ) → ℝ) :
    restrictFun A (f + g) = restrictFun A f + restrictFun A g := rfl

lemma restrictFun_sub (A : Matrix (Fin m) (Fin n) ℝ) (f g : (Fin n → ℝ) → ℝ) :
    restrictFun A (f - g) = restrictFun A f - restrictFun A g := rfl

lemma restrictFun_smul (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    restrictFun A (c • f) = c • restrictFun A f := rfl

/-! ## The Gaussian pushforward: `γⁿ` restricted to a subspace is `γᵐ`

The orthogonal projection onto an `m`-dimensional subspace, written in orthonormal coordinates,
is the rectangular linear map `A *ᵥ ·` with `A Aᵀ = 1`; the rectangular pushforward formula of
`Gaussian.Linear.Multivariate` then gives covariance `A · 1 · Aᵀ = 1`. -/

lemma toEuclideanCLMRect_toLp (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix.toEuclideanCLMRect A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := rfl

/-- Orthogonal projection `x ↦ A *ᵥ x` along a co-isometry `A` maps `gaussianPi n` to
`gaussianPi m` (measure preserving).  This is the rectangular pushforward of mathlib's
`stdGaussian`, transported to the coordinate Gaussian `gaussianPi`. -/
theorem measurePreserving_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A) :
    MeasurePreserving (fun x : Fin n → ℝ => A *ᵥ x) (gaussianPi n) (gaussianPi m) := by
  classical
  have hp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (gaussianPi n) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    Invariance.Mossel.measurePreserving_toLp_gaussianPi n
  have hp3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm
      (stdGaussian (EuclideanSpace ℝ (Fin m))) (gaussianPi m) :=
    MeasurePreserving.symm _ (Invariance.Mossel.measurePreserving_toLp_gaussianPi m)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (Matrix.toEuclideanCLMRect A)
      = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
    have h := ProbabilityTheory.multivariateGaussian_map_toEuclideanCLMRect
      (ι := Fin n) (κ := Fin m) 0 1 Matrix.PosSemidef.one A
    rw [ProbabilityTheory.multivariateGaussian_zero_one] at h
    have hcov : A * (1 : Matrix (Fin n) (Fin n) ℝ) * A.transpose
        = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [Matrix.mul_one]; exact hA
    rw [hcov] at h
    rw [h]
    have : (Matrix.toEuclideanCLMRect A) (0 : EuclideanSpace ℝ (Fin n)) = 0 := map_zero _
    rw [this, ProbabilityTheory.multivariateGaussian_zero_one]
  have hp2 : MeasurePreserving (Matrix.toEuclideanCLMRect A)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    ⟨(Matrix.toEuclideanCLMRect A).continuous.measurable, hmap⟩
  have hcomp := (hp3.comp hp2).comp hp1
  have hfun : (fun x : Fin n → ℝ => A *ᵥ x)
      = (⇑(MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm ∘ ⇑(Matrix.toEuclideanCLMRect A)) ∘
        ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by
    funext x
    rfl
  rw [hfun]
  exact hcomp

/-- The pushforward of the standard Gaussian on `ℝⁿ` under orthogonal projection onto an
`m`-dimensional subspace (in orthonormal coordinates) is the standard Gaussian on `ℝᵐ`. -/
theorem gaussianPi_map_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A) :
    (gaussianPi n).map (fun x : Fin n → ℝ => A *ᵥ x) = gaussianPi m :=
  (measurePreserving_mulVec hA).map_eq

/-- For a co-isometry `A`, a function `g` of the projected coordinates satisfies
`∫ g (A x) dγⁿ(x) = ∫ g dγᵐ`. -/
theorem integral_comp_mulVec {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCoIsometry A)
    (g : (Fin m → ℝ) → ℝ) (hg : AEStronglyMeasurable g (gaussianPi m)) :
    ∫ x : Fin n → ℝ, g (A *ᵥ x) ∂(gaussianPi n) = ∫ y, g y ∂(gaussianPi m) := by
  have hmp := measurePreserving_mulVec hA
  rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm

/-! ## Polynomials as elements of `L²(γⁿ)`

Every `MvPolynomial (Fin n) ℝ` gives a function on `ℝⁿ`, which is square-integrable for
the Gaussian and whose class lies in `lowDegreeSpan n d` as soon as its total degree is `≤ d`. -/

/-- A finite linear combination of `L²` functions is again in `L²`. -/
lemma memLp_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, MemLp (g i) 2 (gaussianPi n)) :
    MemLp (fun x => ∑ i ∈ s, c i * g i x) 2 (gaussianPi n) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | insert a s ha ih =>
      have h1 : MemLp (fun x => c a * g a x) 2 (gaussianPi n) := (hg a).const_mul (c a)
      have h2 := h1.add ih
      have hfun : (fun x => ∑ i ∈ insert a s, c i * g i x)
          = (fun x => c a * g a x) + (fun x => ∑ i ∈ s, c i * g i x) := by
        funext x
        simp [Finset.sum_insert ha]
      rw [hfun]
      exact h2

/-- The pointwise description of a finite linear combination taken in `L²`. -/
lemma coeFn_sum_smul_toLp_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, MemLp (g i) 2 (gaussianPi n)) :
    ⇑(∑ i ∈ s, c i • (hg i).toLp (g i)) =ᵐ[gaussianPi n] fun x => ∑ i ∈ s, c i * g i x := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 (gaussianPi n)] with x hx
      simp at hx ⊢
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (hg a).toLp (g a)) (∑ i ∈ s, c i • (hg i).toLp (g i)),
        Lp.coeFn_smul (c a) ((hg a).toLp (g a)), (hg a).coeFn_toLp, ih] with x h1 h2 h3 h4
      rw [Finset.sum_insert ha, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      rw [h2, h3, h4]

/-- Taking the `L²` class of a finite linear combination. -/
lemma toLp_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → (Fin n → ℝ) → ℝ)
    (hg : ∀ i, MemLp (g i) 2 (gaussianPi n))
    (h : MemLp (fun x => ∑ i ∈ s, c i * g i x) 2 (gaussianPi n)) :
    h.toLp (fun x => ∑ i ∈ s, c i * g i x) = ∑ i ∈ s, c i • (hg i).toLp (g i) := by
  classical
  refine Lp.ext ?_
  filter_upwards [h.coeFn_toLp, coeFn_sum_smul_toLp_ae (n := n) s c g hg] with x hx hsum
  rw [hx, hsum]

/-- Evaluation of an `MvPolynomial` as a function `ℝⁿ → ℝ`. -/
def mvEval (p : MvPolynomial (Fin n) ℝ) : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x p

lemma mvEval_eq_sum (p : MvPolynomial (Fin n) ℝ) :
    mvEval p = fun x => ∑ s ∈ p.support,
      (p).coeff (s) * monomialMulti (n := n) (fun i => s i) x := by
  funext x
  simp [mvEval, MvPolynomial.eval_eq', monomialMulti]

lemma memLp_mvEval (p : MvPolynomial (Fin n) ℝ) : MemLp (mvEval p) 2 (gaussianPi n) := by
  rw [mvEval_eq_sum]
  exact memLp_sum_smul _ _ _ (fun s => monomialMulti_memLp_two_gaussianPi (n := n) _)

/-- The `L²(γⁿ)` class of a polynomial. -/
def mvL2 (p : MvPolynomial (Fin n) ℝ) : (Fin n → ℝ) →₂[gaussianPi n] ℝ :=
  (memLp_mvEval p).toLp (mvEval p)

lemma mvL2_eq_sum (p : MvPolynomial (Fin n) ℝ) :
    mvL2 p = ∑ s ∈ p.support,
      (p).coeff (s) • monomialL2 (n := n) (fun i => s i) := by
  classical
  have h : mvL2 p = (memLp_mvEval p).toLp (mvEval p) := rfl
  rw [h]
  have hfun := mvEval_eq_sum (n := n) p
  have := toLp_sum_smul (n := n) p.support (fun s => (p).coeff (s))
    (fun s => monomialMulti (n := n) (fun i => s i))
    (fun s => monomialMulti_memLp_two_gaussianPi (n := n) _)
    (by rw [← hfun]; exact memLp_mvEval p)
  simpa [monomialL2, hfun] using this

/-- Polynomials of degree `≤ d` lie in the degree-`≤ d` Hermite span. -/
theorem mvL2_mem_lowDegreeSpan {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) : mvL2 p ∈ lowDegreeSpan n d := by
  classical
  rw [mvL2_eq_sum]
  refine Submodule.sum_mem _ (fun s hs => ?_)
  refine Submodule.smul_mem _ _ ?_
  refine monomialL2_mem_lowDegreeSpan (n := n) d _ ?_
  have hdeg : (s.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  have hmd : Gaussian.multiDegree (n := n) (fun i => s i) = s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype]
    · rfl
    · intro i; rfl
  rw [hmd]
  exact hdeg.trans hp

/-! ## Restriction at the level of polynomials

`restrictPoly A p` is the polynomial expressing `p ∘ embed A`.  It is obtained by the linear
substitution `X j ↦ ∑ i, A i j · X i`, and it does not raise the total degree. -/

/-- The linear form `∑ i, A i j · X i`, i.e. the `j`-th coordinate of `embed A`. -/
def coordForm (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : MvPolynomial (Fin m) ℝ :=
  ∑ i : Fin m, MvPolynomial.C (A i j) * MvPolynomial.X i

lemma eval_coordForm (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (y : Fin m → ℝ) :
    MvPolynomial.eval y (coordForm A j) = embed A y j := by
  rw [embed_apply, coordForm]
  simp

lemma totalDegree_coordForm (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    (coordForm A j).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun i _ => ?_)
  calc (MvPolynomial.C (A i j) * MvPolynomial.X i).totalDegree
      ≤ (MvPolynomial.C (A i j)).totalDegree + (MvPolynomial.X (R := ℝ) i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by simp

/-- Composition with `embed A` at the level of polynomials. -/
def restrictPoly (A : Matrix (Fin m) (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (coordForm A) p

/-! ### The ordinary homogeneous grading commutes with restriction -/

/-- Restriction commutes with taking homogeneous components: each coordinate substitution used
by `restrictPoly` is homogeneous of degree one. -/
lemma homogeneousComponent_restrictPoly (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.homogeneousComponent k (restrictPoly A p) =
      restrictPoly A (MvPolynomial.homogeneousComponent k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
      change MvPolynomial.homogeneousComponent k
          (MvPolynomial.aeval (coordForm A) (MvPolynomial.monomial u a)) =
        MvPolynomial.aeval (coordForm A)
          (MvPolynomial.homogeneousComponent k (MvPolynomial.monomial u a))
      have hcoord : ∀ i : Fin n, (coordForm A i).IsHomogeneous 1 := by
        intro i
        rw [coordForm]
        apply MvPolynomial.IsHomogeneous.sum
        intro j hj
        exact MvPolynomial.isHomogeneous_C_mul_X _ _
      have hleft :
          (MvPolynomial.aeval (coordForm A) (MvPolynomial.monomial u a)).IsHomogeneous u.degree := by
        simpa using MvPolynomial.IsHomogeneous.aeval
          (MvPolynomial.isHomogeneous_monomial a rfl) (coordForm A) hcoord
      rw [MvPolynomial.homogeneousComponent_of_mem hleft]
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.isHomogeneous_monomial a rfl)]
      split_ifs <;> simp
  | add p q hp hq =>
      change MvPolynomial.homogeneousComponent k
          (MvPolynomial.aeval (coordForm A) (p + q)) =
        MvPolynomial.aeval (coordForm A)
          (MvPolynomial.homogeneousComponent k (p + q))
      have hp' : MvPolynomial.homogeneousComponent k
            (MvPolynomial.aeval (coordForm A) p) =
          MvPolynomial.aeval (coordForm A)
            (MvPolynomial.homogeneousComponent k p) := by
        simpa [restrictPoly] using hp
      have hq' : MvPolynomial.homogeneousComponent k
            (MvPolynomial.aeval (coordForm A) q) =
          MvPolynomial.aeval (coordForm A)
            (MvPolynomial.homogeneousComponent k q) := by
        simpa [restrictPoly] using hq
      calc
        MvPolynomial.homogeneousComponent k
              (MvPolynomial.aeval (coordForm A) (p + q)) =
            MvPolynomial.homogeneousComponent k
              (MvPolynomial.aeval (coordForm A) p) +
              MvPolynomial.homogeneousComponent k
                (MvPolynomial.aeval (coordForm A) q) := by
          simp only [map_add]
        _ = MvPolynomial.aeval (coordForm A)
              (MvPolynomial.homogeneousComponent k p) +
              MvPolynomial.aeval (coordForm A)
                (MvPolynomial.homogeneousComponent k q) := by
          rw [hp', hq']
        _ = MvPolynomial.aeval (coordForm A)
              (MvPolynomial.homogeneousComponent k (p + q)) := by
          symm
          simp only [map_add]

lemma mvEval_restrictPoly (A : Matrix (Fin m) (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    mvEval (restrictPoly A p) = restrictFun A (mvEval p) := by
  funext y
  show MvPolynomial.eval y (MvPolynomial.aeval (coordForm A) p)
    = MvPolynomial.eval (embed A y) p
  have h := MvPolynomial.comp_aeval (R := ℝ) (coordForm A)
    (MvPolynomial.aeval y : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℝ)
  have h2 := congrArg (fun φ => φ p) h
  have h3 : MvPolynomial.eval y (MvPolynomial.aeval (coordForm A) p)
      = MvPolynomial.eval (fun j => MvPolynomial.eval y (coordForm A j)) p := by
    simpa [MvPolynomial.aeval_eq_eval] using h2
  rw [h3]
  have hcoord : (fun j => MvPolynomial.eval y (coordForm A j)) = embed A y := by
    funext j
    exact eval_coordForm A j y
  rw [hcoord]

/-- Restriction to a subspace does not raise the total degree of a polynomial. -/
theorem totalDegree_restrictPoly (A : Matrix (Fin m) (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    (restrictPoly A p).totalDegree ≤ p.totalDegree := by
  classical
  rw [restrictPoly]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le (fun s hs => ?_)
  rw [MvPolynomial.aeval_monomial]
  have hprod : (s.prod fun i k => (coordForm A i) ^ k).totalDegree
      ≤ s.sum fun _ e => e := by
    refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    calc ((coordForm A i) ^ (s i)).totalDegree ≤ s i * (coordForm A i).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ (totalDegree_coordForm A i)
      _ = s i := by ring
  have hC : ((algebraMap ℝ (MvPolynomial (Fin m) ℝ)) ((p).coeff (s))).totalDegree = 0 := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.totalDegree_C _
  calc ((algebraMap ℝ (MvPolynomial (Fin m) ℝ)) ((p).coeff (s)) *
          (s.prod fun i k => (coordForm A i) ^ k)).totalDegree
      ≤ ((algebraMap ℝ (MvPolynomial (Fin m) ℝ)) ((p).coeff (s))).totalDegree
        + (s.prod fun i k => (coordForm A i) ^ k).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (s.sum fun _ e => e) := by rw [hC]; exact Nat.add_le_add_left hprod 0
    _ = s.sum fun _ e => e := by ring
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

/-- The restriction of a polynomial of degree `≤ d` still has class in `lowDegreeSpan m d`. -/
theorem mvL2_restrictPoly_mem_lowDegreeSpan (A : Matrix (Fin m) (Fin n) ℝ)
    {d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ d) :
    mvL2 (restrictPoly A p) ∈ lowDegreeSpan m d :=
  mvL2_mem_lowDegreeSpan ((totalDegree_restrictPoly A p).trans hp)

/-! ## The exact defect identity -/

/-- **The exact commutation defect.**  For any polynomial `q` of degree `≤ d` on `ℝⁿ` (in
particular for `q` representing `f^{≤ d}`),

`(f|_V)^{≤ d} − (q)|_V = ((f − q)|_V)^{≤ d}`

with no error term.  The whole content is `totalDegree_restrictPoly`: the restriction of a
degree-`≤ d` polynomial is again of degree `≤ d`, hence is fixed by `lowDegreeProjL2 d`. -/
theorem lowDegreeProjL2_restrict_sub {A : Matrix (Fin m) (Fin n) ℝ} (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m))
    {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ d) :
    lowDegreeProjL2 d (hres.toLp (restrictFun A f)) - mvL2 (restrictPoly A q)
      = lowDegreeProjL2 d (hres.toLp (restrictFun A f) - mvL2 (restrictPoly A q)) := by
  rw [map_sub, lowDegreeProjL2_eq_self_of_mem (mvL2_restrictPoly_mem_lowDegreeSpan A hq)]

/-! ## `f^{≤ d}` is a polynomial of degree `≤ d`

To feed `lowDegreeProjL2_restrict_sub` with `q` representing `f^{≤ d}` we must exhibit `f^{≤ d}`
as a polynomial.  It is `∑_{|α| ≤ d} f̂(α) H_α`, and the multivariate Hermite polynomials
are polynomials of the expected degree. -/

/-- `MvPolynomial.eval` commutes with substituting a variable into a univariate polynomial. -/
lemma eval_polyAeval_X (i : Fin n) (P : Polynomial ℤ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) P)
      = Polynomial.aeval (x i) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  rw [Polynomial.hom_eval₂ P (algebraMap ℤ (MvPolynomial (Fin n) ℝ))
    (MvPolynomial.eval x) (MvPolynomial.X i)]
  congr 1
  · exact Subsingleton.elim _ _
  · simp

lemma totalDegree_polyAeval_X (i : Fin n) (P : Polynomial ℤ) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) P).totalDegree
      ≤ P.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le (fun k hk => ?_)
  calc (P.coeff k • (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k).totalDegree
      ≤ ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k).totalDegree :=
        MvPolynomial.totalDegree_smul_le _ _
    _ ≤ k * (MvPolynomial.X (R := ℝ) i).totalDegree := MvPolynomial.totalDegree_pow _ _
    _ = k := by simp
    _ ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)

/-- The multivariate Hermite polynomial `H_α = ∏_i He_{α_i}(X_i)`, as an `MvPolynomial`. -/
def hermiteMv (α : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n,
    Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) (Polynomial.hermite (α i))

lemma mvEval_hermiteMv (α : Fin n → ℕ) : mvEval (hermiteMv α) = Gaussian.hermiteMulti (n := n) α := by
  funext x
  show MvPolynomial.eval x (hermiteMv α)
    = ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))
  rw [hermiteMv, map_prod]
  exact Finset.prod_congr rfl (fun i _ => eval_polyAeval_X i _ x)

lemma totalDegree_hermiteMv (α : Fin n → ℕ) :
    (hermiteMv α).totalDegree ≤ Gaussian.multiDegree (n := n) α := by
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  simpa using totalDegree_polyAeval_X (n := n) i (Polynomial.hermite (α i))

/-- The `L²`-normalized Hermite polynomial as an `MvPolynomial`. -/
def hermiteNormalizedMv (α : Fin n → ℕ) : MvPolynomial (Fin n) ℝ :=
  (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ • hermiteMv α

lemma mvEval_hermiteNormalizedMv (α : Fin n → ℕ) :
    mvEval (hermiteNormalizedMv α) = Gaussian.hermiteNormalizedMulti (n := n) α := by
  funext x
  show MvPolynomial.eval x ((∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ • hermiteMv α)
    = Gaussian.hermiteMulti (n := n) α x / ∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)
  rw [MvPolynomial.smul_eval, div_eq_inv_mul]
  congr 1
  exact congrFun (mvEval_hermiteMv (n := n) α) x

lemma totalDegree_hermiteNormalizedMv (α : Fin n → ℕ) :
    (hermiteNormalizedMv α).totalDegree ≤ Gaussian.multiDegree (n := n) α :=
  le_trans (MvPolynomial.totalDegree_smul_le _ _) (totalDegree_hermiteMv (n := n) α)

/-- The top homogeneous component of a multivariate Hermite polynomial `H_α` is the monomial
`x^α` with coefficient one: each univariate Hermite polynomial is monic. -/
lemma homogeneousComponent_hermiteMv (α : Fin n → ℕ) :
    MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α) (hermiteMv α) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  let dep : ((i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → Fin n → ℕ :=
    fun β i => β i (Finset.mem_univ i)
  let depF : ((i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → Fin n →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm (dep β)
  have hdep_degree
      (β : (i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ) :
      (depF β).degree = Gaussian.multiDegree (n := n) (dep β) := by
    rw [Finsupp.degree_eq_sum]
    rfl
  have hpoly :
      ∃ c : ((i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ) → ℝ,
        hermiteMv (n := n) α =
          ∑ β ∈ ((Finset.univ : Finset (Fin n)).pi
            (fun i : Fin n => Finset.range (α i + 1))),
            MvPolynomial.monomial (depF β) (c β) ∧
          c (fun i _ => α i) = 1 := by
    obtain ⟨c, hc, hcTop, hsum⟩ := hermiteMulti_eq_sum_monomialMulti (n := n) α
    refine ⟨c, ?_, hcTop⟩
    apply MvPolynomial.funext
    intro x
    change mvEval (hermiteMv α) x = _
    rw [congrFun (mvEval_hermiteMv (n := n) α) x]
    rw [hsum, map_sum]
    simp_rw [MvPolynomial.eval_monomial, depF,
      finsupp_prod_pow_eq_monomialMulti]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    simp [dep]
  obtain ⟨c, hpoly_eq, hcTop⟩ := hpoly
  rw [hpoly_eq]
  simp only [map_sum]
  have htopmem :
      (fun i : Fin n => fun _ : i ∈ (Finset.univ : Finset (Fin n)) => α i) ∈
        (Finset.univ : Finset (Fin n)).pi
          (fun i : Fin n => Finset.range (α i + 1)) := by
    simp
  have hsame_degree
      (β : (i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ)
      (hβ : β ∈ ((Finset.univ : Finset (Fin n)).pi
        (fun i : Fin n => Finset.range (α i + 1))))
      (hdeg : Gaussian.multiDegree (n := n) (dep β) = Gaussian.multiDegree (n := n) α) :
      dep β = α := by
    funext i
    have hle : dep β i ≤ α i := by
      exact Nat.lt_succ_iff.1
        (Finset.mem_range.1 ((Finset.mem_pi.1 hβ) i (Finset.mem_univ i)))
    by_contra hne
    have hlt : dep β i < α i := Nat.lt_of_le_of_ne hle hne
    have hsumlt : Gaussian.multiDegree (n := n) (dep β) < Gaussian.multiDegree (n := n) α := by
      unfold Gaussian.multiDegree at hdeg ⊢
      exact Finset.sum_lt_sum (fun j _ => Nat.le_of_lt_succ
        (Finset.mem_range.1 ((Finset.mem_pi.1 hβ) j (Finset.mem_univ j))))
        ⟨i, Finset.mem_univ i, hlt⟩
    exact (Nat.ne_of_lt hsumlt) hdeg
  let βtop : (i : Fin n) → i ∈ (Finset.univ : Finset (Fin n)) → ℕ :=
    fun i _ => α i
  have hsum_single :
      (∑ β ∈ ((Finset.univ : Finset (Fin n)).pi
        (fun i : Fin n => Finset.range (α i + 1))),
        (MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α))
          (MvPolynomial.monomial (depF β) (c β))) =
        (MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α))
          (MvPolynomial.monomial (depF βtop) (c βtop)) := by
    apply Finset.sum_eq_single βtop
    · intro β hβ hneq
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.isHomogeneous_monomial (c β) (hdep_degree β))]
      split_ifs with hdeg
      · exfalso
        apply hneq
        have hβeq : dep β = α := hsame_degree β hβ hdeg.symm
        funext i hi
        calc
          β i hi = β i (Finset.mem_univ i) := by congr 1
          _ = dep β i := rfl
          _ = α i := congrArg (fun q => q i) hβeq
      · rfl
    · intro hnot
      exact False.elim (hnot htopmem)
  calc
    (∑ β ∈ ((Finset.univ : Finset (Fin n)).pi
      (fun i : Fin n => Finset.range (α i + 1))),
      (MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α))
        (MvPolynomial.monomial (depF β) (c β))) =
        (MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α))
          (MvPolynomial.monomial (depF βtop) (c βtop)) := hsum_single
    _ = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
      dsimp [βtop]
      have hdepF_top :
          depF (fun i : Fin n => fun _ : i ∈ (Finset.univ : Finset (Fin n)) => α i) =
            Finsupp.equivFunOnFinite.symm α := by
        apply Finsupp.ext
        intro i
        simp [depF, dep]
      rw [hcTop, hdepF_top]
      have hdegree :
          (Finsupp.equivFunOnFinite.symm α).degree = Gaussian.multiDegree (n := n) α := by
        rw [Finsupp.degree_eq_sum]
        rfl
      rw [MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.isHomogeneous_monomial 1 hdegree)]
      simp

lemma homogeneousComponent_hermiteNormalizedMv (α : Fin n → ℕ) :
    MvPolynomial.homogeneousComponent (Gaussian.multiDegree (n := n) α)
        (hermiteNormalizedMv α) =
      (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ))⁻¹ •
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  simp only [hermiteNormalizedMv, map_smul]
  rw [homogeneousComponent_hermiteMv]

/-- The degree-`≤ d` Hermite part of `f`, as a polynomial: `∑_{|α| ≤ d} f̂(α) H_α`. -/
def lowDegreeTruncMv (d : ℕ) (f : (Fin n → ℝ) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ lowDegreeMultiIndexFinset n d, Gaussian.hermiteCoeff (n := n) f α • hermiteNormalizedMv α

theorem totalDegree_lowDegreeTruncMv (d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    (lowDegreeTruncMv (n := n) d f).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun α hα => ?_)
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  exact le_trans (totalDegree_hermiteNormalizedMv (n := n) α)
    (multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) hα)

lemma mvEval_lowDegreeTruncMv (d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    mvEval (lowDegreeTruncMv (n := n) d f)
      = fun x => ∑ α ∈ lowDegreeMultiIndexFinset n d,
          Gaussian.hermiteCoeff (n := n) f α * Gaussian.hermiteNormalizedMulti (n := n) α x := by
  funext x
  show MvPolynomial.eval x (lowDegreeTruncMv (n := n) d f) = _
  rw [lowDegreeTruncMv, map_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [MvPolynomial.smul_eval]
  congr 1
  exact congrFun (mvEval_hermiteNormalizedMv (n := n) α) x

/-- The `L²` class of the polynomial `lowDegreeTruncMv d f` is the degree-`≤ d` projection
`f^{≤ d}` of `f`. -/
theorem mvL2_lowDegreeTruncMv (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    mvL2 (lowDegreeTruncMv (n := n) d f) = lowDegreeProjL2 (n := n) d (hf.toLp f) := by
  classical
  have hfun := mvEval_lowDegreeTruncMv (n := n) d f
  have hsum := toLp_sum_smul (n := n) (lowDegreeMultiIndexFinset n d)
    (fun α => Gaussian.hermiteCoeff (n := n) f α)
    (fun α => Gaussian.hermiteNormalizedMulti (n := n) α)
    (fun α => Gaussian.hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α)
    (by rw [← hfun]; exact memLp_mvEval (lowDegreeTruncMv (n := n) d f))
  have hL : mvL2 (lowDegreeTruncMv (n := n) d f)
      = ∑ α ∈ lowDegreeMultiIndexFinset n d,
          Gaussian.hermiteCoeff (n := n) f α • Gaussian.hermiteL2 (n := n) α := by
    simpa [mvL2, hfun, Gaussian.hermiteL2] using hsum
  rw [hL]
  show _ = ∑ α ∈ lowDegreeMultiIndexFinset n d,
      (⟪Gaussian.hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) • Gaussian.hermiteL2 (n := n) α
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf α]

/-! ## The defect identity for the low-degree part -/

/-- **Main theorem.**  For any `f : ℝⁿ → ℝ` whose restriction to the subspace is
square-integrable,

`(f|_V)^{≤ d} − (f^{≤ d})|_V = ((f − f^{≤ d})|_V)^{≤ d}`,

where `f^{≤ d}` is the polynomial `lowDegreeTruncMv d f`.  The two sides of the naive
commutation claim differ by exactly the low-degree part of the restricted high-degree part. -/
theorem lowDegreeProjL2_restrict_sub_lowDegreeTrunc {A : Matrix (Fin m) (Fin n) ℝ} (d : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    lowDegreeProjL2 d (hres.toLp (restrictFun A f))
        - mvL2 (restrictPoly A (lowDegreeTruncMv (n := n) d f))
      = lowDegreeProjL2 d (hres.toLp (restrictFun A f)
          - mvL2 (restrictPoly A (lowDegreeTruncMv (n := n) d f))) :=
  lowDegreeProjL2_restrict_sub d f hres (totalDegree_lowDegreeTruncMv (n := n) d f)

/-- The subtracted term is the restriction of the polynomial `q`: `mvL2 (restrictPoly A q)` is the
`L²(γᵐ)` class of the function `y ↦ q(embed A y)`. -/
theorem mvL2_restrictPoly_eq_toLp_restrictFun (A : Matrix (Fin m) (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ)
    (h : MemLp (restrictFun A (mvEval q)) 2 (gaussianPi m)) :
    mvL2 (restrictPoly A q) = h.toLp (restrictFun A (mvEval q)) := by
  have hfun := mvEval_restrictPoly A q
  show (memLp_mvEval (restrictPoly A q)).toLp (mvEval (restrictPoly A q)) = _
  refine Lp.ext ?_
  filter_upwards [(memLp_mvEval (restrictPoly A q)).coeFn_toLp, h.coeFn_toLp] with y h1 h2
  rw [h1, h2, hfun]

end

end UniqueGames.EldanMoshkovitz
