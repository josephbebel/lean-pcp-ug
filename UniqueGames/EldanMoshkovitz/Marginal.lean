import UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion
import Gaussian.Linear.PiSplitLast

/-!
# The marginal `f_θ`, tensor projection, and the paper's equation (15)

Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093),
§6.1 introduces, for a unit vector `θ ∈ S^{n-1}`,

* the **projected tensor** `P T[x₁,…,x_k] := T[P x₁,…,P x_k]`, and
* the **marginal** `f_θ(x) = ∫ f(P_{θ^⊥} x + t θ) dγ(t)`,

and asserts (their equation (15))

`P_{θ^⊥} ∫ H^{(k)}(x) f(x) dγ(x) = ∫ H^{(k)}(x) f_θ(x) dγ(x)`,  i.e.  `P_{θ^⊥} b_k(f) = b_k(f_θ)`.

This file defines these objects and proves (15).

## The Gaussian splitting: `[P_{θ^⊥} | θ]` is a co-isometry

The one measure-theoretic fact needed is that

`(y, t) ↦ P_{θ^⊥} y + t θ`  pushes  `γⁿ ⊗ γ¹`  to  `γⁿ`.

It needs no new Gaussian analysis: the `n × (n+1)` matrix whose first `n` columns are those of
`P_{θ^⊥}` and whose last column is `θ` has orthonormal rows (because `P Pᵀ + θθᵀ = P + θθᵀ = 1`
for a unit `θ`), so `measurePreserving_mulVec` (in `UniqueGames.EldanMoshkovitz.Restriction`)
applies; composing with the splitting `γ^{n+1} ≅ γⁿ ⊗ γ¹` of `Gaussian.Linear.PiSplitLast` gives
the statement (`measurePreserving_projPerpAdd`).

From it: `∫ f_θ dγ = ∫ f dγ`, and more usefully

`∫ f_θ · h dγ = ∫ f · h dγ`   for every `P_{θ^⊥}`-invariant `h`   (`integral_marginal_mul`),

which is the identity that turns (15) into a statement about Hermite tensors alone.

## Equation (15)

`projPerp_barycenter_eq_barycenter_marginal` — (15) — combines two identities:

* `applyTensor_hermiteTensorEntry_projPerp` — the *algebraic* half:
  `P H^{(k)}(x) = P H^{(k)}(P x)`, i.e. `H^{(k)}(x)[y₁,…,y_k]` sees `x` only through the inner
  products `⟨x, y_j⟩`;
* `integral_mul_applyTensor_hermiteTensorEntry` — the *analytic* half: the barycenter of a
  `P_{θ^⊥}`-invariant function is already `θ`-flat, `b_k(g) = P b_k(g)`.

Both are deduced from the case `θ = e_l` of a **standard basis vector**, where they are
coordinate computations (`hermiteTensorForm_congr_of_coord` and
`integral_hermiteTensorForm_update` in `UniqueGames.EldanMoshkovitz.HermiteTensor.Recursion`:
`P_{e_l^⊥}` merely zeroes the `l`-th coordinate, and `∫ He_m dγ = 0` for `m ≥ 1`).  The
reduction has two ingredients:

* **every unit vector is a rotate of a basis vector** — `exists_axisRotation`, via an explicit
  Householder reflection `reflectMatrix`;
* **the Hermite tensor is `O(n)`-equivariant** — `hermiteTensorForm_mulVec`, proved from the
  three-term recursion `hermiteTensorForm_succ_succ`, the multilinear form of
  `He_{m+1}(t) = t·He_m(t) − m·He_{m-1}(t)`.

The analytic half additionally uses the marginal: both integrands of that half have the *same*
marginal, `x ↦ g(P x)·(P H^{(k)}(P x))_I` — for the unprojected one because averaging along the
`θ`-fibre *is* the projection (`integral_hermiteTensorEntry_projPerpAdd`), for the projected one
by the algebraic half — so `integral_marginal` equates the two integrals.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

noncomputable section

variable {k n : ℕ}

/-! ## The matrix of `Proj_{θ^⊥}` -/

/-- The matrix of the orthogonal projection away from `θ`, `P_{θ^⊥} = 1 − θθᵀ`. -/
def projPerpMatrix (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec θ θ

lemma projPerpMatrix_apply (θ : Fin n → ℝ) (i j : Fin n) :
    projPerpMatrix θ i j = (if i = j then (1 : ℝ) else 0) - θ i * θ j := by
  simp [projPerpMatrix, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- `P_{θ^⊥} x = x − ⟨θ, x⟩ θ`, the coordinate form of `UniqueGames.EldanMoshkovitz.projPerp`. -/
lemma projPerpMatrix_mulVec (θ x : Fin n → ℝ) :
    projPerpMatrix θ *ᵥ x = x - (θ ⬝ᵥ x) • θ := by
  funext i
  have h : (Matrix.vecMulVec θ θ *ᵥ x) i = θ i * (θ ⬝ᵥ x) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [projPerpMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, h,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `P_{θ^⊥}` is a symmetric matrix. -/
lemma projPerpMatrix_symm (θ : Fin n → ℝ) (i j : Fin n) :
    projPerpMatrix θ i j = projPerpMatrix θ j i := by
  rw [projPerpMatrix_apply, projPerpMatrix_apply, mul_comm (θ j) (θ i)]
  by_cases h : i = j
  · rw [h]
  · have h' : ¬ (j = i) := fun hh => h hh.symm
    simp [h, h']

lemma transpose_projPerpMatrix (θ : Fin n → ℝ) :
    (projPerpMatrix θ).transpose = projPerpMatrix θ := by
  funext i j
  show projPerpMatrix θ j i = projPerpMatrix θ i j
  exact (projPerpMatrix_symm θ i j).symm

/-- For a unit vector `θ`, `P_{θ^⊥}` is idempotent. -/
lemma projPerpMatrix_mul_self {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    projPerpMatrix θ * projPerpMatrix θ = projPerpMatrix θ := by
  have hvv : Matrix.vecMulVec θ θ * Matrix.vecMulVec θ θ = Matrix.vecMulVec θ θ := by
    funext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ x : Fin n, θ i * θ x * (θ x * θ j)
        = θ i * θ j * ∑ x : Fin n, θ x * θ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)
      _ = θ i * θ j := by rw [show ∑ x : Fin n, θ x * θ x = 1 from hθ]; ring
  simp only [projPerpMatrix, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hvv]
  abel

lemma projPerpMatrix_mulVec_projPerpMatrix_mulVec {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (x : Fin n → ℝ) :
    projPerpMatrix θ *ᵥ (projPerpMatrix θ *ᵥ x) = projPerpMatrix θ *ᵥ x := by
  rw [Matrix.mulVec_mulVec, projPerpMatrix_mul_self hθ]

/-- `P_{θ^⊥} θ = 0`. -/
lemma projPerpMatrix_mulVec_self {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    projPerpMatrix θ *ᵥ θ = 0 := by
  rw [projPerpMatrix_mulVec, hθ, one_smul, sub_self]

/-- `P_{θ^⊥}(P_{θ^⊥} y + t θ) = P_{θ^⊥} y`: the fibre through `P y` in the `θ` direction is
collapsed by the projection. -/
lemma projPerpMatrix_mulVec_add_smul {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (y : Fin n → ℝ) (t : ℝ) :
    projPerpMatrix θ *ᵥ (projPerpMatrix θ *ᵥ y + t • θ) = projPerpMatrix θ *ᵥ y := by
  rw [Matrix.mulVec_add, projPerpMatrix_mulVec_projPerpMatrix_mulVec hθ,
    Matrix.mulVec_smul, projPerpMatrix_mulVec_self hθ, smul_zero, add_zero]

/-! ## The frame `[P_{θ^⊥} | θ]`, a co-isometry -/

/-- The `n × (n+1)` matrix whose first `n` columns are those of `P_{θ^⊥}` and whose last column
is `θ`.  Applying it to `(y, t)` gives `P_{θ^⊥} y + t θ`. -/
def frameMatrix (θ : Fin n → ℝ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (θ i) (fun j' => projPerpMatrix θ i j') j

@[simp] lemma frameMatrix_castSucc (θ : Fin n → ℝ) (i : Fin n) (j : Fin n) :
    frameMatrix θ i j.castSucc = projPerpMatrix θ i j := by
  simp [frameMatrix]

@[simp] lemma frameMatrix_last (θ : Fin n → ℝ) (i : Fin n) :
    frameMatrix θ i (Fin.last n) = θ i := by
  simp [frameMatrix]

lemma frameMatrix_mulVec (θ : Fin n → ℝ) (z : Fin (n + 1) → ℝ) :
    frameMatrix θ *ᵥ z
      = projPerpMatrix θ *ᵥ (fun j : Fin n => z j.castSucc) + z (Fin.last n) • θ := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

/-- **`[P_{θ^⊥} | θ]` has orthonormal rows**, for a unit vector `θ`: `P Pᵀ + θθᵀ = P + θθᵀ = 1`. -/
theorem isCoIsometry_frameMatrix {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    IsCoIsometry (frameMatrix θ) := by
  funext i i'
  have hsplit : (frameMatrix θ * (frameMatrix θ).transpose) i i'
      = (∑ j : Fin n, projPerpMatrix θ i j * projPerpMatrix θ i' j) + θ i * θ i' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_castSucc]
    simp
  have hP : (∑ j : Fin n, projPerpMatrix θ i j * projPerpMatrix θ i' j)
      = projPerpMatrix θ i i' := by
    have hmm := congrFun (congrFun (projPerpMatrix_mul_self hθ) i) i'
    rw [Matrix.mul_apply] at hmm
    rw [← hmm]
    exact Finset.sum_congr rfl (fun j _ => by rw [projPerpMatrix_symm θ i' j])
  rw [hsplit, hP, projPerpMatrix_apply, Matrix.one_apply]
  ring

/-! ## The Gaussian splitting `(y, t) ↦ P_{θ^⊥} y + t θ` -/

/-- **Gaussian splitting along `θ`.**  For a unit vector `θ`, the map `(y, t) ↦ P_{θ^⊥} y + t θ`
pushes `γⁿ ⊗ γ¹` forward to `γⁿ`.  (Geometrically: `θ^⊥ ⊕ ℝθ` is an orthogonal splitting of
`ℝⁿ`, and the standard Gaussian factorises along it.) -/
theorem measurePreserving_projPerpAdd {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => projPerpMatrix θ *ᵥ p.1 + p.2 • θ)
      ((gaussianPi n).prod (gaussianReal 0 1)) (gaussianPi n) := by
  have hsplit : MeasurePreserving (Gaussian.splitLast n).symm
      ((gaussianPi n).prod (gaussianReal 0 1)) (gaussianPi (n + 1)) :=
    ⟨(Gaussian.splitLast n).symm.measurable, Gaussian.gaussianPi_map_splitLast_symm n⟩
  have hA : MeasurePreserving (fun z : Fin (n + 1) → ℝ => frameMatrix θ *ᵥ z)
      (gaussianPi (n + 1)) (gaussianPi n) :=
    measurePreserving_mulVec (isCoIsometry_frameMatrix hθ)
  have hcomp := hA.comp hsplit
  convert hcomp using 1
  funext p
  obtain ⟨y, t⟩ := p
  rw [Function.comp_apply, frameMatrix_mulVec]
  congr 1
  · congr 1
    funext j
    simp [Gaussian.splitLast, Slice.HarmonicDecomp.extendLast_castSucc]
  · congr 1
    simp [Gaussian.splitLast, Slice.HarmonicDecomp.extendLast_last]

/-! ## The marginal `f_θ` -/

/-- **The marginal of `f` on `θ^⊥`** (the paper's `f_θ`):
`f_θ(x) = ∫ f(P_{θ^⊥} x + t θ) dγ(t)`. -/
def marginal (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ∫ t, f (projPerpMatrix θ *ᵥ x + t • θ) ∂(gaussianReal 0 1)

lemma marginal_apply (θ : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    marginal θ f x = ∫ t, f (projPerpMatrix θ *ᵥ x + t • θ) ∂(gaussianReal 0 1) := rfl

/-- `f_θ` depends on `x` only through `P_{θ^⊥} x`. -/
theorem marginal_projPerp {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    marginal θ f (projPerpMatrix θ *ᵥ x) = marginal θ f x := by
  simp only [marginal, projPerpMatrix_mulVec_projPerpMatrix_mulVec hθ]

/-- `h` is `P_{θ^⊥}`-invariant: `h (P_{θ^⊥} x) = h x` for every `x`, i.e. `h` is constant along
the `θ` direction. -/
def IsProjInvariant (θ : Fin n → ℝ) (h : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x, h (projPerpMatrix θ *ᵥ x) = h x

theorem isProjInvariant_marginal {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (f : (Fin n → ℝ) → ℝ) :
    IsProjInvariant θ (marginal θ f) := marginal_projPerp hθ f

/-- Pulling a `P_{θ^⊥}`-invariant factor out of the marginal. -/
theorem marginal_mul_of_isProjInvariant {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (f h : (Fin n → ℝ) → ℝ) (hh : IsProjInvariant θ h) :
    marginal θ (fun x => f x * h x) = fun x => marginal θ f x * h (projPerpMatrix θ *ᵥ x) := by
  funext x
  simp only [marginal]
  have hconst : ∀ t : ℝ,
      h (projPerpMatrix θ *ᵥ x + t • θ) = h (projPerpMatrix θ *ᵥ x) := by
    intro t
    rw [← hh (projPerpMatrix θ *ᵥ x + t • θ), projPerpMatrix_mulVec_add_smul hθ]
  simp only [hconst]
  rw [← integral_mul_const]

/-! ## Integrating the marginal -/

/-- **`∫ f_θ dγ = ∫ f dγ`.**  The `k = 0` case of the paper's (15). -/
theorem integral_marginal {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (f : (Fin n → ℝ) → ℝ)
    (hf : Integrable f (gaussianPi n)) :
    ∫ x, marginal θ f x ∂(gaussianPi n) = ∫ x, f x ∂(gaussianPi n) := by
  have hmp := measurePreserving_projPerpAdd hθ
  have hasm : AEStronglyMeasurable f
      (((gaussianPi n).prod (gaussianReal 0 1)).map
        (fun p : (Fin n → ℝ) × ℝ => projPerpMatrix θ *ᵥ p.1 + p.2 • θ)) := by
    rw [hmp.map_eq]; exact hf.aestronglyMeasurable
  have hint0 : Integrable
      (f ∘ fun p : (Fin n → ℝ) × ℝ => projPerpMatrix θ *ᵥ p.1 + p.2 • θ)
      ((gaussianPi n).prod (gaussianReal 0 1)) := by
    rw [← integrable_map_measure hasm hmp.measurable.aemeasurable, hmp.map_eq]
    exact hf
  have hint : Integrable
      (fun p : (Fin n → ℝ) × ℝ => f (projPerpMatrix θ *ᵥ p.1 + p.2 • θ))
      ((gaussianPi n).prod (gaussianReal 0 1)) := hint0
  have hpush : ∫ p : (Fin n → ℝ) × ℝ, f (projPerpMatrix θ *ᵥ p.1 + p.2 • θ)
        ∂((gaussianPi n).prod (gaussianReal 0 1))
      = ∫ x, f x ∂(gaussianPi n) := by
    rw [← integral_map hmp.measurable.aemeasurable hasm, hmp.map_eq]
  rw [← hpush, integral_prod _ hint]
  rfl

/-- **`∫ f_θ · h dγ = ∫ f · h dγ` for every `P_{θ^⊥}`-invariant `h`.**  This is the identity that
turns the paper's (15) into a statement about Hermite tensors alone. -/
theorem integral_marginal_mul {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (f h : (Fin n → ℝ) → ℝ)
    (hh : IsProjInvariant θ h)
    (hfh : Integrable (fun x => f x * h x) (gaussianPi n)) :
    ∫ x, marginal θ f x * h x ∂(gaussianPi n) = ∫ x, f x * h x ∂(gaussianPi n) := by
  have hh' : ∀ x, h (projPerpMatrix θ *ᵥ x) = h x := hh
  have hmain := integral_marginal hθ (fun x => f x * h x) hfh
  rw [marginal_mul_of_isProjInvariant hθ f h hh] at hmain
  simpa only [hh'] using hmain

/-! ## Tensors as multilinear forms, and the projected tensor `P T` -/

/-- A degree-`k` tensor read as a multilinear form,
`T[y₁,…,y_k] = ∑_I T_I ∏ⱼ (yⱼ)_{Iⱼ}`. -/
def tensorForm (T : (Fin k → Fin n) → ℝ) (y : Fin k → (Fin n → ℝ)) : ℝ :=
  ∑ I : Fin k → Fin n, T I * ∏ j : Fin k, y j (I j)

lemma hermiteTensorForm_eq_tensorForm (x : Fin n → ℝ) (y : Fin k → (Fin n → ℝ)) :
    hermiteTensorForm x y = tensorForm (hermiteTensorEntry x) y := rfl

/-- **The projected tensor**, entrywise: the paper's `P T[x₁,…,x_k] := T[P x₁,…,P x_k]`. -/
def applyTensor (M : Matrix (Fin n) (Fin n) ℝ) (T : (Fin k → Fin n) → ℝ) :
    (Fin k → Fin n) → ℝ :=
  fun I => ∑ J : Fin k → Fin n, T J * ∏ j : Fin k, M (J j) (I j)

/-- **`applyTensor` really is the paper's `P T`**: its multilinear form is `T` evaluated at the
projected arguments. -/
theorem tensorForm_applyTensor (M : Matrix (Fin n) (Fin n) ℝ) (T : (Fin k → Fin n) → ℝ)
    (y : Fin k → (Fin n → ℝ)) :
    tensorForm (applyTensor M T) y = tensorForm T (fun j => M *ᵥ y j) := by
  classical
  simp only [tensorForm, applyTensor, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  have hexp : ∏ j : Fin k, (M *ᵥ y j) (J j)
      = ∑ I : Fin k → Fin n, ∏ j : Fin k, (M (J j) (I j) * y j (I j)) := by
    have hps := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin n)))
      (fun (j : Fin k) (i : Fin n) => M (J j) i * y j i)
    simpa [Fintype.piFinset_univ, Matrix.mulVec, dotProduct] using hps
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

/-! ## Reading `applyTensor` off the multilinear form -/

lemma mulVec_single_one (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    M *ᵥ Pi.single i (1 : ℝ) = fun a => M a i := by
  classical
  funext a
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `applyTensor M T` evaluated at an index tuple is `T` evaluated at the projected basis
vectors.  (Together with `tensorForm_applyTensor` this says the entrywise `applyTensor` and the
paper's `T ↦ T[M·,…,M·]` are the same operation.) -/
lemma applyTensor_eq_tensorForm (M : Matrix (Fin n) (Fin n) ℝ) (T : (Fin k → Fin n) → ℝ)
    (I : Fin k → Fin n) :
    applyTensor M T I = tensorForm T (fun j => M *ᵥ Pi.single (I j) (1 : ℝ)) := by
  simp only [applyTensor, tensorForm, mulVec_single_one]

lemma hermiteTensorEntry_eq_hermiteTensorForm_single (x : Fin n → ℝ) (I : Fin k → Fin n) :
    hermiteTensorEntry x I = hermiteTensorForm x (fun j => Pi.single (I j) (1 : ℝ)) := by
  classical
  rw [← hermiteTensorForm_basis x I]
  congr 1
  funext j
  funext i
  simp [Pi.single_apply]

/-! ## Standard basis vectors, and moving `θ` to one of them

Both halves of (15) are coordinate computations when `θ` is a standard basis vector `e_l`
(`hermiteTensorForm_congr_of_coord` and `integral_hermiteTensorForm_update`), because
`P_{e_l^⊥}` simply zeroes the `l`-th coordinate.  An arbitrary unit vector is carried to `e_l` by
a **Householder reflection**, and the Hermite tensor is equivariant (`hermiteTensorForm_mulVec`),
so the general case follows. -/

lemma single_dotProduct_one (l : Fin n) (v : Fin n → ℝ) :
    (Pi.single l (1 : ℝ)) ⬝ᵥ v = v l := by
  classical
  simp [dotProduct, Pi.single_apply]

lemma dotProduct_single_one (l : Fin n) (v : Fin n → ℝ) :
    v ⬝ᵥ (Pi.single l (1 : ℝ)) = v l := by
  classical
  simp [dotProduct, Pi.single_apply]

lemma dotProduct_self_single_one (l : Fin n) :
    (Pi.single l (1 : ℝ)) ⬝ᵥ (Pi.single l (1 : ℝ)) = 1 := by
  rw [single_dotProduct_one]
  simp

/-- `P_{e_l^⊥}` zeroes the `l`-th coordinate. -/
lemma projPerpMatrix_single_mulVec (l : Fin n) (x : Fin n → ℝ) :
    projPerpMatrix (Pi.single l (1 : ℝ)) *ᵥ x = Function.update x l 0 := by
  classical
  rw [projPerpMatrix_mulVec, single_dotProduct_one]
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [h]

/-- Moving along the `l`-th axis away from a vector with vanishing `l`-th coordinate. -/
lemma add_smul_single_eq_update {v : Fin n → ℝ} {l : Fin n} (hv : v l = 0) (t : ℝ) :
    v + t • Pi.single l (1 : ℝ) = Function.update v l t := by
  classical
  funext i
  by_cases h : i = l
  · subst h; simp [hv]
  · simp [h]

/-- `θ` is orthogonal to everything in the range of `P_{θ^⊥}`. -/
lemma dotProduct_projPerpMatrix_mulVec {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (u : Fin n → ℝ) :
    θ ⬝ᵥ (projPerpMatrix θ *ᵥ u) = 0 := by
  rw [projPerpMatrix_mulVec, dotProduct_sub, dotProduct_smul, hθ]
  simp

/-! ### The Householder reflection -/

/-- The reflection in the hyperplane orthogonal to `w`. -/
def reflectMatrix (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w

lemma vecMulVec_mulVec_apply (w v : Fin n → ℝ) (i : Fin n) :
    (Matrix.vecMulVec w w *ᵥ v) i = w i * (w ⬝ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

lemma reflectMatrix_mulVec (w v : Fin n → ℝ) :
    reflectMatrix w *ᵥ v = v - ((2 / (w ⬝ᵥ w)) * (w ⬝ᵥ v)) • w := by
  funext i
  have hs : (((2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w) *ᵥ v) i
      = (2 / (w ⬝ᵥ w)) * (w i * (w ⬝ᵥ v)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [reflectMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hs]
  ring

lemma vecMulVec_mul_self (w : Fin n → ℝ) :
    Matrix.vecMulVec w w * Matrix.vecMulVec w w = (w ⬝ᵥ w) • Matrix.vecMulVec w w := by
  funext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- **A Householder reflection is orthogonal.** -/
theorem isCoIsometry_reflectMatrix {w : Fin n → ℝ} (hw : w ⬝ᵥ w ≠ 0) :
    IsCoIsometry (reflectMatrix w) := by
  have hsymm : (Matrix.vecMulVec w w).transpose = Matrix.vecMulVec w w := by
    funext i j
    simp [Matrix.vecMulVec_apply, Matrix.transpose_apply, mul_comm]
  have hT : (reflectMatrix w).transpose = reflectMatrix w := by
    rw [reflectMatrix, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hsymm]
  rw [IsCoIsometry, hT, reflectMatrix]
  set A : Matrix (Fin n) (Fin n) ℝ := (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w with hA
  have hAA : A * A = A + A := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_self, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  have hexp : (1 - A) * (1 - A) = 1 - A - A + A * A := by noncomm_ring
  rw [hexp, hAA]
  abel

/-- A unit vector with a coordinate equal to `1` *is* the corresponding basis vector. -/
lemma eq_single_of_coord_eq_one {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) {l : Fin n} (hl : θ l = 1) :
    θ = Pi.single l (1 : ℝ) := by
  classical
  have hsum : θ l * θ l + ∑ i ∈ Finset.univ.erase l, θ i * θ i = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i => θ i * θ i) (Finset.mem_univ l)]
    exact hθ
  have h2 : ∑ i ∈ Finset.univ.erase l, θ i * θ i = 0 := by
    rw [hl] at hsum; linarith
  funext i
  by_cases hil : i = l
  · subst hil; simp [hl]
  · have hmem : i ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hil, Finset.mem_univ i⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (θ j))).1 h2 i hmem
    have hi : θ i = 0 := by nlinarith [hzero]
    simp [hi, hil]

/-- **Every unit vector is a rotate of a standard basis vector**: there are an index `l` and an
orthogonal matrix `Q` with `Q e_l = θ`.  This reduces both halves of (15) to a coordinate
computation. -/
theorem exists_axisRotation {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) :
    ∃ (l : Fin n) (Q : Matrix (Fin n) (Fin n) ℝ),
      IsCoIsometry Q ∧ Q *ᵥ Pi.single l (1 : ℝ) = θ := by
  classical
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd hθ (by simp [dotProduct])
    · exact h
  refine ⟨⟨0, hn⟩, ?_⟩
  set l : Fin n := ⟨0, hn⟩
  by_cases hl : θ l = 1
  · exact ⟨1, by simp [IsCoIsometry], by
      rw [Matrix.one_mulVec]; exact (eq_single_of_coord_eq_one hθ hl).symm⟩
  · set w : Fin n → ℝ := Pi.single l (1 : ℝ) - θ with hw
    have hwe : w ⬝ᵥ (Pi.single l (1 : ℝ)) = 1 - θ l := by
      rw [hw, sub_dotProduct, dotProduct_self_single_one, dotProduct_single_one]
    have hww : w ⬝ᵥ w = 2 - 2 * θ l := by
      rw [hw, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_self_single_one, dotProduct_single_one, single_dotProduct_one, hθ]
      ring
    have hwne : w ⬝ᵥ w ≠ 0 := by
      rw [hww]
      intro hc
      exact hl (by linarith)
    refine ⟨reflectMatrix w, isCoIsometry_reflectMatrix hwne, ?_⟩
    rw [reflectMatrix_mulVec, hwe, hww]
    have hcoef : 2 / (2 - 2 * θ l) * (1 - θ l) = 1 := by
      have : (2 : ℝ) - 2 * θ l ≠ 0 := by rw [← hww]; exact hwne
      field_simp
    rw [hcoef, one_smul, hw]
    abel

/-! ### Transporting the two coordinate computations to an arbitrary unit vector -/

/-- **The algebraic half, in multilinear form.**  `H^{(k)}(x)[y] = H^{(k)}(P_{θ^⊥} x)[y]` whenever
every test vector is orthogonal to `θ`. -/
theorem hermiteTensorForm_projPerp {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1) (x : Fin n → ℝ)
    (y : Fin k → (Fin n → ℝ)) (hy : ∀ j, θ ⬝ᵥ y j = 0) :
    hermiteTensorForm (projPerpMatrix θ *ᵥ x) y = hermiteTensorForm x y := by
  classical
  obtain ⟨l, Q, hQ, hQl⟩ := exists_axisRotation hθ
  set x' : Fin n → ℝ := Q.transpose *ᵥ x with hx'
  set y' : Fin k → (Fin n → ℝ) := fun j => Q.transpose *ᵥ y j with hy'
  have hQx : Q *ᵥ x' = x := by rw [hx', Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hQy : ∀ j, Q *ᵥ y' j = y j := by
    intro j; rw [hy', Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hyl : ∀ j, y' j l = 0 := by
    intro j
    have h := dotProduct_mulVec_mulVec hQ (Pi.single l (1 : ℝ)) (y' j)
    rw [hQl, hQy j, single_dotProduct_one] at h
    rw [← h]; exact hy j
  have hdot : (Pi.single l (1 : ℝ)) ⬝ᵥ x' = θ ⬝ᵥ x := by
    have h := dotProduct_mulVec_mulVec hQ (Pi.single l (1 : ℝ)) x'
    rw [hQl, hQx] at h
    exact h.symm ▸ rfl
  have hPQ : projPerpMatrix θ *ᵥ x = Q *ᵥ (Function.update x' l 0) := by
    rw [← projPerpMatrix_single_mulVec, projPerpMatrix_mulVec, projPerpMatrix_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hQl, hQx, hdot]
  calc hermiteTensorForm (projPerpMatrix θ *ᵥ x) y
      = hermiteTensorForm (Q *ᵥ (Function.update x' l 0)) (fun j => Q *ᵥ y' j) := by
        rw [hPQ]; congr 1; funext j; rw [hQy]
    _ = hermiteTensorForm (Function.update x' l 0) y' := hermiteTensorForm_mulVec hQ _ _ y'
    _ = hermiteTensorForm x' y' :=
        hermiteTensorForm_congr_of_coord l
          (fun i hi => by rw [Function.update_of_ne hi]) y' hyl
    _ = hermiteTensorForm (Q *ᵥ x') (fun j => Q *ᵥ y' j) := (hermiteTensorForm_mulVec hQ _ _ y').symm
    _ = hermiteTensorForm x y := by rw [hQx]; congr 1; funext j; rw [hQy]

/-- **The analytic half, in multilinear form.**  Averaging the Hermite tensor along the `θ`
direction is the same as projecting all its arguments onto `θ^⊥`. -/
theorem integral_hermiteTensorForm_projPerpAdd {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {v : Fin n → ℝ} (hv : θ ⬝ᵥ v = 0) (z : Fin k → (Fin n → ℝ)) :
    ∫ t, hermiteTensorForm (v + t • θ) z ∂(gaussianReal 0 1)
      = hermiteTensorForm v (fun j => projPerpMatrix θ *ᵥ z j) := by
  classical
  obtain ⟨l, Q, hQ, hQl⟩ := exists_axisRotation hθ
  set v' : Fin n → ℝ := Q.transpose *ᵥ v with hv'
  set z' : Fin k → (Fin n → ℝ) := fun j => Q.transpose *ᵥ z j with hz'
  have hQv : Q *ᵥ v' = v := by rw [hv', Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hQz : ∀ j, Q *ᵥ z' j = z j := by
    intro j; rw [hz', Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hvl : v' l = 0 := by
    have h := dotProduct_mulVec_mulVec hQ (Pi.single l (1 : ℝ)) v'
    rw [hQl, hQv, single_dotProduct_one] at h
    rw [← h]; exact hv
  have hzdot : ∀ j, (Pi.single l (1 : ℝ)) ⬝ᵥ z' j = θ ⬝ᵥ z j := by
    intro j
    have h := dotProduct_mulVec_mulVec hQ (Pi.single l (1 : ℝ)) (z' j)
    rw [hQl, hQz j] at h
    exact h.symm
  have hshift : ∀ t : ℝ, v + t • θ = Q *ᵥ (Function.update v' l t) := by
    intro t
    rw [← add_smul_single_eq_update hvl t, Matrix.mulVec_add, Matrix.mulVec_smul, hQl, hQv]
  have hPz : ∀ j, projPerpMatrix θ *ᵥ z j = Q *ᵥ (Function.update (z' j) l 0) := by
    intro j
    rw [← projPerpMatrix_single_mulVec, projPerpMatrix_mulVec, projPerpMatrix_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hQl, hQz j, hzdot j]
  calc ∫ t, hermiteTensorForm (v + t • θ) z ∂(gaussianReal 0 1)
      = ∫ t, hermiteTensorForm (Function.update v' l t) z' ∂(gaussianReal 0 1) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
        show hermiteTensorForm (v + t • θ) z = hermiteTensorForm (Function.update v' l t) z'
        rw [hshift t]
        have : z = fun j => Q *ᵥ z' j := by funext j; rw [hQz]
        rw [this]
        exact hermiteTensorForm_mulVec hQ _ _ z'
    _ = hermiteTensorForm v' (fun j => Function.update (z' j) l 0) :=
        integral_hermiteTensorForm_update l v' z'
    _ = hermiteTensorForm (Q *ᵥ v') (fun j => Q *ᵥ (Function.update (z' j) l 0)) :=
        (hermiteTensorForm_mulVec hQ _ _ _).symm
    _ = hermiteTensorForm v (fun j => projPerpMatrix θ *ᵥ z j) := by
        rw [hQv]; congr 1; funext j; rw [hPz j]

/-- Entrywise form of the analytic half: averaging `H^{(k)}` along the `θ`-fibre gives
`P_{θ^⊥} H^{(k)}`. -/
theorem integral_hermiteTensorEntry_projPerpAdd {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    {v : Fin n → ℝ} (hv : θ ⬝ᵥ v = 0) (I : Fin k → Fin n) :
    ∫ t, hermiteTensorEntry (v + t • θ) I ∂(gaussianReal 0 1)
      = applyTensor (projPerpMatrix θ) (hermiteTensorEntry v) I := by
  rw [applyTensor_eq_tensorForm, ← hermiteTensorForm_eq_tensorForm,
    ← integral_hermiteTensorForm_projPerpAdd hθ hv]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun t => hermiteTensorEntry_eq_hermiteTensorForm_single _ I))

/-! ## The paper's equation (15)

`P_{θ^⊥} b_k(f) = b_k(f_θ)`.

The proof splits into two facts about the Hermite tensors, both isolated below. -/

/-- Reading `applyTensor P (b_k f)` back as an integral: the finite sum over `J` may be pulled
inside the integral. -/
theorem applyTensor_barycenter_apply (M : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ α : Fin n → ℕ, Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (I : Fin k → Fin n) :
    applyTensor M (barycenter k f) I
      = ∫ x, f x * (applyTensor M (hermiteTensorEntry x) I) ∂(gaussianPi n) := by
  classical
  have hswap : ∫ x, f x * (applyTensor M (hermiteTensorEntry x) I) ∂(gaussianPi n)
      = ∑ J : Fin k → Fin n,
          ∫ x, (f x * hermiteTensorEntry x J) * ∏ j : Fin k, M (J j) (I j)
            ∂(gaussianPi n) := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
      simp only [applyTensor, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun J _ => by ring)
    · intro J _
      exact ((hf (multIdx J)).mul_const _)
  rw [hswap]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  rw [integral_mul_const, barycenter]

/-- **The algebraic half of (15).**  `P_{θ^⊥} H^{(k)}(x) = P_{θ^⊥} H^{(k)}(P_{θ^⊥} x)`: the
projected Hermite tensor at `x` sees only `P_{θ^⊥} x`.

Proved from `hermiteTensorForm_projPerp`: the entries of `P_{θ^⊥} T` are the values of the
multilinear form of `T` at the projected basis vectors, and those are orthogonal to `θ`. -/
theorem applyTensor_hermiteTensorEntry_projPerp {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (x : Fin n → ℝ) :
    applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) (projPerpMatrix θ *ᵥ x))
      = applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) := by
  funext I
  rw [applyTensor_eq_tensorForm, applyTensor_eq_tensorForm,
    ← hermiteTensorForm_eq_tensorForm, ← hermiteTensorForm_eq_tensorForm]
  exact hermiteTensorForm_projPerp hθ x _
    (fun j => dotProduct_projPerpMatrix_mulVec hθ (Pi.single (I j) (1 : ℝ)))

/-- Consequence of the algebraic half: each entry of the projected Hermite tensor is a
`P_{θ^⊥}`-invariant function of `x`. -/
theorem isProjInvariant_applyTensor_hermiteTensorEntry {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (I : Fin k → Fin n) :
    IsProjInvariant θ (fun x => applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) :=
  fun x => congrFun (applyTensor_hermiteTensorEntry_projPerp hθ x) I

/-- **The analytic half of (15).**  Against a `P_{θ^⊥}`-invariant function the Hermite tensor and
its projection have the same integral: the barycenter of a function that does not depend on the `θ`
direction is already `θ`-flat, `b_k(g) = P_{θ^⊥} b_k(g)`.

Proved by comparing the two *marginals*: both integrands have the same marginal, namely
`x ↦ g(P x)·(P_{θ^⊥} H^{(k)}(P x))_I`.  For the unprojected integrand that is
`integral_hermiteTensorEntry_projPerpAdd` (averaging along the `θ`-fibre *is* the projection);
for the projected one it is the algebraic half.  `integral_marginal` then equates the two
integrals. -/
theorem integral_mul_applyTensor_hermiteTensorEntry {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (g : (Fin n → ℝ) → ℝ) (hg : IsProjInvariant θ g)
    (hgint : ∀ α : Fin n → ℕ, Integrable (fun x => g x * Gaussian.hermiteMulti (n := n) α x)
      (gaussianPi n))
    (I : Fin k → Fin n) :
    ∫ x, g x * (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) ∂(gaussianPi n)
      = ∫ x, g x * hermiteTensorEntry x I ∂(gaussianPi n) := by
  classical
  -- the two integrands
  have hF : Integrable (fun x => g x * hermiteTensorEntry x I) (gaussianPi n) := hgint (multIdx I)
  have hGeq : (fun x => g x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I)
      = fun x => ∑ J : Fin k → Fin n,
          (g x * Gaussian.hermiteMulti (n := n) (multIdx J) x)
            * ∏ j : Fin k, projPerpMatrix θ (J j) (I j) := by
    funext x
    rw [applyTensor, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun J _ => by simp only [hermiteTensorEntry]; ring)
  have hG : Integrable (fun x => g x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I)
      (gaussianPi n) := by
    rw [hGeq]
    exact integrable_finsetSum _ (fun J _ => (hgint (multIdx J)).mul_const _)
  rw [← integral_marginal hθ _ hG, ← integral_marginal hθ _ hF]
  congr 1
  funext x
  -- `g` is constant along the `θ`-fibre through `P x`
  have hgc : ∀ t : ℝ, g (projPerpMatrix θ *ᵥ x + t • θ) = g (projPerpMatrix θ *ᵥ x) := by
    intro t
    rw [← hg (projPerpMatrix θ *ᵥ x + t • θ), projPerpMatrix_mulVec_add_smul hθ]
  have hvperp : θ ⬝ᵥ (projPerpMatrix θ *ᵥ x) = 0 := dotProduct_projPerpMatrix_mulVec hθ x
  have hmarG : marginal θ
        (fun x => g x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) x
      = g (projPerpMatrix θ *ᵥ x)
          * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I := by
    rw [marginal_apply]
    have hpt : ∀ t : ℝ,
        g (projPerpMatrix θ *ᵥ x + t • θ)
            * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry (projPerpMatrix θ *ᵥ x + t • θ)) I
          = g (projPerpMatrix θ *ᵥ x)
              * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I := by
      intro t
      rw [hgc t]
      congr 1
      have h1 := congrFun
        (applyTensor_hermiteTensorEntry_projPerp (k := k) hθ (projPerpMatrix θ *ᵥ x + t • θ)) I
      rw [projPerpMatrix_mulVec_add_smul hθ] at h1
      exact h1.symm
    simp only [hpt]
    simp
  have hmarF : marginal θ (fun x => g x * hermiteTensorEntry x I) x
      = g (projPerpMatrix θ *ᵥ x)
          * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry (projPerpMatrix θ *ᵥ x)) I := by
    rw [marginal_apply]
    have hpt : ∀ t : ℝ,
        g (projPerpMatrix θ *ᵥ x + t • θ)
            * hermiteTensorEntry (projPerpMatrix θ *ᵥ x + t • θ) I
          = g (projPerpMatrix θ *ᵥ x)
              * hermiteTensorEntry (projPerpMatrix θ *ᵥ x + t • θ) I :=
      fun t => by rw [hgc t]
    simp only [hpt]
    rw [integral_const_mul, integral_hermiteTensorEntry_projPerpAdd hθ hvperp I]
  rw [hmarG, hmarF]

/-- **The paper's equation (15)**: `P_{θ^⊥} b_k(f) = b_k(f_θ)`.

Proved from the two halves above together with `integral_marginal_mul`. -/
theorem projPerp_barycenter_eq_barycenter_marginal {θ : Fin n → ℝ} (hθ : θ ⬝ᵥ θ = 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ α : Fin n → ℕ, Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n))
    (hfP : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I))
        (gaussianPi n))
    (hm : ∀ α : Fin n → ℕ,
      Integrable (fun x => marginal θ f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n)) :
    applyTensor (projPerpMatrix θ) (barycenter k f) = barycenter k (marginal θ f) := by
  funext I
  -- `(P b_k f)_I = ∫ f · (P H)_I = ∫ f_θ · (P H)_I = ∫ f_θ · H_I = b_k(f_θ)_I`
  rw [applyTensor_barycenter_apply _ f hf I]
  rw [← integral_marginal_mul hθ f _ (isProjInvariant_applyTensor_hermiteTensorEntry hθ I)
    (hfP I)]
  rw [integral_mul_applyTensor_hermiteTensorEntry hθ (marginal θ f)
    (isProjInvariant_marginal hθ f) hm I]
  rfl

end

end UniqueGames.EldanMoshkovitz
