import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `O(n)` acts transitively on pairs of unit vectors with a fixed inner product

Let `u₁, u₂, v₁, v₂ ∈ ℝⁿ` be unit vectors with `⟨v₁, v₂⟩ = ⟨u₁, u₂⟩`. Then there is an orthogonal
matrix `Q` with `Q v₁ = u₁` and `Q v₂ = u₂` (`Gaussian.exists_orthogonal_mulVec_pair`).

## Use

This is the input for the Funk–Hecke-style identity behind Lemma 6.2 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games* (ECCC TR20-093), proved here without
Schur's lemma or irreducibility of spherical harmonics: if `K` is an `O(n)`-invariant kernel on
the sphere then, by transitivity on pairs, `K(x,y)` depends only on `⟨x,y⟩`. This is
`Gaussian.eq_stdPair_of_invariant`, which gives `K(x,y) = K(e_i, stdPair ⟨x,y⟩ i j)` with an
explicit reference pair. `Gaussian.exists_zonal_polynomial` (in `Gaussian.Sphere.Zonal`) uses it
to show that when `K(e_i, ·)` is a polynomial, `K(x,y) = q(⟨x,y⟩)` for a one-variable
polynomial `q`.

The proof uses two Householder reflections:

* the first, in `v₁ − u₁`, carries `v₁` to `u₁` (the one-vector case, also stated in
  `UniqueGames.EldanMoshkovitz.exists_axisRotation` and
  `UniqueGames.EldanMoshkovitz.exists_rotation_map`);
* writing `w₂ := Q₁ v₂`, orthogonality of `Q₁` gives `⟨u₁, w₂⟩ = ⟨v₁, v₂⟩ = ⟨u₁, u₂⟩`, so
  `u₁ ⊥ (w₂ − u₂)`; hence the second reflection, in `w₂ − u₂`, carries `w₂` to `u₂` and fixes
  `u₁`.

## Degenerate cases

`householderMatrix 0 = 1` (Lean's convention `2 / 0 = 0` makes the definition unconditional), so
`householderMatrix_mul_transpose_self` and `householderMatrix_mulVec_sub` need no nondegeneracy
hypothesis, and the case `v₁ = u₁` (resp. `w₂ = u₂`) needs no separate treatment. `stdPair` is
used with `i ≠ j`, hence `2 ≤ n`; `exists_orthogonal_mulVec_pair` itself holds in every dimension,
`n = 0` included.

## Relation to `UniqueGames.EldanMoshkovitz.reflectMatrix`

`UniqueGames.EldanMoshkovitz.reflectMatrix` is the same matrix as `householderMatrix`. It is not
reused here, so that this module does not depend on `UniqueGames`; the duplication is four
short algebraic lemmas. The statements are interchangeable:
`UniqueGames.EldanMoshkovitz.IsCoIsometry Q` unfolds to `Q * Qᵀ = 1`, which is the hypothesis and
conclusion used throughout this file.
-/

open scoped BigOperators
open Matrix

namespace Gaussian

noncomputable section

variable {n : ℕ}

/-! ## Orthogonal matrices preserve the dot product -/

/-- A square matrix with `Q Qᵀ = 1` also satisfies `Qᵀ Q = 1`. -/
lemma transpose_mul_self_of_mul_transpose_self {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 :=
  mul_eq_one_comm.1 hQ

/-- **Orthogonal matrices preserve the dot product.** -/
lemma dotProduct_mulVec_mulVec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1)
    (u v : Fin n → ℝ) : (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have hQ' : Qᵀ * Q = 1 := transpose_mul_self_of_mul_transpose_self hQ
  calc (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = ((Q *ᵥ u) ᵥ* Q) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = (Qᵀ *ᵥ (Q *ᵥ u)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = ((Qᵀ * Q) *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ v := by rw [hQ', Matrix.one_mulVec]

/-- `0 ≤ v ⬝ᵥ v`; Mathlib states this only in the `StarOrderedRing` form. -/
lemma dotProduct_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-! ## The Householder reflection -/

/-- The reflection in the hyperplane orthogonal to `w`.  At `w = 0` the scalar `2 / (w ⬝ᵥ w)` is the
junk value `2 / 0 = 0` and the matrix is the identity, so every statement below is unconditional. -/
def householderMatrix (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w

@[simp] lemma householderMatrix_zero : householderMatrix (0 : Fin n → ℝ) = 1 := by
  simp [householderMatrix]

lemma householderMatrix_mulVec (w v : Fin n → ℝ) :
    householderMatrix w *ᵥ v = v - ((2 / (w ⬝ᵥ w)) * (w ⬝ᵥ v)) • w := by
  funext i
  have hs : (((2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w) *ᵥ v) i
      = (2 / (w ⬝ᵥ w)) * (w i * (w ⬝ᵥ v)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [householderMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hs]
  ring

/-- **The reflection fixes every vector orthogonal to `w`.** -/
lemma householderMatrix_mulVec_of_dotProduct_eq_zero {w v : Fin n → ℝ} (h : w ⬝ᵥ v = 0) :
    householderMatrix w *ᵥ v = v := by
  rw [householderMatrix_mulVec, h]
  simp

lemma vecMulVec_mul_self (w : Fin n → ℝ) :
    Matrix.vecMulVec w w * Matrix.vecMulVec w w = (w ⬝ᵥ w) • Matrix.vecMulVec w w := by
  funext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => by ring)

lemma transpose_householderMatrix (w : Fin n → ℝ) :
    (householderMatrix w)ᵀ = householderMatrix w := by
  have hsymm : (Matrix.vecMulVec w w)ᵀ = Matrix.vecMulVec w w := by
    funext i j
    simp [Matrix.vecMulVec_apply, Matrix.transpose_apply, mul_comm]
  rw [householderMatrix, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hsymm]

/-- **A Householder reflection is orthogonal**, in every case: at `w = 0` it is the identity. -/
theorem householderMatrix_mul_transpose_self (w : Fin n → ℝ) :
    householderMatrix w * (householderMatrix w)ᵀ = 1 := by
  rw [transpose_householderMatrix, householderMatrix]
  set A : Matrix (Fin n) (Fin n) ℝ := (2 / (w ⬝ᵥ w)) • Matrix.vecMulVec w w with hA
  have hAA : A * A = A + A := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_self, smul_smul, ← add_smul]
    by_cases hw : w ⬝ᵥ w = 0
    · have hw0 : w = 0 := by
        simpa [hw] using (dotProduct_self_eq_zero (v := w)).1 hw
      simp [hw0]
    · congr 1
      field_simp
      ring
  have hexp : (1 - A) * (1 - A) = 1 - A - A + A * A := by noncomm_ring
  rw [hexp, hAA]
  abel

/-! ## The one-vector case -/

/-- **Any unit vector is carried to any other by an explicit Householder reflection**: the
reflection in `v − u` maps `v` to `u`. If `v = u` the matrix is the identity, so no nondegeneracy
hypothesis is needed. -/
theorem householderMatrix_mulVec_sub {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    householderMatrix (v - u) *ᵥ v = u := by
  set w : Fin n → ℝ := v - u with hw
  have hww : w ⬝ᵥ w = 2 - 2 * (u ⬝ᵥ v) := by
    rw [hw, dotProduct_sub, sub_dotProduct, sub_dotProduct, hu, hv, _root_.dotProduct_comm v u]
    ring
  have hwv : w ⬝ᵥ v = 1 - (u ⬝ᵥ v) := by rw [hw, sub_dotProduct, hv]
  rw [householderMatrix_mulVec, hwv, hww]
  by_cases hzero : (2 : ℝ) - 2 * (u ⬝ᵥ v) = 0
  · -- then `w ⬝ᵥ w = 0`, i.e. `v = u`
    have hw0 : w = 0 := by
      have : w ⬝ᵥ w = 0 := by rw [hww, hzero]
      simpa using (dotProduct_self_eq_zero (v := w)).1 this
    have hvu : v = u := by rwa [hw, sub_eq_zero] at hw0
    rw [hzero]
    simp [hvu]
  · have hne1 : (1 : ℝ) - (u ⬝ᵥ v) ≠ 0 := fun hc => hzero (by linarith)
    have hcoef : 2 / (2 - 2 * (u ⬝ᵥ v)) * (1 - (u ⬝ᵥ v)) = 1 := by field_simp
    rw [hcoef, one_smul, hw]
    abel

/-! ## Transitivity on pairs -/

/-- **`O(n)` is transitive on pairs of unit vectors with a prescribed inner product.**

Given unit vectors `u₁, u₂, v₁, v₂` with `⟨v₁,v₂⟩ = ⟨u₁,u₂⟩`, there is an orthogonal `Q` with
`Q v₁ = u₁` and `Q v₂ = u₂`.  The witness is a product of two Householder reflections. -/
theorem exists_orthogonal_mulVec_pair {u₁ u₂ v₁ v₂ : Fin n → ℝ}
    (hu₁ : u₁ ⬝ᵥ u₁ = 1) (hu₂ : u₂ ⬝ᵥ u₂ = 1) (hv₁ : v₁ ⬝ᵥ v₁ = 1) (hv₂ : v₂ ⬝ᵥ v₂ = 1)
    (h : v₁ ⬝ᵥ v₂ = u₁ ⬝ᵥ u₂) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ Q *ᵥ v₁ = u₁ ∧ Q *ᵥ v₂ = u₂ := by
  set Q₁ : Matrix (Fin n) (Fin n) ℝ := householderMatrix (v₁ - u₁) with hQ₁def
  have hQ₁ : Q₁ * Q₁ᵀ = 1 := householderMatrix_mul_transpose_self _
  have h1 : Q₁ *ᵥ v₁ = u₁ := householderMatrix_mulVec_sub hu₁ hv₁
  set w₂ : Fin n → ℝ := Q₁ *ᵥ v₂ with hw₂def
  have hw₂ : w₂ ⬝ᵥ w₂ = 1 := by rw [hw₂def, dotProduct_mulVec_mulVec hQ₁]; exact hv₂
  have hu₁w₂ : u₁ ⬝ᵥ w₂ = u₁ ⬝ᵥ u₂ := by
    have hpres : (Q₁ *ᵥ v₁) ⬝ᵥ (Q₁ *ᵥ v₂) = v₁ ⬝ᵥ v₂ := dotProduct_mulVec_mulVec hQ₁ v₁ v₂
    rw [h1] at hpres
    rw [hw₂def, hpres, h]
  set Q₂ : Matrix (Fin n) (Fin n) ℝ := householderMatrix (w₂ - u₂) with hQ₂def
  have hQ₂ : Q₂ * Q₂ᵀ = 1 := householderMatrix_mul_transpose_self _
  have h2 : Q₂ *ᵥ w₂ = u₂ := householderMatrix_mulVec_sub hu₂ hw₂
  have hperp : (w₂ - u₂) ⬝ᵥ u₁ = 0 := by
    rw [sub_dotProduct, _root_.dotProduct_comm w₂ u₁, _root_.dotProduct_comm u₂ u₁, hu₁w₂]
    ring
  have hfix : Q₂ *ᵥ u₁ = u₁ := householderMatrix_mulVec_of_dotProduct_eq_zero hperp
  refine ⟨Q₂ * Q₁, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul]
    calc Q₂ * Q₁ * (Q₁ᵀ * Q₂ᵀ) = Q₂ * (Q₁ * Q₁ᵀ) * Q₂ᵀ := by noncomm_ring
      _ = 1 := by rw [hQ₁, Matrix.mul_one, hQ₂]
  · rw [← Matrix.mulVec_mulVec, h1, hfix]
  · rw [← Matrix.mulVec_mulVec, ← hw₂def, h2]

/-! ## The reference pair `(e_i, t e_i + √(1−t²) e_j)`

Transitivity is only useful with an explicit family of reference pairs realising every admissible
inner product `t ∈ [-1,1]`. -/

/-- The point `t e_i + √(1−t²) e_j`; for `i ≠ j` and `t ∈ [-1,1]` it is a unit vector with inner
product `t` with `e_i`. -/
def stdPair (t : ℝ) (i j : Fin n) : Fin n → ℝ :=
  t • Pi.single i (1 : ℝ) + Real.sqrt (1 - t ^ 2) • Pi.single j (1 : ℝ)

lemma single_dotProduct_one (i : Fin n) (x : Fin n → ℝ) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ x = x i := by
  classical
  simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq' Finset.univ i]

lemma dotProduct_self_single_one (i : Fin n) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 1 := by
  rw [single_dotProduct_one]
  simp

lemma stdPair_apply_left {i j : Fin n} (hij : i ≠ j) (t : ℝ) : stdPair t i j i = t := by
  classical
  simp [stdPair, hij.symm]

/-- `⟨e_i, stdPair t i j⟩ = t`. -/
lemma single_dotProduct_stdPair {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ stdPair t i j = t := by
  rw [single_dotProduct_one, stdPair_apply_left hij]

/-- `stdPair t i j` is a unit vector as soon as `|t| ≤ 1`. -/
lemma dotProduct_self_stdPair {i j : Fin n} (hij : i ≠ j) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    stdPair t i j ⬝ᵥ stdPair t i j = 1 := by
  classical
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hij' : (Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single j (1 : ℝ)) = 0 := by
    rw [single_dotProduct_one]
    simp [hij]
  have hji' : (Pi.single j (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) = 0 := by
    rw [single_dotProduct_one]
    simp [hij.symm]
  simp only [stdPair, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_self_single_one, hij', hji']
  nlinarith [hsq]

/-! ## Unit vectors have inner product in `[-1,1]`

Elementary: `0 ≤ ⟨u ± v, u ± v⟩ = 2 ± 2⟨u,v⟩`. -/

lemma sq_dotProduct_le_one_of_unit {u v : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    (u ⬝ᵥ v) ^ 2 ≤ 1 := by
  have hadd : (0 : ℝ) ≤ (u + v) ⬝ᵥ (u + v) := dotProduct_self_nonneg _
  have hsub : (0 : ℝ) ≤ (u - v) ⬝ᵥ (u - v) := dotProduct_self_nonneg _
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hu, hv, _root_.dotProduct_comm v u] at hadd
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, _root_.dotProduct_comm v u] at hsub
  nlinarith [hadd, hsub]

/-! ## An `O(n)`-invariant kernel is a function of the inner product -/

/-- **Every pair of unit vectors is an orthogonal image of a reference pair.**  With `i ≠ j` and
`t = ⟨x,y⟩`, there is an orthogonal `Q` with `Q e_i = x` and `Q (stdPair t i j) = y`. -/
theorem exists_orthogonal_mulVec_stdPair {x y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q * Qᵀ = 1 ∧ Q *ᵥ (Pi.single i (1 : ℝ)) = x ∧
      Q *ᵥ stdPair (x ⬝ᵥ y) i j = y := by
  refine exists_orthogonal_mulVec_pair hx hy (dotProduct_self_single_one i)
    (dotProduct_self_stdPair hij (sq_dotProduct_le_one_of_unit hx hy)) ?_
  exact single_dotProduct_stdPair hij _

/-- **An `O(n)`-invariant kernel on the unit sphere is a function of the inner product**, with the
function exhibited: `K x y = K e_i (stdPair ⟨x,y⟩ i j)` for `i ≠ j`. This replaces Schur's lemma
and the Funk–Hecke formula in the proof of Eldan–Moshkovitz Lemma 6.2. -/
theorem eq_stdPair_of_invariant {K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hK : ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q * Qᵀ = 1 → ∀ a b,
      a ⬝ᵥ a = 1 → b ⬝ᵥ b = 1 → K (Q *ᵥ a) (Q *ᵥ b) = K a b)
    {x y : Fin n → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) {i j : Fin n} (hij : i ≠ j) :
    K x y = K (Pi.single i (1 : ℝ)) (stdPair (x ⬝ᵥ y) i j) := by
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_orthogonal_mulVec_stdPair hx hy hij
  calc K x y = K (Q *ᵥ (Pi.single i (1 : ℝ))) (Q *ᵥ stdPair (x ⬝ᵥ y) i j) := by rw [hQ1, hQ2]
    _ = K (Pi.single i (1 : ℝ)) (stdPair (x ⬝ᵥ y) i j) :=
      hK Q hQ _ _ (dotProduct_self_single_one i)
        (dotProduct_self_stdPair hij (sq_dotProduct_le_one_of_unit hx hy))

end

end Gaussian
