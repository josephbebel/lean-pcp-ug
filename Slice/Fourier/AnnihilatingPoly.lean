import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
import Slice.Fourier.EdegDimension
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Annihilating polynomial and spectrum containment

Spectral facts about the Markov operator `P` of the Johnson walk on the slice: the annihilating
polynomial `A = ∏_s (X - λ_s)` (over `s ≤ maxDeg n r`) vanishes at `P`
(`annihilatingPoly_aeval_eq_zero`); the degree projections `π_s = L_s(P)`, with `L_s` the Lagrange
basis polynomials at the eigenvalues, are idempotent and mutually orthogonal, and `P` acts on the
image of `π_s` as multiplication by `λ_s`; and every eigenvalue of `P` is one of the `λ_s`
(`spectrum_subset_eigenvals`, `eigenvalue_in_johnson_spectrum`).

The annihilation proof uses `johnson_eigenvalue_containment` (from `Slice.Fourier.EdegDimension`)
through a transfer to Euclidean space; the containment results at the end of this file are then
rederived from the degree projections.
-/

namespace Slice.Fourier

/-! ## The annihilating polynomial and the degree projections -/

/-- The annihilating polynomial `A = ∏_{s ≤ maxDeg} (X - λ_s)` vanishes at the Markov operator:
`aeval P A = 0`, for `0 < r < n`.

The proof transfers `P` to the symmetric operator `markovOpEuclidean`, expands a vector in its
orthonormal eigenbasis, and uses `johnson_eigenvalue_containment` to place each eigenvalue among
the `λ_s`, where `A` vanishes.

**References**:
- Delsarte, "An Algebraic Approach to Association Schemes" (1973)
- Brouwer, Cohen, Neumaier, "Distance-Regular Graphs" (1989), Chapter 9
-/
lemma annihilatingPoly_aeval_eq_zero (hr : 0 < r) (hrn : r < n) :
    Polynomial.aeval (@markovOpLinear n r _) (annihilatingPoly n r) = 0 := by

  -- The eigenvalues `λ_0, …, λ_maxDeg` are distinct.
  have h_inj : Set.InjOn (eigenval n r) (Finset.range (maxDeg n r + 1) : Set ℕ) := by
    intros s hs t ht h_eq
    by_contra hne
    have hs_le : s ≤ maxDeg n r := by have := Finset.mem_range.mp (Finset.mem_coe.mp hs); omega
    have ht_le : t ≤ maxDeg n r := by have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
    exact lambdaDeg_distinct hr hrn s t hne hs_le ht_le h_eq

  have h_nonempty : (Finset.range (maxDeg n r + 1)).Nonempty := by
    rw [Finset.nonempty_range_iff]; unfold maxDeg; omega

  -- Lagrange completeness: ∑_s L_s = 1
  have h_sum_basis : ∑ s ∈ Finset.range (maxDeg n r + 1), lagrangeProj n r s = 1 := by
    show ∑ s ∈ Finset.range (maxDeg n r + 1),
           Lagrange.basis (Finset.range (maxDeg n r + 1)) (eigenval n r) s = 1
    exact Lagrange.sum_basis h_inj h_nonempty

  -- Taking aeval: ∑_s aeval(L_s) = id
  have h_aeval_sum : ∑ s ∈ Finset.range (maxDeg n r + 1),
      Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) = 1 := by
    calc ∑ s ∈ Finset.range (maxDeg n r + 1),
            Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s)
        = Polynomial.aeval (@markovOpLinear n r _)
            (∑ s ∈ Finset.range (maxDeg n r + 1), lagrangeProj n r s) := by
          induction Finset.range (maxDeg n r + 1) using Finset.induction_on with
          | empty => simp only [Finset.sum_empty, map_zero]
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha, map_add, ih]
      _ = Polynomial.aeval (@markovOpLinear n r _) 1 := by rw [h_sum_basis]
      _ = 1 := by simp only [map_one]

  -- The annihilating polynomial vanishes at each eigenvalue
  have h_A_vanish : ∀ e : ℕ, e ≤ maxDeg n r → Polynomial.eval (eigenval n r e) (annihilatingPoly n r) = 0 :=
    fun e he => annihilatingPoly_eval_zero e he

  -- Transfer to Euclidean space, where `markovOpEuclidean` is symmetric and has an orthonormal
  -- eigenbasis; each of its eigenvalues is some `λ_s` by `johnson_eigenvalue_containment`.
  rw [LinearMap.ext_iff]
  intro f
  simp only [LinearMap.zero_apply]
  rw [aeval_markovOp_transfer]

  have hSymm := markovOpEuclidean_isSymmetric (le_of_lt hrn)

  have hdim : Module.finrank ℝ (SliceEuclidean n r) = Fintype.card (Slice n r) := by
    simp only [SliceEuclidean, finrank_euclideanSpace]

  let basis := hSymm.eigenvectorBasis hdim

  -- `aeval A` vanishes on every eigenbasis vector.
  have h_aeval_zero : Polynomial.aeval (@markovOpEuclidean n r _) (annihilatingPoly n r) = 0 := by
    rw [LinearMap.ext_iff]
    intro v
    have h_v_repr : v = ∑ i, (basis.repr v i) • basis i := (basis.sum_repr v).symm
    rw [h_v_repr, map_sum]
    simp only [LinearMap.map_smul, LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h_eigen := hSymm.hasEigenvector_eigenvectorBasis hdim i
    rw [Module.End.aeval_apply_of_hasEigenvector h_eigen]
    let μ := hSymm.eigenvalues hdim i

    -- It suffices that each eigenvalue `μ` equals some `λ_s`, since `A(λ_s) = 0`.


    suffices h_mu_is_eigenval : ∃ s, s ≤ maxDeg n r ∧ (hSymm.eigenvalues hdim i : ℝ) = eigenval n r s by
      obtain ⟨s, hs_le, hs_eq⟩ := h_mu_is_eigenval
      have h_A_zero := annihilatingPoly_eval_zero s hs_le
      simp only [hs_eq, RCLike.ofReal_real_eq_id, id, h_A_zero, zero_smul, smul_zero]

    -- Transfer the eigenvector to the function space and apply
    -- `johnson_eigenvalue_containment`.
    have h_eucl_eigenval := hSymm.hasEigenvalue_eigenvalues hdim i
    obtain ⟨w_eucl, hw_mem, hw_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h_eucl_eigenval
    have hw_eig : markovOpEuclidean w_eucl = (hSymm.eigenvalues hdim i) • w_eucl :=
      Module.End.mem_eigenspace_iff.mp hw_mem
    let w := fromSliceEuclidean w_eucl
    have hw_ne' : w ≠ 0 := by
      intro hw_zero
      have : w_eucl = toSliceEuclidean w := by simp [w, toSliceEuclidean, fromSliceEuclidean]
      rw [hw_zero] at this; simp [toSliceEuclidean] at this
      exact hw_ne this
    have hw_linear_eig : markovOpLinear w = (hSymm.eigenvalues hdim i : ℝ) • w := by
      have h1 : fromSliceEuclidean (markovOpEuclidean w_eucl) = fromSliceEuclidean ((hSymm.eigenvalues hdim i) • w_eucl) := by
        rw [hw_eig]
      simp only [markovOpEuclidean, LinearMap.coe_mk, AddHom.coe_mk,
        fromSliceEuclidean, toSliceEuclidean, WithLp.ofLp_toLp] at h1
      change markovOpLinear w_eucl.ofLp = (hSymm.eigenvalues hdim i • w_eucl).ofLp
      exact h1
    have hμ_linear : Module.End.HasEigenvalue (@markovOpLinear n r _) (hSymm.eigenvalues hdim i : ℝ) := by
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
      exact ⟨w, Module.End.mem_eigenspace_iff.mpr hw_linear_eig, hw_ne'⟩
    obtain ⟨d, hd_le, hd_eq⟩ := @johnson_eigenvalue_containment n r _ hr hrn (hSymm.eigenvalues hdim i : ℝ) hμ_linear
    use d
    constructor
    · unfold JD maxDeg at *; exact hd_le
    · exact hd_eq

  rw [h_aeval_zero]
  simp only [LinearMap.zero_apply]
  rfl

/-- If a polynomial vanishes on all eigenvalues, then aeval of that polynomial is zero.

**Proof**: Any polynomial p vanishing at all eigenvalues λ_0, ..., λ_{maxDeg} is divisible
by the annihilating polynomial A = ∏_s (X - λ_s). Since aeval(A) = 0, we have aeval(p) = 0.
-/
lemma aeval_vanishes_of_spectrum_zero (p : Polynomial ℝ) (hr : 0 < r) (hrn : r < n)
    (h_vanish : ∀ e : ℕ, e ≤ maxDeg n r → Polynomial.eval (eigenval n r e) p = 0) :
    Polynomial.aeval (@markovOpLinear n r _) p = 0 := by
  -- Divide `p` by the monic polynomial `A`: the remainder `p %ₘ A` vanishes at the `maxDeg + 1`
  -- distinct eigenvalues and has degree `< maxDeg + 1`, so it is zero; hence
  -- `aeval p = aeval A * aeval (p /ₘ A) = 0`.

  let A := annihilatingPoly n r

  have h_monic : A.Monic := Polynomial.monic_prod_X_sub_C (eigenval n r) _

  have h_div : p %ₘ A + A * (p /ₘ A) = p := Polynomial.modByMonic_add_div p A

  -- The remainder vanishes at all eigenvalues.
  have h_rem_vanish : ∀ e : ℕ, e ≤ maxDeg n r → Polynomial.eval (eigenval n r e) (p %ₘ A) = 0 := by
    intro e he
    have hp_e := h_vanish e he
    have hA_e := annihilatingPoly_eval_zero e he
    -- From `p = rem + A * q`: `rem(λ_e) = p(λ_e) - A(λ_e) q(λ_e) = 0`.
    have h_eq : Polynomial.eval (eigenval n r e) (p %ₘ A + A * (p /ₘ A)) = Polynomial.eval (eigenval n r e) p := by
      rw [h_div]
    rw [Polynomial.eval_add, Polynomial.eval_mul, hA_e, zero_mul, add_zero] at h_eq
    rw [h_eq, hp_e]

  -- The eigenvalues are distinct.
  have h_inj : Set.InjOn (eigenval n r) (Finset.range (maxDeg n r + 1) : Set ℕ) := by
    intros s hs t ht h_eq
    by_contra hne
    have hs_le : s ≤ maxDeg n r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp hs); omega
    have ht_le : t ≤ maxDeg n r := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
    exact lambdaDeg_distinct hr hrn s t hne hs_le ht_le h_eq

  -- `p %ₘ A` has degree `< maxDeg + 1` and vanishes at `maxDeg + 1` distinct points, so it is
  -- zero.
  have h_rem_zero : p %ₘ A = 0 := by
    by_cases h_rem_ne : p %ₘ A = 0
    · exact h_rem_ne
    · have h_deg_rem := Polynomial.degree_modByMonic_lt p h_monic
      have h_deg_A : A.natDegree = maxDeg n r + 1 := by
        show (annihilatingPoly n r).natDegree = maxDeg n r + 1
        unfold annihilatingPoly
        rw [Polynomial.natDegree_prod]
        · simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
            mul_one]
        · intro s _
          exact Polynomial.X_sub_C_ne_zero (eigenval n r s)
      let eigenvalSet : Finset ℝ := (Finset.range (maxDeg n r + 1)).image (eigenval n r)
      have h_card : eigenvalSet.card = maxDeg n r + 1 := by
        rw [Finset.card_image_of_injOn]
        · exact Finset.card_range (maxDeg n r + 1)
        · exact h_inj
      have h_vanish_set : ∀ x ∈ eigenvalSet, Polynomial.eval x (p %ₘ A) = 0 := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨e, he_mem, he_eq⟩ := hx
        have he_le : e ≤ maxDeg n r := by
          have := Finset.mem_range.mp he_mem; omega
        rw [← he_eq]
        exact h_rem_vanish e he_le
      have h_deg_rem_nat : (p %ₘ A).natDegree < eigenvalSet.card := by
        rw [h_card]
        by_cases h_zero : p %ₘ A = 0
        · simp [h_zero]
        · have := Polynomial.natDegree_lt_natDegree h_zero
            (h_deg_rem.trans_eq (by rw [Polynomial.degree_eq_natDegree h_monic.ne_zero, h_deg_A]))
          omega
      exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (p %ₘ A) eigenvalSet
        h_vanish_set h_deg_rem_nat

  -- Hence `p = A * (p /ₘ A)`.
  have h_dvd : p = A * (p /ₘ A) := by
    have := h_div
    rw [h_rem_zero, zero_add] at this
    exact this.symm

  have h_A_zero : Polynomial.aeval (markovOpLinear) (annihilatingPoly n r) = 0 :=
    annihilatingPoly_aeval_eq_zero hr hrn
  have h_eq : p = annihilatingPoly n r * (p /ₘ annihilatingPoly n r) := by
    have := h_div; rw [h_rem_zero, zero_add] at this; exact this.symm
  rw [h_eq]
  simp only [map_mul]
  -- The product of linear maps is their composition.
  show (Polynomial.aeval (markovOpLinear) (annihilatingPoly n r)) *
       (Polynomial.aeval (markovOpLinear) (p /ₘ annihilatingPoly n r)) = 0
  rw [h_A_zero, zero_mul]

/-- Degree projections are idempotent: applying π_s twice is the same as once. -/
lemma degreeProj_idempotent (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    degreeProj s (degreeProj s f) = degreeProj s f := by
  -- `L_s² - L_s` vanishes on the spectrum, since `L_s(λ_e) ∈ {0, 1}`; hence it is the zero
  -- operator.
  let L_s := lagrangeProj n r s
  have h_spectrum_zero : ∀ e : ℕ, e ≤ maxDeg n r →
      Polynomial.eval (eigenval n r e) (L_s * L_s - L_s) = 0 := by
    intro e he
    rw [Polynomial.eval_sub, Polynomial.eval_mul]
    unfold eigenval at *
    have heval := lagrangeProj_eval n r s e hr hrn hs he
    rw [heval]
    by_cases heq : s = e
    · simp [heq]
    · simp [heq]
  have h_zero_op := aeval_vanishes_of_spectrum_zero (L_s * L_s - L_s) hr hrn h_spectrum_zero
  have h_eq : Polynomial.aeval (@markovOpLinear n r _) (L_s * L_s) =
              Polynomial.aeval (@markovOpLinear n r _) L_s := by
    have : Polynomial.aeval (@markovOpLinear n r _) (L_s * L_s - L_s) = (0 : ((Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ))) := h_zero_op
    rw [map_sub] at this
    exact sub_eq_zero.mp this
  have h_op : Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_s =
              Polynomial.aeval (@markovOpLinear n r _) L_s := by
    have h_mul : Polynomial.aeval (@markovOpLinear n r _) (L_s * L_s) =
                 Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_s := by
      rw [Polynomial.aeval_mul]
    rw [← h_mul, h_eq]
  have h_final : Polynomial.aeval (@markovOpLinear n r _) L_s (Polynomial.aeval (@markovOpLinear n r _) L_s f) =
                 Polynomial.aeval (@markovOpLinear n r _) L_s f := by
    calc Polynomial.aeval (@markovOpLinear n r _) L_s (Polynomial.aeval (@markovOpLinear n r _) L_s f)
        = (Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_s) f := rfl
      _ = Polynomial.aeval (@markovOpLinear n r _) L_s f := by rw [h_op]
  simp only [degreeProj]
  exact h_final

/-- Cross-projections vanish: π_s(π_t(f)) = 0 when s ≠ t. -/
lemma degreeProj_orthog (hr : 0 < r) (hrn : r < n) (s t : ℕ)
    (hst : s ≠ t) (hs : s ≤ maxDeg n r) (ht : t ≤ maxDeg n r)
    (f : Slice n r → ℝ) :
    degreeProj s (degreeProj t f) = fun _ => 0 := by
  -- `L_s * L_t` vanishes on the spectrum, since at most one of `L_s(λ_e)`, `L_t(λ_e)` is
  -- nonzero; hence it is the zero operator.
  let L_s := lagrangeProj n r s
  let L_t := lagrangeProj n r t

  have h_product_zero := lagrangeProj_product_vanishes hr hrn s t hst hs ht

  have h_aeval_zero : Polynomial.aeval (@markovOpLinear n r _) (L_s * L_t) = 0 :=
    aeval_vanishes_of_spectrum_zero (L_s * L_t) hr hrn h_product_zero

  have h_op : Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_t = 0 := by
    have h_mul : Polynomial.aeval (@markovOpLinear n r _) (L_s * L_t) =
                 Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_t := by
      rw [Polynomial.aeval_mul]
    rw [← h_mul, h_aeval_zero]

  ext S
  simp only [degreeProj]
  calc Polynomial.aeval (@markovOpLinear n r _) L_s (Polynomial.aeval (@markovOpLinear n r _) L_t f) S
      = (Polynomial.aeval (@markovOpLinear n r _) L_s * Polynomial.aeval (@markovOpLinear n r _) L_t) f S := rfl
    _ = (0 : (Slice n r → ℝ) →ₗ[ℝ] (Slice n r → ℝ)) f S := by rw [h_op]
    _ = 0 := by simp only [LinearMap.zero_apply, Pi.zero_apply]

/-- The Markov operator acts as scalar multiplication on each degree space. -/
lemma markovOp_degreeProj (hr : 0 < r) (hrn : r < n) (s : ℕ)
    (hs : s ≤ maxDeg n r) (f : Slice n r → ℝ) :
    markovOp (degreeProj s f) = fun S => eigenval n r s * (degreeProj s f S) := by
  -- `P · L_s(P) = λ_s · L_s(P)`, since `L_s(P)` projects onto the `λ_s`-eigenspace.
  ext S
  simp only [degreeProj]

  -- `X * L_s` and `C(λ_s) * L_s` agree at every eigenvalue.
  have h_poly_agree : ∀ e : ℕ, e ≤ maxDeg n r →
      Polynomial.eval (eigenval n r e) (Polynomial.X * lagrangeProj n r s) =
      Polynomial.eval (eigenval n r e) (Polynomial.C (eigenval n r s) * lagrangeProj n r s) := by
    intro e he
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    unfold eigenval at *
    by_cases h : s = e
    · -- When `s = e`, both sides are `λ_e`.
      have h_lag : Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = 1 := by
        have := lagrangeProj_eval n r s e hr hrn hs he
        simp only [ite_eq_left h] at this
        exact this
      rw [h_lag, h]
    · -- When `s ≠ e`, both sides are `0`.
      have h_lag : Polynomial.eval (lambdaDeg n r e) (lagrangeProj n r s) = 0 := by
        have := lagrangeProj_eval n r s e hr hrn hs he
        simp only [ite_eq_right h] at this
        exact this
      rw [h_lag]
      ring

  -- So `aeval P (X * L_s - C(λ_s) * L_s) = 0` by `aeval_vanishes_of_spectrum_zero`.
  have h_diff_vanish : ∀ e : ℕ, e ≤ maxDeg n r →
      Polynomial.eval (eigenval n r e)
        (Polynomial.X * lagrangeProj n r s - Polynomial.C (eigenval n r s) * lagrangeProj n r s) = 0 := by
    intro e he
    rw [Polynomial.eval_sub, h_poly_agree e he]
    ring

  have h_aeval_diff : Polynomial.aeval (@markovOpLinear n r _)
      (Polynomial.X * lagrangeProj n r s - Polynomial.C (eigenval n r s) * lagrangeProj n r s) = 0 :=
    aeval_vanishes_of_spectrum_zero _ hr hrn h_diff_vanish

  have h_comp : markovOp (Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) f) S =
                Polynomial.aeval (@markovOpLinear n r _) (Polynomial.X * lagrangeProj n r s) f S := by
    rw [Polynomial.aeval_mul, Polynomial.aeval_X]
    rfl

  have h_aeval_eq : Polynomial.aeval (@markovOpLinear n r _) (Polynomial.X * lagrangeProj n r s) =
                    Polynomial.aeval (@markovOpLinear n r _) (Polynomial.C (eigenval n r s) * lagrangeProj n r s) := by
    have h := h_aeval_diff
    rw [map_sub] at h
    exact sub_eq_zero.mp h

  have h_scalar : Polynomial.aeval (@markovOpLinear n r _) (Polynomial.C (eigenval n r s) * lagrangeProj n r s) f S =
                  eigenval n r s * (Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) f S) := by
    rw [Polynomial.aeval_mul, Polynomial.aeval_C]
    rfl

  calc markovOp (Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) f) S
      = Polynomial.aeval (@markovOpLinear n r _) (Polynomial.X * lagrangeProj n r s) f S := h_comp
    _ = Polynomial.aeval (@markovOpLinear n r _) (Polynomial.C (eigenval n r s) * lagrangeProj n r s) f S := by
        rw [h_aeval_eq]
    _ = eigenval n r s * (Polynomial.aeval (@markovOpLinear n r _) (lagrangeProj n r s) f S) := h_scalar

/-- Every eigenvalue `μ` of `markovOpLinear` is one of the Johnson eigenvalues `λ_s`,
`s ≤ maxDeg n r`, for `0 < r < n`.

An eigenvector `v` is the sum of its degree components (`degreeProj_complete`), and
`P(π_s v) = λ_s · π_s v`. Applying `π_{s₀}` to `P v = μ v` for a nonzero component `π_{s₀} v`
gives `μ = λ_{s₀}`.
-/
lemma spectrum_subset_eigenvals (hr : 0 < r) (hrn : r < n) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (@markovOpLinear n r _) μ) :
    ∃ s : ℕ, s ≤ maxDeg n r ∧ μ = eigenval n r s := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ

  -- `v` is the sum of its degree components.
  have v_decomp := degreeProj_complete hr hrn v

  have hv_eigen : markovOpLinear v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem

  have h_proj_eigen : ∀ s : ℕ, degreeProj s (μ • v) = μ • degreeProj s v := by
    intro s
    simp only [degreeProj, map_smul]

  have h_proj_markov : ∀ s : ℕ, s ≤ maxDeg n r →
      markovOpLinear (degreeProj s v) = fun S => eigenval n r s * degreeProj s v S := by
    intro s hs
    exact markovOp_degreeProj hr hrn s hs v

  -- Some degree component is nonzero, since `v ≠ 0`.
  have h_exists_nonzero : ∃ s₀ ∈ Finset.range (maxDeg n r + 1), degreeProj s₀ v ≠ 0 := by
    by_contra h_all_zero'
    push Not at h_all_zero'
    have : v = 0 := by
      conv_lhs => rw [v_decomp]
      ext S
      simp only [Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro s hs
      exact congrFun (h_all_zero' s hs) S
    exact hv_ne this

  obtain ⟨s₀, hs₀_range, hs₀_ne⟩ := h_exists_nonzero
  have hs₀_le : s₀ ≤ maxDeg n r := by
    have := Finset.mem_range.mp hs₀_range
    omega

  use s₀, hs₀_le

  -- `π_{s₀}(P v) = π_{s₀}(μ v) = μ π_{s₀} v`.
  have eq1 : degreeProj s₀ (markovOpLinear v) = μ • degreeProj s₀ v := by
    rw [hv_eigen, h_proj_eigen]

  -- `π_{s₀}(P v) = P(π_{s₀} v) = λ_{s₀} π_{s₀} v`, since `π_{s₀}` commutes with `P`.
  have eq2 : degreeProj s₀ (markovOpLinear v) = fun S => eigenval n r s₀ * degreeProj s₀ v S := by
    rw [degreeProj_commutes_markovOpLinear]
    exact h_proj_markov s₀ hs₀_le

  have h_eq_smul : μ • degreeProj s₀ v = fun S => eigenval n r s₀ * degreeProj s₀ v S := by
    rw [← eq1, eq2]

  have h_exists_S : ∃ S : Slice n r, degreeProj s₀ v S ≠ 0 := by
    by_contra h_all_S_zero
    push Not at h_all_S_zero
    exact hs₀_ne (funext h_all_S_zero)

  obtain ⟨S, hS_ne⟩ := h_exists_S
  have h_at_S : μ * degreeProj s₀ v S = eigenval n r s₀ * degreeProj s₀ v S := by
    have := congrFun h_eq_smul S
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this

  exact mul_right_cancel₀ hS_ne h_at_S

/-! ## Eigenvalue containment

Every eigenvalue of the Markov operator of the Johnson walk is one of the `λ_s`, derived from
`spectrum_subset_eigenvals`.
-/

/-- **Johnson scheme eigenvalue containment.**
Every eigenvalue `μ` of `markovOpEuclidean` (the Markov operator of the Johnson walk on Euclidean
space) is one of the Johnson eigenvalues `λ_s`, `s ≤ maxDeg n r`, for `0 < r < n`.

The proof transfers an eigenvector to the function space via `fromSliceEuclidean`, where it is an
eigenvector of `markovOpLinear`, and applies `spectrum_subset_eigenvals`.

**References**:
- Delsarte, "An Algebraic Approach to Association Schemes" (1973)
- Brouwer-Cohen-Neumaier, "Distance-Regular Graphs" (1989), Chapter 9
-/
lemma eigenvalue_in_johnson_spectrum (hr : 0 < r) (hrn : r < n) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (@markovOpEuclidean n r _) μ) :
    ∃ s : ℕ, s ≤ maxDeg n r ∧ μ = eigenval n r s := by
  -- `markovOpEuclidean = toSliceEuclidean ∘ markovOpLinear ∘ fromSliceEuclidean`, so
  -- `fromSliceEuclidean v` is an eigenvector of `markovOpLinear` with eigenvalue `μ`.

  obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
  have hv_eigen : markovOpEuclidean v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem

  let w := fromSliceEuclidean v

  have hw_ne : w ≠ 0 := by
    intro hw_zero
    have : v = toSliceEuclidean w := by simp [w, toSliceEuclidean, fromSliceEuclidean]
    rw [hw_zero] at this
    simp [toSliceEuclidean] at this
    exact hv_ne this

  have hw_eigen : markovOpLinear w = μ • w := by
    have h1 : fromSliceEuclidean (markovOpEuclidean v) = fromSliceEuclidean (μ • v) := by
      rw [hv_eigen]
    have h_lhs : fromSliceEuclidean (markovOpEuclidean v) = markovOpLinear w := by
      simp only [markovOpEuclidean, ]
      simp only [fromSliceEuclidean, toSliceEuclidean]
      rfl
    have h_rhs : fromSliceEuclidean (μ • v) = μ • w := by
      simp only [fromSliceEuclidean]
      rfl
    rw [h_lhs, h_rhs] at h1
    exact h1

  have hμ_linear : Module.End.HasEigenvalue (@markovOpLinear n r _) μ := by
    rw [Module.End.hasEigenvalue_iff]
    rw [Submodule.ne_bot_iff]
    use w
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      exact hw_eigen
    · exact hw_ne

  exact spectrum_subset_eigenvals hr hrn μ hμ_linear

/-- The annihilating polynomial `A = ∏_s (X - λ_s)` vanishes at `markovOpEuclidean`, for
`0 < r < n`.

`markovOpEuclidean` is symmetric, so it has an orthonormal eigenbasis. For each basis vector `v`
with eigenvalue `μ`, `eigenvalue_in_johnson_spectrum` gives `μ = λ_s` for some `s`, so
`aeval A v = A(μ) v = 0` (`Module.End.aeval_apply_of_hasEigenvector`).
-/
lemma annihilatingPoly_aeval_euclidean_eq_zero (hr : 0 < r) (hrn : r < n) :
    Polynomial.aeval (@markovOpEuclidean n r _) (annihilatingPoly n r) = 0 := by
  have hSymm := markovOpEuclidean_isSymmetric (le_of_lt hrn)
  have hdim : Module.finrank ℝ (SliceEuclidean n r) = Fintype.card (Slice n r) := by
    simp only [SliceEuclidean, finrank_euclideanSpace]
  let basis := hSymm.eigenvectorBasis hdim
  rw [LinearMap.ext_iff]
  intro v
  -- Expand `v` in the eigenbasis.
  have h_v_repr : v = ∑ i, (basis.repr v i) • basis i := (basis.sum_repr v).symm
  rw [h_v_repr, map_sum]
  simp only [LinearMap.map_smul, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h_eigen := hSymm.hasEigenvector_eigenvectorBasis hdim i
  rw [Module.End.aeval_apply_of_hasEigenvector h_eigen]
  -- The eigenvalue is some `λ_s`, where `A` vanishes.
  have h_eigenval := hSymm.hasEigenvalue_eigenvalues hdim i
  obtain ⟨s, hs_le, hs_eq⟩ := eigenvalue_in_johnson_spectrum hr hrn _ h_eigenval
  have h_A_zero : Polynomial.eval (eigenval n r s) (annihilatingPoly n r) = 0 :=
    annihilatingPoly_eval_zero s hs_le
  rw [hs_eq, h_A_zero, zero_smul, smul_zero]


end Slice.Fourier
