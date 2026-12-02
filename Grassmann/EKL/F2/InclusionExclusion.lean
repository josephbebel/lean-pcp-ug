import Grassmann.EKL.F2.Support
import Grassmann.EKL.F2.SubspaceCounting
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Inclusion–exclusion for the F₂ terms

This file proves the identity behind Lemma 5.4 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's
lemma for functions on spaces of linear maps* (EKL): the sum of `f̂(Y) f̂(Z)` over the pairs
`(Y, Z) ∈ 𝓕₂(X)` equals a signed combination, over subspaces `P ≤ range X` and `H ≥ ker X`, of the
Fourier coefficients at `X` of `(L_P L_H f)²` (`f2_signed_aggregate`). The paper's integer
coefficients `a_{i,j}` are expressed through the Möbius function of the subspace lattice
(`f2Alpha`). -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance f2FintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance f2FintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance f2FiniteFrequency : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective
local instance f2FintypeFrequency : Fintype (W →ₗ[K] V) := Fintype.ofFinite _


/-- The inclusion–exclusion coefficient `α(P, H) = [P = ⊥ ∧ H = ⊤] - μ(⊥, P) μ(H, ⊤)`, with `μ` the
Möbius function of the subspace lattices of `V` and `W`. It plays the role of the paper's
`a_{i,j}` in the proof of EKL Lemma 5.4. -/
def f2Alpha (P : Submodule K V) (H : Submodule K W) : ℂ :=
  (if P = ⊥ ∧ H = ⊤ then 1 else 0) -
    ((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ) *
      ((IncidenceAlgebra.mu ℤ) H ⊤ : ℂ)

lemma f2MuBot (P' : Submodule K V) :
    ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
      ((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ) =
      if P' = ⊥ then 1 else 0 := by
  have hIcc : Finset.Icc (⊥ : Submodule K V) P' =
      Finset.univ.filter (fun P : Submodule K V => P ≤ P') := by
    ext P
    simp
  rw [← hIcc]
  have h := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ)
    (⊥ : Submodule K V) P'
  norm_cast at h ⊢
  simpa [eq_comm] using h

lemma f2MuTop (H' : Submodule K W) :
    ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
      ((IncidenceAlgebra.mu ℤ) H ⊤ : ℂ) =
      if H' = ⊤ then 1 else 0 := by
  have hIcc : Finset.Icc H' (⊤ : Submodule K W) =
      Finset.univ.filter (fun H : Submodule K W => H' ≤ H) := by
    ext H
    simp
  rw [← hIcc]
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := ℤ) H' (⊤ : Submodule K W)
  norm_cast at h ⊢

/-- Möbius cancellation: `∑_{P ≤ P'} ∑_{H ≥ H'} α(P, H) = 1 - [P' = ⊥ ∧ H' = ⊤]`, the indicator
that `P' ≠ ⊥` or `H' ≠ ⊤`. -/
lemma f2Alpha_sum (P' : Submodule K V) (H' : Submodule K W) :
    ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
      ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H), f2Alpha P H =
      1 - (if P' = ⊥ ∧ H' = ⊤ then 1 else 0) := by
  unfold f2Alpha
  have hfirstInner (P : Submodule K V) :
      ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
        (if P = ⊥ ∧ H = ⊤ then (1 : ℂ) else 0) = if P = ⊥ then 1 else 0 := by
    by_cases hP : P = ⊥
    · subst P
      rw [Finset.sum_eq_single ⊤]
      · simp
      · intro H hH hHtop
        simp [hHtop]
      · simp
    · simp only [if_neg hP]
      apply Finset.sum_eq_zero
      intro H hH
      simp [hP]
  have hfirst :
      ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
          (if P = ⊥ ∧ H = ⊤ then (1 : ℂ) else 0) = 1 := by
    calc
      _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
            (if P = ⊥ then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro P hP
        simpa using hfirstInner P
      _ = 1 := by simp
  have hsecond :
      ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
          ((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ) *
            ((IncidenceAlgebra.mu ℤ) H ⊤ : ℂ) =
        (if P' = ⊥ then 1 else 0) * (if H' = ⊤ then 1 else 0) := by
    calc
      _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
            ((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ) *
              (∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
                ((IncidenceAlgebra.mu ℤ) H ⊤ : ℂ)) := by
        apply Finset.sum_congr rfl
        intro P hP
        rw [Finset.mul_sum]
      _ = _ := by
        rw [f2MuTop]
        rw [← Finset.sum_mul, f2MuBot]
  have hsplit :
      (∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ P'),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => H' ≤ H),
          ((if P = ⊥ ∧ H = ⊤ then 1 else 0) -
            ((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ) *
              ((IncidenceAlgebra.mu ℤ) H ⊤ : ℂ))) =
        1 - (if P' = ⊥ then 1 else 0) * (if H' = ⊤ then 1 else 0) := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hfirst, hsecond]
  rw [hsplit]
  by_cases hp : P' = ⊥ <;> by_cases hh : H' = ⊤ <;> simp [hp, hh]

/-- `(Y, Z)` lies in `𝓕₂(X)` (EKL §5), up to the condition `Y + Z = X`:
`range X ⊓ range Y ⊓ range Z ≠ ⊥` or `ker X ⊔ ker Y ⊔ ker Z ≠ ⊤`. -/
def f2Predicate (X Y Z : W →ₗ[K] V) : Prop :=
  LinearMap.range X ⊓ LinearMap.range Y ⊓ LinearMap.range Z ≠ ⊥ ∨
    LinearMap.ker X ⊔ LinearMap.ker Y ⊔ LinearMap.ker Z ≠ ⊤

/-- The pointwise inclusion–exclusion identity: summing `α(P, H)` over the `P ≤ range X`,
`H ≥ ker X` that lie below `range Y`, `range Z` and above `ker Y`, `ker Z` gives the indicator
of `f2Predicate X Y Z`. -/
lemma f2Alpha_incidence (X Y Z : W →ₗ[K] V) :
    ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ LinearMap.range X),
      ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => LinearMap.ker X ≤ H),
        f2Alpha P H *
          (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then (1 : ℂ) else 0) *
          (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then (1 : ℂ) else 0) =
      if f2Predicate X Y Z then (1 : ℂ) else 0 := by
  classical
  let P' : Submodule K V :=
    LinearMap.range X ⊓ LinearMap.range Y ⊓ LinearMap.range Z
  let H' : Submodule K W :=
    LinearMap.ker X ⊔ LinearMap.ker Y ⊔ LinearMap.ker Z
  have hinner (P : Submodule K V) :
      (∑ H ∈ Finset.univ.filter (fun H : Submodule K W => LinearMap.ker X ≤ H),
        f2Alpha P H *
          (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then (1 : ℂ) else 0) *
          (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then (1 : ℂ) else 0)) =
        if P ≤ LinearMap.range Y ∧ P ≤ LinearMap.range Z then
          ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H ∧ LinearMap.ker Y ≤ H ∧ LinearMap.ker Z ≤ H),
            f2Alpha P H
        else 0 := by
    by_cases hPY : P ≤ LinearMap.range Y
    · by_cases hPZ : P ≤ LinearMap.range Z
      · simp only [hPY, hPZ, true_and, and_true, if_true, mul_one]
        simp only [mul_ite, mul_one, mul_zero]
        simp_rw [← ite_and]
        rw [← Finset.sum_filter]
        simp only [Finset.filter_filter]
        have hHfilters :
            Finset.univ.filter (fun H : Submodule K W =>
              LinearMap.ker X ≤ H ∧ LinearMap.ker Z ≤ H ∧ LinearMap.ker Y ≤ H) =
            Finset.univ.filter (fun H : Submodule K W =>
              LinearMap.ker X ≤ H ∧ LinearMap.ker Y ≤ H ∧ LinearMap.ker Z ≤ H) := by
          ext H
          simp [and_assoc, and_left_comm, and_comm]
        rw [hHfilters]
      · simp [hPZ]
    · simp [hPY]
  simp_rw [hinner]
  rw [Finset.sum_filter]
  simp_rw [← ite_and]
  rw [← Finset.sum_filter]
  have hfiltersP :
      Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X ∧ P ≤ LinearMap.range Y ∧ P ≤ LinearMap.range Z) =
        Finset.univ.filter (fun P : Submodule K V => P ≤ P') := by
    ext P
    simp [P', and_assoc, and_left_comm, and_comm]
  have hfiltersH :
      Finset.univ.filter (fun H : Submodule K W =>
          LinearMap.ker X ≤ H ∧ LinearMap.ker Y ≤ H ∧ LinearMap.ker Z ≤ H) =
        Finset.univ.filter (fun H : Submodule K W => H' ≤ H) := by
    ext H
    simp [H', and_assoc, and_left_comm, and_comm]
  rw [hfiltersP, hfiltersH]
  rw [f2Alpha_sum]
  by_cases hp : P' = ⊥ <;> by_cases hh : H' = ⊤ <;>
    simp [f2Predicate, P', H', hp, hh]

lemma f2_pair_reindex
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (X : W →ₗ[K] V) :
    (∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V,
      if Y + Z = X ∧ f2Predicate X Y Z then
        semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f Z else 0) =
      ∑ Y : W →ₗ[K] V,
        if f2Predicate X Y (X - Y) then
          semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0 := by
  apply Finset.sum_congr rfl
  intro Y hY
  rw [Finset.sum_eq_single (X - Y)]
  · have hsum : Y + (X - Y) = X := by abel
    by_cases hp : f2Predicate X Y (X - Y) <;> simp [hsum, hp]
  · intro Z hZ hZX
    have hsum : Y + Z ≠ X := by
      intro he
      apply hZX
      calc
        Z = (Y + Z) - Y := by abel
        _ = X - Y := by rw [he]
    simp [hsum]
  · simp

lemma f2Alpha_incidence_weighted (X Y Z : W →ₗ[K] V) (a b : ℂ) :
    ∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ LinearMap.range X),
      ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => LinearMap.ker X ≤ H),
        f2Alpha P H *
          (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then a else 0) *
          (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then b else 0) =
      if f2Predicate X Y Z then a * b else 0 := by
  have hterm (P : Submodule K V) (H : Submodule K W) :
      f2Alpha P H *
          (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then a else 0) *
          (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then b else 0) =
        a * b * (f2Alpha P H *
          (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then (1 : ℂ) else 0) *
          (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then (1 : ℂ) else 0)) := by
    by_cases hY : P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H <;>
      by_cases hZ : P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H <;>
      simp [hY, hZ] <;> ring
  calc
    _ = a * b *
        (∑ P ∈ Finset.univ.filter (fun P : Submodule K V => P ≤ LinearMap.range X),
          ∑ H ∈ Finset.univ.filter (fun H : Submodule K W => LinearMap.ker X ≤ H),
            f2Alpha P H *
              (if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then (1 : ℂ) else 0) *
              (if P ≤ LinearMap.range Z ∧ LinearMap.ker Z ≤ H then (1 : ℂ) else 0)) := by
      simp_rw [hterm]
      rw [Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
    _ = a * b * (if f2Predicate X Y Z then (1 : ℂ) else 0) := by
      rw [f2Alpha_incidence]
    _ = if f2Predicate X Y Z then a * b else 0 := by
      by_cases h : f2Predicate X Y Z <;> simp [h]

/-- The signed `𝓕₂` aggregate (the identity in the proof of EKL Lemma 5.4):
`∑_{(Y,Z) ∈ 𝓕₂(X)} f̂(Y) f̂(Z) = ∑_{P ≤ range X} ∑_{H ≥ ker X} α(P, H) · ((L_P L_H f)²)^(X)`. -/
theorem f2_signed_aggregate
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (f : (V →ₗ[K] W) → ℂ)
    (X : W →ₗ[K] V) :
    (∑ Y : W →ₗ[K] V, ∑ Z : W →ₗ[K] V,
      if Y + Z = X ∧ f2Predicate X Y Z then
        semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f Z else 0) =
      ∑ P ∈ Finset.univ.filter
          (fun P : Submodule K V => P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter
            (fun H : Submodule K W => LinearMap.ker X ≤ H),
          f2Alpha P H *
            semanticCoeff ψ hψ
              (fun A =>
                laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                  laplacianV ψ hψ P (laplacianW ψ hψ H f) A) X := by
  classical
  let T : Submodule K V → Submodule K W → (W →ₗ[K] V) → ℂ :=
    fun P H Y => f2Alpha P H *
      ((if P ≤ LinearMap.range Y ∧ LinearMap.ker Y ≤ H then
          semanticCoeff ψ hψ f Y else 0) *
        (if P ≤ LinearMap.range (X - Y) ∧
            LinearMap.ker (X - Y) ≤ H then
          semanticCoeff ψ hψ f (X - Y) else 0))
  rw [f2_pair_reindex ψ hψ f X]
  simp_rw [semanticCoeff_doubleLaplacian_square]
  simp_rw [Finset.mul_sum]
  change (∑ Y : W →ₗ[K] V,
      if f2Predicate X Y (X - Y) then
        semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0) =
    ∑ P ∈ Finset.univ.filter
        (fun P : Submodule K V => P ≤ LinearMap.range X),
      ∑ H ∈ Finset.univ.filter
          (fun H : Submodule K W => LinearMap.ker X ≤ H),
        ∑ Y : W →ₗ[K] V, T P H Y
  have hreorder :
      (∑ P ∈ Finset.univ.filter
          (fun P : Submodule K V => P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter
            (fun H : Submodule K W => LinearMap.ker X ≤ H),
          ∑ Y : W →ₗ[K] V, T P H Y) =
        ∑ Y : W →ₗ[K] V,
          ∑ H ∈ Finset.univ.filter
              (fun H : Submodule K W => LinearMap.ker X ≤ H),
            ∑ P ∈ Finset.univ.filter
                (fun P : Submodule K V => P ≤ LinearMap.range X), T P H Y := by
    calc
      _ = ∑ P ∈ Finset.univ.filter
            (fun P : Submodule K V => P ≤ LinearMap.range X),
          ∑ Y : W →ₗ[K] V,
            ∑ H ∈ Finset.univ.filter
                (fun H : Submodule K W => LinearMap.ker X ≤ H), T P H Y := by
        apply Finset.sum_congr rfl
        intro P hP
        rw [Finset.sum_comm]
      _ = ∑ Y : W →ₗ[K] V,
          ∑ P ∈ Finset.univ.filter
              (fun P : Submodule K V => P ≤ LinearMap.range X),
            ∑ H ∈ Finset.univ.filter
                (fun H : Submodule K W => LinearMap.ker X ≤ H), T P H Y := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro Y hY
        rw [Finset.sum_comm]
  rw [hreorder]
  apply Finset.sum_congr rfl
  intro Y hY
  rw [Finset.sum_comm]
  change (if f2Predicate X Y (X - Y) then
      semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0) =
    ∑ P ∈ Finset.univ.filter
        (fun P : Submodule K V => P ≤ LinearMap.range X),
      ∑ H ∈ Finset.univ.filter
          (fun H : Submodule K W => LinearMap.ker X ≤ H), T P H Y
  dsimp [T]
  simp_rw [← mul_assoc]
  exact (f2Alpha_incidence_weighted X Y (X - Y)
    (semanticCoeff ψ hψ f Y) (semanticCoeff ψ hψ f (X - Y))).symm

end Grassmann.EKL
