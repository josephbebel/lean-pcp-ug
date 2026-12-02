import Grassmann.EKL.Switching.FourthMoment
import Grassmann.EKL.CompositionBounds
import Grassmann.EKL.Derivative.XFibre

/-!
# Degree cutoffs for nested derivatives

In the induction on the degree of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for
functions on spaces of linear maps* (EKL), a hybrid derivative `hybridDerivative ψ hψ P Q T f`
followed by an `X`-derivative lowers the degree of `f` by `rank X + dim P + codim Q`. This file
proves the resulting vanishing of Fourier coefficients (`xDerivative_hybrid_degree_cutoff`) and the
vanishing of the nested derivative itself when that shift exceeds the degree of `f`
(`xDerivative_hybrid_low_degree`).
-/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance cutoffFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance cutoffFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance cutoffFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance cutoffFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance cutoffFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance cutoffFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance cutoffFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance cutoffFintypeMap (P : Submodule K V) (Q : Submodule K W) :
  Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _

/-- If `f` has degree at most `d` (all coefficients `semanticCoeff ψ hψ f Y` with `rank Y > d`
vanish), then the coefficient at `Z` of the nested derivative `xDerivative ψ hψ X 0
(hybridDerivative ψ hψ P Q T f)` vanishes whenever `d < rank Z + rank X + dim P + codim Q`. The
proof combines the degree shifts `hybridDerivative_degree_shift` and `xDerivative_degree_shift`. -/
theorem xDerivative_hybrid_degree_cutoff
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ f Y = 0)
    (Z : (LinearMap.ker X) →ₗ[K]
      ((V ⧸ P) ⧸ LinearMap.range X))
    (hZ : d < Module.finrank K (LinearMap.range Z) +
      Module.finrank K (LinearMap.range X) +
      (Module.finrank K P + (Module.finrank K W - Module.finrank K Q))) :
    semanticCoeff ψ hψ
      (xDerivative ψ hψ X 0
        (hybridDerivative ψ hψ P Q T f)) Z = 0 := by
  let n := Module.finrank K (LinearMap.range Z)
  let r := Module.finrank K (LinearMap.range X)
  let s := Module.finrank K P + (Module.finrank K W - Module.finrank K Q)
  have hlevel : semanticLevel ψ hψ (n + r + s) f = 0 := by
    funext A
    unfold semanticLevel
    apply Finset.sum_eq_zero
    intro Y hY
    have hy := (Finset.mem_filter.mp hY).2
    rw [hdeg Y]
    · simp
    · omega
  have hhyb : hybridDerivative ψ hψ P Q T
      (semanticLevel ψ hψ (n + r + s) f) =
      semanticLevel ψ hψ (n + r)
        (hybridDerivative ψ hψ P Q T f) := by
    rw [show n + r + s = (n + r) + s by omega]
    exact hybridDerivative_degree_shift ψ hψ f P Q T (n + r)
  have hxh : xDerivative ψ hψ X 0
      (semanticLevel ψ hψ (n + r)
        (hybridDerivative ψ hψ P Q T f)) =
      semanticLevel ψ hψ n
        (xDerivative ψ hψ X 0
          (hybridDerivative ψ hψ P Q T f)) := by
    exact xDerivative_degree_shift ψ hψ X 0
      (hybridDerivative ψ hψ P Q T f) n
  have hzero : semanticLevel ψ hψ n
      (xDerivative ψ hψ X 0
        (hybridDerivative ψ hψ P Q T f)) = 0 := by
    rw [← hxh, ← hhyb, hlevel]
    have hx0 : xDerivative ψ hψ X 0
        (0 : ((V ⧸ P) →ₗ[K] Q) → ℂ) = 0 := by
      funext A
      simp [xDerivative, semanticCoeff]
    have hh0 : hybridDerivative ψ hψ P Q T
        (0 : (V →ₗ[K] W) → ℂ) = 0 := by
      funext A
      simp [hybridDerivative, semanticCoeff]
    rw [hh0, hx0]
  have hc := congrArg (fun g => semanticCoeff ψ hψ g Z) hzero
  rw [semanticCoeff_semanticLevel] at hc
  simpa [n, semanticCoeff] using hc

/-- If `f` has degree at most `d` and `d < rank X + dim P + codim Q`, the nested derivative
`xDerivative ψ hψ X 0 (hybridDerivative ψ hψ P Q T f)` is identically zero. -/
theorem xDerivative_hybrid_low_degree
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (P : Submodule K V) (Q : Submodule K W)
    (X : Q →ₗ[K] (V ⧸ P)) (T : V →ₗ[K] W)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) →
        semanticCoeff ψ hψ f Y = 0)
    (hsize : d < Module.finrank K (LinearMap.range X) +
      (Module.finrank K P + (Module.finrank K W - Module.finrank K Q))) :
    xDerivative ψ hψ X 0
      (hybridDerivative ψ hψ P Q T f) = 0 := by
  let b := traceCharBasis (K := K)
    (V := (V ⧸ P) ⧸ LinearMap.range X)
    (W := LinearMap.ker X) ψ hψ
  apply b.repr.injective
  apply Finsupp.ext
  intro Z
  change semanticCoeff ψ hψ
      (xDerivative ψ hψ X 0
        (hybridDerivative ψ hψ P Q T f)) Z =
    semanticCoeff ψ hψ 0 Z
  apply Eq.trans (xDerivative_hybrid_degree_cutoff ψ hψ P Q X T f d
    hdeg Z (by omega))
  simp [semanticCoeff]

end Grassmann.EKL
