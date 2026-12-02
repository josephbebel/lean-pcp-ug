import Mathlib

/-!
# Restriction of trace characters

The trace identity behind the restriction of characters in Ellis–Kindler–Lifshitz, *An analogue of
Bonami's lemma for functions on spaces of linear maps* (EKL, §3), from which the Fourier formula for
restrictions follows: on the coset `{ι ∘ A' ∘ π + T}` of a restriction, where `π : V → V ⧸ V₁` and
`ι : W₁ → W`, the character `u_X` factors as `u_X(T)` times a character of `A'` with frequency
`π ∘ X ∘ ι` (`trace_restriction`, `addChar_restriction`). The file also proves that the trace
pairing is nondegenerate (`trace_pairing_surjective`).
-/

noncomputable section
namespace Grassmann.EKL

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- For `π : V → V ⧸ V₁` and `ι : W₁ → W`,
`tr(X (ι A' π + T)) = tr(X T) + tr(π X ι A')`. -/
theorem trace_restriction
    (X : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (A' : (V ⧸ V₁) →ₗ[K] W₁) (T : V →ₗ[K] W) :
    (LinearMap.trace K V) (X.comp
        (W₁.subtype.comp (A'.comp V₁.mkQ) + T)) =
      (LinearMap.trace K V) (X.comp T) +
        (LinearMap.trace K (V ⧸ V₁))
          (((V₁.mkQ.comp X).comp W₁.subtype).comp A') := by
  let B : (V ⧸ V₁) →ₗ[K] V := (X.comp W₁.subtype).comp A'
  have hcyc := LinearMap.trace_comp_comm' (R := K) V₁.mkQ B
  rw [LinearMap.comp_add]
  rw [(LinearMap.trace K V).map_add]
  rw [show X.comp (W₁.subtype.comp (A'.comp V₁.mkQ)) = B.comp V₁.mkQ by
    simp [B, LinearMap.comp_assoc]]
  rw [hcyc]
  simp [B, LinearMap.comp_assoc, add_comm]

/-- Additive-character form of `trace_restriction`:
`ψ(tr(X (ι A' π + T))) = ψ(tr(X T)) · ψ(tr(π X ι A'))`. -/
theorem addChar_restriction
    (ψ : AddChar K ℂ) (X : W →ₗ[K] V) (V₁ : Submodule K V) (W₁ : Submodule K W)
    (A' : (V ⧸ V₁) →ₗ[K] W₁) (T : V →ₗ[K] W) :
    ψ ((LinearMap.trace K V) (X.comp
        (W₁.subtype.comp (A'.comp V₁.mkQ) + T))) =
      ψ ((LinearMap.trace K V) (X.comp T)) *
        ψ ((LinearMap.trace K (V ⧸ V₁))
          (((V₁.mkQ.comp X).comp W₁.subtype).comp A')) := by
  rw [trace_restriction]
  exact ψ.map_add_eq_mul _ _

/-- Nondegeneracy of the trace pairing: for `X ≠ 0` and every `t : K` there is `A` with
`tr(X A) = t`.  This is what makes distinct frequencies give distinct characters. -/
theorem trace_pairing_surjective
    (X : W →ₗ[K] V) (hX : X ≠ 0) (t : K) :
    ∃ A : V →ₗ[K] W, (LinearMap.trace K V) (X.comp A) = t := by
  have hex : ∃ w, X w ≠ 0 := by
    by_contra hn
    apply hX
    ext w
    by_contra hw
    exact hn ⟨w, hw⟩
  obtain ⟨w, hw⟩ := hex
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hw
  refine ⟨(t • φ).smulRight w, ?_⟩
  have hcomp : X.comp ((t • φ).smulRight w) =
      (t • φ).smulRight (X w) := by
    ext v
    simp [LinearMap.smulRight_apply]
  rw [hcomp, LinearMap.trace_smulRight]
  simp [hφ]

end Grassmann.EKL
