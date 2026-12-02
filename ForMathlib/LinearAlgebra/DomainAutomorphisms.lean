import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-!
# Domain automorphisms for linear maps

Maps with the same range differ by a change of domain coordinates. An automorphism
of a subspace extends to one preserving every subspace that contains it.
-/

namespace ForMathlib

open scoped Classical

noncomputable section

/-- Two maps from a finite-dimensional domain with the same image differ by an invertible
change of domain coordinates, including when the image has deficient rank. -/
theorem exists_domainEquiv_of_range_eq {K E F : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] (f g : E →ₗ[K] F)
    (hr : LinearMap.range f = LinearMap.range g) :
    ∃ a : E ≃ₗ[K] E, ∀ x, f (a x) = g x := by
  classical
  obtain ⟨Cf, hCf⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Cg, hCg⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  let ef := f.kerComplementEquivRange hCf.symm
  let eg := g.kerComplementEquivRange hCg.symm
  let ec := eg.trans ((LinearEquiv.ofEq _ _ hr.symm).trans ef.symm)
  have hk : Module.finrank K (LinearMap.ker g) = Module.finrank K (LinearMap.ker f) := by
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    rw [hr] at hf
    omega
  let ek := LinearEquiv.ofFinrankEq (LinearMap.ker g) (LinearMap.ker f) hk
  let df := Cf.prodEquivOfIsCompl (LinearMap.ker f) hCf.symm
  let dg := Cg.prodEquivOfIsCompl (LinearMap.ker g) hCg.symm
  refine ⟨dg.symm.trans ((LinearEquiv.prodCongr ec ek).trans df), ?_⟩
  intro x
  obtain ⟨⟨c, k⟩, rfl⟩ := dg.surjective x
  have hec : f (ec c : E) = g (c : E) := by
    have h := ef.apply_symm_apply ((LinearEquiv.ofEq _ _ hr.symm) (eg c))
    exact congrArg Subtype.val h
  simp [LinearEquiv.trans_apply, df, dg, map_add, hec, LinearMap.map_coe_ker]

/-- If `f, g : E → F` have the same range, then for every `U ≤ E` and `Q ≤ F` the number of
automorphisms `h` of `E` with `(f ∘ h)(U) = Q` equals the number with `(g ∘ h)(U) = Q`. -/
theorem card_image_eq_of_range_eq {K E F : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F] [Fintype (E ≃ₗ[K] E)]
    (f g : E →ₗ[K] F) (hr : LinearMap.range f = LinearMap.range g)
    (U : Submodule K E) (Q : Submodule K F) :
    (Finset.univ.filter (fun h : E ≃ₗ[K] E => U.map (f.comp h.toLinearMap) = Q)).card
      = (Finset.univ.filter (fun h : E ≃ₗ[K] E => U.map (g.comp h.toLinearMap) = Q)).card := by
  classical
  obtain ⟨a, ha⟩ := exists_domainEquiv_of_range_eq f g hr
  have hcomp (h : E ≃ₗ[K] E) :
      f.comp (h.trans a).toLinearMap = g.comp h.toLinearMap := by
    ext x
    exact ha (h x)
  refine Finset.card_nbij' (fun h : E ≃ₗ[K] E => h.trans a.symm)
    (fun h : E ≃ₗ[K] E => h.trans a) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have hh' := hcomp (h.trans a.symm)
    have hc : (h.trans a.symm).trans a = h := by ext x; simp
    rw [hc] at hh'
    rw [← hh']
    exact hh
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [hcomp]
    exact hh
  · intro h _
    ext x
    simp
  · intro h _
    ext x
    simp

/-- Every automorphism `h` of a subspace `U ≤ E` extends to an automorphism `g` of `E` that
agrees with `h` on `U` and maps every subspace `W ⊇ U` onto itself. -/
theorem exists_prefixPreserving_extension {K E : Type*} [DivisionRing K]
    [AddCommGroup E] [Module K E] (U : Submodule K E) (h : U ≃ₗ[K] U) :
    ∃ g : E ≃ₗ[K] E, (∀ u : U, g u = (h u : E)) ∧
      ∀ W : Submodule K E, U ≤ W → W.map g.toLinearMap = W := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let d := U.prodEquivOfIsCompl C hC
  let g := d.symm.trans ((LinearEquiv.prodCongr h (LinearEquiv.refl K C)).trans d)
  have hmove (x : E) : g x - x ∈ U := by
    obtain ⟨⟨u, c⟩, rfl⟩ := d.surjective x
    simp only [g, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    change ((h u : E) + (c : E)) - ((u : E) + (c : E)) ∈ U
    convert U.sub_mem (h u).property u.property using 1; abel
  have hmaps (W : Submodule K E) (hUW : U ≤ W) (x : E) (hx : x ∈ W) : g x ∈ W := by
    have h := W.add_mem (hUW (hmove x)) hx
    rwa [sub_add_cancel] at h
  refine ⟨g, ?_, ?_⟩
  · intro u
    simp [g, d, LinearEquiv.trans_apply]
  · intro W hUW
    apply le_antisymm
    · rintro x ⟨v, hv, rfl⟩
      exact hmaps W hUW v hv
    · intro x hx
      refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      have h := hUW (hmove (g.symm x))
      rw [g.apply_symm_apply] at h
      have h' := W.sub_mem hx h
      rwa [sub_sub_cancel] at h'

end

end ForMathlib
