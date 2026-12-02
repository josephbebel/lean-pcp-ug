import Mathlib

/-!
# The inner-readout linear equivalence of a frame

Let `v₁, …, v_p ∈ F^q` be linearly independent, spanning a subspace `W`, and let `j₀` be a
coordinate axis with `e_{j₀} ∉ W`. Then the projection of `W` onto the remaining coordinates is
injective. This file packages that fact as a linear equivalence. It is used in the proof of
Lemma 7.3 of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, where a
subspace is parametrised by an arbitrary frame (`indexOfFrameBase frame base`) rather than by
coordinate axes: reading the parametrised point on the coordinates other than `j₀` is then a
linear change of variables, and the local polynomial is pulled back along its inverse.

## Main results

* `innerReadout_injective`: if `∑ᵢ xᵢ • vᵢ` vanishes on every axis `j ≠ j₀`, then `x = 0`.
* `innerReadoutLinearMap`, `innerReadoutEquiv`: the map `x ↦ (a ↦ (∑ᵢ xᵢ • vᵢ)(e a))` for an
  index type `ι` enumerating the axes `j ≠ j₀`, and its promotion to an `F`-linear equivalence
  when `|ι| = p` (injectivity plus `finrank (Fin p → F) = p = finrank (ι → F)`).
* `innerReadoutEquiv_apply`: the value of the equivalence.
-/

namespace PCP.FiniteLinearAlgebra

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] {p q : ℕ}

/-- **Inner-readout injectivity.** If the combination `∑ᵢ xᵢ • vᵢ` of linearly independent
vectors `v` spanning `W` vanishes on every coordinate `j ≠ j₀`, where `e_{j₀} ∉ W` (`hj₀`), then
`x = 0`. Geometrically: projecting `W` onto the coordinates other than a `W`-transverse axis is
injective. -/
theorem innerReadout_injective
    (v : Fin p → (Fin q → F)) (hv : LinearIndependent F v)
    (j₀ : Fin q) (hj₀ : Pi.single j₀ (1 : F) ∉ Submodule.span F (Set.range v))
    (x : Fin p → F)
    (hx : ∀ j : Fin q, j ≠ j₀ → (∑ i, x i • v i) j = 0) :
    x = 0 := by
  classical
  set w := ∑ i, x i • v i with hw
  have hwmem : w ∈ Submodule.span F (Set.range v) := by
    rw [hw]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  by_cases hwj0 : w j₀ = 0
  · -- `w` vanishes everywhere, so `x = 0` by `F`-independence
    have hw0 : (∑ i, x i • v i) = 0 := by
      rw [← hw]
      funext j
      by_cases hj : j = j₀
      · rw [hj]; exact hwj0
      · exact hx j hj
    funext i
    exact Fintype.linearIndependent_iff.mp hv x hw0 i
  · -- else `eⱼ₀ = (w j₀)⁻¹ • w ∈ W`, contradicting `hj₀`
    exfalso
    apply hj₀
    have hsingle : Pi.single j₀ (1 : F) = (w j₀)⁻¹ • w := by
      funext j
      by_cases hj : j = j₀
      · subst hj; rw [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hwj0]
      · rw [Pi.single_eq_of_ne hj, Pi.smul_apply, hx j hj, smul_zero]
    rw [hsingle]
    exact Submodule.smul_mem _ _ hwmem

/-- The **inner-readout linear map** `x ↦ (a ↦ (∑ᵢ xᵢ • vᵢ)(e a))`: the combination of the
frame `v` with coefficients `x`, read on the coordinates enumerated by `e : ι → Fin q`. -/
def innerReadoutLinearMap (v : Fin p → (Fin q → F))
    {ι : Type*} [Fintype ι] (e : ι → Fin q) :
    (Fin p → F) →ₗ[F] (ι → F) :=
  LinearMap.pi (fun a => LinearMap.proj (e a) ∘ₗ Fintype.linearCombination F v)

@[simp]
theorem innerReadoutLinearMap_apply (v : Fin p → (Fin q → F))
    {ι : Type*} [Fintype ι] (e : ι → Fin q) (x : Fin p → F) (a : ι) :
    innerReadoutLinearMap v e x a = (∑ i, x i • v i) (e a) := by
  simp [innerReadoutLinearMap, Fintype.linearCombination]

/-- The inner-readout map is injective when `e` enumerates *every* non-transverse
axis (`he`): a kernel element vanishes on all `j ≠ j₀`, so `innerReadout_injective`
forces it to be `0`. -/
theorem innerReadoutLinearMap_injective
    (v : Fin p → (Fin q → F)) (hv : LinearIndependent F v)
    (j₀ : Fin q) (hj₀ : Pi.single j₀ (1 : F) ∉ Submodule.span F (Set.range v))
    {ι : Type*} [Fintype ι] (e : ι → Fin q)
    (he : ∀ j : Fin q, j ≠ j₀ → ∃ a, e a = j) :
    Function.Injective (innerReadoutLinearMap v e) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  refine innerReadout_injective v hv j₀ hj₀ x (fun j hj => ?_)
  obtain ⟨a, rfl⟩ := he j hj
  have hxa := congrFun hx a
  rwa [innerReadoutLinearMap_apply] at hxa

/-- **The inner-readout linear equivalence.** For linearly independent `v` spanning `W`, a
coordinate axis `j₀` with `e_{j₀} ∉ W`, and `e : ι → Fin q` hitting every axis `j ≠ j₀` (`he`)
with `|ι| = p` (`hcard`), the inner readout is an `F`-linear equivalence
`(Fin p → F) ≃ₗ[F] (ι → F)`: injective by `innerReadoutLinearMap_injective`, surjective by the
equal-dimension count. -/
def innerReadoutEquiv
    (v : Fin p → (Fin q → F)) (hv : LinearIndependent F v)
    (j₀ : Fin q) (hj₀ : Pi.single j₀ (1 : F) ∉ Submodule.span F (Set.range v))
    {ι : Type*} [Fintype ι] (e : ι → Fin q)
    (he : ∀ j : Fin q, j ≠ j₀ → ∃ a, e a = j) (hcard : Fintype.card ι = p) :
    (Fin p → F) ≃ₗ[F] (ι → F) :=
  LinearMap.linearEquivOfInjective (innerReadoutLinearMap v e)
    (innerReadoutLinearMap_injective v hv j₀ hj₀ e he)
    (by rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, hcard])

@[simp]
theorem innerReadoutEquiv_apply
    (v : Fin p → (Fin q → F)) (hv : LinearIndependent F v)
    (j₀ : Fin q) (hj₀ : Pi.single j₀ (1 : F) ∉ Submodule.span F (Set.range v))
    {ι : Type*} [Fintype ι] (e : ι → Fin q)
    (he : ∀ j : Fin q, j ≠ j₀ → ∃ a, e a = j) (hcard : Fintype.card ι = p)
    (x : Fin p → F) (a : ι) :
    innerReadoutEquiv v hv j₀ hj₀ e he hcard x a = (∑ i, x i • v i) (e a) := by
  rw [innerReadoutEquiv, LinearMap.linearEquivOfInjective_apply, innerReadoutLinearMap_apply]

end

end PCP.FiniteLinearAlgebra
