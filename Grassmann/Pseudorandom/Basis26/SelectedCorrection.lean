import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Correcting a vector against a selected sub-family of a basis

For a basis `b`, an injective selection `f : S → ι` and a vector `x`,

`selectedCorrection b f x = x - ∑ s, b.repr x (f s) • b (f s)`

has zero `b`-coordinate on every selected index (`selectedCorrection_repr_eq_zero`), and every
functional vanishing on the selected basis vectors takes the same value on it as on `x`.

This is used for the selected first-row family of Step 3 of Section 5.5 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). That
family consists of basis-(26) vectors together with one further row of `M₁` (the final
`GammaBar` row, for the `u` variables `u_{Γ̄}` outside the `A₁₂` pivots `Γ`, which is not a
basis-(26) vector) and this row can have nonzero basis-(26) coordinates on the selected
vectors. Subtracting them gives the Kronecker property required by
`Basis26.RoutingData.exists_physicalFirstRow_display`. The correction is made on the family,
so that the readout functionals remain the basis-(26) coordinate functionals.
-/

noncomputable section

namespace Grassmann.Pseudorandom

/-- The vector `x - ∑ s, b.repr x (f s) • b (f s)`: `x` minus its components along the selected
sub-family `b ∘ f` of the basis `b`. -/
noncomputable def selectedCorrection
    {ι K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    (b : Module.Basis ι K M) (f : S → ι) (x : M) : M :=
  x - ∑ s : S, b.repr x (f s) • b (f s)

/-- For injective `f`, the corrected vector has zero coordinate on every selected index. -/
theorem selectedCorrection_repr_eq_zero
    {ι K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    [DecidableEq ι] [DecidableEq S]
    (b : Module.Basis ι K M) (f : S → ι) (hf : Function.Injective f)
    (x : M) (s : S) :
    b.repr (selectedCorrection b f x) (f s) = 0 := by
  classical
  have hsum :
      b.repr (∑ t : S, b.repr x (f t) • b (f t)) (f s) = b.repr x (f s) := by
    rw [map_sum]
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ t : S,
        (b.repr (b.repr x (f t) • b (f t))) (f s) =
          if t = s then b.repr x (f s) else 0 := by
      intro t
      rw [map_smul, Finsupp.smul_apply, b.repr_self_apply]
      by_cases ht : t = s
      · subst ht
        simp
      · have hne : f t ≠ f s := fun h => ht (hf h)
        simp [hne, ht]
    rw [Finset.sum_congr rfl (fun t _ => hterm t)]
    simp
  rw [selectedCorrection, map_sub, Finsupp.sub_apply, hsum, sub_self]

/-- A functional vanishing on every selected basis atom does not see the
correction. -/
theorem map_selectedCorrection
    {ι K M N S : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Fintype S]
    (b : Module.Basis ι K M) (f : S → ι) (x : M)
    (φ : M →ₗ[K] N) (hφ : ∀ s : S, φ (b (f s)) = 0) :
    φ (selectedCorrection b f x) = φ x := by
  rw [selectedCorrection, map_sub, map_sum]
  have hzero : ∀ s : S, φ (b.repr x (f s) • b (f s)) = 0 := by
    intro s
    rw [map_smul, hφ s, smul_zero]
  rw [Finset.sum_congr rfl (fun s _ => hzero s)]
  simp

/-- If `x` already has zero coordinate on every selected index, the correction is the identity.
This is the case for the form-(18) ambient basis, where the `GammaBar` row is a pure-left (`u`)
combination and the selected indices are private static (read only by the `M₁` factor of
`Term₁` in (30)) or live (Fourier-expanded in §7). -/
theorem selectedCorrection_eq_self
    {ι K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    (b : Module.Basis ι K M) (f : S → ι) (x : M)
    (h : ∀ s : S, b.repr x (f s) = 0) :
    selectedCorrection b f x = x := by
  simp [selectedCorrection, h]

/-- Reindexing the ambient basis just reindexes the selected family: correcting
against `b.reindex e ∘ f` is correcting against `b ∘ (e.symm ∘ f)`.  This is used for
`migratedForm18Basis = basis26.reindex form18ToBasis26Index.symm`. -/
theorem selectedCorrection_reindex
    {ι ι' K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    (b : Module.Basis ι K M) (e : ι ≃ ι') (f : S → ι') (x : M) :
    selectedCorrection (b.reindex e) f x =
      selectedCorrection b (fun s => e.symm (f s)) x := by
  simp [selectedCorrection]

/-- Correcting against two families that agree pointwise is the same
correction. -/
theorem selectedCorrection_congr
    {ι K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    (b : Module.Basis ι K M) {f g : S → ι} (h : ∀ s, f s = g s) (x : M) :
    selectedCorrection b f x = selectedCorrection b g x := by
  simp [selectedCorrection, funext h]

/-- The correction stays inside any submodule containing `x` and the selected
basis atoms. -/
theorem selectedCorrection_mem
    {ι K M S : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype S]
    (b : Module.Basis ι K M) (f : S → ι) (x : M)
    (p : Submodule K M) (hx : x ∈ p) (hb : ∀ s : S, b (f s) ∈ p) :
    selectedCorrection b f x ∈ p := by
  refine Submodule.sub_mem p hx (Submodule.sum_mem p ?_)
  intro s _
  exact Submodule.smul_mem p _ (hb s)

end Grassmann.Pseudorandom
