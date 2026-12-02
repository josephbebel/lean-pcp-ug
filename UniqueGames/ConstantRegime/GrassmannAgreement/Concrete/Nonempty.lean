import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.Regularity

/-!
# Nonempty concrete Grassmann fibers

This file supplies the finite-dimensional nonemptiness facts needed by the concrete
high-consistency descent: feasible Grassmannians are nonempty, every `k`-patch has an `r`-face
when `r ≤ k`, and every `r`-face extends to a `k`-patch when `k` is feasible in the ambient space.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

section CoordinateSubspaces

variable (𝔽 : Type*) [Field 𝔽]

/-- The coordinate `k`-subspace of `𝔽^m`, spanned by the first `k` basis vectors. -/
def coordinateGrassmannSubspace
    (m k : ℕ) (hk : k ≤ m) :
    GrassmannSubspace 𝔽 (Fin m → 𝔽) k where
  carrier := Pi.spanSubset 𝔽 (coordinateIndexSet m k hk)
  finrank_eq := by
    rw [Pi.dim_spanSubset]
    exact coordinateIndexSet_ncard m k hk

end CoordinateSubspaces

section GrassmannNonempty

variable {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- A finite-dimensional vector space has a `k`-dimensional Grassmann subspace whenever feasible. -/
theorem nonempty_grassmannSubspace_of_le_finrank
    [FiniteDimensional 𝔽 V] {k : ℕ} (hk : k ≤ Module.finrank 𝔽 V) :
    Nonempty (GrassmannSubspace 𝔽 V k) := by
  let m := Module.finrank 𝔽 V
  let E : (Fin m → 𝔽) ≃ₗ[𝔽] V :=
    LinearEquiv.ofFinrankEq _ _ (by simp [m])
  exact ⟨grassmannSubspaceCongr E k (coordinateGrassmannSubspace 𝔽 m k hk)⟩

/-- Feasible coordinate-space Grassmannians are nonempty over any field. -/
theorem coordinate_grassmannSubspace_nonempty_of_le
    (𝔽 : Type*) [Field 𝔽] (m k : ℕ) (hk : k ≤ m) :
    Nonempty (GrassmannSubspace 𝔽 (Fin m → 𝔽) k) :=
  ⟨coordinateGrassmannSubspace 𝔽 m k hk⟩

/-- Every feasible lower-dimensional face exists under a fixed patch. -/
theorem grassmannFaceUnder_nonempty_of_le
    [FiniteDimensional 𝔽 V] {r k : ℕ}
    (W : GrassmannSubspace 𝔽 V k) (hrk : r ≤ k) :
    Nonempty (GrassmannFaceUnder 𝔽 V (r := r) W) := by
  have : FiniteDimensional 𝔽 (W : Submodule 𝔽 V) :=
    FiniteDimensional.of_injective
      (Submodule.subtype (W : Submodule 𝔽 V))
      (show Function.Injective (Submodule.subtype (W : Submodule 𝔽 V)) from Subtype.val_injective)
  rcases nonempty_grassmannSubspace_of_le_finrank
      (𝔽 := 𝔽) (V := (W : Submodule 𝔽 V)) (k := r)
      (by simpa [W.finrank_eq] using hrk) with
    ⟨S⟩
  exact ⟨(grassmannFaceUnderEquivSubtype 𝔽 V W).symm S⟩

/-- Every feasible `r`-face extends to a `k`-patch. -/
theorem grassmannPatchOver_nonempty_of_le
    [FiniteDimensional 𝔽 V] {r k : ℕ}
    (S : GrassmannSubspace 𝔽 V r) (hrk : r ≤ k)
    (hkdim : k ≤ Module.finrank 𝔽 V) :
    Nonempty (GrassmannPatchOver 𝔽 V (k := k) S) := by
  have : FiniteDimensional 𝔽 (V ⧸ (S : Submodule 𝔽 V)) :=
    FiniteDimensional.of_surjective
      (Submodule.mkQ (S : Submodule 𝔽 V))
      (Submodule.mkQ_surjective (S : Submodule 𝔽 V))
  have hq : k - r ≤ Module.finrank 𝔽 (V ⧸ (S : Submodule 𝔽 V)) := by
    have hsum := Submodule.finrank_quotient_add_finrank (S : Submodule 𝔽 V)
    rw [S.finrank_eq] at hsum
    omega
  rcases nonempty_grassmannSubspace_of_le_finrank
      (𝔽 := 𝔽) (V := V ⧸ (S : Submodule 𝔽 V)) (k := k - r) hq with
    ⟨T⟩
  exact ⟨(grassmannPatchOverEquivQuotient hrk S).symm T⟩

end GrassmannNonempty

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
