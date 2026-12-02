import UniqueGames.ConstantRegime.GrassmannAgreement.Concrete.F2Counting
import UniqueGames.GrassmannAgreement.Concrete.Incidence
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Concrete Grassmann regularity facts

This file records the first transitivity/regularity inputs needed to instantiate the
regular-incidence swap for concrete Grassmann samplers.  The main theorem here proves that the
number of `r`-faces under a `k`-patch is independent of the patch, by transporting faces through a
linear equivalence between the two carrier subspaces.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

section Transport

variable {𝔽 V V' : Type*} [Field 𝔽]
  [AddCommGroup V] [Module 𝔽 V] [AddCommGroup V'] [Module 𝔽 V']

/-- Transport Grassmann subspaces across a linear equivalence. -/
noncomputable def grassmannSubspaceCongr (e : V ≃ₗ[𝔽] V') (r : ℕ) :
    GrassmannSubspace 𝔽 V r ≃ GrassmannSubspace 𝔽 V' r where
  toFun S :=
    { carrier := (S : Submodule 𝔽 V).map (e : V →ₗ[𝔽] V')
      finrank_eq := by
        rw [LinearEquiv.finrank_map_eq e, S.finrank_eq] }
  invFun S :=
    { carrier := (S : Submodule 𝔽 V').map (e.symm : V' →ₗ[𝔽] V)
      finrank_eq := by
        rw [LinearEquiv.finrank_map_eq e.symm, S.finrank_eq] }
  left_inv S := by
    apply GrassmannSubspace.ext
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_map.mp hx with ⟨y, hy, hxy⟩
      rcases Submodule.mem_map.mp hy with ⟨z, hz, hyz⟩
      have hxz : x = z := by
        rw [← hxy, ← hyz]
        simp
      rwa [hxz]
    · intro hx
      rw [Submodule.mem_map]
      refine ⟨e x, ?_, by simp⟩
      rw [Submodule.mem_map]
      exact ⟨x, hx, rfl⟩
  right_inv S := by
    apply GrassmannSubspace.ext
    ext x
    constructor
    · intro hx
      rcases Submodule.mem_map.mp hx with ⟨y, hy, hxy⟩
      rcases Submodule.mem_map.mp hy with ⟨z, hz, hyz⟩
      have hxz : x = z := by
        rw [← hxy, ← hyz]
        simp
      rwa [hxz]
    · intro hx
      rw [Submodule.mem_map]
      refine ⟨e.symm x, ?_, by simp⟩
      rw [Submodule.mem_map]
      exact ⟨x, hx, rfl⟩

end Transport

section FaceUnderRegularity

variable {𝔽 V V' : Type*} [Field 𝔽]
  [AddCommGroup V] [Module 𝔽 V] [AddCommGroup V'] [Module 𝔽 V']

/--
The number of `r`-faces under two `k`-patches is the same whenever the carrier subspaces are
linearly equivalent.  The proof removes the ambient containment proof by passing to the subtype
carrier, then transports the resulting Grassmannian.
-/
theorem grassmannFaceUnder_card_eq_of_linearEquiv {r k : ℕ}
    (W : GrassmannSubspace 𝔽 V k) (W' : GrassmannSubspace 𝔽 V' k)
    [Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    [Fintype (GrassmannFaceUnder 𝔽 V' (r := r) W')]
    (e : (W : Submodule 𝔽 V) ≃ₗ[𝔽] (W' : Submodule 𝔽 V')) :
    Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W) =
      Fintype.card (GrassmannFaceUnder 𝔽 V' (r := r) W') := by
  classical
  exact Fintype.card_congr <|
    (grassmannFaceUnderEquivSubtype 𝔽 V W).trans <|
      (grassmannSubspaceCongr e r).trans
        (grassmannFaceUnderEquivSubtype 𝔽 V' W').symm

/--
For a finite-dimensional ambient vector space, the face-under fiber cardinality is independent of
the `k`-patch.  This is the concrete `hUnder` regularity input for the Grassmann incidence swap.
-/
theorem grassmannFaceUnder_card_constant_of_finiteDimensional
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V] {r k : ℕ}
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    (W₀ : GrassmannSubspace 𝔽 V k) :
    ∀ W : GrassmannSubspace 𝔽 V k,
      Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W) =
        Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W₀) := by
  intro W
  have : FiniteDimensional 𝔽 (W : Submodule 𝔽 V) :=
    FiniteDimensional.of_injective
      (Submodule.subtype (W : Submodule 𝔽 V))
      (show Function.Injective (Submodule.subtype (W : Submodule 𝔽 V)) from Subtype.val_injective)
  have : FiniteDimensional 𝔽 (W₀ : Submodule 𝔽 V) :=
    FiniteDimensional.of_injective
      (Submodule.subtype (W₀ : Submodule 𝔽 V))
      (show Function.Injective (Submodule.subtype (W₀ : Submodule 𝔽 V)) from Subtype.val_injective)
  let e : (W : Submodule 𝔽 V) ≃ₗ[𝔽] (W₀ : Submodule 𝔽 V) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [W.finrank_eq, W₀.finrank_eq])
  exact grassmannFaceUnder_card_eq_of_linearEquiv W W₀ e

end FaceUnderRegularity

section PatchOverRegularity

variable {𝔽 V V' : Type*} [Field 𝔽]
  [AddCommGroup V] [Module 𝔽 V] [AddCommGroup V'] [Module 𝔽 V']

lemma grassmannPatchOver_map_mkQ_finrank
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    (S : GrassmannSubspace 𝔽 V r) (P : GrassmannPatchOver 𝔽 V (k := k) S) :
    Module.finrank 𝔽
      ((P.1 : Submodule 𝔽 V).map (Submodule.mkQ (S : Submodule 𝔽 V))) = k - r := by
  let f : (P.1 : Submodule 𝔽 V) →ₗ[𝔽] V ⧸ (S : Submodule 𝔽 V) :=
    (Submodule.mkQ (S : Submodule 𝔽 V)).comp
      (Submodule.subtype (P.1 : Submodule 𝔽 V))
  have hrange :
      LinearMap.range f =
        (P.1 : Submodule 𝔽 V).map (Submodule.mkQ (S : Submodule 𝔽 V)) := by
    ext x
    constructor
    · intro hx
      rcases LinearMap.mem_range.mp hx with ⟨y, hy⟩
      exact ⟨y.1, y.2, hy⟩
    · intro hx
      rcases Submodule.mem_map.mp hx with ⟨y, hyP, hy⟩
      exact LinearMap.mem_range.mpr ⟨⟨y, hyP⟩, hy⟩
  have hker :
      LinearMap.ker f =
        Submodule.comap (Submodule.subtype (P.1 : Submodule 𝔽 V)) (S : Submodule 𝔽 V) := by
    ext x
    change Submodule.Quotient.mk (x : V) = 0 ↔ (x : V) ∈ (S : Submodule 𝔽 V)
    rw [Submodule.Quotient.mk_eq_zero]
  have hker_rank : Module.finrank 𝔽 (LinearMap.ker f) = r := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe P.2).finrank_eq.trans S.finrank_eq
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_rank, P.1.finrank_eq] at hsum
  omega

lemma grassmannPatchOver_comap_mkQ_finrank
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    (S : GrassmannSubspace 𝔽 V r)
    (T : GrassmannSubspace 𝔽 (V ⧸ (S : Submodule 𝔽 V)) (k - r)) :
    Module.finrank 𝔽
      (Submodule.comap (Submodule.mkQ (S : Submodule 𝔽 V))
        (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))) = k := by
  let C : Submodule 𝔽 V :=
    Submodule.comap (Submodule.mkQ (S : Submodule 𝔽 V))
      (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
  have : FiniteDimensional 𝔽 C :=
    FiniteDimensional.of_injective
      (Submodule.subtype C)
      (show Function.Injective (Submodule.subtype C) from Subtype.val_injective)
  let f : C →ₗ[𝔽] V ⧸ (S : Submodule 𝔽 V) :=
    (Submodule.mkQ (S : Submodule 𝔽 V)).comp (Submodule.subtype C)
  have hrange : LinearMap.range f = (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V))) := by
    ext x
    constructor
    · intro hx
      rcases LinearMap.mem_range.mp hx with ⟨y, hy⟩
      rw [← hy]
      exact y.2
    · intro hx
      rcases Submodule.mkQ_surjective (S : Submodule 𝔽 V) x with ⟨y, hy⟩
      refine LinearMap.mem_range.mpr ⟨⟨y, ?_⟩, hy⟩
      change Submodule.mkQ (S : Submodule 𝔽 V) y ∈
        (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
      rw [hy]
      exact hx
  have hS_le_C : (S : Submodule 𝔽 V) ≤ C :=
    Submodule.le_comap_mkQ (S : Submodule 𝔽 V)
      (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
  have hker :
      LinearMap.ker f =
        Submodule.comap (Submodule.subtype C) (S : Submodule 𝔽 V) := by
    ext x
    change Submodule.Quotient.mk (x : V) = 0 ↔ (x : V) ∈ (S : Submodule 𝔽 V)
    rw [Submodule.Quotient.mk_eq_zero]
  have hker_rank : Module.finrank 𝔽 (LinearMap.ker f) = r := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hS_le_C).finrank_eq.trans S.finrank_eq
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_rank, T.finrank_eq] at hsum
  change Module.finrank 𝔽 C = k
  omega

/--
Patches over a fixed face are the same as `(k - r)`-subspaces of the quotient by that face.
-/
noncomputable def grassmannPatchOverEquivQuotient
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    (S : GrassmannSubspace 𝔽 V r) :
    GrassmannPatchOver 𝔽 V (k := k) S ≃
      GrassmannSubspace 𝔽 (V ⧸ (S : Submodule 𝔽 V)) (k - r) where
  toFun P :=
    { carrier := (P.1 : Submodule 𝔽 V).map (Submodule.mkQ (S : Submodule 𝔽 V))
      finrank_eq := grassmannPatchOver_map_mkQ_finrank hrk S P }
  invFun T :=
    ⟨
      { carrier := Submodule.comap (Submodule.mkQ (S : Submodule 𝔽 V))
          (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
        finrank_eq := grassmannPatchOver_comap_mkQ_finrank hrk S T },
      Submodule.le_comap_mkQ (S : Submodule 𝔽 V)
        (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
    ⟩
  left_inv P := by
    apply Subtype.ext
    apply GrassmannSubspace.ext
    change
      Submodule.comap (Submodule.mkQ (S : Submodule 𝔽 V))
        (Submodule.map (Submodule.mkQ (S : Submodule 𝔽 V)) (P.1 : Submodule 𝔽 V)) =
        (P.1 : Submodule 𝔽 V)
    rw [Submodule.comap_map_mkQ, sup_of_le_right P.2]
  right_inv T := by
    apply GrassmannSubspace.ext
    change
      Submodule.map (Submodule.mkQ (S : Submodule 𝔽 V))
        (Submodule.comap (Submodule.mkQ (S : Submodule 𝔽 V))
          (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))) =
        (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))
    exact Submodule.map_comap_eq_of_surjective
      (Submodule.mkQ_surjective (S : Submodule 𝔽 V))
      (T : Submodule 𝔽 (V ⧸ (S : Submodule 𝔽 V)))

/--
Patch-over fiber cardinalities are preserved by a linear equivalence between the corresponding
quotients.
-/
theorem grassmannPatchOver_card_eq_of_quotientLinearEquiv
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 V'] {r k : ℕ} (hrk : r ≤ k)
    (S : GrassmannSubspace 𝔽 V r) (S' : GrassmannSubspace 𝔽 V' r)
    [Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [Fintype (GrassmannPatchOver 𝔽 V' (k := k) S')]
    (e :
      (V ⧸ (S : Submodule 𝔽 V)) ≃ₗ[𝔽]
        V' ⧸ (S' : Submodule 𝔽 V')) :
    Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S) =
      Fintype.card (GrassmannPatchOver 𝔽 V' (k := k) S') := by
  classical
  exact Fintype.card_congr <|
    (grassmannPatchOverEquivQuotient hrk S).trans <|
      (grassmannSubspaceCongr e (k - r)).trans
        (grassmannPatchOverEquivQuotient hrk S').symm

/--
For a finite-dimensional ambient vector space, the patch-over fiber cardinality is independent of
the `r`-face.  This is the concrete `hOver` regularity input for the Grassmann incidence swap.
-/
theorem grassmannPatchOver_card_constant_of_finiteDimensional
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    (S₀ : GrassmannSubspace 𝔽 V r) :
    ∀ S : GrassmannSubspace 𝔽 V r,
      Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S) =
        Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S₀) := by
  intro S
  have : FiniteDimensional 𝔽 (V ⧸ (S : Submodule 𝔽 V)) :=
    FiniteDimensional.of_surjective
      (Submodule.mkQ (S : Submodule 𝔽 V))
      (Submodule.mkQ_surjective (S : Submodule 𝔽 V))
  have : FiniteDimensional 𝔽 (V ⧸ (S₀ : Submodule 𝔽 V)) :=
    FiniteDimensional.of_surjective
      (Submodule.mkQ (S₀ : Submodule 𝔽 V))
      (Submodule.mkQ_surjective (S₀ : Submodule 𝔽 V))
  have hquot :
      Module.finrank 𝔽 (V ⧸ (S : Submodule 𝔽 V)) =
        Module.finrank 𝔽 (V ⧸ (S₀ : Submodule 𝔽 V)) := by
    have hS := Submodule.finrank_quotient_add_finrank (S : Submodule 𝔽 V)
    have hS₀ := Submodule.finrank_quotient_add_finrank (S₀ : Submodule 𝔽 V)
    rw [S.finrank_eq] at hS
    rw [S₀.finrank_eq] at hS₀
    omega
  let e :
      (V ⧸ (S : Submodule 𝔽 V)) ≃ₗ[𝔽]
        V ⧸ (S₀ : Submodule 𝔽 V) :=
    LinearEquiv.ofFinrankEq _ _ hquot
  exact grassmannPatchOver_card_eq_of_quotientLinearEquiv hrk S S₀ e

end PatchOverRegularity

section IncidenceRegularity

variable (𝔽 V : Type*) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/--
Concrete Grassmann incidence swap in a finite-dimensional ambient space, with the two base
subspaces supplying the finite nonempty fibers whose cardinalities define the uniform constants.
-/
theorem grassmann_incidence_swap_of_finiteDimensional
    [FiniteDimensional 𝔽 V] {r k : ℕ} (hrk : r ≤ k)
    [Fintype (GrassmannSubspace 𝔽 V r)]
    [Fintype (GrassmannSubspace 𝔽 V k)]
    [∀ S : GrassmannSubspace 𝔽 V r, Fintype (GrassmannPatchOver 𝔽 V (k := k) S)]
    [∀ W : GrassmannSubspace 𝔽 V k, Fintype (GrassmannFaceUnder 𝔽 V (r := r) W)]
    (S₀ : GrassmannSubspace 𝔽 V r) (W₀ : GrassmannSubspace 𝔽 V k)
    (F :
      ∀ S : GrassmannSubspace 𝔽 V r,
        GrassmannPatchOver 𝔽 V (k := k) S → ℝ) :
    Probability.avg (fun S : GrassmannSubspace 𝔽 V r =>
      Probability.avg (fun W : GrassmannPatchOver 𝔽 V (k := k) S =>
        F S W))
    =
    Probability.avg (fun W : GrassmannSubspace 𝔽 V k =>
      Probability.avg (fun S : GrassmannFaceUnder 𝔽 V (r := r) W =>
        F S.1 ⟨W, S.2⟩)) := by
  exact grassmann_incidence_swap_of_regular 𝔽 V
    (Fintype.card (GrassmannPatchOver 𝔽 V (k := k) S₀))
    (Fintype.card (GrassmannFaceUnder 𝔽 V (r := r) W₀))
    (grassmannPatchOver_card_constant_of_finiteDimensional hrk S₀)
    (grassmannFaceUnder_card_constant_of_finiteDimensional W₀)
    F

end IncidenceRegularity

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
