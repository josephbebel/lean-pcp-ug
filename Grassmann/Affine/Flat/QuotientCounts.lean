import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Grassmann.Affine.Flat.Carrier

/-!
# Quotient forms of affine-Grassmann counts

In `Grassmann.Affine.Flat.Carrier` an affine flat (`CarrierAffFlat`) is a linear direction
together with a coset of it, and the flats containing a fixed flat are counted by a bijection with
the directions containing its direction (`LinFlat.Above`). This file identifies those counts with
Gaussian binomials of a quotient space: the `h`-dimensional directions containing a
`t`-dimensional subspace `W` correspond to the `(h - t)`-dimensional subspaces of `V ⧸ W`
(`LinFlat.aboveEquivQuotient`).

Consequences: the number of `h`-flats containing a `t`-flat is the same for every `t`-flat
(`CarrierAffFlat.card_containing_eq_card_containing`), and the number of `t`-flats through a point
inside an `h`-flat is the same for every point-flat incidence
(`CarrierAffFlat.card_coresInThrough_eq_card_coresInThrough`). Gaussian binomials are also shown
to depend only on the dimension of the ambient space.
-/

namespace Grassmann.Affine

noncomputable section

namespace LinFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

section Transport

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]

/-- Transport linear flats across a linear equivalence. -/
def equivOfLinearEquiv (e : V₁ ≃ₗ[K] V₂) (d : ℕ) :
    LinFlat K V₁ d ≃ LinFlat K V₂ d where
  toFun F :=
    { carrier := F.carrier.map (e : V₁ →ₗ[K] V₂)
      finrank_eq := by
        rw [LinearEquiv.finrank_map_eq e, F.finrank_eq] }
  invFun F :=
    { carrier := F.carrier.map (e.symm : V₂ →ₗ[K] V₁)
      finrank_eq := by
        rw [LinearEquiv.finrank_map_eq e.symm, F.finrank_eq] }
  left_inv F := by
    apply LinFlat.ext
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
  right_inv F := by
    apply LinFlat.ext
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

theorem card_eq_of_linearEquiv [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ₗ[K] V₂) (d : ℕ) :
    Fintype.card (LinFlat K V₁ d) = Fintype.card (LinFlat K V₂ d) :=
  Fintype.card_congr (equivOfLinearEquiv e d)

theorem gaussianBinom_eq_of_linearEquiv [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ₗ[K] V₂) (d : ℕ) :
    gaussianBinom K V₁ d = gaussianBinom K V₂ d :=
  card_eq_of_linearEquiv e d

end Transport

section Finrank

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
variable [FiniteDimensional K V₁] [FiniteDimensional K V₂]

theorem gaussianBinom_eq_of_finrank_eq [Fintype V₁] [Fintype V₂]
    (h : Module.finrank K V₁ = Module.finrank K V₂) (d : ℕ) :
    gaussianBinom K V₁ d = gaussianBinom K V₂ d :=
  gaussianBinom_eq_of_linearEquiv (LinearEquiv.ofFinrankEq V₁ V₂ h) d

end Finrank

/-- The quotient map restricted to a containing direction. -/
def aboveQuotientMap {t h : ℕ} (W : LinFlat K V t) (H : Above W h) :
    H.1.carrier →ₗ[K] V ⧸ W.carrier :=
  W.carrier.mkQ.comp H.1.carrier.subtype

omit [FiniteDimensional K V] in
theorem aboveQuotientMap_ker {t h : ℕ} (W : LinFlat K V t) (H : Above W h) :
    LinearMap.ker (aboveQuotientMap W H) =
      W.carrier.comap H.1.carrier.subtype := by
  ext x
  simp [aboveQuotientMap]

omit [FiniteDimensional K V] in
theorem finrank_ker_aboveQuotientMap {t h : ℕ} (W : LinFlat K V t) (H : Above W h) :
    Module.finrank K (LinearMap.ker (aboveQuotientMap W H)) = t := by
  rw [aboveQuotientMap_ker]
  have hfin :=
    (Submodule.comapSubtypeEquivOfLe (p := W.carrier) (q := H.1.carrier) H.2).finrank_eq
  rw [W.finrank_eq] at hfin
  exact hfin

theorem finrank_range_aboveQuotientMap {t h : ℕ} (W : LinFlat K V t) (H : Above W h) :
    Module.finrank K (LinearMap.range (aboveQuotientMap W H)) = h - t := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (aboveQuotientMap W H)
  rw [finrank_ker_aboveQuotientMap W H, H.1.finrank_eq] at hsum
  exact Nat.eq_sub_of_add_eq hsum

/-- Directions above `W` map to subspaces of the quotient by `W`. -/
def aboveToQuotient {t h : ℕ} (W : LinFlat K V t) (H : Above W h) :
    LinFlat K (V ⧸ W.carrier) (h - t) where
  carrier := LinearMap.range (aboveQuotientMap W H)
  finrank_eq := finrank_range_aboveQuotientMap W H

/-- The quotient map restricted to a quotient-subspace preimage. -/
def quotientPreimageMap {t h : ℕ} (W : LinFlat K V t)
    (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    Q.carrier.comap W.carrier.mkQ →ₗ[K] V ⧸ W.carrier :=
  W.carrier.mkQ.comp (Q.carrier.comap W.carrier.mkQ).subtype

omit [FiniteDimensional K V] in
theorem quotientPreimageMap_range {t h : ℕ} (W : LinFlat K V t)
    (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    LinearMap.range (quotientPreimageMap W Q) = Q.carrier := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨x, _hx, rfl⟩
    exact x.2
  · intro hy
    rcases Submodule.mkQ_surjective W.carrier y with ⟨x, rfl⟩
    exact ⟨⟨x, hy⟩, rfl⟩

omit [FiniteDimensional K V] in
theorem quotientPreimageMap_ker {t h : ℕ} (W : LinFlat K V t)
    (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    LinearMap.ker (quotientPreimageMap W Q) =
      W.carrier.comap (Q.carrier.comap W.carrier.mkQ).subtype := by
  ext x
  simp [quotientPreimageMap]

omit [FiniteDimensional K V] in
theorem finrank_ker_quotientPreimageMap {t h : ℕ} (W : LinFlat K V t)
    (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    Module.finrank K (LinearMap.ker (quotientPreimageMap W Q)) = t := by
  rw [quotientPreimageMap_ker]
  have hle : W.carrier ≤ Q.carrier.comap W.carrier.mkQ := by
    intro x hx
    change Submodule.Quotient.mk (p := W.carrier) x ∈ Q.carrier
    have hx0 : Submodule.Quotient.mk (p := W.carrier) x = 0 :=
      (Submodule.Quotient.mk_eq_zero W.carrier).2 hx
    rw [hx0]
    exact Q.carrier.zero_mem
  have hfin :=
    (Submodule.comapSubtypeEquivOfLe (p := W.carrier)
      (q := Q.carrier.comap W.carrier.mkQ) hle).finrank_eq
  rw [W.finrank_eq] at hfin
  exact hfin

theorem finrank_quotient_preimage {t h : ℕ} (ht : t ≤ h)
    (W : LinFlat K V t) (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    Module.finrank K (Q.carrier.comap W.carrier.mkQ) = h := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (quotientPreimageMap W Q)
  rw [quotientPreimageMap_range W Q, Q.finrank_eq,
    finrank_ker_quotientPreimageMap W Q] at hsum
  have hnat : h - t + t = h := Nat.sub_add_cancel ht
  simpa [hnat] using hsum.symm

/-- Subspaces of the quotient lift to containing directions. -/
def quotientToAbove {t h : ℕ} (ht : t ≤ h) (W : LinFlat K V t)
    (Q : LinFlat K (V ⧸ W.carrier) (h - t)) : Above W h :=
  ⟨{
    carrier := Q.carrier.comap W.carrier.mkQ
    finrank_eq := finrank_quotient_preimage ht W Q
  }, by
    intro x hx
    change Submodule.Quotient.mk (p := W.carrier) x ∈ Q.carrier
    have hx0 : Submodule.Quotient.mk (p := W.carrier) x = 0 :=
      (Submodule.Quotient.mk_eq_zero W.carrier).2 hx
    rw [hx0]
    exact Q.carrier.zero_mem
  ⟩

theorem aboveToQuotient_left_inverse {t h : ℕ} (ht : t ≤ h)
    (W : LinFlat K V t) (H : Above W h) :
    quotientToAbove ht W (aboveToQuotient W H) = H := by
  apply Subtype.ext
  apply LinFlat.ext
  ext x
  constructor
  · intro hx
    simp [quotientToAbove, aboveToQuotient, aboveQuotientMap] at hx
    rcases hx with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ W.carrier :=
      (Submodule.Quotient.eq (p := W.carrier)).mp hyx.symm
    have hdiffH : x - y ∈ H.1.carrier := H.2 hdiff
    have hx_eq : x = y + (x - y) := by
      abel
    rw [hx_eq]
    exact H.1.carrier.add_mem hy hdiffH
  · intro hx
    change Submodule.Quotient.mk (p := W.carrier) x ∈
      LinearMap.range (aboveQuotientMap W H)
    exact LinearMap.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩

theorem aboveToQuotient_right_inverse {t h : ℕ} (ht : t ≤ h)
    (W : LinFlat K V t) (Q : LinFlat K (V ⧸ W.carrier) (h - t)) :
    aboveToQuotient W (quotientToAbove ht W Q) = Q := by
  apply LinFlat.ext
  ext y
  constructor
  · intro hy
    rcases LinearMap.mem_range.mp hy with ⟨x, hx⟩
    rw [← hx]
    exact x.2
  · intro hy
    rcases Submodule.mkQ_surjective W.carrier y with ⟨x, hx⟩
    refine LinearMap.mem_range.mpr ⟨⟨x, ?_⟩, hx⟩
    change W.carrier.mkQ x ∈ Q.carrier
    rw [hx]
    exact hy

/--
Directions containing a fixed `t`-flat are equivalent to `(h - t)`-subspaces
of the quotient by that flat.
-/
def aboveEquivQuotient {t h : ℕ} (ht : t ≤ h) (W : LinFlat K V t) :
    Above W h ≃ LinFlat K (V ⧸ W.carrier) (h - t) where
  toFun := aboveToQuotient W
  invFun := quotientToAbove ht W
  left_inv := aboveToQuotient_left_inverse ht W
  right_inv := aboveToQuotient_right_inverse ht W

theorem card_above_eq_gaussianBinom_quotient [Fintype V] {t h : ℕ}
    (ht : t ≤ h) (W : LinFlat K V t) :
    Fintype.card (Above W h) =
      gaussianBinom K (V ⧸ W.carrier) (h - t) := by
  classical
  calc
    Fintype.card (Above W h) =
        Fintype.card (LinFlat K (V ⧸ W.carrier) (h - t)) :=
      Fintype.card_congr (aboveEquivQuotient ht W)
    _ = gaussianBinom K (V ⧸ W.carrier) (h - t) := rfl

theorem finrank_quotient {t : ℕ} (W : LinFlat K V t) :
    Module.finrank K (V ⧸ W.carrier) = Module.finrank K V - t := by
  have hsum := Submodule.finrank_quotient_add_finrank (R := K) (M := V) W.carrier
  rw [W.finrank_eq] at hsum
  exact Nat.eq_sub_of_add_eq hsum

theorem gaussianBinom_quotient_eq_of_same_finrank [Fintype V] {t d : ℕ}
    (W₁ W₂ : LinFlat K V t) :
    gaussianBinom K (V ⧸ W₁.carrier) d =
      gaussianBinom K (V ⧸ W₂.carrier) d := by
  apply gaussianBinom_eq_of_finrank_eq
  rw [finrank_quotient W₁, finrank_quotient W₂]

end LinFlat

namespace CarrierAffFlat

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The number of affine `h`-flats containing a `t`-flat, in quotient Gaussian-binomial form. -/
theorem card_containing_eq_gaussianBinom_quotient [Fintype V] {t h : ℕ}
    (ht : t ≤ h) (C : CarrierAffFlat K V t) :
    Fintype.card (Containing C h) =
      LinFlat.gaussianBinom K (V ⧸ C.dir.carrier) (h - t) := by
  classical
  calc
    Fintype.card (Containing C h) =
        Fintype.card (LinFlat.Above C.dir h) :=
      card_containing_eq_card_above C
    _ = LinFlat.gaussianBinom K (V ⧸ C.dir.carrier) (h - t) :=
      LinFlat.card_above_eq_gaussianBinom_quotient ht C.dir

/-- The number of `h`-flats containing a `t`-flat (`t ≤ h`) is the same for every `t`-flat. -/
theorem card_containing_eq_card_containing [Fintype V] {t h : ℕ}
    (ht : t ≤ h) (C D : CarrierAffFlat K V t) :
    Fintype.card (Containing C h) = Fintype.card (Containing D h) := by
  rw [card_containing_eq_gaussianBinom_quotient ht C,
    card_containing_eq_gaussianBinom_quotient ht D]
  exact LinFlat.gaussianBinom_quotient_eq_of_same_finrank (C.dir) (D.dir)

/-- The number of `t`-flats inside an `h`-flat `S` and through a point `x ∈ S` is the same for
every such pair `(S, x)`. -/
theorem card_coresInThrough_eq_card_coresInThrough [Fintype V] {h t : ℕ}
    (S T : CarrierAffFlat K V h) {x y : V} (hxS : x ∈ S.carrier) (hyT : y ∈ T.carrier) :
    Fintype.card (CoresInThrough S x t) = Fintype.card (CoresInThrough T y t) := by
  rw [card_coresInThrough_eq_gaussianBinom_dir S hxS,
    card_coresInThrough_eq_gaussianBinom_dir T hyT]
  apply LinFlat.gaussianBinom_eq_of_finrank_eq
  rw [S.dir.finrank_eq, T.dir.finrank_eq]

end CarrierAffFlat

end

end Grassmann.Affine
