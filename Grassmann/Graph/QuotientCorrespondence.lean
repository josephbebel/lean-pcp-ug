import Grassmann.Subspace.SideCondition

/-!
# Quotient vector spaces and the zoom correspondence

Section 2.3 of Dinur, Khot, Kindler, Minzer and Safra, *Towards a proof of the 2-to-1 Games
Conjecture?* (DKKMS), on quotient spaces.  This file formalizes its three claims.

* A linear `f : X → F₂` vanishing on `Q` descends to a unique linear function on `X/Q`
  (`descend`, `descend_unique`).
* The canonical bijection `Gr(X/Q, ℓ-q) ≃ {L ∈ Gr(X,ℓ) | Q ⊆ L}` (`grQuotientEquiv`).
* Its refinement to a zoom window: `Zoom[Q,W] ≃ {K ∈ Gr(X/Q, ℓ-q) | K ⊆ W/Q}`
  (`zoomQuotientEquiv`).

The order-isomorphic part of the correspondence is mathlib's `Submodule.comapMkQRelIso`; the
work here is the dimension count, which turns the order isomorphism into a bijection of
Grassmannians.
-/

noncomputable section

namespace Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V]

/-! ## Descending a linear function through a quotient -/

/-- A linear function on `X` vanishing on `Q`, descended to a linear function on the quotient
`X/Q`. -/
def descend (Q : Submodule F2 V) (f : V →ₗ[F2] F2) (hf : ∀ x ∈ Q, f x = 0) :
    (V ⧸ Q) →ₗ[F2] F2 :=
  Q.liftQ f (fun x hx => by simpa using hf x hx)

@[simp] theorem descend_mkQ (Q : Submodule F2 V) (f : V →ₗ[F2] F2) (hf : ∀ x ∈ Q, f x = 0)
    (x : V) : descend Q f hf (Q.mkQ x) = f x :=
  rfl

/-- The descended function is unique: any `g` on `X/Q` with `g ∘ π = f` equals `descend Q f hf`. -/
theorem descend_unique (Q : Submodule F2 V) (f : V →ₗ[F2] F2) (hf : ∀ x ∈ Q, f x = 0)
    (g : (V ⧸ Q) →ₗ[F2] F2) (hg : ∀ x : V, g (Q.mkQ x) = f x) :
    g = descend Q f hf := by
  ext x
  exact hg x

/-! ## Dimension bookkeeping for the correspondence -/

variable [Module.Finite F2 V]

/-- The dimension of a subspace of `X` containing `Q` splits as the dimension of its image in
`X/Q` plus `dim Q`.  This is what makes the correspondence theorem dimension-graded. -/
theorem _root_.Grassmann.Counting.finrank_comap_mkQ (Q : Submodule F2 V) (K : Submodule F2 (V ⧸ Q)) :
    Module.finrank F2 (K.comap Q.mkQ) = Module.finrank F2 K + Module.finrank F2 Q := by
  classical
  set L : Submodule F2 V := K.comap Q.mkQ with hL
  have hQL : Q ≤ L := Submodule.le_comap_mkQ Q K
  -- the map `L → X/Q` induced by the projection
  set φ : L →ₗ[F2] (V ⧸ Q) := Q.mkQ ∘ₗ L.subtype with hφ
  have hrange : LinearMap.range φ = K := by
    rw [hφ, LinearMap.range_comp, Submodule.range_subtype, hL,
      Submodule.map_comap_eq_self (by simp)]
  have hker : LinearMap.ker φ = Q.comap L.subtype := by
    rw [hφ, LinearMap.ker_comp, Submodule.ker_mkQ]
  have hkerrank : Module.finrank F2 (LinearMap.ker φ) = Module.finrank F2 Q := by
    rw [hker]
    exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hQL)
  have := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hkerrank] at this
  omega

omit [Module.Finite F2 V] in
/-- For `Q ≤ W`, the image of `L` in `X/Q` lies in `W/Q` exactly when `L ≤ W`. -/
theorem map_mkQ_le_iff {Q W L : Submodule F2 V} (hQW : Q ≤ W) :
    Submodule.map Q.mkQ L ≤ Submodule.map Q.mkQ W ↔ L ≤ W := by
  constructor
  · intro hle
    have := Submodule.comap_mono (f := Q.mkQ) hle
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at this
    calc L ≤ Q ⊔ L := le_sup_right
      _ ≤ Q ⊔ W := this
      _ = W := sup_eq_right.2 hQW
  · exact Submodule.map_mono

/-! ## The Grassmann correspondence -/

variable {ell q : ℕ}

/-- **The canonical bijection** `φ : Gr(X/Q, ℓ-q) ≃ {L ∈ Gr(X,ℓ) | Q ⊆ L}` of Section 2.3.
The forward map is `K ↦ π⁻¹(K)`, the inverse is `L ↦ L/Q`. -/
def grQuotientEquiv (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) :
    GrVertex (ell - q) (V ⧸ Q) ≃ {L : GrVertex ell V // Q ≤ (L : Submodule F2 V)} where
  toFun K :=
    ⟨⟨(K : Submodule F2 (V ⧸ Q)).comap Q.mkQ, by
        rw [Grassmann.Counting.finrank_comap_mkQ, K.2, hQ]
        omega⟩,
      Submodule.le_comap_mkQ Q _⟩
  invFun L :=
    ⟨Submodule.map Q.mkQ (L : Submodule F2 V), by
        have hcomap : (Submodule.map Q.mkQ (L : Submodule F2 V)).comap Q.mkQ =
            (L : Submodule F2 V) := by
          rw [Submodule.comap_map_mkQ, sup_eq_right.2 L.2]
        have := Grassmann.Counting.finrank_comap_mkQ Q (Submodule.map Q.mkQ (L : Submodule F2 V))
        rw [hcomap, (L : GrVertex ell V).2, hQ] at this
        omega⟩
  left_inv K := by
    apply GrVertex.ext
    exact Submodule.map_comap_eq_self (by simp)
  right_inv L := by
    apply Subtype.ext
    apply GrVertex.ext
    show Submodule.comap Q.mkQ (Submodule.map Q.mkQ ((L : GrVertex ell V) : Submodule F2 V)) =
      ((L : GrVertex ell V) : Submodule F2 V)
    rw [Submodule.comap_map_mkQ, sup_eq_right.2 L.2]

@[simp] theorem grQuotientEquiv_apply_coe (Q : Submodule F2 V) (hQ : Module.finrank F2 Q = q)
    (hq : q ≤ ell) (K : GrVertex (ell - q) (V ⧸ Q)) :
    ((grQuotientEquiv Q hQ hq K : {L : GrVertex ell V // Q ≤ (L : Submodule F2 V)}) :
        GrVertex ell V) = (K : Submodule F2 (V ⧸ Q)).comap Q.mkQ :=
  rfl

@[simp] theorem grQuotientEquiv_symm_apply_coe (Q : Submodule F2 V)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell)
    (L : {L : GrVertex ell V // Q ≤ (L : Submodule F2 V)}) :
    (((grQuotientEquiv Q hQ hq).symm L : GrVertex (ell - q) (V ⧸ Q)) :
        Submodule F2 (V ⧸ Q)) = Submodule.map Q.mkQ (L : Submodule F2 V) :=
  rfl

/-- **The zoom correspondence.**  `Zoom[Q,W]` is in bijection with the `(ℓ-q)`-dimensional
subspaces of `X/Q` contained in `W/Q`. -/
def zoomQuotientEquiv (Q W : Submodule F2 V) (hQW : Q ≤ W)
    (hQ : Module.finrank F2 Q = q) (hq : q ≤ ell) :
    {K : GrVertex (ell - q) (V ⧸ Q) //
        (K : Submodule F2 (V ⧸ Q)) ≤ Submodule.map Q.mkQ W} ≃
      {L : GrVertex ell V //
        Q ≤ (L : Submodule F2 V) ∧ (L : Submodule F2 V) ≤ W} :=
  ((grQuotientEquiv Q hQ hq).subtypeEquiv
      (q := fun L' : {L : GrVertex ell V // Q ≤ (L : Submodule F2 V)} =>
        ((L'.1 : GrVertex ell V) : Submodule F2 V) ≤ W)
      (fun K => by
        have h := map_mkQ_le_iff (W := W)
          (L := (K : Submodule F2 (V ⧸ Q)).comap Q.mkQ) hQW
        rw [Submodule.map_comap_eq_self (by simp)] at h
        exact h)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun L : GrVertex ell V => Q ≤ (L : Submodule F2 V))
      (fun L : GrVertex ell V => (L : Submodule F2 V) ≤ W))

end Grassmann
