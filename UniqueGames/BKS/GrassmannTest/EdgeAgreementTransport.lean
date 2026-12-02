import UniqueGames.BKS.GrassmannTest.ChartAgreement

/-!
# Transporting the ordered-edge agreement across spaces

`UniqueGames.BKS.edgeAgreement_assignmentCongr` and `UniqueGames.BKS.adjacentPairMap` are stated
for an ambient *automorphism* `e : V ≃ₗ[F2] V`, which is what the average over coordinate charts
needs.  Deriving `UniqueGames.DKKMS.MainHypothesis`, which quantifies over an abstract `V`, from
the Barak–Kothari–Steurer (BKS) argument in the coordinate model `ChartAmbient ell m` needs the
same statements for a linear isomorphism `e : V ≃ₗ[F2] U` between different spaces.

This file proves them in that generality and shows that the uniform average of the ordered-edge
agreement is invariant under linear isomorphisms.

* `adjacentPairCongr` — `AdjacentPair ell V ≃ AdjacentPair ell U`.
* `edgeAgreement_assignmentCongr'` — the pointwise transport.
* `avg_edgeAgreement_congr` — the uniform ordered-edge agreement is a linear-isomorphism invariant.
-/

namespace UniqueGames.BKS

open DKKMS

open scoped BigOperators
open Boolean Grassmann

noncomputable section

variable {V U : Type} [AddCommGroup V] [Module F2 V] [Finite V]
  [AddCommGroup U] [Module F2 U] [Finite U] {ell : ℕ}

/-- A linear equivalence carries an ordered Grassmann edge to an ordered Grassmann edge. -/
def adjacentPairMap' (e : V ≃ₗ[F2] U) (p : AdjacentPair ell V) : AdjacentPair ell U := by
  refine ⟨(Grassmann.grVertexCongr e ell p.1.1, Grassmann.grVertexCongr e ell p.1.2), ?_⟩
  unfold GrVertex.Adjacent
  change Module.finrank F2
      ((Submodule.map e.toLinearMap (p.1.1 : Submodule F2 V) ⊓
        Submodule.map e.toLinearMap (p.1.2 : Submodule F2 V) : Submodule F2 U)) = ell - 1
  rw [← Submodule.map_inf e.toLinearMap e.injective, e.finrank_map_eq]
  exact p.2

omit [Finite V] [Finite U] in
@[simp] theorem adjacentPairMap'_fst (e : V ≃ₗ[F2] U) (p : AdjacentPair ell V) :
    (adjacentPairMap' e p).1.1 = Grassmann.grVertexCongr e ell p.1.1 := rfl

omit [Finite V] [Finite U] in
@[simp] theorem adjacentPairMap'_snd (e : V ≃ₗ[F2] U) (p : AdjacentPair ell V) :
    (adjacentPairMap' e p).1.2 = Grassmann.grVertexCongr e ell p.1.2 := rfl

omit [Finite V] [Finite U] in
theorem adjacentPairMap'_symm_apply (e : V ≃ₗ[F2] U) (p : AdjacentPair ell V) :
    adjacentPairMap' e.symm (adjacentPairMap' e p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply GrVertex.ext <;>
    · change Submodule.map e.symm.toLinearMap (Submodule.map e.toLinearMap _) = _
      rw [← Submodule.map_comp]
      simp

omit [Finite V] [Finite U] in
theorem adjacentPairMap'_apply_symm (e : V ≃ₗ[F2] U) (q : AdjacentPair ell U) :
    adjacentPairMap' e (adjacentPairMap' e.symm q) = q := by
  apply Subtype.ext
  apply Prod.ext <;> apply GrVertex.ext <;>
    · change Submodule.map e.toLinearMap (Submodule.map e.symm.toLinearMap _) = _
      rw [← Submodule.map_comp]
      simp

/-- Ordered Grassmann edges correspond under a linear equivalence. -/
def adjacentPairCongr (e : V ≃ₗ[F2] U) : AdjacentPair ell V ≃ AdjacentPair ell U where
  toFun := adjacentPairMap' e
  invFun := adjacentPairMap' e.symm
  left_inv := adjacentPairMap'_symm_apply e
  right_inv := adjacentPairMap'_apply_symm e

omit [Finite V] [Finite U] in
/-- **The pointwise transport.**  The agreement of the transported assignment on an edge `p` of
`U` equals the agreement of `F` on the pulled-back edge of `V`.  This is
`UniqueGames.BKS.edgeAgreement_assignmentCongr` for a linear isomorphism between two spaces. -/
theorem edgeAgreement_assignmentCongr' (e : V ≃ₗ[F2] U) (F : Assignment ell V)
    (p : AdjacentPair ell U) :
    edgeAgreement (KMS.assignmentCongr e F) p =
      edgeAgreement F (adjacentPairMap' e.symm p) := by
  classical
  simp [edgeAgreement, DKKMS.agreeOn, KMS.assignmentCongr, adjacentPairMap']
  apply if_congr
  · constructor
    · intro h
      ext x
      rcases x.2.1 with ⟨x₁, hx₁, hmap₁⟩
      rcases x.2.2 with ⟨x₂, hx₂, hmap₂⟩
      have he₁ : e x.1 = x₁ := by
        calc
          e x.1 = e (e.symm x₁) := congrArg e hmap₁.symm
          _ = x₁ := e.apply_symm_apply x₁
      have he₂ : e x.1 = x₂ := by
        calc
          e x.1 = e (e.symm x₂) := congrArg e hmap₂.symm
          _ = x₂ := e.apply_symm_apply x₂
      have hx₁' : e x.1 ∈ (p.1.1 : Submodule F2 U) := he₁.symm ▸ hx₁
      have hx₂' : e x.1 ∈ (p.1.2 : Submodule F2 U) := he₂.symm ▸ hx₂
      have hxEq := LinearMap.congr_fun h
        ⟨e x.1, show e x.1 ∈
          (p.1.1 : Submodule F2 U) ⊓ (p.1.2 : Submodule F2 U) from ⟨hx₁', hx₂'⟩⟩
      convert hxEq using 1
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _
        apply congrArg (F ((Grassmann.grVertexCongr e.symm ell) p.1.1))
        apply Subtype.ext
        change x.1 = e.symm (e x.1)
        exact (e.symm_apply_apply x.1).symm
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _
        apply congrArg (F ((Grassmann.grVertexCongr e.symm ell) p.1.2))
        apply Subtype.ext
        change x.1 = e.symm (e x.1)
        exact (e.symm_apply_apply x.1).symm
    · intro h
      ext x
      have hx₁ : e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.1 : Submodule F2 U) :=
        ⟨x.1, x.2.1, rfl⟩
      have hx₂ : e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.2 : Submodule F2 U) :=
        ⟨x.1, x.2.2, rfl⟩
      have hxEq := LinearMap.congr_fun h
        ⟨e.symm x.1, show e.symm x.1 ∈
          Submodule.map e.symm.toLinearMap (p.1.1 : Submodule F2 U) ⊓
            Submodule.map e.symm.toLinearMap (p.1.2 : Submodule F2 U) from
          ⟨hx₁, hx₂⟩⟩
      convert hxEq using 1
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.1) _
        rfl
      · change F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _ =
          F ((Grassmann.grVertexCongr e.symm ell) p.1.2) _
        rfl
  · rfl
  · rfl

/-- **The uniform ordered-edge agreement is a linear-isomorphism invariant.**  This allows the
abstract space `V` of `UniqueGames.DKKMS.MainHypothesis` to be replaced by the coordinate model
`ChartAmbient ell m`. -/
theorem avg_edgeAgreement_congr (e : V ≃ₗ[F2] U) (F : Assignment ell V) :
    Probability.avg (edgeAgreement (KMS.assignmentCongr e F)) = Probability.avg (edgeAgreement F) := by
  classical
  have hpt : ∀ q : AdjacentPair ell U,
      edgeAgreement (KMS.assignmentCongr e F) q
        = edgeAgreement F ((adjacentPairCongr e).symm q) :=
    edgeAgreement_assignmentCongr' e F
  rw [congrArg Probability.avg (funext hpt)]
  unfold Probability.avg
  rw [← Equiv.sum_comp (adjacentPairCongr e)
    (fun q : AdjacentPair ell U => edgeAgreement F ((adjacentPairCongr e).symm q))]
  rw [Fintype.card_congr (adjacentPairCongr e (ell := ell))]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Equiv.symm_apply_apply]

end

end UniqueGames.BKS
