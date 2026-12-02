import UniqueGames.BKS.Chart.AffineDecoder
import Grassmann.Counting.GrCard
import Grassmann.Graph.NeighborChart
import Grassmann.Subspace.MatchedBasis
import Probability.Average.Fubini

/-!
# Transitivity on adjacent Grassmann pairs

The random-basis step in the comparison of the shortcode test with the Grassmann test in
Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the 2-to-2 conjecture*,
averages over coordinate changes while retaining an ordered adjacent pair of Grassmann vertices.
This file proves that ambient linear automorphisms act transitively on such pairs
(`exists_linearEquiv_map_adjacent_pair`), and hence that averaging an edge statistic over all
automorphisms applied to one fixed edge gives its average over all edges (`avg_adjacentPairMap`).

The proof uses the canonical matched basis of two subspaces: a basis of their
intersection, one private block for each subspace, and an unused ambient
complement.  Adjacency makes the corresponding four block dimensions agree,
so matching the blocks gives the required automorphism.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Grassmann Boolean Grassmann Module Boolean Grassmann

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V]

/-- Ambient linear automorphisms act transitively on ordered adjacent pairs of
Grassmann vertices. -/
theorem exists_linearEquiv_map_adjacent_pair {ell : ℕ}
    {L₁ L₂ K₁ K₂ : GrVertex ell V}
    (hL : GrVertex.Adjacent L₁ L₂) (hK : GrVertex.Adjacent K₁ K₂) :
    ∃ e : V ≃ₗ[F2] V,
      Submodule.map e.toLinearMap (L₁ : Submodule F2 V) = (K₁ : Submodule F2 V) ∧
      Submodule.map e.toLinearMap (L₂ : Submodule F2 V) = (K₂ : Submodule F2 V) := by
  classical
  let bL := matchedSubspaceBasisTop (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
  let bK := matchedSubspaceBasisTop (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
  let sL := matchedSharedIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
  let lL := matchedLeftPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
  let rL := matchedRightPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
  let uL := matchedUnusedIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
  let sK := matchedSharedIndex (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
  let lK := matchedLeftPrivateIndex (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
  let rK := matchedRightPrivateIndex (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
  let uK := matchedUnusedIndex (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
  let : Fintype sL := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2 ↥((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)))
  let : Fintype lL := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedLeftPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))
  let : Fintype rL := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedRightPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))
  let : Fintype uL := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedUnusedComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))
  let : Fintype sK := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2 ↥((K₁ : Submodule F2 V) ⊓ (K₂ : Submodule F2 V)))
  let : Fintype lK := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedLeftPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))
  let : Fintype rK := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedRightPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))
  let : Fintype uK := FiniteDimensional.fintypeBasisIndex
    (Basis.ofVectorSpace F2
      (matchedUnusedComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))
  have hShared : Fintype.card sL = Fintype.card sK := by
    rw [show Fintype.card sL =
        Module.finrank F2 ↥((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              ↥((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V)))).symm]
    rw [show Fintype.card sK =
        Module.finrank F2 ↥((K₁ : Submodule F2 V) ⊓ (K₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              ↥((K₁ : Submodule F2 V) ⊓ (K₂ : Submodule F2 V)))).symm]
    exact hL.trans hK.symm
  have hLeftDim :
      Module.finrank F2
          (matchedLeftPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) =
        Module.finrank F2
          (matchedLeftPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) := by
    have hsumL := Submodule.finrank_sup_add_finrank_inf_eq
      ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V))
      (matchedLeftPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V))
    have hsumK := Submodule.finrank_sup_add_finrank_inf_eq
      ((K₁ : Submodule F2 V) ⊓ (K₂ : Submodule F2 V))
      (matchedLeftPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V))
    rw [matchedLeftPrivateComplement_sup,
      (matchedLeftPrivateComplement_disjoint
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, L₁.2, hL] at hsumL
    rw [matchedLeftPrivateComplement_sup,
      (matchedLeftPrivateComplement_disjoint
        (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, K₁.2, hK] at hsumK
    omega
  have hRightDim :
      Module.finrank F2
          (matchedRightPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) =
        Module.finrank F2
          (matchedRightPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) := by
    have hsumL := Submodule.finrank_sup_add_finrank_inf_eq
      ((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V))
      (matchedRightPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V))
    have hsumK := Submodule.finrank_sup_add_finrank_inf_eq
      ((K₁ : Submodule F2 V) ⊓ (K₂ : Submodule F2 V))
      (matchedRightPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V))
    rw [matchedRightPrivateComplement_sup,
      (matchedRightPrivateComplement_disjoint
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, L₂.2, hL] at hsumL
    rw [matchedRightPrivateComplement_sup,
      (matchedRightPrivateComplement_disjoint
        (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, K₂.2, hK] at hsumK
    omega
  have hUnusedDim :
      Module.finrank F2
          (matchedUnusedComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) =
        Module.finrank F2
          (matchedUnusedComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) := by
    have hsupL := Submodule.finrank_sup_add_finrank_inf_eq
      (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
    have hsupK := Submodule.finrank_sup_add_finrank_inf_eq
      (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)
    have hcompL := Submodule.finrank_sup_add_finrank_inf_eq
      ((L₁ : Submodule F2 V) ⊔ (L₂ : Submodule F2 V))
      (matchedUnusedComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V))
    have hcompK := Submodule.finrank_sup_add_finrank_inf_eq
      ((K₁ : Submodule F2 V) ⊔ (K₂ : Submodule F2 V))
      (matchedUnusedComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V))
    rw [L₁.2, L₂.2, hL] at hsupL
    rw [K₁.2, K₂.2, hK] at hsupK
    rw [matchedUnusedComplement_sup,
      (matchedUnusedComplement_disjoint
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).eq_bot,
      finrank_top, finrank_bot, add_zero] at hcompL
    rw [matchedUnusedComplement_sup,
      (matchedUnusedComplement_disjoint
        (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)).eq_bot,
      finrank_top, finrank_bot, add_zero] at hcompK
    omega
  have hLeft : Fintype.card lL = Fintype.card lK := by
    rw [show Fintype.card lL = Module.finrank F2
        (matchedLeftPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedLeftPrivateComplement
                (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))).symm]
    rw [show Fintype.card lK = Module.finrank F2
        (matchedLeftPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedLeftPrivateComplement
                (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))).symm]
    exact hLeftDim
  have hRight : Fintype.card rL = Fintype.card rK := by
    rw [show Fintype.card rL = Module.finrank F2
        (matchedRightPrivateComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedRightPrivateComplement
                (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))).symm]
    rw [show Fintype.card rK = Module.finrank F2
        (matchedRightPrivateComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedRightPrivateComplement
                (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))).symm]
    exact hRightDim
  have hUnused : Fintype.card uL = Fintype.card uK := by
    rw [show Fintype.card uL = Module.finrank F2
        (matchedUnusedComplement (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedUnusedComplement
                (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))).symm]
    rw [show Fintype.card uK = Module.finrank F2
        (matchedUnusedComplement (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)) by
          exact (Module.finrank_eq_card_basis
            (Basis.ofVectorSpace F2
              (matchedUnusedComplement
                (K₁ : Submodule F2 V) (K₂ : Submodule F2 V)))).symm]
    exact hUnusedDim
  let eS : sL ≃ sK := Fintype.equivOfCardEq hShared
  let eL : lL ≃ lK := Fintype.equivOfCardEq hLeft
  let eR : rL ≃ rK := Fintype.equivOfCardEq hRight
  let eU : uL ≃ uK := Fintype.equivOfCardEq hUnused
  let eIndex : ((sL ⊕ lL) ⊕ rL) ⊕ uL ≃ ((sK ⊕ lK) ⊕ rK) ⊕ uK :=
    Equiv.sumCongr (Equiv.sumCongr (Equiv.sumCongr eS eL) eR) eU
  let e : V ≃ₗ[F2] V := bL.equiv bK eIndex
  refine ⟨e, ?_, ?_⟩
  · rw [← span_matchedSubspaceLeftFamily
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V),
      ← span_matchedSubspaceLeftFamily
        (K₁ : Submodule F2 V) (K₂ : Submodule F2 V),
      Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(Equiv.sumCongr eS eL) i, ?_⟩
      cases i <;>
        simp [matchedSubspaceLeftFamily, e, eIndex, bL, bK]
    · rintro ⟨i, rfl⟩
      refine ⟨matchedSubspaceLeftFamily
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
          ((Equiv.sumCongr eS eL).symm i), ⟨_, rfl⟩, ?_⟩
      cases i <;>
        simp [matchedSubspaceLeftFamily, e, eIndex, bL, bK]
  · rw [← span_matchedSubspaceRightFamily
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V),
      ← span_matchedSubspaceRightFamily
        (K₁ : Submodule F2 V) (K₂ : Submodule F2 V),
      Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨(Equiv.sumCongr eS eR) i, ?_⟩
      cases i <;>
        simp [matchedSubspaceRightFamily, e, eIndex, bL, bK]
    · rintro ⟨i, rfl⟩
      refine ⟨matchedSubspaceRightFamily
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)
          ((Equiv.sumCongr eS eR).symm i), ⟨_, rfl⟩, ?_⟩
      cases i <;>
        simp [matchedSubspaceRightFamily, e, eIndex, bL, bK]

/-- Ordered edges of the `ell`-dimensional Grassmann graph. -/
def AdjacentPair (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] :=
  {p : GrVertex ell V × GrVertex ell V // GrVertex.Adjacent p.1 p.2}

noncomputable instance instFintypeLinearEquivSelf : Fintype (V ≃ₗ[F2] V) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  exact Fintype.ofInjective (fun e : V ≃ₗ[F2] V => (e : V → V)) (by
    intro e f h
    ext x
    exact congrFun h x)

noncomputable instance instFintypeAdjacentPair (ell : ℕ) : Fintype (AdjacentPair ell V) := by
  classical
  exact Fintype.ofInjective (fun p : AdjacentPair ell V => p.1) Subtype.val_injective

/-- The action of an ambient linear automorphism on an ordered Grassmann edge. -/
def adjacentPairMap {ell : ℕ} (e : V ≃ₗ[F2] V) (p : AdjacentPair ell V) :
    AdjacentPair ell V := by
  refine ⟨(Grassmann.grVertexCongr e ell p.1.1,
    Grassmann.grVertexCongr e ell p.1.2), ?_⟩
  unfold GrVertex.Adjacent
  change Module.finrank F2
      ((Submodule.map e.toLinearMap (p.1.1 : Submodule F2 V) ⊓
        Submodule.map e.toLinearMap (p.1.2 : Submodule F2 V) : Submodule F2 V)) = ell - 1
  rw [← Submodule.map_inf e.toLinearMap e.injective, e.finrank_map_eq]
  exact p.2

omit [Finite V] in
theorem adjacentPairMap_trans {ell : ℕ} (e f : V ≃ₗ[F2] V)
    (p : AdjacentPair ell V) :
    adjacentPairMap (e.trans f) p = adjacentPairMap f (adjacentPairMap e p) := by
  apply Subtype.ext
  apply Prod.ext
  · apply GrVertex.ext
    change Submodule.map (f.toLinearMap.comp e.toLinearMap) _ =
      Submodule.map f.toLinearMap (Submodule.map e.toLinearMap _)
    rw [Submodule.map_comp]
  · apply GrVertex.ext
    change Submodule.map (f.toLinearMap.comp e.toLinearMap) _ =
      Submodule.map f.toLinearMap (Submodule.map e.toLinearMap _)
    rw [Submodule.map_comp]

omit [Finite V] in
theorem adjacentPairMap_refl {ell : ℕ} (p : AdjacentPair ell V) :
    adjacentPairMap (LinearEquiv.refl F2 V) p = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply GrVertex.ext
    change Submodule.map LinearMap.id _ = _
    rw [Submodule.map_id]
  · apply GrVertex.ext
    change Submodule.map LinearMap.id _ = _
    rw [Submodule.map_id]

theorem adjacentPairMap_surjective {ell : ℕ} (p : AdjacentPair ell V) :
    Function.Surjective (fun e : V ≃ₗ[F2] V => adjacentPairMap e p) := by
  intro q
  obtain ⟨e, hleft, hright⟩ :=
    exists_linearEquiv_map_adjacent_pair p.2 q.2
  refine ⟨e, Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply GrVertex.ext
    exact hleft
  · apply GrVertex.ext
    exact hright

/-- Averaging an edge statistic over all ambient coordinate changes sends any
fixed ordered adjacent pair to the uniform average over all ordered adjacent
pairs.  This is the finite orbit identity used by the BKS random-basis step. -/
theorem avg_adjacentPairMap {ell : ℕ} (p : AdjacentPair ell V)
    (f : AdjacentPair ell V → ℝ) :
    Probability.avg (fun e : V ≃ₗ[F2] V => f (adjacentPairMap e p)) = Probability.avg f := by
  classical
  let d := Fintype.card
    {e : V ≃ₗ[F2] V // adjacentPairMap e p = p}
  have hd : 0 < d := by
    dsimp [d]
    rw [Fintype.card_pos_iff]
    exact ⟨⟨LinearEquiv.refl F2 V, adjacentPairMap_refl p⟩⟩
  have hreg : ∀ q : AdjacentPair ell V,
      Fintype.card {e : V ≃ₗ[F2] V // adjacentPairMap e p = q} = d := by
    intro q
    obtain ⟨a, ha⟩ := adjacentPairMap_surjective p q
    let E : {e : V ≃ₗ[F2] V // adjacentPairMap e p = q} ≃
        {e : V ≃ₗ[F2] V // adjacentPairMap e p = p} :=
      { toFun := fun e => ⟨e.1.trans a.symm, by
          rw [adjacentPairMap_trans, e.2, ← ha]
          rw [← adjacentPairMap_trans]
          simpa using adjacentPairMap_refl p⟩
        invFun := fun e => ⟨e.1.trans a, by
          rw [adjacentPairMap_trans, e.2]
          exact ha⟩
        left_inv := by
          intro e
          apply Subtype.ext
          ext x
          simp
        right_inv := by
          intro e
          apply Subtype.ext
          ext x
          simp }
    exact Fintype.card_congr E
  rw [Probability.avg_eq_avg_fiber_avg_of_fiber_card_const_pos
    (fun e : V ≃ₗ[F2] V => adjacentPairMap e p)
    (fun e => f (adjacentPairMap e p)) hd hreg]
  apply Probability.avg_eq_of_const
  intro q
  obtain ⟨a, ha⟩ := adjacentPairMap_surjective p q
  let : Nonempty
      {e : V ≃ₗ[F2] V // adjacentPairMap e p = q} := ⟨⟨a, ha⟩⟩
  have hconst :
      (fun e : {e : V ≃ₗ[F2] V // adjacentPairMap e p = q} =>
        f (adjacentPairMap e.1 p)) = fun _ => f q := by
    funext e
    rw [e.2]
  rw [hconst, Probability.avg_const]

end UniqueGames.BKS
