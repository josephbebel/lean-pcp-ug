import Grassmann.Pseudorandom.FinePartition.Descent.Surplus
import Grassmann.Pseudorandom.FinePartition.Matched.PairBasis

/-!
# Private projection peels for the matched descent of Lemma A.3

In the proof of Lemma A.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006, Appendix A), one common basis change is applied to the two
coordinate spaces.  With that matching fixed by `e : P ≃ₗ[K] Q`, the matched left core of
`W ≤ P × Q` is the intersection of `W_P` with the pullback `e⁻¹(W_Q)`
(`matchedLeftProjectionCore`).  This file proves the left-private peel used when that
intersection is a proper subspace of `W_P` (`exists_pPrivatePeel`); it removes the paper's
vectors `p_{t+1} + σ(q), …, p_d + σ(q)`, whose indices go to `Δ₁` (the family A₈ of basis (19)).
Its right-private mirror (`exists_qPrivatePeel`) removes the vectors
`q_{s+1} + σ(p), …, q_t + σ(p)` of a block `B_k` of the family A₉.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- The matched left core `W_P ⊓ e⁻¹(W_Q)` of `W ≤ P × Q`: the vectors of the first projection
whose image under `e` lies in the second projection. -/
def matchedLeftProjectionCore (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q)) :
    Submodule K P :=
  W.map (LinearMap.fst K P Q) ⊓
    matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q))

/-- The matched right core `W_Q ⊓ e(W_P)` of `W ≤ P × Q`: the vectors of the second projection
that are images under `e` of vectors of the first projection. -/
def matchedRightProjectionCore (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q)) :
    Submodule K Q :=
  W.map (LinearMap.snd K P Q) ⊓
    (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q)

/--
Left-private descent step of Lemma A.3.  If `W_P` is not contained in `e⁻¹(W_Q)`, there are a
nonempty family `gv` in `W`, whose first coordinates are independent and span a complement of
the matched left core in `W_P`, and a residual `W' = W ⊓ (core ×ˢ ⊤)` with
`W = Span(gv) ⊕ W'`, first projection of `W'` equal to the matched left core, and
`finrank W' < finrank W`.
-/
theorem exists_pPrivatePeel
    [FiniteDimensional K (P × Q)]
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    (hprivate :
      ¬ W.map (LinearMap.fst K P Q) ≤
        matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q))) :
    ∃ (delta : Type (max v w)) (gv : delta → P × Q)
      (W' : Submodule K (P × Q)),
      Nonempty delta ∧
      (∀ i, gv i ∈ W) ∧
      LinearIndependent K (fun i => (gv i).1) ∧
      Disjoint (Submodule.span K (Set.range fun i => (gv i).1))
        (matchedLeftProjectionCore e W) ∧
      Submodule.span K (Set.range fun i => (gv i).1) ⊔
          matchedLeftProjectionCore e W =
        W.map (LinearMap.fst K P Q) ∧
      W' = W ⊓ ((matchedLeftProjectionCore e W).prod (⊤ : Submodule K Q)) ∧
      Disjoint (Submodule.span K (Set.range gv)) W' ∧
      Submodule.span K (Set.range gv) ⊔ W' = W ∧
      W'.map (LinearMap.fst K P Q) = matchedLeftProjectionCore e W ∧
      finrank K W' < finrank K W := by
  classical
  have : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  let WP := W.map (LinearMap.fst K P Q)
  let pulledQ := matchedPullbackRightSubspace e (W.map (LinearMap.snd K P Q))
  let S := matchedLeftProjectionCore e W
  let U := matchedLeftPrivateComplement WP pulledQ
  have hS : S = WP ⊓ pulledQ := rfl
  have hUle : U ≤ WP := matchedLeftPrivateComplement_le WP pulledQ
  have hSUdis : Disjoint S U := by
    rw [hS]
    exact matchedLeftPrivateComplement_disjoint WP pulledQ
  have hSUsup : S ⊔ U = WP := by
    rw [hS]
    exact matchedLeftPrivateComplement_sup WP pulledQ
  have hUne : U ≠ ⊥ := by
    intro hUbot
    apply hprivate
    change WP ≤ pulledQ
    rw [← hSUsup, hUbot]
    simp [hS]
  let basisU := Basis.ofVectorSpace K U
  let delta : Type (max v w) :=
    ULift.{max v w} (Basis.ofVectorSpaceIndex K U)
  let eDelta : delta ≃ Basis.ofVectorSpaceIndex K U := Equiv.ulift
  have : Fintype (Basis.ofVectorSpaceIndex K U) :=
    FiniteDimensional.fintypeBasisIndex basisU
  have : Fintype delta := Fintype.ofEquiv _ eDelta.symm
  let pDelta : delta → P := fun i => ((basisU (eDelta i) : U) : P)
  have hpDeltaIndependent : LinearIndependent K pDelta := by
    have h := basisU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact h.comp eDelta eDelta.injective
  have hpDeltaSpan : Submodule.span K (Set.range pDelta) = U := by
    have hrange : Set.range pDelta = U.subtype '' Set.range basisU := by
      rw [show pDelta = (fun i => ((basisU i : U) : P)) ∘ eDelta from rfl,
        Set.range_comp, eDelta.surjective.range_eq, Set.image_univ,
        ← Set.range_comp]
      rfl
    rw [hrange, ← Submodule.map_span, basisU.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hdeltaNonempty : Nonempty delta := by
    let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
    rw [← Fintype.card_pos_iff, Fintype.card_congr eDelta,
      ← finrank_eq_card_basis basisU]
    exact Module.finrank_pos
  have hpDeltaMem : ∀ i, pDelta i ∈ WP := by
    intro i
    exact hUle (basisU (eDelta i)).property
  obtain ⟨gv, hgvMem, hgvFst⟩ :=
    exists_graphLiftFamily W pDelta (fun i => hpDeltaMem i)
  have hfstFamily : (fun i => (gv i).1) = pDelta := by
    funext i
    exact hgvFst i
  have hgvFstIndependent : LinearIndependent K (fun i => (gv i).1) := by
    rw [hfstFamily]
    exact hpDeltaIndependent
  have hfstDisjoint :
      Disjoint (Submodule.span K (Set.range fun i => (gv i).1)) S := by
    rw [hfstFamily, hpDeltaSpan]
    exact hSUdis.symm
  have hfstSup :
      Submodule.span K (Set.range fun i => (gv i).1) ⊔ S = WP := by
    rw [hfstFamily, hpDeltaSpan, sup_comm]
    exact hSUsup
  have hcover : ∀ w ∈ W,
      w.1 ∈ S ⊔ Submodule.span K (Set.range fun i => (gv i).1) := by
    intro w hw
    rw [sup_comm, hfstSup]
    exact ⟨w, hw, rfl⟩
  obtain ⟨hdisjoint, hsup, hfinrank⟩ :=
    peelStepP_finrank_lt S W gv hdeltaNonempty hgvMem hgvFstIndependent
      hfstDisjoint hcover
  have hmapFst :
      (W ⊓ (S.prod (⊤ : Submodule K Q))).map (LinearMap.fst K P Q) = S :=
    inf_prod_map_fst_eq W S (by
      rw [hS]
      exact inf_le_left)
  refine ⟨delta, gv, W ⊓ (S.prod (⊤ : Submodule K Q)), hdeltaNonempty,
    hgvMem, hgvFstIndependent, ?_, ?_, rfl, hdisjoint, hsup, ?_, hfinrank⟩
  · change Disjoint (Submodule.span K (Set.range fun i => (gv i).1)) S
    exact hfstDisjoint
  · change Submodule.span K (Set.range fun i => (gv i).1) ⊔ S = WP
    exact hfstSup
  · change (W ⊓ (S.prod (⊤ : Submodule K Q))).map
      (LinearMap.fst K P Q) = S
    exact hmapFst

/--
Right-private descent step of Lemma A.3, the mirror of `exists_pPrivatePeel`.  If `W_Q` is not
contained in `e(W_P)`, there are a nonempty family `gv` in `W`, whose second coordinates are
independent and span a complement of the matched right core in `W_Q`, and a residual
`W' = W ⊓ (⊤ ×ˢ core)` with `W = Span(gv) ⊕ W'`, second projection of `W'` equal to the matched
right core, and `finrank W' < finrank W`.
-/
theorem exists_qPrivatePeel
    [FiniteDimensional K (P × Q)]
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    (hprivate :
      ¬ W.map (LinearMap.snd K P Q) ≤
        (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q)) :
    ∃ (delta : Type (max v w)) (gv : delta → P × Q)
      (W' : Submodule K (P × Q)),
      Nonempty delta ∧
      (∀ i, gv i ∈ W) ∧
      LinearIndependent K (fun i => (gv i).2) ∧
      Disjoint (Submodule.span K (Set.range fun i => (gv i).2))
        (matchedRightProjectionCore e W) ∧
      Submodule.span K (Set.range fun i => (gv i).2) ⊔
          matchedRightProjectionCore e W =
        W.map (LinearMap.snd K P Q) ∧
      W' = W ⊓ ((⊤ : Submodule K P).prod (matchedRightProjectionCore e W)) ∧
      Disjoint (Submodule.span K (Set.range gv)) W' ∧
      Submodule.span K (Set.range gv) ⊔ W' = W ∧
      W'.map (LinearMap.snd K P Q) = matchedRightProjectionCore e W ∧
      finrank K W' < finrank K W := by
  classical
  have : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  let WQ := W.map (LinearMap.snd K P Q)
  let imageP := (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q)
  let S := matchedRightProjectionCore e W
  let U := matchedRightPrivateComplement imageP WQ
  have hS : S = imageP ⊓ WQ := by
    rw [inf_comm]
    rfl
  have hUle : U ≤ WQ := matchedRightPrivateComplement_le imageP WQ
  have hSUdis : Disjoint S U := by
    rw [hS]
    exact matchedRightPrivateComplement_disjoint imageP WQ
  have hSUsup : S ⊔ U = WQ := by
    rw [hS]
    exact matchedRightPrivateComplement_sup imageP WQ
  have hUne : U ≠ ⊥ := by
    intro hUbot
    apply hprivate
    change WQ ≤ imageP
    rw [← hSUsup, hUbot]
    simp [hS]
  let basisU := Basis.ofVectorSpace K U
  let delta : Type (max v w) :=
    ULift.{max v w} (Basis.ofVectorSpaceIndex K U)
  let eDelta : delta ≃ Basis.ofVectorSpaceIndex K U := Equiv.ulift
  have : Fintype (Basis.ofVectorSpaceIndex K U) :=
    FiniteDimensional.fintypeBasisIndex basisU
  have : Fintype delta := Fintype.ofEquiv _ eDelta.symm
  let qDelta : delta → Q := fun i => ((basisU (eDelta i) : U) : Q)
  have hqDeltaIndependent : LinearIndependent K qDelta := by
    have h := basisU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    exact h.comp eDelta eDelta.injective
  have hqDeltaSpan : Submodule.span K (Set.range qDelta) = U := by
    have hrange : Set.range qDelta = U.subtype '' Set.range basisU := by
      rw [show qDelta = (fun i => ((basisU i : U) : Q)) ∘ eDelta from rfl,
        Set.range_comp, eDelta.surjective.range_eq, Set.image_univ,
        ← Set.range_comp]
      rfl
    rw [hrange, ← Submodule.map_span, basisU.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hdeltaNonempty : Nonempty delta := by
    let : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hUne
    rw [← Fintype.card_pos_iff, Fintype.card_congr eDelta,
      ← finrank_eq_card_basis basisU]
    exact Module.finrank_pos
  have hqDeltaMem : ∀ i, qDelta i ∈ WQ := by
    intro i
    exact hUle (basisU (eDelta i)).property
  obtain ⟨gv, hgvMem, hgvSnd⟩ :=
    exists_graphLiftFamilySnd W qDelta (fun i => hqDeltaMem i)
  have hsndFamily : (fun i => (gv i).2) = qDelta := by
    funext i
    exact hgvSnd i
  have hgvSndIndependent : LinearIndependent K (fun i => (gv i).2) := by
    rw [hsndFamily]
    exact hqDeltaIndependent
  have hsndDisjoint :
      Disjoint (Submodule.span K (Set.range fun i => (gv i).2)) S := by
    rw [hsndFamily, hqDeltaSpan]
    exact hSUdis.symm
  have hsndSup :
      Submodule.span K (Set.range fun i => (gv i).2) ⊔ S = WQ := by
    rw [hsndFamily, hqDeltaSpan, sup_comm]
    exact hSUsup
  have hcover : ∀ w ∈ W,
      w.2 ∈ S ⊔ Submodule.span K (Set.range fun i => (gv i).2) := by
    intro w hw
    rw [sup_comm, hsndSup]
    exact ⟨w, hw, rfl⟩
  obtain ⟨hdisjoint, hsup, hfinrank⟩ :=
    peelStepQ_finrank_lt S W gv hdeltaNonempty hgvMem hgvSndIndependent
      hsndDisjoint hcover
  have hmapSnd :
      (W ⊓ ((⊤ : Submodule K P).prod S)).map (LinearMap.snd K P Q) = S :=
    inf_prod_map_snd_eq W S (by
      rw [hS]
      exact inf_le_right)
  refine ⟨delta, gv, W ⊓ ((⊤ : Submodule K P).prod S), hdeltaNonempty,
    hgvMem, hgvSndIndependent, ?_, ?_, rfl, hdisjoint, hsup, ?_, hfinrank⟩
  · change Disjoint (Submodule.span K (Set.range fun i => (gv i).2)) S
    exact hsndDisjoint
  · change Submodule.span K (Set.range fun i => (gv i).2) ⊔ S = WQ
    exact hsndSup
  · change (W ⊓ ((⊤ : Submodule K P).prod S)).map
      (LinearMap.snd K P Q) = S
    exact hmapSnd

end FinePartition
end Grassmann.Pseudorandom
