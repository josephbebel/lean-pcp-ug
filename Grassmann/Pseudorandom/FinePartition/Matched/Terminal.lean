import Grassmann.Pseudorandom.FinePartition.Descent.BalancedTerminal
import Grassmann.Pseudorandom.FinePartition.Matched.PairBasis

/-!
# Matched terminal subspaces for Lemma A.3

The proof of Lemma A.3 (Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion*, ECCC TR18-006) ends when the projections `W_P` and `W_Q` of `W`
are matched; the remaining indices are then split into `Ω₁` (the vectors
`p_i + σ(q_{Ω₁})`) and `Ω₂` (the vectors `q_j ∈ W ∩ Q`), with a single common basis change of
`P` and `Q`. This file proves the subspace decomposition needed in that terminal case: when the
two projections of `W` are matched by a fixed equivalence, the pullbacks of the supported
(`Ω₁`) and pure-`Q` (`Ω₂`) terminal blocks split the complete `P` projection
(`matchedTerminalPullbacks_split`), giving the terminal partition
`exists_matchedTerminalPartition`.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

universe u v w

variable {K : Type u} {P : Type v} {Q : Type w}
variable [DivisionRing K] [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Under a matched-projection hypothesis, the pulled-back terminal
supported and pure-`Q` blocks are disjoint and fill the `P` projection. -/
theorem matchedTerminalPullbacks_split
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    (hmatch :
      (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) =
        W.map (LinearMap.snd K P Q)) :
    let supportedP :=
      matchedPullbackRightSubspace e (terminalSupportedQ W)
    let pureP :=
      matchedPullbackRightSubspace e (terminalPureQImage W)
    Disjoint supportedP pureP ∧
      supportedP ⊔ pureP = W.map (LinearMap.fst K P Q) := by
  dsimp only
  constructor
  · rw [Submodule.disjoint_def]
    intro p hsupported hpure
    apply e.injective
    have hdis : Disjoint (terminalSupportedQ W) (terminalPureQImage W) :=
      (terminalPureQComplement_isCompl W).disjoint.symm.mono_left inf_le_right
    rw [Submodule.disjoint_def] at hdis
    change e p ∈ terminalSupportedQ W at hsupported
    change e p ∈ terminalPureQImage W at hpure
    rw [map_zero]
    exact hdis (e p) hsupported hpure
  · apply Submodule.map_injective_of_injective e.injective
    rw [Submodule.map_sup, map_matchedPullbackRightSubspace,
      map_matchedPullbackRightSubspace, sup_comm,
      terminalPureQImage_sup_supportedQ, hmatch]

section MatchedTerminalPartition

variable {P Q : Type v}
variable [AddCommGroup P] [AddCommGroup Q]
variable [Module K P] [Module K Q]

/-- Lemma A.3, terminal case, with the paper's single common basis change.
The supported and pure terminal blocks are chosen in `P`, and the complete
`Q` basis is their image under the fixed coordinate equivalence. -/
theorem exists_matchedTerminalPartition
    [FiniteDimensional K (P × Q)]
    (hPQ : Module.finrank K P = Module.finrank K Q)
    (e : P ≃ₗ[K] Q) (W : Submodule K (P × Q))
    (hmatch :
      (W.map (LinearMap.fst K P Q)).map (e : P →ₗ[K] Q) =
        W.map (LinearMap.snd K P Q)) :
    ∃ H : TriangularPartition (K := K) hPQ W,
      IsEmpty H.delta1 ∧ IsEmpty H.deltaTail ∧
        terminalQSemantic H ∧ H.qBasis = H.pBasis.map e := by
  classical
  let supportedP :=
    matchedPullbackRightSubspace e (terminalSupportedQ W)
  let pureP :=
    matchedPullbackRightSubspace e (terminalPureQImage W)
  obtain ⟨hdis, hsup⟩ := matchedTerminalPullbacks_split e W hmatch
  let : FiniteDimensional K P :=
    Module.Finite.of_surjective (LinearMap.fst K P Q) Prod.fst_surjective
  let : FiniteDimensional K Q :=
    Module.Finite.of_surjective (LinearMap.snd K P Q) Prod.snd_surjective
  let supportedBasis := Module.Basis.ofVectorSpace K supportedP
  let pureBasisP := Module.Basis.ofVectorSpace K pureP
  let omega1 := Module.Basis.ofVectorSpaceIndex K supportedP
  let omega2 := Module.Basis.ofVectorSpaceIndex K pureP
  let : Fintype omega1 :=
    FiniteDimensional.fintypeBasisIndex supportedBasis
  let : Fintype omega2 :=
    FiniteDimensional.fintypeBasisIndex pureBasisP
  let pOmega : (omega1 ⊕ omega2) → P :=
    Sum.elim
      (fun i => ((supportedBasis i : supportedP) : P))
      (fun j => ((pureBasisP j : pureP) : P))
  have hpOmegaIndependent : LinearIndependent K pOmega := by
    apply LinearIndependent.sum_type
      (supportedBasis.linearIndependent.map' supportedP.subtype
        (Submodule.ker_subtype _))
      (pureBasisP.linearIndependent.map' pureP.subtype
        (Submodule.ker_subtype _))
    change Disjoint
      (Submodule.span K
        (Set.range (fun i => ((supportedBasis i : supportedP) : P))))
      (Submodule.span K
        (Set.range (fun j => ((pureBasisP j : pureP) : P))))
    rw [span_submodule_basis_coe_eq supportedP supportedBasis,
      span_submodule_basis_coe_eq pureP pureBasisP]
    exact hdis
  have hpOmegaSpan : Submodule.span K (Set.range pOmega) =
      W.map (LinearMap.fst K P Q) := by
    rw [Set.Sum.elim_range, Submodule.span_union,
      span_submodule_basis_coe_eq supportedP supportedBasis,
      span_submodule_basis_coe_eq pureP pureBasisP, hsup]
  have hpOmegaMem : ∀ i, pOmega i ∈ W.map (LinearMap.fst K P Q) := by
    intro i
    rw [← hpOmegaSpan]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨rawGraph, hrawMem, hrawFst⟩ :=
    exists_graphLiftFamily W pOmega hpOmegaMem
  obtain ⟨normalizedGraph, hgraphMem, hgraphFst, hgraphSnd,
      hgraphIndependent, hgraphDisjoint, hgraphSup⟩ :=
    exists_normalizedA10Graph W rawGraph pOmega hrawMem
      hpOmegaIndependent hpOmegaSpan hrawFst
  let qOmega : (omega1 ⊕ omega2) → Q := fun i => e (pOmega i)
  let qOmega1 : omega1 → Q := fun i => qOmega (Sum.inl i)
  let qOmega2 : omega2 → Q := fun j => qOmega (Sum.inr j)
  have hqOmegaIndependent : LinearIndependent K qOmega := by
    exact hpOmegaIndependent.map' (e : P →ₗ[K] Q) (by simp)
  have hqOmega1Independent : LinearIndependent K qOmega1 := by
    exact hqOmegaIndependent.comp Sum.inl Sum.inl_injective
  have hqOmega2Independent : LinearIndependent K qOmega2 := by
    exact hqOmegaIndependent.comp Sum.inr Sum.inr_injective
  have hqOmega1Span : Submodule.span K (Set.range qOmega1) =
      terminalSupportedQ W := by
    have hfamily : qOmega1 =
        (e : P →ₗ[K] Q) ∘
          (fun i => ((supportedBasis i : supportedP) : P)) := by
      rfl
    rw [hfamily, Set.range_comp, ← Submodule.map_span,
      span_submodule_basis_coe_eq supportedP supportedBasis,
      map_matchedPullbackRightSubspace]
  have hqOmega2Span : Submodule.span K (Set.range qOmega2) =
      terminalPureQImage W := by
    have hfamily : qOmega2 =
        (e : P →ₗ[K] Q) ∘
          (fun j => ((pureBasisP j : pureP) : P)) := by
      rfl
    rw [hfamily, Set.range_comp, ← Submodule.map_span,
      span_submodule_basis_coe_eq pureP pureBasisP,
      map_matchedPullbackRightSubspace]
  obtain ⟨pureBasis, hpureBasis⟩ :=
    exists_pureQBasis W qOmega2 hqOmega2Independent hqOmega2Span
  obtain ⟨terminalBasis, hterminalBasis⟩ :=
    splice_basis W (pureQ W) normalizedGraph
      hgraphIndependent hgraphDisjoint hgraphSup pureBasis
  let WP := W.map (LinearMap.fst K P Q)
  obtain ⟨unusedP, hunusedP⟩ := Submodule.exists_isCompl WP
  let delta0Basis := Module.Basis.ofVectorSpace K unusedP
  let delta0 := Module.Basis.ofVectorSpaceIndex K unusedP
  let : Fintype delta0 :=
    FiniteDimensional.fintypeBasisIndex delta0Basis
  let pDelta0 : delta0 → P := fun i =>
    ((delta0Basis i : unusedP) : P)
  have hpDelta0Independent : LinearIndependent K pDelta0 := by
    exact delta0Basis.linearIndependent.map' unusedP.subtype
      (Submodule.ker_subtype _)
  have hpDelta0Span : Submodule.span K (Set.range pDelta0) = unusedP := by
    exact span_submodule_basis_coe_eq unusedP delta0Basis
  let pFamily : ((omega1 ⊕ omega2) ⊕ delta0) → P :=
    Sum.elim pOmega pDelta0
  have hpFamilyIndependent : LinearIndependent K pFamily := by
    apply LinearIndependent.sum_type hpOmegaIndependent hpDelta0Independent
    rw [hpOmegaSpan, hpDelta0Span]
    exact hunusedP.disjoint
  have hpFamilySpan : Submodule.span K (Set.range pFamily) = ⊤ := by
    rw [Set.Sum.elim_range, Submodule.span_union, hpOmegaSpan, hpDelta0Span]
    exact hunusedP.sup_eq_top
  let pBasis0 : Module.Basis ((omega1 ⊕ omega2) ⊕ delta0) K P :=
    Module.Basis.mk hpFamilyIndependent (by rw [hpFamilySpan])
  let ι : Type v := delta0 ⊕ (omega1 ⊕ omega2)
  let ePι : ι ≃ (omega1 ⊕ omega2) ⊕ delta0 :=
    Equiv.sumComm delta0 (omega1 ⊕ omega2)
  let pBasis : Module.Basis ι K P := pBasis0.reindex ePι.symm
  let qBasis : Module.Basis ι K Q := pBasis.map e
  let partition : ι ≃ ((((delta0 ⊕ PEmpty.{v + 1}) ⊕ PEmpty.{v + 1}) ⊕ omega1) ⊕ omega2) :=
    (Equiv.sumAssoc delta0 omega1 omega2).symm.trans
      (Equiv.sumCongr
        ((Equiv.sumCongr (Equiv.sumEmpty delta0 _).symm (Equiv.refl omega1)).trans
          (Equiv.sumCongr (Equiv.sumEmpty _ _).symm (Equiv.refl omega1)))
        (Equiv.refl omega2))
  let eW : ((((PEmpty.{v + 1} ⊕ PEmpty.{v + 1}) ⊕ (omega1 ⊕ omega2)) ⊕ omega2)) ≃
      ((omega1 ⊕ omega2) ⊕ omega2) :=
    Equiv.sumCongr
      ((Equiv.sumCongr (Equiv.sumEmpty PEmpty.{v + 1} PEmpty.{v + 1})
        (Equiv.refl (omega1 ⊕ omega2))).trans (Equiv.emptySum _ _))
      (Equiv.refl omega2)
  let wBasis : Module.Basis
      ((((PEmpty.{v + 1} ⊕ PEmpty.{v + 1}) ⊕ (omega1 ⊕ omega2)) ⊕ omega2)) K ↥W :=
    terminalBasis.reindex eW.symm
  have hwBasisA10 : ∀ i : omega1 ⊕ omega2,
      ((wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q) =
        normalizedGraph i := by
    intro i
    simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [hterminalBasis]
    rfl
  have hwBasisA11 : ∀ j : omega2,
      ((wBasis (Sum.inr j) : ↥W) : P × Q) =
        ((pureBasis j : pureQ W) : P × Q) := by
    intro j
    simp only [wBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [hterminalBasis]
    rfl
  have hpBasisActive : ∀ i : omega1 ⊕ omega2,
      pBasis (Sum.inr i) = pOmega i := by
    intro i
    simp only [pBasis, Module.Basis.reindex_apply, Equiv.symm_symm, ePι,
      pBasis0, Module.Basis.mk_apply, pFamily]
    rfl
  have hqBasisActive : ∀ i : omega1 ⊕ omega2,
      qBasis (Sum.inr i) = qOmega i := by
    intro i
    change e (pBasis (Sum.inr i)) = e (pOmega i)
    rw [hpBasisActive]
  let H : TriangularPartition (K := K) hPQ W := {
    ι := ι
    pBasis := pBasis
    qBasis := qBasis
    delta0 := delta0
    delta1 := PEmpty
    deltaTail := PEmpty
    omega1 := omega1
    omega2 := omega2
    partition := partition
    wBasis := wBasis
    a8_fst := fun i => i.elim
    a9_snd := fun j => j.elim
    a10_fst := by
      intro i
      rw [hwBasisA10 i, hgraphFst i]
      have hpart : partition.symm
          (Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i) =
          Sum.inr i := by
        cases i with
        | inl o => simp only [partition, Sum.elim_inl]; rfl
        | inr o => simp only [partition, Sum.elim_inr]; rfl
      rw [hpart, hpBasisActive]
    a11_fst := by
      intro j
      rw [hwBasisA11 j, hpureBasis j]
      rfl
    a11_snd := by
      intro j
      rw [hwBasisA11 j, hpureBasis j]
      have hpart : partition.symm (Sum.inr j) = Sum.inr (Sum.inr j) := by
        simp only [partition]
        rfl
      rw [hpart, hqBasisActive]
      rfl
    hWP_le := by
      rw [← hpOmegaSpan]
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      refine ⟨Sum.elim (fun o => Sum.inl (Sum.inr o)) (fun o => Sum.inr o) i, ?_⟩
      cases i with
      | inl o =>
          simp only [Sum.elim_inl, Sum.elim_inr]
          have hpart : partition.symm (Sum.inl (Sum.inr o)) =
              Sum.inr (Sum.inl o) := by
            simp only [partition]
            rfl
          rw [hpart, hpBasisActive]
      | inr o =>
          simp only [Sum.elim_inr]
          have hpart : partition.symm (Sum.inr o) =
              Sum.inr (Sum.inr o) := by
            simp only [partition]
            rfl
          rw [hpart, hpBasisActive]
    a9_fst_mem_tailOmega := fun j => j.elim }
  have hqOmega1Family :
      (fun o : H.omega1 =>
        H.qBasis (H.partition.symm (Sum.inl (Sum.inr o)))) = qOmega1 := by
    funext o
    change qBasis (partition.symm (Sum.inl (Sum.inr o))) = qOmega1 o
    have hpart : partition.symm (Sum.inl (Sum.inr o)) =
        Sum.inr (Sum.inl o) := by
      simp only [partition]
      rfl
    rw [hpart, hqBasisActive]
  have homega1InProjection : omega1QInProjection H := by
    intro o
    rw [show H.qBasis (H.partition.symm (Sum.inl (Sum.inr o))) =
      qOmega1 o by exact congrFun hqOmega1Family o]
    have hsupported : qOmega1 o ∈ terminalSupportedQ W := by
      rw [← hqOmega1Span]
      exact Submodule.subset_span ⟨o, rfl⟩
    exact hsupported.1
  have ha10Supported : a10QSupported H := by
    intro i
    rw [show ((H.wBasis (Sum.inl (Sum.inr i)) : ↥W) : P × Q) =
      normalizedGraph i by exact hwBasisA10 i]
    rw [omega1QSpan, hqOmega1Family, hqOmega1Span]
    exact hgraphSnd i
  exact ⟨H, inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (IsEmpty PEmpty),
    ⟨homega1InProjection, ha10Supported⟩, rfl⟩

end MatchedTerminalPartition

end FinePartition
end Grassmann.Pseudorandom
