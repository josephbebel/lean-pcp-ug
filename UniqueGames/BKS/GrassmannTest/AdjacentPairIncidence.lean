import UniqueGames.BKS.GrassmannTest.ProjectionIncidence
import Grassmann.Subspace.MatchedBasis

/-!
# The BKS random-chart estimate for arbitrary adjacent endpoints

An adjacent pair of `(k+1)`-dimensional subspaces has a `k`-dimensional
intersection and one private dimension on each side.  A matched basis
therefore presents the pair by one independent `(k+2)`-tuple: a shared prefix
followed by the two endpoint vectors (`exists_adjacentPairPresentation`).  Applying the projection
estimate `randomSurjectiveProjection_twoEndpointFull_avg_ge_eighth` to that presentation shows
that a uniform surjective projection onto a `(k+1)`-dimensional space is onto on both endpoints
with probability at least `1/8` (`randomSurjectiveProjection_adjacentPairFull_avg_ge_eighth`).
This is a step in the comparison of the shortcode test with the
Grassmann test in Barak–Kothari–Steurer (BKS), *Small-set expansion in shortcode graph and the
2-to-2 conjecture*.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean Grassmann Boolean Grassmann Module Boolean Grassmann

set_option maxHeartbeats 800000 in
/-- For adjacent `(k+1)`-subspaces `L₁, L₂` there is a linearly independent `(k+2)`-tuple `x`
such that `L₁` is spanned by the first `k+1` entries of `x` and `L₂` by the first `k` entries
together with the last. -/
theorem exists_adjacentPairPresentation
    {V : Type*} [AddCommGroup V] [Module F2 V] [Finite V]
    {k : ℕ} (L₁ L₂ : GrVertex (k + 1) V)
    (hadj : GrVertex.Adjacent L₁ L₂) :
    ∃ x : Fin (k + 2) → V,
      LinearIndependent F2 x ∧
        projectedPairFirstSubmodule x = (L₁ : Submodule F2 V) ∧
          projectedPairSecondSubmodule x = (L₂ : Submodule F2 V) := by
  classical
  have hS : Module.finrank F2
      (((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)) = k := by
    simpa [GrVertex.Adjacent] using hadj
  have hP : Module.finrank F2
      (matchedLeftPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) = 1 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V))
      (matchedLeftPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V))
    rw [matchedLeftPrivateComplement_sup,
      (matchedLeftPrivateComplement_disjoint
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, hS, L₁.2] at hdim
    omega
  have hQ : Module.finrank F2
      (matchedRightPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) = 1 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V))
      (matchedRightPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V))
    rw [matchedRightPrivateComplement_sup,
      (matchedRightPrivateComplement_disjoint
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).eq_bot,
      finrank_bot, add_zero, hS, L₂.2] at hdim
    omega
  let eS :=
    (Module.finBasisOfFinrankEq F2
      (((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)) hS).indexEquiv
      (Basis.ofVectorSpace F2
        ↥(((L₁ : Submodule F2 V) ⊓ (L₂ : Submodule F2 V) : Submodule F2 V)))
  let eP :=
    (Module.finBasisOfFinrankEq F2
      (matchedLeftPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) hP).indexEquiv
      (Basis.ofVectorSpace F2
        (matchedLeftPrivateComplement
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))
  let eQ :=
    (Module.finBasisOfFinrankEq F2
      (matchedRightPrivateComplement
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) hQ).indexEquiv
      (Basis.ofVectorSpace F2
        (matchedRightPrivateComplement
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)))
  let eLeft : Fin (k + 1) ≃
      matchedSharedIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ⊕
        matchedLeftPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eS eP)
  let eRight : Fin (k + 1) ≃
      matchedSharedIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ⊕
        matchedRightPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr eS eQ)
  let eUsed : Fin (k + 2) ≃
      (matchedSharedIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ⊕
        matchedLeftPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) ⊕
          matchedRightPrivateIndex (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) :=
    (finSumFinEquiv : Fin (k + 1) ⊕ Fin 1 ≃ Fin ((k + 1) + 1)).symm.trans
      (Equiv.sumCongr eLeft eQ)
  let x : Fin (k + 2) → V :=
    matchedSubspaceUsedFamily
      (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ∘ eUsed
  refine ⟨x, ?_, ?_, ?_⟩
  · have hfull : LinearIndependent F2
        (matchedSubspaceBasisTop
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) :=
      (matchedSubspaceBasisTop
        (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)).linearIndependent
    have hused : LinearIndependent F2
        (matchedSubspaceUsedFamily
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) := by
      exact hfull.comp Sum.inl Sum.inl_injective
    exact hused.comp eUsed eUsed.injective
  · have hfun :
        (splitLastEquiv (k + 1) V x).1 =
          matchedSubspaceLeftFamily
            (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ∘ eLeft := by
      funext i
      cases h : finSumFinEquiv.symm i <;>
        simp [x, eUsed, eLeft, splitLastEquiv,
          matchedSubspaceUsedFamily, matchedSubspaceLeftFamily, h]
    rw [projectedPairFirstSubmodule, hfun]
    have hrange :
        Set.range (matchedSubspaceLeftFamily
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ∘ eLeft) =
          Set.range (matchedSubspaceLeftFamily
            (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨eLeft i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨eLeft.symm i, by simp⟩
    rw [hrange, span_matchedSubspaceLeftFamily]
  · have hfun :
        projectedSecondTuple (splitLastEquiv (k + 1) V x) =
          matchedSubspaceRightFamily
            (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ∘ eRight := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [x, eUsed, eLeft, eRight, projectedSecondTuple,
          splitLastEquiv, matchedSubspaceUsedFamily,
          matchedSubspaceRightFamily]
    rw [projectedPairSecondSubmodule, hfun]
    have hrange :
        Set.range (matchedSubspaceRightFamily
          (L₁ : Submodule F2 V) (L₂ : Submodule F2 V) ∘ eRight) =
          Set.range (matchedSubspaceRightFamily
            (L₁ : Submodule F2 V) (L₂ : Submodule F2 V)) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨eRight i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨eRight.symm i, by simp⟩
    rw [hrange, span_matchedSubspaceRightFamily]

/-- **BKS finite random-chart incidence estimate for an arbitrary edge.**
A uniform surjective projection onto a `(k+1)`-dimensional binary space maps
both endpoints of any adjacent Grassmann edge onto the full target with
probability at least `1/8`. -/
theorem randomSurjectiveProjection_adjacentPairFull_avg_ge_eighth
    {V U : Type*}
    [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]
    [AddCommGroup U] [Module F2 U] [Fintype U] [DecidableEq U]
    {k : ℕ} (hrank : Module.finrank F2 U = k + 1)
    (L₁ L₂ : GrVertex (k + 1) V) (hadj : GrVertex.Adjacent L₁ L₂) :
    1 / 8 ≤ Probability.avg (fun g : SurjectiveProjection V U =>
      if Submodule.map g.1 (L₁ : Submodule F2 V) = ⊤ ∧
          Submodule.map g.1 (L₂ : Submodule F2 V) = ⊤
        then (1 : ℝ) else 0) := by
  obtain ⟨x, hx, hx₁, hx₂⟩ := exists_adjacentPairPresentation L₁ L₂ hadj
  simpa [hx₁, hx₂] using
    randomSurjectiveProjection_twoEndpointFull_avg_ge_eighth hrank x hx

end UniqueGames.BKS
