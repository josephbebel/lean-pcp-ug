import Games.Projection.Edge.Completeness
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailGame
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProductTailHonest
import Probability.FDist.TotalVariation.Basic

/-!
# Honest acceptance and game value

Consistent honest labels attain the honest local coefficient. Inconsistent honest labels
share only the constant answer mode and give the uniform baseline. The average depends
affinely on the exact weight of satisfied constraints.
-/

namespace UniqueGames.ConstantRegime

open Games Probability

noncomputable section

/-- Inconsistent honest labels have uniform acceptance for any normalized tail law. -/
theorem filteredDiagEdgeAcceptance_honest_mismatch_eq_uniform
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal) (hμ : ∑ b, (μ b : ℝ) = 1)
    (σ : Equiv.Perm (Fin m)) (i j : Fin m) (hij : σ i ≠ j) :
    filteredDiagEdgeAcceptance μ
      (filteredDiagHonestCodeword (ℓ := ℓ) i) (filteredDiagHonestCodeword j) σ =
        1 / filteredDiagAnswerSize q ℓ := by
  classical
  let : Fact (1 < q) := ⟨(Fact.out : Nat.Prime q).one_lt⟩
  let θ (k : Fin m) (α : FilteredDiagAnswer q ℓ) :=
    filteredDiagQueryCharCoeff α (filteredDiagBasisVector (r := r) k)
  let p := filteredDiagPermuteQueryFrequency (q := q) (r := r) (ℓ := ℓ) σ
  let K := filteredDiagFullEdgeCoeff (ℓ := ℓ) μ σ
  let U (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    filteredDiagFullProofCoeff (filteredDiagHonestCodeword i) α (p β)
  let V := filteredDiagFullProofCoeff (filteredDiagHonestCodeword (q := q) (r := r) (ℓ := ℓ) j)
  let t (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :=
    U α β * (K β : ℂ) * Complex.conj (V α β)
  have hzero : (∑ β, t 0 β) = 1 := by
    rw [Finset.sum_eq_single 0]
    · have hp : p 0 = 0 := by funext a; rfl
      simp [t, U, V, K, hp, filteredDiagFullProofCoeff_zero_answer_eq_ite,
        filteredDiagFullEdgeCoeff_zero_permuted μ σ hμ]
    · intro b _ hb
      simp [t, V, filteredDiagFullProofCoeff_zero_answer_eq_ite, hb]
    · simp
  have hnot (α : FilteredDiagAnswer q ℓ) (ha : α ≠ 0) : θ i α ≠ p (θ j α) := by
    have hp : p (θ j α) = θ (σ.symm j) α := by
      simpa only [Equiv.apply_symm_apply, p, θ] using
        filteredDiagPermuteQueryFrequency_singleton (r := r) σ α (σ.symm j)
    rw [hp]
    intro h
    have hb := filteredDiagQueryCharCoeff_injective_of_nonzero_answer ha h
    have hi := filteredDiagSingletonCoeff_injective (filteredDiagCodebookFreq_injective hb)
    exact hij (by rw [hi, Equiv.apply_symm_apply])
  have hother (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) : (∑ β, t α β) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    have hu : U α β = if θ i α = p β then 1 else 0 :=
      filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq _ α _
        (filteredDiagAnswerChar_honestCodeword α i) _
    have hv : V α β = if θ j α = β then 1 else 0 :=
      filteredDiagFullProofCoeff_eq_ite_of_answerChar_eq _ α _
        (filteredDiagAnswerChar_honestCodeword α j) _
    by_cases hb : θ j α = β
    · have hno : θ i α ≠ p β := by rw [← hb]; exact hnot α hα
      simp [t, hu, hno]
    · simp [t, hv, hb]
  apply Complex.ofReal_injective
  rw [ofReal_filteredDiagEdgeAcceptance_eq_fullCoeffExpansion]
  unfold filteredDiagCavg
  change (∑ α, ∑ β, t α β) / (Fintype.card (FilteredDiagAnswer q ℓ) : ℂ) = _
  rw [Finset.sum_eq_single 0]
  · rw [hzero]
    simp [FilteredDiagAnswer]
  · intro a _ ha
    exact hother a ha
  · simp

variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

/-- For honest tables, acceptance is the uniform baseline plus the honest advantage
times the weight of edges satisfied by the labeling. -/
theorem filteredDiagProductTailGameAcceptance_honest_eq
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (G : EdgeUniqueGame X Y (Fin m) E) (a : X → Fin m) (b : Y → Fin m) :
    filteredDiagProductTailGameAcceptance (q := q) (r := r) (ℓ := ℓ) G
      (fun x => filteredDiagHonestCodeword (a x)) (fun y => filteredDiagHonestCodeword (b y)) =
      1 / filteredDiagAnswerSize q ℓ +
        (1 - 1 / filteredDiagAnswerSize q ℓ) * filteredDiagHonestCoeff q (r + 2) *
          G.toEdgeProjectionGame.winProb (a, b) := by
  classical
  let w (e : E) : ℝ := G.q.p e
  let c : ℝ := 1 / filteredDiagAnswerSize q ℓ
  let h := (1 - c) * filteredDiagHonestCoeff q (r + 2)
  let sat (e : E) := G.toEdgeProjectionGame.wins e (a (G.left e)) (b (G.right e))
  let f (e : E) := filteredDiagEdgeAcceptance (filteredDiagProductTailLaw q m r).p
    (filteredDiagHonestCodeword (ℓ := ℓ) (a (G.left e))) (filteredDiagHonestCodeword (b (G.right e)))
    (G.perm e).symm
  have hf (e : E) : f e = c + if sat e then h else 0 := by
    by_cases he : sat e
    · have hb : b (G.right e) = (G.perm e).symm (a (G.left e)) := by
        exact ((G.perm e).symm_apply_eq.mpr (show a (G.left e) = G.perm e (b (G.right e)) from he)).symm
      rw [ite_eq_left he]
      simp only [f, hb, filteredDiagProductTailEdgeAcceptance_honest_eq_completeness hq]
      rfl
    · have hb : (G.perm e).symm (a (G.left e)) ≠ b (G.right e) :=
        fun hh => he ((G.perm e).symm_apply_eq.mp hh)
      rw [ite_eq_right he, add_zero]
      exact filteredDiagEdgeAcceptance_honest_mismatch_eq_uniform _
        filteredDiagProductTailLaw_sum _ _ _ hb
  have hmass : ∑ e, w e = 1 := by
    change (∑ e, (G.q.p e : ℝ)) = 1
    exact_mod_cast G.q.mass_one
  have hs : G.toEdgeProjectionGame.winProb (a, b) = ∑ e, if sat e then w e else 0 := by
    unfold EdgeProjectionGame.winProb
    rw [FDist.prob_eq_sum_filter, Finset.sum_filter]
    rfl
  change (∑ e, w e * f e) = c + h * G.toEdgeProjectionGame.winProb (a, b)
  rw [hs]
  have hv (e) : w e * f e = w e * c + h * (if sat e then w e else 0) := by
    rw [hf]
    split <;> ring
  simp only [hv, Finset.sum_add_distrib, ← Finset.sum_mul, hmass, one_mul, ← Finset.mul_sum]

/-- An optimal unique-game strategy gives honest tables with the exact affine acceptance
in the game value and zero omitted-mass correction. -/
theorem exists_filteredDiagHonestTables_acceptance_eq_gameValue
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime] [NeZero m] (hq : 2 ≤ q)
    (G : EdgeUniqueGame X Y (Fin m) E) :
    ∃ a : X → Fin m, ∃ b : Y → Fin m,
      filteredDiagProductTailGameAcceptance (q := q) (r := r) (ℓ := ℓ) G
        (fun x => filteredDiagHonestCodeword (a x)) (fun y => filteredDiagHonestCodeword (b y)) =
        1 / filteredDiagAnswerSize q ℓ +
          (1 - 1 / filteredDiagAnswerSize q ℓ) * filteredDiagHonestCoeff q (r + 2) * G.value ∧
      filteredDiagGameOmittedCrossBound (q := q) (r := r) (ℓ := ℓ) G
        (fun x => filteredDiagHonestCodeword (a x)) (fun y => filteredDiagHonestCodeword (b y)) = 0 := by
  obtain ⟨⟨a, b⟩, hstrategy⟩ := G.toEdgeProjectionGame.exists_strategy_value
  refine ⟨a, b, ?_, ?_⟩
  · rw [filteredDiagProductTailGameAcceptance_honest_eq hq, hstrategy]
    rfl
  · simp [filteredDiagGameOmittedCrossBound, filteredDiagOmittedRankOneMass_honest_eq_zero]

end

end UniqueGames.ConstantRegime
