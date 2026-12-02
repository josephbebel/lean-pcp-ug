import Games.Projection.Basic

/-!
# Finite attainment of projection-game value

The value of a finite projection game is attained by some strategy
(`exists_strategy_attaining_value`).  This is used in the proof of
`Games.DinurSteurer.value_sq_le_collisionValueSq`.
-/

namespace Games.DinurSteurer

noncomputable section

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B]

/-- Some strategy of a finite projection game wins with probability exactly `G.value`. -/
theorem exists_strategy_attaining_value
    (G : ProjectionGame X Y A B) :
    ∃ σ : Strategy X Y A B, G.winProb σ = G.value := by
  classical
  let S : Finset ℝ :=
    (Finset.univ : Finset (Strategy X Y A B)).image G.winProb
  have hS : S.Nonempty := by
    dsimp [S]
    rw [Finset.image_nonempty]
    exact Finset.univ_nonempty
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmem with ⟨σ, _hσ, hσ⟩
  refine ⟨σ, ?_⟩
  change G.winProb σ =
    ((Finset.univ : Finset (Strategy X Y A B)).image G.winProb).max' _
  exact hσ

end

end

end Games.DinurSteurer
