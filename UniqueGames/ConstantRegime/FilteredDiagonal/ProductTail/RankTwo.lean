import ForMathlib.LinearAlgebra.IndependentPair
import Probability.FDist.Pi.TwoCoordinateBound
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.JointProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOneEdge
import UniqueGames.ConstantRegime.FilteredDiagonal.ProductTail.Marginals

/-!
# Product-tail coefficients outside the retained rank-one sector

At a nonzero answer frequency of a folded proof, a non-retained query frequency
with nonzero mass has two independent rows. A zero projected answer determines
both corresponding coordinates of the tail after fixing the other coordinates.
-/

namespace UniqueGames.ConstantRegime

open Boolean Probability

noncomputable section

def filteredDiagFrequencyRow {q m r ℓ : ℕ} [NeZero q]
    (β : FilteredDiagQueryFrequency q m r ℓ) (z : FilteredDiagTuple m r) :
    FilteredDiagAnswer q ℓ := fun j => β (z, j)

theorem filteredDiagFullDiagAnswerSum_permute {q m r ℓ : ℕ} [NeZero q]
    (σ : Equiv.Perm (Fin m)) (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagFullDiagAnswerSum (filteredDiagPermuteQueryFrequency σ β) =
      filteredDiagFullDiagAnswerSum β := by
  funext j
  change (∑ i : Fin m, β (filteredDiagDiagTuple (σ i), j)) =
    ∑ i : Fin m, β (filteredDiagDiagTuple i, j)
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem filteredDiag_exists_independent_frequency_rows {q m r ℓ : ℕ}
    [NeZero q] [Fact q.Prime] (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0)
    (β : FilteredDiagQueryFrequency q m r ℓ) (hsum : filteredDiagFullDiagAnswerSum β = α)
    (hβ : β ∉ Set.range (filteredDiagQueryCharCoeff α)) :
    ∃ i j, i ≠ j ∧ LinearIndependent (ZMod q) ![filteredDiagFrequencyRow β i,
      filteredDiagFrequencyRow β j] := by
  classical
  let s := Finset.univ.image (filteredDiagDiagTuple (m := m) (r := r))
  apply ForMathlib.exists_independent_pair_of_not_all_smul_sum
    (filteredDiagFrequencyRow β) s hα
  · dsimp only [s]
    rw [Finset.sum_image (fun _ _ _ _ hij => congrFun hij 0)]
    funext j
    rw [Finset.sum_apply, ← hsum]
    rfl
  · intro h
    choose c hc using h
    refine hβ ⟨c, ?_⟩
    funext p
    change c p.1 * α p.2 = β p
    exact congrFun (hc p.1) p.2

theorem filteredDiagFullEdgeCoeff_le_honest_sq_of_independent_rows {q m r ℓ : ℕ}
    [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (σ : Equiv.Perm (Fin m)) (β : FilteredDiagQueryFrequency q m r ℓ)
    {i j : FilteredDiagTuple m r} (hij : i ≠ j)
    (hp : LinearIndependent (ZMod q) ![
      filteredDiagFrequencyRow (filteredDiagPermuteQueryFrequency σ β) i,
      filteredDiagFrequencyRow (filteredDiagPermuteQueryFrequency σ β) j]) :
    filteredDiagFullEdgeCoeff (filteredDiagProductTailLaw q m r).p σ β ≤
      filteredDiagHonestCoeff q (r + 2) ^ 2 := by
  classical
  let γ := filteredDiagPermuteQueryFrequency σ β
  let H := filteredDiagHonestCoeff q (r + 2)
  let c : NNReal := H.toNNReal
  let κ := filteredDiagProductTailCoordinateLaw (m := m) (r := r) q
  have hc : (c : ℝ) = H := Real.coe_toNNReal _
    ((by positivity : (0 : ℝ) ≤ ((κ i).p 0 : ℝ)).trans
      (filteredDiagProductTailCoordinateLaw_p_le_honest hq i 0))
  have hatom (z : FilteredDiagTuple m r) (a : ZMod q) : (κ z).p a ≤ c := by
    exact_mod_cast (show ((κ z).p a : ℝ) ≤ (c : ℝ) by
      rw [hc]
      exact filteredDiagProductTailCoordinateLaw_p_le_honest hq z a)
  have hproj (b : FilteredDiagAmbient q m r) :
      filteredDiagFullAnswerProjection γ b = ∑ z, b z • filteredDiagFrequencyRow γ z := by
    funext k
    simp [filteredDiagFullAnswerProjection, filteredDiagFrequencyRow, Finset.sum_apply,
      mul_comm]
  have he : filteredDiagFullEdgeCoeff (filteredDiagProductTailLaw q m r).p σ β =
      ((FDist.pi κ).probNNReal
        (fun b => (∑ z, b z • filteredDiagFrequencyRow γ z) = 0) : ℝ) := by
    unfold filteredDiagFullEdgeCoeff wavg FDist.probNNReal
    rw [filteredDiagProductTailLaw_eq_pi, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ((FDist.pi κ).p b : ℝ) *
      (if filteredDiagFullAnswerProjection γ b = 0 then 1 else 0) = _
    rw [hproj]
    split <;> simp_all
  have hbound := FDist.pi_probNNReal_smul_sum_eq_le_of_two_columns κ
    (filteredDiagFrequencyRow γ) 0 hij (ForMathlib.injective_smul_add_of_linearIndependent_pair hp)
    (hatom i) (hatom j)
  change _ ≤ H ^ 2
  rw [he, ← hc, ← NNReal.coe_pow]
  exact_mod_cast (show _ ≤ c ^ 2 by simpa only [pow_two] using hbound)

/-- For folded proofs only, any non-retained mode of nonzero mass has its coefficient
bounded by the square of the honest coefficient. -/
theorem filteredDiagProductTailOmittedEdgeCoeff_le_honest_sq {q m r ℓ : ℕ}
    [NeZero q] [Fact q.Prime] (hq : 2 ≤ q)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) (σ : Equiv.Perm (Fin m))
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (β : FilteredDiagQueryFrequency q m r ℓ)
    (hβ : β ∉ Set.range (filteredDiagQueryCharCoeff α))
    (hMass : filteredDiagFullJointMass F α β ≠ 0) :
    filteredDiagFullEdgeCoeff (filteredDiagProductTailLaw q m r).p σ β ≤
      filteredDiagHonestCoeff q (r + 2) ^ 2 := by
  have hsum : filteredDiagFullDiagAnswerSum β = α :=
    not_not.mp (fun hn => hMass (filteredDiagFullJointMass_eq_zero_of_folded F hF α β hn))
  obtain ⟨i, j, hij, hp⟩ := filteredDiag_exists_independent_frequency_rows α hα
    (filteredDiagPermuteQueryFrequency σ β)
    (by rwa [filteredDiagFullDiagAnswerSum_permute])
    (fun h => hβ ((filteredDiagPermuteQueryFrequency_mem_rankOne_iff σ α β).mp h))
  exact filteredDiagFullEdgeCoeff_le_honest_sq_of_independent_rows hq σ β hij hp

end

end UniqueGames.ConstantRegime
