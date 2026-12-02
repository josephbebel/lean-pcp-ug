import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.MixedProof
import Probability.Events.Card
import Probability.Events.ProductConditioning
import Probability.Events.RandomFunction
import Probability.Events.Logic
import Mathlib.RingTheory.ZMod

/-!
# Exact mass missed by the rank-one profile

The mixed-coordinate proof has one Fourier atom for each answer
frequency. The two diagonal rows determine whether the atom is omitted.
Over a reduced residue ring this happens exactly when the answer frequency
has a nonzero coefficient on the modified coordinate.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagFullJointMass_mixedProof
    {q m r ℓ : ℕ} [NeZero q] (u v : Fin m) (j₀ j₁ : Fin ℓ)
    (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ) :
    filteredDiagFullJointMass (filteredDiagMixedProof u v j₀ j₁) α β =
      if β = filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α then
        1 / (filteredDiagAnswerSize q ℓ : ℝ)
      else 0 := by
  classical
  unfold filteredDiagFullJointMass filteredDiagFullProofMassAt
  rw [filteredDiagFullProofCoeff_mixedProof]
  by_cases h : β = filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α
  · simp [h]
  · simp [h, Ne.symm h]

/-- The omitted mass is the uniform fraction of answer frequencies for
which the added row has no scalar representation. -/
theorem filteredDiagOmittedRankOneMass_mixedProof_eq_eventProb
    {q m r ℓ : ℕ} [NeZero q]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) :
    filteredDiagOmittedRankOneMass (filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁) =
      Probability.eventProb (fun α : FilteredDiagAnswer q ℓ =>
        ¬ ∃ a : ZMod q, ∀ j, a * α j = if j = j₁ then α j₀ else 0) := by
  classical
  let c : ℝ := 1 / (filteredDiagAnswerSize q ℓ : ℝ)
  let F := filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁
  let E (α : FilteredDiagAnswer q ℓ) : Finset (FilteredDiagQueryFrequency q m r ℓ) :=
    (Finset.univ.image (filteredDiagQueryCharCoeff (r := r) α))ᶜ
  let P (α : FilteredDiagAnswer q ℓ) : Prop :=
    ¬ ∃ a : ZMod q, ∀ j, a * α j = if j = j₁ then α j₀ else 0
  let g (α : FilteredDiagAnswer q ℓ) : ℝ := if P α then c else 0
  have hrow (α : FilteredDiagAnswer q ℓ) :
      (∑ β ∈ E α, filteredDiagFullJointMass F α β) = g α := by
    let θ := filteredDiagMixedFullFrequency (r := r) u v j₀ j₁ α
    have hmem : θ ∈ E α ↔ P α := by
      simp only [E, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
      exact not_congr (filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul huv α)
    calc
      _ = ∑ β ∈ E α, if β = θ then c else 0 := by
        refine Finset.sum_congr rfl fun β _ => ?_
        exact filteredDiagFullJointMass_mixedProof u v j₀ j₁ α β
      _ = _ := by rw [Finset.sum_ite_eq', if_congr hmem rfl rfl]
  have hrestore : (∑ α ∈ (Finset.univ : Finset (FilteredDiagAnswer q ℓ)).erase 0, g α) =
      ∑ α, g α := by
    have hz : g 0 = 0 := by
      have hzero : ¬ P 0 := not_not_intro ⟨0, fun j => by simp⟩
      simp [g, hzero]
    simpa only [hz, add_zero] using Finset.sum_erase_add Finset.univ g (Finset.mem_univ 0)
  have hcard : Fintype.card (FilteredDiagAnswer q ℓ) = filteredDiagAnswerSize q ℓ := by
    simp [filteredDiagAnswerSize, ZMod.card]
  calc
    filteredDiagOmittedRankOneMass F = ∑ α : FilteredDiagAnswer q ℓ, g α := by
      change (∑ α ∈ Finset.univ.erase 0, ∑ β ∈ E α, filteredDiagFullJointMass F α β) = _
      simpa only [hrow] using hrestore
    _ = Probability.eventProb P := by
      unfold Probability.eventProb Probability.avg
      rw [hcard, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases ha : P α <;> simp [g, c, ha]

/-- Over a reduced residue ring the profile omits a fraction `1 - 1/q`
of the full Fourier mass. -/
theorem filteredDiagOmittedRankOneMass_mixedProof
    {q m r ℓ : ℕ} [NeZero q] [IsReduced (ZMod q)]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) (hj : j₁ ≠ j₀) :
    filteredDiagOmittedRankOneMass (filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁) =
      1 - 1 / (q : ℝ) := by
  rw [filteredDiagOmittedRankOneMass_mixedProof_eq_eventProb huv]
  calc
    _ = Probability.eventProb (fun α : FilteredDiagAnswer q ℓ => α j₀ ≠ 0) := by
      apply congrArg Probability.eventProb
      funext α
      apply propext
      exact not_congr
        ((filteredDiagMixedFullFrequency_mem_rankOne_iff_exists_mul (r := r) huv α).symm.trans
          (filteredDiagMixedFullFrequency_mem_rankOne_iff (r := r) huv hj α))
    _ = Probability.eventProb (fun a : ZMod q => a ≠ 0) :=
      Probability.eventProb_dependentRandomFunction_fixedIndex_event_eq
        (Y := fun _ : Fin ℓ => ZMod q) j₀ (fun a : ZMod q => a ≠ 0)
    _ = 1 - 1 / (q : ℝ) := by
      rw [Probability.eventProb_not_eq_one_sub, Probability.eventProb_singleton_eq_inv_card]
      simp only [ZMod.card]

/-- The retained nonconstant mass of the mixed proof is concentrated on
the basis vector of the first query tuple. -/
theorem filteredDiagNormalizedProofMass_mixedProof
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) (hj : j₁ ≠ j₀)
    (y : FilteredDiagAmbient q m r) :
    filteredDiagNormalizedProofMass (filteredDiagMixedProof u v j₀ j₁) y =
      if y = filteredDiagBasisVector u then
        1 / (q : ℝ) - 1 / (filteredDiagAnswerSize q ℓ : ℝ)
      else 0 := by
  classical
  let F := filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁
  have hz (z : FilteredDiagAmbient q m r) (hne : z ≠ filteredDiagBasisVector u) :
      filteredDiagNormalizedProofMass F z = 0 := by
    rw [filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne]
    refine Finset.sum_eq_zero fun α hα => ?_
    change filteredDiagFullJointMass (filteredDiagMixedProof u v j₀ j₁) α
      (filteredDiagQueryCharCoeff α z) = 0
    rw [filteredDiagFullJointMass_mixedProof]
    apply ite_eq_right
    intro he
    have hcoord := (filteredDiagMixedFullFrequency_mem_rankOne_iff (r := r) huv hj α).mp ⟨z, he⟩
    have he' := he.trans (filteredDiagMixedFullFrequency_of_zero_coord hcoord)
    exact hne (filteredDiagQueryCharCoeff_injective_of_nonzero_answer (Finset.mem_erase.mp hα).1 he')
  by_cases hy : y = filteredDiagBasisVector u
  · subst y
    rw [ite_eq_left rfl]
    have htotal := sum_filteredDiagNormalizedProofMass_add_omittedRankOneMass F
    have homit :
        filteredDiagOmittedRankOneMass F = 1 - 1 / (q : ℝ) :=
      filteredDiagOmittedRankOneMass_mixedProof huv hj
    rw [homit, Finset.sum_eq_single (filteredDiagBasisVector u)] at htotal
    · change filteredDiagNormalizedProofMass F (filteredDiagBasisVector u) =
        1 / (q : ℝ) - 1 / (filteredDiagAnswerSize q ℓ : ℝ)
      linarith
    · intro z _ hne
      exact hz z hne
    · simp
  · rw [ite_eq_right hy]
    exact hz y hy

/-- The augmented profile of this folded proof has mass only `1/q`. -/
theorem filteredDiagMixedProof_augmented_mass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    {u v : Fin m} {j₀ j₁ : Fin ℓ} (huv : v ≠ u) (hj : j₁ ≠ j₀) :
    (∑ a : Fin m → ZMod q,
      filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
        (filteredDiagNormalizedProofMass (filteredDiagMixedProof (r := r) u v j₀ j₁)) a) =
      1 / (q : ℝ) := by
  have h := sum_filteredDiagNormalizedAugmentedCoeffMass_add_omittedRankOneMass
    (filteredDiagMixedProof (q := q) (r := r) u v j₀ j₁) (filteredDiagMixedProof_folded u v j₀ j₁)
  rw [filteredDiagOmittedRankOneMass_mixedProof huv hj] at h
  linarith

/-- Two labels and two answer coordinates suffice for the construction. -/
theorem exists_foldedProof_omittedRankOneMass_eq_one_sub_inv
    {q m r ℓ : ℕ} [NeZero q] [IsReduced (ZMod q)] (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ,
      filteredDiagFoldedProof F ∧ filteredDiagOmittedRankOneMass F = 1 - 1 / (q : ℝ) := by
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨1, by omega⟩
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let j₁ : Fin ℓ := ⟨1, by omega⟩
  have huv : v ≠ u := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have hj : j₁ ≠ j₀ := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  exact ⟨filteredDiagMixedProof u v j₀ j₁, filteredDiagMixedProof_folded u v j₀ j₁,
    filteredDiagOmittedRankOneMass_mixedProof huv hj⟩

/-- The omitted-mass formula also applies to composite squarefree moduli. -/
theorem exists_foldedProof_omittedRankOneMass_of_squarefree
    {q m r ℓ : ℕ} [NeZero q] (hq : Squarefree q) (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ,
      filteredDiagFoldedProof F ∧ filteredDiagOmittedRankOneMass F = 1 - 1 / (q : ℝ) := by
  have : IsReduced (ZMod q) := isReduced_zmod.mpr (Or.inl hq)
  exact exists_foldedProof_omittedRankOneMass_eq_one_sub_inv hm hℓ

/-- For two answer coordinates over `ZMod 4`, six of the sixteen answer
frequencies are retained, so exactly five eighths of the mass is omitted. -/
theorem filteredDiagOmittedRankOneMass_mixedProof_zmod_four
    {m r : ℕ} {u v : Fin m} (huv : v ≠ u) :
    filteredDiagOmittedRankOneMass (filteredDiagMixedProof (q := 4) (r := r) u v (0 : Fin 2) 1) =
      5 / 8 := by
  rw [filteredDiagOmittedRankOneMass_mixedProof_eq_eventProb huv]
  let P (α : Fin 2 → ZMod 4) : Prop :=
    ¬ ∃ a : ZMod 4, ∀ j : Fin 2, a * α j = if j = 1 then α 0 else 0
  change Probability.eventProb P = _
  let inst (α : Fin 2 → ZMod 4) : Decidable (P α) := by
    unfold P
    infer_instance
  rw [Probability.eventProb_eq_filterCard_div P]
  have hcount : (Finset.univ.filter P).card = 10 := by decide
  rw [hcount]
  norm_num [Fintype.card_fun, ZMod.card]

end

end UniqueGames.ConstantRegime
