import UniqueGames.LongCode.Soundness.LocalReduction
import UniqueGames.LongCode.Soundness.Composition

/-!
# Soundness of the long-code gadget from local soundness

Concrete long-code inner-gadget soundness, assuming the local soundness property
(`LongCodeLocalSoundness` or its folded form `LongCodeFoldedLocalSoundness`).

This instantiates the abstract composition theorems with the cloud and right-vertex candidate
lists built from low-degree influences: right lists have threshold `τ / 2` and size at most
`M ≥ 2 L (1 - 1/q) / τ`.
-/

namespace UniqueGames
section

noncomputable section

/-- Soundness of the long-code composition, list-decoding form: assuming local soundness at
`(ρ, B, δ, Ldeg, τ)`, if the verifier accepts a folded proof family with probability above
`B + 2δ`, then some outer labeling has value at least `(δ / (1 - B)) · (τ / 2) / M`, for any
`M ≥ 2 Ldeg (1 - 1/q) / τ`. -/
theorem exists_longCodeOuterLabeling_of_localSoundness
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M) 
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    ∃ lambdaU : G.U → Fin R, ∃ lambdaV : G.V → Fin R,
      (δ / (1 - B)) * (τ / 2) / M ≤ longCodeOuterValue G lambdaU lambdaV := by
  let Lists : G.V → Finset (Fin R) :=
    fun v => longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)
  have hLists :
      ∀ v, (Lists v).card ≤ M := by
    intro v
    have hcard_real :
        ((Lists v).card : ℝ) ≤ ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ := by
      simpa [Lists] using
        longCodeRightCandidateSet_card_le
          (q := q) (R := R) (D := D) G F hF v Ldeg τ hτ
    have hMreal : ((Lists v).card : ℝ) ≤ M := le_trans hcard_real hMbound
    exact_mod_cast hMreal
  refine exists_longCodeOuterLabeling_of_acceptance_gap
    (q := q) (R := R) (D := D) (M := M) (G := G)
    (ρ := ρ) (B := B) (δ := δ) (c := τ / 2) (F := F)
    Lists hρ hB hδ (by positivity) hM hLists ?_ hacc
  intro u hu
  have hnonempty :=
    longCodeCloudCandidate_nonempty_of_acceptance_gt
      (q := q) (R := R) (D := D) (G := G)
      (ρ := ρ) (B := B) (δ := δ) (L := Ldeg) (τ := τ)
      hlocal F hF ((Finset.mem_filter.mp hu).2)
  rcases hnonempty with ⟨ell, hell⟩
  refine ⟨ell, ?_⟩
  exact longCodeCloudCandidate_propagates_to_rightLists
    (q := q) (R := R) (D := D) G F u Ldeg τ ell hell

/-- The variant of `exists_longCodeOuterLabeling_of_localSoundness` assuming the folded local
soundness property `LongCodeFoldedLocalSoundness`. -/
theorem exists_longCodeOuterLabeling_of_foldedLocalSoundness
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    ∃ lambdaU : G.U → Fin R, ∃ lambdaV : G.V → Fin R,
      (δ / (1 - B)) * (τ / 2) / M ≤ longCodeOuterValue G lambdaU lambdaV := by
  let Lists : G.V → Finset (Fin R) :=
    fun v => longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)
  have hLists :
      ∀ v, (Lists v).card ≤ M := by
    intro v
    have hcard_real :
        ((Lists v).card : ℝ) ≤ ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ := by
      simpa [Lists] using
        longCodeRightCandidateSet_card_le
          (q := q) (R := R) (D := D) G F hF v Ldeg τ hτ
    have hMreal : ((Lists v).card : ℝ) ≤ M := le_trans hcard_real hMbound
    exact_mod_cast hMreal
  refine exists_longCodeOuterLabeling_of_acceptance_gap
    (q := q) (R := R) (D := D) (M := M) (G := G)
    (ρ := ρ) (B := B) (δ := δ) (c := τ / 2) (F := F)
    Lists hρ hB hδ (by positivity) hM hLists ?_ hacc
  intro u hu
  have hnonempty :=
    longCodeCloudCandidate_nonempty_of_acceptance_gt_foldedLocal
      (q := q) (R := R) (D := D) (G := G)
      (ρ := ρ) (B := B) (δ := δ) (L := Ldeg) (τ := τ)
      hlocal F hF ((Finset.mem_filter.mp hu).2)
  rcases hnonempty with ⟨ell, hell⟩
  refine ⟨ell, ?_⟩
  exact longCodeCloudCandidate_propagates_to_rightLists
    (q := q) (R := R) (D := D) G F u Ldeg τ ell hell

/-- Soundness of the long-code composition: assuming local soundness, if every outer labeling
has value below `(δ / (1 - B)) · (τ / 2) / M`, the verifier accepts every folded proof family
with probability at most `B + 2δ`. -/
theorem longCodeVerifierAcceptance_le_of_localSoundness_outerValue_lt
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M)
    (hval :
      ∀ lambdaU : G.U → Fin R, ∀ lambdaV : G.V → Fin R,
        longCodeOuterValue G lambdaU lambdaV < (δ / (1 - B)) * (τ / 2) / M) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  refine longCodeVerifierAcceptance_le_baseline_of_outerValue_lt
    (q := q) (R := R) (D := D) (M := M) (G := G)
    (ρ := ρ) (B := B) (δ := δ) (c := τ / 2) (F := F)
    (L := fun v => longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2))
    hρ hB hδ (by positivity) hM ?_ ?_ hval
  · intro v
    have hcard_real :
        (((longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)).card : ℝ))
          ≤ ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ := by
      simpa using
        longCodeRightCandidateSet_card_le
          (q := q) (R := R) (D := D) G F hF v Ldeg τ hτ
    have hMreal :
        (((longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)).card : ℝ)) ≤ M :=
      le_trans hcard_real hMbound
    exact_mod_cast hMreal
  · intro u hu
    have hnonempty :=
      longCodeCloudCandidate_nonempty_of_acceptance_gt
        (q := q) (R := R) (D := D) (G := G)
        (ρ := ρ) (B := B) (δ := δ) (L := Ldeg) (τ := τ)
        hlocal F hF ((Finset.mem_filter.mp hu).2)
    rcases hnonempty with ⟨ell, hell⟩
    refine ⟨ell, ?_⟩
    exact longCodeCloudCandidate_propagates_to_rightLists
      (q := q) (R := R) (D := D) G F u Ldeg τ ell hell

/-- The variant of `longCodeVerifierAcceptance_le_of_localSoundness_outerValue_lt` assuming the
folded local soundness property `LongCodeFoldedLocalSoundness`. -/
theorem longCodeVerifierAcceptance_le_of_foldedLocalSoundness_outerValue_lt
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ τ : ℝ) (Ldeg : ℕ) (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (hlocal : LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ Ldeg τ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ) (hM : 0 < M)
    (hMbound : ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ ≤ M)
    (hval :
      ∀ lambdaU : G.U → Fin R, ∀ lambdaV : G.V → Fin R,
        longCodeOuterValue G lambdaU lambdaV < (δ / (1 - B)) * (τ / 2) / M) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  refine longCodeVerifierAcceptance_le_baseline_of_outerValue_lt
    (q := q) (R := R) (D := D) (M := M) (G := G)
    (ρ := ρ) (B := B) (δ := δ) (c := τ / 2) (F := F)
    (L := fun v => longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2))
    hρ hB hδ (by positivity) hM ?_ ?_ hval
  · intro v
    have hcard_real :
        (((longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)).card : ℝ))
          ≤ ((2 : ℝ) * Ldeg * (1 - 1 / q)) / τ := by
      simpa using
        longCodeRightCandidateSet_card_le
          (q := q) (R := R) (D := D) G F hF v Ldeg τ hτ
    have hMreal :
        (((longCodeRightCandidateSet (q := q) G F v Ldeg (τ / 2)).card : ℝ)) ≤ M :=
      le_trans hcard_real hMbound
    exact_mod_cast hMreal
  · intro u hu
    have hnonempty :=
      longCodeCloudCandidate_nonempty_of_acceptance_gt_foldedLocal
        (q := q) (R := R) (D := D) (G := G)
        (ρ := ρ) (B := B) (δ := δ) (L := Ldeg) (τ := τ)
        hlocal F hF ((Finset.mem_filter.mp hu).2)
    rcases hnonempty with ⟨ell, hell⟩
    refine ⟨ell, ?_⟩
    exact longCodeCloudCandidate_propagates_to_rightLists
      (q := q) (R := R) (D := D) G F u Ldeg τ ell hell

end

end
end UniqueGames
