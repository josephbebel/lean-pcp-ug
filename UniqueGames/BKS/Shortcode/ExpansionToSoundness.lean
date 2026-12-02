import UniqueGames.BKS.Shortcode.FiberAveraging
import UniqueGames.BKS.Shortcode.Hypotheses

/-!
# Expansion implies soundness of the unique shortcode test

This file proves the "Expansion to Soundness" step of Barak–Kothari–Steurer (BKS, "Small-set
expansion in shortcode graph and the 2-to-2 conjecture"): the Inverse Shortcode Hypothesis
(`InverseShortcodeHypothesis`) implies soundness of the unique variant of the shortcode test
(`UniqueSoundnessHypothesis`). The proof partitions the matrices by the value of the labeling,
picks a label fiber whose internal rank-one retention is at least the acceptance probability of
the test, applies the inverse hypothesis to that fiber, and decodes it by the constant affine
strategy `M ↦ z`.
-/

noncomputable section

namespace UniqueGames.BKS

open Boolean

variable {ell n : ℕ}

/-- A pair `(a, b)` of directions, `a ∈ F₂^ell` and `b ∈ F₂^n`, defining the rank-one step
`M ↦ M + a bᵀ`. -/
abbrev Direction (ell n : ℕ) := (Fin ell → F2) × (Fin n → F2)

open Classical in
/-- The probability, over a uniform direction `(a, b)`, that the unique test accepts at `M`:
`F (M + a bᵀ) = F M`. -/
def localUniqueRetention (F : Labeling ell n) (M : Mat ell n) : ℝ :=
  Probability.avg fun d : Direction ell n =>
    if F (step M d.1 d.2) = F M then (1 : ℝ) else 0

open Boolean
open Classical in
/-- The internal rank-one retention of a set `S` of matrices: the probability, over a uniform
`M ∈ S` and a uniform direction `(a, b)`, that `M + a bᵀ ∈ S`. -/
def internalRetention (S : Finset (Mat ell n)) : ℝ :=
  finsetAvg S fun M => Probability.avg fun d : Direction ell n =>
    if step M d.1 d.2 ∈ S then (1 : ℝ) else 0

/-- The set of matrices to which `F` assigns the label `z`. -/
def labelFiber (F : Labeling ell n) (z : Fin ell → F2) : Finset (Mat ell n) :=
  fiber F z

open Boolean
open Classical in
/-- The fraction of the matrices of the nice set `T` (its `Carrier`) that lie in `S`. -/
def densityOnNice (T : NiceSet ell n) (S : Finset (Mat ell n)) : ℝ :=
  Probability.avg fun M : T.Carrier => if M.1 ∈ S then (1 : ℝ) else 0

/-- The Inverse Shortcode Hypothesis at fixed parameters: every nonempty set of matrices with
internal retention at least `η` has density at least `δ` on some nonempty nice set of complexity
at most `r`. -/
def InverseShortcodeAt (η δ : ℝ) (r ell n : ℕ) : Prop :=
  ∀ S : Finset (Mat ell n), S.Nonempty → η ≤ internalRetention S →
    ∃ T : NiceSet ell n, T.complexity ≤ r ∧ Nonempty T.Carrier ∧
      δ ≤ densityOnNice T S

/-- **The Inverse Shortcode Hypothesis** of BKS: for every `η > 0` there are `δ > 0` and `r`
such that, for all large `ell` and then all large `n`, `InverseShortcodeAt η δ r ell n` holds. -/
def InverseShortcodeHypothesis : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℕ, ∃ ell₀ : ℕ, ∀ ell ≥ ell₀,
    ∃ n₀ : ℕ, ∀ n ≥ n₀, InverseShortcodeAt η δ r ell n

/-- The unique-test acceptance is the average of the one-matrix retentions. -/
theorem accUnique_eq_avg_localUniqueRetention (F : Labeling ell n) :
    accUnique F = Probability.avg (localUniqueRetention F) := by
  classical
  unfold accUnique
  rw [Probability.avg_prod_eq_avg_avg (f := fun M : Mat ell n => fun d : Direction ell n =>
    if AcceptsUnique F M d.1 d.2 then (1 : ℝ) else 0)]
  unfold localUniqueRetention AcceptsUnique
  apply congrArg Probability.avg
  funext M
  apply congrArg Probability.avg
  funext d
  by_cases h : F (step M d.1 d.2) = F M <;> simp [h]

/-- On a label fiber, internal set retention is exactly the conditional average
of the local unique-test retention. -/
theorem internalRetention_labelFiber (F : Labeling ell n) (z : Fin ell → F2) :
    internalRetention (labelFiber F z) =
      finsetAvg (labelFiber F z) (localUniqueRetention F) := by
  classical
  unfold internalRetention finsetAvg
  apply congrArg (fun x : ℝ => x / (labelFiber F z).card)
  apply Finset.sum_congr rfl
  intro M hM
  have hFM : F M = z := (Finset.mem_filter.1 hM).2
  apply congrArg Probability.avg
  funext d
  simp only [labelFiber, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hstep : F (step M d.1 d.2) = z
  · rw [ite_eq_left hstep, ite_eq_left (hstep.trans hFM.symm)]
  · rw [ite_eq_right hstep, ite_eq_right]
    exact fun h => hstep (h.trans hFM)

/-- The paper's level-set averaging step: one nonempty label fiber has internal
retention at least the global unique-test acceptance. -/
theorem exists_labelFiber_retention_ge_accUnique (F : Labeling ell n) :
    ∃ z : Fin ell → F2, (labelFiber F z).Nonempty ∧
      accUnique F ≤ internalRetention (labelFiber F z) := by
  obtain ⟨z, hz, hlarge⟩ := exists_fiber_finsetAvg_ge_avg F (localUniqueRetention F)
  refine ⟨z, hz, ?_⟩
  rw [accUnique_eq_avg_localUniqueRetention, internalRetention_labelFiber]
  exact hlarge

/-- A label fiber is decoded by the constant affine strategy `M ↦ z`. -/
theorem densityOnNice_labelFiber_eq_decoderDensity (T : NiceSet ell n)
    (F : Labeling ell n) (z : Fin ell → F2) :
    densityOnNice T (labelFiber F z) = decoderDensity T F 0 z := by
  classical
  unfold densityOnNice decoderDensity
  apply congrArg Probability.avg
  funext M
  simp [labelFiber, fiber, affine]

/-- The fixed-parameter expansion-to-unique-soundness implication. -/
theorem inverseShortcodeAt_implies_uniqueSoundnessAt {η δ : ℝ} {r ell n : ℕ}
    (hInv : InverseShortcodeAt η δ r ell n) : UniqueSoundnessAt η δ r ell n := by
  intro F hF
  obtain ⟨z, hSne, hret⟩ := exists_labelFiber_retention_ge_accUnique F
  obtain ⟨T, hTr, hTne, hdensity⟩ := hInv (labelFiber F z) hSne (hF.trans hret)
  refine ⟨T, hTr, hTne, 0, z, ?_⟩
  rw [← densityOnNice_labelFiber_eq_decoderDensity]
  exact hdensity

/-- **BKS, "Expansion to Soundness".** The Inverse Shortcode Hypothesis implies soundness of
the unique shortcode test. -/
theorem inverseShortcode_implies_uniqueSoundness
    (hInv : InverseShortcodeHypothesis) : UniqueSoundnessHypothesis := by
  intro η hη
  obtain ⟨δ, hδ, r, ell₀, hlarge⟩ := hInv η hη
  refine ⟨δ, hδ, r, ell₀, ?_⟩
  intro ell hell
  obtain ⟨n₀, hn⟩ := hlarge ell hell
  exact ⟨n₀, fun n hn₀ => inverseShortcodeAt_implies_uniqueSoundnessAt (hn n hn₀)⟩

end UniqueGames.BKS
