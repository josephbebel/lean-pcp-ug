import UniqueGames.InfluenceList.Local

/-!
# Analytic inputs for influence-list soundness

This file states the analytic input of the influence-list soundness analysis of the q-ary
long-code test, the two-function no-common-influence theorem, as a proposition, and proves the
finite q-ary reductions from it to the local influence-list soundness statement.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/--
Two-function no-common-influence analytic input for one q-ary fiber pair.

The intended instantiation is the two-function Majority-is-Stablest /
Gaussian bound theorem: if no transported coordinate has large low-degree
influence in both endpoint functions, then the cross-noise inner product is at
most the fiber benchmark.
-/
def TwoFunctionNoCommonInfluenceInvarianceQary
    (q : ℕ) [NeZero q] (ρ fiberBound : ℝ) (L : ℕ) (θ : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Equiv.Perm (Fin R)) (f g : LongCodeRealFunc q R),
      (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ 1) →
      (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ 1) →
      longCodeMean f = 1 / q →
      longCodeMean g = 1 / q →
      (∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) L f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) L g (π i))
            ≤ θ) →
        longCodeInner (q := q) (R := R) f
          (longCodeNoise (q := q) (R := R) ρ
            (longCodePermuteRealFunc (q := q) (R := R) π g))
          ≤ fiberBound

/--
Local no-common-influence bound for q-ary partition endpoints.

This is the partition-level form used by list decoding: under the usual
partition range and balance hypotheses, no common transported influence implies
the whole partition cross acceptance is at most `σ`.
-/
def LongCodeNoCommonInfluenceLocalBound
    (q : ℕ) [NeZero q] (ρ σ : ℝ) (L : ℕ) (θ : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Equiv.Perm (Fin R))
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
      LongCodeNoCommonInfluence (q := q) (R := R) L θ π h0 h1 →
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1 ≤ σ

/--
The two-function analytic theorem, applied fiberwise, gives the partition-level
no-common local bound.
-/
theorem noCommonLocalBound_of_twoFunction
    {q : ℕ} [NeZero q] {ρ fiberBound σ θ : ℝ} {L : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ fiberBound L θ)
    (hfiber_sum : (q : ℝ) * fiberBound ≤ σ) :
    LongCodeNoCommonInfluenceLocalBound q ρ σ L θ := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal hno
  unfold longCodeTransportedPartitionCrossAcceptance
    longCodePartitionCrossAcceptance longCodeTransportPartition
  calc
    ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (h0 a)
          (longCodeNoise (q := q) (R := R) ρ
            (longCodePermuteRealFunc (q := q) (R := R) π (h1 a)))
        ≤ ∑ _a : LongCodeValue q, fiberBound := by
          refine Finset.sum_le_sum ?_
          intro a _ha
          exact hanalytic π (h0 a) (h1 a)
            (fun x => h0non a x)
            (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
            (fun x => h1non a x)
            (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
            (h0bal a) (h1bal a)
            (fun i => hno i a)
    _ = (q : ℝ) * fiberBound := by
          simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
    _ ≤ σ := hfiber_sum

/--
A no-common local theorem implies thresholded local list soundness.

The compatible case is discharged by an independent `[0,1]` local-value bound;
the incompatible case uses the score-list implication
`noCommonInfluence_of_not_compatible`.
-/
theorem influenceListLocalSoundness_of_noCommon
    {q : ℕ} [NeZero q] {ρ σ τ θ : ℝ} {L : ℕ}
    (hnoCommon : LongCodeNoCommonInfluenceLocalBound q ρ σ L θ)
    (hlocal_le_one :
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (h0 h1 : LongCodeInfluencePartition q R),
          LongCodeInfluencePartitionNonneg h0 →
          LongCodeInfluencePartitionNonneg h1 →
          LongCodeInfluencePartitionSumsToOne h0 →
          LongCodeInfluencePartitionSumsToOne h1 →
          LongCodeInfluencePartitionBalanced h0 →
          LongCodeInfluencePartitionBalanced h1 →
            longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1 ≤ 1)
    (hσ_le : σ ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  classical
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  by_cases hcompat :
      longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1
  · rw [ite_eq_left hcompat]
    have hle_one := hlocal_le_one π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    nlinarith
  · rw [ite_eq_right hcompat]
    have hnc :
        LongCodeNoCommonInfluence (q := q) (R := R) L θ π h0 h1 :=
      noCommonInfluence_of_not_compatible
        (q := q) (R := R) L π h0 h1 hcompat
    have hlocal :=
      hnoCommon π h0 h1 h0non h1non h0sum h1sum h0bal h1bal hnc
    nlinarith

/--
No-common local soundness with the standard partition range bound supplying the
compatible case.
-/
theorem influenceListLocalSoundness_of_noCommon_unitInterval
    {q : ℕ} [NeZero q] {ρ σ τ θ : ℝ} {L : ℕ}
    (hnoCommon : LongCodeNoCommonInfluenceLocalBound q ρ σ L θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hσ_le : σ ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  exact influenceListLocalSoundness_of_noCommon
    (q := q) (ρ := ρ) (σ := σ) (τ := τ) (θ := θ) (L := L)
    hnoCommon
    (hlocal_le_one := by
      intro R _instR π h0 h1 h0non h1non h0sum h1sum _h0bal _h1bal
      exact longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum)
    hσ_le

/--
End-to-end local list soundness from the per-fiber two-function theorem.
-/
theorem influenceListLocalSoundness_of_twoFunction
    {q : ℕ} [NeZero q] {ρ fiberBound τ θ : ℝ} {L : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ fiberBound L θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hfiber_sum : (q : ℝ) * fiberBound ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  exact influenceListLocalSoundness_of_noCommon_unitInterval
    (q := q) (ρ := ρ) (σ := (q : ℝ) * fiberBound)
    (τ := τ) (θ := θ) (L := L)
    (noCommonLocalBound_of_twoFunction
      (q := q) (ρ := ρ) (fiberBound := fiberBound)
      (σ := (q : ℝ) * fiberBound) (θ := θ) (L := L)
      hanalytic le_rfl)
    hρ hfiber_sum

end

end
end UniqueGames
