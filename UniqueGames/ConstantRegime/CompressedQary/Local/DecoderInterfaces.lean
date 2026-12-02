import UniqueGames.ConstantRegime.CompressedQary.Local.QuotientDecoder
import UniqueGames.ConstantRegime.CompressedQary.Local.PairDecoder

/-!
# UniqueGames.ConstantRegime.CompressedQary.Local.DecoderInterfaces

Concrete decoder instances for the compressed local quotient-table route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Local cloud acceptance is nonnegative for noise parameters in `[0, 1]`. -/
theorem longCodeCloudAcceptance_nonneg
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ) (F : LongCodeProofFamily (q := q) G) (u : G.U)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ longCodeCloudAcceptance (q := q) G ρ F u := by
  unfold longCodeCloudAcceptance longCodeInner longCodeNoise
  apply Finset.sum_nonneg
  intro a _ha
  refine Probability.avg_nonneg ?_
  intro x
  apply mul_nonneg
  · exact longCodeCloudFiber_nonneg (q := q) G F u a x
  · apply Finset.sum_nonneg
    intro y _hy
    exact mul_nonneg
      (longCodeKernel_nonneg_of_unitInterval hρ x y)
      (longCodeCloudFiber_nonneg (q := q) G F u a y)

/-- Quotient-table local acceptance is nonnegative for noise parameters in `[0, 1]`. -/
theorem localQuotientTableAcceptance_nonneg
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1 := by
  simpa [localQuotientTableAcceptance] using
    longCodeCloudAcceptance_nonneg
      (q := q) (R := R) (D := 2)
      (localQuotientStarOuter ιA θ) ρ
      (localQuotientProofFamily ιA θ t0 t1) () hρ

/--
The always-valid quotient-table pair-list decoder that decodes every table to all local labels.

This is intentionally weak but unconditional: it depends only on the `[0, 1]` local acceptance
range, and records the baseline decoder surface while the useful overlap theorem remains the
local analytic frontier.
-/
def localQuotientTableAllLabelsPairDecoder
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ιA : A ≃ Fin R)
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    SmallLocalPairListDecoder A (LongCodeFunc q R) (Equiv.Perm A) :=
  SmallLocalPairListDecoder.allLabels
    (A := A) (Table := LongCodeFunc q R) (Edge := Equiv.Perm A)
    (theta := fun θ => θ)
    (localValue := fun θ t0 t1 =>
      localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)
    (hlocal_nonneg := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_nonneg
        (q := q) ιA θ ρ t0 t1 hρ)
    (hlocal_le_one := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_le_one
        (q := q) ιA θ ρ t0 t1 hρ)

/--
Concrete quotient-table distributional decoder from any strict local acceptance cap.
-/
def localQuotientTableUniformDistributionalDecoderOfStrictCap
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (ιA : A ≃ Fin R)
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (hC0 : 0 ≤ C) (hC1 : C < 1)
    (hcap :
      ∀ θ t0 t1,
        localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1 ≤ C) :
    SmallLocalDistributionalDecoder A (LongCodeFunc q R) (Equiv.Perm A) :=
  SmallLocalDistributionalDecoder.uniformOfStrictCap
    (A := A) (Table := LongCodeFunc q R) (Edge := Equiv.Perm A)
    (theta := fun θ => θ)
    (localValue := fun θ t0 t1 =>
      localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)
    C hC0 hC1
    (hlocal_nonneg := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_nonneg
        (q := q) ιA θ ρ t0 t1 hρ)
    (hlocal_le_C := by
      intro θ t0 t1
      exact hcap θ t0 t1)

/--
Concrete quotient-table distributional decoder with the optimized uniform threshold from a
strict local acceptance cap.
-/
def localQuotientTableUniformDistributionalDecoderOfStrictCapOptimized
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (C : ℝ) (hcard_two : 2 ≤ Fintype.card A) (hC1 : C < 1)
    (hcap :
      ∀ θ t0 t1,
        localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1 ≤ C) :
    SmallLocalDistributionalDecoder A (LongCodeFunc q R) (Equiv.Perm A) :=
  SmallLocalDistributionalDecoder.uniformOfStrictCapOptimized
    (A := A) (Table := LongCodeFunc q R) (Edge := Equiv.Perm A)
    (theta := fun θ => θ)
    (localValue := fun θ t0 t1 =>
      localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)
    C hcard_two hC1
    (hlocal_nonneg := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_nonneg
        (q := q) ιA θ ρ t0 t1 hρ)
    (hlocal_le_C := by
      intro θ t0 t1
      exact hcap θ t0 t1)

/--
Concrete quotient-table pair-list decoder obtained from an overlap-score local theorem.

This is the formal downstream bridge for the remaining local target
`localQuotientTableAcceptance_le_overlapScores`.
-/
def localQuotientTablePairListDecoderOfOverlapScores
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R)
    (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (score : LongCodeFunc q R → A → ℝ)
    {C τ0 Λ κ : ℝ}
    (hscore_nonneg : ∀ t a, 0 ≤ score t a)
    (hmass : ∀ t, (∑ a : A, score t a) ≤ C)
    (hoverlap :
      ∀ θ t0 t1,
        localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1 ≤
          τ0 + Λ * (∑ a : A, score t0 a * score t1 (θ a)))
    (hτ_nonneg : 0 ≤ τ0 + 2 * Λ * C * κ)
    (hτ_lt_one : τ0 + 2 * Λ * C * κ < 1)
    (hκ_pos : 0 < κ)
    (hΛ_nonneg : 0 ≤ Λ) :
    SmallLocalPairListDecoder A (LongCodeFunc q R) (Equiv.Perm A) :=
  SmallLocalPairListDecoder.ofOverlapBound
    (A := A) (Table := LongCodeFunc q R) (Edge := Equiv.Perm A)
    (theta := fun θ => θ)
    (localValue := fun θ t0 t1 =>
      localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)
    score
    hscore_nonneg hmass
    (hlocal_nonneg := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_nonneg
        (q := q) ιA θ ρ t0 t1 hρ)
    (hlocal_le_one := by
      intro θ t0 t1
      exact localQuotientTableAcceptance_le_one
        (q := q) ιA θ ρ t0 t1 hρ)
    hoverlap
    hτ_nonneg hτ_lt_one hκ_pos hΛ_nonneg

/-- Abstract useful pair-list decoder hypothesis for a fixed local value surface. -/
structure UsefulLocalPairListDecoderExists
    (A Table Edge : Type*) [Fintype A] [DecidableEq A]
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ) : Prop where
  exists_decoder :
    ∀ η : ℝ, 0 < η →
      ∃ D : SmallLocalPairListDecoder A Table Edge,
        D.theta = theta ∧ D.localValue = localValue ∧ D.tau ≤ η

/-- Abstract useful distributional decoder hypothesis for a fixed local value surface. -/
structure UsefulLocalDistributionalDecoderExists
    (A Table Edge : Type*) [Fintype A] [DecidableEq A]
    (theta : Edge → Equiv.Perm A)
    (localValue : Edge → Table → Table → ℝ) : Prop where
  exists_decoder :
    ∀ η : ℝ, 0 < η →
      ∃ D : SmallLocalDistributionalDecoder A Table Edge,
        D.theta = theta ∧ D.localValue = localValue ∧ D.tau ≤ η

/-- Useful pair-list decoder hypothesis specialized to quotient-table star acceptance. -/
def UsefulLocalQuotientTablePairListDecoderExists
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (ρ : ℝ) : Prop :=
  UsefulLocalPairListDecoderExists
    A (LongCodeFunc q R) (Equiv.Perm A)
    (fun θ => θ)
    (fun θ t0 t1 => localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)

/-- Useful distributional decoder hypothesis specialized to quotient-table star acceptance. -/
def UsefulLocalQuotientTableDistributionalDecoderExists
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (ρ : ℝ) : Prop :=
  UsefulLocalDistributionalDecoderExists
    A (LongCodeFunc q R) (Equiv.Perm A)
    (fun θ => θ)
    (fun θ t0 t1 => localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1)

end

end UniqueGames.ConstantRegime
