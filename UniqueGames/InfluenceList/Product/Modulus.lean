import UniqueGames.InfluenceList.Product.Basic

/-!
# Product-overlap local soundness with a general error modulus

The natural analytic theorem is linear in the compatible product score, but a theorem of the
form `baseline + Phi(productScore)` also suffices as long as `Phi` is monotone on the nonnegative
range.  This file develops that more flexible statement alongside the linear one of
`UniqueGames.InfluenceList.Product.Basic`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Monotonicity condition needed for product-score thresholding. -/
def InfluenceScoreErrorModulusMonotone (Phi : ℝ → ℝ) : Prop :=
  ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Phi x ≤ Phi y

/--
Product-influence local bound with an arbitrary monotone error
modulus `Phi`.
-/
def LongCodeProductInfluenceModulusLocalBound
    (q : ℕ) [NeZero q] (ρ σ : ℝ) (Phi : ℝ → ℝ) (L : ℕ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Equiv.Perm (Fin R))
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤
        σ + Phi (longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1)

/--
Thresholded local value `σ + Phi(2 θ B)` obtained from a product-overlap modulus theorem, where
`B = longCodeInfluenceScoreBudget q L`.
-/
def longCodeProductModulusThresholdBenchmark
    (q : ℕ) [NeZero q] (L : ℕ) (σ : ℝ) (Phi : ℝ → ℝ) (θ : ℝ) : ℝ :=
  σ + Phi (θ * longCodeInfluenceScoreBudget q L +
    θ * longCodeInfluenceScoreBudget q L)

/-- The linear product theorem is the special case `Phi t = Lambda * t`. -/
theorem productModulusLocalBound_of_linear
    {q : ℕ} [NeZero q] {ρ σ Λ : ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceLocalBound q ρ σ Λ L) :
    LongCodeProductInfluenceModulusLocalBound q ρ σ (fun t => Λ * t) L := by
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  exact hprod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal

/-- Nonnegative linear maps are monotone on the nonnegative range. -/
theorem influenceScoreErrorModulusMonotone_linear
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    InfluenceScoreErrorModulusMonotone (fun t : ℝ => Λ * t) := by
  intro x y _hx hxy
  exact mul_le_mul_of_nonneg_left hxy hΛ

/--
A product-overlap modulus theorem implies thresholded local list soundness once
the score mass and parameter budget are supplied.
-/
theorem influenceListLocalSoundness_of_productInfluenceModulus
    {q : ℕ} [NeZero q] {ρ σ θ τ : ℝ} {Phi : ℝ → ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceModulusLocalBound q ρ σ Phi L)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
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
    (hθ : 0 < θ)
    (hτ : longCodeProductModulusThresholdBenchmark q L σ Phi θ ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  classical
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  by_cases hcompat :
      longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1
  · rw [ite_eq_left hcompat]
    have hle_one :=
      hlocal_le_one π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    have hone : τ + (1 - τ) * (1 : ℝ) = 1 := by ring
    simpa [hone] using hle_one
  · rw [ite_eq_right hcompat]
    have hprod_bound :=
      hprod π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    have hmass0 :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h0non h0sum h0bal
    have hmass1 :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := R) L h1non h1sum h1bal
    have hoverlap :=
      longCodeInfluenceScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
        (q := q) (R := R) L hθ π h0 h1 hmass0 hmass1 hcompat
    have hoverlap_nonneg :
        0 ≤ longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
      longCodeInfluenceScoreOverlap_nonneg (q := q) (R := R) L π h0 h1
    have hPhi :
        Phi (longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1)
          ≤
        Phi (θ * longCodeInfluenceScoreBudget q L +
          θ * longCodeInfluenceScoreBudget q L) := by
      exact hPhi_mono hoverlap_nonneg
        (by simpa [longCodeInfluenceScoreBudget] using hoverlap)
    have hbudget :
        σ + Phi (θ * longCodeInfluenceScoreBudget q L +
          θ * longCodeInfluenceScoreBudget q L) ≤ τ := by
      simpa [longCodeProductModulusThresholdBenchmark] using hτ
    have hle_tau :
        longCodeTransportedPartitionCrossAcceptance (q := q) (R := R) π ρ h0 h1
          ≤ τ := by
      linarith
    have hzero : τ + (1 - τ) * (0 : ℝ) = τ := by ring
    simpa [hzero] using hle_tau

/--
Product-modulus local soundness with the standard partition range bound
supplying the compatible-case `≤ 1` proof.
-/
theorem influenceListLocalSoundness_of_productInfluenceModulus_unitInterval
    {q : ℕ} [NeZero q] {ρ σ θ τ : ℝ} {Phi : ℝ → ℝ} {L : ℕ}
    (hprod : LongCodeProductInfluenceModulusLocalBound q ρ σ Phi L)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hτ : longCodeProductModulusThresholdBenchmark q L σ Phi θ ≤ τ) :
    LongCodeInfluenceListLocalSoundness q ρ τ L θ := by
  exact influenceListLocalSoundness_of_productInfluenceModulus
    (q := q) (ρ := ρ) (σ := σ) (θ := θ) (τ := τ) (Phi := Phi) (L := L)
    hprod hPhi_mono
    (hlocal_le_one := by
      intro R _instR π h0 h1 h0non h1non h0sum h1sum _h0bal _h1bal
      exact longCodeTransportedPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum)
    hθ hτ

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/-- Global pair-edge soundness from a product-overlap modulus theorem. -/
theorem innerValue_le_of_productInfluenceModulus_listSound
    {q : ℕ} [NeZero q] {ρ σ θ τ ν : ℝ} {Phi : ℝ → ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceModulusLocalBound q ρ σ Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hτ : longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.innerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_listSound
    (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    (influenceListLocalSoundness_of_productInfluenceModulus_unitInterval
      (q := q) (ρ := ρ) (σ := σ) (θ := θ)
      (τ := τ) (Phi := Phi) (L := Ldeg)
      hprod hPhi_mono hρ hθ hτ)
    hListSound P hθ
    (by simpa [longCodeInfluenceScoreBudget] using hN)
    hτ_le_one

/-- Folded-proof soundness from a product-overlap modulus theorem. -/
theorem foldedInnerValue_le_of_productInfluenceModulus_listSound
    {q : ℕ} [NeZero q] {ρ σ θ τ ν : ℝ} {Phi : ℝ → ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProductInfluenceModulusLocalBound q ρ σ Phi Ldeg)
    (hPhi_mono : InfluenceScoreErrorModulusMonotone Phi)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hτ : longCodeProductModulusThresholdBenchmark q Ldeg σ Phi θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.innerValue_le_of_productInfluenceModulus_listSound
    (q := q) (ρ := ρ) (σ := σ) (θ := θ)
    (τ := τ) (ν := ν) (Phi := Phi) (Ldeg := Ldeg) (N := N)
    hprod hPhi_mono hρ hθ hτ hListSound
    F.toVertexPartitionFamily hN hτ_le_one

end PermutationOuter

end

end
end UniqueGames
