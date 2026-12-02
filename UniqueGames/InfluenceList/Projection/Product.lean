import UniqueGames.InfluenceList.Projection.Sampler
import UniqueGames.InfluenceList.Product.Basic

/-!
# Soundness of the long-code test over bounded-multiplicity projection Label Cover

This file is the single-label-set version of
`UniqueGames.InfluenceList.Projection.LabelCoverProduct`. Its input is a local bound on one
projection edge: the cross acceptance of the endpoint partitions is at most
`σ + Λ · ∑ᵢ score₀(i) · score₁(π i)` (`LongCodeProjectionProductInfluenceLocalBound`). Using the
multiplicity bound `D` on the projections, it derives local list soundness, then combines it with
list soundness of a `BoundedMultiplicityProjectionOuter` instance to bound the acceptance
probability of the composed test by `τ + (1 - τ) ν`.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/--
The local product-influence bound on projection edges: for every `π : Fin R → Fin R` and all
balanced q-ary partitions `h0`, `h1`, the cross acceptance at noise `ρ` is at most
`σ + Λ · ∑ᵢ S₀(i) S₁(π i)`, where `S₀`, `S₁` are the degree-`L` influence scores. This is a
universal statement over all label sizes and partitions, used as a hypothesis.
-/
def LongCodeProjectionProductInfluenceLocalBound
    (q : ℕ) [NeZero q] (ρ σ Λ : ℝ) (L : ℕ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Fin R → Fin R)
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
        longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ π h0 h1
          ≤
        σ + Λ * longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1

/--
Local list soundness on projection edges with fibre multiplicity at most `D`: the cross
acceptance of balanced q-ary partitions is at most `τ` when their degree-`L`, threshold-`θ`
score lists are incompatible along `π` (the bound is `τ + (1 - τ) · [compatible]`).
-/
def LongCodeProjectionInfluenceListLocalSoundness
    (q : ℕ) [NeZero q] (ρ τ : ℝ) (L : ℕ) (θ : ℝ) (D : ℕ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ (π : Fin R → Fin R)
      (_hmult :
        ∀ j : Fin R,
          (Finset.univ.filter fun i : Fin R => π i = j).card ≤ D)
      (h0 h1 : LongCodeInfluencePartition q R),
      LongCodeInfluencePartitionNonneg h0 →
      LongCodeInfluencePartitionNonneg h1 →
      LongCodeInfluencePartitionSumsToOne h0 →
      LongCodeInfluencePartitionSumsToOne h1 →
      LongCodeInfluencePartitionBalanced h0 →
      LongCodeInfluencePartitionBalanced h1 →
        longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ π h0 h1
          ≤
        τ + (1 - τ) *
          (if longCodeProjectionScoreListsCompatible
              (q := q) (R := R) L θ π h0 h1
           then 1 else 0)

/-- The acceptance bound `σ + Λ (θ B + θ D B)`, with `B = longCodeInfluenceScoreBudget q L`, for an
edge whose score lists are incompatible. -/
def longCodeProjectionProductThresholdBenchmark
    (q : ℕ) [NeZero q] (L D : ℕ) (σ Λ θ : ℝ) : ℝ :=
  σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
    θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L))

/--
The local product-influence bound implies local list soundness with parameter `τ`, provided
`θ > 0`, `Λ ≥ 0`, the cross acceptance never exceeds `1`, and
`longCodeProjectionProductThresholdBenchmark q L D σ Λ θ ≤ τ`.
-/
theorem projectionInfluenceListLocalSoundness_of_productInfluence
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L D : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBound q ρ σ Λ L)
    (hlocal_le_one :
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Fin R → Fin R)
          (h0 h1 : LongCodeInfluencePartition q R),
          LongCodeInfluencePartitionNonneg h0 →
          LongCodeInfluencePartitionNonneg h1 →
          LongCodeInfluencePartitionSumsToOne h0 →
          LongCodeInfluencePartitionSumsToOne h1 →
          LongCodeInfluencePartitionBalanced h0 →
          LongCodeInfluencePartitionBalanced h1 →
            longCodeProjectionPartitionCrossAcceptance
              (q := q) (R := R) ρ π h0 h1 ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmark q L D σ Λ θ ≤ τ) :
    LongCodeProjectionInfluenceListLocalSoundness q ρ τ L θ D := by
  classical
  intro R _instR π hmult h0 h1 h0non h1non h0sum h1sum h0bal h1bal
  by_cases hcompat :
      longCodeProjectionScoreListsCompatible (q := q) (R := R) L θ π h0 h1
  · rw [ite_eq_left hcompat]
    have hle_one :=
      hlocal_le_one π h0 h1 h0non h1non h0sum h1sum h0bal h1bal
    nlinarith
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
      longCodeProjectionInfluenceScoreOverlap_le_threshold_mul_mass_of_no_compatible
        (q := q) (R := R) (D := D) L hθ π hmult h0 h1
        (B0 := longCodeInfluenceScoreBudget q L)
        (B1 := longCodeInfluenceScoreBudget q L)
        (by simpa [longCodeInfluenceScoreBudget] using hmass0)
        (by simpa [longCodeInfluenceScoreBudget] using hmass1)
        hcompat
    have hweighted :
        Λ * longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
          ≤
        Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) := by
      exact mul_le_mul_of_nonneg_left hoverlap hΛ_nonneg
    have hτ_raw :
        σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) ≤ τ := by
      simpa [longCodeProjectionProductThresholdBenchmark] using hτ
    calc
      longCodeProjectionPartitionCrossAcceptance (q := q) (R := R) ρ π h0 h1
          ≤
        σ + Λ * longCodeProjectionInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 :=
          hprod_bound
      _ ≤
        σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) :=
          by nlinarith [hweighted]
      _ ≤ τ := hτ_raw
      _ = τ + (1 - τ) * 0 := by ring

/-- The local product-influence bound implies local list soundness for `ρ ∈ [0, 1]`, where the
acceptance bound `≤ 1` holds automatically. -/
theorem projectionInfluenceListLocalSoundness_of_productInfluence_unitInterval
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L D : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBound q ρ σ Λ L)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmark q L D σ Λ θ ≤ τ) :
    LongCodeProjectionInfluenceListLocalSoundness q ρ τ L θ D := by
  exact projectionInfluenceListLocalSoundness_of_productInfluence
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (L := L) (D := D)
    hprod
    (hlocal_le_one := by
      intro R _instR π h0 h1 h0non h1non h0sum h1sum _h0bal _h1bal
      exact longCodeProjectionPartitionCrossAcceptance_le_one
        (q := q) (R := R) hρ π h0non h1non h0sum h1sum)
    hθ hΛ_nonneg hτ

namespace BoundedMultiplicityProjectionOuter

variable {R D : ℕ} [NeZero R] (G : BoundedMultiplicityProjectionOuter R D)

/--
Local list soundness, averaged over edges, bounds the test's acceptance probability by
`τ + (1 - τ) · λ`, where `λ` is the fraction of edges satisfied by the decoded score lists.
-/
theorem projectionInnerValue_le_tau_add_listValue
    {q : ℕ} [NeZero q] {ρ τ θ : ℝ} {Ldeg : ℕ}
    (hlocal : LongCodeProjectionInfluenceListLocalSoundness q ρ τ Ldeg θ D)
    (P : G.VertexPartitionFamily q) :
    G.projectionInnerValue (q := q) ρ P ≤
      τ + (1 - τ) *
        G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
  classical
  calc
    G.projectionInnerValue (q := q) ρ P
        ≤
      Probability.avg (fun e : G.E =>
        τ + (1 - τ) *
          (if G.listSatisfied
              (G.decodedScoreLists (q := q) Ldeg θ P) e then 1 else 0)) := by
          unfold projectionInnerValue
          apply influenceListAvg_le_avg_of_mono
          intro e
          have hpoint :=
            hlocal (G.proj e) (G.multiplicity e)
              (P.table (G.source e)) (P.table (G.target e))
              (P.nonneg (G.source e)) (P.nonneg (G.target e))
              (P.sumsToOne (G.source e)) (P.sumsToOne (G.target e))
              (P.balanced (G.source e)) (P.balanced (G.target e))
          simpa [G.listSatisfied_decodedScoreLists_iff (q := q) Ldeg θ P e] using hpoint
    _ =
      τ + (1 - τ) *
        G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) := by
          unfold listValue
          exact influenceListAvg_const_add_mul τ (1 - τ)
            (fun e : G.E =>
              if G.listSatisfied
                (G.decodedScoreLists (q := q) Ldeg θ P) e then 1 else 0)

/-- Soundness of the composed test: if local list soundness holds with `τ ≤ 1`, the Label Cover
instance is `(N, ν)`-list sound, `θ > 0` and `B / θ ≤ N`, where
`B = longCodeInfluenceScoreBudget q Ldeg = Ldeg (1 - 1/q)` bounds the total score of a partition,
then every partition family is accepted with probability at most `τ + (1 - τ) ν`. -/
theorem projectionInnerValue_le_of_listSound
    {q : ℕ} [NeZero q] {ρ τ θ ν : ℝ} {Ldeg N : ℕ}
    (hlocal : LongCodeProjectionInfluenceListLocalSoundness q ρ τ Ldeg θ D)
    (hListSound : G.ListSound N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.projectionInnerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  have hlocal_avg := G.projectionInnerValue_le_tau_add_listValue hlocal P
  have hlist :
      G.listValue (G.decodedScoreLists (q := q) Ldeg θ P) ≤ ν :=
    hListSound (G.decodedScoreLists (q := q) Ldeg θ P)
      (G.decodedScoreLists_card_le (q := q) Ldeg P hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
  have hmul :
      (1 - τ) * G.listValue (G.decodedScoreLists (q := q) Ldeg θ P)
        ≤
      (1 - τ) * ν := by
    exact mul_le_mul_of_nonneg_left hlist (sub_nonneg.mpr hτ_le_one)
  nlinarith

/-- Soundness of the composed test for folded long-code proofs: under the local product-influence
bound, `ρ ∈ [0, 1]`, `θ > 0`, `Λ ≥ 0`, `longCodeProjectionProductThresholdBenchmark ≤ τ ≤ 1`,
`(N, ν)`-list soundness, and `longCodeInfluenceScoreBudget q Ldeg / θ ≤ N`, every folded proof is
accepted with probability at most `τ + (1 - τ) ν`. -/
theorem foldedProjectionInnerValue_le_of_productInfluence_listSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBound q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmark q Ldeg D σ Λ θ ≤ τ)
    (hListSound : G.ListSound N ν)
    (F : G.FoldedProofFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedProjectionInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.projectionInnerValue_le_of_listSound
    (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    (projectionInfluenceListLocalSoundness_of_productInfluence_unitInterval
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (L := Ldeg) (D := D) hprod hρ hθ hΛ_nonneg hτ)
    hListSound F.toVertexPartitionFamily hθ hN hτ_le_one

end BoundedMultiplicityProjectionOuter

end

end
end UniqueGames
