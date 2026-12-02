import UniqueGames.InfluenceList.Projection.LabelCoverSampler

/-!
# Soundness of the long-code test over bipartite projection Label Cover

This file derives soundness of the q-ary long-code test composed with a bipartite projection
Label Cover instance (`ProjectionOuter`) from two inputs: a local bound on one edge, saying that
the cross acceptance of the two endpoint partitions is at most `σ + Λ · (score overlap)`
(`LongCodeProjectionProductInfluenceLocalBoundLR`), and list soundness of the Label Cover
instance (`ProjectionOuter.ListSound`). The local bound gives local list soundness: acceptance
at most `τ` unless the thresholded score lists are compatible
(`projectionInfluenceListLocalSoundnessLR_of_productInfluence`). Averaging over edges and
decoding score lists then bounds the test's acceptance probability by `τ + (1 - τ) ν`
(`projectionInnerValue_le_of_listSound`,
`foldedProjectionInnerValue_le_of_productInfluence_listSound`).
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The local product-influence bound on projection edges: for every projection `π` and all
balanced q-ary partitions `hL`, `hR` at its endpoints, the cross acceptance at noise `ρ` is at most
`σ + Λ · ∑ᵢ score_{hL}(i) · score_{hR}(π i)`, with degree-`L` influence scores. This is a
universal statement over all label sizes and partitions, used as a hypothesis. -/
def LongCodeProjectionProductInfluenceLocalBoundLR
    (q : ℕ) [NeZero q] (ρ σ Λ : ℝ) (L : ℕ) : Prop :=
  ∀ {RL RR : ℕ},
    ∀ (π : Fin RL → Fin RR)
      (hL : LongCodeInfluencePartition q RL)
      (hR : LongCodeInfluencePartition q RR),
      LongCodeInfluencePartitionNonneg hL →
      LongCodeInfluencePartitionNonneg hR →
      LongCodeInfluencePartitionSumsToOne hL →
      LongCodeInfluencePartitionSumsToOne hR →
      LongCodeInfluencePartitionBalanced hL →
      LongCodeInfluencePartitionBalanced hR →
        longCodeProjectionPartitionCrossAcceptanceLR
          (q := q) (RL := RL) (RR := RR) ρ π hL hR
          ≤
        σ + Λ *
          longCodeProjectionInfluenceScoreOverlapLR
            (q := q) (RL := RL) (RR := RR) L π hL hR

/-- Local list soundness on projection edges: for every projection `π` with fibres of size at most
`D` and all balanced q-ary partitions `hL`, `hR`, the cross acceptance at noise `ρ` is at most `τ`
when the degree-`L`, threshold-`θ` score lists are incompatible along `π`, and at most `1`
otherwise (the bound is `τ + (1 - τ) · [compatible]`). -/
def LongCodeProjectionInfluenceListLocalSoundnessLR
    (q : ℕ) [NeZero q] (ρ τ : ℝ) (L : ℕ) (θ : ℝ) (D : ℕ) : Prop :=
  ∀ {RL RR : ℕ},
    ∀ (π : Fin RL → Fin RR)
      (_hmult :
        ∀ j : Fin RR,
          (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
      (hL : LongCodeInfluencePartition q RL)
      (hR : LongCodeInfluencePartition q RR),
      LongCodeInfluencePartitionNonneg hL →
      LongCodeInfluencePartitionNonneg hR →
      LongCodeInfluencePartitionSumsToOne hL →
      LongCodeInfluencePartitionSumsToOne hR →
      LongCodeInfluencePartitionBalanced hL →
      LongCodeInfluencePartitionBalanced hR →
        longCodeProjectionPartitionCrossAcceptanceLR
          (q := q) (RL := RL) (RR := RR) ρ π hL hR
          ≤
        τ + (1 - τ) *
          (if longCodeProjectionScoreListsCompatibleLR
              (q := q) (RL := RL) (RR := RR) L θ π hL hR
           then 1 else 0)

/-- The acceptance bound `σ + Λ (θ B + θ D B)`, with `B = longCodeInfluenceScoreBudget q L`, for an
edge whose score lists are incompatible (compare
`longCodeProjectionInfluenceScoreOverlapLR_le_threshold_mul_mass_of_no_compatible`). -/
def longCodeProjectionProductThresholdBenchmarkLR
    (q : ℕ) [NeZero q] (L D : ℕ) (σ Λ θ : ℝ) : ℝ :=
  σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
    θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L))

/-- The local product-influence bound implies local list soundness with parameter `τ`, provided
`θ > 0`, `Λ ≥ 0`, the cross acceptance never exceeds `1`, and
`longCodeProjectionProductThresholdBenchmarkLR q L D σ Λ θ ≤ τ`. -/
theorem projectionInfluenceListLocalSoundnessLR_of_productInfluence
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L D : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBoundLR q ρ σ Λ L)
    (hlocal_le_one :
      ∀ {RL RR : ℕ},
        ∀ (π : Fin RL → Fin RR)
          (hL : LongCodeInfluencePartition q RL)
          (hR : LongCodeInfluencePartition q RR),
          LongCodeInfluencePartitionNonneg hL →
          LongCodeInfluencePartitionNonneg hR →
          LongCodeInfluencePartitionSumsToOne hL →
          LongCodeInfluencePartitionSumsToOne hR →
          LongCodeInfluencePartitionBalanced hL →
          LongCodeInfluencePartitionBalanced hR →
            longCodeProjectionPartitionCrossAcceptanceLR
              (q := q) (RL := RL) (RR := RR) ρ π hL hR ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmarkLR q L D σ Λ θ ≤ τ) :
    LongCodeProjectionInfluenceListLocalSoundnessLR q ρ τ L θ D := by
  classical
  intro RL RR π hmult hL hR hLnon hRnon hLsum hRsum hLbal hRbal
  by_cases hcompat :
      longCodeProjectionScoreListsCompatibleLR
        (q := q) (RL := RL) (RR := RR) L θ π hL hR
  · rw [ite_eq_left hcompat]
    have hle_one :=
      hlocal_le_one π hL hR hLnon hRnon hLsum hRsum hLbal hRbal
    nlinarith
  · rw [ite_eq_right hcompat]
    have hprod_bound :=
      hprod π hL hR hLnon hRnon hLsum hRsum hLbal hRbal
    have hmassL :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := RL) L hLnon hLsum hLbal
    have hmassR :=
      sum_longCodeInfluenceScore_le_of_partition
        (q := q) (R := RR) L hRnon hRsum hRbal
    have hoverlap :=
      longCodeProjectionInfluenceScoreOverlapLR_le_threshold_mul_mass_of_no_compatible
        (q := q) (RL := RL) (RR := RR) (D := D) L hθ π hmult hL hR
        (BL := longCodeInfluenceScoreBudget q L)
        (BR := longCodeInfluenceScoreBudget q L)
        (by simpa [longCodeInfluenceScoreBudget] using hmassL)
        (by simpa [longCodeInfluenceScoreBudget] using hmassR)
        hcompat
    have hweighted :
        Λ * longCodeProjectionInfluenceScoreOverlapLR
            (q := q) (RL := RL) (RR := RR) L π hL hR
          ≤
        Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) := by
      exact mul_le_mul_of_nonneg_left hoverlap hΛ_nonneg
    have hτ_raw :
        σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) ≤ τ := by
      simpa [longCodeProjectionProductThresholdBenchmarkLR] using hτ
    calc
      longCodeProjectionPartitionCrossAcceptanceLR
          (q := q) (RL := RL) (RR := RR) ρ π hL hR
          ≤
        σ + Λ *
          longCodeProjectionInfluenceScoreOverlapLR
            (q := q) (RL := RL) (RR := RR) L π hL hR := hprod_bound
      _ ≤
        σ + Λ * (θ * longCodeInfluenceScoreBudget q L +
          θ * ((D : ℝ) * longCodeInfluenceScoreBudget q L)) := by
          nlinarith [hweighted]
      _ ≤ τ := hτ_raw
      _ = τ + (1 - τ) * 0 := by ring

/-- The local product-influence bound implies local list soundness for `ρ ∈ [0, 1]`, under the
same conditions on `θ`, `Λ`, `τ` as `projectionInfluenceListLocalSoundnessLR_of_productInfluence`;
the acceptance bound `≤ 1` holds automatically in this range. -/
theorem projectionInfluenceListLocalSoundnessLR_of_productInfluence_unitInterval
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ : ℝ} {L D : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBoundLR q ρ σ Λ L)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmarkLR q L D σ Λ θ ≤ τ) :
    LongCodeProjectionInfluenceListLocalSoundnessLR q ρ τ L θ D := by
  exact projectionInfluenceListLocalSoundnessLR_of_productInfluence
    (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
    (τ := τ) (L := L) (D := D)
    hprod
    (hlocal_le_one := by
      intro RL RR π hL hR hLnon hRnon hLsum hRsum _hLbal _hRbal
      exact longCodeProjectionPartitionCrossAcceptanceLR_le_one
        (q := q) (RL := RL) (RR := RR) hρ π hLnon hRnon hLsum hRsum)
    hθ hΛ_nonneg hτ

namespace ProjectionOuter

variable {RL RR D : ℕ} (G : ProjectionOuter RL RR D)

/-- Local list soundness, averaged over edges, bounds the test's acceptance probability by
`τ + (1 - τ) · λ`, where `λ` is the fraction of edges satisfied by the decoded score lists. -/
theorem projectionInnerValue_le_tau_add_listValue
    {q : ℕ} [NeZero q] {ρ τ θ : ℝ} {Ldeg : ℕ}
    (hlocal : LongCodeProjectionInfluenceListLocalSoundnessLR q ρ τ Ldeg θ D)
    (P : G.VertexPartitionFamily q) :
    G.projectionInnerValue (q := q) ρ P ≤
      τ + (1 - τ) *
        G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ P)
          (G.decodedRightScoreLists (q := q) Ldeg θ P) := by
  classical
  calc
    G.projectionInnerValue (q := q) ρ P
        ≤
      Probability.avg (fun e : G.E =>
        τ + (1 - τ) *
          (if G.listSatisfied
              (G.decodedLeftScoreLists (q := q) Ldeg θ P)
              (G.decodedRightScoreLists (q := q) Ldeg θ P) e then 1 else 0)) := by
          unfold projectionInnerValue
          apply influenceListAvg_le_avg_of_mono
          intro e
          have hpoint :=
            hlocal (G.proj e) (G.multiplicity e)
              (P.leftTable (G.source e)) (P.rightTable (G.target e))
              (P.leftNonneg (G.source e)) (P.rightNonneg (G.target e))
              (P.leftSumsToOne (G.source e)) (P.rightSumsToOne (G.target e))
              (P.leftBalanced (G.source e)) (P.rightBalanced (G.target e))
          simpa [G.listSatisfied_decodedScoreLists_iff (q := q) Ldeg θ P e] using hpoint
    _ =
      τ + (1 - τ) *
        G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ P)
          (G.decodedRightScoreLists (q := q) Ldeg θ P) := by
          unfold listValue
          exact influenceListAvg_const_add_mul τ (1 - τ)
            (fun e : G.E =>
              if G.listSatisfied
                (G.decodedLeftScoreLists (q := q) Ldeg θ P)
                (G.decodedRightScoreLists (q := q) Ldeg θ P) e then 1 else 0)

/-- Soundness of the composed test: if local list soundness holds with `τ ≤ 1`, the Label Cover
instance is `(N, N, ν)`-list sound, `θ > 0` and `B / θ ≤ N`, where
`B = longCodeInfluenceScoreBudget q Ldeg = Ldeg (1 - 1/q)` bounds the total score of a partition,
then the acceptance probability of every partition family is at most `τ + (1 - τ) ν`. -/
theorem projectionInnerValue_le_of_listSound
    {q : ℕ} [NeZero q] {ρ τ θ ν : ℝ} {Ldeg N : ℕ}
    (hlocal : LongCodeProjectionInfluenceListLocalSoundnessLR q ρ τ Ldeg θ D)
    (hListSound : G.ListSound N N ν)
    (P : G.VertexPartitionFamily q)
    (hθ : 0 < θ)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.projectionInnerValue (q := q) ρ P ≤ τ + (1 - τ) * ν := by
  have hlocal_avg := G.projectionInnerValue_le_tau_add_listValue hlocal P
  have hlist :
      G.listValue
          (G.decodedLeftScoreLists (q := q) Ldeg θ P)
          (G.decodedRightScoreLists (q := q) Ldeg θ P)
        ≤ ν :=
    hListSound
      (G.decodedLeftScoreLists (q := q) Ldeg θ P)
      (G.decodedRightScoreLists (q := q) Ldeg θ P)
      (G.decodedLeftScoreLists_card_le (q := q) Ldeg P hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
      (G.decodedRightScoreLists_card_le (q := q) Ldeg P hθ
        (by simpa [longCodeInfluenceScoreBudget] using hN))
  have hmul :
      (1 - τ) *
          G.listValue
            (G.decodedLeftScoreLists (q := q) Ldeg θ P)
            (G.decodedRightScoreLists (q := q) Ldeg θ P)
        ≤
      (1 - τ) * ν := by
    exact mul_le_mul_of_nonneg_left hlist (sub_nonneg.mpr hτ_le_one)
  nlinarith

/-- Soundness of the composed test for folded long-code proofs: under the local product-influence
bound, `ρ ∈ [0, 1]`, `θ > 0`, `Λ ≥ 0`, `longCodeProjectionProductThresholdBenchmarkLR ≤ τ ≤ 1`,
`(N, N, ν)`-list soundness of the Label Cover instance, and
`longCodeInfluenceScoreBudget q Ldeg / θ ≤ N`, every folded proof is accepted with probability at
most `τ + (1 - τ) ν`. -/
theorem foldedProjectionInnerValue_le_of_productInfluence_listSound
    {q : ℕ} [NeZero q] {ρ σ Λ θ τ ν : ℝ} {Ldeg N : ℕ}
    (hprod : LongCodeProjectionProductInfluenceLocalBoundLR q ρ σ Λ Ldeg)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hθ : 0 < θ)
    (hΛ_nonneg : 0 ≤ Λ)
    (hτ : longCodeProjectionProductThresholdBenchmarkLR q Ldeg D σ Λ θ ≤ τ)
    (hListSound : G.ListSound N N ν)
    (F : G.FoldedProofFamily q)
    (hN : (longCodeInfluenceScoreBudget q Ldeg) / θ ≤ (N : ℝ))
    (hτ_le_one : τ ≤ 1) :
    G.foldedProjectionInnerValue (q := q) ρ F ≤ τ + (1 - τ) * ν := by
  exact G.projectionInnerValue_le_of_listSound
    (q := q) (ρ := ρ) (τ := τ) (θ := θ) (ν := ν)
    (Ldeg := Ldeg) (N := N)
    (projectionInfluenceListLocalSoundnessLR_of_productInfluence_unitInterval
      (q := q) (ρ := ρ) (σ := σ) (Λ := Λ) (θ := θ)
      (τ := τ) (L := Ldeg) (D := D) hprod hρ hθ hΛ_nonneg hτ)
    hListSound F.toVertexPartitionFamily hθ hN hτ_le_one

end ProjectionOuter

end

end
end UniqueGames
