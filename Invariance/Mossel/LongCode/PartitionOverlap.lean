import Invariance.Mossel.LongCode.AnalyticInput

/-!
# Product-overlap soundness for balanced q-ary partitions

Assuming the product-influence form of Mossel's Theorem 6.3 for q-ary long-code noise
(`ProductInfluenceGaussianBoundQary`), this file shows: for balanced partitions `h0, h1` of the
long code into `q` answer fibers and a permutation `π`, if the low-degree score overlap is small,
then the noisy cross-acceptance `∑_a ⟨h0 a, T_ρ (h1 a ∘ π)⟩` is at most `q J_ρ(1/q, 1/q) + η`,
where `J_ρ` is the Gaussian two-threshold probability of Borell's theorem.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Product-overlap soundness at benchmark `τ`: there are a degree `L` and `κ > 0` such that for every
`R ≥ 1`, permutation `π` of `Fin R` and nonnegative, balanced partitions `h0, h1` summing to one
with score overlap at most `κ`, the transported cross-acceptance of `h0, h1` is at most `τ`.
-/
def PartitionProductOverlapSoundnessQary
    (q : ℕ) [NeZero q] (ρ τ : ℝ) : Prop :=
  ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
    ∀ {R : ℕ} [NeZero R],
      ∀ (π : Equiv.Perm (Fin R))
        (h0 h1 : LongCodeInfluencePartition q R),
        LongCodeInfluencePartitionNonneg h0 →
        LongCodeInfluencePartitionNonneg h1 →
        LongCodeInfluencePartitionSumsToOne h0 →
        LongCodeInfluencePartitionSumsToOne h1 →
        LongCodeInfluencePartitionBalanced h0 →
        LongCodeInfluencePartitionBalanced h1 →
        longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 ≤ κ →
          longCodeTransportedPartitionCrossAcceptance
              (q := q) (R := R) π ρ h0 h1
            ≤ τ

/--
Product-overlap soundness for balanced q-ary partitions, assuming
`ProductInfluenceGaussianBoundQary q ρ`: for every `η > 0` there are a degree `L` and `κ > 0` such
that score overlap at most `κ` implies cross-acceptance at most `q J_ρ(1/q, 1/q) + η`.

The score overlap bounds each fiber's product overlap, the hypothesis at error `η / q` bounds each
of the `q` fibers by `J_ρ(1/q, 1/q) + η / q`, and summing gives the bound.
-/
theorem exists_partitionProductOverlapSoundness_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ κ : ℝ, 0 < κ ∧
      ∀ {R : ℕ} [NeZero R],
        ∀ (π : Equiv.Perm (Fin R))
          (h0 h1 : LongCodeInfluencePartition q R),
          LongCodeInfluencePartitionNonneg h0 →
          LongCodeInfluencePartitionNonneg h1 →
          LongCodeInfluencePartitionSumsToOne h0 →
          LongCodeInfluencePartitionSumsToOne h1 →
          LongCodeInfluencePartitionBalanced h0 →
          LongCodeInfluencePartitionBalanced h1 →
          longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 ≤ κ →
            longCodeTransportedPartitionCrossAcceptance
                (q := q) (R := R) π ρ h0 h1
              ≤
            (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hη_div : 0 < η / q := div_pos hη hq_pos
  rcases H.bound (ε := η / q) hη_div with ⟨L, κ, hκ, hbound⟩
  refine ⟨L, κ, hκ, ?_⟩
  intro R _instR π h0 h1 h0non h1non h0sum h1sum h0bal h1bal hoverlap
  unfold longCodeTransportedPartitionCrossAcceptance
    longCodePartitionCrossAcceptance longCodeTransportPartition
  calc
    ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (h0 a)
          (longCodeNoise (q := q) (R := R) ρ
            (longCodePermuteRealFunc (q := q) (R := R) π (h1 a)))
        ≤
      ∑ _a : LongCodeValue q, (borellJ (1 / q) (1 / q) ρ + η / q) := by
        refine Finset.sum_le_sum ?_
        intro a _ha
        have hfiber_overlap :
            longCodeFiberInfluenceProductOverlap
                (q := q) (R := R) L π (h0 a) (h1 a)
              ≤ κ := by
          exact (longCodeFiberInfluenceProductOverlap_le_scoreOverlap
            (q := q) (R := R) L π h0 h1 a).trans hoverlap
        have hfiber :=
          hbound (R := R) π (h0 a) (h1 a)
            (fun x => h0non a x)
            (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
            (fun x => h1non a x)
            (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
            hfiber_overlap
        simpa [h0bal a, h1bal a] using hfiber
    _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
      have hq_ne : (q : ℝ) ≠ 0 := by
        exact_mod_cast (NeZero.ne q)
      simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
      field_simp [hq_ne]

/--
`ProductInfluenceGaussianBoundQary q ρ` implies
`PartitionProductOverlapSoundnessQary q ρ (q J_ρ(1/q, 1/q) + η)` for every `η > 0`.
-/
theorem partitionProductOverlapSoundness_of_gaussianBound
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : ProductInfluenceGaussianBoundQary q ρ)
    (hη : 0 < η) :
    PartitionProductOverlapSoundnessQary q ρ
      ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) :=
  exists_partitionProductOverlapSoundness_of_gaussianBound
    (q := q) (ρ := ρ) (η := η) H hη

end

end Invariance.Mossel
