import Invariance.Mossel.LongCode.LocalListSoundness
import UniqueGames.InfluenceList.Verifier
import UniqueGames.InfluenceList.Analytic

/-!
# Relaxed two-function Majority is Stablest input

Mossel, *Gaussian bounds for noise correlation of functions*, notes that in the two-function case
it suffices to assume that no coordinate has large low-degree influence in both functions
(the two-function case of Proposition 1.15). This file states that input for `q`-ary long codes,
`RelaxedMISTNoCommonBoundQary`, and proves that it implies the partition product-overlap
statement `PartitionProductOverlapSoundnessQary`, and from it local list soundness and the
soundness bound for folded proofs.
-/

namespace Invariance.Mossel
open Gaussian

open scoped BigOperators
open UniqueGames

noncomputable section

/--
Relaxed two-function Majority is Stablest bound for balanced `q`-ary fibers, the two-function case
of Proposition 1.15 of Mossel's paper.

The proposition asserts: for every `ε > 0` there are `L` and a coordinate threshold `θ > 0` such
that `TwoFunctionNoCommonInfluenceInvarianceQary q ρ (J(1/q, 1/q, ρ) + ε) L θ` holds: all
`[0,1]`-valued `f, g` of mean `1/q` with `min(Inf_i^{≤L} f, Inf_{π i}^{≤L} g) ≤ θ` for every
coordinate `i` satisfy `⟨f, T_ρ (g ∘ π)⟩ ≤ J(1/q, 1/q, ρ) + ε`.
-/
structure RelaxedMISTNoCommonBoundQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop where
  bound :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ L : ℕ, ∃ θ : ℝ, 0 < θ ∧
        TwoFunctionNoCommonInfluenceInvarianceQary q ρ
          (borellJ (1 / q) (1 / q) ρ + ε) L θ

theorem min_le_of_mul_le_sq
    {a b θ : ℝ} (hθ : 0 ≤ θ)
    (hab : a * b ≤ θ ^ (2 : ℕ)) :
    min a b ≤ θ := by
  by_cases haθ : a ≤ θ
  · exact le_trans (min_le_left a b) haθ
  · by_cases hbθ : b ≤ θ
    · exact le_trans (min_le_right a b) hbθ
    · have hθa : θ < a := lt_of_not_ge haθ
      have hθb : θ < b := lt_of_not_ge hbθ
      have hb_pos : 0 < b := lt_of_le_of_lt hθ hθb
      have hmul_lt : θ * θ < a * b :=
        (mul_le_mul_of_nonneg_left (le_of_lt hθb) hθ).trans_lt
          (mul_lt_mul_of_pos_right hθa hb_pos)
      have hsq_lt : θ ^ (2 : ℕ) < a * b := by
        simpa [pow_two] using hmul_lt
      linarith

/--
A partition score overlap at most `θ²` forces the coordinatewise no-common-influence condition,
with threshold `θ`, on every same-answer fiber.
-/
theorem fiber_noCommon_of_scoreOverlap_le_sq
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hoverlap :
      longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
        ≤ θ ^ (2 : ℕ))
    (a : LongCodeValue q) (i : Fin R) :
    min
        (longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i)
        (longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i))
      ≤ θ := by
  let A : ℝ := longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i
  let B : ℝ := longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i)
  have hterm_le_fiber :
      A * B
        ≤ longCodeFiberInfluenceProductOverlap (q := q) (R := R) L π (h0 a) (h1 a) := by
    unfold longCodeFiberInfluenceProductOverlap
    exact Finset.single_le_sum
      (fun j _hj =>
        mul_nonneg
          (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L (h0 a) j)
          (longCodeLowDegreeInfluence_nonneg (q := q) (R := R) L (h1 a) (π j)))
      (Finset.mem_univ i)
  have hterm_le_sq : A * B ≤ θ ^ (2 : ℕ) :=
    hterm_le_fiber.trans
      ((longCodeFiberInfluenceProductOverlap_le_scoreOverlap
        (q := q) (R := R) L π h0 h1 a).trans hoverlap)
  exact min_le_of_mul_le_sq hθ hterm_le_sq

/--
The relaxed no-common-influence bound implies the same `q`-ary partition product-overlap
statement as the product-influence bound `ProductInfluenceGaussianBoundQary`.
-/
theorem exists_partitionProductOverlapSoundness_of_relaxedMIST
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : RelaxedMISTNoCommonBoundQary q ρ)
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
  rcases H.bound (ε := η / q) hη_div with ⟨L, θ, hθ_pos, hnoCommon⟩
  refine ⟨L, θ ^ (2 : ℕ), pow_pos hθ_pos 2, ?_⟩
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
        exact hnoCommon π (h0 a) (h1 a)
          (fun x => h0non a x)
          (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
          (fun x => h1non a x)
          (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
          (h0bal a) (h1bal a)
          (fun i =>
            fiber_noCommon_of_scoreOverlap_le_sq
              (q := q) (R := R) L (le_of_lt hθ_pos) π h0 h1 hoverlap a i)
    _ = (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η := by
      have hq_ne : (q : ℝ) ≠ 0 := by
        exact_mod_cast (NeZero.ne q)
      simp [Finset.sum_const, nsmul_eq_mul, LongCodeValue, ZMod.card]
      field_simp [hq_ne]

/--
The relaxed two-function bound gives `PartitionProductOverlapSoundnessQary` at value
`q J(1/q, 1/q, ρ) + η`.
-/
theorem partitionProductOverlapSoundness_of_relaxedMIST
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : RelaxedMISTNoCommonBoundQary q ρ)
    (hη : 0 < η) :
    PartitionProductOverlapSoundnessQary q ρ
      ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) :=
  exists_partitionProductOverlapSoundness_of_relaxedMIST
    (q := q) (ρ := ρ) (η := η) H hη

/--
Pointwise influence-list local soundness from Mossel's relaxed two-function
no-common-influence theorem.
-/
theorem influenceListLocalSoundness_of_relaxedMIST
    {q : ℕ} [NeZero q] {ρ η : ℝ}
    (H : RelaxedMISTNoCommonBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) L θ := by
  exact influenceListLocalSoundness_of_partitionProductOverlapSoundness
    (q := q) (ρ := ρ) (η := η)
    (partitionProductOverlapSoundness_of_relaxedMIST
      (q := q) (ρ := ρ) (η := η) H hη)
    hρ

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : UniqueGames.PermutationOuter R)

/--
Soundness for folded proofs from the relaxed two-function bound: if the outer game is
`ν`-list-sound with list size `N` large enough relative to the degree cutoff and threshold, every
folded proof family has inner value at most `τ + (1 - τ) ν`, where `τ = q J(1/q, 1/q, ρ) + η ≤ 1`.
-/
theorem exists_degree_threshold_foldedInnerValue_le_of_relaxedMIST_listSound
    {q : ℕ} [NeZero q] {ρ η ν : ℝ}
    (H : RelaxedMISTNoCommonBoundQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hη : 0 < η) :
    ∃ Ldeg : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        ∀ {N : ℕ},
          G.ListSound N ν →
          ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
          ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) ≤ 1 →
          ∀ F : G.FoldedProofFamily q,
            G.foldedInnerValue (q := q) ρ F
              ≤
            ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η) +
              (1 - ((q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)) * ν := by
  rcases influenceListLocalSoundness_of_relaxedMIST
      (q := q) (ρ := ρ) (η := η) H hρ hη with
    ⟨Ldeg, θ, hθ, hlocal⟩
  refine ⟨Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN hτ_le_one F
  exact G.foldedInnerValue_le_of_listSound
    (q := q) (ρ := ρ)
    (τ := (q : ℝ) * borellJ (1 / q) (1 / q) ρ + η)
    (θ := θ) (ν := ν) (Ldeg := Ldeg) (N := N)
    hlocal hListSound F hθ hN hτ_le_one

end PermutationOuter

end

end Invariance.Mossel
