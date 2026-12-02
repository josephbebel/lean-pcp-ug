import UniqueGames.LongCode.CosetRounding
import UniqueGames.LongCode.CloudConvexity
import Probability.Average.Lemmas

/-!
# Local soundness of the long-code gadget and candidate lists

Local soundness for the folded `q`-ary long-code gadget.

This file states the local soundness property `LongCodeLocalSoundness` (a noise-stability bound
for fractional partitions with small low-degree influences) as a proposition, and derives its
consequences for candidate lists: a cloud accepting above the baseline has a nonempty candidate
list, candidate lists have bounded size, and a cloud candidate propagates to the right candidate
lists of at least a `τ / 2` fraction of its neighbours
(`longCodeCloudCandidate_propagates_to_rightLists`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Local soundness of the `q`-ary long-code test at parameters `(ρ, B, δ, L, τ)`: every
fractional partition `h a` (`a : ZMod q`) of the cube into nonnegative functions summing to `1`
pointwise, each of mean `1/q`, all of whose degree-`≤ L` influences are below `τ`, has noise
stability `∑ₐ ⟨h a, T_ρ (h a)⟩` at most `B + δ`. This is a universal statement of
Majority-is-Stablest type; the theorems of this file take it as a hypothesis. -/
def LongCodeLocalSoundness
    {q R : ℕ} [NeZero q] (ρ B δ : ℝ) (L : ℕ) (τ : ℝ) : Prop :=
  ∀ h : LongCodeValue q → LongCodeRealFunc q R,
    (∀ a x, 0 ≤ h a x) →
    (∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1) →
    (∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q) →
    (∀ i : Fin R, ∀ a : LongCodeValue q,
      longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i < τ) →
    ∑ a : LongCodeValue q,
      longCodeInner (q := q) (R := R) (h a)
        (longCodeNoise (q := q) (R := R) ρ (h a))
      ≤
    B + δ

/-- The candidate list of a right vertex `v`: the coordinates whose degree-`≤ L` influence on some
fiber indicator `[F v x = a]` is at least `τ`. -/
def longCodeRightCandidateSet
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (v : G.V) (L : ℕ) (τ : ℝ) : Finset (Fin R) :=
  longCodeCandidateSet
    (q := q) (R := R)
    (fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber (F v) a) i) τ

/-- Under local soundness, a fractional partition whose noise stability exceeds `B + δ` has some
coordinate of degree-`≤ L` influence at least `τ` on one of its parts. -/
theorem longCodeLocalCandidate_nonempty
    {q R : ℕ} [NeZero q]
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ L τ)
    {h : LongCodeValue q → LongCodeRealFunc q R}
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (havg : ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q)
    (hacc :
      B + δ <
      ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (h a)
          (longCodeNoise (q := q) (R := R) ρ (h a))) :
    (longCodeCandidateSet
      (q := q) (R := R)
      (fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i) τ).Nonempty := by
  apply longCodeCandidateSet_nonempty_of_aboveBaseline
    (q := q) (R := R)
    (Inf := fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i)
    (τ := τ)
    (acc := ∑ a : LongCodeValue q,
      longCodeInner (q := q) (R := R) (h a)
        (longCodeNoise (q := q) (R := R) ρ (h a)))
    (B := B) (δ := δ)
  · intro hsmall
    exact hlocal h hnonneg hsum havg hsmall
  · exact hacc

theorem longCodeLocalCandidate_card_le
    {q R : ℕ} [NeZero q]
    (L : ℕ) {h : LongCodeValue q → LongCodeRealFunc q R}
    (τ : ℝ) (hτ : 0 < τ)
    (hnonneg : ∀ a x, 0 ≤ h a x)
    (hsum : ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1)
    (havg : ∀ a : LongCodeValue q, longCodeMean (h a) = 1 / q) :
    ((longCodeCandidateSet
      (q := q) (R := R)
      (fun i a => longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i) τ).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / τ := by
  exact longCodeCandidateSet_card_le_of_partition
    (q := q) (R := R) (L := L) (τ := τ) hτ hnonneg hsum havg

/-- The right candidate list at threshold `τ / 2` of a folded table has at most
`2 L (1 - 1/q) / τ` elements. -/
theorem longCodeRightCandidateSet_card_le
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (v : G.V) (L : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ((longCodeRightCandidateSet (q := q) G F v L (τ / 2)).card : ℝ)
      ≤
    ((2 : ℝ) * L * (1 - 1 / q)) / τ := by
  have hτ2 : 0 < τ / 2 := by linarith
  have hbound :=
    longCodeCandidateSet_card_le_of_partition
      (q := q) (R := R) (L := L) (τ := τ / 2) hτ2
      (hnonneg := fun a x => by
        unfold longCodeFiber
        split_ifs <;> positivity)
      (hsum := fun x => sum_longCodeFiber_eq_one (q := q) (R := R) (F v) x)
      (havg := fun a => avg_longCodeFiber_eq_inv (q := q) (R := R) (hF v) a)
  simpa [longCodeRightCandidateSet, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound

theorem longCodeLowDegreeInfluence_le_one_of_indicator
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeRealFunc q R)
    (h01 : ∀ x : LongCodePoint q R, h x = 0 ∨ h x = 1)
    (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L h i ≤ 1 := by
  have hle_total :
      longCodeLowDegreeInfluence (q := q) (R := R) L h i
        ≤
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) := by
    have havgSq :
        Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)
          =
        ∑ α : LongCodePoint q R,
          Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
      have hparseval :=
        longCodeParseval (q := q) (R := R) (longCodeComplexify h) (longCodeComplexify h)
      have hleft :
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              ∑ x : LongCodePoint q R,
                longCodeComplexify h x * conj (longCodeComplexify h x)
            =
          ↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) := by
        unfold Probability.avg longCodeComplexify
        simp [div_eq_mul_inv, pow_two, mul_comm]
      have hright :
          ∑ α : LongCodePoint q R,
            longCodeFourierCoeffReal (q := q) (R := R) h α *
              conj (longCodeFourierCoeffReal (q := q) (R := R) h α)
            =
          ↑(∑ α : LongCodePoint q R,
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
        simp [Complex.mul_conj]
      have havgSqC :
          (↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) : ℂ)
            =
          (↑(∑ α : LongCodePoint q R,
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
        calc
          (↑(Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2)) : ℂ)
            =
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
            ∑ x : LongCodePoint q R,
              longCodeComplexify h x * conj (longCodeComplexify h x) := by
                exact hleft.symm
          _ =
          ∑ α : LongCodePoint q R,
            longCodeFourierCoeffReal (q := q) (R := R) h α *
              conj (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
                exact hparseval
          _ =
          (↑(∑ α : LongCodePoint q R,
            Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) : ℂ) := by
                exact hright
      exact Complex.ofReal_injective havgSqC
    unfold longCodeLowDegreeInfluence
    calc
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ L))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))
        ≤
      ∑ α : LongCodePoint q R,
        Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
          exact Finset.sum_le_univ_sum_of_nonneg
            (fun α => Complex.normSq_nonneg _)
      _ = Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) := by
          rw [havgSq]
  have hsq_le_one :
      Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
    refine Probability.avg_le_avg ?_
    intro x
    rcases h01 x with hx | hx <;> simp [hx]
  calc
    longCodeLowDegreeInfluence (q := q) (R := R) L h i
      ≤ Probability.avg (fun x : LongCodePoint q R => (h x) ^ 2) := hle_total
    _ ≤ Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
          exact hsq_le_one
    _ = 1 := by simp [Probability.avg]

theorem avg_indicator_ge_halfThreshold_of_avg_ge
    {α : Type*} [Fintype α] (X : α → ℝ) (τ : ℝ)
    (hX_one : ∀ z, X z ≤ 1)
    (havg : τ ≤ Probability.avg X) :
    τ / 2 ≤ Probability.avg (fun z => if τ / 2 ≤ X z then (1 : ℝ) else 0) := by
  by_cases hτ : τ ≤ 0
  · have hnonneg :
        0 ≤ Probability.avg (fun z => if τ / 2 ≤ X z then (1 : ℝ) else 0) := by
      unfold Probability.avg
      positivity
    linarith
  let good : α → Prop := fun z => τ / 2 ≤ X z
  have hcard_ne : Fintype.card α ≠ 0 := by
    intro hcard
    have havg_zero : Probability.avg X = 0 := by
      simp [Probability.avg, hcard]
    linarith [havg]
  have : Nonempty α := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
  have hupper :
      Probability.avg X ≤
        Probability.avg (fun z => if good z then (1 : ℝ) else 0) +
          (1 - Probability.avg (fun z => if good z then (1 : ℝ) else 0)) * (τ / 2) := by
    have hpoint :
        ∀ z, X z ≤ (if good z then (1 : ℝ) else 0) + (1 - (if good z then (1 : ℝ) else 0)) * (τ / 2) := by
      intro z
      by_cases hz : good z
      · simp [good, hz, hX_one z]
      · have hlt : X z < τ / 2 := by
          linarith
        have hle : X z ≤ τ / 2 := by linarith
        simp [good, hz, hle]
    calc
      Probability.avg X ≤ Probability.avg (fun z => (if good z then (1 : ℝ) else 0) +
          (1 - (if good z then (1 : ℝ) else 0)) * (τ / 2)) := by
            refine Probability.avg_le_avg ?_
            intro z
            exact hpoint z
      _ =
        Probability.avg (fun z => if good z then (1 : ℝ) else 0) +
          (1 - Probability.avg (fun z => if good z then (1 : ℝ) else 0)) * (τ / 2) := by
            have hmul :
                Probability.avg (fun z => (1 - (if good z then (1 : ℝ) else 0)) * (τ / 2))
                  =
                (τ / 2) * Probability.avg (fun z => 1 - (if good z then (1 : ℝ) else 0)) := by
              have hfun :
                  (fun z => (1 - (if good z then (1 : ℝ) else 0)) * (τ / 2))
                    =
                  fun z => (τ / 2) * (1 - (if good z then (1 : ℝ) else 0)) := by
                funext z
                ring
              rw [hfun, Probability.avg_mul_left]
            rw [Probability.avg_add, hmul, Probability.avg_sub, Probability.avg_const]
            ring
  let p : ℝ := Probability.avg (fun z => if good z then (1 : ℝ) else 0)
  have hp_nonneg : 0 ≤ p := by
    unfold p Probability.avg
    positivity
  have hp_le_one : p ≤ 1 := by
    calc
      p ≤ Probability.avg (fun _ : α => (1 : ℝ)) := by
            refine Probability.avg_le_avg ?_
            intro z
            split_ifs <;> norm_num
      _ = 1 := by
            unfold Probability.avg
            simp [hcard_ne]
  have hmain : τ ≤ p + (1 - p) * (τ / 2) := by
    exact le_trans havg hupper
  have hτ_nonneg : 0 ≤ τ := by linarith
  nlinarith

theorem longCodeLowDegreeInfluence_fiber_le_one
    {q R : ℕ} [NeZero q] (L : ℕ)
    (F : LongCodeFunc q R) (a : LongCodeValue q) (i : Fin R) :
    longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber F a) i ≤ 1 := by
  apply longCodeLowDegreeInfluence_le_one_of_indicator (q := q) (R := R) L (longCodeFiber F a) _ i
  intro x
  unfold longCodeFiber
  split_ifs <;> simp

/-- Under local soundness, a left cloud whose acceptance probability exceeds `B + δ` has a
nonempty candidate list. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal : LongCodeLocalSoundness (q := q) (R := R) ρ B δ L τ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc : B + δ < longCodeCloudAcceptance (q := q) G ρ F u) :
    (longCodeCandidateSet
      (q := q) (R := R)
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  apply longCodeLocalCandidate_nonempty
    (q := q) (R := R) (ρ := ρ) (B := B) (δ := δ) (L := L) (τ := τ) hlocal
    (h := fun a => longCodeCloudFiber (q := q) G F u a)
  · intro a x
    exact longCodeCloudFiber_nonneg (q := q) G F u a x
  · intro x
    exact sum_longCodeCloudFiber_eq_one (q := q) G F u x
  · intro a
    exact avg_longCodeCloudFiber_eq_inv (q := q) G F hF u a
  · simpa [longCodeCloudAcceptance]

theorem longCodeCloudCandidate_card_le
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    (u : G.U) (L : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ((longCodeCandidateSet
      (q := q) (R := R)
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeCloudFiber (q := q) G F u a) i) τ).card : ℝ)
      ≤
    ((L : ℝ) * (1 - 1 / q)) / τ := by
  apply longCodeLocalCandidate_card_le (q := q) (R := R) (L := L) (τ := τ) hτ
    (h := fun a => longCodeCloudFiber (q := q) G F u a)
  · intro a x
    exact longCodeCloudFiber_nonneg (q := q) G F u a x
  · intro x
    exact sum_longCodeCloudFiber_eq_one (q := q) G F u x
  · intro a
    exact avg_longCodeCloudFiber_eq_inv (q := q) G F hF u a

/-- A candidate `ell` of the cloud at `u` (threshold `τ`) is mapped into the right candidate list
(threshold `τ / 2`) along at least a `τ / 2` fraction of the edges at `u`. -/
theorem longCodeCloudCandidate_propagates_to_rightLists
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (F : LongCodeProofFamily (q := q) G)
    (u : G.U) (L : ℕ) (τ : ℝ) (ell : Fin R)
    (hell :
      ell ∈ longCodeCandidateSet
        (q := q) (R := R)
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ) :
    τ / 2 ≤
      Probability.avg (fun k : Fin D =>
        if G.edgePerm u k ell ∈ longCodeRightCandidateSet (q := q) G F (G.edgeVertex u k) L (τ / 2)
        then (1 : ℝ) else 0) := by
  rcases (show ∃ a : LongCodeValue q,
      τ ≤ longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudFiber (q := q) G F u a) ell by
      simpa [longCodeCandidateSet] using hell) with ⟨a, ha⟩
  let X : Fin D → ℝ := fun k =>
    longCodeLowDegreeInfluence (q := q) (R := R) L
      (longCodeFiber (F (G.edgeVertex u k)) a) ((G.edgePerm u k) ell)
  have havgX :
      τ ≤ Probability.avg X := by
    calc
      τ ≤ longCodeLowDegreeInfluence (q := q) (R := R) L
        (longCodeCloudFiber (q := q) G F u a) ell := ha
      _ ≤ Probability.avg X := by
            simpa [X] using
              longCodeLowDegreeInfluence_cloud_le_neighborAvg
                (q := q) (R := R) (D := D) G F u a L ell
  have hX_nonneg : ∀ k, 0 ≤ X k := by
    intro k
    unfold X longCodeLowDegreeInfluence
    exact Finset.sum_nonneg (fun α hα => Complex.normSq_nonneg _)
  have hX_one : ∀ k, X k ≤ 1 := by
    intro k
    simpa [X] using
      longCodeLowDegreeInfluence_fiber_le_one
        (q := q) (R := R) L (F (G.edgeVertex u k)) a ((G.edgePerm u k) ell)
  have hprob :
      τ / 2 ≤ Probability.avg (fun k : Fin D => if τ / 2 ≤ X k then (1 : ℝ) else 0) := by
    exact avg_indicator_ge_halfThreshold_of_avg_ge X τ hX_one havgX
  refine le_trans hprob ?_
  refine Probability.avg_le_avg ?_
  intro k
  by_cases hk : τ / 2 ≤ X k
  · have hmem :
      G.edgePerm u k ell ∈ longCodeRightCandidateSet (q := q) G F (G.edgeVertex u k) L (τ / 2) := by
        rw [longCodeRightCandidateSet, longCodeCandidateSet]
        refine Finset.mem_filter.mpr ?_
        refine ⟨Finset.mem_univ _, ⟨a, ?_⟩⟩
        simpa [X] using hk
    simp [hk, hmem]
  · by_cases hmem :
        G.edgePerm u k ell ∈ longCodeRightCandidateSet (q := q) G F (G.edgeVertex u k) L (τ / 2)
    · simp [hk, hmem]
    · simp [hk, hmem]

end

end
end UniqueGames
