import UniqueGames.LongCode.Soundness.Local
import Gaussian.Borell.J.Basic

/-!
# Local soundness from a single-function stability bound

Reduction of partition-family local soundness to a single-function theorem.

This file proves:

* folded partition families have uniform fiber means `1/q` (`foldedFiberMeans_qary`);
* a single-function `q`-ary stability bound (`SingleFunctionLocalSoundnessQary`) implies the
  partition-family bound with baseline `q · Γ_ρ(1/q)`;
* that partition-family bound gives the folded local soundness property
  `LongCodeFoldedLocalSoundness` used for folded proof families.
-/

namespace UniqueGames
section
open Gaussian

open scoped BigOperators

noncomputable section

/-- A family of real functions `h a` on the cube, indexed by the answers `a : ZMod q`. -/
abbrev LongCodePartitionFamily (q R : ℕ) [NeZero q] :=
  LongCodeValue q → LongCodeRealFunc q R

/-- Every function of the family is nonnegative. -/
def LongCodePartitionNonneg
    {q R : ℕ} [NeZero q] (h : LongCodePartitionFamily q R) : Prop :=
  ∀ a x, 0 ≤ h a x

/-- The family sums to `1` at every point: it is a fractional partition of the cube. -/
def LongCodePartitionSumsToOne
    {q R : ℕ} [NeZero q] (h : LongCodePartitionFamily q R) : Prop :=
  ∀ x : LongCodePoint q R, ∑ a : LongCodeValue q, h a x = 1

/-- The family is folded: shifting every coordinate by `c` turns part `a` into part `a - c`. -/
def LongCodePartitionFolded
    {q R : ℕ} [NeZero q] (h : LongCodePartitionFamily q R) : Prop :=
  ∀ a c x,
    h a (x + longCodeConstPoint (q := q) (R := R) c) = h (a - c) x

/-- The single-function `q`-ary stability bound at noise rate `ρ`: for every `ε > 0` there are
`τ > 0` and `L` such that, in every dimension `R`, every `h : (Fin R → ZMod q) → [0, 1]` of mean
`1/q` whose degree-`≤ L` influences are all at most `τ` has noise stability
`⟨h, T_ρ h⟩ ≤ Γ_ρ(1/q) + ε`, where `Γ_ρ` is `borelGamma`. This is a strong universal statement
of Majority-is-Stablest type, taken as a hypothesis; no range is imposed on `ρ`. -/
def SingleFunctionLocalSoundnessQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L h i ≤ τ) →
        longCodeInner (q := q) (R := R) h
            (longCodeNoise (q := q) (R := R) ρ h)
          ≤
        borelGamma ρ (1 / q) + ε

/-- An unused proposition, defined as `True`. The smoothed invariance hypothesis used by the
soundness argument is `SmoothedInvarianceClipWitnessQary`. -/
def SmoothedInvarianceClipQary (q : ℕ) [NeZero q] : Prop :=
  True

/-- Folded partition-family version of local soundness: every nonnegative, folded fractional
partition `h` of the cube whose degree-`≤ L` influences are all below `τ` has noise stability
`∑ₐ ⟨h a, T_ρ (h a)⟩ ≤ B + δ`.

Compared with `LongCodeLocalSoundness`, the mean hypothesis `E[h a] = 1/q` is replaced by
foldedness, from which it follows (`foldedFiberMeans_qary`). -/
def LongCodeFoldedLocalSoundness
    {q R : ℕ} [NeZero q] (ρ B δ : ℝ) (L : ℕ) (τ : ℝ) : Prop :=
  ∀ h : LongCodePartitionFamily q R,
    LongCodePartitionNonneg h →
    LongCodePartitionSumsToOne h →
    LongCodePartitionFolded h →
    (∀ i : Fin R, ∀ a : LongCodeValue q,
      longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i < τ) →
    ∑ a : LongCodeValue q,
      longCodeInner (q := q) (R := R) (h a)
        (longCodeNoise (q := q) (R := R) ρ (h a))
      ≤
    B + δ

/-- Each part of a folded fractional partition has mean `1/q`. -/
theorem foldedFiberMeans_qary
    {q R : ℕ} [NeZero q] (h : LongCodePartitionFamily q R)
    (hfold : LongCodePartitionFolded h)
    (hsum : LongCodePartitionSumsToOne h) (a : LongCodeValue q) :
    longCodeMean (h a) = 1 / q := by
  classical
  have hshift_sum :
      ∀ a c : LongCodeValue q,
        ∑ x : LongCodePoint q R, h a x = ∑ x : LongCodePoint q R, h (a - c) x := by
    intro a c
    have hperm :
        ∑ x : LongCodePoint q R,
          h a (x + longCodeConstPoint (q := q) (R := R) c)
          =
        ∑ x : LongCodePoint q R, h a x := by
      simpa using
        (Fintype.sum_equiv
          (Equiv.addRight (longCodeConstPoint (q := q) (R := R) c))
          (fun x : LongCodePoint q R => h a (x + longCodeConstPoint (q := q) (R := R) c))
          (fun x : LongCodePoint q R => h a x)
          (fun _ => rfl))
    calc
      ∑ x : LongCodePoint q R, h a x
        = ∑ x : LongCodePoint q R,
            h a (x + longCodeConstPoint (q := q) (R := R) c) := by
              exact hperm.symm
      _ = ∑ x : LongCodePoint q R, h (a - c) x := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            exact hfold a c x
  have hall : ∀ a : LongCodeValue q, longCodeMean (h a) = longCodeMean (h 0) := by
    intro a
    unfold longCodeMean Probability.avg
    have := hshift_sum a a
    simpa using congrArg (fun t : ℝ => t / (Fintype.card (LongCodePoint q R) : ℝ)) this
  have hsum_avg :
      ∑ a : LongCodeValue q, longCodeMean (h a) = 1 := by
    calc
      ∑ a : LongCodeValue q, longCodeMean (h a)
        = Probability.avg (fun x : LongCodePoint q R => ∑ a : LongCodeValue q, h a x) := by
            unfold longCodeMean
            simpa using sum_avg_eq_avg_sum (f := fun a (x : LongCodePoint q R) => h a x)
      _ = Probability.avg (fun _ : LongCodePoint q R => (1 : ℝ)) := by
            apply avg_congr
            intro x
            exact hsum x
      _ = 1 := by simp [Probability.avg]
  have hconst : (q : ℝ) * longCodeMean (h 0) = 1 := by
    calc
      (q : ℝ) * longCodeMean (h 0)
        = ∑ a : LongCodeValue q, longCodeMean (h a) := by
            simp [hall, ZMod.card]
      _ = 1 := hsum_avg
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  apply (eq_div_iff hq_ne).2
  calc
    longCodeMean (h a) * q = longCodeMean (h 0) * q := by simp [hall a]
    _ = 1 := by simpa [mul_comm] using hconst

/-- The single-function bound implies the partition bound: for every `δ > 0` there are `τ > 0`
and `L` such that, in every dimension, every nonnegative folded fractional partition with all
degree-`≤ L` influences at most `τ` has total noise stability at most `q · Γ_ρ(1/q) + δ`. -/
theorem localSoundness_partition_qary_of_singleFunction
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hsingle : SingleFunctionLocalSoundnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      ∀ {R : ℕ} [NeZero R] (h : LongCodePartitionFamily q R),
        LongCodePartitionNonneg h →
        LongCodePartitionSumsToOne h →
        LongCodePartitionFolded h →
        (∀ a : LongCodeValue q, ∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i ≤ τ) →
        ∑ a : LongCodeValue q,
          longCodeInner (q := q) (R := R) (h a)
            (longCodeNoise (q := q) (R := R) ρ (h a))
          ≤
        (q : ℝ) * borelGamma ρ (1 / q) + δ := by
  rcases hsingle (δ / q) (by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
      exact div_pos hδ hq_pos) with ⟨τ, L, hτ, hsingle'⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro R _ h hnonneg hsum hfold hinf
  calc
    ∑ a : LongCodeValue q,
      longCodeInner (q := q) (R := R) (h a)
        (longCodeNoise (q := q) (R := R) ρ (h a))
      ≤
    ∑ a : LongCodeValue q, (borelGamma ρ (1 / q) + δ / q) := by
          refine Finset.sum_le_sum ?_
          intro a ha
          exact hsingle' (R := R) (h a)
            (hnonneg a)
            (fun x => by
              have hle :
                  h a x ≤ ∑ b : LongCodeValue q, h b x := by
                exact Finset.single_le_sum (fun b hb => hnonneg b x) (Finset.mem_univ a)
              simpa [hsum x] using hle)
            (foldedFiberMeans_qary (q := q) (R := R) h hfold hsum a)
            (hinf a)
    _ = (q : ℝ) * borelGamma ρ (1 / q) + δ := by
          have hq_ne : (q : ℝ) ≠ 0 := by
            exact_mod_cast (NeZero.ne q)
          simp only [LongCodeValue, one_div, add_comm, Finset.sum_const, Finset.card_univ,
            ZMod.card, smul_add, nsmul_eq_mul, ne_eq, hq_ne, not_false_eq_true, mul_div_cancel₀]

/-- The single-function bound gives folded local soundness with baseline `B = q · Γ_ρ(1/q)` and
any slack `δ > 0`, for suitable `τ > 0` and `L`. -/
theorem foldedLongCodeLocalSoundness_of_singleFunction
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hsingle : SingleFunctionLocalSoundnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * borelGamma ρ (1 / q)) δ L τ := by
  rcases localSoundness_partition_qary_of_singleFunction
      (q := q) ρ hsingle δ hδ with ⟨τ, L, hτ, hpart⟩
  refine ⟨τ, L, hτ, ?_⟩
  intro h hnonneg hsum hfold hinf
  have hsmall :
      ∀ a : LongCodeValue q, ∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) L (h a) i ≤ τ := by
    intro a i
    exact le_of_lt (hinf i a)
  simpa using hpart (R := R) h hnonneg hsum hfold hsmall

theorem longCodeLocalCandidate_nonempty_of_foldedLocal
    {q R : ℕ} [NeZero q]
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal : LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ L τ)
    {h : LongCodePartitionFamily q R}
    (hnonneg : LongCodePartitionNonneg h)
    (hsum : LongCodePartitionSumsToOne h)
    (hfold : LongCodePartitionFolded h)
    (hacc :
      B + δ <
      ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (h a)
          (longCodeNoise (q := q) (R := R) ρ (h a))) :
    (longCodeCandidateSet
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
    exact hlocal h hnonneg hsum hfold hsmall
  · exact hacc

theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_foldedLocal
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D)
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal : LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ L τ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc : B + δ < longCodeCloudAcceptance (q := q) G ρ F u) :
    (longCodeCandidateSet
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L
          (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  apply longCodeLocalCandidate_nonempty_of_foldedLocal
    (q := q) (R := R) (ρ := ρ) (B := B) (δ := δ) (L := L) (τ := τ)
    hlocal
    (h := fun a => longCodeCloudFiber (q := q) G F u a)
  · intro a x
    exact longCodeCloudFiber_nonneg (q := q) G F u a x
  · intro x
    exact sum_longCodeCloudFiber_eq_one (q := q) G F u x
  · intro a c x
    exact longCodeCloudFiber_shift (q := q) G F hF u a c x
  · simpa [longCodeCloudAcceptance]

/-- Under the single-function bound, a left cloud of a folded proof family whose acceptance
probability exceeds `q · Γ_ρ(1/q) + δ` has a nonempty candidate list for some threshold `τ > 0`
and degree `L`. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_singleFunction
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hsingle : SingleFunctionLocalSoundnessQary q ρ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  rcases foldedLongCodeLocalSoundness_of_singleFunction
      (q := q) (R := R) ρ hsingle δ hδ with ⟨τ, L, hτ, hlocal⟩
  refine ⟨τ, L, hτ, ?_⟩
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_foldedLocal
    (q := q) (R := R) G ρ ((q : ℝ) * borelGamma ρ (1 / q)) δ L τ
    hlocal F hF hacc

end

end
end UniqueGames
