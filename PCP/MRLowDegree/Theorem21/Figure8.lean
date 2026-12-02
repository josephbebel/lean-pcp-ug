import PCP.LDT.Sampling
import PCP.MRLowDegree.ManifoldLDT.DegenerateSpan

/-!
# Finite averaging for the Figure 8 test from Theorem 21

Moshkovitz–Raz derive the representation-dependent Figure 8 low-degree test from the
deterministic subspace-oracle theorem (Theorem 21) by randomizing a deterministic oracle
from the conditional distribution of representations of each sampled subspace.
The mathematical content after the sampler comparison is a finite averaging
argument: if the expected deterministic-oracle outside-list mass is at least
the Figure 8 outside-list mass minus a degeneracy loss, and every deterministic
oracle is bounded by Theorem 21, then Figure 8 is bounded by the same theorem
plus the degeneracy loss.  The last two theorems instantiate the degeneracy loss with the
probability of `manifoldDegenerateSpanSurrogate`.
-/

namespace PCP.MRLowDegree
section


open scoped BigOperators
open Probability PCP.MRLowDegree.ReedMuller

noncomputable section

variable {Choice : Type*}

/-- A finite average is bounded above by a uniform pointwise upper bound. -/
theorem avg_le_of_forall_le [Fintype Choice] [Nonempty Choice]
    (score : Choice → ℝ) {M : ℝ} (hscore : ∀ c : Choice, score c ≤ M) :
    Probability.avg score ≤ M := by
  unfold Probability.avg
  have hsum : (∑ c : Choice, score c) ≤ ∑ _c : Choice, M := by
    exact Finset.sum_le_sum fun c _hc => hscore c
  calc
    (∑ c : Choice, score c) / (Fintype.card Choice : ℝ)
        ≤ (∑ _c : Choice, M) / (Fintype.card Choice : ℝ) := by
          exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = M := by
      have hcard : (Fintype.card Choice : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card Choice ≠ 0)
      simp [Finset.sum_const, nsmul_eq_mul, hcard]

/--
If an average is at least `target`, then some deterministic choice has score
at least `target`.
-/
theorem exists_le_score_of_le_avg [Fintype Choice] [Nonempty Choice]
    (score : Choice → ℝ) {target : ℝ} (havg : target ≤ Probability.avg score) :
    ∃ c : Choice, target ≤ score c := by
  by_contra hnone
  have hlt : ∀ c : Choice, score c < target := by
    intro c
    exact not_le.mp fun hc => hnone ⟨c, hc⟩
  let c0 : Choice := Classical.choice inferInstance
  have hsum_lt : (∑ c : Choice, score c) < ∑ _c : Choice, target := by
    apply Finset.sum_lt_sum
    · intro c _hc
      exact le_of_lt (hlt c)
    · exact ⟨c0, Finset.mem_univ c0, hlt c0⟩
  have hcard_pos : 0 < (Fintype.card Choice : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Choice)
  have havg_lt : Probability.avg score < target := by
    unfold Probability.avg
    calc
      (∑ c : Choice, score c) / (Fintype.card Choice : ℝ)
          < (∑ _c : Choice, target) / (Fintype.card Choice : ℝ) := by
            exact div_lt_div_of_pos_right hsum_lt hcard_pos
      _ = target := by
        have hcard : (Fintype.card Choice : ℝ) ≠ 0 := ne_of_gt hcard_pos
        simp [Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

/--
Finite Figure 8 averaging step: `figureScore ≤ theoremBound + degeneracy`.  The hypothesis
`hcomparison` is the sampler comparison/randomization statement from the paper; `htheorem21`
is the deterministic-subspace outside-list bound supplied by Theorem 21 for every
choice of deterministic oracle.
-/
theorem figure8_bound_of_randomized_theorem21
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {figureScore theoremBound degeneracy : ℝ}
    (hcomparison : figureScore - degeneracy ≤ Probability.avg detScore)
    (htheorem21 : ∀ c : Choice, detScore c ≤ theoremBound) :
    figureScore ≤ theoremBound + degeneracy := by
  have havg_le := avg_le_of_forall_le detScore htheorem21
  linarith

/--
Linear form of the Figure 8 bound.  If Theorem 21 gives every deterministic
subspace oracle outside-list mass at most `C δ`, and the representation
degeneracy/comparison loss is at most `D δ`, then Figure 8 has outside-list
mass at most `(C + D) δ`.
-/
theorem figure8_linear_bound_of_randomized_theorem21
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {figureScore degeneracy C D δ : ℝ}
    (hcomparison : figureScore - degeneracy ≤ Probability.avg detScore)
    (htheorem21 : ∀ c : Choice, detScore c ≤ C * δ)
    (hdegeneracy : degeneracy ≤ D * δ) :
    figureScore ≤ (C + D) * δ := by
  have hfig := figure8_bound_of_randomized_theorem21
    detScore hcomparison htheorem21
  nlinarith

/--
Existential version used in the contradiction proof: if Figure 8 outside-list
mass exceeds the theorem bound plus the degeneracy loss, then some randomized
deterministic subspace oracle also exceeds the theorem bound.
-/
theorem exists_choice_score_gt_of_figure8_gt
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {figureScore theoremBound degeneracy : ℝ}
    (hcomparison : figureScore - degeneracy ≤ Probability.avg detScore)
    (hfigure : theoremBound + degeneracy < figureScore) :
    ∃ c : Choice, theoremBound < detScore c := by
  have htarget : theoremBound < Probability.avg detScore := by
    linarith
  by_contra hnone
  have hupper : Probability.avg detScore ≤ theoremBound := by
    apply avg_le_of_forall_le
    intro c
    exact le_of_not_gt fun hc => hnone ⟨c, hc⟩
  linarith

/--
Contrapositive linear form: if Figure 8 beats `(C + D)δ`, while the
degeneracy loss is at most `Dδ`, then some deterministic oracle beats `Cδ`.
-/
theorem exists_choice_score_gt_of_figure8_gt_linear
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {figureScore degeneracy C D δ : ℝ}
    (hcomparison : figureScore - degeneracy ≤ Probability.avg detScore)
    (hdegeneracy : degeneracy ≤ D * δ)
    (hfigure : (C + D) * δ < figureScore) :
    ∃ c : Choice, C * δ < detScore c := by
  apply exists_choice_score_gt_of_figure8_gt
    (detScore := detScore)
    (figureScore := figureScore)
    (theoremBound := C * δ)
    (degeneracy := degeneracy)
  · exact hcomparison
  · nlinarith

section ManifoldSpanLoss

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq K] {m : ℕ}

/--
Figure 8 reduction from Theorem 21 with the degeneracy loss bounded through
`manifoldDegenerateSpanSurrogate`: the Figure 8 score is at most `theoremBound` plus
`1 / |K|^m + |K| / |K|^m + |F|² / |F|^m`.  This is the finite part of the reduction from
Theorem 21 to the representation-dependent Figure 8 theorem of Moshkovitz–Raz, "Two Query
PCP with Sub-Constant Error".
-/
theorem figure8_bound_of_randomized_theorem21_and_manifoldSpanSurrogate
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {figureScore theoremBound : ℝ}
    (hcomparison :
      figureScore -
          eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
        Probability.avg detScore)
    (htheorem21 : ∀ c : Choice, detScore c ≤ theoremBound) :
    figureScore ≤
      theoremBound +
        ((1 / (Fintype.card K : ℝ) ^ m +
            (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m) +
          (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m) := by
  have hfig :=
    figure8_bound_of_randomized_theorem21
      detScore hcomparison htheorem21
  have hdeg := eventProb_manifoldDegenerateSpanSurrogate_le
    (K := K) (F := F) (m := m)
  linarith

/--
Figure 8 reduction in the paper's form: for `0 < m`, the
representation-dependent Figure 8 outside-list mass is bounded by the
deterministic Theorem 21 bound plus
`2 / |K|^(m-1) + |F|^2 / |F|^m`.
-/
theorem figure8_bound_of_randomized_theorem21_and_manifoldSpanSurrogate_pred
    [Fintype Choice] [Nonempty Choice]
    (detScore : Choice → ℝ) {m : ℕ} (hm : 0 < m)
    {figureScore theoremBound : ℝ}
    (hcomparison :
      figureScore -
          eventProb (manifoldDegenerateSpanSurrogate (K := K) (F := F) (m := m)) ≤
        Probability.avg detScore)
    (htheorem21 : ∀ c : Choice, detScore c ≤ theoremBound) :
    figureScore ≤
      theoremBound +
        (2 / (Fintype.card K : ℝ) ^ (m - 1) +
          (Fintype.card F : ℝ) ^ (2 : ℕ) / (Fintype.card F : ℝ) ^ m) := by
  have hfig :=
    figure8_bound_of_randomized_theorem21
      detScore hcomparison htheorem21
  have hdeg := eventProb_manifoldDegenerateSpanSurrogate_le_two_div_pred
    (K := K) (F := F) (m := m) hm
  linarith

end ManifoldSpanLoss

end

end
end PCP.MRLowDegree
