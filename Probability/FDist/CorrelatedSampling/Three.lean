import Probability.FDist.CorrelatedSampling.Basic

/-!
# Three-way consequences of finite correlated sampling

In Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, Lemma 19 (Holenstein's
correlated sampling) is applied to three nearby target laws. If one shared seed samples each of
the three laws `D₁, D₂, D₃` with the mismatch guarantee of `CorrProtocolApprox`, the probability
that the samples for `D₁` and `D₂` differ is at most `2·tv(D₁, D₃) + 2·tv(D₂, D₃) + 2η`, by a
union bound through the sample for `D₃`. This file proves that bound and its average over a
finite family of coordinates, as used coordinate-wise in the parallel repetition proof.
-/

namespace Probability

noncomputable section

namespace FDist
namespace CorrProtocolApprox

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Ds : Finset (FDist S)} {η : ℝ}

/-- Three-way correlated-sampling bound: the samples for `D₁` and `D₂` differ with probability at
most `2·tv(D₁, D₃) + 2·tv(D₂, D₃) + 2η`, since if they differ then one of them differs from the
sample for `D₃`. -/
theorem three_sample_disagree_prob_le
    (P : CorrProtocolApprox S Ds η)
    (D₁ D₂ D₃ : {D : FDist S // D ∈ Ds}) :
    P.ρ.prob (fun r => P.sample D₁ r ≠ P.sample D₂ r)
      ≤ 2 * FDist.tv D₁.val D₃.val + 2 * FDist.tv D₂.val D₃.val + 2 * η := by
  classical
  have hsubset :
      ∀ r,
        P.sample D₁ r ≠ P.sample D₂ r →
          P.sample D₁ r ≠ P.sample D₃ r ∨
            P.sample D₂ r ≠ P.sample D₃ r := by
    intro r h12
    by_cases h13 : P.sample D₁ r = P.sample D₃ r
    · right
      intro h23
      exact h12 (h13.trans h23.symm)
    · exact Or.inl h13
  calc
    P.ρ.prob (fun r => P.sample D₁ r ≠ P.sample D₂ r)
        ≤ P.ρ.prob
            (fun r =>
              P.sample D₁ r ≠ P.sample D₃ r ∨
                P.sample D₂ r ≠ P.sample D₃ r) :=
          P.ρ.prob_mono hsubset
    _ ≤ P.ρ.prob (fun r => P.sample D₁ r ≠ P.sample D₃ r) +
          P.ρ.prob (fun r => P.sample D₂ r ≠ P.sample D₃ r) :=
        prob_or_le_add P.ρ
          (fun r => P.sample D₁ r ≠ P.sample D₃ r)
          (fun r => P.sample D₂ r ≠ P.sample D₃ r)
    _ ≤ (2 * FDist.tv D₁.val D₃.val + η) +
          (2 * FDist.tv D₂.val D₃.val + η) :=
        add_le_add (P.mismatch D₁ D₃) (P.mismatch D₂ D₃)
    _ = 2 * FDist.tv D₁.val D₃.val + 2 * FDist.tv D₂.val D₃.val + 2 * η := by
        ring

/-- The bound of `three_sample_disagree_prob_le` with `tv(D₁, D₃) ≤ γ₁` and `tv(D₂, D₃) ≤ γ₂` as
hypotheses: the mismatch probability is at most `2γ₁ + 2γ₂ + 2η`.  This is the form used after
the two total variation estimates of Rao's Claim 30. -/
theorem three_sample_disagree_prob_le_of_tv_bounds
    (P : CorrProtocolApprox S Ds η)
    (D₁ D₂ D₃ : {D : FDist S // D ∈ Ds}) {γ₁ γ₂ : ℝ}
    (h₁ : FDist.tv D₁.val D₃.val ≤ γ₁)
    (h₂ : FDist.tv D₂.val D₃.val ≤ γ₂) :
    P.ρ.prob (fun r => P.sample D₁ r ≠ P.sample D₂ r)
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  have h :=
    P.three_sample_disagree_prob_le D₁ D₂ D₃
  nlinarith

section Average

variable {ι S₀ : Type*} [Fintype ι] [Nonempty ι] [Fintype S₀] [DecidableEq S₀]
variable {Dsι : ι → Finset (FDist S₀)} {η₀ : ℝ}

/-- Averaged three-way correlated-sampling bound over a finite nonempty coordinate set `ι`: the
average mismatch probability of the samples for `D₁ i` and `D₂ i` is at most twice the average
of `tv(D₁ i, D₃ i)`, plus twice the average of `tv(D₂ i, D₃ i)`, plus `2η₀`. -/
theorem avg_three_sample_disagree_prob_le
    (P : ∀ i : ι, CorrProtocolApprox S₀ (Dsι i) η₀)
    (D₁ D₂ D₃ : ∀ i : ι, {D : FDist S₀ // D ∈ Dsι i}) :
    (∑ i : ι,
        (P i).ρ.prob (fun r => (P i).sample (D₁ i) r ≠ (P i).sample (D₂ i) r)) /
        (Fintype.card ι : ℝ)
      ≤ 2 * ((∑ i : ι, FDist.tv (D₁ i).val (D₃ i).val) / (Fintype.card ι : ℝ)) +
        2 * ((∑ i : ι, FDist.tv (D₂ i).val (D₃ i).val) / (Fintype.card ι : ℝ)) +
        2 * η₀ := by
  classical
  have hpoint :
      ∀ i : ι,
        (P i).ρ.prob (fun r => (P i).sample (D₁ i) r ≠ (P i).sample (D₂ i) r)
          ≤ 2 * FDist.tv (D₁ i).val (D₃ i).val +
            2 * FDist.tv (D₂ i).val (D₃ i).val + 2 * η₀ := by
    intro i
    exact (P i).three_sample_disagree_prob_le (D₁ i) (D₂ i) (D₃ i)
  have hsum :
      (∑ i : ι,
        (P i).ρ.prob (fun r => (P i).sample (D₁ i) r ≠ (P i).sample (D₂ i) r))
        ≤ ∑ i : ι,
          (2 * FDist.tv (D₁ i).val (D₃ i).val +
            2 * FDist.tv (D₂ i).val (D₃ i).val + 2 * η₀) := by
    exact Finset.sum_le_sum (fun i _hi => hpoint i)
  have hcard_pos : 0 < (Fintype.card ι : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hsum_expand :
      (∑ i : ι,
          (2 * FDist.tv (D₁ i).val (D₃ i).val +
            2 * FDist.tv (D₂ i).val (D₃ i).val + 2 * η₀))
        =
        2 * (∑ i : ι, FDist.tv (D₁ i).val (D₃ i).val) +
          2 * (∑ i : ι, FDist.tv (D₂ i).val (D₃ i).val) +
          (Fintype.card ι : ℝ) * (2 * η₀) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ i : ι,
        (P i).ρ.prob (fun r => (P i).sample (D₁ i) r ≠ (P i).sample (D₂ i) r)) /
        (Fintype.card ι : ℝ)
        ≤ (∑ i : ι,
            (2 * FDist.tv (D₁ i).val (D₃ i).val +
              2 * FDist.tv (D₂ i).val (D₃ i).val + 2 * η₀)) /
            (Fintype.card ι : ℝ) :=
          div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos)
    _ = 2 * ((∑ i : ι, FDist.tv (D₁ i).val (D₃ i).val) / (Fintype.card ι : ℝ)) +
          2 * ((∑ i : ι, FDist.tv (D₂ i).val (D₃ i).val) / (Fintype.card ι : ℝ)) +
          2 * η₀ := by
        rw [hsum_expand]
        field_simp [ne_of_gt hcard_pos]

/-- Averaged form with the two average total variation distances bounded by `γ₁` and `γ₂`: the
average mismatch probability is at most `2γ₁ + 2γ₂ + 2η₀`.  This is how Rao combines two Claim 30
estimates with Lemma 19. -/
theorem avg_three_sample_disagree_prob_le_of_avg_tv
    (P : ∀ i : ι, CorrProtocolApprox S₀ (Dsι i) η₀)
    (D₁ D₂ D₃ : ∀ i : ι, {D : FDist S₀ // D ∈ Dsι i}) {γ₁ γ₂ : ℝ}
    (h₁ :
      (∑ i : ι, FDist.tv (D₁ i).val (D₃ i).val) / (Fintype.card ι : ℝ) ≤ γ₁)
    (h₂ :
      (∑ i : ι, FDist.tv (D₂ i).val (D₃ i).val) / (Fintype.card ι : ℝ) ≤ γ₂) :
    (∑ i : ι,
        (P i).ρ.prob (fun r => (P i).sample (D₁ i) r ≠ (P i).sample (D₂ i) r)) /
        (Fintype.card ι : ℝ)
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η₀ := by
  have h :=
    avg_three_sample_disagree_prob_le (P := P) D₁ D₂ D₃
  nlinarith

end Average

end CorrProtocolApprox
end FDist

end

end Probability
