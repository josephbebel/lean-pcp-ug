import Probability.FDist.CorrelatedSampling.Three

/-!
# All-same consequences of finite correlated sampling

After Claim 30 in Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
Holenstein's correlated sampling is used to compare Alice's and Bob's samples with the sample of
a third player who sees both questions. The relevant bad event is not only `B₁ ≠ B₂`; it is that
the pair `(B₁, B₂)` differs from the third player's diagonal pair `(B₃, B₃)`. This file bounds
the probability of that event and the total variation distance between the two pair laws by
`2·tv(D₁, D₃) + 2·tv(D₂, D₃) + 2η` for an `η`-approximate protocol `CorrProtocolApprox`.
-/

namespace Probability

noncomputable section

namespace FDist
namespace CorrProtocolApprox

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {Ds : Finset (FDist S)} {η : ℝ}

/-- The probability that the pair of samples `(B₁, B₂)` differs from the third player's diagonal
pair `(B₃, B₃)` is at most `2·tv(D₁, D₃) + 2·tv(D₂, D₃) + 2η`, by a union bound over the two
pairwise mismatch estimates against the third player. -/
theorem pair_to_third_sample_disagree_prob_le
    (P : CorrProtocolApprox S Ds η)
    (D₁ D₂ D₃ : {D : FDist S // D ∈ Ds}) :
    P.ρ.prob
        (fun r =>
          (P.sample D₁ r, P.sample D₂ r) ≠
            (P.sample D₃ r, P.sample D₃ r))
      ≤ 2 * FDist.tv D₁.val D₃.val + 2 * FDist.tv D₂.val D₃.val + 2 * η := by
  classical
  have hsubset :
      ∀ r,
        (P.sample D₁ r, P.sample D₂ r) ≠
            (P.sample D₃ r, P.sample D₃ r) →
          P.sample D₁ r ≠ P.sample D₃ r ∨
            P.sample D₂ r ≠ P.sample D₃ r := by
    intro r hpair
    by_cases h13 : P.sample D₁ r = P.sample D₃ r
    · right
      intro h23
      exact hpair (Prod.ext h13 h23)
    · exact Or.inl h13
  calc
    P.ρ.prob
        (fun r =>
          (P.sample D₁ r, P.sample D₂ r) ≠
            (P.sample D₃ r, P.sample D₃ r))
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

/-- The total variation distance between the law of the sample pair `(B₁, B₂)` and the law of
the third player's diagonal pair `(B₃, B₃)` is at most the probability that the two pairs differ. -/
theorem pair_to_third_sample_output_tv_le_prob
    (P : CorrProtocolApprox S Ds η)
    (D₁ D₂ D₃ : {D : FDist S // D ∈ Ds}) :
    FDist.tv
        (P.ρ.map fun r => (P.sample D₁ r, P.sample D₂ r))
        (P.ρ.map fun r => (P.sample D₃ r, P.sample D₃ r))
      ≤
    P.ρ.prob
      (fun r =>
        (P.sample D₁ r, P.sample D₂ r) ≠
          (P.sample D₃ r, P.sample D₃ r)) := by
  classical
  let joint : FDist ((S × S) × (S × S)) :=
    P.ρ.map fun r =>
      ((P.sample D₁ r, P.sample D₂ r),
        (P.sample D₃ r, P.sample D₃ r))
  have hleft :
      joint.map Prod.fst =
        P.ρ.map fun r => (P.sample D₁ r, P.sample D₂ r) := by
    unfold joint
    rw [FDist.map_map]
  have hright :
      joint.map Prod.snd =
        P.ρ.map fun r => (P.sample D₃ r, P.sample D₃ r) := by
    unfold joint
    rw [FDist.map_map]
  calc
    FDist.tv
        (P.ρ.map fun r => (P.sample D₁ r, P.sample D₂ r))
        (P.ρ.map fun r => (P.sample D₃ r, P.sample D₃ r))
        ≤ joint.prob (fun z => z.1 ≠ z.2) :=
          FDist.tv_of_coupling_mismatch joint hleft hright
    _ =
        P.ρ.prob
          (fun r =>
            (P.sample D₁ r, P.sample D₂ r) ≠
              (P.sample D₃ r, P.sample D₃ r)) := by
          unfold joint
          rw [FDist.prob_map_preimage]

/-- The total variation distance between the law of the sample pair `(B₁, B₂)` and the law of
the third player's diagonal pair `(B₃, B₃)` is at most `2·tv(D₁, D₃) + 2·tv(D₂, D₃) + 2η`. -/
theorem pair_to_third_sample_output_tv_le
    (P : CorrProtocolApprox S Ds η)
    (D₁ D₂ D₃ : {D : FDist S // D ∈ Ds}) :
    FDist.tv
        (P.ρ.map fun r => (P.sample D₁ r, P.sample D₂ r))
        (P.ρ.map fun r => (P.sample D₃ r, P.sample D₃ r))
      ≤ 2 * FDist.tv D₁.val D₃.val + 2 * FDist.tv D₂.val D₃.val + 2 * η := by
  exact le_trans (P.pair_to_third_sample_output_tv_le_prob D₁ D₂ D₃)
    (P.pair_to_third_sample_disagree_prob_le D₁ D₂ D₃)

end CorrProtocolApprox
end FDist

end

end Probability
