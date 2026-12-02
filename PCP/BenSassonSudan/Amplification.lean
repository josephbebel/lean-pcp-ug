import PCP.BenSassonSudan.Basic
import PCP.BGHSV04.Transform.SamplerAmplification

/-!
# Oblivious-sampler amplification for finite-alphabet PCPPs

This file formalizes the soundness-amplification step used in Corollary 6 of
Ben-Sasson--Sudan: running a probabilistically checkable proof of proximity (PCPP) verifier on
the sample points of an oblivious sampler and accepting iff every run accepts.  The sampler is
an explicit finite object whose defining property is exactly the event-hitting inequality used
by the paper.  `amplifiedPCPPAt` builds the amplified verifier from any such sampler, and
`exists_amplifiedPCPPAt_sameRandom` supplies a concrete sampler with a polynomial bound on the
number of samples.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-- A finite oblivious sampler for events of mass at least `threshold`.

The sampler's seed is the amplified verifier's random string and its
`sampleCount` outputs are the base verifier random strings used in one run.
The field `hit` says that every event of probability at least `threshold` is hit by some sample
with probability at least `1/2` over the seed; this is the averaging-sampler property used in
Corollary 6.
-/
structure ObliviousSampler (Base Seed : Type*) [Fintype Base] [Fintype Seed]
    (sampleCount : ℕ) (threshold : ℝ) where
  sample : Seed → Fin sampleCount → Base
  hit : ∀ E : Base → Prop, threshold ≤ Probability.eventProb E →
    (1 / 2 : ℝ) ≤
      Probability.eventProb (fun seed => ∃ i : Fin sampleCount, E (sample seed i))

/-- Pack the `i`-th base query of the sampler's `j`-th sampled execution. -/
def amplifiedQuery {Index ProofIndex Alphabet Rand Seed : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand] [Fintype Seed]
    {C : Set (Word Index Alphabet)} {s : ℝ → ℝ} {ε : ℝ}
    (q k : ℕ) (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s) (sampler : ObliviousSampler Rand Seed k ε)
    (seed : Seed) (j : Fin (k * q)) : Index ⊕ ProofIndex :=
  let ij := finProdFinEquiv.symm j
  V.query (sampler.sample seed ij.1) ij.2

@[simp]
theorem amplifiedQuery_prod {Index ProofIndex Alphabet Rand Seed : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand] [Fintype Seed]
    {C : Set (Word Index Alphabet)} {s : ℝ → ℝ} {ε : ℝ}
    (q k : ℕ) (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s) (sampler : ObliviousSampler Rand Seed k ε)
    (seed : Seed) (j : Fin k) (i : Fin q) :
    amplifiedQuery q k V sampler seed (finProdFinEquiv (j, i)) =
      V.query (sampler.sample seed j) i := by
  simp [amplifiedQuery]

/-- Accept iff all sampled executions of the base verifier accept. -/
def amplifiedAccept {Index ProofIndex Alphabet Rand Seed : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand] [Fintype Seed]
    {C : Set (Word Index Alphabet)} {s : ℝ → ℝ} {ε : ℝ}
    (q k : ℕ) (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s) (sampler : ObliviousSampler Rand Seed k ε)
    (seed : Seed) (answers : Fin (k * q) → Alphabet) : Prop :=
  ∀ j : Fin k,
    V.accept (sampler.sample seed j)
      (fun i => answers (finProdFinEquiv (j, i)))

/--
The amplified verifier of Corollary 6: it runs the base verifier `V` on each of the `k` sampled
random strings (making `k * q` queries) and accepts iff every run accepts.

The output soundness function records the fixed target `δ`: it is `1/2` at
that target and `0` elsewhere.  This is the finite-type formulation
of the paper's statement “for any fixed `δ` there exists a verifier”; the
sampler's seed length and sample count may depend on that target.
-/
def amplifiedPCPPAt {Index ProofIndex Alphabet Rand Seed : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand] [Fintype Seed]
    {q k : ℕ} {C : Set (Word Index Alphabet)} {s : ℝ → ℝ} (δ : ℝ)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s)
    (sampler : ObliviousSampler Rand Seed k (s δ)) :
    PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      (k * q) Seed C (fun δ' => if δ' = δ then (1 / 2 : ℝ) else 0) := by
  classical
  refine
    { query := amplifiedQuery q k V sampler
      accept := amplifiedAccept q k V sampler
      completeness := ?_
      soundness := ?_ }
  · intro x hx
    rcases V.completeness x hx with ⟨π, hπ⟩
    refine ⟨π, ?_⟩
    intro seed j
    simpa [amplifiedAccept, amplifiedQuery] using hπ (sampler.sample seed j)
  · intro δ' x hfar π
    by_cases hδ : δ' = δ
    · subst δ'
      let E : Rand → Prop := fun r =>
        ¬ V.accept r (fun i => Sum.elim x π (V.query r i))
      have hbase : s δ ≤ Probability.eventProb E := V.soundness δ x hfar π
      have hhit := sampler.hit E hbase
      have hevent :
          (fun seed : Seed =>
            ¬ amplifiedAccept q k V sampler seed
              (fun j => Sum.elim x π
                (amplifiedQuery q k V sampler seed j))) =
          (fun seed : Seed =>
            ∃ j : Fin k, E (sampler.sample seed j)) := by
        funext seed
        apply propext
        constructor
        · intro hreject
          by_contra hnohit
          push Not at hnohit
          apply hreject
          intro j
          have haccept :
              V.accept (sampler.sample seed j)
                (fun i => Sum.elim x π
                  (V.query (sampler.sample seed j) i)) := by
            by_contra hnot
            exact hnohit j hnot
          simpa [amplifiedQuery_prod] using haccept
        · rintro ⟨j, hj⟩ haccept
          exact hj (by
            simpa [amplifiedQuery_prod] using haccept j)
      rw [hevent]
      simpa using hhit
    · simp [hδ]
      exact Probability.eventProb_nonneg _

/-!
## The concrete zero-randomness-overhead sampler

The paper invokes an averaging sampler in Corollary 6.  The finite object used here is the
one-shot expander-neighborhood hitter constructed in
`PCP.BGHSV04.Transform.SamplerAmplification`: its seed type is the base random type itself,
so amplification adds no random strings, and its degree is polynomial in the
inverse base rejection probability.  The theorem below feeds that construction
to `amplifiedPCPPAt`.
-/

/-- **Corollary 6, concrete finite amplification step.**  If the base verifier
rejects words at distance `delta` with positive probability `s delta`, then there is a
verifier on the *same* random-string type that rejects such words with probability at least `1/2`,
with `k * q` queries where `k ≤ hitterDegBase * (1 + 2 / s delta) ^ hitterDegExp`.

The sampler that `amplifiedPCPPAt` takes as input is constructed here, not assumed. -/
theorem exists_amplifiedPCPPAt_sameRandom
    {Index ProofIndex Alphabet Rand : Type*}
    [Fintype Index] [DecidableEq Index] [Fintype ProofIndex]
    [Fintype Alphabet] [DecidableEq Alphabet] [Fintype Rand] [Nonempty Rand]
    {q : ℕ} {C : Set (Word Index Alphabet)} {s : ℝ → ℝ}
    (delta : ℝ)
    (V : PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
      q Rand C s)
    (hsound : 0 < s delta) :
    ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ (PCP.DinurReingold.hitterDegBase : ℝ) *
        (1 + 1 / ((s delta) * (1 / 2))) ^ PCP.DinurReingold.hitterDegExp ∧
      Nonempty
        (PCPPVerifier (Index := Index) (ProofIndex := ProofIndex)
          (k * q) Rand C
          (fun delta' => if delta' = delta then (1 / 2 : ℝ) else 0)) ∧
      Nonempty (ObliviousSampler Rand Rand k (s delta)) := by
  classical
  obtain ⟨k, hk, hkbound, Fam, _hcover⟩ :=
    PCP.DinurReingold.exists_neighborHitterFamily_target_deg
      (Fintype.card Rand) (s delta) (1 / 2) hsound (by norm_num) (by norm_num)
  let shortSampler : PCP.BGHSV04.ObliviousSampler Rand Rand k (s delta) (1 / 2) :=
    PCP.BGHSV04.ObliviousSampler.ofHittingSetFamily Fam
  let sampler : ObliviousSampler Rand Rand k (s delta) :=
    { sample := shortSampler.sample
      hit := by
        intro E hE
        have hhit := shortSampler.hit E hE
        norm_num at hhit ⊢
        exact hhit }
  refine ⟨k, hk, ?_, ⟨amplifiedPCPPAt delta V sampler⟩, ⟨sampler⟩⟩
  simpa [mul_comm] using hkbound

end

end
end PCP.BenSassonSudan
