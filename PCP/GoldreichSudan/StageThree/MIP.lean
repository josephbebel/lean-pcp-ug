import PCP.GoldreichSudan.StageThree.Resources
import PCP.GoldreichSudan.CorollaryA4.Family

/-!
# The Stage-III promise problem as a three-prover MIP

This file presents the sampled verifier `W_{S₁,S₂,T}` of Goldreich--Sudan Lemma 4.5 as an
`MIP`. Its YES and NO predicates remain separate, as required for the promise gap. Lemma 4.5
and Corollaries 4.6--4.7 are stated and proved here from this MIP and its two-stage randomized
reduction.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

open scoped Classical

namespace StageThreePromise

/-- The shared outer sample size used by the Lemma-4.5 family at final soundness `ε`. -/
abbrev canonicalOuterSize (Q : ℕ → Type*) [∀ n, Fintype (Q n)] (ans : ℕ → ℕ) (ε : ℝ)
    (n : ℕ) : ℕ :=
  AbstractedVerifier.lemma412OuterSampleSize (Q n) (Fin (2 ^ ans n)) (ε / 7)

/-- The random-bit count of the canonically sampled Stage-III verifier. -/
abbrev canonicalRandomness (Q : ℕ → Type*) [∀ n, Fintype (Q n)] (ans : ℕ → ℕ) (ε : ℝ)
    (n : ℕ) : ℕ :=
  AbstractedVerifier.lemma412RandomBits (Q n) (Fin (2 ^ ans n))
    (Fin (2 ^ ans n)) (Fin (2 ^ ans n)) (ε / 7)

/-- The explicit bit accounting for a canonical Stage-III tuple `(φ,S₁,S₂,T)`: `n` source bits,
two outer lists whose questions are represented by coins of the Corollary-A.4 verifier, and an
inner list of pairs of such coins. Uniformity makes each query map surjective, so one coin
suffices to encode each sampled question. -/
def canonicalEncodedLength (Q : ℕ → Type*) [∀ n, Fintype (Q n)] (ans baseRand : ℕ → ℕ)
    (ε : ℝ) (n : ℕ) : ℕ :=
  n + 2 * canonicalOuterSize Q ans ε n * baseRand n
    + 2 ^ canonicalRandomness Q ans ε n * (2 * baseRand n)

/-- The sampled Stage-III tuples `(φ,S₁,S₂,T)` for a family of Corollary-A.4 verifiers. -/
abbrev Instance (Q Q₁ Q₂ Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] (ans : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (N₁ N₂ rand : ℕ → ℕ) (n : ℕ) :=
  Σ φ : PCP.SizedThreeSAT n,
    Σ S₁ : Fin (N₁ n) → Q₁ n,
      Σ S₂ : Fin (N₂ n) → Q₂ n,
        Fin (2 ^ rand n) → (V n φ).stageThreeSpace S₁ S₂

/-- The tagged union of the three Stage-III question spaces. -/
abbrev Question (Q Q₁ Q₂ : ℕ → Type*) (n : ℕ) := Q n ⊕ Q₁ n ⊕ Q₂ n

/-- The operational one-round verifier for a sampled Stage-III tuple. -/
def verifier (Q Q₁ Q₂ Ω : ℕ → Type*) [∀ n, Fintype (Ω n)]
    (ans : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (N₁ N₂ rand : ℕ → ℕ) (n : ℕ) :
    PCP.BSVW03.ProverOneRound 3 (Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n)
      (Fin (2 ^ rand n)) (Question Q Q₁ Q₂ n) (Fin (2 ^ ans n)) := by
  exact {
    query := fun i z k =>
      if i = 0 then Sum.inl ((V n z.1).q ((z.2.2.2 k).val.1.2))
      else if i = 1 then Sum.inr (Sum.inl ((V n z.1).q₁ ((z.2.2.2 k).val.1.2)))
      else Sum.inr (Sum.inr ((V n z.1).q₂ ((z.2.2.2 k).val.2.2)))
    decide := fun z k a =>
      (V n z.1).V₁ ((z.2.2.2 k).val.1.2) (a 0) (a 1) ∧
        (V n z.1).V₂ ((z.2.2.2 k).val.2.2) (a 0) (a 2)
  }

/-- The YES side of the sampled promise problem: `W_{S₁,S₂,T}` accepts some strategy triple
with probability one (`StageThreeYes`). -/
def IsYes (Q Q₁ Q₂ Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] (ans : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (N₁ N₂ rand : ℕ → ℕ) (n : ℕ) (z : Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n) : Prop :=
  (V n z.1).StageThreeYes z.2.1 z.2.2.1 z.2.2.2

/-- The NO side of the sampled promise problem: `W_{S₁,S₂,T}` accepts every strategy triple with
probability at most `ε` (`StageThreeNo`). -/
def IsNo (Q Q₁ Q₂ Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] (ans : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (N₁ N₂ rand : ℕ → ℕ) (ε : ℝ) (n : ℕ)
    (z : Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n) : Prop :=
  (V n z.1).StageThreeNo z.2.1 z.2.2.1 z.2.2.2 ε

/-- Turn the three untagged prover functions into a strategy on the tagged question union. -/
def strategyOf {Q Q₁ Q₂ A : Type*} (P : Q → A) (P₁ : Q₁ → A) (P₂ : Q₂ → A) :
    PCP.BSVW03.ProverOneRound.Strategy 3 (Q ⊕ Q₁ ⊕ Q₂) A :=
  fun _ q => match q with
    | Sum.inl x => P x
    | Sum.inr (Sum.inl x) => P₁ x
    | Sum.inr (Sum.inr x) => P₂ x

theorem acceptanceProb_strategyOf (Q Q₁ Q₂ Ω : ℕ → Type*) [∀ n, Fintype (Ω n)]
    (ans N₁ N₂ rand : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (n : ℕ) (z : Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n)
    (P : Q n → Fin (2 ^ ans n)) (P₁ : Q₁ n → Fin (2 ^ ans n))
    (P₂ : Q₂ n → Fin (2 ^ ans n)) :
    (verifier Q Q₁ Q₂ Ω ans V N₁ N₂ rand n).acceptanceProb z (strategyOf P P₁ P₂) =
      (V n z.1).stageThreeAcceptProb z.2.1 z.2.2.1 z.2.2.2 P P₁ P₂ := by
  apply congrArg Probability.eventProb
  funext k
  simp [PCP.BSVW03.ProverOneRound.accepts, verifier, strategyOf,
    AbstractedVerifier.stageThreeAccept]
  simp only [(z.2.2.2 k).property.2]
  simp

theorem acceptanceProb_eq_stageThreeAcceptProb (Q Q₁ Q₂ Ω : ℕ → Type*)
    [∀ n, Fintype (Ω n)] (ans N₁ N₂ rand : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (n : ℕ) (z : Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n)
    (strat : PCP.BSVW03.ProverOneRound.Strategy 3 (Question Q Q₁ Q₂ n)
      (Fin (2 ^ ans n))) :
    (verifier Q Q₁ Q₂ Ω ans V N₁ N₂ rand n).acceptanceProb z strat =
      (V n z.1).stageThreeAcceptProb z.2.1 z.2.2.1 z.2.2.2
        (fun q => strat 0 (Sum.inl q))
        (fun q₁ => strat 1 (Sum.inr (Sum.inl q₁)))
        (fun q₂ => strat 2 (Sum.inr (Sum.inr q₂))) := by
  apply congrArg Probability.eventProb
  funext k
  simp [PCP.BSVW03.ProverOneRound.accepts, verifier,
    AbstractedVerifier.stageThreeAccept]
  simp only [(z.2.2.2 k).property.2]
  simp

/-- The sampled Stage-III verifier is a three-prover MIP for its YES/NO promise. -/
def mip (Q Q₁ Q₂ Ω : ℕ → Type) [∀ n, Fintype (Q n)] [∀ n, Fintype (Q₁ n)]
    [∀ n, Fintype (Q₂ n)] [∀ n, Fintype (Ω n)] (ans N₁ N₂ rand : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (ε : ℝ) : MIP 3 1 ε rand ans (Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand)
      (IsYes Q Q₁ Q₂ Ω ans V N₁ N₂ rand) (IsNo Q Q₁ Q₂ Ω ans V N₁ N₂ rand ε) where
  Question := Question Q Q₁ Q₂
  questionFintype := inferInstance
  verifier := verifier Q Q₁ Q₂ Ω ans V N₁ N₂ rand
  completeness := by
    intro n z hz
    rcases hz with ⟨P, P₁, P₂, hprob⟩
    refine ⟨strategyOf P P₁ P₂, ?_⟩
    rw [acceptanceProb_strategyOf]
    exact hprob.ge
  soundness := by
    intro n z hz strat
    rw [acceptanceProb_eq_stageThreeAcceptProb]
    exact hz _ _ _

/-- A `4/5` fraction of outer coins, each with conditional success at least `5/6`, gives total
two-stage success at least `2/3`. This is the final multiplication `4/5 · 5/6 = 2/3` in
Lemma 4.12. -/
theorem twoStageAvg_ge_twoThirds {Outer : Type*} [Fintype Outer] (f : Outer → ℝ)
    (hf : ∀ ω, 0 ≤ f ω)
    (hgood : 4 / 5 ≤ Probability.eventProb (fun ω => 5 / 6 ≤ f ω)) :
    2 / 3 ≤ Probability.avg f := by
  classical
  have hpoint : ∀ ω : Outer,
      (5 / 6) * Probability.propIndicator (5 / 6 ≤ f ω) ≤ f ω := by
    intro ω
    by_cases h : 5 / 6 ≤ f ω
    · simpa [Probability.propIndicator, h] using h
    · simpa [Probability.propIndicator, h] using hf ω
  calc
    2 / 3 = (5 / 6) * (4 / 5) := by norm_num
    _ ≤ (5 / 6) * Probability.eventProb (fun ω => 5 / 6 ≤ f ω) := by
      gcongr
    _ = Probability.avg (fun ω => (5 / 6) * Probability.propIndicator (5 / 6 ≤ f ω)) := by
      rw [Probability.avg_mul_left]
      rfl
    _ ≤ Probability.avg f := Probability.avg_le_avg hpoint

/-- The randomized reduction of Lemma 4.5 from 3SAT to the sampled Stage-III promise problem: the
outer coins are the samples `(S₁,S₂)`, the inner coins the sample `T`, and `φ` maps to
`(φ,S₁,S₂,T)`. It is built from the length bound `hlength`, the perfect completeness `hcomplete`
of the Corollary-A.4 verifiers on satisfiable formulas, and the two-stage soundness event `hsound`
of Lemma 4.12 (probability `4/5` over `(S₁,S₂)`, then `5/6` over `T`). -/
def reduction (Q Q₁ Q₂ Ω : ℕ → Type) [∀ n, DecidableEq (Q n)]
    [∀ n, DecidableEq (Q₁ n)] [∀ n, DecidableEq (Q₂ n)]
    [∀ n, Fintype (Q₁ n)] [∀ n, Fintype (Q₂ n)] [∀ n, Fintype (Ω n)]
    (ans N₁ N₂ rand ell : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (ε : ℝ) (instanceLength : ∀ n, Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand n → ℕ)
    (hlength : ∀ n (φ : PCP.SizedThreeSAT n)
      (SS : (Fin (N₁ n) → Q₁ n) × (Fin (N₂ n) → Q₂ n))
      (T : Fin (2 ^ rand n) → (V n φ).stageThreeSpace SS.1 SS.2),
      instanceLength n ⟨φ, SS.1, SS.2, T⟩ ≤ ell n)
    (hcomplete : ∀ n (φ : PCP.SizedThreeSAT n),
      PCP.sizedThreeSATSatisfiable φ →
      ∃ (P : Q n → Fin (2 ^ ans n)) (P₁ : Q₁ n → Fin (2 ^ ans n))
        (P₂ : Q₂ n → Fin (2 ^ ans n)),
        ∀ r : Ω n,
          (V n φ).V₁ r (P ((V n φ).q r)) (P₁ ((V n φ).q₁ r)) ∧
            (V n φ).V₂ r (P ((V n φ).q r)) (P₂ ((V n φ).q₂ r)))
    (hsound : ∀ n (φ : PCP.SizedThreeSAT n),
      ¬ PCP.sizedThreeSATSatisfiable φ →
      4 / 5 ≤ Probability.eventProb
        (fun SS : (Fin (N₁ n) → Q₁ n) × (Fin (N₂ n) → Q₂ n) =>
          5 / 6 ≤ Probability.eventProb
            (fun T : Fin (2 ^ rand n) → (V n φ).stageThreeSpace SS.1 SS.2 =>
              IsNo Q Q₁ Q₂ Ω ans V N₁ N₂ rand ε n ⟨φ, SS.1, SS.2, T⟩))) :
    RandomizedReduction PCP.SizedThreeSAT
      (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
      (Instance Q Q₁ Q₂ Ω ans V N₁ N₂ rand)
      (IsYes Q Q₁ Q₂ Ω ans V N₁ N₂ rand)
      (IsNo Q Q₁ Q₂ Ω ans V N₁ N₂ rand ε) instanceLength ell := by
  classical
  exact {
    OuterCoins := fun n _ => (Fin (N₁ n) → Q₁ n) × (Fin (N₂ n) → Q₂ n)
    InnerCoins := fun n φ SS =>
      Fin (2 ^ rand n) → (V n φ).stageThreeSpace SS.1 SS.2
    map := fun _ φ SS T => ⟨φ, SS.1, SS.2, T⟩
    length_le := hlength
    maps_yes := by
      intro n φ hφ SS T
      obtain ⟨P, P₁, P₂, hP⟩ := hcomplete n φ hφ
      refine ⟨P, P₁, P₂, (eventProb_eq_one_iff _).2 ?_⟩
      intro k
      exact ⟨(hP ((T k).val.1.2)).1, (hP ((T k).val.2.2)).2⟩
    maps_no := by
      intro n φ hφ
      apply twoStageAvg_ge_twoThirds
      · intro SS
        exact Probability.eventProb_nonneg _
      · exact hsound n φ hφ
  }

/-- The Stage-III reduction at Lemma 4.12's canonical sample sizes. The Corollary-A.4 verifier is
used at soundness `ε/7`, so the sampled verifier has soundness `ε`. -/
def canonicalReduction (Q Q₁ Q₂ Ω : ℕ → Type) [∀ n, DecidableEq (Q n)]
    [∀ n, DecidableEq (Q₁ n)] [∀ n, DecidableEq (Q₂ n)]
    [∀ n, Fintype (Q n)] [∀ n, Fintype (Q₁ n)] [∀ n, Fintype (Q₂ n)]
    [∀ n, Fintype (Ω n)]
    [∀ n, Nonempty (Ω n)] (ans ell : ℕ → ℕ)
    (V : ∀ n, PCP.SizedThreeSAT n →
      AbstractedVerifier (Q n) (Q₁ n) (Q₂ n) (Fin (2 ^ ans n)) (Fin (2 ^ ans n))
        (Fin (2 ^ ans n)) (Ω n))
    (ε : ℝ) (hε : 0 < ε)
    (instanceLength : ∀ n,
      Instance Q Q₁ Q₂ Ω ans V (canonicalOuterSize Q ans ε) (canonicalOuterSize Q ans ε)
        (canonicalRandomness Q ans ε) n → ℕ)
    (hlength : ∀ n (φ : PCP.SizedThreeSAT n)
      (SS : (Fin (canonicalOuterSize Q ans ε n) → Q₁ n) ×
        (Fin (canonicalOuterSize Q ans ε n) → Q₂ n))
      (T : Fin (2 ^ canonicalRandomness Q ans ε n) →
        (V n φ).stageThreeSpace SS.1 SS.2),
      instanceLength n ⟨φ, SS.1, SS.2, T⟩ ≤ ell n)
    (hcomplete : ∀ n (φ : PCP.SizedThreeSAT n),
      PCP.sizedThreeSATSatisfiable φ →
      ∃ (P : Q n → Fin (2 ^ ans n)) (P₁ : Q₁ n → Fin (2 ^ ans n))
        (P₂ : Q₂ n → Fin (2 ^ ans n)),
        ∀ r : Ω n,
          (V n φ).V₁ r (P ((V n φ).q r)) (P₁ ((V n φ).q₁ r)) ∧
            (V n φ).V₂ r (P ((V n φ).q r)) (P₂ ((V n φ).q₂ r)))
    (hproperties : ∀ n (φ : PCP.SizedThreeSAT n),
      ¬ PCP.sizedThreeSATSatisfiable φ → (V n φ).Properties (ε / 7)) :
    RandomizedReduction PCP.SizedThreeSAT
      (fun _ φ => PCP.sizedThreeSATSatisfiable φ)
      (Instance Q Q₁ Q₂ Ω ans V (canonicalOuterSize Q ans ε) (canonicalOuterSize Q ans ε)
        (canonicalRandomness Q ans ε))
      (IsYes Q Q₁ Q₂ Ω ans V (canonicalOuterSize Q ans ε) (canonicalOuterSize Q ans ε)
        (canonicalRandomness Q ans ε))
      (IsNo Q Q₁ Q₂ Ω ans V (canonicalOuterSize Q ans ε) (canonicalOuterSize Q ans ε)
        (canonicalRandomness Q ans ε) ε)
      instanceLength ell := by
  apply reduction Q Q₁ Q₂ Ω ans _ _ _ ell V ε instanceLength hlength hcomplete
  intro n φ hφ
  obtain ⟨r₀⟩ := (inferInstance : Nonempty (Ω n))
  letI : Nonempty (Q n) := ⟨(V n φ).q r₀⟩
  have hseven : 7 * (ε / 7) = ε := by ring
  dsimp only [canonicalOuterSize, canonicalRandomness]
  simpa only [IsNo, AbstractedVerifier.StageThreeNo, hseven] using
    AbstractedVerifier.lemma412_canonical
    (V := V n φ) (ε := ε / 7) (by positivity) (hproperties n φ hφ)

end StageThreePromise

/-- The inner tape of the Stage-III encoding satisfies the Lemma-4.5 length envelope. -/
theorem innerEncodedTerm_family_bound (Q : ℕ → Type*) [∀ n, Fintype (Q n)]
    (ans baseRand m : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (hm : ∀ n, 1 ≤ m n)
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Fintype.card (Q n) : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)))
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (baseRand n : ℝ) ≤
      C * (PCP.logInputSize n + (m n : ℝ) * Real.log ((m n : ℝ) + 2)))
    (hans : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) *
          (2 * baseRand n) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)) := by
  obtain ⟨B, hB, hbase⟩ := PCP.GoldreichSudan.logarithmicResource_family_bound
    baseRand m hm hbase
  obtain ⟨R, hR, hrand⟩ := PCP.GoldreichSudan.canonicalRandomness_family_bound
    Q ans m (ε / 7) (by positivity) hm hQ hans
  let D := max (max B R) 2
  let C := 4 * D + 2
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_right _ 2)
  have hC : 0 < C := by simp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn
  let mR : ℝ := m n
  let nR : ℝ := n
  let M : ℝ := mR + 2
  have hmR : 1 ≤ mR := by
    simp only [mR]
    exact_mod_cast hm n
  have hmRpos : 0 < mR := zero_lt_one.trans_le hmR
  have hnR : 2 ≤ nR := by
    simp only [nR]
    exact_mod_cast hn
  have hnRpos : 0 < nR := by linarith
  have hM : 3 ≤ M := by simp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hinput : PCP.logInputSize n = Real.log nR / Real.log 2 := by
    simp [PCP.logInputSize, nR, Nat.max_eq_left hn]
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogTwoOne : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hbaseN := hbase n hn
  change (baseRand n : ℝ) ≤ B * M ^ (B * mR) * nR ^ (1 / mR) at hbaseN
  have hrandN := hrand n hn
  change (StageThreePromise.canonicalRandomness Q ans ε n : ℝ) ≤
    (2 + R / mR) * PCP.logInputSize n + R * mR * Real.log M at hrandN
  have hpowInput : (2 : ℝ) ^ ((2 + R / mR) * PCP.logInputSize n) =
      nR ^ (2 + R / mR) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hnRpos]
    congr 1
    rw [hinput]
    field_simp
  have hpowM : (2 : ℝ) ^ (R * mR * Real.log M) ≤ M ^ (R * mR) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hMpos]
    apply Real.exp_le_exp.mpr
    have hRm : 0 ≤ R * mR := mul_nonneg hR.le hmRpos.le
    nlinarith [mul_nonneg hRm (Real.log_nonneg (by linarith : 1 ≤ M))]
  have hpow : ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) ≤
      M ^ (R * mR) * nR ^ (2 + R / mR) := by
    calc
      ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) =
          (2 : ℝ) ^ (StageThreePromise.canonicalRandomness Q ans ε n : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((2 + R / mR) * PCP.logInputSize n +
          R * mR * Real.log M) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hrandN
      _ = (2 : ℝ) ^ ((2 + R / mR) * PCP.logInputSize n) *
          (2 : ℝ) ^ (R * mR * Real.log M) := Real.rpow_add (by norm_num) _ _
      _ ≤ nR ^ (2 + R / mR) * M ^ (R * mR) := by
        rw [hpowInput]
        exact mul_le_mul_of_nonneg_left hpowM (Real.rpow_nonneg hnRpos.le _)
      _ = M ^ (R * mR) * nR ^ (2 + R / mR) := by ring
  have hBD : B ≤ D := le_trans (le_max_left B R) (le_max_left _ 2)
  have hRD : R ≤ D := le_trans (le_max_right B R) (le_max_left _ 2)
  have hDC : 2 * D ≤ C := by simp only [C]; linarith
  have hTwoC : 2 ≤ C := by
    have : 2 ≤ D := le_max_right _ 2
    linarith
  have hCoeff : 2 * B ≤ C := by linarith
  have hMpow : M ^ ((R + B) * mR) ≤ M ^ (C * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) hmRpos.le
  have hNpow : nR ^ (2 + (R + 1) / mR) ≤ nR ^ (2 + C / mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hDiv : (R + 1) / mR ≤ C / mR :=
      (div_le_div_iff_of_pos_right hmRpos).2 (by linarith [hRD, hTwoC])
    linarith
  calc
    ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) *
          (2 * baseRand n) ≤
        (M ^ (R * mR) * nR ^ (2 + R / mR)) *
          (2 * (B * M ^ (B * mR) * nR ^ (1 / mR))) := by
      gcongr
    _ = (2 * B) * (M ^ (R * mR) * M ^ (B * mR)) *
        (nR ^ (2 + R / mR) * nR ^ (1 / mR)) := by ring
    _ = (2 * B) * M ^ ((R + B) * mR) * nR ^ (2 + (R + 1) / mR) := by
      rw [← Real.rpow_add hMpos, ← Real.rpow_add hnRpos]
      congr 2 <;> field_simp <;> ring
    _ ≤ C * M ^ (C * mR) * nR ^ (2 + C / mR) := by gcongr
    _ = _ := by simp only [C, M, mR, nR]

set_option maxHeartbeats 600000 in
/-- The two outer-list terms of the Stage-III encoded length satisfy the Lemma-4.5 length
envelope. -/
theorem outerEncodedTerm_family_bound (Q : ℕ → Type*) [∀ n, Fintype (Q n)]
    (ans baseRand m : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (hm : ∀ n, 1 ≤ m n)
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Fintype.card (Q n) : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)))
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (baseRand n : ℝ) ≤
      C * (PCP.logInputSize n + (m n : ℝ) * Real.log ((m n : ℝ) + 2)))
    (hans : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (2 * StageThreePromise.canonicalOuterSize Q ans ε n * baseRand n : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)) := by
  obtain ⟨CQ, hCQ, hQ⟩ := hQ
  obtain ⟨CA, hCA, hans⟩ := hans
  obtain ⟨B, hB, hbase⟩ := PCP.GoldreichSudan.logarithmicResource_family_bound
    baseRand m hm hbase
  let logTwo := Real.log 2
  let logThree := Real.log 3
  let LQ := CQ / logTwo + (Real.log (CQ + 1) / logTwo + 1) / logThree
  have hlogTwo : 0 < logTwo := Real.log_pos (by norm_num)
  have hlogThree : 0 < logThree := Real.log_pos (by norm_num)
  have hlogCQ : 0 < Real.log (CQ + 1) := Real.log_pos (by linarith)
  have hLQ : 0 < LQ := by simp only [LQ]; positivity
  have hqlogAdd : ∀ n : ℕ, 2 ≤ n →
      (Nat.clog 2 (Fintype.card (Q n) + 1) : ℝ) ≤
        (2 + CQ / (m n : ℝ)) * PCP.logInputSize n +
          LQ * (m n : ℝ) * Real.log ((m n : ℝ) + 2) := by
    intro n hn
    let mR : ℝ := m n
    let nR : ℝ := n
    let q := Fintype.card (Q n)
    let qlog := Nat.clog 2 (q + 1)
    have hmR : 1 ≤ mR := by
      simp only [mR]
      exact_mod_cast hm n
    have hmRpos : 0 < mR := zero_lt_one.trans_le hmR
    have hnR : 2 ≤ nR := by
      simp only [nR]
      exact_mod_cast hn
    have hnRpos : 0 < nR := by linarith
    have hlogM : logThree ≤ Real.log (mR + 2) := by
      apply Real.log_le_log (by norm_num)
      linarith
    have hlogMpos : 0 < Real.log (mR + 2) := hlogThree.trans_le hlogM
    have hmLog : logThree ≤ mR * Real.log (mR + 2) :=
      hlogM.trans (le_mul_of_one_le_left hlogMpos.le hmR)
    have hinput : PCP.logInputSize n = Real.log nR / logTwo := by
      simp [PCP.logInputSize, nR, logTwo, Nat.max_eq_left hn]
    have hqpow : 1 ≤ (mR + 2) ^ (CQ * mR) :=
      Real.one_le_rpow (by linarith) (mul_nonneg hCQ.le hmRpos.le)
    have hnqpow : 1 ≤ nR ^ (2 + CQ / mR) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hqProd : 1 ≤ (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) :=
      one_le_mul_of_one_le_of_one_le hqpow hnqpow
    have hqplus : (q + 1 : ℕ) ≤
        (CQ + 1) * (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) := by
      have hqn := hQ n hn
      change (q : ℝ) ≤ CQ * (mR + 2) ^ (CQ * mR) *
        nR ^ (2 + CQ / mR) at hqn
      exact_mod_cast (show (q : ℝ) + 1 ≤
        (CQ + 1) * (mR + 2) ^ (CQ * mR) * nR ^ (2 + CQ / mR) by nlinarith)
    have hlogQplus : Real.log (q + 1 : ℕ) ≤
        Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
          (2 + CQ / mR) * Real.log nR := by
      calc
        Real.log (q + 1 : ℕ) ≤
            Real.log ((CQ + 1) * (mR + 2) ^ (CQ * mR) *
              nR ^ (2 + CQ / mR)) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast hqplus
        _ = Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
            (2 + CQ / mR) * Real.log nR := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_rpow (by linarith : 0 < mR + 2), Real.log_rpow hnRpos]
    have hc := cast_clog_two_le_logb_add_one (q + 1) (by omega)
    simp only [Real.logb, qlog] at hc
    have habs : Real.log (CQ + 1) / logTwo + 1 ≤
        ((Real.log (CQ + 1) / logTwo + 1) / logThree) *
          (mR * Real.log (mR + 2)) := by
      calc
        Real.log (CQ + 1) / logTwo + 1 =
            ((Real.log (CQ + 1) / logTwo + 1) / logThree) * logThree := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hmLog (by positivity)
    calc
      (qlog : ℝ) ≤ Real.log (q + 1 : ℕ) / logTwo + 1 := hc
      _ ≤ (Real.log (CQ + 1) + CQ * mR * Real.log (mR + 2) +
          (2 + CQ / mR) * Real.log nR) / logTwo + 1 := by gcongr
      _ = (2 + CQ / mR) * PCP.logInputSize n +
          CQ / logTwo * mR * Real.log (mR + 2) +
          (Real.log (CQ + 1) / logTwo + 1) := by
        rw [hinput]
        field_simp
        ring
      _ ≤ (2 + CQ / mR) * PCP.logInputSize n +
          LQ * mR * Real.log (mR + 2) := by
        simp only [LQ]
        nlinarith
  have hqlogRaw : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Nat.clog 2 (Fintype.card (Q n) + 1) : ℝ) ≤
        C * (PCP.logInputSize n +
          (m n : ℝ) * Real.log ((m n : ℝ) + 2)) := by
    refine ⟨max (max (2 + CQ) LQ) 1, ?_, ?_⟩
    · exact lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    intro n hn
    have hinput0 : 0 ≤ PCP.logInputSize n := by
      rw [show PCP.logInputSize n = Real.log (n : ℝ) / logTwo by
        simp [PCP.logInputSize, logTwo, Nat.max_eq_left hn]]
      apply div_nonneg (Real.log_nonneg ?_) hlogTwo.le
      have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hmLog0 : 0 ≤ (m n : ℝ) * Real.log ((m n : ℝ) + 2) := by
      exact mul_nonneg (by positivity) (Real.log_nonneg (by
        have : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm n
        linarith))
    let t := (m n : ℝ) * Real.log ((m n : ℝ) + 2)
    calc
      (Nat.clog 2 (Fintype.card (Q n) + 1) : ℝ) ≤
          (2 + CQ / (m n : ℝ)) * PCP.logInputSize n + LQ * t := by
        simpa only [t, mul_assoc] using hqlogAdd n hn
      _ ≤ max (max (2 + CQ) LQ) 1 * PCP.logInputSize n +
          max (max (2 + CQ) LQ) 1 * t := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right (by
            have hdiv : CQ / (m n : ℝ) ≤ CQ := by
              have hmPos : (0 : ℝ) < m n := by
                exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hm n))
              apply (div_le_iff₀ hmPos).2
              have hmOne : (1 : ℝ) ≤ m n := by exact_mod_cast hm n
              nlinarith [mul_le_mul_of_nonneg_left hmOne hCQ.le]
            exact (by
              apply le_trans (by linarith : 2 + CQ / (m n : ℝ) ≤ 2 + CQ)
              exact le_trans (le_max_left _ LQ) (le_max_left _ 1))) hinput0)
          (mul_le_mul_of_nonneg_right
            (le_trans (le_max_right (2 + CQ) LQ) (le_max_left _ 1)) hmLog0)
      _ = max (max (2 + CQ) LQ) 1 *
          (PCP.logInputSize n + t) := by ring
      _ = _ := by simp only [t]
  obtain ⟨L, hL, hqlog⟩ := PCP.GoldreichSudan.logarithmicResource_family_bound
    (fun n => Nat.clog 2 (Fintype.card (Q n) + 1)) m hm hqlogRaw
  let cN : ℝ := Nat.ceil (AbstractedVerifier.lemma412Constant (ε / 7))
  let D := max (max (max (max CQ CA) B) L) (max cN 2)
  let C := 2 * D ^ 2 * (D + 1) * (D + 2) + 3 * D + 2
  have hcN0 : 0 < cN := by
    simp only [cN]
    exact_mod_cast Nat.ceil_pos.mpr (AbstractedVerifier.lemma412Constant_pos (by positivity))
  have hD : 0 < D := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right cN 2)
    (le_max_right _ (max cN 2)))
  have hC : 0 < C := by simp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn
  let mR : ℝ := m n
  let nR : ℝ := n
  let M : ℝ := mR + 2
  let q := Fintype.card (Q n)
  let a := ans n
  let qlog := Nat.clog 2 (q + 1)
  let sample := StageThreePromise.canonicalOuterSize Q ans ε n
  have hmR : 1 ≤ mR := by
    simp only [mR]
    exact_mod_cast hm n
  have hmRpos : 0 < mR := zero_lt_one.trans_le hmR
  have hnR : 2 ≤ nR := by
    simp only [nR]
    exact_mod_cast hn
  have hnRpos : 0 < nR := by linarith
  have hM : 3 ≤ M := by simp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hCQD : CQ ≤ D := le_trans (le_max_left CQ CA)
    (le_trans (le_max_left _ B) (le_trans (le_max_left _ L) (le_max_left _ _)))
  have hCAD : CA ≤ D := le_trans (le_max_right CQ CA)
    (le_trans (le_max_left _ B) (le_trans (le_max_left _ L) (le_max_left _ _)))
  have hBD : B ≤ D := le_trans (le_max_right (max CQ CA) B)
    (le_trans (le_max_left _ L) (le_max_left _ _))
  have hLD : L ≤ D := le_trans (le_max_right (max (max CQ CA) B) L) (le_max_left _ _)
  have hcND : cN ≤ D := le_trans (le_max_left cN 2) (le_max_right _ _)
  have htwoD : 2 ≤ D := le_trans (le_max_right cN 2) (le_max_right _ _)
  have hDm0 : 0 ≤ D * mR := mul_nonneg hD.le hmRpos.le
  have hMpOne : 1 ≤ M ^ (D * mR) := Real.one_le_rpow (by linarith) hDm0
  have hnInvOne : 1 ≤ nR ^ (1 / mR) := Real.one_le_rpow (by linarith) (by positivity)
  have hqn := hQ n hn
  change (q : ℝ) ≤ CQ * M ^ (CQ * mR) * nR ^ (2 + CQ / mR) at hqn
  have hqPowMono : M ^ (CQ * mR) ≤ M ^ (D * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right hCQD hmRpos.le
  have hqNPowMono : nR ^ (2 + CQ / mR) ≤ nR ^ (2 + D / mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    gcongr
  have hqNorm : (q : ℝ) ≤ D * M ^ (D * mR) * nR ^ (2 + D / mR) := by
    exact hqn.trans (mul_le_mul
      (mul_le_mul hCQD hqPowMono (Real.rpow_nonneg hMpos.le _) hD.le)
      hqNPowMono (Real.rpow_nonneg hnRpos.le _) (by positivity))
  have hqPlus : (q : ℝ) + 1 ≤
      (D + 1) * M ^ (D * mR) * nR ^ (2 + D / mR) := by
    have hunit : 1 ≤ M ^ (D * mR) * nR ^ (2 + D / mR) :=
      one_le_mul_of_one_le_of_one_le hMpOne
        (Real.one_le_rpow (by linarith) (by positivity))
    nlinarith [hqNorm, zero_le_one.trans hunit]
  have han := hans n hn
  change (a : ℝ) ≤ M ^ CA * nR ^ (1 / (8 * mR)) at han
  have haMPow : M ^ CA ≤ M ^ (D * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact hCAD.trans (le_mul_of_one_le_right hD.le hmR)
  have haNPow : nR ^ (1 / (8 * mR)) ≤ nR ^ (1 / mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have haNorm : (a : ℝ) ≤ M ^ (D * mR) * nR ^ (1 / mR) :=
    han.trans (mul_le_mul haMPow haNPow
      (Real.rpow_nonneg hnRpos.le _) (Real.rpow_nonneg hMpos.le _))
  have hln := hqlog n hn
  change (qlog : ℝ) ≤ L * M ^ (L * mR) * nR ^ (1 / mR) at hln
  have hlMPow : M ^ (L * mR) ≤ M ^ (D * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right hLD hmRpos.le
  have hlNorm : (qlog : ℝ) ≤ D * M ^ (D * mR) * nR ^ (1 / mR) := by
    exact hln.trans (mul_le_mul
      (mul_le_mul hLD hlMPow (Real.rpow_nonneg hMpos.le _) hD.le)
      le_rfl (Real.rpow_nonneg hnRpos.le _) (by positivity))
  have hscaleOne : 1 ≤ M ^ (D * mR) * nR ^ (1 / mR) :=
    one_le_mul_of_one_le_of_one_le hMpOne hnInvOne
  have hsumNorm : (a : ℝ) + qlog + 1 ≤
      (D + 2) * (M ^ (D * mR) * nR ^ (1 / mR)) := by
    nlinarith [haNorm, hlNorm, zero_le_one.trans hscaleOne]
  have hsampleNat : sample ≤
      Nat.ceil (AbstractedVerifier.lemma412Constant (ε / 7)) * (q + 1) *
        (a + qlog + 1) := by
    let c := AbstractedVerifier.lemma412Constant (ε / 7)
    let cNat := Nat.ceil c
    have hcpos : 0 < c := AbstractedVerifier.lemma412Constant_pos (by positivity)
    have hcle : c ≤ cNat := Nat.le_ceil c
    have hlogA : Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) ≤ a :=
      log_card_fin_two_pow_le a
    have hlogQ : Real.log (Fintype.card (Q n) : ℝ) ≤ qlog := by
      simpa [q, qlog] using log_nat_le_clog_two_succ q
    have hfactor : 1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
        (Real.log (Fintype.card (Q n) : ℝ)) ≤ (a + qlog + 1 : ℕ) := by
      calc
        1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
            (Real.log (Fintype.card (Q n) : ℝ)) ≤ 1 + ((a : ℝ) + qlog) := by
          gcongr
          exact max_le (hlogA.trans (le_add_of_nonneg_right (by positivity)))
            (hlogQ.trans (le_add_of_nonneg_left (by positivity)))
        _ = (a + qlog + 1 : ℕ) := by push_cast; ring
    have hfactor0 : 0 ≤ 1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
        (Real.log (Fintype.card (Q n) : ℝ)) := by
      have hlogA0 : 0 ≤ Real.log (Fintype.card (Fin (2 ^ a)) : ℝ) := by
        apply Real.log_nonneg
        simp only [Fintype.card_fin]
        exact_mod_cast (pow_pos (by norm_num : 0 < (2 : ℕ)) a)
      have := hlogA0.trans (le_max_left _ (Real.log (Fintype.card (Q n) : ℝ)))
      linarith
    simp only [sample, StageThreePromise.canonicalOuterSize,
      AbstractedVerifier.lemma412OuterSampleSize]
    rw [Nat.ceil_le]
    change c * (q : ℝ) *
      (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
        (Real.log (Fintype.card (Q n) : ℝ))) ≤
      (cNat * (q + 1) * (a + qlog + 1) : ℕ)
    push_cast
    calc
      c * (q : ℝ) * (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
          (Real.log (Fintype.card (Q n) : ℝ))) ≤
        cNat * (q + 1) * (1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
          (Real.log (Fintype.card (Q n) : ℝ))) := by
        exact mul_le_mul
          (mul_le_mul hcle (by norm_num : (q : ℝ) ≤ q + 1) (by positivity) (by positivity))
          le_rfl hfactor0 (by positivity)
      _ ≤ cNat * (q + 1) * (a + qlog + 1) := by
        have hfactor' : 1 + max (Real.log (Fintype.card (Fin (2 ^ a)) : ℝ))
            (Real.log (Fintype.card (Q n) : ℝ)) ≤ (a : ℝ) + qlog + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using hfactor
        exact mul_le_mul_of_nonneg_left hfactor' (by positivity)
  have hsample : (sample : ℝ) ≤
      D * (D + 1) * (D + 2) * M ^ (2 * D * mR) *
        nR ^ (2 + (D + 1) / mR) := by
    have hsampleCast : (sample : ℝ) ≤ cN * ((q : ℝ) + 1) * ((a : ℝ) + qlog + 1) := by
      simp only [cN]
      exact_mod_cast hsampleNat
    calc
      (sample : ℝ) ≤ cN * ((q : ℝ) + 1) * ((a : ℝ) + qlog + 1) := hsampleCast
      _ ≤ D * ((D + 1) * M ^ (D * mR) * nR ^ (2 + D / mR)) *
          ((D + 2) * (M ^ (D * mR) * nR ^ (1 / mR))) := by gcongr
      _ = D * (D + 1) * (D + 2) *
          (M ^ (D * mR) * M ^ (D * mR)) *
          (nR ^ (2 + D / mR) * nR ^ (1 / mR)) := by ring
      _ = D * (D + 1) * (D + 2) * M ^ (2 * D * mR) *
          nR ^ (2 + (D + 1) / mR) := by
        have hMMul : M ^ (D * mR) * M ^ (D * mR) = M ^ (2 * D * mR) := by
          rw [← Real.rpow_add hMpos]
          congr 1
          ring
        have hnMul : nR ^ (2 + D / mR) * nR ^ (1 / mR) =
            nR ^ (2 + (D + 1) / mR) := by
          rw [← Real.rpow_add hnRpos]
          congr 1
          ring
        rw [hMMul, hnMul]
  have hbaseN := hbase n hn
  change (baseRand n : ℝ) ≤ B * M ^ (B * mR) * nR ^ (1 / mR) at hbaseN
  have hCoeff : 2 * D * (D + 1) * (D + 2) * B ≤ C := by
    calc
      2 * D * (D + 1) * (D + 2) * B ≤
          2 * D * (D + 1) * (D + 2) * D := by gcongr
      _ = 2 * D ^ 2 * (D + 1) * (D + 2) := by ring
      _ ≤ C := by simp only [C]; linarith
  have hExp : 2 * D + B ≤ C := by
    calc
      2 * D + B ≤ 3 * D := by linarith
      _ ≤ C := by
        simp only [C]
        have : 0 ≤ 2 * D ^ 2 * (D + 1) * (D + 2) := by positivity
        linarith
  have hTwoC : 2 ≤ C := by
    simp only [C]
    have : 0 ≤ 2 * D ^ 2 * (D + 1) * (D + 2) := by positivity
    linarith
  have hMFinal : M ^ ((2 * D + B) * mR) ≤ M ^ (C * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact mul_le_mul_of_nonneg_right hExp hmRpos.le
  have hnFinal : nR ^ (2 + (D + 2) / mR) ≤ nR ^ (2 + C / mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hNum : D + 2 ≤ C := by
      simp only [C]
      nlinarith [hD]
    have hDiv : (D + 2) / mR ≤ C / mR :=
      (div_le_div_iff_of_pos_right hmRpos).2 hNum
    linarith
  calc
    (2 * StageThreePromise.canonicalOuterSize Q ans ε n * baseRand n : ℝ) =
        2 * (sample : ℝ) * baseRand n := by simp only [sample]
    _ ≤ 2 * (D * (D + 1) * (D + 2) * M ^ (2 * D * mR) *
          nR ^ (2 + (D + 1) / mR)) *
        (B * M ^ (B * mR) * nR ^ (1 / mR)) := by gcongr
    _ = (2 * D * (D + 1) * (D + 2) * B) *
        (M ^ (2 * D * mR) * M ^ (B * mR)) *
        (nR ^ (2 + (D + 1) / mR) * nR ^ (1 / mR)) := by ring
    _ = (2 * D * (D + 1) * (D + 2) * B) *
        M ^ ((2 * D + B) * mR) * nR ^ (2 + (D + 2) / mR) := by
      have hMMul : M ^ (2 * D * mR) * M ^ (B * mR) =
          M ^ ((2 * D + B) * mR) := by
        rw [← Real.rpow_add hMpos]
        congr 1
        ring
      have hnMul : nR ^ (2 + (D + 1) / mR) * nR ^ (1 / mR) =
          nR ^ (2 + (D + 2) / mR) := by
        rw [← Real.rpow_add hnRpos]
        congr 1
        ring
      rw [hMMul, hnMul]
    _ ≤ C * M ^ (C * mR) * nR ^ (2 + C / mR) := by
      exact mul_le_mul
        (mul_le_mul hCoeff hMFinal (Real.rpow_nonneg hMpos.le _) (by positivity))
        hnFinal (Real.rpow_nonneg hnRpos.le _) (by positivity)
    _ = _ := by simp only [C, M, mR, nR]

theorem canonicalEncodedLength_family_bound (Q : ℕ → Type*) [∀ n, Fintype (Q n)]
    (ans baseRand m : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (hm : ∀ n, 1 ≤ m n)
    (hQ : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Fintype.card (Q n) : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)))
    (hbase : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (baseRand n : ℝ) ≤
      C * (PCP.logInputSize n + (m n : ℝ) * Real.log ((m n : ℝ) + 2)))
    (hans : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (StageThreePromise.canonicalEncodedLength Q ans baseRand ε n : ℝ) ≤
        C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ)) *
          (n : ℝ) ^ (2 + C / (m n : ℝ)) := by
  obtain ⟨C₁, hC₁, hOuter⟩ := outerEncodedTerm_family_bound
    Q ans baseRand m ε hε hm hQ hbase hans
  obtain ⟨C₂, hC₂, hInner⟩ := innerEncodedTerm_family_bound
    Q ans baseRand m ε hε hm hQ hbase hans
  let C := C₁ + C₂ + 1
  have hC : 0 < C := by simp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn
  let mR : ℝ := m n
  let nR : ℝ := n
  let M : ℝ := mR + 2
  have hmR : 1 ≤ mR := by
    simp only [mR]
    exact_mod_cast hm n
  have hmRpos : 0 < mR := zero_lt_one.trans_le hmR
  have hnR : 2 ≤ nR := by
    simp only [nR]
    exact_mod_cast hn
  have hnRpos : 0 < nR := by linarith
  have hM : 3 ≤ M := by simp only [M]; linarith
  have hMpos : 0 < M := by linarith
  have hC₁C : C₁ ≤ C := by simp only [C]; linarith
  have hC₂C : C₂ ≤ C := by simp only [C]; linarith
  have hOneC : 1 ≤ C := by simp only [C]; linarith
  have hMone : 1 ≤ M ^ (C * mR) :=
    Real.one_le_rpow (by linarith) (mul_nonneg hC.le hmRpos.le)
  have hnOne : 1 ≤ nR ^ (2 + C / mR) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hOuterN := hOuter n hn
  change (2 * StageThreePromise.canonicalOuterSize Q ans ε n * baseRand n : ℝ) ≤
    C₁ * M ^ (C₁ * mR) * nR ^ (2 + C₁ / mR) at hOuterN
  have hOuter' : (2 * StageThreePromise.canonicalOuterSize Q ans ε n * baseRand n : ℝ) ≤
      C₁ * M ^ (C * mR) * nR ^ (2 + C / mR) := by
    refine hOuterN.trans (mul_le_mul (mul_le_mul le_rfl ?_ ?_ ?_) ?_ ?_ ?_)
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      exact mul_le_mul_of_nonneg_right hC₁C hmRpos.le
    · exact Real.rpow_nonneg hMpos.le _
    · exact hC₁.le
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      simpa [add_comm] using
        add_le_add_left ((div_le_div_iff_of_pos_right hmRpos).2 hC₁C) 2
    · exact Real.rpow_nonneg hnRpos.le _
    · positivity
  have hInnerN := hInner n hn
  change ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) *
      (2 * baseRand n) ≤ C₂ * M ^ (C₂ * mR) * nR ^ (2 + C₂ / mR) at hInnerN
  have hInner' : ((2 ^ StageThreePromise.canonicalRandomness Q ans ε n : ℕ) : ℝ) *
      (2 * baseRand n) ≤ C₂ * M ^ (C * mR) * nR ^ (2 + C / mR) := by
    refine hInnerN.trans (mul_le_mul (mul_le_mul le_rfl ?_ ?_ ?_) ?_ ?_ ?_)
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      exact mul_le_mul_of_nonneg_right hC₂C hmRpos.le
    · exact Real.rpow_nonneg hMpos.le _
    · exact hC₂.le
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      simpa [add_comm] using
        add_le_add_left ((div_le_div_iff_of_pos_right hmRpos).2 hC₂C) 2
    · exact Real.rpow_nonneg hnRpos.le _
    · positivity
  have hnBase : nR ≤ M ^ (C * mR) * nR ^ (2 + C / mR) := by
    have hnPow : nR ≤ nR ^ (2 + C / mR) := by
      have hDiv : 0 ≤ C / mR := div_nonneg hC.le hmRpos.le
      have hExpOne : (1 : ℝ) ≤ 2 + C / mR := by linarith
      have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ nR)
        hExpOne
      simpa only [Real.rpow_one] using hpow
    exact hnPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hnRpos.le _) hMone)
  have hInnerReal : (2 : ℝ) ^ StageThreePromise.canonicalRandomness Q ans ε n *
      (2 * baseRand n) ≤ C₂ * M ^ (C * mR) * nR ^ (2 + C / mR) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hInner'
  unfold StageThreePromise.canonicalEncodedLength
  push_cast
  calc
    nR + (2 * StageThreePromise.canonicalOuterSize Q ans ε n * baseRand n : ℝ) +
        (2 : ℝ) ^ StageThreePromise.canonicalRandomness Q ans ε n *
          (2 * baseRand n) ≤
      (M ^ (C * mR) * nR ^ (2 + C / mR)) +
        C₁ * M ^ (C * mR) * nR ^ (2 + C / mR) +
        C₂ * M ^ (C * mR) * nR ^ (2 + C / mR) := by
      exact add_le_add (add_le_add hnBase hOuter') hInnerReal
    _ = C * M ^ (C * mR) * nR ^ (2 + C / mR) := by
      simp only [C]
      ring
    _ = _ := by simp only [C, M, mR, nR]


/-! ## Lemma 4.5 -/

/-- A target-normalized `n^(1/(8m))` answer estimate implies the paper's conventional
`n^(O(1/m))` estimate. The maximum with `1` simultaneously weakens the polynomial-in-`m`
factor and the exponent of `n`. -/
theorem normalizedAnswerBound_weaken (m ans : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (1 / (8 * (m n : ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ) ≤
      ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (C / (m n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨max C 1, hC.trans_le (le_max_left _ _), ?_⟩
  intro n hn
  have hmR : (0 : ℝ) < m n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hm n))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn.trans' (by norm_num)
  have hbase : ((m n : ℝ) + 2) ^ C ≤ ((m n : ℝ) + 2) ^ max C 1 :=
    Real.rpow_le_rpow_of_exponent_le (by
      have hmn : (0 : ℝ) ≤ m n := by positivity
      linarith) (le_max_left _ _)
  have hexponent : (1 : ℝ) / m n ≤ max C 1 / m n := by
    exact (div_le_div_iff_of_pos_right hmR).2 (le_max_right _ _)
  have hnPow : (n : ℝ) ^ (1 / (8 * (m n : ℝ))) ≤
      (n : ℝ) ^ (max C 1 / (m n : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hnR
    calc
      (1 : ℝ) / (8 * (m n : ℝ)) ≤ 1 / (m n : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      _ ≤ max C 1 / (m n : ℝ) := hexponent
  exact (hbound n hn).trans (mul_le_mul hbase hnPow
    (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))

/-- **Lemma 4.5, corrected**:

> For every `ε > 0` and functions `m(n), ℓ(n)` satisfying
> `ℓ(n) = Ω(m(n)^{Ω(m(n))} · n^{1+Ω(1/m(n))})`, SAT reduces in probabilistic polynomial time,
> under `ℓ(n)`-length preserving reductions, to a promise problem
> `Π ∈ MIP_{1,ε}[3, (1 + 1/m(n))·log n + O(m(n) log m(n)), m(n)^{O(1)}·n^{O(1/m(n))}]`.

The displayed quotation is the paper's claim. The field tower of Lemma A.2 formalized in
`PCP.GoldreichSudan.GapPCS` uses a proper extension `F/H`, so the first prover's question set of
Corollary A.4 is already quadratic in `n` (`ERRATA.md` E47). The statement proved below therefore
has leading randomness coefficient `2` and encoded length `m(n)^{O(m(n))} · n^{2+O(1/m(n))}`.
Recovering the printed coefficient `1` needs a construction that avoids the proper field
extension, not a sharper estimate of this verifier.

**Not captured**: "in probabilistic polynomial time". This library has no model of
computation for these reductions, so the reduction is captured extensionally by
`RandomizedReduction` (see its docstring) and nothing here asserts that the family of maps is
computable, let alone efficiently.
"`ℓ(n)`-length preserving" is captured by an intrinsic target-instance length and the
`RandomizedReduction.length_le` field. This is the same extensional convention
`PCP.GoldreichSudan.GapPCS` uses for Lemmas A.2/A.3.

The paper's nested asymptotic notation suppresses the constants in the constructed instance
length. To keep those constants linked to the construction, the formal statement existentially
returns `ell` and an explicit upper bound on it. Accepting an arbitrary `ell` from an unrelated
lower-bound witness would not suffice to prove that the constructed tuples have length at most
`ell n`.

The proof follows GS: instantiate the verifier of Corollary A.4 at `ε' = ε/7`, form
`W_{S₁,S₂,T}` (this file), take `Π` to be the tuples `(φ, S₁, S₂, T)` with the promise
`StageThreeYes` / `StageThreeNo`, and apply Lemma 4.12. -/
theorem lemma45 (ε : ℝ) (hε : 0 < ε) (m : ℕ → ℕ) (hm : ∀ n, 1 ≤ m n) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ans ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ell n : ℝ)
        ≤ C * ((m n : ℝ) + 2) ^ (C * (m n : ℝ))
            * (n : ℝ) ^ (2 + C / (m n : ℝ))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (rand n : ℝ)
        ≤ (2 + C / (m n : ℝ)) * PCP.logInputSize n
            + C * (m n : ℝ) * Real.log ((m n : ℝ) + 2)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (ans n : ℝ)
        ≤ ((m n : ℝ) + 2) ^ C * (n : ℝ) ^ (C / (m n : ℝ))) ∧
      (∃ M : MIP 3 1 ε rand ans Instance Valid Invalid,
        ∃ hansPos : ∀ n, 0 < ans n,
          ∀ n (z : Instance n) (k : Fin (2 ^ rand n)),
            Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
              (Cslib.Circuits.single fun bits => decide ((M.verifier n).decide z k
                (fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (ans n)
                  ((PCP.HarshaSudan.answerFlatten 3 (ans n)).symm bits i)))) ≤
              (1000 * (ans n) ^ 6 : ℕ)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  classical
  obtain ⟨Q, Q₁, Q₂, upstreamAns, baseRand, instQ, instQ₁, instQ₂, V,
      hcomplete, hproperties, hQ, hbaseRand, hupstreamAns, hansPos, hCircuit⟩ :=
    corollary_A4 (ε / 7) (by positivity) m hm
  letI : ∀ n, Fintype (Q n) := instQ
  letI : ∀ n, Fintype (Q₁ n) := instQ₁
  letI : ∀ n, Fintype (Q₂ n) := instQ₂
  let Ω : ℕ → Type := fun n => Fin (2 ^ baseRand n)
  let N : ℕ → ℕ := StageThreePromise.canonicalOuterSize Q upstreamAns ε
  let rand : ℕ → ℕ := StageThreePromise.canonicalRandomness Q upstreamAns ε
  let Instance : ℕ → Type :=
    StageThreePromise.Instance Q Q₁ Q₂ Ω upstreamAns V N N rand
  let Valid : ∀ n, Instance n → Prop :=
    StageThreePromise.IsYes Q Q₁ Q₂ Ω upstreamAns V N N rand
  let Invalid : ∀ n, Instance n → Prop :=
    StageThreePromise.IsNo Q Q₁ Q₂ Ω upstreamAns V N N rand ε
  let ell : ℕ → ℕ := StageThreePromise.canonicalEncodedLength Q upstreamAns baseRand ε
  let instanceLength : ∀ n, Instance n → ℕ := fun n _ => ell n
  refine ⟨Instance, Valid, Invalid, instanceLength, rand, upstreamAns, ell, ?_, ?_,
    normalizedAnswerBound_weaken m upstreamAns hm hupstreamAns, ?_, ?_⟩
  · simpa only [ell] using
      canonicalEncodedLength_family_bound Q upstreamAns baseRand m ε hε hm hQ hbaseRand
        hupstreamAns
  · simpa only [rand, StageThreePromise.canonicalRandomness] using
      canonicalRandomness_family_bound Q upstreamAns m (ε / 7) (by positivity) hm hQ
        hupstreamAns
  · refine ⟨StageThreePromise.mip Q Q₁ Q₂ Ω upstreamAns N N rand V ε, hansPos, ?_⟩
    intro n z k
    convert hCircuit n z.1 (z.2.2.2 k).val.1.2 (z.2.2.2 k).val.2.2 using 1
    congr 1
    funext bits i
    exact decide_eq_decide.mpr Iff.rfl
  · refine ⟨StageThreePromise.canonicalReduction Q Q₁ Q₂ Ω upstreamAns ell V ε hε
      instanceLength ?_ hcomplete hproperties⟩
    intro n φ SS T
    rfl





/-! ## Corollaries 4.6 and 4.7

The two special cases of Lemma 4.5, at `m(n) = poly(log log n)` and `m(n) = √log n`. As in
`PCP.BSVW03.sqrtLog` and `PCP.logInputSize`, every `O(·)` below is an explicit
`∃ C, 0 < C ∧ ∀ n, …`; no `Asymptotics.IsBigO`. -/

/-- The integer-valued `log log n` used to index Corollary 4.6's polynomial `p`. -/
def logLogNat (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n)

theorem tendsto_logLogNat_atTop :
    Filter.Tendsto logLogNat Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro k
  refine ⟨2 ^ (2 ^ k), ?_⟩
  intro n hn
  unfold logLogNat
  have hn0 : n ≠ 0 := by
    have hpow : 0 < 2 ^ (2 ^ k) := by positivity
    omega
  have hinner : 2 ^ k ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two hn0).2 hn
  have hinner0 : Nat.log 2 n ≠ 0 := by
    have hpow : 0 < 2 ^ k := by positivity
    omega
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two hinner0).2 hinner

theorem two_pow_logLogNat_le_logInputSize {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ logLogNat n ≤ PCP.logInputSize n := by
  have hlogPos : 0 < Nat.log 2 n := by
    have hlogOne : 1 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hn)
    omega
  have hpowNat : 2 ^ logLogNat n ≤ Nat.log 2 n := by
    exact Nat.pow_log_le_self 2 hlogPos.ne'
  have hpowReal : ((2 ^ logLogNat n : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast hpowNat
  have hnatLog : (Nat.log 2 n : ℝ) ≤ PCP.logInputSize n := by
    have h := Real.natLog_le_logb n 2
    rw [show PCP.logInputSize n = Real.logb 2 (n : ℝ) by
      unfold PCP.logInputSize Real.logb
      congr 2
      exact_mod_cast Nat.max_eq_left hn]
    exact h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpowReal.trans hnatLog

theorem ceilQuotient_bounds (a d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    1 ≤ (a + d - 1) / d ∧
      a ≤ ((a + d - 1) / d) * d ∧
      (a + d - 1) / d ≤ a / d + 2 := by
  have hdle : d ≤ a + d - 1 := by omega
  have hpos : 0 < (a + d - 1) / d := Nat.div_pos hdle hd
  have hlowerRaw : a + d - 1 ≤ ((a + d - 1) / d) * d + d - 1 := by
    exact (Nat.div_le_iff_le_mul hd).1 le_rfl
  have hdecomp := Nat.div_add_mod a d
  have hdecomp' : (a / d) * d + a % d = a := by
    simpa only [Nat.mul_comm] using hdecomp
  have hmod := Nat.mod_lt a hd
  constructor
  · omega
  constructor
  · omega
  · apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.add_mul]
    omega

theorem eventually_const_mul_rpow_le_two_pow (C c : ℝ) (hC : 0 < C)
    (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop,
      C * ((k : ℝ) + 2) ^ c ≤ (2 : ℝ) ^ k := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle :=
    (isLittleO_rpow_exp_pos_mul_atTop c hlogTwo).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcoef : 0 < 1 / (C * (2 : ℝ) ^ c) := by positivity
  have hBound := hLittle.bound hcoef
  filter_upwards [hBound, Filter.eventually_ge_atTop (2 : ℕ)] with k hbound hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hshift : (k : ℝ) + 2 ≤ 2 * k := by linarith
  have hshiftPow : ((k : ℝ) + 2) ^ c ≤ (2 * (k : ℝ)) ^ c :=
    Real.rpow_le_rpow (by positivity) hshift (le_of_lt hc)
  have hmulPow : (2 * (k : ℝ)) ^ c = (2 : ℝ) ^ c * (k : ℝ) ^ c := by
    rw [Real.mul_rpow (by norm_num) hk0]
  have hexp : Real.exp (Real.log 2 * (k : ℝ)) = (2 : ℝ) ^ k := by
    calc
      Real.exp (Real.log 2 * (k : ℝ)) = (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  simp only [Function.comp_apply] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hk0 c), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), hexp] at hbound
  calc
    C * ((k : ℝ) + 2) ^ c ≤ C * ((2 : ℝ) ^ c * (k : ℝ) ^ c) := by
      rw [← hmulPow]
      exact mul_le_mul_of_nonneg_left hshiftPow hC.le
    _ ≤ C * ((2 : ℝ) ^ c * ((1 / (C * (2 : ℝ) ^ c)) * (2 : ℝ) ^ k)) := by
      gcongr
    _ = (2 : ℝ) ^ k := by field_simp

set_option maxHeartbeats 1000000 in
theorem corollary46_randomness_endpoint
    (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ p k)
    (hpPoly : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ,
      (p k : ℝ) ≤ C * ((k : ℝ) + 2) ^ c)
    (rand mfun : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hmfun : ∀ n, mfun n =
      (2 ^ logLogNat n + p (logLogNat n) * (logLogNat n + 2) ^ 2 - 1) /
        (p (logLogNat n) * (logLogNat n + 2) ^ 2))
    (hrand : ∀ n : ℕ, 2 ≤ n →
      (rand n : ℝ) ≤ (2 + C / (mfun n : ℝ)) * PCP.logInputSize n +
        C * (mfun n : ℝ) * Real.log ((mfun n : ℝ) + 2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (rand n : ℝ) ≤
        (2 + D / (p (logLogNat n) : ℝ)) * PCP.logInputSize n := by
  refine ⟨C + 1, by positivity, ?_⟩
  obtain ⟨Cp, cp, hCp, hcp, hpbound⟩ := hpPoly
  let X : ℝ := 8 * Cp ^ 2 + 8 * C + 8
  have hdom : ∀ᶠ k : ℕ in Filter.atTop,
      2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp + 2) ≤ (2 : ℝ) ^ k := by
    simpa only [mul_pow] using
      eventually_const_mul_rpow_le_two_pow
        (2 * Cp ^ 2) (2 * cp + 2) (by positivity) (by positivity)
  have hdomHalf : ∀ᶠ k : ℕ in Filter.atTop,
      2 * Cp * ((k : ℝ) + 2) ^ (cp + 2) ≤ (2 : ℝ) ^ k :=
    eventually_const_mul_rpow_le_two_pow
      (2 * Cp) (cp + 2) (by positivity) (by positivity)
  have hdomN := tendsto_logLogNat_atTop.eventually hdom
  have hdomHalfN := tendsto_logLogNat_atTop.eventually hdomHalf
  have hkLarge : ∀ᶠ n : ℕ in Filter.atTop,
      Nat.ceil X ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually
      (Filter.eventually_ge_atTop (Nat.ceil X))
  have hkOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually
      (Filter.eventually_ge_atTop 1)
  have hnLarge : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n :=
    Filter.eventually_ge_atTop 2
  filter_upwards [hdomN, hdomHalfN, hkLarge, hkOne, hnLarge]
    with n hdomN hdomHalfN hkLargeNat hkOneNat hn
  let k : ℕ := logLogNat n
  let a : ℕ := 2 ^ k
  let s : ℕ := p k * (k + 2) ^ 2
  let m : ℕ := (a + s - 1) / s
  have hkLargeR : X ≤ (k : ℝ) := by
    have h := (Nat.ceil_le).1 hkLargeNat
    simpa [k] using h
  have hkOneR : (1 : ℕ) ≤ k := by simpa [k] using hkOneNat
  have hpkNat : 0 < p k := lt_of_lt_of_le Nat.zero_lt_one (hp k)
  have hpk : 0 < (p k : ℝ) := by exact_mod_cast hpkNat
  have hskNat : 0 < s := by
    simp only [s]
    exact Nat.mul_pos hpkNat (by positivity)
  have hsk : 0 < (s : ℝ) := by exact_mod_cast hskNat
  have hakNat : 0 < a := by simp only [a]; positivity
  have hak : 0 < (a : ℝ) := by exact_mod_cast hakNat
  have hmBounds := ceilQuotient_bounds a s hakNat hskNat
  have hmOne : 1 ≤ m := by simpa only [m] using hmBounds.1
  have haCeil : a ≤ m * s := by simpa only [m] using hmBounds.2.1
  have hmCeil : m ≤ a / s + 2 := by simpa only [m] using hmBounds.2.2
  have hdomN' : 2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp + 2) ≤ (2 : ℝ) ^ k := by
    simpa only [k] using hdomN
  have hdomHalfN' : 2 * Cp * ((k : ℝ) + 2) ^ (cp + 2) ≤ (2 : ℝ) ^ k := by
    simpa only [k] using hdomHalfN
  have hpboundk : (p k : ℝ) ≤ Cp * ((k : ℝ) + 2) ^ cp := hpbound k
  have hK : 0 < ((k : ℝ) + 2) := by positivity
  have hpow : (((k : ℝ) + 2) ^ cp : ℝ) ^ (2 : ℕ) =
      ((k : ℝ) + 2) ^ (2 * cp) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
  have hpolySq :
      2 * (p k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ k := by
    calc
      2 * (p k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 ≤
          2 * (Cp * ((k : ℝ) + 2) ^ cp) ^ 2 * ((k : ℝ) + 2) ^ 2 := by
        gcongr
      _ = 2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp + 2) := by
        calc
          2 * (Cp * ((k : ℝ) + 2) ^ cp) ^ 2 * ((k : ℝ) + 2) ^ 2 =
              2 * Cp ^ 2 * (((k : ℝ) + 2) ^ cp) ^ 2 * ((k : ℝ) + 2) ^ 2 := by ring
          _ = 2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp) * ((k : ℝ) + 2) ^ 2 := by
            rw [hpow]
          _ = 2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp + 2) := by
            have hadd : ((k : ℝ) + 2) ^ (2 * cp) * ((k : ℝ) + 2) ^ 2 =
                ((k : ℝ) + 2) ^ (2 * cp + 2) := by
              rw [← Real.rpow_natCast]
              rw [← Real.rpow_add hK]
              norm_num
            rw [show 2 * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp) * ((k : ℝ) + 2) ^ 2 =
              2 * Cp ^ 2 * (((k : ℝ) + 2) ^ (2 * cp) * ((k : ℝ) + 2) ^ 2) by ring, hadd]
      _ ≤ (2 : ℝ) ^ k := hdomN'
  have hsCast : (s : ℝ) = (p k : ℝ) * ((k : ℝ) + 2) ^ 2 := by
    simp only [s, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have haEq : (a : ℝ) = (2 : ℝ) ^ k := by simp [a]
  have haCeilR : (a : ℝ) ≤ (m : ℝ) * (s : ℝ) := by exact_mod_cast haCeil
  have hprod :
      (2 * (p k : ℝ)) * ((p k : ℝ) * ((k : ℝ) + 2) ^ 2) ≤
        (m : ℝ) * ((p k : ℝ) * ((k : ℝ) + 2) ^ 2) := by
    calc
      (2 * (p k : ℝ)) * ((p k : ℝ) * ((k : ℝ) + 2) ^ 2) =
          2 * (p k : ℝ) ^ 2 * ((k : ℝ) + 2) ^ 2 := by ring
      _ ≤ (a : ℝ) := by rw [haEq]; exact hpolySq
      _ ≤ (m : ℝ) * ((p k : ℝ) * ((k : ℝ) + 2) ^ 2) := by
        rw [← hsCast]
        exact haCeilR
  have hmLower : 2 * (p k : ℝ) ≤ (m : ℝ) :=
    le_of_mul_le_mul_right hprod (by positivity)
  have hInv : 1 / (m : ℝ) ≤ 1 / (2 * (p k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hmLower
  have haTwo : 2 ≤ a := by
    simp only [a]
    simpa using (Nat.pow_le_pow_right (by norm_num : 2 > 0) hkOneR)
  have hmLeA : m ≤ a := by
    simp only [m]
    apply (Nat.div_le_iff_le_mul hskNat).2
    have hmul : a ≤ a * s := Nat.le_mul_of_pos_right a hskNat
    omega
  have hmPlus : (m : ℝ) + 2 ≤ 2 * (a : ℝ) := by
    have haTwoR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haTwo
    have hmAReal : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmLeA
    linarith
  have hlogM : Real.log ((m : ℝ) + 2) ≤ (k : ℝ) + 2 := by
    have hlogLe := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 2) hmPlus
    rw [Real.log_mul (by norm_num) (by positivity)] at hlogLe
    have hloga : Real.log (a : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [show (a : ℝ) = (2 : ℝ) ^ k by simp [a], Real.log_pow]
    rw [hloga] at hlogLe
    have hlogTwo : Real.log 2 ≤ (1 : ℝ) := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    nlinarith
  have hL : (a : ℝ) ≤ PCP.logInputSize n := by
    calc
      (a : ℝ) = (2 : ℝ) ^ k := haEq
      _ ≤ PCP.logInputSize n := by simpa [k] using two_pow_logLogNat_le_logInputSize hn
  have hsUpper : (s : ℝ) ≤ (a : ℝ) / 2 := by
    have hpowAdd : ((k : ℝ) + 2) ^ cp * ((k : ℝ) + 2) ^ (2 : ℝ) =
        ((k : ℝ) + 2) ^ (cp + 2) := by
      rw [← Real.rpow_add hK]
    have hsBound : (s : ℝ) ≤ Cp * ((k : ℝ) + 2) ^ (cp + 2) := by
      calc
        (s : ℝ) = (p k : ℝ) * ((k : ℝ) + 2) ^ 2 := hsCast
        _ ≤ (Cp * ((k : ℝ) + 2) ^ cp) * ((k : ℝ) + 2) ^ 2 := by
          gcongr
        _ = Cp * ((k : ℝ) + 2) ^ (cp + 2) := by
          have hadd : ((k : ℝ) + 2) ^ cp * ((k : ℝ) + 2) ^ 2 =
              ((k : ℝ) + 2) ^ (cp + 2) := by
            rw [← Real.rpow_natCast]
            rw [← Real.rpow_add hK]
            norm_num
          rw [show (Cp * ((k : ℝ) + 2) ^ cp) * ((k : ℝ) + 2) ^ 2 =
            Cp * (((k : ℝ) + 2) ^ cp * ((k : ℝ) + 2) ^ 2) by ring, hadd]
    nlinarith [hdomHalfN', haEq]
  have hqmulNat : m * s ≤ a + s - 1 := by
    simpa only [m] using Nat.div_mul_le_self (a + s - 1) s
  have hqmulR : (m : ℝ) * (s : ℝ) ≤ (a : ℝ) + (s : ℝ) - 1 := by
    have hsumOne : 1 ≤ a + s := by omega
    calc
      (m : ℝ) * (s : ℝ) = ((m * s : ℕ) : ℝ) := by norm_num [Nat.cast_mul]
      _ ≤ ((a + s - 1 : ℕ) : ℝ) := by exact_mod_cast hqmulNat
      _ = (a : ℝ) + (s : ℝ) - 1 := by
        rw [Nat.cast_sub hsumOne]
        norm_num
  have hmMul : (m : ℝ) * (s : ℝ) ≤ 2 * (a : ℝ) := by
    nlinarith [hqmulR, hsUpper]
  have hpmK : (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2 ≤ 2 * (a : ℝ) := by
    calc
      (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2 =
          (m : ℝ) * (s : ℝ) := by rw [hsCast]; ring
      _ ≤ 2 * (a : ℝ) := hmMul
  have hlogM0 : 0 ≤ Real.log ((m : ℝ) + 2) := by
    apply Real.log_nonneg
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmOne
    linarith
  have h4C : 4 * C ≤ (k : ℝ) + 2 := by
    dsimp [X] at hkLargeR
    have hCpSq : 0 ≤ Cp ^ 2 := sq_nonneg Cp
    linarith [hkLargeR, hCpSq]
  have h4CK : 4 * C * ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right h4C (le_of_lt hK)
    simpa [pow_two] using h
  have hmainMul : 2 * C * (p k : ℝ) * (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
      PCP.logInputSize n := by
    have h1 : 2 * C * (p k : ℝ) * (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
        2 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) := by
      exact mul_le_mul_of_nonneg_left hlogM (by positivity)
    have h2 : 4 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ≤
        (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2 := by
      have h2raw := mul_le_mul_of_nonneg_left h4CK
        (by positivity : 0 ≤ (p k : ℝ) * (m : ℝ))
      calc
        4 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) =
            (p k : ℝ) * (m : ℝ) * (4 * C * ((k : ℝ) + 2)) := by ring
        _ ≤ (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2 := h2raw
    have h3 : 2 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ≤
        ((p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2) / 2 := by
      have h3raw := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc
        2 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) =
            (1 / 2 : ℝ) * (4 * C * (p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2) := h3raw
        _ = ((p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2) / 2 := by ring
    have h4 : ((p k : ℝ) * (m : ℝ) * ((k : ℝ) + 2) ^ 2) / 2 ≤ (a : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      simpa [mul_comm] using hpmK
    exact le_trans (h1.trans h3) (h4.trans hL)
  have hmain : C * (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
      PCP.logInputSize n / (2 * (p k : ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p k : ℝ))).2
    calc
      C * (m : ℝ) * Real.log ((m : ℝ) + 2) * (2 * (p k : ℝ)) =
          2 * C * (p k : ℝ) * (m : ℝ) * Real.log ((m : ℝ) + 2) := by ring
      _ ≤ PCP.logInputSize n := hmainMul
  have hInvL := mul_le_mul_of_nonneg_right hInv (show 0 ≤ PCP.logInputSize n by
    exact le_trans hak.le hL)
  have hCInvL : (C / (m : ℝ)) * PCP.logInputSize n ≤
      (C / (2 * (p k : ℝ))) * PCP.logInputSize n := by
    have h := mul_le_mul_of_nonneg_left hInv hC.le
    exact mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv, mul_assoc] using h)
      (show 0 ≤ PCP.logInputSize n by exact le_trans hak.le hL)
  have hAdd :
      (C / (m : ℝ)) * PCP.logInputSize n +
        C * (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
        ((C + 1) / (2 * (p k : ℝ))) * PCP.logInputSize n := by
    calc
      (C / (m : ℝ)) * PCP.logInputSize n +
          C * (m : ℝ) * Real.log ((m : ℝ) + 2) ≤
          (C / (2 * (p k : ℝ))) * PCP.logInputSize n +
            PCP.logInputSize n / (2 * (p k : ℝ)) :=
        add_le_add hCInvL hmain
      _ = ((C + 1) / (2 * (p k : ℝ))) * PCP.logInputSize n := by field_simp
  have hRand := hrand n hn
  have hRand' :
      (rand n : ℝ) ≤ (2 + C / (m : ℝ)) * PCP.logInputSize n +
        C * (m : ℝ) * Real.log ((m : ℝ) + 2) := by
    simpa [hmfun n, k, a, s, m] using hRand
  calc
    (rand n : ℝ) ≤ (2 + C / (m : ℝ)) * PCP.logInputSize n +
        C * (m : ℝ) * Real.log ((m : ℝ) + 2) := hRand'
    _ = 2 * PCP.logInputSize n + (C / (m : ℝ)) * PCP.logInputSize n +
        C * (m : ℝ) * Real.log ((m : ℝ) + 2) := by ring
    _ ≤ 2 * PCP.logInputSize n +
        ((C + 1) / (2 * (p k : ℝ))) * PCP.logInputSize n := by
      nlinarith [hAdd]
    _ ≤ (2 + (C + 1) / (p k : ℝ)) * PCP.logInputSize n := by
      have hinputNonneg : 0 ≤ PCP.logInputSize n := by exact le_trans hak.le hL
      have hpPos : 0 < (p k : ℝ) := by positivity
      have hFrac : (C + 1) / (2 * (p k : ℝ)) ≤ (C + 1) / (p k : ℝ) := by
        exact div_le_div_of_nonneg_left (by linarith) hpPos (by linarith)
      rw [add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hFrac hinputNonneg) _
    _ = (2 + (C + 1) / (p (logLogNat n) : ℝ)) *
        PCP.logInputSize n := by simp [k]

set_option maxHeartbeats 1000000 in
theorem corollary46_answer_endpoint
    (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ p k)
    (hpPoly : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ,
      (p k : ℝ) ≤ C * ((k : ℝ) + 2) ^ c)
    (ans mfun : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hmfun : ∀ n, mfun n =
      (2 ^ logLogNat n + p (logLogNat n) * (logLogNat n + 2) ^ 2 - 1) /
        (p (logLogNat n) * (logLogNat n + 2) ^ 2))
    (hans : ∀ n : ℕ, 2 ≤ n →
      (ans n : ℝ) ≤ (mfun n + 2 : ℝ) ^ A * (n : ℝ) ^ (A / (mfun n : ℝ))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (ans n : ℝ) ≤ (2 : ℝ) ^ (C * (Real.log (Real.log n) + 2) ^ c) := by
  obtain ⟨Cp, cp, hCp, hcp, hpbound⟩ := hpPoly
  let q : ℝ := cp + 3
  let B : ℝ := 4 * (A + 1) * (Cp + 1)
  let Ctarget : ℝ := B * (2 : ℝ) ^ q
  have hq : 0 < q := by
    simp only [q]
    linarith
  have hB : 0 < B := by
    simp only [B]
    positivity
  have hCtarget : 0 < Ctarget := by
    simp only [Ctarget]
    positivity
  refine ⟨Ctarget, q, hCtarget, hq, ?_⟩
  have hkOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  filter_upwards [hkOne, hnTwo] with n hkOneNat hn
  let k : ℕ := logLogNat n
  let a : ℕ := 2 ^ k
  let s : ℕ := p k * (k + 2) ^ 2
  let m : ℕ := (a + s - 1) / s
  let K : ℝ := (k : ℝ) + 2
  let mR : ℝ := m
  let nR : ℝ := n
  have hkOneR : (1 : ℕ) ≤ k := by simpa [k] using hkOneNat
  have hpkNat : 0 < p k := lt_of_lt_of_le Nat.zero_lt_one (hp k)
  have hpk : 0 < (p k : ℝ) := by exact_mod_cast hpkNat
  have hskNat : 0 < s := by
    simp only [s]
    exact Nat.mul_pos hpkNat (by positivity)
  have hsk : 0 < (s : ℝ) := by exact_mod_cast hskNat
  have hakNat : 0 < a := by simp only [a]; positivity
  have hak : 0 < (a : ℝ) := by exact_mod_cast hakNat
  have hmBounds := ceilQuotient_bounds a s hakNat hskNat
  have hmOne : 1 ≤ m := by simpa only [m] using hmBounds.1
  have haCeil : a ≤ m * s := by simpa only [m] using hmBounds.2.1
  have hmLeA : m ≤ a := by
    simp only [m]
    apply (Nat.div_le_iff_le_mul hskNat).2
    have hmul : a ≤ a * s := Nat.le_mul_of_pos_right a hskNat
    omega
  have haTwo : 2 ≤ a := by
    simp only [a]
    simpa using (Nat.pow_le_pow_right (by norm_num : 2 > 0) hkOneR)
  have hmRpos : 0 < mR := by
    simp only [mR]
    exact_mod_cast (show 0 < m by omega)
  have haR : 0 < (a : ℝ) := by exact_mod_cast hakNat
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hskNat
  have haCeilR : (a : ℝ) ≤ mR * (s : ℝ) := by
    simp only [mR, Nat.cast_mul]
    exact_mod_cast haCeil
  have hmLeAR : mR ≤ (a : ℝ) := by
    simp only [mR]
    exact_mod_cast hmLeA
  have hK : 0 < K := by
    simp only [K]
    positivity
  have hKone : (1 : ℝ) ≤ K := by
    simp only [K]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkOneR
    linarith
  have hpboundk : (p k : ℝ) ≤ Cp * K ^ cp := by
    simpa only [K] using hpbound k
  have hsCast : (s : ℝ) = (p k : ℝ) * K ^ 2 := by
    simp only [s, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have haEq : (a : ℝ) = (2 : ℝ) ^ k := by simp [a]
  have hmPlus : mR + 2 ≤ 2 * (a : ℝ) := by
    have haTwoR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haTwo
    linarith
  have hMBase : mR + 2 ≤ (2 : ℝ) ^ ((k : ℝ) + 2) := by
    have hpow : (2 : ℝ) ^ ((k : ℝ) + 2) = 4 * (a : ℝ) := by
      rw [show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_natCast]
      simp only [a, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hpow]
    linarith
  have hinput : PCP.logInputSize n = Real.log nR / Real.log 2 := by
    simp [PCP.logInputSize, nR, Nat.max_eq_left hn]
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (a : ℝ) ≤ PCP.logInputSize n := by
    simpa [a, k, Nat.cast_pow] using two_pow_logLogNat_le_logInputSize hn
  have hlognLower : (a : ℝ) * Real.log 2 ≤ Real.log nR := by
    rw [hinput] at hL
    exact (le_div_iff₀ hlogTwo).mp hL
  have hlogNatLt : Nat.log 2 n < 2 ^ (k + 1) := by
    simpa [k, logLogNat] using
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 n))
  have hlogNatSucc : Nat.log 2 n + 1 ≤ 2 ^ (k + 1) := by omega
  have hnPowNat0 : n < 2 ^ (Nat.log 2 n + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have hpowExp : 2 ^ (Nat.log 2 n + 1) ≤ 2 ^ (2 * a) := by
    apply Nat.pow_le_pow_right (by norm_num)
    simpa [a, pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      hlogNatSucc
  have hnPowNat : n ≤ 2 ^ (2 * a) := by
    exact (le_of_lt hnPowNat0).trans hpowExp
  have hnPowReal : (nR : ℝ) ≤ (2 : ℝ) ^ (2 * a) := by
    simp only [nR]
    exact_mod_cast hnPowNat
  have hnPowRpow : (nR : ℝ) ≤ (2 : ℝ) ^ (2 * (a : ℝ)) := by
    rw [show 2 * (a : ℝ) = ((2 * a : ℕ) : ℝ) by norm_num]
    exact hnPowReal.trans_eq (Real.rpow_natCast 2 (2 * a)).symm
  have haDiv : (a : ℝ) / mR ≤ (s : ℝ) := by
    apply (div_le_iff₀ hmRpos).2
    nlinarith [haCeilR]
  have hExpN : 2 * (a : ℝ) * (A / mR) ≤ 2 * A * (s : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left haDiv (by positivity : 0 ≤ 2 * A)
    calc
      2 * (a : ℝ) * (A / mR) = 2 * A * ((a : ℝ) / mR) := by ring
      _ ≤ 2 * A * (s : ℝ) := hmul
  have hsUpper : (s : ℝ) ≤ Cp * K ^ (cp + 2) := by
    calc
      (s : ℝ) = (p k : ℝ) * K ^ 2 := hsCast
      _ ≤ (Cp * K ^ cp) * K ^ 2 := by gcongr
      _ = Cp * K ^ (cp + 2) := by
        rw [Real.rpow_add hK]
        simp [mul_assoc]
  have hnFactor : (nR : ℝ) ^ (A / mR) ≤
      (2 : ℝ) ^ (2 * A * Cp * K ^ (cp + 2)) := by
    calc
      (nR : ℝ) ^ (A / mR) ≤
          ((2 : ℝ) ^ (2 * (a : ℝ))) ^ (A / mR) :=
        Real.rpow_le_rpow (by positivity) hnPowRpow (by positivity)
      _ = (2 : ℝ) ^ (2 * (a : ℝ) * (A / mR)) := by
        rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (2 * A * (s : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        exact hExpN
      _ ≤ (2 : ℝ) ^ (2 * A * Cp * K ^ (cp + 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hsUpper (by positivity : 0 ≤ 2 * A)
        nlinarith
  have hmFactor : (mR + 2) ^ A ≤ (2 : ℝ) ^ (A * K) := by
    calc
      (mR + 2) ^ A ≤ ((2 : ℝ) ^ K) ^ A :=
        Real.rpow_le_rpow (by positivity) hMBase hA.le
      _ = (2 : ℝ) ^ (K * A) := by
        rw [← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ (A * K) := by
        congr 1
        ring
  have hKcp2 : K ^ (cp + 2) ≤ K ^ q := by
    apply Real.rpow_le_rpow_of_exponent_le hKone
    simp only [q]
    linarith
  have hKq : K ≤ K ^ q := by
    have h := Real.rpow_le_rpow_of_exponent_le hKone (show (1 : ℝ) ≤ q by
      simp only [q]
      linarith)
    simpa only [Real.rpow_one] using h
  have hCoeff : A + 2 * A * Cp ≤ B := by
    simp only [B]
    nlinarith
  have hExponent : A * K + 2 * A * Cp * K ^ (cp + 2) ≤ B * K ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hKq hA.le
    have h2 := mul_le_mul_of_nonneg_left hKcp2 (by positivity : 0 ≤ 2 * A * Cp)
    have hsum : A * K + 2 * A * Cp * K ^ (cp + 2) ≤
        (A + 2 * A * Cp) * K ^ q := by
      calc
        A * K + 2 * A * Cp * K ^ (cp + 2) ≤
            A * K ^ q + 2 * A * Cp * K ^ q := add_le_add h1 h2
        _ = (A + 2 * A * Cp) * K ^ q := by ring
    exact hsum.trans (mul_le_mul_of_nonneg_right hCoeff
      (Real.rpow_nonneg hK.le _))
  have hAns := hans n hn
  have hAns' : (ans n : ℝ) ≤ (mR + 2) ^ A * (nR : ℝ) ^ (A / mR) := by
    simpa [hmfun n, k, a, s, m, mR, nR] using hAns
  have hAnsPow : (ans n : ℝ) ≤ (2 : ℝ) ^ (B * K ^ q) := by
    calc
      (ans n : ℝ) ≤ (mR + 2) ^ A * (nR : ℝ) ^ (A / mR) := hAns'
      _ ≤ (2 : ℝ) ^ (A * K) *
          (2 : ℝ) ^ (2 * A * Cp * K ^ (cp + 2)) :=
        mul_le_mul hmFactor hnFactor (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (A * K + 2 * A * Cp * K ^ (cp + 2)) := by
        exact (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (B * K ^ q) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hExponent
  have hloglog : (k : ℝ) * Real.log 2 + Real.log (Real.log 2) ≤
      Real.log (Real.log nR) := by
    have h := Real.log_le_log (mul_pos haR hlogTwo) hlognLower
    have hloga : Real.log (a : ℝ) = (k : ℝ) * Real.log 2 := by
      simp only [a, Nat.cast_pow]
      rw [Real.log_pow]
      norm_num
    rw [Real.log_mul haR.ne' hlogTwo.ne', hloga] at h
    exact h
  have hlogTwoOne : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢
    linarith
  have hhalfLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlogHalf : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) := by
    apply Real.log_le_log (by norm_num)
    exact hhalfLogTwo
  have hlogHalfEq : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogLogTwo : -(1 : ℝ) ≤ Real.log (Real.log 2) := by
    nlinarith [hlogHalf, hlogHalfEq, hlogTwoOne]
  have hT : K / 2 ≤ Real.log (Real.log nR) + 2 := by
    simp only [K]
    have hkR : (0 : ℝ) ≤ k := by positivity
    nlinarith [hloglog, hlogLogTwo, hhalfLogTwo]
  have hTnonneg : 0 ≤ Real.log (Real.log nR) + 2 := by
    have : (0 : ℝ) ≤ K := by positivity
    linarith
  have hKleT : K ≤ 2 * (Real.log (Real.log nR) + 2) := by
    linarith [hT]
  have hKpowT : K ^ q ≤
      (2 : ℝ) ^ q * (Real.log (Real.log nR) + 2) ^ q := by
    calc
      K ^ q ≤ (2 * (Real.log (Real.log nR) + 2)) ^ q :=
        Real.rpow_le_rpow (by positivity) hKleT (le_of_lt hq)
      _ = (2 : ℝ) ^ q * (Real.log (Real.log nR) + 2) ^ q := by
        rw [Real.mul_rpow (by norm_num) hTnonneg]
  have hExpTarget : B * K ^ q ≤
      Ctarget * (Real.log (Real.log nR) + 2) ^ q := by
    simp only [Ctarget]
    calc
      B * K ^ q ≤ B * ((2 : ℝ) ^ q * (Real.log (Real.log nR) + 2) ^ q) :=
        mul_le_mul_of_nonneg_left hKpowT hB.le
      _ = B * (2 : ℝ) ^ q * (Real.log (Real.log nR) + 2) ^ q := by ring
  calc
    (ans n : ℝ) ≤ (2 : ℝ) ^ (B * K ^ q) := hAnsPow
    _ ≤ (2 : ℝ) ^ (Ctarget * (Real.log (Real.log nR) + 2) ^ q) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hExpTarget
    _ = (2 : ℝ) ^ (Ctarget * (Real.log (Real.log n) + 2) ^ q) := by
      simp only [nR]

set_option maxHeartbeats 4000000 in
theorem corollary46_reduction_endpoint
    (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ p k)
    (hpPoly : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ,
      (p k : ℝ) ≤ C * ((k : ℝ) + 2) ^ c)
    (ell mfun : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hmfun : ∀ n, mfun n =
      (2 ^ logLogNat n + p (logLogNat n) * (logLogNat n + 2) ^ 2 - 1) /
        (p (logLogNat n) * (logLogNat n + 2) ^ 2))
    (hell : ∀ n : ℕ, 2 ≤ n →
      (ell n : ℝ) ≤ C * (mfun n + 2 : ℝ) ^ (C * (mfun n : ℝ)) *
        (n : ℝ) ^ (2 + C / (mfun n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^ (2 + 1 / (p (logLogNat n) : ℝ)) := by
  obtain ⟨Cp, cp, hCp, hcp, hpbound⟩ := hpPoly
  let D : ℝ := max C 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le (by norm_num) (le_max_right C 1)
  have hDone : 1 ≤ D := by
    exact le_max_right C 1
  have hDC : C ≤ D := by
    exact le_max_left C 1
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hDone
  have hdomM : ∀ᶠ k : ℕ in Filter.atTop,
      2 * D * Cp ^ 2 * ((k : ℝ) + 2) ^ (2 * cp + 2) ≤ (2 : ℝ) ^ k := by
    exact eventually_const_mul_rpow_le_two_pow
      (2 * D * Cp ^ 2) (2 * cp + 2) (by positivity) (by positivity)
  have hdomS : ∀ᶠ k : ℕ in Filter.atTop,
      2 * Cp * ((k : ℝ) + 2) ^ (cp + 2) ≤ (2 : ℝ) ^ k :=
    eventually_const_mul_rpow_le_two_pow
      (2 * Cp) (cp + 2) (by positivity) (by positivity)
  have hdomConst : ∀ᶠ k : ℕ in Filter.atTop,
      8 * Cp * (Real.log D + 1) * ((k : ℝ) + 2) ^ cp ≤ (2 : ℝ) ^ k :=
    eventually_const_mul_rpow_le_two_pow
      (8 * Cp * (Real.log D + 1)) cp (by positivity) hcp
  have hdomMN := tendsto_logLogNat_atTop.eventually hdomM
  have hdomSN := tendsto_logLogNat_atTop.eventually hdomS
  have hdomConstN := tendsto_logLogNat_atTop.eventually hdomConst
  have hkLarge : ∀ᶠ n : ℕ in Filter.atTop,
      Nat.ceil (16 * D) ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually
      (Filter.eventually_ge_atTop (Nat.ceil (16 * D)))
  have hkOne : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ logLogNat n :=
    tendsto_logLogNat_atTop.eventually
      (Filter.eventually_ge_atTop 1)
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n :=
    Filter.eventually_ge_atTop 2
  filter_upwards [hdomMN, hdomSN, hdomConstN, hkLarge, hkOne, hnTwo]
    with n hdomMN hdomSN hdomConstN hkLargeNat hkOneNat hn
  let k : ℕ := logLogNat n
  let a : ℕ := 2 ^ k
  let s : ℕ := p k * (k + 2) ^ 2
  let m : ℕ := (a + s - 1) / s
  let K : ℝ := (k : ℝ) + 2
  let mR : ℝ := m
  let nR : ℝ := n
  have hkLargeR : 16 * D ≤ (k : ℝ) := by
    have h := (Nat.ceil_le).1 hkLargeNat
    simpa [k] using h
  have hkOneR : (1 : ℕ) ≤ k := by simpa [k] using hkOneNat
  have hpkNat : 0 < p k := lt_of_lt_of_le Nat.zero_lt_one (hp k)
  have hpk : 0 < (p k : ℝ) := by exact_mod_cast hpkNat
  have hskNat : 0 < s := by
    simp only [s]
    exact Nat.mul_pos hpkNat (by positivity)
  have hsk : 0 < (s : ℝ) := by exact_mod_cast hskNat
  have hakNat : 0 < a := by simp only [a]; positivity
  have hak : 0 < (a : ℝ) := by exact_mod_cast hakNat
  have hmBounds := ceilQuotient_bounds a s hakNat hskNat
  have hmOne : 1 ≤ m := by simpa only [m] using hmBounds.1
  have haCeil : a ≤ m * s := by simpa only [m] using hmBounds.2.1
  have hmLeA : m ≤ a := by
    simp only [m]
    apply (Nat.div_le_iff_le_mul hskNat).2
    have hmul : a ≤ a * s := Nat.le_mul_of_pos_right a hskNat
    omega
  have haTwo : 2 ≤ a := by
    simp only [a]
    simpa using (Nat.pow_le_pow_right (by norm_num : 2 > 0) hkOneR)
  have hmRpos : 0 < mR := by
    simp only [mR]
    exact_mod_cast (show 0 < m by omega)
  have haR : 0 < (a : ℝ) := by exact_mod_cast hakNat
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hskNat
  have haCeilR : (a : ℝ) ≤ mR * (s : ℝ) := by
    simp only [mR, Nat.cast_mul]
    exact_mod_cast haCeil
  have hmLeAR : mR ≤ (a : ℝ) := by
    simp only [mR]
    exact_mod_cast hmLeA
  have hK : 0 < K := by
    simp only [K]
    positivity
  have hKone : (1 : ℝ) ≤ K := by
    simp only [K]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkOneR
    linarith
  have hKlarge : 16 * D ≤ K := by
    simp only [K]
    linarith [hkLargeR]
  have hpboundk : (p k : ℝ) ≤ Cp * K ^ cp := by
    simpa only [K] using hpbound k
  have hsCast : (s : ℝ) = (p k : ℝ) * K ^ 2 := by
    simp only [s, K, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have haEq : (a : ℝ) = (2 : ℝ) ^ k := by simp [a]
  have hdomMN' : 2 * D * Cp ^ 2 * K ^ (2 * cp + 2) ≤ (2 : ℝ) ^ k := by
    simpa only [k, K] using hdomMN
  have hdomSN' : 2 * Cp * K ^ (cp + 2) ≤ (2 : ℝ) ^ k := by
    simpa only [k, K] using hdomSN
  have hdomConstN' : 8 * Cp * (Real.log D + 1) * K ^ cp ≤ (2 : ℝ) ^ k := by
    simpa only [k, K] using hdomConstN
  have hpow : (K ^ cp) ^ (2 : ℕ) = K ^ (2 * cp) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    ring_nf
  have hpolySq : 2 * D * (p k : ℝ) ^ 2 * K ^ 2 ≤ (2 : ℝ) ^ k := by
    calc
      2 * D * (p k : ℝ) ^ 2 * K ^ 2 ≤
          2 * D * (Cp * K ^ cp) ^ 2 * K ^ 2 := by gcongr
      _ = 2 * D * Cp ^ 2 * K ^ (2 * cp + 2) := by
        calc
          2 * D * (Cp * K ^ cp) ^ 2 * K ^ 2 =
              2 * D * Cp ^ 2 * (K ^ cp) ^ 2 * K ^ 2 := by ring
          _ = 2 * D * Cp ^ 2 * K ^ (2 * cp) * K ^ 2 := by rw [hpow]
          _ = 2 * D * Cp ^ 2 * K ^ (2 * cp + 2) := by
            have hadd : K ^ (2 * cp) * K ^ 2 = K ^ (2 * cp + 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hK]
              norm_num
            rw [show 2 * D * Cp ^ 2 * K ^ (2 * cp) * K ^ 2 =
              2 * D * Cp ^ 2 * (K ^ (2 * cp) * K ^ 2) by ring, hadd]
      _ ≤ (2 : ℝ) ^ k := hdomMN'
  have haCeilR' : (a : ℝ) ≤ (m : ℝ) * ((p k : ℝ) * K ^ 2) := by
    rw [← hsCast]
    exact haCeilR
  have hprod :
      (2 * D * (p k : ℝ)) * ((p k : ℝ) * K ^ 2) ≤
        (m : ℝ) * ((p k : ℝ) * K ^ 2) := by
    calc
      (2 * D * (p k : ℝ)) * ((p k : ℝ) * K ^ 2) =
          2 * D * (p k : ℝ) ^ 2 * K ^ 2 := by ring
      _ ≤ (a : ℝ) := by rw [haEq]; exact hpolySq
      _ ≤ (m : ℝ) * ((p k : ℝ) * K ^ 2) := haCeilR'
  have hmLower : 2 * D * (p k : ℝ) ≤ (m : ℝ) :=
    le_of_mul_le_mul_right hprod (by positivity)
  have hInv : 1 / (m : ℝ) ≤ 1 / (2 * D * (p k : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hmLower
  have hmPlus : mR + 2 ≤ 2 * (a : ℝ) := by
    have haTwoR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast haTwo
    linarith [hmLeAR]
  have hMBase : mR + 2 ≤ (2 : ℝ) ^ K := by
    have hpowBase : (2 : ℝ) ^ K = 4 * (a : ℝ) := by
      dsimp [K]
      rw [show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_natCast]
      simp only [a, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hpowBase]
    linarith [hmPlus]
  have hlogM : Real.log (mR + 2) ≤ K := by
    have hlogLe := Real.log_le_log (by positivity : (0 : ℝ) < mR + 2) hmPlus
    rw [Real.log_mul (by norm_num) (by positivity)] at hlogLe
    have hloga : Real.log (a : ℝ) = (k : ℝ) * Real.log 2 := by
      simp only [a, Nat.cast_pow]
      rw [Real.log_pow]
      norm_num
    rw [hloga] at hlogLe
    have hlogTwo : Real.log 2 ≤ (1 : ℝ) := by
      have h := Real.log_two_lt_d9
      norm_num at h ⊢
      linarith
    simp only [K]
    nlinarith
  have hinput : PCP.logInputSize n = Real.log nR / Real.log 2 := by
    simp [PCP.logInputSize, nR, Nat.max_eq_left hn]
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (a : ℝ) ≤ PCP.logInputSize n := by
    simpa [a, k, Nat.cast_pow] using two_pow_logLogNat_le_logInputSize hn
  have hlognLower : (a : ℝ) * Real.log 2 ≤ Real.log nR := by
    rw [hinput] at hL
    exact (le_div_iff₀ hlogTwo).mp hL
  have hhalfLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlognHalf : (a : ℝ) / 2 ≤ Real.log nR := by
    nlinarith [hlognLower]
  have hsUpper : (s : ℝ) ≤ (a : ℝ) / 2 := by
    have hsBound : (s : ℝ) ≤ Cp * K ^ (cp + 2) := by
      calc
        (s : ℝ) = (p k : ℝ) * K ^ 2 := hsCast
        _ ≤ (Cp * K ^ cp) * K ^ 2 := by gcongr
        _ = Cp * K ^ (cp + 2) := by
          rw [Real.rpow_add hK]
          simp [mul_assoc]
    nlinarith [hdomSN', haEq]
  have hqmulNat : m * s ≤ a + s - 1 := by
    simpa only [m] using Nat.div_mul_le_self (a + s - 1) s
  have hqmulR : (m : ℝ) * (s : ℝ) ≤ (a : ℝ) + (s : ℝ) - 1 := by
    have hsumOne : 1 ≤ a + s := by omega
    calc
      (m : ℝ) * (s : ℝ) = ((m * s : ℕ) : ℝ) := by norm_num [Nat.cast_mul]
      _ ≤ ((a + s - 1 : ℕ) : ℝ) := by exact_mod_cast hqmulNat
      _ = (a : ℝ) + (s : ℝ) - 1 := by
        rw [Nat.cast_sub hsumOne]
        norm_num
  have hmMul : (m : ℝ) * (s : ℝ) ≤ 2 * (a : ℝ) := by
    nlinarith [hqmulR, hsUpper]
  have hpmK : (p k : ℝ) * (m : ℝ) * K ^ 2 ≤ 2 * (a : ℝ) := by
    calc
      (p k : ℝ) * (m : ℝ) * K ^ 2 = (m : ℝ) * (s : ℝ) := by
        rw [hsCast]
        ring
      _ ≤ 2 * (a : ℝ) := hmMul
  have hlogM0 : 0 ≤ Real.log (mR + 2) := by
    apply Real.log_nonneg
    have hmRone : (1 : ℝ) ≤ mR := by
      simp only [mR]
      exact_mod_cast hmOne
    linarith
  have h4DK : 4 * D * K ≤ K ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hKlarge (le_of_lt hK)
    nlinarith [hmul]
  have hmainToA : 4 * D * (p k : ℝ) * (m : ℝ) * Real.log (mR + 2) ≤
      (a : ℝ) / 2 := by
    have h1 : 4 * D * (p k : ℝ) * (m : ℝ) * Real.log (mR + 2) ≤
        4 * D * (p k : ℝ) * (m : ℝ) * K := by
      exact mul_le_mul_of_nonneg_left hlogM (by positivity)
    have h2 : 4 * D * (p k : ℝ) * (m : ℝ) * K ≤
        (p k : ℝ) * (m : ℝ) * K ^ 2 / 4 := by
      have h := mul_le_mul_of_nonneg_left h4DK
        (by positivity : 0 ≤ (p k : ℝ) * (m : ℝ))
      calc
        4 * D * (p k : ℝ) * (m : ℝ) * K =
            (p k : ℝ) * (m : ℝ) * (4 * D * K) := by ring
        _ ≤ (p k : ℝ) * (m : ℝ) * (K ^ 2 / 4) := h
        _ = (p k : ℝ) * (m : ℝ) * K ^ 2 / 4 := by ring
    have h3 : (p k : ℝ) * (m : ℝ) * K ^ 2 / 4 ≤ (a : ℝ) / 2 := by
      nlinarith [hpmK]
    exact (h1.trans h2).trans h3
  have hmainLog : 4 * D * (p k : ℝ) * (m : ℝ) * Real.log (mR + 2) ≤
      Real.log nR := hmainToA.trans hlognHalf
  have hconstToA : 4 * (p k : ℝ) * Real.log D ≤ (a : ℝ) / 2 := by
    have h1 : 4 * (p k : ℝ) * Real.log D ≤
        4 * Cp * K ^ cp * Real.log D := by
      calc
        4 * (p k : ℝ) * Real.log D =
            (4 * Real.log D) * (p k : ℝ) := by ring
        _ ≤ (4 * Real.log D) * (Cp * K ^ cp) :=
          mul_le_mul_of_nonneg_left hpboundk (by positivity)
        _ = 4 * Cp * K ^ cp * Real.log D := by ring
    have h2 : 4 * Cp * K ^ cp * Real.log D ≤
        4 * Cp * K ^ cp * (Real.log D + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)
    have h3 : 4 * Cp * K ^ cp * (Real.log D + 1) ≤ (a : ℝ) / 2 := by
      nlinarith [hdomConstN', haEq]
    exact (h1.trans h2).trans h3
  have hconstLog : 4 * (p k : ℝ) * Real.log D ≤ Real.log nR :=
    hconstToA.trans hlognHalf
  have hnRpos : 0 < nR := by
    simp only [nR]
    exact_mod_cast (show 0 < n by omega)
  have hDpow : D ≤ nR ^ (1 / (4 * (p k : ℝ))) := by
    have hexp : Real.log D ≤ Real.log nR / (4 * (p k : ℝ)) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (p k : ℝ))).2
      nlinarith [hconstLog]
    calc
      D = Real.exp (Real.log D) := (Real.exp_log hD).symm
      _ ≤ Real.exp (Real.log nR / (4 * (p k : ℝ))) := Real.exp_le_exp.mpr hexp
      _ = nR ^ (1 / (4 * (p k : ℝ))) := by
        rw [Real.rpow_def_of_pos hnRpos]
        congr 1
        ring
  have hMexp : Real.log (mR + 2) * (D * mR) ≤
      Real.log nR / (4 * (p k : ℝ)) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (p k : ℝ))).2
    nlinarith [hmainLog]
  have hMpow : (mR + 2) ^ (D * mR) ≤
      nR ^ (1 / (4 * (p k : ℝ))) := by
    calc
      (mR + 2) ^ (D * mR) =
          Real.exp (Real.log (mR + 2) * (D * mR)) := by
            rw [Real.rpow_def_of_pos (by positivity)]
      _ ≤ Real.exp (Real.log nR / (4 * (p k : ℝ))) := Real.exp_le_exp.mpr hMexp
      _ = nR ^ (1 / (4 * (p k : ℝ))) := by
        rw [Real.rpow_def_of_pos hnRpos]
        congr 1
        ring
  have hfactor : D * (mR + 2) ^ (D * mR) ≤
      nR ^ (1 / (2 * (p k : ℝ))) := by
    calc
      D * (mR + 2) ^ (D * mR) ≤
          nR ^ (1 / (4 * (p k : ℝ))) *
            nR ^ (1 / (4 * (p k : ℝ))) :=
        mul_le_mul hDpow hMpow (by positivity) (by positivity)
      _ = nR ^ (1 / (2 * (p k : ℝ))) := by
        rw [← Real.rpow_add hnRpos]
        congr 1
        ring
  have hDdiv : D / mR ≤ 1 / (2 * (p k : ℝ)) := by
    apply (div_le_iff₀ hmRpos).2
    rw [div_eq_mul_inv]
    have hmLowerR : 2 * D * (p k : ℝ) ≤ mR := by
      simpa [mR] using hmLower
    calc
      D = (2 * D * (p k : ℝ)) * (2 * (p k : ℝ))⁻¹ := by
        field_simp
      _ ≤ mR * (2 * (p k : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hmLowerR (by positivity)
      _ = (2 * (p k : ℝ))⁻¹ * mR := by ring
      _ = 1 / (2 * (p k : ℝ)) * mR := by rw [one_div]
  have hCdiv : C / mR ≤ 1 / (2 * (p k : ℝ)) := by
    exact (div_le_div_of_nonneg_right hDC hmRpos.le).trans hDdiv
  have hNpow : nR ^ (2 + C / mR) ≤
      nR ^ (2 + 1 / (2 * (p k : ℝ))) := by
    have hnRone : (1 : ℝ) ≤ nR := by
      simp only [nR]
      exact_mod_cast (show 1 ≤ n by omega)
    apply Real.rpow_le_rpow_of_exponent_le hnRone
    linarith [hCdiv]
  have hMpowCD : (mR + 2) ^ (C * mR) ≤
      (mR + 2) ^ (D * mR) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [hmOne])
    exact mul_le_mul_of_nonneg_right hDC hmRpos.le
  have hPref : C * (mR + 2) ^ (C * mR) ≤
      D * (mR + 2) ^ (D * mR) := by
    exact mul_le_mul hDC hMpowCD (Real.rpow_nonneg (by positivity) _)
      hD.le
  have hEll : (ell n : ℝ) ≤ C * (mR + 2) ^ (C * mR) *
      nR ^ (2 + C / mR) := by
    simpa [hmfun n, k, a, s, m, mR, nR] using hell n hn
  calc
    (ell n : ℝ) ≤ C * (mR + 2) ^ (C * mR) *
        nR ^ (2 + C / mR) := hEll
    _ ≤ (D * (mR + 2) ^ (D * mR)) *
        nR ^ (2 + 1 / (2 * (p k : ℝ))) := by
      exact mul_le_mul hPref hNpow (by positivity) (by positivity)
    _ ≤ nR ^ (1 / (2 * (p k : ℝ))) *
        nR ^ (2 + 1 / (2 * (p k : ℝ))) := by
      exact mul_le_mul hfactor le_rfl (by positivity) (by positivity)
    _ = nR ^ (2 + 1 / (p k : ℝ)) := by
      rw [← Real.rpow_add hnRpos]
      congr 1
      ring
    _ = (n : ℝ) ^ (2 + 1 / (p (logLogNat n) : ℝ)) := by
      simp [k, nR]


/-- **Corollary 4.6, corrected**, the case `m(n) = poly(log log n)`:

> For every `μ > 0` and every polynomial `p`, there exists a promise problem
> `Π ∈ MIP_{1,μ}[3, (1 + 1/p(log log n))·log n, 2^{poly(log log n)}]` such that SAT reduces
> probabilistically to `Π` under `n^{1+1/p(log log n)}`-length preserving reductions.

As for Lemma 4.5, the quadratic question set of Corollary A.4 (`ERRATA.md` E47) changes both
leading `1`s to `2`: the theorem below
proves randomness `(2 + O(1/p(log log n)))·log n` and reduction length
`n^{2+1/p(log log n)}`, together with a circuit-size bound `1000·ans(n)^6` on the verifier's
decision predicate.

Same "not captured" caveat as Lemma 4.5: `RandomizedReduction` carries no computability content.

The proof applies Lemma 4.5 with `m ≃ 2^logLogNat / (p(logLogNat) · (logLogNat + 2)²)`; the three
eventual estimates this needs are the lemmas above. -/


theorem corollary46 (μ : ℝ) (hμ : 0 < μ) (p : ℕ → ℕ) (hp : ∀ k, 1 ≤ p k)
    (hpPoly : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ k : ℕ,
      (p k : ℝ) ≤ C * ((k : ℝ) + 2) ^ c) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ans ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (rand n : ℝ)
        ≤ (2 + C / (p (logLogNat n) : ℝ)) * PCP.logInputSize n) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, (ans n : ℝ)
        ≤ (2 : ℝ) ^ (C * (Real.log (Real.log n) + 2) ^ c)) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (ell n : ℝ) ≤ (n : ℝ) ^ (2 + 1 / (p (logLogNat n) : ℝ))) ∧
      (∃ M : MIP 3 1 μ rand ans Instance Valid Invalid,
        ∃ hansPos : ∀ n, 0 < ans n,
          ∀ n (z : Instance n) (k : Fin (2 ^ rand n)),
            Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
              (Cslib.Circuits.single fun bits => decide ((M.verifier n).decide z k
                (fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (ans n)
                  ((PCP.HarshaSudan.answerFlatten 3 (ans n)).symm bits i)))) ≤
              (1000 * (ans n) ^ 6 : ℕ)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  let scale : ℕ → ℕ := fun n => p (logLogNat n) * (logLogNat n + 2) ^ 2
  let m : ℕ → ℕ := fun n =>
    (2 ^ logLogNat n + scale n - 1) / scale n
  have hm : ∀ n, 1 ≤ m n := by
    intro n
    have hscale : 0 < scale n := by
      simp only [scale]
      exact mul_pos (hp _) (by positivity)
    have hnum : 0 < 2 ^ logLogNat n := by positivity
    have hle : scale n ≤ 2 ^ logLogNat n + scale n - 1 := by omega
    have hpos : 0 < (2 ^ logLogNat n + scale n - 1) / scale n :=
      Nat.div_pos hle hscale
    simp only [m]
    omega
  obtain ⟨Instance, Valid, Invalid, instanceLength, rand, ans, ell,
      hell, hrand, hans, hMIP, hReduction⟩ := lemma45 μ hμ m hm
  refine ⟨Instance, Valid, Invalid, instanceLength, rand, ans, ell, ?_, ?_, ?_, hMIP,
    hReduction⟩
  · obtain ⟨C, hC, hrand⟩ := hrand
    exact corollary46_randomness_endpoint p hp hpPoly rand m C hC
      (by intro n; simp [m, scale]) hrand
  · obtain ⟨C, hC, hans⟩ := hans
    exact corollary46_answer_endpoint p hp hpPoly ans m C hC
      (by intro n; simp [m, scale]) hans
  · obtain ⟨C, hC, hell⟩ := hell
    exact corollary46_reduction_endpoint p hp hpPoly ell m C hC
      (by intro n; simp [m, scale]) hell

/-- The integer parameter used for Corollary 4.7. -/
def corollary47Parameter (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (PCP.BSVW03.sqrtLog n))

theorem corollary47_logInputSize_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => PCP.logInputSize n) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := hlog.atTop_div_const htwo
  have heq : (fun n : ℕ => PCP.logInputSize n) =ᶠ[Filter.atTop]
      (fun n : ℕ => Real.log (n : ℝ) / Real.log 2) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    simp [PCP.logInputSize, Real.logb, Nat.max_eq_left hn]
  exact Filter.Tendsto.congr' heq.symm hdiv

theorem corollary47_parameter_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ (corollary47Parameter n : ℝ) ∧
      PCP.BSVW03.sqrtLog n ≤ (corollary47Parameter n : ℝ) ∧
      (corollary47Parameter n : ℝ) ≤ 2 * PCP.BSVW03.sqrtLog n ∧
      (corollary47Parameter n : ℝ) + 2 ≤ (Real.log (n : ℝ)) ^ 2 ∧
      1 ≤ Real.log (Real.log (n : ℝ)) := by
  have hL := corollary47_logInputSize_tendsto_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hL
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLlarge : ∀ᶠ n : ℕ in Filter.atTop,
      16 ≤ PCP.logInputSize n := hL.eventually_ge_atTop 16
  have hsOne : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ PCP.BSVW03.sqrtLog n := hs.eventually_ge_atTop 1
  have hloglogOne : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hlog.eventually (Filter.eventually_ge_atTop (Real.exp 1))] with n hn
    have hpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hn
    rw [Real.le_log_iff_exp_le hpos]
    simpa [Real.log_exp] using hn
  have hlogLarge : ∀ᶠ n : ℕ in Filter.atTop,
      8 ≤ Real.log (n : ℝ) := by
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hLlarge, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hnTwo
    have hdef : PCP.logInputSize n = Real.log (n : ℝ) / Real.log 2 := by
      simp [PCP.logInputSize, Real.logb, Nat.max_eq_left hnTwo]
    rw [hdef] at hn
    have hlogtwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      norm_num at h ⊢
      linarith
    have hmul := (le_div_iff₀ htwo).mp hn
    nlinarith
  filter_upwards [hLlarge, hsOne, hlogLarge, hloglogOne,
    Filter.eventually_ge_atTop (2 : ℕ)] with n hL8 hs1 hlog8 hll1 hnTwo
  let s : ℝ := PCP.BSVW03.sqrtLog n
  let m : ℕ := corollary47Parameter n
  have hLnonneg : 0 ≤ PCP.logInputSize n := by linarith
  have hsSq : s ^ 2 = PCP.logInputSize n := by
    simp [s, PCP.BSVW03.sqrtLog, Real.sq_sqrt hLnonneg]
  have hs1' : 1 ≤ s := by simpa [s] using hs1
  have hceilPos : 1 ≤ Nat.ceil s := by
    have hpos : 0 < Nat.ceil s := Nat.ceil_pos.mpr (lt_of_lt_of_le (by norm_num) hs1')
    omega
  have hmEq : m = Nat.ceil s := by
    simp only [m, corollary47Parameter]
    exact max_eq_right hceilPos
  have hceilLower : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil s
  have hceilUpper : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one (le_trans (by norm_num) hs1')
  have hmLower : s ≤ (m : ℝ) := by simpa [hmEq] using hceilLower
  have hmUpper : (m : ℝ) ≤ 2 * s := by
    rw [hmEq]
    linarith
  have hsL : s ≤ PCP.logInputSize n := by
    rw [show s = Real.sqrt (PCP.logInputSize n) by rfl]
    apply (Real.sqrt_le_left hLnonneg).2
    nlinarith
  have hmL : (m : ℝ) ≤ 2 * PCP.logInputSize n :=
    hmUpper.trans (mul_le_mul_of_nonneg_left hsL (by norm_num))
  have hlogEq : Real.log (n : ℝ) = Real.log 2 * PCP.logInputSize n := by
    simp [PCP.logInputSize, Real.logb, Nat.max_eq_left hnTwo]
    field_simp
  have hlogSq : (Real.log (n : ℝ)) ^ 2 =
      (Real.log 2) ^ 2 * (PCP.logInputSize n) ^ 2 := by
    rw [hlogEq]
    ring
  have hlogtwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlogSqLower : (PCP.logInputSize n) ^ 2 / 4 ≤
      (Real.log (n : ℝ)) ^ 2 := by
    rw [hlogSq]
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.log 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.log 2 - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_right hsq
      (sq_nonneg (PCP.logInputSize n))
    nlinarith
  constructor
  · simpa [m] using (show (1 : ℝ) ≤ (corollary47Parameter n : ℝ) by
      have : 1 ≤ corollary47Parameter n := le_max_left _ _
      exact_mod_cast this)
  constructor
  · simpa [s, m] using hmLower
  constructor
  · simpa [s, m] using hmUpper
  constructor
  · nlinarith [hmL, hlogSqLower]
  · exact hll1

set_option maxHeartbeats 1000000 in
theorem corollary47_randomness_endpoint
    (rand : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hrand : ∀ n : ℕ, 2 ≤ n →
      (rand n : ℝ) ≤ (2 + C / (corollary47Parameter n : ℝ)) * PCP.logInputSize n +
        C * (corollary47Parameter n : ℝ) * Real.log ((corollary47Parameter n : ℝ) + 2)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (rand n : ℝ) ≤
        (2 + C' * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) *
          PCP.logInputSize n := by
  let D : ℝ := max (4 * C) 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hD4 : 4 * C ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨2 * D, by positivity, ?_⟩
  have hbounds := corollary47_parameter_bounds
  have hL := corollary47_logInputSize_tendsto_atTop
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  filter_upwards [hbounds, hnTwo] with n ⟨hmOne, hsLower, hmUpper, hmLogSq, hllOne⟩ hn
  let s : ℝ := PCP.BSVW03.sqrtLog n
  let L : ℝ := PCP.logInputSize n
  let ll : ℝ := Real.log (Real.log (n : ℝ))
  have hlogPos : 0 < Real.log (n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (Real.log_pos (by norm_num))
      (Real.log_le_log (by positivity) hnR)
  have hLpos : 0 < L := by
    dsimp [L]
    simp [PCP.logInputSize, Nat.max_eq_left hn]
    positivity
  have hsPos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hLpos
  have hLsq : s ^ 2 = L := by
    simp [s, L, PCP.BSVW03.sqrtLog]
    exact Real.sq_sqrt (by positivity)
  have hlogM : Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 2 * ll := by
    have hposM : 0 < (corollary47Parameter n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_log hposM hmLogSq
    rw [Real.log_pow] at hlog
    simpa [ll] using hlog
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogtwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hInv : 1 / (corollary47Parameter n : ℝ) ≤ 1 / s := by
    exact one_div_le_one_div_of_le hsPos hsLower
  have hLnonneg : 0 ≤ L := by positivity
  have hterm1 : (C / (corollary47Parameter n : ℝ)) * L ≤ D * s := by
    have h := mul_le_mul_of_nonneg_right hInv hLnonneg
    calc
      (C / (corollary47Parameter n : ℝ)) * L =
          C * ((1 / (corollary47Parameter n : ℝ)) * L) := by ring
      _ ≤ C * ((1 / s) * L) := mul_le_mul_of_nonneg_left h hC.le
      _ = C * s := by rw [← hLsq]; field_simp
      _ ≤ D * s := by
        have hCD : C ≤ D := by linarith [hD4, hC]
        exact mul_le_mul_of_nonneg_right hCD hsPos.le
  have hterm2 : C * (corollary47Parameter n : ℝ) *
      Real.log ((corollary47Parameter n : ℝ) + 2) ≤ D * s * ll := by
    have hmUpper' : (corollary47Parameter n : ℝ) ≤ 2 * s := by simpa [s] using hmUpper
    have hlogMnonneg : 0 ≤ Real.log ((corollary47Parameter n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [hmOne])
    calc
      C * (corollary47Parameter n : ℝ) *
          Real.log ((corollary47Parameter n : ℝ) + 2) ≤
          (C * (2 * s)) * Real.log ((corollary47Parameter n : ℝ) + 2) := by
            have hCm : C * (corollary47Parameter n : ℝ) ≤ C * (2 * s) := by
              calc
                C * (corollary47Parameter n : ℝ) =
                    (corollary47Parameter n : ℝ) * C := by ring
                _ ≤ (2 * s) * C := mul_le_mul_of_nonneg_right hmUpper' hC.le
                _ = C * (2 * s) := by ring
            exact mul_le_mul_of_nonneg_right hCm hlogMnonneg
      _ ≤ (C * (2 * s)) * (2 * ll) := by
            exact mul_le_mul_of_nonneg_left hlogM (by positivity)
      _ = 4 * C * s * ll := by ring
      _ ≤ D * s * ll := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD4 (by positivity))
          (by positivity)
  have hsum : (C / (corollary47Parameter n : ℝ)) * L +
      C * (corollary47Parameter n : ℝ) *
        Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 2 * D * ll * s := by
    calc
      _ ≤ D * s + D * s * ll := add_le_add hterm1 hterm2
      _ ≤ D * s * ll + D * s * ll := by
        have hDs : s ≤ D * s := by
          simpa using (mul_le_mul_of_nonneg_right hD1 hsPos.le)
        have hDssl : D * s ≤ D * s * ll := by
          simpa [ll] using (mul_le_mul_of_nonneg_left hllOne
            (mul_nonneg hD.le hsPos.le))
        exact add_le_add hDssl le_rfl
      _ = 2 * D * ll * s := by ring
  have htarget : 2 * D * ll * s = (2 * D * ll / s) * L := by
    rw [show L = s ^ 2 by symm; exact hLsq]
    field_simp
  calc
    (rand n : ℝ) ≤ (2 + C / (corollary47Parameter n : ℝ)) * L +
        C * (corollary47Parameter n : ℝ) *
          Real.log ((corollary47Parameter n : ℝ) + 2) := by
      simpa [L] using hrand n hn
    _ = 2 * L + ((C / (corollary47Parameter n : ℝ)) * L +
        C * (corollary47Parameter n : ℝ) *
          Real.log ((corollary47Parameter n : ℝ) + 2)) := by ring
    _ ≤ 2 * L + 2 * D * ll * s := by nlinarith [hsum]
    _ = (2 + (2 * D) * ll / s) * L := by
      rw [show L = s ^ 2 by symm; exact hLsq]
      field_simp
    _ = (2 + (2 * D) * Real.log (Real.log (n : ℝ)) /
        PCP.BSVW03.sqrtLog n) * PCP.logInputSize n := by rfl

set_option maxHeartbeats 1000000 in
theorem corollary47_answer_endpoint
    (ans : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hans : ∀ n : ℕ, 2 ≤ n →
      (ans n : ℝ) ≤ ((corollary47Parameter n : ℝ) + 2) ^ A *
        (n : ℝ) ^ (A / (corollary47Parameter n : ℝ))) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (ans n : ℝ) ≤ (2 : ℝ) ^ (A' * PCP.BSVW03.sqrtLog n *
        Real.log (Real.log (n : ℝ))) := by
  let D : ℝ := max A 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hDA : A ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨12 * D, by positivity, ?_⟩
  have hbounds := corollary47_parameter_bounds
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  filter_upwards [hbounds, hnTwo] with n ⟨hmOne, hsLower, hmUpper, hmLogSq, hllOne⟩ hn
  let s : ℝ := PCP.BSVW03.sqrtLog n
  let L : ℝ := PCP.logInputSize n
  let ll : ℝ := Real.log (Real.log (n : ℝ))
  have hlogPos : 0 < Real.log (n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (Real.log_pos (by norm_num))
      (Real.log_le_log (by positivity) hnR)
  have hLpos : 0 < L := by
    dsimp [L]
    simp [PCP.logInputSize, Nat.max_eq_left hn]
    positivity
  have hsPos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hLpos
  have hLsq : s ^ 2 = L := by
    simp [s, L, PCP.BSVW03.sqrtLog]
    exact Real.sq_sqrt (by positivity)
  have hlogM : Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 2 * ll := by
    have hposM : 0 < (corollary47Parameter n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_log hposM hmLogSq
    rw [Real.log_pow] at hlog
    simpa [ll] using hlog
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogtwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hFactor : ((corollary47Parameter n : ℝ) + 2) ^ A ≤
      (2 : ℝ) ^ (8 * D * s * ll) := by
    have hlogMnonneg : 0 ≤ Real.log ((corollary47Parameter n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [hmOne])
    have hlogFactor : A * Real.log ((corollary47Parameter n : ℝ) + 2) ≤
        Real.log 2 * (8 * D * s * ll) := by
      have h1 : A * Real.log ((corollary47Parameter n : ℝ) + 2) ≤
          2 * D * ll := by
        calc
          A * Real.log ((corollary47Parameter n : ℝ) + 2) ≤
              D * (2 * ll) := by
                exact mul_le_mul hDA hlogM (by positivity) hD.le
          _ = 2 * D * ll := by ring
      have hsHalf : (1 / 2 : ℝ) ≤ s := by linarith [hmOne, hmUpper]
      have hsNonneg : 0 ≤ s := by linarith
      have hllNonneg : 0 ≤ ll := by linarith [hllOne]
      have h2 : 2 * D * ll ≤ Real.log 2 * (8 * D * s * ll) := by
        have hsScale : 1 ≤ 2 * s := by linarith
        have hscaled : D * ll ≤ 2 * D * s * ll := by
          calc
            D * ll = (D * ll) * 1 := by ring
            _ ≤ (D * ll) * (2 * s) := by
              exact mul_le_mul_of_nonneg_left hsScale
                (mul_nonneg hD.le hllNonneg)
            _ = 2 * D * s * ll := by ring
        have h2a : 2 * D * ll ≤ 4 * D * s * ll := by
          nlinarith [hscaled]
        have h := mul_le_mul_of_nonneg_right hlogtwoLower
          (mul_nonneg (mul_nonneg hD.le hsNonneg) hllNonneg)
        have h2b : 4 * D * s * ll ≤ Real.log 2 * (8 * D * s * ll) := by
          nlinarith [h]
        exact h2a.trans h2b
      exact h1.trans h2
    calc
      ((corollary47Parameter n : ℝ) + 2) ^ A =
          Real.exp (A * Real.log ((corollary47Parameter n : ℝ) + 2)) := by
            rw [Real.rpow_def_of_pos (by positivity)]
            congr 1
            ring
      _ ≤ Real.exp (Real.log 2 * (8 * D * s * ll)) :=
        Real.exp_le_exp.mpr hlogFactor
      _ = (2 : ℝ) ^ (8 * D * s * ll) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
  have hNFactor : (n : ℝ) ^ (A / (corollary47Parameter n : ℝ)) ≤
      (2 : ℝ) ^ (D * s * ll) := by
    have hInv : 1 / (corollary47Parameter n : ℝ) ≤ 1 / s :=
      one_div_le_one_div_of_le hsPos hsLower
    have hLnonneg : 0 ≤ L := le_of_lt hLpos
    have hExp : A / (corollary47Parameter n : ℝ) * L ≤ D * s * ll := by
      have h1 : A / (corollary47Parameter n : ℝ) * L ≤ A / s * L := by
        gcongr
      have h2 : A / s * L = A * s := by
        rw [show L = s ^ 2 by symm; exact hLsq]
        field_simp
      have h3 : A * s ≤ D * s * ll := by
        have hDs : A * s ≤ D * s := mul_le_mul_of_nonneg_right hDA hsPos.le
        have hll : D * s ≤ D * s * ll := by
          simpa [ll] using mul_le_mul_of_nonneg_left hllOne
            (mul_nonneg hD.le hsPos.le)
        exact hDs.trans hll
      exact h1.trans (h2.le.trans h3)
    have hNpos : 0 < (n : ℝ) := by positivity
    have hlogN : Real.log (n : ℝ) = Real.log 2 * L := by
      simp [L, PCP.logInputSize, Nat.max_eq_left hn]
      field_simp
    calc
      (n : ℝ) ^ (A / (corollary47Parameter n : ℝ)) =
          Real.exp ((A / (corollary47Parameter n : ℝ)) * Real.log (n : ℝ)) := by
            rw [Real.rpow_def_of_pos hNpos]
            congr 1 <;> ring
      _ = Real.exp (Real.log 2 *
          (A / (corollary47Parameter n : ℝ) * L)) := by
        rw [hlogN]
        congr 1
        ring
      _ ≤ Real.exp (Real.log 2 * (D * s * ll)) := by
        gcongr
      _ = (2 : ℝ) ^ (D * s * ll) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
  have hprod : ((corollary47Parameter n : ℝ) + 2) ^ A *
      (n : ℝ) ^ (A / (corollary47Parameter n : ℝ)) ≤
      (2 : ℝ) ^ (12 * D * s * ll) := by
    calc
      _ ≤ (2 : ℝ) ^ (8 * D * s * ll) *
          (2 : ℝ) ^ (D * s * ll) :=
        mul_le_mul hFactor hNFactor (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (9 * D * s * ll) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ (12 * D * s * ll) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hnonneg : 0 ≤ D * s * ll := by positivity
        nlinarith
  calc
    (ans n : ℝ) ≤ ((corollary47Parameter n : ℝ) + 2) ^ A *
        (n : ℝ) ^ (A / (corollary47Parameter n : ℝ)) := hans n hn
    _ ≤ (2 : ℝ) ^ (12 * D * s * ll) := hprod
    _ = (2 : ℝ) ^ ((12 * D) * PCP.BSVW03.sqrtLog n *
        Real.log (Real.log (n : ℝ))) := by rfl

set_option maxHeartbeats 1000000 in
theorem corollary47_reduction_endpoint
    (ell : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hell : ∀ n : ℕ, 2 ≤ n →
      (ell n : ℝ) ≤ C * ((corollary47Parameter n : ℝ) + 2) ^
          (C * (corollary47Parameter n : ℝ)) *
        (n : ℝ) ^ (2 + C / (corollary47Parameter n : ℝ))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (ell n : ℝ) ≤ (n : ℝ) ^
        (2 + C' * Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) := by
  let D : ℝ := max C 1
  have hD : 0 < D := by
    dsimp [D]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hDC : C ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_right _ _
  refine ⟨16 * D, by positivity, ?_⟩
  have hbounds := corollary47_parameter_bounds
  have hnTwo : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  filter_upwards [hbounds, hnTwo] with n ⟨hmOne, hsLower, hmUpper, hmLogSq, hllOne⟩ hn
  let s : ℝ := PCP.BSVW03.sqrtLog n
  let L : ℝ := PCP.logInputSize n
  let ll : ℝ := Real.log (Real.log (n : ℝ))
  have hlogPos : 0 < Real.log (n : ℝ) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (Real.log_pos (by norm_num))
      (Real.log_le_log (by positivity) hnR)
  have hLpos : 0 < L := by
    dsimp [L]
    simp [PCP.logInputSize, Nat.max_eq_left hn]
    positivity
  have hsPos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hLpos
  have hLsq : s ^ 2 = L := by
    simp [s, L, PCP.BSVW03.sqrtLog]
    exact Real.sq_sqrt (by positivity)
  have hlogM : Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 2 * ll := by
    have hposM : 0 < (corollary47Parameter n : ℝ) + 2 := by positivity
    have hlog := Real.log_le_log hposM hmLogSq
    rw [Real.log_pow] at hlog
    simpa [ll] using hlog
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogtwoLower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hsHalf : (1 / 2 : ℝ) ≤ s := by linarith [hmOne, hmUpper]
  have hsNonneg : 0 ≤ s := hsPos.le
  have hllNonneg : 0 ≤ ll := by linarith [hllOne]
  have hlogC : Real.log C ≤ D := by
    calc
      Real.log C ≤ Real.log D := Real.strictMonoOn_log.monotoneOn hC hD hDC
      _ ≤ D := by
        have h := Real.log_le_sub_one_of_pos hD
        linarith
  have hPrefLog : Real.log C + C * (corollary47Parameter n : ℝ) *
      Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 6 * D * s * ll := by
    have hlogMnonneg : 0 ≤ Real.log ((corollary47Parameter n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [hmOne])
    have hMTerm : C * (corollary47Parameter n : ℝ) *
        Real.log ((corollary47Parameter n : ℝ) + 2) ≤ 4 * D * s * ll := by
      calc
        C * (corollary47Parameter n : ℝ) *
            Real.log ((corollary47Parameter n : ℝ) + 2) ≤
            D * (2 * s) * (2 * ll) := by
              exact mul_le_mul (mul_le_mul hDC hmUpper (by positivity) hD.le)
                hlogM hlogMnonneg (by positivity)
        _ = 4 * D * s * ll := by ring
    have hDsmall : D ≤ 2 * D * s * ll := by
      have hsll : (1 : ℝ) ≤ 2 * s * ll := by nlinarith
      calc
        D = D * 1 := by ring
        _ ≤ D * (2 * s * ll) := by
          exact mul_le_mul_of_nonneg_left hsll hD.le
        _ = 2 * D * s * ll := by ring
    nlinarith [hlogC, hMTerm, hDsmall]
  have hPref : C * ((corollary47Parameter n : ℝ) + 2) ^
      (C * (corollary47Parameter n : ℝ)) ≤
      (n : ℝ) ^ (12 * D * ll / s) := by
    have hlogBase : Real.log (n : ℝ) = Real.log 2 * L := by
      simp [L, PCP.logInputSize, Nat.max_eq_left hn]
      field_simp
    have htargetLog : 6 * D * s * ll ≤
        (12 * D * ll / s) * Real.log (n : ℝ) := by
      rw [hlogBase]
      rw [← hLsq]
      field_simp [ne_of_gt hsPos]
      nlinarith [hlogtwoLower]
    calc
      C * ((corollary47Parameter n : ℝ) + 2) ^
          (C * (corollary47Parameter n : ℝ)) =
          Real.exp (Real.log C +
            Real.log ((corollary47Parameter n : ℝ) + 2) *
              (C * (corollary47Parameter n : ℝ))) := by
              rw [Real.rpow_def_of_pos (by positivity)]
              calc
                C * Real.exp (Real.log ((corollary47Parameter n : ℝ) + 2) *
                    (C * (corollary47Parameter n : ℝ))) =
                    Real.exp (Real.log C) *
                      Real.exp (Real.log ((corollary47Parameter n : ℝ) + 2) *
                        (C * (corollary47Parameter n : ℝ))) := by rw [Real.exp_log hC]
                _ = Real.exp (Real.log C +
                    Real.log ((corollary47Parameter n : ℝ) + 2) *
                      (C * (corollary47Parameter n : ℝ))) := by rw [Real.exp_add]
      _ ≤ Real.exp ((12 * D * ll / s) * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hPrefLog' : Real.log C +
                Real.log ((corollary47Parameter n : ℝ) + 2) *
                  (C * (corollary47Parameter n : ℝ)) ≤
                (12 * D * ll / s) * Real.log (n : ℝ) := by
              calc
                _ = Real.log C + C * (corollary47Parameter n : ℝ) *
                    Real.log ((corollary47Parameter n : ℝ) + 2) := by ring
                _ ≤ _ := hPrefLog.trans htargetLog
            exact hPrefLog'
      _ = (n : ℝ) ^ (12 * D * ll / s) := by
            rw [Real.rpow_def_of_pos (by positivity)]
            congr 1
            ring
  have hNpow : (n : ℝ) ^ (2 + C / (corollary47Parameter n : ℝ)) ≤
      (n : ℝ) ^ (2 + D * ll / s) := by
    have hInv : 1 / (corollary47Parameter n : ℝ) ≤ 1 / s :=
      one_div_le_one_div_of_le hsPos hsLower
    have hExp : 2 + C / (corollary47Parameter n : ℝ) ≤ 2 + D * ll / s := by
      have hCdiv : C / (corollary47Parameter n : ℝ) ≤ D / s := by
        have hCdiv₁ : C / (corollary47Parameter n : ℝ) ≤
            D / (corollary47Parameter n : ℝ) :=
          div_le_div_of_nonneg_right hDC (by positivity)
        have hDdiv : D / (corollary47Parameter n : ℝ) ≤ D / s := by
          have h := mul_le_mul_of_nonneg_left hInv hD.le
          simpa [div_eq_mul_inv] using h
        exact hCdiv₁.trans hDdiv
      have hll : D / s ≤ D * ll / s := by
        have hDll : D ≤ D * ll := by
          simpa using (mul_le_mul_of_nonneg_left hllOne hD.le)
        exact div_le_div_of_nonneg_right hDll hsPos.le
      linarith
    apply Real.rpow_le_rpow_of_exponent_le
    · have hnOne : 1 ≤ n := by omega
      exact_mod_cast hnOne
    · exact hExp
  have hprod : C * ((corollary47Parameter n : ℝ) + 2) ^
      (C * (corollary47Parameter n : ℝ)) *
      (n : ℝ) ^ (2 + C / (corollary47Parameter n : ℝ)) ≤
      (n : ℝ) ^ (2 + 16 * D * ll / s) := by
    calc
      _ ≤ (n : ℝ) ^ (12 * D * ll / s) *
          (n : ℝ) ^ (2 + D * ll / s) :=
        mul_le_mul hPref hNpow (by positivity) (by positivity)
      _ = (n : ℝ) ^ (2 + 13 * D * ll / s) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
      _ ≤ (n : ℝ) ^ (2 + 16 * D * ll / s) := by
        have hnOne : 1 ≤ n := by omega
        have hnonneg : 0 ≤ D * ll / s := by positivity
        have hExp : 2 + 13 * D * ll / s ≤ 2 + 16 * D * ll / s := by
          have h3 : 0 ≤ 3 * D * ll / s := by positivity
          have hterm : 13 * D * ll / s ≤ 16 * D * ll / s := by
            calc
              13 * D * ll / s ≤ 13 * D * ll / s + 3 * D * ll / s :=
                le_add_of_nonneg_right h3
              _ = 16 * D * ll / s := by ring
          simpa [add_comm] using add_le_add_left hterm 2
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnOne) hExp
  calc
    (ell n : ℝ) ≤ C * ((corollary47Parameter n : ℝ) + 2) ^
        (C * (corollary47Parameter n : ℝ)) *
        (n : ℝ) ^ (2 + C / (corollary47Parameter n : ℝ)) := hell n hn
    _ ≤ (n : ℝ) ^ (2 + 16 * D * ll / s) := hprod
    _ = (n : ℝ) ^ (2 + (16 * D) *
        Real.log (Real.log (n : ℝ)) / PCP.BSVW03.sqrtLog n) := by
          congr 1

/-- **Corollary 4.7, corrected**, the case `m(n) = √log n`:

> For every `μ > 0`, there exists a promise problem
> `Π ∈ MIP_{1,μ}[3, (1 + O((log log n)/√log n))·log n, 2^{O(√log n · log log n)}]`, such that
> SAT reduces probabilistically to `Π` under `n^{1+O((log log n)/√log n)}`-length preserving
> reductions.

This is again the paper's printed claim. Propagating the quadratic question set of Corollary A.4
(`ERRATA.md` E47) changes both leading `1`s to `2`: the theorem below proves randomness
`(2+O((log log n)/√log n))*log n` and reduction length
`n^{2+O((log log n)/√log n)}`.

`PCP.BSVW03.sqrtLog n = √(log₂ n)` stands for `√log n`. Same "not captured" caveat as Lemma 4.5.

The separate typo in GS Theorem 4.15 concerns the lower-order term.  It does not repair this
leading-exponent defect.

The parameter arithmetic is `corollary47_parameter_bounds` together with
`corollary47_randomness_endpoint`, `corollary47_answer_endpoint` and
`corollary47_reduction_endpoint`. -/
theorem corollary47 (μ : ℝ) (hμ : 0 < μ) :
    ∃ (Instance : ℕ → Type) (Valid Invalid : ∀ n, Instance n → Prop)
      (instanceLength : ∀ n, Instance n → ℕ) (rand ans ell : ℕ → ℕ),
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (rand n : ℝ)
        ≤ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n) * PCP.logInputSize n) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (ans n : ℝ)
        ≤ (2 : ℝ) ^ (C * PCP.BSVW03.sqrtLog n * Real.log (Real.log n))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (ell n : ℝ)
        ≤ (n : ℝ) ^ (2 + C * Real.log (Real.log n) / PCP.BSVW03.sqrtLog n)) ∧
      (∃ M : MIP 3 1 μ rand ans Instance Valid Invalid,
        ∃ hansPos : ∀ n, 0 < ans n,
          ∀ n (z : Instance n) (k : Fin (2 ^ rand n)),
            Cslib.Circuits.ecomplexity Cslib.Circuits.Boolean.interpretation
              (Cslib.Circuits.single fun bits => decide ((M.verifier n).decide z k
                (fun i => PCP.HarshaSudan.algBitAnswerFinEquiv (ans n)
                  ((PCP.HarshaSudan.answerFlatten 3 (ans n)).symm bits i)))) ≤
              (1000 * (ans n) ^ 6 : ℕ)) ∧
      Nonempty (RandomizedReduction PCP.SizedThreeSAT
        (fun _ φ => PCP.sizedThreeSATSatisfiable φ) Instance Valid Invalid
        instanceLength ell) := by
  have hm : ∀ n, 1 ≤ corollary47Parameter n := by
    intro n
    exact le_max_left _ _
  obtain ⟨Instance, Valid, Invalid, instanceLength, rand, ans, ell,
      hell, hrand, hans, hMIP, hReduction⟩ :=
    lemma45 μ hμ corollary47Parameter hm
  refine ⟨Instance, Valid, Invalid, instanceLength, rand, ans, ell, ?_, ?_, ?_, hMIP,
    hReduction⟩
  · obtain ⟨C, hC, hrand⟩ := hrand
    exact corollary47_randomness_endpoint rand C hC hrand
  · obtain ⟨C, hC, hans⟩ := hans
    exact corollary47_answer_endpoint ans C hC hans
  · obtain ⟨C, hC, hell⟩ := hell
    exact corollary47_reduction_endpoint ell C hC hell

end

end
end PCP.GoldreichSudan
