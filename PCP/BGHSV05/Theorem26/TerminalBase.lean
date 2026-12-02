import PCP.BGHSV05.Hadamard.Verifier
import PCP.BGHSV05.Theorem25.VerifierPadding

/-!
# The base test of the constant-query terminal verifier

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. This file supplies everything
`PCP.BGHSV05.exists_terminalBaseVerifier` needs apart from the Hadamard construction itself, and
reduces the Hadamard PCPP that theorem uses, `exists_hadamardCircuitInputPCPP`, to its dense form.

The terminal base test of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity, Shorter PCPs and Applications to Coding*, combines four things: a Hadamard PCPP for the
decision circuit, `⌈1/δ⌉` input-consistency queries giving proximity `δ`, an `O(q)` circuit for the
verifier's own local decision predicate, and nonempty local accepting sets. The last two are
proved here, and the robustness clause reduces to soundness:

* **Robustness is ordinary soundness at these parameters.** The robustness `δ/cQ₀` is measured
  against a query count `q ≤ cQ₀·⌈1/δ⌉`, and with `cQ₀` large enough relative to the base test's
  own constant, `ρ·q < 1`: *less than one bit of the local view*. A local view within relative
  distance `ρ` of the accepting set is then equal to an accepting view, so
  `RobustSoundnessProb ρ s` follows from ordinary soundness `s`
  (`robustSoundnessProb_of_granularity`). Its one side condition, nonempty local accepting sets,
  is the fourth item, and `PCP.BGHSV05.not_robustSoundnessProb_of_acceptLocal_empty` shows it
  cannot be dropped.
* **The decision circuit follows from the shape of the local predicate.** The local predicate of
  the Hadamard base test is a conjunction of constant-width checks (a Blum–Luby–Rubinfeld
  linearity triple `f(r₁)+f(r₂)+f(r₁+r₂)=0` on each table, a tensor-consistency triple, the
  random-linear-combination check, and one self-corrected input-consistency triple per sampled
  coordinate), and `PCP.BGHSV05.exists_boundedArityCircuitPresentation` turns any such conjunction
  into a circuit of size linear in the number of checks. That is `BoundedArityLocalPredicate`, and
  `decisionComplexityPresented_of_boundedArityLocalPredicate` is the corollary. The absolute
  constant `c₁` of the terminal's statement is the constant this produces, `4 + c₀·(2^k·(k+2)+k+4)`.
* **The sampling analysis of the input-consistency queries**, as a probability bound: `⌈1/δ⌉`
  independent uniform coordinate samples all miss a `δ`-dense set with probability at most
  `(1-δ)^⌈1/δ⌉ ≤ e^{-1} < 1/2` (`eventProb_forall_notMem_ceil_le_half`, from
  `eventProb_forall_notMem_le_pow` and `one_sub_pow_ceil_one_div_le_half`). So a *single* block of
  `⌈1/δ⌉` input-consistency queries suffices at the constant soundness error `1/2`, and the
  proximity parameter enters the query count exactly once.
* **Nonempty accepting sets follow from completeness.** `langInhabited_of_completeness` reads an
  accepting local view off the honest proof for an accepted implicit input, which the terminal's
  hypothesis `hinh` supplies.

The construction itself, `PCP.BGHSV05.exists_hadamardCircuitInputPCPP_dense` (the Hadamard PCP of
proximity for a circuit read on its input wires, for `0 < K` and `1/K ≤ δ ≤ 1`), is in
`PCP.BGHSV05.Hadamard.Verifier`, built on the algebraic soundness core
(`PCP.BGHSV05.exists_forall_holds_of_algebraicAcceptance`) and the input-consistency block
(`PCP.BGHSV05.eventProb_consistencyBlocks_le_quarter`).

This file reduces `exists_hadamardCircuitInputPCPP` to that dense form in four steps: the
degenerate case `K = 0`, the proximity truncation `δ ↦ max δ (1/K)` (`pcppVerifierOfMaxProximity`,
forced by the randomness bound), the widening of the query count
(`boundedArityLocalPredicate_padQuery`), and the two size bounds
(`proofLen_le_pow_of_hadamardLayout`, `randCard_le_pow_of_hadamardLayout`).

The construction is stated for a *circuit family* rather than for a `DecisionComplexityPresented`
language, because passing between the two is immediate
(`PCP.BGHSV05.CircuitPresentation.decides` is an `Iff` between the two languages, so they are
equal), and because the proximity the construction delivers is proximity **to the circuit's input
wires**, not to its full gate vector. The distinction matters: presenting the language as Circuit
Value instead would dilute relative distance by `bound/gates`, which
`PCP.BGHSV05.isFarFromLanguage_circuitValueLanguage_le_ratio` measures and which is not bounded
below by a constant at the decision-complexity circuit size.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Words at Hamming distance below one bit -/

/-- A word at Hamming distance `0` from another **is** that word. -/
theorem word_eq_of_hammingDistance_eq_zero {Index Alphabet : Type*} [Fintype Index]
    [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    {u v : RobustLTC.Word Index Alphabet}
    (h : RobustLTC.hammingDistance u v = 0) : u = v := by
  classical
  have hempty : (Finset.univ : Finset Index).filter (fun j => u j ≠ v j) = ∅ := by
    rw [← Finset.card_eq_zero]
    exact h
  funext i
  by_contra hne
  have hmem : i ∈ (Finset.univ : Finset Index).filter (fun j => u j ≠ v j) := by
    simp [hne]
  rw [hempty] at hmem
  simp at hmem

/-- **Below one bit of the word, relative distance detects equality.**

If the relative distance from `u` to `v` times the word length is `< 1`, then fewer than one
coordinate differs, so none does. This includes the empty index type, where
`relativeDistance = 0/0 = 0` and the two words agree vacuously. -/
theorem word_eq_of_relativeDistance_mul_card_lt_one {Index Alphabet : Type*} [Fintype Index]
    [Fintype Alphabet] [DecidableEq Index] [DecidableEq Alphabet]
    {u v : RobustLTC.Word Index Alphabet}
    (h : RobustLTC.relativeDistance u v * (Fintype.card Index : ℝ) < 1) : u = v := by
  classical
  refine word_eq_of_hammingDistance_eq_zero ?_
  rcases Nat.eq_zero_or_pos (Fintype.card Index) with h0 | hpos
  · have hle : RobustLTC.hammingDistance u v ≤ Fintype.card Index := by
      unfold RobustLTC.hammingDistance
      simpa using Finset.card_filter_le (Finset.univ : Finset Index) (fun i => u i ≠ v i)
    omega
  · have hcard : (0 : ℝ) < (Fintype.card Index : ℝ) := by exact_mod_cast hpos
    rw [RobustLTC.relativeDistance, div_mul_cancel₀ _ (ne_of_gt hcard)] at h
    have hlt : RobustLTC.hammingDistance u v < 1 := by exact_mod_cast h
    omega

/-! ## Robustness from soundness at sub-single-bit granularity -/

/-- **Robust soundness at a robustness parameter below one bit of the local view.**

If `ρ·q < 1` then a local view at relative distance `≤ ρ` from the accepting set is *equal* to an
accepting view, so the `ρ`-closeness event of `PCP.BGHSV04.PCPPVerifier.RobustSoundnessProb` is
contained in the acceptance event and the verifier's ordinary soundness bound applies unchanged.

This is why the *terminal* verifier of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, unlike every composed level, needs no robustness analysis: it is not composed
further, so a constant number of wrong bits out of `q ≈ cQ₀/δ` already gives relative distance
`Ω(δ/cQ₀)`.

The hypothesis `hne` (every local accepting set is nonempty) is needed:
`PCP.RobustLTC.distanceToCode` is `0` on the empty code, and
`PCP.BGHSV05.not_robustSoundnessProb_of_acceptLocal_empty` refutes the conclusion without it. -/
theorem robustSoundnessProb_of_granularity {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hne : ∀ (x : X) (R : Rand), ∃ w, V.toQueryVerifier.acceptLocal x R w)
    (hgran : ρ * (queryCount : ℝ) < 1) :
    V.RobustSoundnessProb ρ s := by
  classical
  intro x y hfar π
  have hsub : ∀ R : Rand,
      V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ →
        V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R := by
    intro R hR
    set v := V.toQueryVerifier.localView x (PCP.BGHSV04.combineProof y π) R with hv
    set C : Set (RobustLTC.Word (Fin queryCount) (Fin (2 ^ answerBits))) :=
      {w | V.toQueryVerifier.acceptLocal x R w} with hC
    obtain ⟨w₀, hw₀⟩ := hne x R
    have hfilt : ((Finset.univ :
        Finset (RobustLTC.Word (Fin queryCount) (Fin (2 ^ answerBits)))).filter
          (fun c => c ∈ C)).Nonempty := ⟨w₀, by simp [hC, hw₀]⟩
    have hdist : RobustLTC.distanceToCode C v =
        ((Finset.univ : Finset (RobustLTC.Word (Fin queryCount) (Fin (2 ^ answerBits)))).filter
          (fun c => c ∈ C)).inf' hfilt (fun c => RobustLTC.relativeDistance v c) := by
      unfold RobustLTC.distanceToCode
      dsimp
      rw [dite_eq_left hfilt]
    obtain ⟨c, hcmem, hceq⟩ := Finset.exists_mem_eq_inf' hfilt
      (fun c => RobustLTC.relativeDistance v c)
    have hcC : c ∈ C := (Finset.mem_filter.mp hcmem).2
    have hle : RobustLTC.relativeDistance v c ≤ ρ := by
      have heq : RobustLTC.distanceToCode C v = RobustLTC.relativeDistance v c := by
        rw [hdist, hceq]
      rw [← heq]
      exact hR
    have hcard : (Fintype.card (Fin queryCount) : ℝ) = (queryCount : ℝ) := by simp
    have hmul : RobustLTC.relativeDistance v c * (Fintype.card (Fin queryCount) : ℝ) < 1 := by
      rw [hcard]
      have hq : (0 : ℝ) ≤ (queryCount : ℝ) := Nat.cast_nonneg _
      calc RobustLTC.relativeDistance v c * (queryCount : ℝ)
          ≤ ρ * (queryCount : ℝ) := mul_le_mul_of_nonneg_right hle hq
        _ < 1 := hgran
    have hvc : v = c := word_eq_of_relativeDistance_mul_card_lt_one hmul
    show V.toQueryVerifier.acceptLocal x R v
    rw [hvc]
    exact hcC
  calc Probability.eventProb (fun R : Rand => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R ≤ ρ)
      ≤ Probability.eventProb
          (fun R : Rand => V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R) :=
        Probability.eventProb_mono hsub
    _ ≤ s := V.soundness x y hfar π

/-! ## The `⌈1/δ⌉` input-consistency samples -/

/-- **`⌈1/δ⌉` uniform samples miss a `δ`-fraction with probability at most `1/2`.**

`(1-δ)^{⌈1/δ⌉} ≤ e^{-δ·⌈1/δ⌉} ≤ e^{-1} < 1/2`, for `0 < δ ≤ 1`. This is the quantitative content of
the input-consistency queries of the terminal base test: a *single* block of `⌈1/δ⌉` of them
brings the miss probability below the constant soundness error `1/2`, so the proximity parameter
enters the query count exactly once, as `⌈1/δ⌉₊`. -/
theorem one_sub_pow_ceil_one_div_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 - δ) ^ ⌈(1 : ℝ) / δ⌉₊ ≤ 1 / 2 := by
  have hbase : 1 - δ ≤ Real.exp (-δ) := by
    have h := Real.add_one_le_exp (-δ)
    linarith
  have hnn : (0 : ℝ) ≤ 1 - δ := by linarith
  have hpow : (1 - δ) ^ ⌈(1 : ℝ) / δ⌉₊ ≤ Real.exp (-δ) ^ ⌈(1 : ℝ) / δ⌉₊ :=
    pow_le_pow_left₀ hnn hbase _
  have hceil : (1 : ℝ) / δ ≤ (⌈(1 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hprod : (1 : ℝ) ≤ δ * (⌈(1 : ℝ) / δ⌉₊ : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hceil hδ0.le
    rw [mul_one_div, div_self (ne_of_gt hδ0)] at h
    linarith
  have hexp : Real.exp (-δ) ^ ⌈(1 : ℝ) / δ⌉₊ = Real.exp (-(δ * (⌈(1 : ℝ) / δ⌉₊ : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hmono : Real.exp (-(δ * (⌈(1 : ℝ) / δ⌉₊ : ℝ))) ≤ Real.exp (-1) :=
    Real.exp_le_exp.2 (by linarith)
  have hhalf : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have hne : Real.exp (-1 : ℝ) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
    rw [hne]
    exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  calc (1 - δ) ^ ⌈(1 : ℝ) / δ⌉₊
      ≤ Real.exp (-δ) ^ ⌈(1 : ℝ) / δ⌉₊ := hpow
    _ = Real.exp (-(δ * (⌈(1 : ℝ) / δ⌉₊ : ℝ))) := hexp
    _ ≤ Real.exp (-1) := hmono
    _ ≤ 1 / 2 := hhalf

/-- The pointwise product form of the "all `n` samples miss `S`" indicator. -/
theorem indicator_forall_notMem_eq_prod {K n : ℕ} (S : Finset (Fin K)) (v : Fin n → Fin K) :
    (if (∀ j, v j ∉ S) then (1 : ℝ) else 0)
      = ∏ j : Fin n, (if v j ∉ S then (1 : ℝ) else 0) := by
  classical
  by_cases h : ∀ j, v j ∉ S
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun j _ => ite_eq_left (h j)).symm
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- **`n` independent uniform samples all miss a `δ`-dense set with probability at most
`(1-δ)^n`.**

This is the probabilistic half of the analysis of the input-consistency queries of the terminal's
base test: they pick their coordinates independently and uniformly, and the "bad" set `S` is the
set of coordinates on which the implicit input disagrees with the decoded assignment. -/
theorem eventProb_forall_notMem_le_pow {K n : ℕ} (hK : 0 < K) (S : Finset (Fin K)) {δ : ℝ}
    (hS : δ * (K : ℝ) ≤ (S.card : ℝ)) :
    Probability.eventProb (fun v : Fin n → Fin K => ∀ j, v j ∉ S) ≤ (1 - δ) ^ n := by
  classical
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hScard : S.card ≤ K := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  -- rewrite the event probability as an average of the product indicator
  have havg : Probability.eventProb (fun v : Fin n → Fin K => ∀ j, v j ∉ S)
      = Probability.avg (fun v : Fin n → Fin K => ∏ j : Fin n, (if v j ∉ S then (1 : ℝ) else 0)) := by
    unfold Probability.eventProb
    congr 1
    funext v
    rw [← indicator_forall_notMem_eq_prod S v]
    by_cases h : ∀ j, v j ∉ S <;> simp [h]
  -- the sum over all sample tuples factorizes
  have hfac : (∑ v : Fin n → Fin K, ∏ j : Fin n, (if v j ∉ S then (1 : ℝ) else 0))
      = (∑ a : Fin K, (if a ∉ S then (1 : ℝ) else 0)) ^ n := by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  -- and each factor is the complement's density
  have hone : (∑ a : Fin K, (if a ∉ S then (1 : ℝ) else 0)) = ((K : ℝ) - (S.card : ℝ)) := by
    have h1 : (∑ a : Fin K, (if a ∉ S then (1 : ℝ) else 0))
        = ∑ _a ∈ (Finset.univ.filter (fun a : Fin K => a ∉ S)), (1 : ℝ) :=
      (Finset.sum_filter _ _).symm
    have h2 : (Finset.univ.filter (fun a : Fin K => a ∉ S)) = Sᶜ := by
      ext a; simp
    rw [h1, h2, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Fintype.card_fin]
    push_cast [hScard]
    ring
  have hcard : (Fintype.card (Fin n → Fin K) : ℝ) = (K : ℝ) ^ n := by simp
  have hSR : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hScard
  have hnn : (0 : ℝ) ≤ ((K : ℝ) - (S.card : ℝ)) / (K : ℝ) :=
    div_nonneg (by linarith) hKR.le
  have hle : ((K : ℝ) - (S.card : ℝ)) / (K : ℝ) ≤ 1 - δ := by
    rw [div_le_iff₀ hKR]
    nlinarith
  rw [havg]
  unfold Probability.avg
  rw [hfac, hone, hcard, ← div_pow]
  exact pow_le_pow_left₀ hnn hle n

/-- **A single block of `⌈1/δ⌉` uniform input-consistency samples misses a `δ`-fraction with
probability at most `1/2`.**

The combination of `eventProb_forall_notMem_le_pow` with `one_sub_pow_ceil_one_div_le_half`. This
is the full sampling analysis of the input-consistency queries of the terminal's base test (the
rest of their analysis is the self-corrected read of the decoded assignment that each sample is
compared against). -/
theorem eventProb_forall_notMem_ceil_le_half {K : ℕ} (hK : 0 < K) (S : Finset (Fin K)) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hS : δ * (K : ℝ) ≤ (S.card : ℝ)) :
    Probability.eventProb (fun v : Fin ⌈(1 : ℝ) / δ⌉₊ → Fin K => ∀ j, v j ∉ S) ≤ 1 / 2 :=
  (eventProb_forall_notMem_le_pow hK S hS).trans (one_sub_pow_ceil_one_div_le_half hδ0 hδ1)

/-! ## The robustness/query-count arithmetic of the base test -/

/-- **The robustness of the terminal base test is below one bit of its local view.**

At `q = cH·⌈1/δ⌉` and `ρ = δ/(4·cH)` we have `ρ·q = δ·⌈1/δ⌉/4 ≤ (1+δ)/4 ≤ 1/2 < 1`, so
`robustSoundnessProb_of_granularity` applies. This is why the base test's existentially quantified
constant `cQ₀` may be taken to be `4·cH`: enlarging it weakens the query bound `q ≤ cQ₀·⌈1/δ⌉` and
the robustness `δ/cQ₀` together. -/
theorem terminalBaseRobustness_mul_queryCount_lt_one {cH : ℕ} {δ : ℝ} (hcH : 0 < cH)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / ((4 * cH : ℕ) : ℝ) * ((cH * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) < 1 := by
  have hcHR : (0 : ℝ) < (cH : ℝ) := by exact_mod_cast hcH
  have hceil : ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ (1 : ℝ) / δ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hcast : ((4 * cH : ℕ) : ℝ) = 4 * (cH : ℝ) := by push_cast; ring
  have hcast2 : ((cH * ⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) = (cH : ℝ) * ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, hcast2]
  have hkey : δ * ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ 1 + δ := by
    have h := mul_le_mul_of_nonneg_left hceil hδ0.le
    rw [mul_add, mul_one_div, div_self (ne_of_gt hδ0), mul_one] at h
    linarith
  have hid : δ / (4 * (cH : ℝ)) * ((cH : ℝ) * ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ))
      = (δ * ((⌈(1 : ℝ) / δ⌉₊ : ℕ) : ℝ)) / 4 := by
    field_simp
  rw [hid]
  linarith

/-- **The `O(q)` decision circuit of the terminal base test.**

A local decision predicate that is a conjunction of `≤ c₀·q` checks of arity `k` is decided by a
circuit with `O(q)` gates, hence lies inside `decisionBudget cIn q` for every `cIn` at least the
absolute constant `4 + c₀·(2^k·(k+2)+k+4)`. This is the terminal's constant `c₁`. -/
theorem decisionComplexityPresented_of_boundedArityLocalPredicate {c₀ k cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : BoundedArityLocalPredicate c₀ k V) (hq : 0 < queryCount) (hk : 0 < k)
    (hcIn : 4 + c₀ * (2 ^ k * (k + 2) + k + 4) ≤ cIn) :
    CircuitPresentedWithin (decisionBudget cIn) (X × Rand) queryCount
      (PCP.BGHSV04.compositionInnerLang V) := by
  obtain ⟨m, Q, sel, hm, hsel, hLc⟩ := h
  have hlin :
      LinearCircuitPresented (4 + c₀ * (2 ^ k * (k + 2) + k + 4)) (X × Rand) queryCount
        (PCP.BGHSV04.compositionInnerLang V) :=
    linearCircuitPresented_of_boundedArity hq hk (PCP.BGHSV04.compositionInnerLang V) Q sel hsel hLc hm
  exact CircuitPresentedWithin.mono hlin.toDecisionComplexity
    (decisionBudget_mono_const hcIn queryCount)

/-! ## The canonical decision circuit -/

/-- **Every language presented within the decision-complexity circuit size has a presentation of
exactly that size.**

This lets the terminal's proof length, query count and randomness be chosen *before* the language:
the circuit the Hadamard PCPP is applied to always has exactly `bound + decisionBudget cIn bound`
variables, whatever presentation the language comes with.

At `bound = 0` there is no circuit at all (`PCP.HPS.not_nonempty_circuit_zero`), so the given
presentation shows that the explicit-input type is empty, and the padded presentation is built by
`False.elim`. -/
theorem exists_canonicalDecisionCircuit {cIn bound : ℕ} {X : Type}
    {L : PCP.BGHSV04.PairLanguage X bound 1} (h : DecisionComplexityPresented cIn X bound L) :
    Nonempty (CircuitPresentation X bound (decisionBudget cIn bound) L) := by
  obtain ⟨gates, _hKg, hgB, ⟨P⟩⟩ := h
  rcases Nat.eq_zero_or_pos bound with hb | hb
  · subst hb
    exact ⟨{ circuit := P.circuit
             numVars_eq := fun x => (PCP.HPS.not_nonempty_circuit_zero (P.circuit x)).elim
             decides := P.decides }⟩
  · exact ⟨P.padGates hb hgB⟩

/-- A `PresentedRobustVerifierSpec` for `L` is one for `L'` when `L = L'`. -/
theorem exists_presentedRobustVerifierSpec_of_langEq {cIn : ℕ} {X : Type}
    {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L L' : PCP.BGHSV04.PairLanguage X K 1} {δ s ρ : ℝ} {perQ dec : ℕ} (h : L = L')
    (hV : ∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec,
        LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) :
    ∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L' δ s ρ perQ dec,
      LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  subst h
  exact hV

/-! ## Proximity below one coordinate

Relative distance on a length-`K` word takes values in `{0, 1/K, 2/K, …}`. So a word at *positive*
distance from every member of the language is at distance at least `1/K` from every member, and a
proximity parameter below `1/K` says no more than `1/K` itself.

This is what makes the **randomness bound** of the Hadamard construction attainable. The `⌈1/δ⌉`
input-consistency samples each cost `log K` random bits for the coordinate and `K + gates` bits
for the self-correcting offset, so the random tape has `Θ(⌈1/δ⌉·(K+gates))` bits, unbounded in
`δ`, whereas the terminal's statement caps the number of random strings at
`2^{cP·(K+gates+1)²}`. The cap is met because the construction may be run at proximity
`max δ (1/K)`, where `⌈1/δ⌉ ≤ K`, and transferred back to `δ` by the lemmas here. -/

/-- **A positive proximity parameter already forces one full coordinate of distance.**

If `y` is `δ`-far from the language for some `δ > 0`, then it differs from every member of the
language in at least one coordinate, hence is `δ'`-far for every `δ' ≤ 1/K`. The case `K = 0`
cannot occur under the hypothesis: there `relativeDistance = 0/0 = 0`, so `δ ≤ 0`. -/
theorem isFarFromLanguage_of_le_one_div_card {X : Type*} {K answerBits : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {x : X} {y : PCP.BGHSV04.ImplicitInput K answerBits}
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ' ≤ 1 / (K : ℝ))
    (h : PCP.BGHSV04.IsFarFromLanguage L x y δ) :
    PCP.BGHSV04.IsFarFromLanguage L x y δ' := by
  classical
  intro y' hy'
  have hge : δ ≤ RobustLTC.relativeDistance y y' := h y' hy'
  have hrd : RobustLTC.relativeDistance y y'
      = (RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) := by
    rw [RobustLTC.relativeDistance]
    simp
  rcases Nat.eq_zero_or_pos K with hK | hK
  · exfalso
    have hK0 : ((K : ℕ) : ℝ) = 0 := by rw [hK]; norm_num
    rw [hrd, hK0, div_zero] at hge
    linarith
  · have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hne : RobustLTC.hammingDistance y y' ≠ 0 := by
      intro h0
      rw [hrd, h0] at hge
      simp at hge
      linarith
    have hone : (1 : ℝ) ≤ (RobustLTC.hammingDistance y y' : ℝ) := by
      have : 1 ≤ RobustLTC.hammingDistance y y' := Nat.one_le_iff_ne_zero.2 hne
      exact_mod_cast this
    have hstep : 1 / (K : ℝ) ≤ (RobustLTC.hammingDistance y y' : ℝ) / (K : ℝ) := by
      gcongr
    rw [hrd]
    exact hδ'.trans hstep

/-- **A `δ`-far word is `max δ (1/K)`-far**, for `δ > 0` (by
`isFarFromLanguage_of_le_one_div_card`). Hence a verifier built at the *larger* proximity parameter
`max δ (1/K)` is sound at the requested `δ`. -/
theorem isFarFromLanguage_max_one_div_card {X : Type*} {K answerBits : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {x : X} {y : PCP.BGHSV04.ImplicitInput K answerBits}
    {δ : ℝ} (hδ : 0 < δ) (h : PCP.BGHSV04.IsFarFromLanguage L x y δ) :
    PCP.BGHSV04.IsFarFromLanguage L x y (max δ (1 / (K : ℝ))) := fun y' hy' =>
  max_le (h y' hy') (isFarFromLanguage_of_le_one_div_card hδ le_rfl h y' hy')

/-- **A verifier built at proximity `max δ (1/K)` is a verifier at proximity `δ`.**

The underlying query verifier is unchanged, so every local-view property, in particular
`PCP.BGHSV05.BoundedArityLocalPredicate` and `PCP.BGHSV05.LangInhabited` of the decision language,
holds for it as well. -/
def pcppVerifierOfMaxProximity {X : Type*} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type*} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L
        (max δ (1 / (K : ℝ))) s)
    (hδ : 0 < δ) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s where
  toQueryVerifier := V.toQueryVerifier
  completeness := V.completeness
  soundness := fun x y hfar π =>
    V.soundness x y (isFarFromLanguage_max_one_div_card hδ hfar) π

/-- In the truncated regime `1/K ≤ δ` the number of input-consistency samples is at most `K`. -/
theorem ceil_one_div_le_of_one_div_card_le {K : ℕ} {δ : ℝ} (hK : 0 < K)
    (hδ : 1 / (K : ℝ) ≤ δ) : ⌈(1 : ℝ) / δ⌉₊ ≤ K := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmul : (1 : ℝ) ≤ (K : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_left hδ hKR.le
    rwa [mul_one_div, div_self (ne_of_gt hKR)] at this
  have hle : (1 : ℝ) / δ ≤ (K : ℝ) := by
    rw [div_le_iff₀ hδ0]
    linarith [hmul]
  exact Nat.ceil_le.2 (by simpa using hle)

/-! ## Padding the query count, with the local-predicate shape preserved

`PCP.BGHSV05.Short.PCPPVerifier.padQuery` widens the query count by adding positions the local
predicate ignores. The two lemmas here show that the two structural properties the terminal
requires are preserved: the padded predicate is the original one precomposed with `Fin.castLE`, so
it is still a conjunction of the same `m` checks of the same arity `k` (now reading
`Fin.castLE`-shifted positions), and its accepting sets are still nonempty. -/

/-- Padding the query count preserves `PCP.BGHSV05.BoundedArityLocalPredicate` at the *same*
constants `c₀` and `k`: the checks are unchanged and their query selectors are pushed forward
along the (injective) `Fin.castLE`. -/
theorem boundedArityLocalPredicate_padQuery {c₀ k : ℕ} {X : Type}
    {K proofLen queryCount queryCount' : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : BoundedArityLocalPredicate c₀ k V)
    (hq : queryCount ≤ queryCount') (hne : 0 < K + proofLen) :
    BoundedArityLocalPredicate c₀ k
      (Short.PCPPVerifier.padQuery V queryCount' hq hne) := by
  obtain ⟨m, Q, sel, hm, hsel, hLc⟩ := h
  refine ⟨m, Q, fun p j i => Fin.castLE hq (sel p j i), ?_, ?_, ?_⟩
  · exact hm.trans (Nat.mul_le_mul_left c₀ hq)
  · intro p j a b hab
    exact hsel p j (Fin.ext (by simpa using congrArg Fin.val hab))
  · intro p w
    have hre : PCP.BGHSV04.compositionInnerLang
        (Short.PCPPVerifier.padQuery V queryCount' hq hne) p w
        ↔ PCP.BGHSV04.compositionInnerLang V p (fun i => w (Fin.castLE hq i)) := Iff.rfl
    rw [hre, hLc]

/-- Padding the query count preserves nonemptiness of the local accepting sets: extend an
accepting short view by zeros on the discarded positions. -/
theorem langInhabited_padQuery {X : Type}
    {K proofLen queryCount queryCount' : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : LangInhabited (PCP.BGHSV04.compositionInnerLang V))
    (hq : queryCount ≤ queryCount') (hne : 0 < K + proofLen) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang
      (Short.PCPPVerifier.padQuery V queryCount' hq hne)) := by
  classical
  intro p
  obtain ⟨w, hw⟩ := h p
  refine ⟨fun j => if hj : (j : ℕ) < queryCount then w ⟨j, hj⟩ else 0, ?_⟩
  have hre : PCP.BGHSV04.compositionInnerLang
      (Short.PCPPVerifier.padQuery V queryCount' hq hne) p
        (fun j => if hj : (j : ℕ) < queryCount then w ⟨j, hj⟩ else 0)
      ↔ PCP.BGHSV04.compositionInnerLang V p
        (fun i => (fun j : Fin queryCount' =>
          if hj : (j : ℕ) < queryCount then w ⟨j, hj⟩ else 0) (Fin.castLE hq i)) := Iff.rfl
  rw [hre]
  have hfun : (fun i : Fin queryCount => (fun j : Fin queryCount' =>
      if hj : (j : ℕ) < queryCount then w ⟨j, hj⟩ else 0) (Fin.castLE hq i)) = w := by
    funext i
    simp
  rw [hfun]
  exact hw

/-! ## Bounded arity survives hitter-based repetition

`PCP.BGHSV04.PCPPVerifier.hitterRepeat` amplifies soundness by conjoining `t` sampled copies of the
base verifier's own local predicate, one per disjoint block of `queryCount` positions
(`hitterRepeatQueryVerifier`'s `acceptLocal` is `∀ j : Fin t, ...` applied to the `j`-th block,
embedded via `finProdFinEquiv`). So if the base predicate is a conjunction of `≤ c₀·queryCount`
checks of arity `k`, the repeated predicate is a conjunction of `≤ c₀·(t·queryCount)` checks of the
same arity `k`: `t` copies of the base checks, each still reading only `k` positions (now inside its
own block). This keeps the decision circuit of the amplified verifier linear in the new query
count: the number of checks grows with `t`, but their arity, and hence the per-check gate cost
`2^k·(k+2)` that `decisionComplexityPresented_of_boundedArityLocalPredicate` charges, does not.
This is what is needed to keep the `O(q)` decision circuit of the terminal base test through the
soundness amplification `PCP.BGHSV04.exists_amplified_pcppVerifier_const`. -/

theorem boundedArityLocalPredicate_hitterRepeat {c₀ k : ℕ} {X : Type}
    {K proofLen queryCount t : ℕ} {Rand Sample : Type} [Fintype Rand] [Fintype Sample]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s ε : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : BoundedArityLocalPredicate c₀ k V)
    (H : PCP.HitterSampler Rand Sample t s ε) (ht : 0 < t) :
    BoundedArityLocalPredicate c₀ k (PCP.BGHSV04.PCPPVerifier.hitterRepeat V H) := by
  classical
  obtain ⟨m, Q, sel, hm, hsel, hLc⟩ := h
  refine ⟨t * m,
    fun p j' => Q (p.1, H.queries p.2 ⟨(j' / m) % t, Nat.mod_lt _ ht⟩) (j' % m),
    fun p j' i => finProdFinEquiv
      (⟨(j' / m) % t, Nat.mod_lt _ ht⟩,
        sel (p.1, H.queries p.2 ⟨(j' / m) % t, Nat.mod_lt _ ht⟩) (j' % m) i),
    ?_, ?_, ?_⟩
  · calc t * m ≤ t * (c₀ * queryCount) := Nat.mul_le_mul_left t hm
      _ = c₀ * (t * queryCount) := by ring
  · intro p j' a b hab
    exact hsel _ _ (congrArg Prod.snd (finProdFinEquiv.injective hab))
  · intro p w'
    show (∀ jt : Fin t, V.toQueryVerifier.acceptLocal p.1 (H.queries p.2 jt)
            (fun kk => w' (finProdFinEquiv (jt, kk)))) ↔
        ∀ j', j' < t * m →
          Q (p.1, H.queries p.2 ⟨(j' / m) % t, Nat.mod_lt _ ht⟩) (j' % m)
            (fun i => decide (w' (finProdFinEquiv
              (⟨(j' / m) % t, Nat.mod_lt _ ht⟩,
                sel (p.1, H.queries p.2 ⟨(j' / m) % t, Nat.mod_lt _ ht⟩) (j' % m) i)) = 1)) = true
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have hLHS : ∀ jt : Fin t, V.toQueryVerifier.acceptLocal p.1 (H.queries p.2 jt)
          (fun kk => w' (finProdFinEquiv (jt, kk))) := by
        intro jt
        exact (hLc (p.1, H.queries p.2 jt) (fun kk => w' (finProdFinEquiv (jt, kk)))).2
          (fun j hj => absurd hj (Nat.not_lt_zero j))
      exact iff_of_true hLHS (by simp)
    · constructor
      · intro hacc j' hj'
        have hjlt : j' / m < t := (Nat.div_lt_iff_lt_mul hm0).2 (by
          have := Nat.mul_comm t m; omega)
        have hjteq : (⟨(j' / m) % t, Nat.mod_lt _ ht⟩ : Fin t) = ⟨j' / m, hjlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hjlt)
        rw [hjteq]
        have hbase := (hLc (p.1, H.queries p.2 ⟨j' / m, hjlt⟩)
          (fun kk => w' (finProdFinEquiv (⟨j' / m, hjlt⟩, kk)))).1 (hacc ⟨j' / m, hjlt⟩)
        exact hbase (j' % m) (Nat.mod_lt _ hm0)
      · intro hcheck jt
        refine (hLc (p.1, H.queries p.2 jt) (fun kk => w' (finProdFinEquiv (jt, kk)))).2 ?_
        intro j hj
        have hj' : jt.val * m + j < t * m := by
          have hlt := jt.isLt
          calc jt.val * m + j < jt.val * m + m := by omega
            _ = (jt.val + 1) * m := by ring
            _ ≤ t * m := Nat.mul_le_mul_right m hlt
        have hdiv : (jt.val * m + j) / m = jt.val := by
          rw [mul_comm jt.val m, Nat.mul_add_div hm0, Nat.div_eq_of_lt hj]
          omega

        have hmod : (jt.val * m + j) % m = j := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
        have hres := hcheck (jt.val * m + j) hj'
        rw [hdiv, hmod] at hres
        have hjteq : (⟨jt.val % t, Nat.mod_lt _ ht⟩ : Fin t) = jt :=
          Fin.ext (Nat.mod_eq_of_lt jt.isLt)
        rwa [hjteq] at hres

/-! ## Nonempty local accepting sets are a corollary of completeness -/

/-- **Nonempty local accepting sets follow from completeness.**

If every explicit input admits *some* accepted implicit input, then completeness alone shows that
every local accepting set is nonempty: run the honest proof for that implicit input and read off
the local view at the given random string.

So `PCP.BGHSV05.exists_hadamardCircuitInputPCPP_dense` needs no `LangInhabited` clause: its
hypothesis `hinh` already implies it. -/
theorem langInhabited_of_completeness {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hinh : ∀ x : X, ∃ y : PCP.BGHSV04.ImplicitInput K answerBits, L x y) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang V) := by
  intro p
  obtain ⟨y, hy⟩ := hinh p.1
  obtain ⟨π, hπ⟩ := V.completeness p.1 y hy
  exact ⟨V.toQueryVerifier.localView p.1 (PCP.BGHSV04.combineProof y π) p.2, hπ p.2⟩

/-! ## Size bounds for the Hadamard proof and random tape -/

/-- **The Hadamard proof fits the terminal's proof-length bound.**

The proof is two Hadamard tables, one on `GF(2)^{K+gates}` for the assignment and one on
`GF(2)^{(K+gates)²}` for its tensor square, so `2^{K+gates} + 2^{(K+gates)²}` entries; this fits
inside a *single* table on `GF(2)^{(K+gates+1)²}`, the hypothesis `h` here (the two may equally be
laid out as one table on `GF(2)^{QuadraticIndex}`, of `2^{(K+gates)+(K+gates)²}` entries, also
inside it). Together with the explicit input's own `K` symbols this is below
`2^{cP·(K+gates+1)²}` for every `cP ≥ 2`. -/
theorem proofLen_le_pow_of_hadamardLayout {K gates cP pl : ℕ} (hcP : 2 ≤ cP)
    (h : pl ≤ 2 ^ ((K + gates + 1) ^ 2)) :
    K + pl ≤ 2 ^ (cP * (K + gates + 1) ^ 2) := by
  have hKle : K ≤ (K + gates + 1) ^ 2 := by
    calc K ≤ K + gates + 1 := by omega
      _ ≤ (K + gates + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hKlt : K < 2 ^ ((K + gates + 1) ^ 2) := lt_of_le_of_lt hKle (Nat.lt_two_pow_self)
  have hone : 1 ≤ (K + gates + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hexp : (K + gates + 1) ^ 2 + 1 ≤ cP * (K + gates + 1) ^ 2 :=
    calc (K + gates + 1) ^ 2 + 1 ≤ (K + gates + 1) ^ 2 + (K + gates + 1) ^ 2 :=
          Nat.add_le_add_left hone _
      _ = 2 * (K + gates + 1) ^ 2 := (two_mul _).symm
      _ ≤ cP * (K + gates + 1) ^ 2 := Nat.mul_le_mul_right _ hcP
  calc K + pl ≤ 2 * 2 ^ ((K + gates + 1) ^ 2) := by omega
    _ = 2 ^ ((K + gates + 1) ^ 2 + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (cP * (K + gates + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp

/-- **The Hadamard random tape fits the terminal's randomness bound, when `1/K ≤ δ`.**

The tape splits into an *algebraic* part (the linearity and tensor-consistency samples,
`Θ((K+gates)²)` bits, recorded here with the slack factor `2^{cH·(K+gates+1)²}`) and one sample of
`cH·(K+gates+1)` bits per input-consistency block (a coordinate in `Fin K` and a self-correcting
offset in `GF(2)^{K+gates}`, with slack). When `1/K ≤ δ` the number of blocks is at most
`K ≤ K+gates+1` (`ceil_one_div_le_of_one_div_card_le`), so the second factor is itself below
`2^{cH·(K+gates+1)²}` and the whole tape below `2^{2cH·(K+gates+1)²}`.

For `δ < 1/K` the bound fails for the construction run at `δ` itself (`⌈1/δ⌉` is unbounded while
the bound is not), which is why `pcppVerifierOfMaxProximity` is needed. -/
theorem randCard_le_pow_of_hadamardLayout {K gates cH cP card : ℕ} {δ : ℝ} (hK : 0 < K)
    (hδ : 1 / (K : ℝ) ≤ δ) (hcP : 2 * cH ≤ cP)
    (h : card ≤ 2 ^ (cH * (K + gates + 1) ^ 2)
        * (2 ^ (cH * (K + gates + 1))) ^ ⌈(1 : ℝ) / δ⌉₊) :
    card ≤ 2 ^ (cP * (K + gates + 1) ^ 2) := by
  have hceil : ⌈(1 : ℝ) / δ⌉₊ ≤ K + gates + 1 :=
    (ceil_one_div_le_of_one_div_card_le hK hδ).trans (by omega)
  have e2 : (2 ^ (cH * (K + gates + 1))) ^ ⌈(1 : ℝ) / δ⌉₊
      ≤ 2 ^ (cH * (K + gates + 1) ^ 2) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc cH * (K + gates + 1) * ⌈(1 : ℝ) / δ⌉₊
        ≤ cH * (K + gates + 1) * (K + gates + 1) := Nat.mul_le_mul_left _ hceil
      _ = cH * (K + gates + 1) ^ 2 := by ring
  calc card ≤ 2 ^ (cH * (K + gates + 1) ^ 2)
        * (2 ^ (cH * (K + gates + 1))) ^ ⌈(1 : ℝ) / δ⌉₊ := h
    _ ≤ 2 ^ (cH * (K + gates + 1) ^ 2) * 2 ^ (cH * (K + gates + 1) ^ 2) :=
        Nat.mul_le_mul_left _ e2
    _ = 2 ^ (2 * (cH * (K + gates + 1) ^ 2)) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (cP * (K + gates + 1) ^ 2) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc 2 * (cH * (K + gates + 1) ^ 2) = 2 * cH * (K + gates + 1) ^ 2 := by ring
          _ ≤ cP * (K + gates + 1) ^ 2 := Nat.mul_le_mul_right _ hcP

/-! ## The Hadamard PCP of proximity, and the transfer to arbitrary proximity

`PCP.BGHSV05.exists_hadamardCircuitInputPCPP_dense` is the construction itself, for `0 < K` and
`1/K ≤ δ ≤ 1`: a single Hadamard table on `Codes.Hadamard.QuadraticIndex (Fin (K+gates))`, twenty
rounds of the algebraic block, and `4⌈1/δ⌉` input-consistency blocks each costing only a
coordinate in `Fin K` and a linear shift in `GF(2)^{K+gates}`.

This section reduces `exists_hadamardCircuitInputPCPP` to it, in the four steps listed in the
module docstring. -/


/-- **The Hadamard PCP of proximity for a circuit family, read on the circuit's input wires.**

There are constants `cH, cP, c₀, k > 0` such that for every `K`, `gates` and `0 < δ ≤ 1` there are
a proof length `pl` and a randomness space, with `K + pl` and the number of random strings both
at most `2^{cP·(K+gates+1)²}`, with the
following property: for every family `Cf` of circuits with `K + gates` variables whose input
languages are all nonempty, there is a PCPP verifier for `circuitInputLanguage Cf` at proximity
`δ`, with `cH·⌈1/δ⌉` queries and soundness error `1/2`, whose local decision predicate is a
conjunction of at most `c₀·q` checks of arity `k` and whose local accepting sets are nonempty.

The sizes are chosen before the circuit family, as the terminal verifier needs: they depend on
`K`, `gates` and `δ` only. The proof derives this from `exists_hadamardCircuitInputPCPP_dense` by
handling `K = 0`, the transfer from the truncated proximity `max δ (1/K)` to `δ`, the widening of
the query count to exactly `cH·⌈1/δ⌉`, and the two size bounds. -/
theorem exists_hadamardCircuitInputPCPP :
    ∃ cH cP c₀ k : ℕ, 0 < cH ∧ 0 < cP ∧ 0 < c₀ ∧ 0 < k ∧
      ∀ (K gates : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∃ (pl : ℕ) (Rand : Type) (randFintype : Fintype Rand) (_ : Nonempty Rand),
          K + pl ≤ 2 ^ (cP * (K + gates + 1) ^ 2) ∧
          @Fintype.card Rand randFintype ≤ 2 ^ (cP * (K + gates + 1) ^ 2) ∧
          ∀ (X : Type) (Cf : X → PCP.Circuit K),
            (∀ x, (Cf x).numVars = K + gates) →
            (∀ x : X, ∃ y : PCP.BGHSV04.ImplicitInput K 1, circuitInputLanguage Cf x y) →
              ∃ V : PCP.BGHSV04.PCPPVerifier X K pl 1 (cH * ⌈(1 : ℝ) / δ⌉₊) Rand
                  (circuitInputLanguage Cf) δ (1 / 2),
                BoundedArityLocalPredicate c₀ k V ∧
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V) := by
  classical
  obtain ⟨cH, c₀, k, hcH, hc₀, hk, hkcH, H⟩ := exists_hadamardCircuitInputPCPP_dense
  refine ⟨cH, 2 * cH + 2, c₀, k, hcH, by omega, hc₀, hk, ?_⟩
  intro K gates δ hδ0 hδ1
  have hceil1 : 1 ≤ ⌈(1 : ℝ) / δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hkq : k ≤ cH * ⌈(1 : ℝ) / δ⌉₊ :=
    hkcH.trans (Nat.le_mul_of_pos_right cH hceil1)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · -- The empty implicit input: no word is `δ`-far from an inhabited language, so the
    -- always-accepting verifier is sound vacuously.
    subst hK
    refine ⟨1, Unit, inferInstance, ⟨()⟩, ?_, ?_, ?_⟩
    · simpa using Nat.one_le_two_pow
    · simpa using Nat.one_le_two_pow
    · intro X Cf _hnum hinh
      have hvac : ∀ (x : X) (y : PCP.BGHSV04.ImplicitInput 0 1),
          PCP.BGHSV04.IsFarFromLanguage (circuitInputLanguage Cf) x y δ → False := by
        intro x y hfar
        obtain ⟨y', hy'⟩ := hinh x
        have hge := hfar y' hy'
        have hz : RobustLTC.relativeDistance y y' = 0 := by
          simp [RobustLTC.relativeDistance]
        rw [hz] at hge
        linarith
      refine ⟨{ toQueryVerifier :=
                  { query := fun _ _ _ => ⟨0, by omega⟩
                    acceptLocal := fun _ _ _ => True
                    validProof := fun _ _ => True }
                completeness := fun _ _ _ => ⟨fun _ => 0, fun _ => trivial⟩
                soundness := fun x y hfar _ => (hvac x y hfar).elim }, ?_, ?_⟩
      · exact ⟨0, fun _ _ _ => true, fun _ _ => Fin.castLE hkq, Nat.zero_le _,
          fun _ _ a b hab => Fin.ext (by simpa using congrArg Fin.val hab),
          fun _ _ => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => trivial⟩⟩
      · exact fun _ => ⟨fun _ => 0, trivial⟩
  · have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hmaxK : 1 / (K : ℝ) ≤ max δ (1 / (K : ℝ)) := le_max_right _ _
    have hmax1 : max δ (1 / (K : ℝ)) ≤ 1 := by
      refine max_le hδ1 ?_
      rw [div_le_one hKR]
      exact_mod_cast hK
    obtain ⟨pl, q, Rand, rf, rne, hpl, hcard, hqle, hVs⟩ :=
      H K gates (max δ (1 / (K : ℝ))) hK hmaxK hmax1
    have hceilmono : ⌈(1 : ℝ) / max δ (1 / (K : ℝ))⌉₊ ≤ ⌈(1 : ℝ) / δ⌉₊ :=
      Nat.ceil_mono (one_div_le_one_div_of_le hδ0 (le_max_left _ _))
    refine ⟨pl, Rand, rf, rne, ?_, ?_, ?_⟩
    · exact proofLen_le_pow_of_hadamardLayout (by omega) hpl
    · exact randCard_le_pow_of_hadamardLayout hK hmaxK (by omega) hcard
    · intro X Cf hnum hinh
      obtain ⟨V, hba⟩ := hVs X Cf hnum hinh
      have hqle' : q ≤ cH * ⌈(1 : ℝ) / δ⌉₊ :=
        hqle.trans (Nat.mul_le_mul_left cH hceilmono)
      have hne : 0 < K + pl := by omega
      refine ⟨pcppVerifierOfMaxProximity
          (Short.PCPPVerifier.padQuery V (cH * ⌈(1 : ℝ) / δ⌉₊) hqle' hne) hδ0,
        boundedArityLocalPredicate_padQuery hba hqle' hne, ?_⟩
      exact langInhabited_of_completeness _ hinh

end

end
end PCP.BGHSV05
