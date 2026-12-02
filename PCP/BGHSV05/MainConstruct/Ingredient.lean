import PCP.BGHSV05.MainConstruct.Presented
import PCP.BGHSV05.Theorem26.RepetitionCircuitValue
import PCP.BGHSV05.Theorem26.BudgetChain

/-!
# The Main Construct as one level of the composition chain

`PCP.BGHSV05.MainConstruct.Presented` proves Theorem 3.1 of [BGHSV04a] (Ben-Sasson, Goldreich,
Harsha, Sudan, Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*; the
Main Construct, a robust PCPP for Circuit Value) together with a circuit for the verifier's own
local predicate, inside the paper's decision budget. This module combines it with the
Circuit-Value transports of `PCP.BGHSV05.Theorem26.CircuitValueTransport` and
`PCP.BGHSV05.Theorem26.RepetitionCircuitValue`, run at a general gate budget, and proves

> a language on `bound` bits arriving with a decision circuit inside `decisionBudget cIn bound`
> has, at proximity `δ₂`, a `PresentedRobustVerifierSpec` at soundness error `γ` and robustness
> `κ·(1-γ)·δ₂/c₀`.

This is one level of the composition chain `PCP.BGHSV05.RobustInnerFamily` used in Stage I of the
proof of Theorem 3.3 of [BGHSV04a], with the same budget constant `cIn` in hypothesis and
conclusion, so the conclusion supplies the next level's hypothesis.

## The two transports, at a general budget

`exists_restrict_presentedRobustVerifierSpec` and `exists_repRestrict_presentedRobustVerifierSpec`
state their conclusion as a `PresentedRobustVerifierSpec` whose budget constant is the *padding*
constant. That identifies two independent constants: the gate-budget ratio the presentation charges
(here the universal `c₀` of `exists_repLift_linearCircuitPresented`) and the decision-circuit budget
of the verifier's own predicate (here the Main Construct's `cIn`). The variants below keep them
apart by returning the verifier, its robustness and its budgeted decision presentation as a plain
triple.

## The parameters of one level

`RobustInnerFamily` is indexed by the composition level, so at level `i` the ingredient's proof
length, query count and randomness exponent may be chosen once `i` and the statement size `bound`
are known; they only have to be uniform in the *language*. `exists_mainConstruct_levelParams`
supplies exactly that, and `PCP.BGHSV05.exists_robustInnerFamily_of_levelParams` assembles the
family from it. (The parameters cannot be fixed uniformly over an interval of proximity
parameters: they would have to be chosen before `δ₂`, and the Main Construct's width is
`poly(1/δ)`, since its Lemma 2.11 walk length carries a `1/δ²`.)

This requires moving the existential over the parameters outward:
`exists_mainConstruct_budgetChainLevel` has its `∃ proofLen queryCount …` *inside* `∀ X' L'`.
`exists_mainConstruct_budgetChainLevel_uniform` and `…_powTwoRand_uniform` move it out, using that
the canonical pad `c₀·decisionBudget cIn bound - decisionBudget cIn bound` and the randomness
exponent of `exists_padRandToPowTwo_presented_uniform` depend on `bound` and `η` alone.

## Side conditions

`exists_mainConstruct_levelParams` carries Theorem 3.1's three arithmetic side conditions at the
presented instance. The size hypothesis fails below `(γ·δ₂)^{-4}`
(`generalMainConstruct_size_hypothesis_false_of_small`), so a family covering *every* `bound` has to
switch to another ingredient, such as `exists_readAll_presentedRobustVerifierSpec`, below that
threshold; see the docstring of `PCP.BGHSV05.exists_theorem26_chainIngredients`.
-/

namespace PCP.BGHSV05
section

noncomputable section

variable {X' : Type} {K n pad proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]

/-! ## The Circuit-Value restriction at a general budget -/

/-- The budgeted variant of `restrict_decisionPresented`. -/
theorem restrict_decisionPresentedWithin {B : ℕ → ℕ} {X : Type}
    {Lbig : PCP.BGHSV04.PairLanguage X (K + pad) 1} {δ s δ' : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X (K + pad) proofLen 1 queryCount Rand Lbig δ s)
    (f : X' → X) (L' : PCP.BGHSV04.PairLanguage X' K 1)
    (hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ 1), Lbig (f x') (Fin.append y t))
    (hfar : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ' →
        PCP.BGHSV04.IsFarFromLanguage Lbig (f x') (Fin.append y t) δ)
    (h : DecisionPresentedWithin B V) :
    DecisionPresentedWithin B (restrictPCPPVerifier V f L' hcomp hfar) :=
  h.comp fun p : X' × Rand => (f p.1, p.2)

/-- **A robust Circuit-Value PCPP at a presented instance, read back at a general decision budget.**

`exists_restrict_presentedRobustVerifierSpec` with the decision circuit kept in the budget it
arrived in, instead of being repackaged at the padding constant. -/
theorem exists_restrict_budgetVerifier {B : ℕ → ℕ} {cIn : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (P : CircuitPresentation X' K (K + pad) L') (hK : 0 < K) (hgc : K + pad ≤ cIn * K)
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (K + pad)) (K + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (K + pad)) (δ₂ / cIn) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K (pad + proofLen) 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ 1),
        PCP.BGHSV04.circuitValueLanguage (K + pad)
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) :=
    fun x' y hy => ⟨fun _ => 0, circuitPresentation_pad_mem P x' y _ hy⟩
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage (K + pad))
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) (δ₂ / cIn) :=
    fun x' y t hy => circuitPresentation_pad_far P hK hgc x' y t hδ₂ hy
  exact ⟨restrictPCPPVerifier V _ L' hcomp hfarH,
    restrictPCPPVerifier_robustSoundnessProb V _ L' hcomp hfarH hrob,
    restrict_decisionPresentedWithin V _ L' hcomp hfarH hdec⟩

/-- **`exists_restrict_budgetVerifier` with Lemma 2.11's `hlocal` carried.**

`restrictPCPPVerifier`'s local predicate is `fun x' R w => V.acceptLocal (f x') R w`: the
restriction moves the padding block out of the implicit input and relabels the explicit input, and
changes neither the query count nor the local accepting sets. So `LangInhabited` is preserved and
the query count is unchanged. -/
theorem exists_restrict_budgetVerifier_inhabited {B : ℕ → ℕ} {cIn : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (P : CircuitPresentation X' K (K + pad) L') (hK : 0 < K) (hgc : K + pad ≤ cIn * K)
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (K + pad)) (K + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (K + pad)) (δ₂ / cIn) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V)
    (hne : LangInhabited (PCP.BGHSV04.compositionInnerLang V)) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K (pad + proofLen) 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W ∧
        LangInhabited (PCP.BGHSV04.compositionInnerLang W) := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      ∃ t : Fin pad → Fin (2 ^ 1),
        PCP.BGHSV04.circuitValueLanguage (K + pad)
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) :=
    fun x' y hy => ⟨fun _ => 0, circuitPresentation_pad_mem P x' y _ hy⟩
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1) (t : Fin pad → Fin (2 ^ 1)),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage (K + pad))
          (P.toCircuitValueInput (Nat.le_add_right K pad) x') (Fin.append y t) (δ₂ / cIn) :=
    fun x' y t hy => circuitPresentation_pad_far P hK hgc x' y t hδ₂ hy
  exact ⟨restrictPCPPVerifier V _ L' hcomp hfarH,
    restrictPCPPVerifier_robustSoundnessProb V _ L' hcomp hfarH hrob,
    restrict_decisionPresentedWithin V _ L' hcomp hfarH hdec,
    fun p => hne (P.toCircuitValueInput (Nat.le_add_right K pad) p.1, p.2)⟩

/-! ## The repetition-code restriction at a general budget -/

/-- **A robust PCPP for the repetition-coded language, read back at a general decision budget.** -/
theorem exists_repRestrict_budgetVerifier {B : ℕ → ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n) {δ₂ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X' n proofLen 1 queryCount Rand (repLift n L') δ₂ s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K proofLen 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      repLift n L' x' (repEncode y) := fun x' y hy => repLift_repEncode x' y hy
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (repLift n L') x' (repEncode y) δ₂ :=
    fun _ _ hy => isFarFromLanguage_repLift hK hKn hdvd hy
  exact ⟨repRestrictPCPPVerifier hK V id L' hcomp hfarH,
    repRestrictPCPPVerifier_robustSoundnessProb hK V id L' hcomp hfarH hrob,
    repRestrict_decisionPresented hK V id L' hcomp hfarH hdec⟩

/-- **`exists_repRestrict_budgetVerifier` with Lemma 2.11's `hlocal` carried.**

`repRestrictPCPPVerifier` only relabels the queries that land in the implicit-input block; the query
count, the randomness and the local predicate are the original ones, so `LangInhabited` transports
by the identity and the step costs the query bound nothing. -/
theorem exists_repRestrict_budgetVerifier_inhabited {B : ℕ → ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n) {δ₂ s ρ : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X' n proofLen 1 queryCount Rand (repLift n L') δ₂ s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V)
    (hne : LangInhabited (PCP.BGHSV04.compositionInnerLang V)) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K proofLen 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W ∧
        LangInhabited (PCP.BGHSV04.compositionInnerLang W) := by
  have hcomp : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1), L' x' y →
      repLift n L' x' (repEncode y) := fun x' y hy => repLift_repEncode x' y hy
  have hfarH : ∀ (x' : X') (y : PCP.BGHSV04.ImplicitInput K 1),
      PCP.BGHSV04.IsFarFromLanguage L' x' y δ₂ →
        PCP.BGHSV04.IsFarFromLanguage (repLift n L') x' (repEncode y) δ₂ :=
    fun _ _ hy => isFarFromLanguage_repLift hK hKn hdvd hy
  exact ⟨repRestrictPCPPVerifier hK V id L' hcomp hfarH,
    repRestrictPCPPVerifier_robustSoundnessProb hK V id L' hcomp hfarH hrob,
    repRestrict_decisionPresented hK V id L' hcomp hfarH hdec,
    fun p => hne p⟩

/-- **One composition level of the repetition construction at a general decision budget.**

The budgeted variant of `exists_repetition_presentedRobustVerifierSpec`: the `K`-bit word is
repetition-coded onto the `n` coordinates (no loss, `K ∣ n`), the coded language is presented as
Circuit Value on `n + pad ≤ c₀·n` coordinates (loss `1/c₀`), and the Circuit-Value verifier is read
back through both presentations with robustness, query count, randomness carrier and decision
budget unchanged. -/
theorem exists_repetition_budgetVerifier {B : ℕ → ℕ} {c₀ : ℕ} {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n) (hgc : n + pad ≤ c₀ * n)
    (P : CircuitPresentation X' n (n + pad) (repLift n L'))
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (n + pad)) (n + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (n + pad)) (δ₂ / c₀) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K (pad + proofLen) 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W := by
  obtain ⟨W, hWrob, hWdec⟩ :=
    exists_restrict_budgetVerifier P (lt_of_lt_of_le hK hKn) hgc hδ₂ V hrob hdec
  exact exists_repRestrict_budgetVerifier hK hKn hdvd W hWrob hWdec

/-- **`exists_repetition_budgetVerifier` with Lemma 2.11's `hlocal` carried.**

Neither half of the repetition construction changes the query count or the local accepting sets:
the repetition code is read back by relabelling queries, and the Circuit-Value presentation is read
back by relabelling the explicit input. So the query count and the inhabitedness of the local
accepting sets are both preserved. -/
theorem exists_repetition_budgetVerifier_inhabited {B : ℕ → ℕ} {c₀ : ℕ}
    {L' : PCP.BGHSV04.PairLanguage X' K 1}
    (hK : 0 < K) (hKn : K ≤ n) (hdvd : K ∣ n) (hgc : n + pad ≤ c₀ * n)
    (P : CircuitPresentation X' n (n + pad) (repLift n L'))
    {δ₂ s ρ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (V : PCP.BGHSV04.PCPPVerifier (PCP.BGHSV04.CircuitValueInput (n + pad)) (n + pad) proofLen 1 queryCount
      Rand (PCP.BGHSV04.circuitValueLanguage (n + pad)) (δ₂ / c₀) s)
    (hrob : V.RobustSoundnessProb ρ s) (hdec : DecisionPresentedWithin B V)
    (hne : LangInhabited (PCP.BGHSV04.compositionInnerLang V)) :
    ∃ W : PCP.BGHSV04.PCPPVerifier X' K (pad + proofLen) 1 queryCount Rand L' δ₂ s,
      W.RobustSoundnessProb ρ s ∧ DecisionPresentedWithin B W ∧
        LangInhabited (PCP.BGHSV04.compositionInnerLang W) := by
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_restrict_budgetVerifier_inhabited P (lt_of_lt_of_le hK hKn) hgc hδ₂ V hrob hdec hne
  exact exists_repRestrict_budgetVerifier_inhabited hK hKn hdvd W hWrob hWdec hWne

/-! ## The decision budget is a repetition length -/

/-- The decision budget is a multiple of the statement length, so the repetition code onto it is
exactly distance-preserving. -/
theorem dvd_decisionBudget (c K : ℕ) : K ∣ decisionBudget c K :=
  ⟨c * logFactor K ^ 4, by simp only [decisionBudget]; ring⟩

theorem decisionBudget_pos {c K : ℕ} (hc : 0 < c) (hK : 0 < K) : 0 < decisionBudget c K :=
  Nat.mul_pos (Nat.mul_pos hc hK) (Nat.pow_pos (logFactor_pos K))

theorem le_decisionBudget_self {c K : ℕ} (hc : 0 < c) : K ≤ decisionBudget c K :=
  le_trans (Nat.le_mul_of_pos_left K hc) (le_decisionBudget c K)

/-! ## The query bound one chain level inherits from Theorem 3.1 -/

/-- **The query-complexity conclusion of Theorem 3.1 of [BGHSV04a], read at one chain level.**

`exists_generalMainConstructFixedPresented` bounds its query count `q` by
`q^m < Cst^m · (2^m · (5·(3N+19)))` at the instance size `N`, the `m`-th-root bound of Theorem
3.1's query clause. One chain level runs it at the canonical presented size
`N = c₀·decisionBudget cIn bound` and the diluted proximity parameter `δ₂/c₀`, so this is the cap
the level's query count obeys.

Neither of the two steps after the Main Construct changes it: the repetition/Circuit-Value
read-back (`exists_repetition_budgetVerifier_inhabited`) leaves the query count alone, and the
randomness padding (`exists_padRandToPowTwo_presented_uniform`) multiplies the *randomness* carrier,
not the query count. -/
def mainConstructLevelQueryCap (c c₀ cIn m bound : ℕ) (γ δ₂ : ℝ) : ℕ :=
  PCP.BGHSV04.generalMainConstructFixedQueryConstant c m (c₀ * decisionBudget cIn bound) γ
      (δ₂ / (c₀ : ℝ)) ^ m *
    (2 ^ m * (5 * (3 * (c₀ * decisionBudget cIn bound) + 19)))

/-! ## One chain level, from the Main Construct -/

set_option maxHeartbeats 1000000 in
/-- **One level of the Stage I composition chain, realized by the Main Construct.**

A language on `bound` bits that arrives with a decision circuit inside `decisionBudget cIn bound` is
repetition-coded onto exactly that many coordinates (`dvd_decisionBudget`, so no distance is lost),
presented as Circuit Value at the canonical gate budget `c₀·decisionBudget cIn bound`
(`exists_repLift_linearCircuitPresented` and `exists_canonicalPad`, proximity loss the universal
`1/c₀`), handed to `exists_generalMainConstructFixedPresented`, and read back by
`exists_repetition_budgetVerifier`. The Main Construct's own decision circuit is unchanged by the
read-back, so the resulting verifier is again presented inside `decisionBudget cIn` of *its* query
count. The constant is the same on both sides, so the conclusion discharges the next level's
hypothesis.

The retention factor is `κ·(1-γ)/c₀`, with `κ = spielmanRobustFactorLowerBound`: `(1-γ)` from
Theorem 3.1, `κ` from the physical block code, `1/c₀` from the presentation. All three are
universal constants, which `PCP.BGHSV05.BudgetRobustInnerFamily` leaves free.

The three arithmetic side conditions are Theorem 3.1's own, at the presented instance size. -/
theorem exists_mainConstruct_budgetChainLevel :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
            DecisionComplexityPresented cIn X' bound L' →
              ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
                Nonempty (PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1) := by
  obtain ⟨c, cIn, hc, hcIn, hmain⟩ := exists_generalMainConstructFixedPresented
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize X' L' hpres
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  have hlin : LinearCircuitPresented c₀ X' (decisionBudget cIn bound)
      (repLift (decisionBudget cIn bound) L') :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨pad, hpad, ⟨P⟩⟩ := exists_canonicalPad hNpos hlin
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, _hq, V, hrob, hdec, _hinh⟩ :=
    hmain (decisionBudget cIn bound + pad) m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1
      (by rw [hpad]; exact hsize) hcap
  obtain ⟨W, hWrob, hWdec⟩ :=
    exists_repetition_budgetVerifier hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) P hδ₂0.le V hrob hdec
  exact ⟨pad + proofLen, queryCount, Rand, randFin, randNe, ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩⟩⟩

set_option maxHeartbeats 1000000 in
/-- **The same chain level, keeping Theorem 3.1's query bound and Lemma 2.11's `hlocal`.**

`exists_mainConstruct_budgetChainLevel` discards both: it never mentions the query bound
`exists_generalMainConstructFixedPresented` proves, so no upper bound on the level's query count —
and hence none on `d i bound` — reaches the chain, and it hides its verifier behind `Nonempty`, so
the nonemptiness of the local accepting sets is lost too. This variant keeps both.

Both are free at this step. The Main Construct's own bound is `q^m < Cst^m·(2^m·(5·(3N+19)))` at
`N = c₀·decisionBudget cIn bound`, which is `mainConstructLevelQueryCap`; the repetition and
Circuit-Value read-backs preserve the query count exactly
(`exists_repetition_budgetVerifier_inhabited`), because `dvd_decisionBudget` makes the repetition
code distance-preserving and the Circuit-Value restriction only relabels. -/
theorem exists_mainConstruct_budgetChainLevel_capped :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
            DecisionComplexityPresented cIn X' bound L' →
              ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
                queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn, hc, hcIn, hmain⟩ := exists_generalMainConstructFixedPresented
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize X' L' hpres
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  have hlin : LinearCircuitPresented c₀ X' (decisionBudget cIn bound)
      (repLift (decisionBudget cIn bound) L') :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨pad, hpad, ⟨P⟩⟩ := exists_canonicalPad hNpos hlin
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hq, V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + pad) m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1
      (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) P hδ₂0.le V hrob hdec hinh
  exact ⟨pad + proofLen, queryCount, Rand, randFin, randNe, hq, ⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **The same chain level, on the randomness carrier `Fin (2 ^ r)` the chain fixes.**

`PCP.BGHSV05.RobustInnerFamily` pins the ingredient's randomness carrier at `Fin (2 ^ rIn bound)`,
because `chainRand` adds exponents, while every Main Construct ships an existentially quantified
carrier whose cardinality carries the odd factor `2503^{24r}` of the base field `ZMod 2503`
(`exists_padRandToPowTwo`). `exists_padRandToPowTwo_presented` closes that mismatch: the padded
verifier keeps its robustness, its query count and — by `padRand_decisionPresented` — its decision
circuit, at soundness error `(1+η)·γ` for any `η > 0`. A chain wanting soundness error `γ` builds
at `γ/2` and pads with `η = 1`. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
            DecisionComplexityPresented cIn X' bound L' →
              ∃ proofLen queryCount r : ℕ,
                Nonempty (PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                  (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                  (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ := exists_mainConstruct_budgetChainLevel
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize X' L' hpres
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, ⟨W⟩⟩ :=
    hlevel bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize X' L' hpres
  obtain ⟨r, hr⟩ := exists_padRandToPowTwo_presented W η hη
  exact ⟨proofLen, queryCount, r, hr⟩

/-! ## The same level, with the parameters chosen before the language

`PCP.BGHSV05.RobustInnerFamily` asks for `ℓIn i bound`, `d i bound` and `rIn i bound`: functions of
the level and the statement size alone, uniform in the language `L'` the ingredient is applied to.
The two theorems above put their `∃ proofLen queryCount …` *inside* `∀ X' L'`, which is weaker than
what their proofs give: every parameter they produce comes from
`exists_generalMainConstructFixedPresented` at the instance size `c₀·decisionBudget cIn bound`, and
the canonical pad is `c₀·decisionBudget cIn bound - decisionBudget cIn bound`; neither mentions
`L'`. The versions below move the existential outward, which is the form the level-indexed family
requires. -/

/-- **One chain level, with proof length, query count and randomness carrier chosen before the
language.** The hoisted form of `exists_mainConstruct_budgetChainLevel`. -/
theorem exists_mainConstruct_budgetChainLevel_uniform :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                Nonempty (PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1) := by
  obtain ⟨c, cIn, hc, hcIn, hmain⟩ := exists_generalMainConstructFixedPresented
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, _hq, V, hrob, hdec, _hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec⟩ :=
    exists_repetition_budgetVerifier hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob hdec
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩⟩

/-- **The hoisted chain level, keeping Theorem 3.1's query bound and Lemma 2.11's `hlocal`.**

The hoisted variant of `exists_mainConstruct_budgetChainLevel_capped`. The query bound is uniform
in the language: `mainConstructLevelQueryCap` mentions only `bound`, `m`, `γ` and `δ₂`, and
the query count it caps comes from `exists_generalMainConstructFixedPresented` at the instance size
`c₀·decisionBudget cIn bound`, which does not mention `L'` either. That is what lets a bound on
`d i bound` reach `PCP.BGHSV05.InhabitedRobustInnerFamily`. -/
theorem exists_mainConstruct_budgetChainLevel_capped_uniform :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn, hc, hcIn, hmain⟩ := exists_generalMainConstructFixedPresented
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hq, V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, hq, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob hdec hinh
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **The hoisted chain level on the carrier `Fin (2 ^ r)` the family fixes.**

`exists_padRandToPowTwo_presented_uniform` supplies the randomness exponent before the language, so
all four parameters — proof length, query count, randomness exponent, and the soundness error
`(1+η)·γ` — are functions of `bound`, `m`, `δ₂`, `γ` and `η` alone. This is the form
`PCP.BGHSV05.exists_robustInnerFamily_of_levelParams` needs at one level. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_uniform :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ proofLen queryCount r : ℕ,
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                Nonempty (PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                  (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                  (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ := exists_mainConstruct_budgetChainLevel_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hspec⟩ :=
    hlevel bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform Rand η hη cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  exact ⟨proofLen, queryCount, r, fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩

/-- **The hoisted power-of-two-randomness level, with the query bound and `hlocal` kept.**

The randomness padding costs the query bound *nothing*: `padRandPCPPVerifier` replaces the coin, not
the queries — its query map is `fun x R' => V.query x (padMap Rand M R')` at the same query count —
so the same `queryCount` that Theorem 3.1 bounded is the one the family records as `d i bound`. It
costs the inhabitedness nothing either, by
`exists_padRandToPowTwo_presented_uniform_inhabited`. The only price is the soundness error, which
rises from `γ` to `(1+η)·γ`. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ proofLen queryCount r : ℕ,
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                  (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                  (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_capped_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hq, hspec⟩ :=
    hlevel bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited Rand η hη cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  exact ⟨proofLen, queryCount, r, hq, fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩

/-! ## Stage I's proof-length invariant, and the positivity it needs -/

/-- **The hoisted chain level, with the query count known to be positive.**

The variant of `exists_mainConstruct_budgetChainLevel_capped_uniform` that also reports
`0 < queryCount`, which `exists_generalMainConstructFixedPresented_pos` proves outright from
`generalBaseTiledPackagedQueryCount_pos` and the repetition transport preserves (it changes the
proof length and the statement size, never the query count).

BGHSV04a Stage I needs it: the proof-length invariant is `K + ℓ ≤ 2^r · d`, whose right-hand side
collapses to `0` at `d = 0`. -/
theorem exists_mainConstruct_budgetChainLevel_capped_uniform_pos :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
            0 < queryCount ∧
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn, hc, hcIn, hmain⟩ := exists_generalMainConstructFixedPresented_pos
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, hq, V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, hqpos, hq, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob hdec hinh
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **The proof-length invariant of Stage I of [BGHSV04a], for the Main-Construct level.**

`chainProofLen_le_pow_mul_chainQuery` needs `x + ℓIn i x ≤ 2 ^ rIn i x · d i x` from each level:
the statement plus the proof must fit inside the oracle positions the verifier can address. This
theorem supplies it without any new hypothesis.

The Main Construct gives no bound on its proof length here
(`PCP.BGHSV04.exists_generalMainConstructFixed` mentions `proofLen` only as a type index), and the
bound cannot be obtained by compressing the proof to the positions queried: a
`PCP.BGHSV04.PCPPVerifier` reads `Fin (K + proofLen)`, and its proximity guarantee is measured on
the `Fin K` input block, which cannot be compressed.

The argument runs through the randomness instead. The density condition the padding must meet,
`|Rand| / 2^r ≤ η`, is monotone in `r` (`card_div_two_pow_le_of_padRandExponent_le`), so the
padding exponent may be raised at no cost in soundness, robustness, query count or circuit budget.
Raising it to `⌈log₂(bound + proofLen)⌉`, the number of bits a verifier needs to *address* its own
oracle, makes `bound + proofLen ≤ 2 ^ r` true by construction, and `0 < queryCount` then gives the
invariant in the form Stage I uses.

The cost is in randomness only: `r` is `max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉`
rather than the first argument alone. A verifier addressing `bound + proofLen` oracle positions
needs `log₂(bound + proofLen)` coins in any case, so the *randomness* clause of Theorem 2.6 of
[BGHSV05] (*Short PCPs Verifiable in Polylogarithmic Time*) then requires a proof-length (and
carrier-cardinality) bound for Theorem 3.1; the sized variants below supply it. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ proofLen queryCount r : ℕ,
            0 < queryCount ∧
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            bound + proofLen ≤ 2 ^ r * queryCount ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                  (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                  (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_capped_uniform_pos
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, hq, hspec⟩ :=
    hlevel bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, _hrle, hrfloor, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited_floor Rand η hη
      (Nat.clog 2 (bound + proofLen)) cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  refine ⟨proofLen, queryCount, r, hqpos, hq, ?_,
    fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩
  calc bound + proofLen ≤ 2 ^ Nat.clog 2 (bound + proofLen) :=
        Nat.le_pow_clog (by norm_num) _
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hrfloor
    _ ≤ 2 ^ r * queryCount := Nat.le_mul_of_pos_right _ hqpos

/-! ## The parameters of one level of `RobustInnerFamily` -/

/-- **The robustness retained by one Main-Construct level**, `κ·(1-γ)/c₀`: the Main Construct's own
`1-γ`, the physical block code's `κ = spielmanRobustFactorLowerBound`, and the repetition
presentation's `1/c₀`. All three are universal constants, which is why
`PCP.BGHSV05.RobustInnerFamily` leaves the retention factor `θ` free. -/
def mainConstructRetention (c₀ : ℕ) (γ : ℝ) : ℝ :=
  PCP.BGHSV04.spielmanRobustFactorLowerBound * (1 - γ) / (c₀ : ℝ)

theorem mainConstructRetention_pos {c₀ : ℕ} {γ : ℝ} (hc₀ : 0 < c₀) (hγ1 : γ < 1) :
    0 < mainConstructRetention c₀ γ := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  exact div_pos (mul_pos PCP.BGHSV04.spielmanRobustFactorLowerBound_pos (by linarith)) hc₀R

theorem mainConstructRetention_le_one {c₀ : ℕ} {γ : ℝ} (hc₀ : 0 < c₀) (hγ0 : 0 ≤ γ) :
    mainConstructRetention c₀ γ ≤ 1 := by
  have hc₀R : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast hc₀
  have hκ0 : 0 < PCP.BGHSV04.spielmanRobustFactorLowerBound := PCP.BGHSV04.spielmanRobustFactorLowerBound_pos
  have hκ1 : PCP.BGHSV04.spielmanRobustFactorLowerBound ≤ 1 := PCP.BGHSV04.spielmanRobustFactorLowerBound_le_one
  rw [mainConstructRetention, div_le_one (by linarith)]
  nlinarith

/-- The Main Construct's per-level robustness, written as one factor of `θ` off the proximity
parameter it was given. -/
theorem spielman_mul_eq_retention_mul {c₀ : ℕ} (hc₀ : 0 < c₀) (γ δ₂ : ℝ) :
    PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ * δ₂ := by
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  rw [mainConstructRetention]
  field_simp

/-- **One level of the level-indexed chain ingredient, from the Main Construct.**

This is the statement `PCP.BGHSV05.exists_robustInnerFamily_of_levelParams` uses: at level `i` the
proximity parameter is the single value `θ^i·ρ₀`, the produced robustness is `θ^(i+1)·ρ₀`, and the
proof length, query count and randomness exponent are chosen *after* `i` and `bound` are known but
*before* the language — which is exactly the order of quantifiers the level-indexed
`PCP.BGHSV05.RobustInnerFamily` asks for.  They could not be chosen uniformly over an interval of
proximity parameters, since the Main Construct's Lemma 2.11 walk length carries a `1/δ²`.

The soundness error is `2·γ` because the randomness padding costs a factor `1 + η` and this takes
`η = 1`; a chain wanting per-level soundness `γ` runs this at `γ/2`.

The three remaining hypotheses are Theorem 3.1's own arithmetic side conditions at the presented
instance, and they are what fails for small `bound`: the size hypothesis fails below
`(γ·δ₂)^{-4}` (`generalMainConstruct_size_hypothesis_false_of_small`), which is why the family
must switch to `exists_readAll_presentedRobustVerifierSpec` there. -/
theorem exists_mainConstruct_levelParams :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
                (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4 →
          ∃ pl qc r : ℕ, ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
            DecisionComplexityPresented cIn X' bound L' →
              Nonempty (PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m i hbound hm γ ρ₀ hγ0 hγ1 hρ₀ hδhalf hcap hsize
  have hθ : 0 < mainConstructRetention c₀ γ :=
    mainConstructRetention_pos hc₀ (by linarith)
  have hδ₂0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ :=
    mul_pos (pow_pos hθ i) hρ₀
  obtain ⟨pl, qc, r, hspec⟩ :=
    hlevel bound m hbound hm (mainConstructRetention c₀ γ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1
      one_pos hδhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hρ : PCP.BGHSV04.spielmanRobustFactorLowerBound *
        ((1 - γ) * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ ^ (i + 1) * ρ₀ := by
    rw [spielman_mul_eq_retention_mul hc₀]
    ring
  rw [hs, hρ] at hspec
  exact ⟨pl, qc, r, hspec⟩

/-- **The level parameters, with Theorem 3.1's query bound and Lemma 2.11's `hlocal` kept.**

The variant of `exists_mainConstruct_levelParams` used across the small-`bound` threshold. It keeps
two facts that `exists_mainConstruct_levelParams` does not state:

* `qc ^ m < mainConstructLevelQueryCap …`: Theorem 3.1's query-complexity conclusion at the
  level's presented instance. Since `qc` is the family's `d i bound` at a Main-Construct level, this
  is what bounds `d i bound` in `PCP.BGHSV05.InhabitedRobustInnerFamily`, and hence what the five
  accounting clauses of Theorem 2.6 rely on.
* `LangInhabited (compositionInnerLang V)`: Lemma 2.11's `hlocal`, which the chain's terminal
  read-everything ingredient needs and which, by `not_robustSoundnessProb_of_acceptLocal_empty`,
  does not follow from robust soundness alone.

Both are preserved by the steps after the Main Construct: the repetition and Circuit-Value
read-backs preserve the query count exactly, and the randomness padding multiplies the randomness
carrier rather than the query count. -/
theorem exists_mainConstruct_levelParams_capped :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
                (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4 →
          ∃ pl qc r : ℕ,
            qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m i hbound hm γ ρ₀ hγ0 hγ1 hρ₀ hδhalf hcap hsize
  have hθ : 0 < mainConstructRetention c₀ γ :=
    mainConstructRetention_pos hc₀ (by linarith)
  have hδ₂0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ :=
    mul_pos (pow_pos hθ i) hρ₀
  obtain ⟨pl, qc, r, hq, hspec⟩ :=
    hlevel bound m hbound hm (mainConstructRetention c₀ γ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1
      one_pos hδhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hρ : PCP.BGHSV04.spielmanRobustFactorLowerBound *
        ((1 - γ) * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ ^ (i + 1) * ρ₀ := by
    rw [spielman_mul_eq_retention_mul hc₀]
    ring
  rw [hs, hρ] at hspec
  exact ⟨pl, qc, r, hq, hspec⟩

/-- **The level parameters, with Stage I's proof-length invariant and the query positivity.**

`exists_mainConstruct_levelParams_capped` plus the two clauses that BGHSV04a Stage I's
`chainProofLen_le_pow_mul_chainQuery` needs:

* `0 < qc`: from `generalBaseTiledPackagedQueryCount_pos`, via
  `exists_generalMainConstructFixedPresented_pos`;
* `bound + pl ≤ 2 ^ r · qc`: the statement plus the proof fit inside the oracle positions the
  verifier addresses. It is obtained by *raising* the randomness padding exponent to
  `⌈log₂(bound + pl)⌉`, which the density condition permits at no cost; see
  `exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform`. -/
theorem exists_mainConstruct_levelParams_addressable :
    ∃ c c₀ cIn : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
                (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4 →
          ∃ pl qc r : ℕ,
            0 < qc ∧
            qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) ∧
            bound + pl ≤ 2 ^ r * qc ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, hc, hc₀, hcIn, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform
  refine ⟨c, c₀, cIn, hc, hc₀, hcIn, ?_⟩
  intro bound m i hbound hm γ ρ₀ hγ0 hγ1 hρ₀ hδhalf hcap hsize
  have hθ : 0 < mainConstructRetention c₀ γ :=
    mainConstructRetention_pos hc₀ (by linarith)
  have hδ₂0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ :=
    mul_pos (pow_pos hθ i) hρ₀
  obtain ⟨pl, qc, r, hqpos, hq, haddr, hspec⟩ :=
    hlevel bound m hbound hm (mainConstructRetention c₀ γ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1
      one_pos hδhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hρ : PCP.BGHSV04.spielmanRobustFactorLowerBound *
        ((1 - γ) * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ ^ (i + 1) * ρ₀ := by
    rw [spielman_mul_eq_retention_mul hc₀]
    ring
  rw [hs, hρ] at hspec
  exact ⟨pl, qc, r, hqpos, hq, haddr, hspec⟩

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

noncomputable section

/-! ## The randomness one chain level charges

`exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform` above already *proves* a
bound on its randomness exponent — `exists_padRandToPowTwo_presented_uniform_inhabited_floor`
returns `r ≤ max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉` — but does not state it.
With `|Rand|` and `proofLen` bounded by
`PCP.BGHSV05.exists_generalMainConstructFixedPresentedSized_pos`, the variants below keep that
clause and make the exponent explicit. -/

/-- **The randomness exponent one Main-Construct chain level charges**, at statement size `bound`,
level proximity `δ₂` and padding slack `η`.

The two arguments of the `max` are the two things the padded verifier's coins must pay for: the
density condition `|Rand| / 2^r ≤ η` against the Main Construct's own random tape, and the
addressing of its own oracle, `bound + proofLen` positions. -/
def mainConstructLevelRandExponent (B₀ c c₀ cIn m bound : ℕ) (γ δ₂ η : ℝ) : ℕ :=
  max
    (padRandExponent
      (presentedMainConstructRandBound B₀ c m (c₀ * decisionBudget cIn bound) γ
        (δ₂ / (c₀ : ℝ))) η)
    (Nat.clog 2
      (c₀ * decisionBudget cIn bound +
        PCP.BGHSV04.mainConstructFixedSizeBound c m (c₀ * decisionBudget cIn bound) γ (δ₂ / (c₀ : ℝ))))

set_option maxHeartbeats 1000000 in
/-- **The hoisted chain level, with the proof length and the random tape bounded.**

`exists_mainConstruct_budgetChainLevel_capped_uniform_pos` with the two clauses Theorem 2.6's
randomness accounting needs, both supplied by `exists_generalMainConstructFixedPresentedSized_pos`:

* `bound + proofLen ≤ c₀·decisionBudget cIn bound + mainConstructFixedSizeBound …` — the statement
  plus the level's proof, majorized by the presented instance size plus Theorem 3.1's own proof
  length.  The level's proof is the canonical Circuit-Value pad `c₀·N - N` followed by the Main
  Construct's, and the pad plus the statement is at most `c₀·N`;
* `|Rand| ≤ presentedMainConstructRandBound …` — Theorem 3.1's random tape, base tape times Lemma
  2.11's walk factor.

Neither post-Main-Construct step touches either: the repetition/Circuit-Value read-back changes the
proof length by the pad alone and leaves the randomness carrier as it is. -/
theorem exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized :
    ∃ c c₀ cIn B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (randFintype : Fintype Rand)
              (_ : Nonempty Rand),
            0 < queryCount ∧
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            bound + proofLen ≤
              c₀ * decisionBudget cIn bound +
                PCP.BGHSV04.mainConstructFixedSizeBound c m (c₀ * decisionBudget cIn bound) γ
                  (δ₂ / (c₀ : ℝ)) ∧
            @Fintype.card Rand randFintype ≤
              presentedMainConstructRandBound B₀ c m (c₀ * decisionBudget cIn bound) γ
                (δ₂ / (c₀ : ℝ)) ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                  δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn, B₀, hc, hcIn, hB₀, hmain⟩ :=
    exists_generalMainConstructFixedPresentedSized_pos
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, ?_⟩
  intro bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcIn hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcIn
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, -, hproofLen, hrandcard, hq,
      V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq hproofLen hrandcard
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, hqpos, hq, by omega, hrandcard, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob hdec hinh
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **The chain level on the `Fin (2 ^ r)` carrier, with `r` itself bounded.**

The sized variant of `exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform`.  The
padding exponent it produces already satisfies
`r ≤ max (padRandExponent |Rand| η) ⌈log₂(bound + proofLen)⌉`; with the two size clauses of
`exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized` that becomes the explicit
`mainConstructLevelRandExponent`. -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized :
    ∃ c c₀ cIn B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
        ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
          δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
          ∃ proofLen queryCount r : ℕ,
            0 < queryCount ∧
            queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
            bound + proofLen ≤ 2 ^ r * queryCount ∧
            r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ δ₂ η ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                  (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                  (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                    ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_capped_uniform_pos_sized
  refine ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, ?_⟩
  intro bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hqpos, hq, haddr, hrandcard, hspec⟩ :=
    hlevel bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, hrle, hrfloor, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited_floor Rand η hη
      (Nat.clog 2 (bound + proofLen)) cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  refine ⟨proofLen, queryCount, r, hqpos, hq, ?_, ?_,
    fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩
  · calc bound + proofLen ≤ 2 ^ Nat.clog 2 (bound + proofLen) :=
          Nat.le_pow_clog (by norm_num) _
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hrfloor
      _ ≤ 2 ^ r * queryCount := Nat.le_mul_of_pos_right _ hqpos
  · refine hrle.trans (max_le_max (padRandExponent_mono hrandcard η) ?_)
    exact Nat.clog_mono_right _ haddr

/-- **The level parameters, with Stage I's proof-length invariant and an explicit randomness
exponent.**

`exists_mainConstruct_levelParams_addressable` with the clause
`r ≤ mainConstructLevelRandExponent …`. Theorem 2.6's randomness accounting needs this:
`chainRand` sums the per-level `rIn`, so it needs a function of the level and size bounding each
summand, and this supplies one at a Main-Construct level. -/
theorem exists_mainConstruct_levelParams_addressable_sized :
    ∃ c c₀ cIn B₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn ∧ 0 < B₀ ∧
      ∀ (bound m i : ℕ), 0 < bound → 2 ≤ m →
        ∀ (γ ρ₀ : ℝ), 0 < γ → γ < 1 / 2 → 0 < ρ₀ →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) < 1 / 2 →
          (mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ) ≤ γ / (c : ℝ) →
          Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) /
                (γ * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ))) ^ 4 →
          ∃ pl qc r : ℕ,
            0 < qc ∧
            qc ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) ∧
            bound + pl ≤ 2 ^ r * qc ∧
            r ≤ mainConstructLevelRandExponent B₀ c c₀ cIn m bound γ
              (mainConstructRetention c₀ γ ^ i * ρ₀) 1 ∧
            ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
              DecisionComplexityPresented cIn X' bound L' →
                ∃ V : PresentedRobustVerifierSpec cIn X' bound pl qc (Fin (2 ^ r)) L'
                  (mainConstructRetention c₀ γ ^ i * ρ₀) (2 * γ)
                  (mainConstructRetention c₀ γ ^ (i + 1) * ρ₀) 1 1,
                  LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_powTwoRand_addressable_uniform_sized
  refine ⟨c, c₀, cIn, B₀, hc, hc₀, hcIn, hB₀, ?_⟩
  intro bound m i hbound hm γ ρ₀ hγ0 hγ1 hρ₀ hδhalf hcap hsize
  have hθ : 0 < mainConstructRetention c₀ γ :=
    mainConstructRetention_pos hc₀ (by linarith)
  have hδ₂0 : 0 < mainConstructRetention c₀ γ ^ i * ρ₀ :=
    mul_pos (pow_pos hθ i) hρ₀
  obtain ⟨pl, qc, r, hqpos, hq, haddr, hrand, hspec⟩ :=
    hlevel bound m hbound hm (mainConstructRetention c₀ γ ^ i * ρ₀) γ 1 hδ₂0 hγ0 hγ1
      one_pos hδhalf hcap hsize
  have hs : (1 + (1 : ℝ)) * γ = 2 * γ := by ring
  have hρ : PCP.BGHSV04.spielmanRobustFactorLowerBound *
        ((1 - γ) * ((mainConstructRetention c₀ γ ^ i * ρ₀) / (c₀ : ℝ)))
      = mainConstructRetention c₀ γ ^ (i + 1) * ρ₀ := by
    rw [spielman_mul_eq_retention_mul hc₀]
    ring
  rw [hs, hρ] at hspec
  exact ⟨pl, qc, r, hqpos, hq, haddr, hrand, hspec⟩

end

end
end PCP.BGHSV05

namespace PCP.BGHSV05
section

noncomputable section

/-! ## One chain level at *any* decision-budget constant above its own

`exists_mainConstruct_budgetChainLevel_capped_uniform` and its variants are stated at the single
budget constant `cIn` that `PCP.BGHSV05.exists_generalMainConstructFixedPresented` produces, which
is stricter than the construction needs. The constant enters a Main-Construct level in three places,
and none of them fixes it:

* the *hypothesis* `DecisionComplexityPresented cIn X' bound L'` is used only through
  `gates ≤ decisionBudget cIn bound`, which is passed to the Circuit-Value presentation at that
  size; the presentation, the repetition read-back and Theorem 3.1 all work at whatever size they
  are given;
* the *size hypothesis* and the *query cap* are stated at `decisionBudget cIn bound` and are
  therefore parameters of the statement, not constraints on `cIn`;
* the *conclusion* `DecisionPresentedWithin (decisionBudget cIn)` is the one place `cIn` is
  produced, and it is monotone (`DecisionPresentedWithin.monoConst`), so it can be weakened to any
  larger constant.

Hence the level statement holds uniformly for every `cIn ≥ cIn₀`. This discharges the numeric
side condition `c₁ ≤ cIn` of the terminal ingredient used below the small-`bound` threshold: a
family mixing the two ingredients may be run at `cIn = max cIn₀ c₁`, where both are available. The
`_budget` variants below state this. -/

/-- The decision-complexity budget is monotone in its constant. -/
theorem decisionBudget_mono_const {c c' : ℕ} (h : c ≤ c') (K : ℕ) :
    decisionBudget c K ≤ decisionBudget c' K :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- A verifier presented within one decision budget is presented within every larger one. -/
theorem DecisionPresentedWithin.monoConst {c c' : ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : DecisionPresentedWithin (decisionBudget c) V) (hc : c ≤ c') :
    DecisionPresentedWithin (decisionBudget c') V :=
  CircuitPresentedWithin.mono h (decisionBudget_mono_const hc queryCount)

/-- **`exists_mainConstruct_budgetChainLevel_capped_uniform`, uniformly in the budget constant.** -/
theorem exists_mainConstruct_budgetChainLevel_capped_uniform_budget :
    ∃ c c₀ cIn₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
          ∀ (δ₂ γ : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 →
            δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
                Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
            ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand) (_ : Nonempty Rand),
              queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount Rand L'
                    δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                      ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, cIn₀, hc, hcIn₀, hmain⟩ := exists_generalMainConstructFixedPresented
  obtain ⟨c₀, hc₀, hbridge⟩ := exists_repLift_linearCircuitPresented
  refine ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, ?_⟩
  intro cIn hcIn bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  have hcInpos : 0 < cIn := lt_of_lt_of_le hcIn₀ hcIn
  have hNpos : 0 < decisionBudget cIn bound := decisionBudget_pos hcInpos hbound
  have hboundN : bound ≤ decisionBudget cIn bound := le_decisionBudget_self hcInpos
  have hNc₀ : decisionBudget cIn bound ≤ c₀ * decisionBudget cIn bound :=
    Nat.le_mul_of_pos_left _ hc₀
  have hpad : decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound)
      = c₀ * decisionBudget cIn bound := by omega
  have hc₀R : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc₀
  have hδ0 : 0 < δ₂ / (c₀ : ℝ) := div_pos hδ₂0 hc₀R
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hq, V, hrob, hdec, hinh⟩ :=
    hmain (decisionBudget cIn bound + (c₀ * decisionBudget cIn bound - decisionBudget cIn bound))
      m (by omega) hm (δ₂ / (c₀ : ℝ)) γ hδ0 hδhalf hγ0 hγ1 (by rw [hpad]; exact hsize) hcap
  rw [hpad] at hq
  refine ⟨(c₀ * decisionBudget cIn bound - decisionBudget cIn bound) + proofLen, queryCount,
    Rand, randFin, randNe, hq, ?_⟩
  intro X' L' hpres
  obtain ⟨gates, hbg, hgN, hP⟩ := hpres
  obtain ⟨gates', hNg', hg'c, ⟨P0⟩⟩ :=
    hbridge X' bound (decisionBudget cIn bound) gates L' hbound hbg hgN hP
  obtain ⟨W, hWrob, hWdec, hWne⟩ :=
    exists_repetition_budgetVerifier_inhabited hbound hboundN (dvd_decisionBudget cIn bound)
      (le_of_eq hpad) (P0.padGates hNpos (by omega)) hδ₂0.le V hrob
      (hdec.monoConst hcIn) hinh
  exact ⟨⟨⟨⟨W⟩, hWrob⟩, hWdec⟩, hWne⟩

/-- **`exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform`, uniformly in the budget
constant.** -/
theorem exists_mainConstruct_budgetChainLevel_powTwoRand_capped_uniform_budget :
    ∃ c c₀ cIn₀ : ℕ, 0 < c ∧ 0 < c₀ ∧ 0 < cIn₀ ∧
      ∀ cIn : ℕ, cIn₀ ≤ cIn →
        ∀ (bound m : ℕ), 0 < bound → 2 ≤ m →
          ∀ (δ₂ γ η : ℝ), 0 < δ₂ → 0 < γ → γ < 1 / 2 → 0 < η →
            δ₂ / (c₀ : ℝ) < 1 / 2 → δ₂ / (c₀ : ℝ) ≤ γ / (c : ℝ) →
            Real.rpow ((c₀ * decisionBudget cIn bound : ℕ) : ℝ) (1 / (m : ℝ)) ≥
                Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * (δ₂ / (c₀ : ℝ))) ^ 4 →
            ∃ proofLen queryCount r : ℕ,
              queryCount ^ m < mainConstructLevelQueryCap c c₀ cIn m bound γ δ₂ ∧
              ∀ (X' : Type) (L' : PCP.BGHSV04.PairLanguage X' bound 1),
                DecisionComplexityPresented cIn X' bound L' →
                  ∃ V : PresentedRobustVerifierSpec cIn X' bound proofLen queryCount
                    (Fin (2 ^ r)) L' δ₂ ((1 + η) * γ)
                    (PCP.BGHSV04.spielmanRobustFactorLowerBound *
                      ((1 - γ) * (δ₂ / (c₀ : ℝ)))) 1 1,
                    LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, hlevel⟩ :=
    exists_mainConstruct_budgetChainLevel_capped_uniform_budget
  refine ⟨c, c₀, cIn₀, hc, hc₀, hcIn₀, ?_⟩
  intro cIn hcIn bound m hbound hm δ₂ γ η hδ₂0 hγ0 hγ1 hη hδhalf hcap hsize
  obtain ⟨proofLen, queryCount, Rand, randFin, randNe, hq, hspec⟩ :=
    hlevel cIn hcIn bound m hbound hm δ₂ γ hδ₂0 hγ0 hγ1 hδhalf hcap hsize
  obtain ⟨r, hr⟩ :=
    exists_padRandToPowTwo_presented_uniform_inhabited Rand η hη cIn bound proofLen queryCount 1 1
      δ₂ γ (PCP.BGHSV04.spielmanRobustFactorLowerBound * ((1 - γ) * (δ₂ / (c₀ : ℝ))))
  exact ⟨proofLen, queryCount, r, hq, fun X' L' hpres => hr X' L' (hspec X' L' hpres)⟩

end

end
end PCP.BGHSV05
