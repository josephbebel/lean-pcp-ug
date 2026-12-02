import PCP.BGHSV04.Basic

/-!
# Circuit presentations of binary pair languages

In Stage I of the proof of Theorem 3.3 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*, the inner verifier is never
applied to an abstract predicate: it is applied to the outer verifier's **decision circuit**. This
module defines the data recording such a circuit, and proves that it is preserved by the
operations of the composition chain, so that it carries over from one level to the next.

## Why the circuit is needed

`PCP.BGHSV04.circuitValueLanguage n` constrains only the circuit's `k` input coordinates out of its
`n` gate slots, so presenting a language as Circuit Value dilutes relative distance by exactly
`k/n` (`PCP.BGHSV04.relativeDistance_padBinaryInput`). For a *generic* predicate on `k` bits the
only available circuit is the DNF, with `n ≥ 2^k·(k+2)`, and at proximity `≤ k/n` the size hypothesis
of the Main Construct is unsatisfiable
(`PCP.BGHSV05.generalMainConstruct_size_hypothesis_false_of_dilutedProximity`). The dilution is
harmless exactly when the input wires are a constant fraction of the gate budget, i.e. when the
language comes *with a linear-size decision circuit*; `isFarFromLanguage_toCircuitValueInput` and
`one_div_le_div_of_le_mul` below make that quantitative.

## Main definitions

* `CircuitPresentation X K gates L`: for each explicit input, a straight-line circuit on exactly
  the `K` implicit-input coordinates, with a uniform gate budget, deciding `L`.
* `LinearCircuitPresented c X K L`: such a presentation with `gates ≤ c·K`.
* `CircuitPresentation.toCircuitValueInput` and `isFarFromLanguage_toCircuitValueInput`: the
  distance-preserving presentation as a Circuit Value instance.
* `DecisionPresented c V`: the verifier's own local decision predicate, viewed as the pair
  language `PCP.BGHSV04.compositionInnerLang V` to which composition applies the inner verifier,
  is linearly circuit-presented. This property is preserved along the chain:
  `DecisionPresented.composed` and `DecisionPresented.reindexRand`.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## Circuit presentations -/

/-- A **circuit presentation** of a binary pair language `L`: for every explicit input `x`, a
straight-line circuit whose `K` input wires are the coordinates of the implicit input, in order,
and which accepts exactly the members of `L x`.

The gate budget `gates` is uniform in `x`; `PCP.Circuit`'s `numVars` counts input wires *plus*
gates, whence the `K + gates`. -/
structure CircuitPresentation (X : Type) (K gates : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1) where
  /-- The decision circuit attached to each explicit input. -/
  circuit : X → PCP.Circuit K
  /-- The gate budget is `gates`, uniformly in the explicit input. -/
  numVars_eq : ∀ x, (circuit x).numVars = K + gates
  /-- The circuit decides the language, reading the implicit input verbatim. -/
  decides : ∀ (x : X) (y : PCP.BGHSV04.ImplicitInput K 1),
    L x y ↔ (circuit x).satByInput fun i => decide (y i = 1)

/-- Precomposing the explicit input of a circuit presentation.

This is the only transport the composition chain needs: every level's decision language is the
previous level's decision language read at a relabelled explicit input, and the circuit does not
change at all. -/
def CircuitPresentation.comp {X X' : Type} {K gates : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (P : CircuitPresentation X K gates L) (f : X' → X) :
    CircuitPresentation X' K gates (fun x' => L (f x')) where
  circuit := fun x' => P.circuit (f x')
  numVars_eq := fun x' => P.numVars_eq (f x')
  decides := fun x' => P.decides (f x')

/-- **The language is decided by circuits of size linear in the implicit-input length.**

The bound `gates ≤ c·K` keeps the dilution factor `K/gates` of the Circuit Value presentation
bounded below by `1/c`. The bound `K ≤ gates` is the shape `PCP.BGHSV04.CircuitValueInput` asks for
(the gate budget is also the implicit-input length there). -/
def LinearCircuitPresented (c : ℕ) (X : Type) (K : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1) : Prop :=
  ∃ gates : ℕ, K ≤ gates ∧ gates ≤ c * K ∧ Nonempty (CircuitPresentation X K gates L)

/-- `LinearCircuitPresented` transports along a relabelling of the explicit input. -/
theorem LinearCircuitPresented.comp {c : ℕ} {X X' : Type} {K : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (h : LinearCircuitPresented c X K L) (f : X' → X) :
    LinearCircuitPresented c X' K (fun x' => L (f x')) := by
  obtain ⟨gates, hKg, hgc, ⟨P⟩⟩ := h
  exact ⟨gates, hKg, hgc, ⟨P.comp f⟩⟩

/-! ## Presentations inside an arbitrary gate budget

`LinearCircuitPresented` is stronger than Theorem 3.1 of *Robust PCPs of Proximity, Shorter PCPs
and Applications to Coding* asks for. The paper's conclusion is *decision complexity*
`n^{1/m}·poly(log n, 1/δ)`, "which also upper-bounds the query complexity" (quoted in
`PCP.BGHSV04.General.QueryComplexity`): the decision circuit may be a `poly(log n)` factor larger
than the query complexity, not only a constant factor. The predicates here allow an arbitrary gate
budget `B`; `LinearCircuitPresented c` is the instance `B = fun K => c*K`, definitionally
(`linearCircuitPresented_iff_within`). -/

/-- **A circuit presentation inside the gate budget `B`.**

`B` is a function of the implicit-input length, so a single predicate covers both the linear budget
`c·K` and the decision-complexity budget `decisionBudget c K = c·K·(log₂(K+1)+1)⁴`. -/
def CircuitPresentedWithin (B : ℕ → ℕ) (X : Type) (K : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1) : Prop :=
  ∃ gates : ℕ, K ≤ gates ∧ gates ≤ B K ∧ Nonempty (CircuitPresentation X K gates L)

/-- `LinearCircuitPresented c` is the budgeted predicate at the linear budget, on the nose. -/
theorem linearCircuitPresented_iff_within (c : ℕ) {X : Type} {K : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} :
    LinearCircuitPresented c X K L ↔ CircuitPresentedWithin (fun K => c * K) X K L := Iff.rfl

/-- A budgeted presentation transports along a relabelling of the explicit input. -/
theorem CircuitPresentedWithin.comp {B : ℕ → ℕ} {X X' : Type} {K : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (h : CircuitPresentedWithin B X K L) (f : X' → X) :
    CircuitPresentedWithin B X' K (fun x' => L (f x')) := by
  obtain ⟨gates, hKg, hgB, ⟨P⟩⟩ := h
  exact ⟨gates, hKg, hgB, ⟨P.comp f⟩⟩

/-- Enlarging the budget weakens the predicate. -/
theorem CircuitPresentedWithin.mono {B B' : ℕ → ℕ} {X : Type} {K : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (h : CircuitPresentedWithin B X K L) (hB : B K ≤ B' K) :
    CircuitPresentedWithin B' X K L := by
  obtain ⟨gates, hKg, hgB, hP⟩ := h
  exact ⟨gates, hKg, hgB.trans hB, hP⟩

/-! ## The decision-complexity budget -/

/-- `log₂(K+1) + 1` (floor logarithm), the number of binary digits of `K + 1`. This is the
`log n` of the paper's `poly(log n, 1/δ)`. -/
def logFactor (K : ℕ) : ℕ := Nat.log 2 (K + 1) + 1

theorem logFactor_pos (K : ℕ) : 0 < logFactor K := Nat.succ_pos _

/-- **The decision-complexity budget `c·K·(log₂(K+1)+1)⁴`.**

Theorem 2.6 requires a fixed polynomial in the logarithmic parameters and does not prescribe its
degree. The exponent `4` matches the Boolean circuit size of the conversion from the monomial
basis to the novel polynomial basis, which is used by the interpolation circuit and by the
encoded-line presentation. `CircuitPresentedWithin` is stated for a general `B`, so the transport lemmas do not
depend on this exponent. -/
def decisionBudget (c K : ℕ) : ℕ := c * K * logFactor K ^ 4

theorem le_decisionBudget (c K : ℕ) : c * K ≤ decisionBudget c K := by
  have h : 1 ≤ logFactor K ^ 4 := Nat.one_le_pow _ _ (logFactor_pos K)
  simpa [decisionBudget] using Nat.mul_le_mul_left (c * K) h

/-- **A language presented within the paper's decision-complexity budget**: it has a circuit
presentation with at most `decisionBudget c K` gates. -/
def DecisionComplexityPresented (c : ℕ) (X : Type) (K : ℕ) (L : PCP.BGHSV04.PairLanguage X K 1) : Prop :=
  CircuitPresentedWithin (decisionBudget c) X K L

/-- The linear budget is the stronger hypothesis. -/
theorem LinearCircuitPresented.toDecisionComplexity {c : ℕ} {X : Type} {K : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (h : LinearCircuitPresented c X K L) :
    DecisionComplexityPresented c X K L :=
  CircuitPresentedWithin.mono (linearCircuitPresented_iff_within c |>.1 h) (le_decisionBudget c K)

/-! ## Presenting the language as Circuit Value -/

/-- The Circuit Value instance a presentation attaches to an explicit input. -/
def CircuitPresentation.toCircuitValueInput {X : Type} {K gates : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : K ≤ gates)
    (x : X) : PCP.BGHSV04.CircuitValueInput gates :=
  ⟨⟨K, hK⟩, ⟨P.circuit x, P.numVars_eq x⟩⟩

/-- Membership in the presented Circuit Value instance is membership in `L` of the first `K`
coordinates. -/
theorem circuitValueLanguage_toCircuitValueInput {X : Type} {K gates : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : K ≤ gates)
    (x : X) (z : PCP.BGHSV04.ImplicitInput gates 1) :
    PCP.BGHSV04.circuitValueLanguage gates (P.toCircuitValueInput hK x) z ↔
      L x fun i => z (Fin.castLE hK i) :=
  (P.decides x fun i => z (Fin.castLE hK i)).symm

/-- The Boolean word of a satisfying assignment is in the language. -/
theorem mem_of_satByInput {X : Type} {K gates : ℕ} {L : PCP.BGHSV04.PairLanguage X K 1}
    (P : CircuitPresentation X K gates L) (x : X) (inp : Fin K → Bool)
    (hsat : (P.circuit x).satByInput inp) :
    L x fun i => if inp i then (1 : Fin (2 ^ 1)) else 0 := by
  refine (P.decides x _).2 ?_
  have hfun : (fun i => decide ((if inp i then (1 : Fin (2 ^ 1)) else 0) = 1)) = inp := by
    funext i
    cases inp i <;> simp
  rw [hfun]
  exact hsat

/-- **A circuit presentation preserves proximity up to the factor `K/gates`.**

If `y` is `δ`-far from `L x`, then any padding of `y` to `gates` coordinates is
`(K/gates)·δ`-far from `circuitValueLanguage gates` at the presented instance. This is
`PCP.BGHSV04.relativeDistance_padBinaryInput` read in the useful direction: the only way into the
language is to change the `K` input coordinates, and those are a `K/gates` fraction of the word. -/
theorem isFarFromLanguage_toCircuitValueInput {X : Type} {K gates : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : K ≤ gates)
    (hgates : 0 < gates) (x : X) (z : PCP.BGHSV04.ImplicitInput gates 1) {δ : ℝ}
    (hfar : PCP.BGHSV04.IsFarFromLanguage L x (fun i => z (Fin.castLE hK i)) δ) :
    PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage gates) (P.toCircuitValueInput hK x) z
      ((K : ℝ) / (gates : ℝ) * δ) := by
  rw [PCP.BGHSV04.isFarFrom_circuitValueLanguage_iff hgates]
  intro inp hsat
  have hrd : RobustLTC.relativeDistance z (PCP.BGHSV04.padBinaryInput z inp)
      = (K : ℝ) / (gates : ℝ) *
        RobustLTC.relativeDistance (fun i : Fin K => z (Fin.castLE hK i))
          (fun i => if inp i then 1 else 0) :=
    PCP.BGHSV04.relativeDistance_padBinaryInput hK z inp
  rw [hrd]
  have hmem := mem_of_satByInput P x inp hsat
  have hle := hfar _ hmem
  have hratio : (0 : ℝ) ≤ (K : ℝ) / (gates : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left hle hratio

/-- The dilution factor of a linear presentation is bounded below by `1/c`. -/
theorem one_div_le_div_of_le_mul {c K gates : ℕ} (hK : 0 < K) (hKg : K ≤ gates)
    (hgc : gates ≤ c * K) : (1 : ℝ) / (c : ℝ) ≤ (K : ℝ) / (gates : ℝ) := by
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · exfalso; rw [hc0, Nat.zero_mul] at hgc; omega
    · exact hc0
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hgR : (gates : ℝ) ≤ (c : ℝ) * (K : ℝ) := by exact_mod_cast hgc
  have hgR0 : (0 : ℝ) < (gates : ℝ) := by
    have : 0 < gates := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ hcR hgR0]
  linarith

/-- Being far from a language is monotone downwards in the proximity parameter. -/
theorem isFarFromLanguage_mono {X : Type} {K answerBits : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {x : X} {y : PCP.BGHSV04.ImplicitInput K answerBits}
    {δ δ' : ℝ} (h : PCP.BGHSV04.IsFarFromLanguage L x y δ) (hle : δ' ≤ δ) :
    PCP.BGHSV04.IsFarFromLanguage L x y δ' :=
  fun y' hy' => hle.trans (h y' hy')

/-- **A linear-size circuit presentation costs only the constant factor `1/c` of proximity.**

This is the exact contrast with
`PCP.BGHSV05.generalMainConstruct_size_hypothesis_false_of_dilutedProximity`, where the generic DNF
presentation costs the factor `K/n ≤ K/2^K` and thereby makes the Main Construct's size hypothesis
unsatisfiable at every `n`. -/
theorem isFarFromLanguage_toCircuitValueInput_div {c : ℕ} {X : Type} {K gates : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : 0 < K)
    (hKg : K ≤ gates) (hgc : gates ≤ c * K) (x : X) (z : PCP.BGHSV04.ImplicitInput gates 1) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hfar : PCP.BGHSV04.IsFarFromLanguage L x (fun i => z (Fin.castLE hKg i)) δ) :
    PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage gates) (P.toCircuitValueInput hKg x) z
      (δ / (c : ℝ)) := by
  have hgates : 0 < gates := lt_of_lt_of_le hK hKg
  have hbig := isFarFromLanguage_toCircuitValueInput P hKg hgates x z hfar
  refine isFarFromLanguage_mono hbig ?_
  have hratio := one_div_le_div_of_le_mul hK hKg hgc
  have hrw : δ / (c : ℝ) = (1 : ℝ) / (c : ℝ) * δ := by ring
  rw [hrw]
  exact mul_le_mul_of_nonneg_right hratio hδ

/-! ## Proximity at a general gate budget -/

/-- The dilution factor of a budgeted presentation is bounded below by `K/B`. -/
theorem div_budget_le_div_of_le {K gates B : ℕ} (hK : 0 < K) (hKg : K ≤ gates) (hgB : gates ≤ B) :
    (K : ℝ) / (B : ℝ) ≤ (K : ℝ) / (gates : ℝ) := by
  have hgR : (0 : ℝ) < (gates : ℝ) := by exact_mod_cast lt_of_lt_of_le hK hKg
  have hBR : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hK (hKg.trans hgB)
  exact div_le_div_of_nonneg_left (by positivity) hgR (by exact_mod_cast hgB)

/-- **A presentation inside the budget `B` costs the factor `K/B` of proximity.**

This is the general-budget form of `isFarFromLanguage_toCircuitValueInput_div`: at the linear budget
`B = c·K` the factor is the constant `1/c`, and at `decisionBudget c K` it is
`1/(c·(log₂(K+1)+1)⁴)` — a `polylog` loss rather than a constant one, which is exactly the price the
paper's decision-complexity conclusion permits the *presentation* to pay. -/
theorem isFarFromLanguage_toCircuitValueInput_budget {X : Type} {K gates B : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K 1} (P : CircuitPresentation X K gates L) (hK : 0 < K)
    (hKg : K ≤ gates) (hgB : gates ≤ B) (x : X) (z : PCP.BGHSV04.ImplicitInput gates 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hfar : PCP.BGHSV04.IsFarFromLanguage L x (fun i => z (Fin.castLE hKg i)) δ) :
    PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage gates) (P.toCircuitValueInput hKg x) z
      ((K : ℝ) / (B : ℝ) * δ) := by
  have hgates : 0 < gates := lt_of_lt_of_le hK hKg
  have hbig := isFarFromLanguage_toCircuitValueInput P hKg hgates x z hfar
  exact isFarFromLanguage_mono hbig
    (mul_le_mul_of_nonneg_right (div_budget_le_div_of_le hK hKg hgB) hδ)

/-- The decision-complexity budget's dilution factor, in closed form. -/
theorem div_decisionBudget_eq {c K : ℕ} (hK : 0 < K) (hc : 0 < c) :
    (K : ℝ) / (decisionBudget c K : ℝ) = 1 / ((c : ℝ) * (logFactor K : ℝ) ^ 4) := by
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hfR : (0 : ℝ) < (logFactor K : ℝ) := by exact_mod_cast logFactor_pos K
  rw [decisionBudget]
  push_cast
  field_simp

/-! ## The decision language of a verifier -/

/-- **The verifier's decision predicate is linearly circuit-presented.**

`PCP.BGHSV04.compositionInnerLang V` is exactly `V`'s local acceptance predicate, viewed as a pair
language whose explicit input is `(x, R)` and whose implicit input is the local view. It is the
language to which composition applies the inner verifier, so this is the circuit presentation
that composition asks of the outer verifier. -/
def DecisionPresented (c : ℕ) {X : Type} {K proofLen queryCount : ℕ} {Rand : Type} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s) : Prop :=
  LinearCircuitPresented c (X × Rand) queryCount (PCP.BGHSV04.compositionInnerLang V)

/-- Relabelling the randomness does not disturb the decision presentation. -/
theorem DecisionPresented.reindexRand {c : ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand Rand' : Type} [Fintype Rand] [Fintype Rand']
    {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    {V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s}
    (h : DecisionPresented c V) (e : Rand' ≃ Rand) :
    DecisionPresented c (V.reindexRand e) := by
  have h' := h.comp fun p : X × Rand' => (p.1, e p.2)
  exact h'

/-- **The composed verifier's decision presentation is the inner verifier's.**

`PCP.BGHSV04.compositionQueryVerifier`'s local predicate is literally
`fun x (R₁, R₂) ans => V₂.acceptLocal (x, R₁) R₂ ans`, so the composed decision language is the
inner one read at the relabelled explicit input `(x, (R₁, R₂)) ↦ ((x, R₁), R₂)`. This is what makes
the circuit datum reproduce itself down the composition chain. -/
theorem DecisionPresented.composed {c : ℕ} {X : Type} {K proofLen₁ q₁ : ℕ} {Rand₁ : Type}
    [Fintype Rand₁] [Nonempty Rand₁] {L : PCP.BGHSV04.PairLanguage X K 1} {δ₁ s₁ : ℝ}
    {Vout : PCP.BGHSV04.PCPPVerifier X K proofLen₁ 1 q₁ Rand₁ L δ₁ s₁}
    {ρ : ℝ} {hrobust : Vout.RobustSoundnessProb ρ s₁}
    {proofLen₂ q₂ : ℕ} {Rand₂ : Type} [Fintype Rand₂] {δ₂ s₂ : ℝ}
    {V2 : PCP.BGHSV04.PCPPVerifier (X × Rand₁) q₁ proofLen₂ 1 q₂ Rand₂
      (PCP.BGHSV04.compositionInnerLang Vout) δ₂ s₂}
    {hδ₂ : δ₂ ≤ ρ} {hs₂0 : 0 ≤ s₂} {hs₂1 : s₂ ≤ 1}
    (h : DecisionPresented c V2) :
    DecisionPresented c (PCP.BGHSV04.composedPCPPVerifier Vout hrobust V2 hδ₂ hs₂0 hs₂1) := by
  have h' := h.comp fun p : X × (Rand₁ × Rand₂) => ((p.1, p.2.1), p.2.2)
  exact h'

/-! ## Inhabited fibers -/

/-- A pair language every explicit input of which admits an accepting implicit input.

For the language a composition applies its inner verifier to — `PCP.BGHSV04.compositionInnerLang` of
the outer verifier — this says exactly that every local accepting set is nonempty. -/
def LangInhabited {X : Type} {K a : ℕ} (L : PCP.BGHSV04.PairLanguage X K a) : Prop :=
  ∀ x : X, ∃ y : PCP.BGHSV04.ImplicitInput K a, L x y

/-- Unfolding `LangInhabited` at a verifier's own decision language. -/
theorem langInhabited_compositionInnerLang_iff {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) :
    LangInhabited (PCP.BGHSV04.compositionInnerLang V) ↔
      ∀ (x : X) (R : Rand), ∃ w, V.toQueryVerifier.acceptLocal x R w :=
  ⟨fun h x R => h (x, R), fun h p => h p.1 p.2⟩

end

end
end PCP.BGHSV05
