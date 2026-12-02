import PCP.BGHSV05.Theorem26.ChainCore
import PCP.BGHSV05.Theorem26.CircuitValueTransport
import PCP.BGHSV05.Theorem26.RandPadding
import PCP.BGHSV04.MainConstruct.Assembly

/-!
# Transport lemmas for Theorem 2.6's robust verifier specifications

Theorem 2.6's composition chain (`PCP.BGHSV05.Theorem26.Composition`) takes robust verifier
specifications (`PCP.BGHSV05.RobustVerifierSpec`) at two places: as the chain's level-`0` outer
verifier (`hbase`) and as its per-level ingredient (`RobustInnerFamily`). Both are meant to come
from the §6.2 multivariate Basic-Verifier, whose construction is the open gap recorded in the `TODO`
of `exists_theorem26_chainIngredients`.

This module supplies the parameter-independent part: the elementary transport lemmas any
construction of that verifier is pushed through, the one robust verifier that can be written down
outright (the verifier that reads the whole implicit input), and two obstructions that determine
which presentations of the ingredient can work.

## Main results

* `le_distanceToCode` — the lower-bound companion of `PCP.RobustLTC.distanceToCode_le`, needed by
  every robustness proof (robustness is a *lower* bound on the local distance).
* `RobustVerifierSpec.weakenProximity`, `.weakenRobustness`, `.weakenSoundnessError` — the three
  monotonicity directions of `RobustVerifierSpec`. The Main Construct carries the hypothesis
  `δ ≤ γ/c`; the chain is brought inside that cap by lowering its *base robustness*
  (`RobustVerifierSpec.capRobustness`), not by raising a proximity parameter (see the docstring of
  `weakenProximity`).
* `RobustVerifierSpec.reindexRandOfCardEq` — the chain fixes the randomness carrier at
  `Fin (2 ^ r)`, every Main Construct returns an existential `Rand`, and the relabelling between
  them exists only when `Fintype.card Rand = 2 ^ r`: a non-bijective map does not preserve the
  uniform measure. For the general Main Construct this hypothesis is false, not merely unproved —
  its carrier's cardinality carries the odd factor `2503^{24r}`; see the
  module docstring of `PCP.BGHSV05.Theorem26.RandPadding`.
* `exists_padRandToPowTwo` — the replacement: the uniform measure on `Fin (2 ^ r)` pushes forward
  onto any `Rand` with density at most `1 + card Rand / 2^r`, so a robust verifier specification is
  presentable over `Fin (2 ^ r)` at soundness error `(1+η)·s` and unchanged robustness, for every
  `η > 0`.
* `padRand_decisionPresented` and `exists_padRandToPowTwo_presented` — the same padding, for a
  verifier that carries its own decision circuit: the padded verifier's local predicate is the
  original one read at `padMap`, so the circuit datum survives.
* `mainConstructProximityWindow` — the capped proximity window `[δmin, γ/c]` over which
  `PCP.BGHSV05.RobustInnerFamily` is quantified lies inside the Main Construct's own admissible
  window `0 < δ < 1/2`, `δ ≤ γ/c`.
* `generalMainConstruct_size_hypothesis_false_of_dilutedProximity` — the approach through
  `PCP.BGHSV04.exists_circuitValueInput_of_predicate` fails: presenting an arbitrary predicate on
  `k` bits as Circuit Value costs a factor `k/n ≤ k/2^k` of proximity, and at that proximity the
  size hypothesis `n^{1/m} ≥ m^{cm}/(γδ)^p` is unsatisfiable for every `m ≥ 1` and every `p ≥ 2` —
  so both the cube and the fourth power fail.
  `generalMainConstruct_size_hypothesis_false_of_small` is the same core at the other end: the
  Main Construct is inapplicable below `(γδ)^{-p}`, which is where the composition chain has to
  stop.
  `generalMainConstruct_size_hypothesis_of_le` is the positive counterpart: once the proximity
  parameter does not depend on the instance size — which is what a linear-size decision circuit
  gives, by `PCP.BGHSV05.isFarFromLanguage_toCircuitValueInput_div` — the size hypothesis is just
  "`n` above a constant".
* The companion module `PCP.BGHSV05.Theorem26.CircuitValueTransport` handles the other half of
  the Circuit-Value presentation: a robust PCPP for `circuitValueLanguage (K + pad)` at the
  presented instance is a robust PCPP for the presented language itself, with the same robustness,
  because the `pad` unconstrained coordinates move into the proof.
* `readAll_decisionPresented` and `exists_readAll_presentedRobustVerifierSpec` — the same terminal
  ingredient in the shape `PCP.BGHSV05.RobustInnerFamily` asks for: it takes the circuit
  presentation of the language it tests and returns one for its own decision predicate.
* `readAllPCPPVerifier` and `exists_readAll_robustVerifierSpec` — the verifier that queries every
  coordinate of the implicit input and accepts iff what it read is in the language. It is robustly
  sound at *every* robustness parameter strictly below its proximity parameter, at soundness error
  `0`, with zero randomness. This is BGHSV04a Stage I's terminal ingredient: once the composition
  chain has driven the statement size down to `O(1/ε)`, reading all of it is exactly what the
  paper's last level does.

## Implementation notes

No parameter skeleton for `exists_theorem26_basicIngredients` is given here. Its numeric functions
`q₀, r₀, ℓ₀, ℓIn, rIn, d` are outputs of the §6.2 construction and are determined by it.

## Two facts about the read-everything verifier

1. **Robustness alone is not the obstacle.** `exists_readAll_robustVerifierSpec` shows a robust PCPP
   with robustness `(1-γ)·δ` and soundness error `0` exists for *every* pair language whose
   explicit inputs all have at least one accepting implicit input — with query complexity `K`. So
   `RobustInnerFamily`'s robustness clause, taken in isolation, is not what makes Theorem 2.6 hard;
   what does is the same clause with query complexity `d bound ≪ bound`.
2. **Where the read-everything verifier falls short of `RobustInnerFamily`.** `RobustInnerFamily`
   is quantified at the statement length `bound` exactly — which is all
   `composeRobustVerifierSpecs` ever instantiates, at `K' = q₁ = bound` — so
   `exists_readAll_presentedRobustVerifierSpec` matches the required query count `d bound = bound`
   exactly, with no repeated queries and hence no loss of robustness. (A form quantified over
   `K' ≤ bound` would cost robustness: a verifier making `bound` queries into a shorter
   `K'`-coordinate input must repeat them, and at a general `K' < bound` the per-coordinate
   multiplicities differ by one, so the local view's relative distance can fall to roughly half the
   input's — more than the `(1-γ)` factor can absorb for small `γ`.) Two things still separate it
   from the ingredient. First, it reduces no queries at all. Second, it needs the nonemptiness side
   condition `hne`, and `LinearCircuitPresented` does not supply it: a presented circuit may be
   unsatisfiable, and then the accepting set is empty and `RobustLTC.distanceToCode` totalizes to
   `0`. That second shortfall is specific to this verifier —
   `PCP.BGHSV04.exists_generalMainConstructFixedCarrier` carries no satisfiability hypothesis on its
   `CircuitValueInput`, so a construction through the Main Construct does not need it.
-/

namespace PCP.BGHSV05
section

noncomputable section

/-! ## A lower bound for the distance to a code

`PCP.RobustLTC.distanceToCode_le` bounds the distance to a code from above by the distance to any
one codeword. Robustness statements need the opposite direction, and it needs the code to be
nonempty: `distanceToCode` is totalized to `0` on the empty code. -/

/-- If every codeword of a nonempty code is at relative distance at least `t` from `r`, then the
distance from `r` to the code is at least `t`.

The nonemptiness hypothesis is not decoration: `PCP.RobustLTC.distanceToCode` returns `0` for the
empty code, so without it the statement is false for every `t > 0`. -/
theorem le_distanceToCode {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet]
    {C : Set (RobustLTC.Word Index Alphabet)} {r : RobustLTC.Word Index Alphabet} {t : ℝ}
    (hC : ∃ c, c ∈ C) (h : ∀ c ∈ C, t ≤ RobustLTC.relativeDistance r c) :
    t ≤ RobustLTC.distanceToCode C r := by
  classical
  unfold RobustLTC.distanceToCode
  dsimp
  split
  · next hne =>
      exact Finset.le_inf' hne _ fun c hc => h c (Finset.mem_filter.mp hc).2
  · next hnone =>
      exfalso
      obtain ⟨c, hc⟩ := hC
      exact hnone ⟨c, by simpa using hc⟩

/-! ## Monotonicity of `RobustVerifierSpec`

All three parameters of `RobustVerifierSpec` that are inequalities rather than data — the proximity
parameter `δ`, the robustness `ρ` and the soundness error `s` — can be moved in the direction that
weakens the statement, without touching the verifier. The chain uses these to reconcile the
parameters a construction happens to produce with the parameters `iterate_composeRobust` asks for.
-/

/-- Raising the proximity parameter of a robust verifier specification.

A `δ'`-far implicit input is also `δ`-far whenever `δ ≤ δ'`, so soundness and robustness at the
*smaller* proximity parameter are the stronger statements.

This does not discharge the Main Construct's proximity cap. Building at `δ' ≤ γ/c` and raising to
a prescribed `δ` gives a specification at proximity `δ` whose robustness is still `(1-γ)·δ'`, the
value it had at the smaller proximity parameter: the `ρ` argument is untouched by this transport,
and `RobustVerifierSpec.weakenRobustness` only moves `ρ` further *down*. But
`PCP.BGHSV05.RobustInnerFamily` asks for robustness `(1-γ)·δ₂` at the proximity parameter `δ₂` it
was handed, so raising `δ'` to `δ₂ > δ'` leaves a shortfall of `(1-γ)·(δ₂ - δ')`. The cap is
discharged instead by `RobustVerifierSpec.capRobustness` below, which lowers the chain's *base*
robustness into the window `RobustInnerFamily` is quantified over.

For a statement that needs only soundness, not robustness at the new proximity parameter, this
transport is the right one. -/
def RobustVerifierSpec.weakenProximity {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ δ' s ρ : ℝ}
    {perQ dec : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ' s ρ perQ dec)
    (hδ : δ' ≤ δ) :
    RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec where
  toSpec :=
    { toPCPPVerifier :=
        { toQueryVerifier := V.toSpec.toPCPPVerifier.toQueryVerifier
          completeness := V.toSpec.toPCPPVerifier.completeness
          soundness := fun x y hfar π =>
            V.toSpec.toPCPPVerifier.soundness x y (fun y' hy' => hδ.trans (hfar y' hy')) π } }
  robust := fun x y hfar π => V.robust x y (fun y' hy' => hδ.trans (hfar y' hy')) π

/-- Lowering the robustness parameter of a robust verifier specification.

`RobustSoundnessProb ρ s` says the local view is `ρ`-close to acceptance with probability at most
`s`; the event shrinks as `ρ` does. -/
def RobustVerifierSpec.weakenRobustness {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ ρ' : ℝ}
    {perQ dec : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec)
    (hρ : ρ' ≤ ρ) :
    RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ' perQ dec where
  toSpec := V.toSpec
  robust := fun x y hfar π =>
    (Probability.eventProb_mono fun _ hR => hR.trans hρ).trans (V.robust x y hfar π)

/-- **Capping the robustness of the chain's base verifier at the ingredient's proximity cap.**

`PCP.BGHSV05.RobustInnerFamily` is quantified over `δ₂ ∈ [δmin, δmax]`, and
`PCP.BGHSV05.iterate_composeRobust` hands its ingredient the values `(1-γ)^i·ρ₀`, so it needs
`ρ₀ ≤ δmax` — one inequality on the base robustness, which holds here because robustness is only
ever *lowered*. This transport, not `weakenProximity` (see its docstring), is what removes the Main
Construct's `δ ≤ γ/c` cap. -/
def RobustVerifierSpec.capRobustness {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ δmax : ℝ}
    {perQ dec : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec) :
    RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s (min ρ δmax) perQ dec :=
  V.weakenRobustness (min_le_left _ _)

/-- The capped base robustness satisfies the two clauses
`PCP.BGHSV05.exists_theorem26_basicIngredients` states about `ρ₀`. -/
theorem min_robustness_pos_le {ρ δmax : ℝ} (hρ : 0 < ρ) (hmax : 0 < δmax) :
    0 < min ρ δmax ∧ min ρ δmax ≤ δmax :=
  ⟨lt_min hρ hmax, min_le_right _ _⟩

/-- **Presenting a robust verifier specification over the `Fin (2 ^ r)` randomness carrier.**

`PCP.BGHSV05.RobustInnerFamily` and `PCP.BGHSV05.exists_theorem26_basicIngredients`'s `hbase` both fix
the randomness carrier at `Fin (2 ^ rIn bound)`, because `chainRand` adds *exponents*. Every Main
Construct in this library — `PCP.BGHSV04.exists_mainConstruct`,
`PCP.BGHSV04.exists_generalMainConstruct`, `PCP.BGHSV04.exists_generalMainConstructFixed` — instead
returns an existentially quantified `Rand` with only `Fintype` and `Nonempty`. So using any of
them at the chain's shape needs this relabelling, and hence needs its hypothesis: the construction's
randomness carrier must have a power-of-two cardinality.

That hypothesis is a real restriction. `PCPPVerifier.reindexRand` needs an `Equiv`, and there is
none unless the cardinalities agree: a surjection `Fin (2 ^ r) → Rand` with `Fintype.card Rand ∤
2 ^ r` does not push forward the uniform distribution, so it moves acceptance probabilities and
breaks both soundness and robustness. A construction whose carrier is, say, a product of field
domains has to be padded to a power of two *inside* its own analysis. -/
def RobustVerifierSpec.reindexRandOfCardEq {X : Type} {K proofLen answerBits queryCount r : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ρ : ℝ}
    {perQ dec : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec)
    (h : Fintype.card Rand = 2 ^ r) :
    RobustVerifierSpec X K proofLen answerBits queryCount (Fin (2 ^ r)) L δ s ρ perQ dec where
  toSpec :=
    { toPCPPVerifier :=
        V.toSpec.toPCPPVerifier.reindexRand (Fintype.equivFinOfCardEq h).symm }
  robust :=
    PCP.BGHSV04.PCPPVerifier.reindexRand_robustSoundnessProb _ (Fintype.equivFinOfCardEq h).symm V.robust

/-- **Presenting a robust verifier specification over `Fin (2 ^ r)` by padding** — the
alternative to `reindexRandOfCardEq` when the cardinality hypothesis is *false*.

For `PCP.BGHSV04.exists_generalMainConstructFixed` it is false: the carrier it ships is
`PoweredSample (Fin N₀) D r t`, whose cardinality carries the factor `2503^{24r}` from the base
field `ZMod 2503` hard-wired into `exists_signedSpectralWitness`, plus the factor `5·m·blockHeight`
from `zeroPropagationRandom` (see the module docstring of `PCP.BGHSV05.Theorem26.RandPadding`). So
no `r` makes `reindexRandOfCardEq` applicable.

What *is* true is that the uniform measure on a large enough `Fin (2 ^ r)` pushes forward onto
`Rand` with density at most `1 + η`, so the verifier can be presented over `Fin (2 ^ r)` at
soundness error `(1 + η)·s` and **unchanged** robustness parameter `ρ`. The randomness cost is
`log₂(card Rand) + log₂(1/η)` bits. Since a composition chain that wants soundness error `γ` can
build its ingredient at `γ/2` and pad with `η = 1`, this closes the carrier mismatch at no
asymptotic cost. -/
theorem exists_padRandToPowTwo {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits}
    {δ s ρ : ℝ} {perQ dec : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec)
    (η : ℝ) (hη : 0 < η) :
    ∃ r : ℕ, Nonempty (RobustVerifierSpec X K proofLen answerBits queryCount (Fin (2 ^ r)) L δ
      ((1 + η) * s) ρ perQ dec) := by
  obtain ⟨r, hr⟩ := exists_pow_two_ge_div Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, ⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩, ?_⟩⟩⟩
  exact padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
    V.robust

/-- **Padding the randomness carrier does not disturb the decision presentation.**

`padRandPCPPVerifier`'s local predicate is `fun x R' => V.acceptLocal x (padMap Rand M R')`, so its
decision language is the original one read at the relabelled explicit input `(x, R') ↦ (x, padMap
R')`.  This transport is valid inside any fixed gate budget. -/
theorem padRand_decisionPresented {B : ℕ → ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (M : ℕ) (hM : 0 < M) (η : ℝ) (hη : (Fintype.card Rand : ℝ) / (M : ℝ) ≤ η)
    (h : CircuitPresentedWithin B (X × Rand) queryCount (PCP.BGHSV04.compositionInnerLang V)) :
    CircuitPresentedWithin B (X × Fin M) queryCount
      (PCP.BGHSV04.compositionInnerLang (padRandPCPPVerifier Rand V M hM η hη)) :=
  h.comp fun p : X × Fin M => (p.1, padMap Rand M p.2)

/-- **`exists_padRandToPowTwo` for a verifier that carries its own decision circuit.**

The randomness carrier of every Main Construct in this library is not of power-of-two
cardinality (see `exists_padRandToPowTwo`), while `PCP.BGHSV05.RobustInnerFamily` fixes it at
`Fin (2 ^ rIn bound)`. Padding closes that mismatch, and — by `padRand_decisionPresented` — it
keeps the circuit datum the chain has to propagate. -/
theorem exists_padRandToPowTwo_presented {cIn : ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand : Type} [Fintype Rand] [Nonempty Rand] {L : PCP.BGHSV04.PairLanguage X K 1} {δ s ρ : ℝ}
    {perQ dec : ℕ}
    (V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec)
    (η : ℝ) (hη : 0 < η) :
    ∃ r : ℕ, Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
      ((1 + η) * s) ρ perQ dec) := by
  obtain ⟨r, hr⟩ := exists_pow_two_ge_div Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩, ?_⟩, ?_⟩⟩⟩
  · exact padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
      V.robust
  · exact padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented

/-- **The randomness padding at an exponent chosen before the language.**

`exists_padRandToPowTwo_presented` produces its exponent `r` inside the scope of the verifier, but
the exponent it produces — `exists_pow_two_ge_div Rand η hη` — depends only on the carrier `Rand`
and on `η`. Hoisting the existential matters for `PCP.BGHSV05.RobustInnerFamily`, which asks for a
randomness exponent `rIn i bound` that is a function of the level and the statement size **alone**,
uniformly over the languages `L'` the level is applied to. -/
theorem exists_padRandToPowTwo_presented_uniform (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (η : ℝ) (hη : 0 < η) (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
      Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec) →
        Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
          ((1 + η) * s) ρ perQ dec) := by
  obtain ⟨r, hr⟩ := exists_pow_two_ge_div Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, ?_⟩
  rintro X L ⟨V⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩⟩

/-- **The randomness padding carries Lemma 2.11's `hlocal`.**

`padRandPCPPVerifier`'s local predicate is `fun x R' => V.acceptLocal x (padMap Rand M R')`, so its
local accepting sets are the original verifier's, read at a relabelled random string; in particular
each of them is nonempty as soon as the original's are. This is the sibling of
`exists_padRandToPowTwo_presented_uniform` that carries `PCP.BGHSV05.LangInhabited` — the invariant
`PCP.BGHSV05.InhabitedRobustInnerFamily` propagates and the read-everything fallback needs. -/
theorem exists_padRandToPowTwo_presented_uniform_inhabited (Rand : Type) [Fintype Rand]
    [Nonempty Rand] (η : ℝ) (hη : 0 < η) (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
      (∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec,
          LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) →
        ∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
            ((1 + η) * s) ρ perQ dec,
          LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨r, hr⟩ := exists_pow_two_ge_div Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, ?_⟩
  rintro X L ⟨V, hne⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩,
    fun p => hne (p.1, padMap Rand (2 ^ r) p.2)⟩

/-! ## The padding exponent, bounded

`exists_padRandToPowTwo_presented_uniform` and its `_inhabited` sibling hand back an exponent with
no numeric bound, because `exists_pow_two_ge_div` gets it from `pow_unbounded_of_one_lt`. That is
enough to *present* the ingredient on the carrier `PCP.BGHSV05.RobustInnerFamily` fixes, but not
enough for BGHSV04a Theorem 2.6's randomness clause, which bounds `chainRand` — a sum of these very
exponents. `PCP.BGHSV05.exists_pow_two_ge_div_le` supplies the bound,
`padRandExponent |Rand| η = ⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉`, and the two capped siblings below carry
it. -/

/-- **`exists_padRandToPowTwo_presented_uniform` with the exponent bounded**, by
`padRandExponent (Fintype.card Rand) η = ⌈log₂ |Rand|⌉ + ⌈log₂(1/η)⌉`.

The bound is in terms of `Fintype.card Rand` and not of an assumed exponent, because the Main
Construct's carrier is not of power-of-two cardinality (`exists_padRandToPowTwo`). -/
theorem exists_padRandToPowTwo_presented_uniform_capped (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (η : ℝ) (hη : 0 < η) (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, r ≤ padRandExponent (Fintype.card Rand) η ∧ Fintype.card Rand ≤ 2 ^ r ∧
      ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
        Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec) →
          Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
            ((1 + η) * s) ρ perQ dec) := by
  obtain ⟨r, hrle, hrge, hr⟩ := exists_pow_two_ge_div_le Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, hrle, hrge, ?_⟩
  rintro X L ⟨V⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩⟩

/-- **`exists_padRandToPowTwo_presented_uniform_inhabited` with the exponent bounded.**

The capped sibling that also carries Lemma 2.11's `hlocal`; this is the version used with the
level-indexed `PCP.BGHSV05.InhabitedRobustInnerFamily`. -/
theorem exists_padRandToPowTwo_presented_uniform_inhabited_capped (Rand : Type) [Fintype Rand]
    [Nonempty Rand] (η : ℝ) (hη : 0 < η) (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, r ≤ padRandExponent (Fintype.card Rand) η ∧ Fintype.card Rand ≤ 2 ^ r ∧
      ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
        (∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) →
          ∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
              ((1 + η) * s) ρ perQ dec,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨r, hrle, hrge, hr⟩ := exists_pow_two_ge_div_le Rand η hη
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, hrle, hrge, ?_⟩
  rintro X L ⟨V, hne⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩,
    fun p => hne (p.1, padMap Rand (2 ^ r) p.2)⟩

/-- **`exists_padRandToPowTwo_presented_uniform_capped` with a floor on the exponent.**

Padding further than the density condition requires is free
(`card_div_two_pow_le_of_padRandExponent_le`), so the exponent may be pushed up to any prescribed
`e` at no cost in soundness. The chain takes `e = ⌈log₂(K + proofLen)⌉`, the number of bits a
verifier needs merely to address its own oracle, which is what makes BGHSV04a Stage I's
proof-length invariant `K + ℓ ≤ 2^r · d` hold by construction. -/
theorem exists_padRandToPowTwo_presented_uniform_floor (Rand : Type) [Fintype Rand] [Nonempty Rand]
    (η : ℝ) (hη : 0 < η) (e : ℕ) (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, r ≤ max (padRandExponent (Fintype.card Rand) η) e ∧ e ≤ r ∧
      ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
        Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec) →
          Nonempty (PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
            ((1 + η) * s) ρ perQ dec) := by
  obtain ⟨r, hrle, hrfloor, _hrge, hr⟩ := exists_pow_two_ge_div_le_floor Rand η hη e
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, hrle, hrfloor, ?_⟩
  rintro X L ⟨V⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩⟩

/-- **`exists_padRandToPowTwo_presented_uniform_inhabited_capped` with a floor on the exponent.**

The sibling of `exists_padRandToPowTwo_presented_uniform_floor` that also carries Lemma 2.11's
`hlocal`; this is the version used with the level-indexed
`PCP.BGHSV05.InhabitedRobustInnerFamily`. -/
theorem exists_padRandToPowTwo_presented_uniform_inhabited_floor (Rand : Type) [Fintype Rand]
    [Nonempty Rand] (η : ℝ) (hη : 0 < η) (e : ℕ)
    (cIn K proofLen queryCount perQ dec : ℕ) (δ s ρ : ℝ) :
    ∃ r : ℕ, r ≤ max (padRandExponent (Fintype.card Rand) η) e ∧ e ≤ r ∧
      ∀ (X : Type) (L : PCP.BGHSV04.PairLanguage X K 1),
        (∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount Rand L δ s ρ perQ dec,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier)) →
          ∃ V : PresentedRobustVerifierSpec cIn X K proofLen queryCount (Fin (2 ^ r)) L δ
              ((1 + η) * s) ρ perQ dec,
            LangInhabited (PCP.BGHSV04.compositionInnerLang V.toSpec.toPCPPVerifier) := by
  obtain ⟨r, hrle, hrfloor, _hrge, hr⟩ := exists_pow_two_ge_div_le_floor Rand η hη e
  have hM : 0 < 2 ^ r := Nat.two_pow_pos r
  refine ⟨r, hrle, hrfloor, ?_⟩
  rintro X L ⟨V, hne⟩
  exact ⟨⟨⟨⟨padRandPCPPVerifier Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr⟩,
      padRandPCPPVerifier_robustSoundnessProb Rand V.toSpec.toPCPPVerifier (2 ^ r) hM η hr
        V.robust⟩,
    padRand_decisionPresented V.toSpec.toPCPPVerifier (2 ^ r) hM η hr V.decisionPresented⟩,
    fun p => hne (p.1, padMap Rand (2 ^ r) p.2)⟩

/-- Raising the soundness error of a robust verifier specification.

Both the `PCPPVerifier.soundness` field and `RobustSoundnessProb`'s conclusion are upper bounds, so
both weaken together. -/
def RobustVerifierSpec.weakenSoundnessError {X : Type} {K proofLen answerBits queryCount : ℕ}
    {Rand : Type} [Fintype Rand] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s s' ρ : ℝ}
    {perQ dec perQ' dec' : ℕ}
    (V : RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s ρ perQ dec)
    (hs : s ≤ s') :
    RobustVerifierSpec X K proofLen answerBits queryCount Rand L δ s' ρ perQ' dec' where
  toSpec := V.toSpec.weakenSoundness hs
  robust := fun x y hfar π => (V.robust x y hfar π).trans hs

/-! ## The verifier that reads everything

BGHSV04a's Stage I chain has to stop: at the last level the statement has already been driven down
to `O(1/ε)` coordinates, and the verifier for it reads all of them. That verifier is completely
explicit, and — unlike every intermediate level — its robustness needs no algebra at all, only the
observation that its local view *is* the implicit input, so the distance from the local view to
acceptance *is* the distance from the implicit input to the language. -/

/-- The query verifier that reads all `K` coordinates of the implicit input, ignores the proof, and
accepts exactly when what it read is in the language. Its random carrier is `Fin (2 ^ 0)`, i.e. it
tosses no coins. -/
def readAllQueryVerifier (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) :
    PCP.QueryPCPVerifier X (K + proofLen) answerBits K (Fin (2 ^ 0)) where
  query := fun _ _ i => Fin.castAdd proofLen i
  acceptLocal := fun x _ w => L x w
  validProof := fun _ _ => True

/-- The local view of `readAllQueryVerifier` on the combined oracle `(y, π)` is `y` itself. -/
@[simp] theorem readAllQueryVerifier_localView (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) (x : X)
    (y : PCP.BGHSV04.ImplicitInput K answerBits) (π : Fin proofLen → Fin (2 ^ answerBits))
    (R : Fin (2 ^ 0)) :
    (readAllQueryVerifier X K proofLen answerBits L).localView x (PCP.BGHSV04.combineProof y π) R = y := by
  funext i
  simp [readAllQueryVerifier, PCP.QueryPCPVerifier.localView, PCP.BGHSV04.combineProof]

/-- `readAllQueryVerifier` accepts `(y, π)` exactly when `(x, y)` is in the language. -/
theorem readAllQueryVerifier_accepts_iff (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) (x : X)
    (y : PCP.BGHSV04.ImplicitInput K answerBits) (π : Fin proofLen → Fin (2 ^ answerBits))
    (R : Fin (2 ^ 0)) :
    (readAllQueryVerifier X K proofLen answerBits L).accepts x (PCP.BGHSV04.combineProof y π) R ↔
      L x y := by
  change L x ((readAllQueryVerifier X K proofLen answerBits L).localView x
    (PCP.BGHSV04.combineProof y π) R) ↔ L x y
  rw [readAllQueryVerifier_localView]

/-- A `δ`-far implicit input is not itself in the language, for any positive `δ`. -/
theorem not_mem_of_isFarFromLanguage {X : Type} {K answerBits : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {x : X} {y : PCP.BGHSV04.ImplicitInput K answerBits}
    {δ : ℝ} (hδ : 0 < δ) (hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ) : ¬ L x y := by
  intro hy
  have := hfar y hy
  simp [RobustLTC.relativeDistance] at this
  linarith

/-- **The read-everything PCP of proximity.**

Query complexity `K`, no randomness, and soundness error `0`: on a `δ`-far implicit input the
verifier's local view is the input itself, which by definition is not in the language, so it never
accepts. -/
def readAllPCPPVerifier (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits K (Fin (2 ^ 0)) L δ s where
  toQueryVerifier := readAllQueryVerifier X K proofLen answerBits L
  completeness := by
    intro x y hy
    refine ⟨fun _ => ⟨0, Nat.two_pow_pos answerBits⟩, ?_⟩
    intro R
    exact (readAllQueryVerifier_accepts_iff X K proofLen answerBits L x y _ R).2 hy
  soundness := by
    intro x y hfar π
    have hnone : ∀ R : Fin (2 ^ 0),
        ¬ (readAllQueryVerifier X K proofLen answerBits L).accepts x
          (PCP.BGHSV04.combineProof y π) R := by
      intro R hR
      exact not_mem_of_isFarFromLanguage hδ hfar
        ((readAllQueryVerifier_accepts_iff X K proofLen answerBits L x y π R).1 hR)
    have hzero : (readAllQueryVerifier X K proofLen answerBits L).acceptanceProb x
        (PCP.BGHSV04.combineProof y π) = 0 := by
      unfold PCP.QueryPCPVerifier.acceptanceProb
      rw [← Probability.eventProb_false (Ω := Fin (2 ^ 0))]
      exact le_antisymm (Probability.eventProb_mono fun R hR => hnone R hR)
        (Probability.eventProb_mono fun _ h => h.elim)
    rw [hzero]
    exact hs

/-- The underlying query verifier of `readAllPCPPVerifier` is `readAllQueryVerifier`. -/
@[simp] theorem readAllPCPPVerifier_toQueryVerifier (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) :
    (readAllPCPPVerifier X K proofLen answerBits L δ s hδ hs).toQueryVerifier =
      readAllQueryVerifier X K proofLen answerBits L := rfl

/-- The only random string of `readAllPCPPVerifier` is the zero one. -/
theorem readAll_rand_eq_zero (R : Fin (2 ^ 0)) : R = (⟨0, Nat.two_pow_pos 0⟩ : Fin (2 ^ 0)) := by
  have hR : (R : ℕ) < 1 := by simp
  exact Fin.ext (by omega)

/-- **The read-everything verifier is robustly sound at every robustness parameter below its
proximity parameter**, with soundness error `0`.

Its local view is the implicit input, and its local accepting set is the language fiber
`{y' | L x y'}`, so its local distance to acceptance is exactly the distance from the implicit
input to the language — which is at least `δ` by the definition of `δ`-far. The nonemptiness
hypothesis `hne` is forced by `PCP.RobustLTC.distanceToCode`'s totalization at the empty code (see
`le_distanceToCode`); it is the same side condition `PCP.BGHSV04.exists_mainConstruct` carries as
`haccept`. -/
theorem readAllPCPPVerifier_robustSoundnessProb (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s ρ : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hne : ∀ x : X, ∃ y' : PCP.BGHSV04.ImplicitInput K answerBits, L x y') (hρ : ρ < δ) :
    (readAllPCPPVerifier X K proofLen answerBits L δ s hδ hs).RobustSoundnessProb ρ 0 := by
  classical
  intro x y hfar π
  have hdist : δ ≤ (readAllPCPPVerifier X K proofLen answerBits L δ s hδ hs).localDistToAccept
      x (PCP.BGHSV04.combineProof y π) (⟨0, Nat.two_pow_pos 0⟩ : Fin (2 ^ 0)) := by
    unfold PCP.BGHSV04.PCPPVerifier.localDistToAccept
    rw [readAllPCPPVerifier_toQueryVerifier, readAllQueryVerifier_localView]
    exact le_distanceToCode (hne x) fun c hc => hfar c hc
  have hempty : ∀ R : Fin (2 ^ 0),
      ¬ ((readAllPCPPVerifier X K proofLen answerBits L δ s hδ hs).localDistToAccept
        x (PCP.BGHSV04.combineProof y π) R ≤ ρ) := by
    intro R hR
    rw [readAll_rand_eq_zero R] at hR
    linarith
  rw [← Probability.eventProb_false (Ω := Fin (2 ^ 0))]
  exact Probability.eventProb_mono fun R hR => hempty R hR

/-- **The read-everything verifier as a `RobustVerifierSpec`.**

This is the shape `iterate_composeRobust` takes, at robustness `(1-γ)·δ` — exactly the
robustness `RobustInnerFamily` asks of Theorem 2.6's composition ingredient — with soundness error
`γ`, randomness `0` and proof length whatever is convenient. Its query complexity is `K`, the full
length of the implicit input, so it reduces nothing: it is the chain's *terminal* ingredient, not a
composition step. The query-reducing step is the §6.2 multivariate Basic-Verifier, the gap recorded
at `exists_theorem26_chainIngredients`. -/
theorem exists_readAll_robustVerifierSpec (X : Type) (K proofLen answerBits : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K answerBits)
    (hne : ∀ x : X, ∃ y' : PCP.BGHSV04.ImplicitInput K answerBits, L x y')
    (δ γ : ℝ) (hδ : 0 < δ) (hγ0 : 0 < γ) (perQ dec : ℕ) :
    Nonempty (RobustVerifierSpec X K proofLen answerBits K (Fin (2 ^ 0)) L δ γ ((1 - γ) * δ)
      perQ dec) := by
  have hγ0' : (0 : ℝ) ≤ γ := le_of_lt hγ0
  have hlt : (1 - γ) * δ < δ := by nlinarith
  refine ⟨⟨⟨readAllPCPPVerifier X K proofLen answerBits L δ γ hδ hγ0'⟩, ?_⟩⟩
  exact fun x y hfar π =>
    (readAllPCPPVerifier_robustSoundnessProb X K proofLen answerBits L δ γ ((1 - γ) * δ)
      hδ hγ0' hne hlt x y hfar π).trans hγ0'

/-- The read-everything verifier's local decision predicate **is** the language it tests.

`readAllQueryVerifier`'s `acceptLocal x R w` is `L x w`, so its decision language
`PCP.BGHSV04.compositionInnerLang` is `L` read at the relabelled explicit input `(x, R) ↦ x`. A
circuit presentation of `L` therefore presents the verifier's decision predicate, with no change of
circuit and no change of implicit-input length, because this verifier's query count is exactly
`K`. -/
theorem readAll_decisionPresented (B : ℕ → ℕ) (X : Type) (K proofLen : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K 1) (δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s)
    (hpres : CircuitPresentedWithin B X K L) :
    CircuitPresentedWithin B (X × Fin (2 ^ 0)) K
      (PCP.BGHSV04.compositionInnerLang (readAllPCPPVerifier X K proofLen 1 L δ s hδ hs)) := by
  have h := hpres.comp fun p : X × Fin (2 ^ 0) => p.1
  exact h

/-- **The read-everything verifier as a chaining ingredient that carries its own circuit.**

The terminal ingredient of the chain in the shape `RobustInnerFamily` asks for: it takes the
circuit presentation of the language it is applied to and returns one for its own decision
predicate. This shows the ingredient as stated by `RobustInnerFamily` is satisfiable, and in
particular that its propagation half is, since the circuit it returns is literally the circuit it
was given. It does not reduce queries. -/
theorem exists_readAll_presentedRobustVerifierSpec (cIn : ℕ) (X : Type) (K proofLen : ℕ)
    (L : PCP.BGHSV04.PairLanguage X K 1)
    (hpres : DecisionComplexityPresented cIn X K L)
    (hne : ∀ x : X, ∃ y' : PCP.BGHSV04.ImplicitInput K 1, L x y')
    (δ γ : ℝ) (hδ : 0 < δ) (hγ0 : 0 < γ) :
    Nonempty (PresentedRobustVerifierSpec cIn X K proofLen K (Fin (2 ^ 0)) L δ γ
      ((1 - γ) * δ) 1 1) := by
  have hγ0' : (0 : ℝ) ≤ γ := le_of_lt hγ0
  have hlt : (1 - γ) * δ < δ := by nlinarith
  refine ⟨⟨⟨⟨readAllPCPPVerifier X K proofLen 1 L δ γ hδ hγ0'⟩, ?_⟩,
    readAll_decisionPresented (decisionBudget cIn) X K proofLen L δ γ hδ hγ0' hpres⟩⟩
  exact fun x y hfar π =>
    (readAllPCPPVerifier_robustSoundnessProb X K proofLen 1 L δ γ ((1 - γ) * δ)
      hδ hγ0' hne hlt x y hfar π).trans hγ0'

/-! ## Theorem 3.1 in Theorem 2.6's form

BGHSV04a's Stage I composes, at every level, the outer verifier with the **Main Construct** applied
to the outer verifier's decision circuit. `PCP.BGHSV04.exists_mainConstruct` is that Main Construct.
Its conclusion is a PCPP for Circuit Value with proximity `δ`, soundness error `γ` and
`RobustSoundnessProb ((1-γ)·δ) γ`, which is *literally* the datum `RobustVerifierSpec` bundles; the
statement below repackages it as Theorem 2.6's composition ingredient. -/

/-- **The Main Construct, as a robust verifier specification.**

A repackaging of `PCP.BGHSV04.exists_mainConstruct`: its verifier together with its
`RobustSoundnessProb ((1-γ)·δ) γ` is exactly a `RobustVerifierSpec` at robustness `(1-γ)·δ`. The
nominal per-query and decision bounds are `1`, as everywhere in this development (they are type
parameters no field mentions; see the module docstring of `PCP.BGHSV05.Basic`).

Two things separate this from `RobustInnerFamily` — input-length uniformity and query
complexity; see the `TODO` of `exists_theorem26_chainIngredients`. The `δ ≤ γ/c` hypothesis is not
one of them: `RobustInnerFamily` is quantified over `δ₂ ∈ [δmin, δmax]`, and taking
`δmax := γ/c` puts every proximity parameter the chain asks for inside this theorem's own
hypotheses, by `mainConstructProximityWindow` below. -/
theorem exists_circuitValue_robustVerifierSpec :
    ∃ c : ℕ, 0 < c ∧
      ∀ (n m : ℕ), 0 < n → 2 ≤ m →
        ∀ (δ γ : ℝ), 0 < δ → δ < 1 / 2 → 0 < γ → γ < 1 / 2 →
          Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
              Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ 3 →
          δ ≤ γ / (c : ℝ) →
          ∃ (proofLen queryCount : ℕ) (Rand : Type) (_ : Fintype Rand),
            Nonempty (RobustVerifierSpec (PCP.BGHSV04.CircuitValueInput n) n proofLen 1 queryCount Rand
              (PCP.BGHSV04.circuitValueLanguage n) δ γ ((1 - γ) * δ) 1 1) := by
  obtain ⟨c, hc, hmain⟩ := PCP.BGHSV04.exists_mainConstruct
  refine ⟨c, hc, ?_⟩
  intro n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  obtain ⟨proofLen, queryCount, Rand, hRand, _, V, hrob⟩ :=
    hmain n m hn hm δ γ hδ0 hδ1 hγ0 hγ1 hsize hδγ
  exact ⟨proofLen, queryCount, Rand, hRand, ⟨⟨⟨V⟩, hrob⟩⟩⟩

/-- The Main Construct's proximity cap is itself below `1/2`, since `c ≥ 1` and `γ < 1/2`. -/
theorem div_natCast_lt_half {γ : ℝ} {c : ℕ} (hc : 0 < c) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    γ / (c : ℝ) < 1 / 2 := by
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hle : γ / (c : ℝ) ≤ γ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **The capped proximity window is inside the Main Construct's admissible window.**

`PCP.BGHSV04.exists_mainConstruct` and its general-`m` sibling
`PCP.BGHSV04.exists_generalMainConstruct` both require of their proximity parameter that `0 < δ`,
`δ < 1/2` and `δ ≤ γ/c`. With `PCP.BGHSV05.RobustInnerFamily` restated over `δ₂ ∈ [δmin, δmax]` at
`δmax := γ/c` and a positive floor `δmin`, all three hold for every `δ₂` the composition chain ever
asks for — which is the content of "the proximity cap is discharged". -/
theorem mainConstructProximityWindow {γ δmin δ₂ : ℝ} {c : ℕ} (hc : 0 < c) (hγ0 : 0 < γ)
    (hγ1 : γ < 1 / 2) (hδmin : 0 < δmin) (h₁ : δmin ≤ δ₂) (h₂ : δ₂ ≤ γ / (c : ℝ)) :
    0 < δ₂ ∧ δ₂ < 1 / 2 :=
  ⟨lt_of_lt_of_le hδmin h₁, lt_of_le_of_lt h₂ (div_natCast_lt_half hc hγ0 hγ1)⟩

/-! ## Why the `m = 1` Main Construct cannot be Theorem 2.6's *query-reducing* ingredient

This section is about `PCP.BGHSV04.exists_mainConstruct` only. The general-`m` Main Construct does
not have a factorial query count: `PCP.BGHSV04.exists_generalMainConstructFixed` bounds
`queryCount ^ m` by `generalMainConstructFixedQueryConstant c m n γ δ ^ m · (2^m · (5·(3n+19)))`,
which is Theorem 3.1's `n^{1/m}·poly(log n, 1/γ, 1/δ)`. What follows is true of the `m = 1`
verifier, and is what rules *that* one out.

`exists_circuitValue_robustVerifierSpec` supplies robustness. It does not supply query reduction,
and the reason is not that `PCP.BGHSV04.exists_mainConstruct` fails to *state* a bound on its
query count (as the module `PCP.BGHSV04.General.QueryComplexity` observes). The reason is that the
query count the underlying construction actually has is enormous. Two independent factors:

* **The physical slot count is linear in `n`, i.e. the `m = 1` regime.**
  `PCP.BGHSV04.bundledPhysicalShortQueryCountRep rep F l h` is
  `|bundledPhysicalAlgebraicQuerySlot F h| + |F| + rep·|F| ≥ |F|`, and
  `PCP.BGHSV04.MainConstruct.Parameters` instantiates `F = mainConstructField n = GF(2^{B+14})` with
  `B = uniformRouteDimension n = ⌈log₂ (5(3n+19))⌉`, so `|F| = 16384·2^B ≥ 245760·n`. The paper's
  `n^{1/m}` saving comes from routing the node name through `H^m`, which the `m = 1` construction
  does not do.
* **The arity uniformization takes a factorial.** `PCP.BGHSV04.factorialQueryCount M = M !`
  (`PCP.BGHSV04.Verifier.ArityReindex`), and the base verifier's query count is
  `binaryQueryCount bundleBits (factorialQueryCount (bundledPhysicalShortQueryCountRep …))`.

`mainConstructBase_queryCount_ge_factorial` below proves this. -/

/-- The Main Construct's field has at least `245760·n` elements. -/
theorem mainConstructField_card_ge (n : ℕ) :
    245760 * n ≤ Fintype.card (PCP.BGHSV04.mainConstructField n) := by
  have hFP : Fintype.card (PCP.BGHSV04.mainConstructField n)
      = 16384 * 2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension n := by
    rw [PCP.BGHSV04.mainConstructField_card n, pow_add]; ring
  have hPn : 5 * (3 * n + 19) ≤
      2 ^ PCP.BGHSV04.TwoIndex.StraightLineBridge.uniformRouteDimension n :=
    PCP.BGHSV04.le_two_pow_routeDimension n
  omega

/-- The bundled physical slot count dominates the field. -/
theorem card_le_bundledPhysicalShortQueryCountRep (rep : ℕ) (F : Type) [Fintype F] (h : ℕ) :
    Fintype.card F ≤ PCP.BGHSV04.bundledPhysicalShortQueryCountRep rep F h :=
  le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

/-- Attaching the block ECC does not decrease the query count. -/
theorem le_binaryQueryCount (a q : ℕ) (ha : 0 < a) : q ≤ PCP.BGHSV04.binaryQueryCount a q :=
  Nat.le_mul_of_pos_right q (by omega)

/-- **The Main Construct's base verifier makes at least `(245760·n)!` queries.**

This is the query count appearing in the conclusion of
`PCP.BGHSV04.exists_uniformBundledPhysicalShort_baseBinaryPCPPVerifier`, which is what
`PCP.BGHSV04.exists_mainConstructVerifier` — and hence `PCP.BGHSV04.exists_mainConstruct`, which only
multiplies it by the Lemma 2.11 repetition count — instantiates.

**Consequence for Theorem 2.6.** `RobustInnerFamily` needs an ingredient with decision complexity
`d bound ≪ bound`: `chainQuery` iterates `d`, and Theorem 2.6's endpoint clause asks for
`chainQuery … ≤ cq/ε`. Here `d bound ≥ (245760·bound)!`, so composing with this verifier makes the
query count grow super-exponentially at every level instead of shrinking. What Theorem 2.6 needs is
therefore not a bound on this verifier but a different construction: a general-`m` Main Construct
whose query complexity is `n^{1/m}·poly(log n, 1/δ)` (routing the node name through `H^m` so that
`|F| = Θ(n^{1/m})`), together with an arity uniformization that does not pay a factorial. -/
theorem mainConstructBase_queryCount_ge_factorial (rep n h bundleBits : ℕ)
    (hbits : 0 < bundleBits) :
    Nat.factorial (245760 * n) ≤
      PCP.BGHSV04.binaryQueryCount bundleBits
        (PCP.BGHSV04.factorialQueryCount
          (PCP.BGHSV04.bundledPhysicalShortQueryCountRep rep (PCP.BGHSV04.mainConstructField n) h)) := by
  have hcard : 245760 * n ≤
      PCP.BGHSV04.bundledPhysicalShortQueryCountRep rep (PCP.BGHSV04.mainConstructField n) h :=
    (mainConstructField_card_ge n).trans
      (card_le_bundledPhysicalShortQueryCountRep rep (PCP.BGHSV04.mainConstructField n) h)
  have hfac : Nat.factorial (245760 * n) ≤
      PCP.BGHSV04.factorialQueryCount
        (PCP.BGHSV04.bundledPhysicalShortQueryCountRep rep (PCP.BGHSV04.mainConstructField n) h) :=
    Nat.factorial_le hcard
  exact hfac.trans (le_binaryQueryCount bundleBits _ hbits)

/-! ## Why the DNF presentation of an arbitrary predicate dilutes proximity

`PCP.BGHSV04.exists_circuitValueInput_of_predicate` presents every predicate on `K` bits as
`circuitValueLanguage n` for any `n ≥ 2^K·(K+2)+K+3`, as a *membership* statement. That
presentation cannot be used to build the ingredient for an arbitrary pair language on `K'` bits: it
dilutes the proximity parameter by the factor `K/n ≤ K/2^K`, and at that proximity the Main
Construct's size hypothesis is *unsatisfiable*.

The reason is structural, not an artifact of the DNF. `PCP.BGHSV04.circuitValueLanguage n` reads only
the first `k` of its `n` implicit-input coordinates (`k` is the circuit's input-wire count, `n` its
gate budget), so membership does not constrain the other `n - k`; `relativeDistance_padBinaryInput`
computes the resulting dilution exactly. Keeping `k/n = Ω(1)` therefore requires the predicate to be
computed by a circuit of size `O(k)` — which is precisely the outer verifier's *decision complexity*.
BGHSV04a's Stage I applies its inner verifier to the outer verifier's decision *circuit*, not to an
abstract predicate on `d₁(T)` bits, and that is the difference.

This is why `PCP.BGHSV05.RobustInnerFamily` is quantified at `K' = bound` exactly and only over
languages satisfying `PCP.BGHSV05.DecisionComplexityPresented cIn`, so that the decision
complexity is carried along the chain; `PCP.BGHSV05.exists_readAll_presentedRobustVerifierSpec`
shows the ingredient so stated is satisfiable. -/

/-- The relative distance between two words is at most `1`. -/
theorem relativeDistance_le_one {Index Alphabet : Type*} [Fintype Index] [DecidableEq Index]
    [DecidableEq Alphabet] (x y : RobustLTC.Word Index Alphabet) :
    RobustLTC.relativeDistance x y ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card Index) with h | h
  · rw [RobustLTC.relativeDistance, h]
    simp
  · have : Nonempty Index := Fintype.card_pos_iff.mp h
    exact RobustLTC.Proximity.relativeDistance_le_one_of_nonempty x y

/-- **The Circuit Value presentation caps every usable proximity parameter at `k/n`.**

If the circuit is satisfiable — the same side condition `PCP.BGHSV04.exists_mainConstruct` carries
as `haccept`, and `readAllPCPPVerifier` as `hne` — then no implicit input is more than
`k/n`-far from `circuitValueLanguage n`, because moving the `k` input coordinates to a satisfying
assignment and leaving the other `n - k` untouched already lands in the language. -/
theorem isFarFromLanguage_circuitValueLanguage_le_ratio {n : ℕ} (hn : 0 < n)
    (C : PCP.BGHSV04.CircuitValueInput n) (y : PCP.BGHSV04.ImplicitInput n 1) {δ : ℝ}
    (hsat : ∃ inp : Fin C.1.1 → Bool, C.2.1.satByInput inp)
    (hfar : PCP.BGHSV04.IsFarFromLanguage (PCP.BGHSV04.circuitValueLanguage n) C y δ) :
    δ ≤ (C.1.1 : ℝ) / (n : ℝ) := by
  obtain ⟨inp, hinp⟩ := hsat
  have h := (PCP.BGHSV04.isFarFrom_circuitValueLanguage_iff hn C y δ).1 hfar inp hinp
  rw [PCP.BGHSV04.relativeDistance_padBinaryInput C.1.2] at h
  have hratio : (0 : ℝ) ≤ (C.1.1 : ℝ) / (n : ℝ) := by positivity
  have hone := relativeDistance_le_one
    (fun i : Fin C.1.1 => y (Fin.castLE C.1.2 i)) (fun i => if inp i then (1 : Fin 2) else 0)
  nlinarith

/-- The DNF gate budget dominates the square of the input-wire count. -/
theorem mul_self_le_of_dnfSize_le {k n : ℕ} (hn : 2 ^ k * (k + 2) + k + 3 ≤ n) : k * k ≤ n := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : k * k ≤ 2 ^ k * (k + 2) := Nat.mul_le_mul (le_of_lt h1) (by omega)
  omega

/-- The arithmetic core of the refutation: at `k² ≤ n` the diluted proximity `k/(2n)` is small
enough that `n·(k/(2n))² < 1`. -/
theorem cast_mul_sq_div_lt_one {n k : ℕ} (hn : 0 < n) (hsq : k * k ≤ n) :
    (n : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) ^ 2 < 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkR : (k : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
  have hrw : (n : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) ^ 2 = (k : ℝ) * (k : ℝ) / (4 * (n : ℝ)) := by
    field_simp
    ring
  rw [hrw, div_lt_one (by linarith)]
  linarith

/-- A proximity parameter below `k/n` makes `n` itself smaller than the size hypothesis' right-hand
side, once `p ≥ 2`. -/
theorem cast_lt_one_div_pow_of_le_ratio {n k p : ℕ} {γ δ : ℝ} (hn : 0 < n) (hsq : k * k ≤ n)
    (hp : 2 ≤ p) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ (k : ℝ) / (n : ℝ)) :
    (n : ℝ) * (γ * δ) ^ p < 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht0 : (0 : ℝ) ≤ (k : ℝ) / (2 * (n : ℝ)) := by positivity
  have hu0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hhalf : (k : ℝ) / (2 * (n : ℝ)) = (1 / 2) * ((k : ℝ) / (n : ℝ)) := by
    field_simp
  have hlt : γ * δ ≤ (k : ℝ) / (2 * (n : ℝ)) := by
    rw [hhalf]
    nlinarith
  have ht1 : (k : ℝ) / (2 * (n : ℝ)) ≤ 1 := by
    have hk2n : k ≤ 2 * n := by
      rcases Nat.eq_zero_or_pos k with h | h
      · omega
      · have hkk : k ≤ k * k := Nat.le_mul_of_pos_left k h
        omega
    have hk2nR : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk2n
    rw [div_le_one (by linarith)]
    exact hk2nR
  have hpow : (γ * δ) ^ p ≤ ((k : ℝ) / (2 * (n : ℝ))) ^ 2 :=
    le_trans (pow_le_pow_left₀ (by positivity) hlt p)
      (pow_le_pow_of_le_one ht0 ht1 hp)
  have := cast_mul_sq_div_lt_one (k := k) hn hsq
  nlinarith

/-- **The Main Construct's size hypothesis fails on every instance with `n·(γδ)^p < 1`.**

Both `PCP.BGHSV04.exists_generalMainConstruct` (`p = 3`) and
`PCP.BGHSV04.exists_generalMainConstructFixed` (`p = 4`) require
`n^{1/m} ≥ m^{c·m}/(γδ)^p` of the instance they are applied to. Since `n^{1/m} ≤ n` and
`m^{c·m} ≥ 1`, the right-hand side already exceeds `n` — hence the left-hand side — as soon as
`n·(γδ)^p < 1`. Note the failure is at `n^{1/m} ≤ n`, so no choice of `m ≥ 1` avoids it. -/
theorem generalMainConstruct_size_hypothesis_false
    {n m c p : ℕ} {γ δ : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsmall : (n : ℝ) * (γ * δ) ^ p < 1) :
    ¬ Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
        Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hmR
  have hlhs : Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤ (n : ℝ) := by
    calc Real.rpow (n : ℝ) (1 / (m : ℝ)) ≤ Real.rpow (n : ℝ) 1 :=
          Real.rpow_le_rpow_of_exponent_le hnR hexp
      _ = (n : ℝ) := Real.rpow_one _
  have hnum : (1 : ℝ) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) :=
    Real.one_le_rpow hmR (Nat.cast_nonneg _)
  have hden : (0 : ℝ) < (γ * δ) ^ p := by positivity
  have hrhs : (n : ℝ) < Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p := by
    rw [lt_div_iff₀ hden]
    nlinarith
  exact fun hge => absurd (hlhs.trans' hge) (not_le.mpr hrhs)

/-- **The Main Construct's size hypothesis is unsatisfiable at a diluted proximity parameter.**

By `isFarFromLanguage_circuitValueLanguage_le_ratio` the proximity parameter of a Circuit Value
instance with `k` input wires is at most `k/n`, and `k² ≤ n` holds for every gate budget large
enough to hold a DNF (`mul_self_le_of_dnfSize_le`); that is already enough for
`generalMainConstruct_size_hypothesis_false`.

So the approach "present the pair language on `K'` bits as Circuit Value, then apply the general-`m`
Main Construct" cannot supply `PCP.BGHSV05.RobustInnerFamily` — and not for lack of a query bound:
`PCP.BGHSV04.exists_generalMainConstructFixed` states one. What fails is the padding: the Circuit
Value language ignores all but the circuit's `k` input coordinates, so a `δ₂`-far implicit input on
`k` bits is only `(k/n)·δ₂`-far after presentation, and a generic predicate forces `n ≥ 2^k·(k+2)`.
A *distance-preserving* presentation — one where the input wires are a constant fraction of the
gate budget — is what the ingredient needs, and that means the predicate must come with a
linear-size circuit, i.e. the outer verifier's decision complexity must be carried along the chain.
-/
theorem generalMainConstruct_size_hypothesis_false_of_dilutedProximity
    {n k m c p : ℕ} {γ δ : ℝ} (hn : 0 < n) (hsq : k * k ≤ n) (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ (k : ℝ) / (n : ℝ)) :
    ¬ Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
        Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p :=
  generalMainConstruct_size_hypothesis_false hn hm hγ0 hδ0
    (cast_lt_one_div_pow_of_le_ratio hn hsq hp hγ0 hγ1 hδ0 hδ)

/-- `A ≤ x^{1/m}` whenever `A ≥ 0` and `A^m ≤ x`. -/
theorem le_rpow_one_div_of_pow_le {m : ℕ} {A x : ℝ} (hm : 1 ≤ m) (hA : 0 ≤ A) (h : A ^ m ≤ x) :
    A ≤ Real.rpow x (1 / (m : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hApow : (0 : ℝ) ≤ A ^ m := pow_nonneg hA m
  have h1 : Real.rpow (A ^ m) (1 / (m : ℝ)) ≤ Real.rpow x (1 / (m : ℝ)) :=
    Real.rpow_le_rpow hApow h (by positivity)
  have h2 : Real.rpow (A ^ m) (1 / (m : ℝ)) = A := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast hA (by omega)
  rwa [h2] at h1

/-- **The Main Construct's size hypothesis holds above a fixed threshold** — the exact contrast
with `generalMainConstruct_size_hypothesis_false_of_dilutedProximity`.

At a proximity parameter that does *not* depend on the instance size, the hypothesis
`n^{1/m} ≥ m^{c·m}/(γδ)^p` is just the statement that `n` exceeds the constant
`(m^{c·m}/(γδ)^p)^m`. That is what a *distance-preserving* presentation buys: with
`PCP.BGHSV05.isFarFromLanguage_toCircuitValueInput_div` the presented proximity is `δ₂/cIn`, a
constant multiple of the chain's own proximity parameter, so the threshold is a constant and every
sufficiently large statement clears it. With the generic DNF presentation the proximity is instead
`≤ k/n`, and then no `n` clears it at all. -/
theorem generalMainConstruct_size_hypothesis_of_le {n m c p : ℕ} {γ δ : ℝ} (hm : 1 ≤ m)
    (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hn : (Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p) ^ m ≤ (n : ℝ)) :
    Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
      Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p := by
  have hbase : (0 : ℝ) ≤ Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hden : (0 : ℝ) < (γ * δ) ^ p := by positivity
  exact le_rpow_one_div_of_pow_le hm (div_nonneg hbase (le_of_lt hden)) hn

/-- **Where the composition chain must stop.**

Even with a distance-preserving presentation, the Main Construct is inapplicable to instances below
`(γδ)^{-p}`. Since `PCP.BGHSV05.iterate_composeRobust` drives `chainQuery` down level by level, the
chain reaches that floor after finitely many levels, and from there on the only ingredient available
is `exists_readAll_robustVerifierSpec`, which reduces no queries. So Theorem 2.6's endpoint clause
`chainQuery … ≤ cq/ε` is a constraint on the floor itself: with `γ = theorem26Gamma s levels`
shrinking like `1/levels`, the floor grows like `levels^p/δ^p`, and it has to stay `O(1/ε)`. -/
theorem generalMainConstruct_size_hypothesis_false_of_small
    {n m c p : ℕ} {γ δ : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hγ0 : 0 < γ) (hδ0 : 0 < δ)
    (hsmall : (n : ℝ) < 1 / (γ * δ) ^ p) :
    ¬ Real.rpow (n : ℝ) (1 / (m : ℝ)) ≥
        Real.rpow (m : ℝ) ((c * m : ℕ) : ℝ) / (γ * δ) ^ p :=
  generalMainConstruct_size_hypothesis_false hn hm hγ0 hδ0
    ((lt_div_iff₀ (by positivity)).mp hsmall)

end

end
end PCP.BGHSV05
