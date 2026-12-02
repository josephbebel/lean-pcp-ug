import PCP.Verifier.Query
import PCP.Repetition.Sequential
import PCP.RobustLTC.Basic
import Probability.Events.FiniteField
import PCP.HPS.SatReduction
import Probability.Average.Lemmas
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Robust PCPs of Proximity (Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan)

This file formalizes the core definitions of Ben-Sasson, Goldreich, Harsha, Sudan, and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*:
a **PCP of Proximity** (`PCPPVerifier`, Definition 2.3), **robust soundness**
(`RobustSoundnessProb`, Definition 2.6), **expected robustness** (`RobustSoundness`,
Definition 2.9), and the paper's **Composition Theorem** (Theorem 2.7).

## Main results

* `compositionTheorem` (Theorem 2.7), and the composed verifier as a named object,
  `composedPCPPVerifier`, with its robust soundness `composedPCPPVerifier_robustSoundnessProb`;
* `queryCount_mul_coordinateNoiseRadius_ge_farProb_mul_rejection` (Proposition 2.8);
* `robustSoundnessProb_imp_robustSoundness` and its converse (Proposition 2.10);
* `robustSoundness_le_coordinateNoiseRadius_div_farProb` (Proposition 2.15);
* `hitterRepeat`, the sampler step of Lemma 2.11 for ordinary soundness;
* `circuitValueLanguage`, the Circuit Value pair language of the Main Construct.

The paper's **Main Construct** (Theorem 3.1, a robust PCPP for Circuit Value) is
`PCP.BGHSV04.exists_mainConstruct` in `PCP.BGHSV04.MainConstruct.Assembly`, derived from the
paper's two steps: the §8.3 weighted expected-robustness bound and the Lemma 2.11 error reduction
of `PCP.BGHSV04.Transform.ErrorReduction`.

## Reused infrastructure

* An ordinary PCP verifier (the paper's Definition 2.1, no proximity) is
  `PCP.QueryPCPVerifier` (`PCP.Verifier.Query`); `PCPPVerifier` below is
  built directly on top of it.
* The Hamming/relative-distance machinery (`PCP.RobustLTC.hammingDistance`,
  `PCP.RobustLTC.relativeDistance`, `PCP.RobustLTC.distanceToCode`) formalized for
  Ben-Sasson–Sudan's *Robust Locally Testable Codes* (`PCP.RobustLTC.Basic`) is exactly the
  "distance to the nearest accepting local view" notion Definition 2.6 needs.

## Relationship to other formalized papers

* Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Short PCPs Verifiable in Polylogarithmic Time*
  (`PCP.BGHSV05`), refines this paper's PCPP notion with an explicit verifier running-time
  bound; see `PCP.BGHSV05.Basic`, which imports this file.
* Dinur–Reingold's **assignment tester** (`PCP.DinurReingold.AssignmentTester`, in
  `PCP.DinurReingold.Basic`) is, per both papers' own cross-references (this paper's §1/§7,
  Dinur–Reingold's §1.1/§7), the same mathematical object presented in a circuit-list rather
  than oracle-machine style: `PCPPVerifier`'s explicit input `x` has no counterpart there (there
  is no explicit/implicit input split), the implicit input `y` here corresponds to the
  assignment `a : X → Bool`, and the proof oracle `π` to the auxiliary variables `b : Y → Bool`.
  `RobustSoundness` here and `AssignmentTester.IsRobust` there formalize the same robustness
  notion (distance of the local view to the nearest accepting one), over a randomized-query model
  and a circuit list respectively.
-/

namespace PCP.BGHSV04
section

open PCP


noncomputable section

/-- An implicit input of length `K` over the (flattened) alphabet `Fin (2 ^ answerBits)`; the
same finite-word type already used for oracle proofs (`PCP.QueryProof`) and for codewords
(`PCP.RobustLTC.Word`). -/
abbrev ImplicitInput (K answerBits : ℕ) := RobustLTC.Word (Fin K) (Fin (2 ^ answerBits))

/-- A **pair language** (Definition 2.2's domain): which `(x, y)` pairs, explicit input together
with implicit input, are "in the language". -/
def PairLanguage (X : Type*) (K answerBits : ℕ) := X → ImplicitInput K answerBits → Prop

/-- `y` is `δ`-far from every `y'` with `(x, y') ∈ L`. -/
def IsFarFromLanguage {X : Type*} {K answerBits : ℕ} (L : PairLanguage X K answerBits)
    (x : X) (y : ImplicitInput K answerBits) (δ : ℝ) : Prop :=
  ∀ y', L x y' → δ ≤ RobustLTC.relativeDistance y y'

/-- Concatenate the implicit input `y` (length `K`) and a proof table `π` (length `proofLen`)
into a single combined oracle of length `K + proofLen`, matching `PCP.QueryProof`. -/
def combineProof {K proofLen answerBits : ℕ} (y : ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) : QueryProof (K + proofLen) answerBits :=
  Fin.append y π

/-- **Definition 2.3** (PCP of Proximity).

A `(K, proofLen, answerBits, queryCount)`-PCPP verifier for the pair language `L`, with proximity
parameter `δ` and soundness error `s`: a query-bounded verifier (`PCP.QueryPCPVerifier`,
Definition 2.1) over the combined oracle `(y, π)`, such that:

* **Completeness**: if `(x, y) ∈ L` then some proof `π` makes every random string accept.
* **Soundness**: if `y` is `δ`-far from every `y'` with `(x, y') ∈ L`, then every `π` is accepted
  with probability at most `s`.
-/
structure PCPPVerifier (X : Type*) (K proofLen answerBits queryCount : ℕ) (Rand : Type*)
    [Fintype Rand] (L : PairLanguage X K answerBits) (δ s : ℝ) where
  /-- The underlying ordinary (Definition 2.1) verifier over the combined `(y, π)` oracle. -/
  toQueryVerifier : QueryPCPVerifier X (K + proofLen) answerBits queryCount Rand
  /-- Completeness: a true `(x, y)` has a proof accepted with certainty. -/
  completeness : ∀ x y, L x y → ∃ π : Fin proofLen → Fin (2 ^ answerBits),
      ∀ R, toQueryVerifier.accepts x (combineProof y π) R
  /-- Soundness: a `δ`-far `y` is accepted with probability at most `s`, for every proof. -/
  soundness : ∀ x y, IsFarFromLanguage L x y δ → ∀ π : Fin proofLen → Fin (2 ^ answerBits),
      toQueryVerifier.acceptanceProb x (combineProof y π) ≤ s

namespace PCPPVerifier

variable {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {L : PairLanguage X K answerBits} {δ s : ℝ}

/-- The relative distance from the local view seen under randomness `R` to the nearest locally
accepting view, for the combined oracle `(y, π)`. -/
def localDistToAccept (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand) : ℝ :=
  RobustLTC.distanceToCode {w | V.toQueryVerifier.acceptLocal x R w}
    (V.toQueryVerifier.localView x proof R)

/-- **Definition 2.9** (expected robustness).

Strengthens `soundness`: for a `δ`-far `y`, the *expected* (over the verifier's random string)
relative distance of the local view to the nearest accepting local view is at least `ρ` — not
merely the acceptance probability being small. -/
def RobustSoundness (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (ρ : ℝ) : Prop :=
  ∀ x y, IsFarFromLanguage L x y δ → ∀ π : Fin proofLen → Fin (2 ^ answerBits),
    ρ ≤ Probability.avg fun R : Rand => V.localDistToAccept x (combineProof y π) R

end PCPPVerifier

/-- "There is a `(K, proofLen, answerBits, queryCount, δ, s)`-PCPP verifier for every pair
language whose implicit input has length at most `bound`."

As in `PCP.DinurReingold.HasAssignmentTesterOfSize`, this universally quantified statement
represents "an ingredient verifier construction, applicable uniformly at the required size" without
introducing a separate size-indexed family type. -/
def HasPCPPVerifierOfSize (bound proofLen answerBits queryCount : ℕ) (δ s : ℝ) : Prop :=
  ∀ (X' : Type) (K' : ℕ), K' ≤ bound → ∀ L' : PairLanguage X' K' answerBits,
    ∃ (Rand' : Type) (_ : Fintype Rand'),
      Nonempty (PCPPVerifier X' K' proofLen answerBits queryCount Rand' L' δ s)

/-! ### Composition Theorem infrastructure

The lemmas in this section prove the Markov-style component of the Composition Theorem's
soundness half, phrased with the expected local distance (`RobustSoundness`). -/

/-- Relative Hamming distance is bounded by `1` on any finite index type, including the degenerate
empty one (where `relativeDistance` is `0 / 0 = 0` by the real-division convention). Used by
`localDistToAccept_le_one` below. -/
theorem relativeDistance_le_one {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
    [DecidableEq Index] [DecidableEq Alphabet] (x y : RobustLTC.Word Index Alphabet) :
    RobustLTC.relativeDistance x y ≤ 1 := by
  classical
  have hle : RobustLTC.hammingDistance x y ≤ Fintype.card Index := by
    unfold RobustLTC.hammingDistance
    simpa using Finset.card_filter_le (Finset.univ : Finset Index) (fun i => x i ≠ y i)
  unfold RobustLTC.relativeDistance
  rcases Nat.eq_zero_or_pos (Fintype.card Index) with h0 | hpos
  · have hham0 : RobustLTC.hammingDistance x y = 0 := Nat.le_zero.mp (h0 ▸ hle)
    simp [hham0, h0]
  · rw [div_le_one₀ (by exact_mod_cast hpos)]
    exact_mod_cast hle

/-- A `{0,1}`-indicator average equals `Probability.eventProb`, for any `Decidable` instance in
the `if`-expression (`Probability.eventProb` uses its own classical instance, which need not be
definitionally equal to the given one). -/
private theorem eventProb_eq_avg_ite {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    Probability.avg (fun ω : Ω => if P ω then (1 : ℝ) else 0) = Probability.eventProb P := by
  classical
  unfold Probability.eventProb
  refine congrArg Probability.avg ?_
  funext ω
  by_cases h : P ω <;> simp [h]

/-- Complementation for finite uniform event probabilities on a nonempty sample space. -/
private theorem eventProb_not_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) :
    Probability.eventProb (fun ω => ¬ E ω) = 1 - Probability.eventProb E := by
  classical
  have hpointwise : ∀ ω : Ω,
      (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0) = 1 := by
    intro ω
    by_cases hω : E ω <;> simp [hω]
  have hsum : Probability.avg (fun ω : Ω =>
      (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)) = 1 := by
    calc
      Probability.avg (fun ω : Ω =>
          (if E ω then (1 : ℝ) else 0) + (if ¬ E ω then (1 : ℝ) else 0)) =
          Probability.avg (fun _ : Ω => (1 : ℝ)) := by
            congr 1
            funext ω
            exact hpointwise ω
      _ = 1 := Probability.avg_const 1
  have hadd : Probability.eventProb E + Probability.eventProb (fun ω : Ω => ¬ E ω) = 1 := by
    rw [← eventProb_eq_avg_ite E, ← eventProb_eq_avg_ite (fun ω => ¬ E ω)]
    rw [← Probability.avg_add]
    exact hsum
  linarith

namespace PCPPVerifier

variable {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {L : PairLanguage X K answerBits} {δ s : ℝ}

/-! ### Sampler-based ordinary soundness reduction

The PCPP form of the sampler acceptance step used in the paper's Lemma 2.11, for ordinary
soundness; the robust-soundness transfer of Lemma 2.11 is in
`PCP.BGHSV04.Transform.ErrorReduction`. -/

/-- Repeat a PCPP query verifier on `t` sampled base random strings.

The combined query index is `Fin (t * queryCount)`, with the product equivalence identifying each
index with a repetition block and a base query. The local predicate accepts exactly when every
sampled base local predicate accepts. -/
def hitterRepeatQueryVerifier
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    {t : ℕ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε) :
    PCP.QueryPCPVerifier X (K + proofLen) answerBits (t * queryCount) Sample where
  query := fun x ω i =>
    let p := finProdFinEquiv.symm i
    V.toQueryVerifier.query x (H.queries ω p.1) p.2
  acceptLocal := fun x ω ans =>
    ∀ j : Fin t,
      V.toQueryVerifier.acceptLocal x (H.queries ω j)
        (fun k => ans (finProdFinEquiv (j, k)))
  validProof := V.toQueryVerifier.validProof

/-- A block of the repeated local view is the base local view at the sampled randomness. -/
theorem hitterRepeatQueryVerifier_localView
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    {t : ℕ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (x : X) (π : PCP.QueryProof (K + proofLen) answerBits) (ω : Sample)
    (j : Fin t) (k : Fin queryCount) :
    (hitterRepeatQueryVerifier V H).localView x π ω (finProdFinEquiv (j, k)) =
      V.toQueryVerifier.localView x π (H.queries ω j) k := by
  have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, k)) = (j, k) :=
    finProdFinEquiv.symm_apply_apply _
  have hdiv : (finProdFinEquiv (j, k)).divNat = j := by
    have h := congrArg Prod.fst hsymm
    rw [finProdFinEquiv_symm_apply] at h
    exact h
  have hmod : (finProdFinEquiv (j, k)).modNat = k := by
    have h := congrArg Prod.snd hsymm
    rw [finProdFinEquiv_symm_apply] at h
    exact h
  simp [hitterRepeatQueryVerifier, PCP.QueryPCPVerifier.localView,
    finProdFinEquiv_symm_apply, hdiv, hmod]

/-- Acceptance of the repeated verifier is the all-sampled base acceptance event. -/
theorem hitterRepeatQueryVerifier_accepts_iff
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    {t : ℕ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (x : X) (π : PCP.QueryProof (K + proofLen) answerBits) (ω : Sample) :
    (hitterRepeatQueryVerifier V H).accepts x π ω ↔
      ∀ j : Fin t, V.toQueryVerifier.accepts x π (H.queries ω j) := by
  simp only [PCP.QueryPCPVerifier.accepts, hitterRepeatQueryVerifier,
    PCP.QueryPCPVerifier.localView]
  have hblock (j : Fin t) :
      (fun k : Fin queryCount =>
        π (V.toQueryVerifier.query x
          (H.queries ω (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1)
          (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2)) =
        V.toQueryVerifier.localView x π (H.queries ω j) := by
    funext k
    have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, k)) = (j, k) :=
      finProdFinEquiv.symm_apply_apply _
    have hdiv : (finProdFinEquiv (j, k)).divNat = j := by
      have h' := congrArg Prod.fst hsymm
      rw [finProdFinEquiv_symm_apply] at h'
      exact h'
    have hmod : (finProdFinEquiv (j, k)).modNat = k := by
      have h' := congrArg Prod.snd hsymm
      rw [finProdFinEquiv_symm_apply] at h'
      exact h'
    simp [PCP.QueryPCPVerifier.localView]
  constructor
  · intro h j
    rw [← hblock j]
    exact h j
  · intro h j
    rw [hblock j]
    exact h j

/--
The sampler acceptance-reduction step of Lemma 2.11 for PCPPs: the verifier that runs `V` on
the `t` random strings sampled by `H`.

Completeness is inherited from `V`. If `V` has soundness `s` on far inputs and `H` is a
`HitterSampler Rand Sample t s ε`, then the repeated verifier has soundness `ε`. Robust
soundness is not transferred here; that half of Lemma 2.11 is in
`PCP.BGHSV04.Transform.ErrorReduction`.
-/
def hitterRepeat
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Fintype Sample] {L : PairLanguage X K answerBits} {δ s ε : ℝ}
    {t : ℕ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε) :
    PCPPVerifier X K proofLen answerBits (t * queryCount) Sample L δ ε where
  toQueryVerifier := hitterRepeatQueryVerifier V H
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    refine ⟨π, ?_⟩
    intro ω
    rw [hitterRepeatQueryVerifier_accepts_iff]
    intro j
    exact hπ (H.queries ω j)
  soundness := by
    intro x y hfar π
    let A : Rand → Prop := fun R => V.toQueryVerifier.accepts x (combineProof y π) R
    have hA : Probability.eventProb A ≤ s := by
      simpa [A, PCP.QueryPCPVerifier.acceptanceProb] using V.soundness x y hfar π
    have hH : Probability.eventProb (fun ω : Sample => ∀ j : Fin t, A (H.queries ω j)) ≤ ε :=
      H.sound A hA
    unfold PCP.QueryPCPVerifier.acceptanceProb
    have hEvent :
        (fun ω : Sample =>
          (hitterRepeatQueryVerifier V H).accepts x (combineProof y π) ω) =
          (fun ω : Sample => ∀ j : Fin t, A (H.queries ω j)) := by
      funext ω
      apply propext
      rw [hitterRepeatQueryVerifier_accepts_iff]
    rw [hEvent]
    exact hH

/-- The local distance to acceptance is always a relative distance, hence bounded by `1`. Needed
as the boundedness side-condition for the reverse-Markov argument in `badR1_eventProb_le`. -/
theorem localDistToAccept_le_one
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand) :
    V.localDistToAccept x proof R ≤ 1 := by
  classical
  unfold localDistToAccept RobustLTC.distanceToCode
  dsimp
  split
  · next h =>
    obtain ⟨c, hc⟩ := h
    refine le_trans (Finset.inf'_le _ hc) ?_
    exact relativeDistance_le_one _ _
  · next _h => norm_num

/-- A rejected local view is at relative distance at least `1 / queryCount` from every accepting
local view, since they differ in at least one queried symbol.

This is the finite baseline behind the individual-test robustness arguments in §8.1 of the
paper. The hypothesis that every random string has an accepting view is needed because
`RobustLTC.distanceToCode` takes the value `0` on an empty accepting set. -/
theorem localDistToAccept_ge_inv_queryCount_of_reject
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hq : 0 < queryCount)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R : Rand)
    (hreject : ¬ V.toQueryVerifier.accepts x proof R) :
    1 / (queryCount : ℝ) ≤ V.localDistToAccept x proof R := by
  classical
  let C : Set (Fin queryCount → Fin (2 ^ answerBits)) :=
    {w | V.toQueryVerifier.acceptLocal x R w}
  have hview : V.toQueryVerifier.localView x proof R ∉ C := by
    intro h
    exact hreject h
  have hqR : (0 : ℝ) < (queryCount : ℝ) := by
    exact_mod_cast hq
  have hrel : ∀ c, c ∈ C →
      1 / (queryCount : ℝ) ≤
        RobustLTC.relativeDistance (V.toQueryVerifier.localView x proof R) c := by
    intro c hc
    have hfilter : (Finset.univ.filter fun i : Fin queryCount =>
        V.toQueryVerifier.localView x proof R i ≠ c i).Nonempty := by
      by_contra hempty
      have hempty : (Finset.univ.filter fun i : Fin queryCount =>
          V.toQueryVerifier.localView x proof R i ≠ c i) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hempty
      have hEq : V.toQueryVerifier.localView x proof R = c := by
        funext i
        have hi : i ∉ (Finset.univ.filter fun i : Fin queryCount =>
            V.toQueryVerifier.localView x proof R i ≠ c i) := by
          rw [hempty]
          simp
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      apply hview
      rw [hEq]
      exact hc
    have hcard : 1 ≤ RobustLTC.hammingDistance
        (V.toQueryVerifier.localView x proof R) c := by
      unfold RobustLTC.hammingDistance
      exact Finset.one_le_card.mpr hfilter
    have hcardR : (1 : ℝ) ≤
        (RobustLTC.hammingDistance
          (V.toQueryVerifier.localView x proof R) c : ℝ) := by
      exact_mod_cast hcard
    unfold RobustLTC.relativeDistance
    simpa using (div_le_div_iff_of_pos_right hqR).2 hcardR
  unfold localDistToAccept
  change 1 / (queryCount : ℝ) ≤
    RobustLTC.distanceToCode C (V.toQueryVerifier.localView x proof R)
  unfold RobustLTC.distanceToCode
  dsimp
  split
  · next hC =>
      apply Finset.le_inf' hC
      intro c hc
      exact hrel c (Finset.mem_filter.mp hc).2
  · next hC =>
      exfalso
      apply hC
      obtain ⟨c, hc⟩ := haccept x R
      exact ⟨c, by simpa [C] using hc⟩

/-- Soundness `s` with `0 < queryCount` gives expected robustness `(1 - s) / queryCount`, when
every random string has an accepting local view. This averages
`localDistToAccept_ge_inv_queryCount_of_reject` over the rejecting random strings. -/
theorem weakRobustSoundness_of_soundness_of_nonempty_acceptingViews
    [Nonempty Rand]
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (hq : 0 < queryCount)
    (haccept : ∀ (x : X) (R : Rand),
      Set.Nonempty {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w}) :
    V.RobustSoundness ((1 - s) / (queryCount : ℝ)) := by
  classical
  intro x y hfar π
  let A : Rand → Prop := fun R =>
    V.toQueryVerifier.accepts x (combineProof y π) R
  have hacc : Probability.eventProb A ≤ s := by
    simpa [A, PCP.QueryPCPVerifier.acceptanceProb] using V.soundness x y hfar π
  have hrej : 1 - s ≤ Probability.eventProb (fun R => ¬ A R) := by
    have hcomp := eventProb_not_eq_one_sub A
    rw [hcomp]
    linarith
  have hpoint : ∀ R : Rand,
      (if ¬ A R then (1 / (queryCount : ℝ)) else 0) ≤
        V.localDistToAccept x (combineProof y π) R := by
    intro R
    by_cases hR : A R
    · simp [hR]
      exact RobustLTC.distanceToCode_nonneg _ _
    · simpa [hR, A] using
        V.localDistToAccept_ge_inv_queryCount_of_reject hq haccept x
          (combineProof y π) R hR
  have havg := Probability.avg_le_avg hpoint
  have hindicator :
      Probability.avg (fun R : Rand =>
          if ¬ A R then (1 / (queryCount : ℝ)) else 0) =
        (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) := by
    calc
      Probability.avg (fun R : Rand =>
          if ¬ A R then (1 / (queryCount : ℝ)) else 0) =
          Probability.avg (fun R : Rand =>
            (1 / (queryCount : ℝ)) * (if ¬ A R then (1 : ℝ) else 0)) := by
              apply congrArg Probability.avg
              funext R
              by_cases hR : A R <;> simp [hR]
      _ = (1 / (queryCount : ℝ)) *
          Probability.avg (fun R : Rand => if ¬ A R then (1 : ℝ) else 0) := by
            rw [Probability.avg_mul_left]
      _ = (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) := by
            rw [eventProb_eq_avg_ite]
  rw [hindicator] at havg
  calc
    (1 - s) / (queryCount : ℝ) =
        (1 / (queryCount : ℝ)) * (1 - s) := by ring
    _ ≤ (1 / (queryCount : ℝ)) * Probability.eventProb (fun R => ¬ A R) := by
          exact mul_le_mul_of_nonneg_left hrej (by positivity)
    _ ≤ Probability.avg (fun R : Rand =>
        V.localDistToAccept x (combineProof y π) R) := havg

/-- **Definition 2.6** (Robust soundness), the paper's probabilistic robust-soundness notion: for
a `δ`-far `y`, the *probability* (over the verifier's random string) that the local view is
`ρ`-close to some accepting local view is at most `s'`.

This is distinct from `RobustSoundness` above, which formalizes Definition 2.9's
*expected*-distance "expected robustness", a strictly weaker hypothesis. `compositionTheorem`
takes this probabilistic form: from the expected form alone the Markov argument only gives the
weaker bound of `compositionSoundnessMarkovBound`. -/
def RobustSoundnessProb (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (ρ s' : ℝ) : Prop :=
  ∀ x y, IsFarFromLanguage L x y δ → ∀ π : Fin proofLen → Fin (2 ^ answerBits),
    Probability.eventProb (fun R : Rand => V.localDistToAccept x (combineProof y π) R ≤ ρ) ≤ s'

/-- **Proposition 2.8, finite coordinate-noise form.**

Suppose a valid pair `(x, y)` has a finite perturbation source whose `δ`-far event has mass at
least `γ`, and every input coordinate changes with probability at most `δ'`.  Then the verifier's
query count must satisfy `γ * (1 - s) ≤ queryCount * δ'`.  This is the finite version of the
paper's `q > ε * γ / δ'` bound, with `ε = 1 - s`; the inequality is non-strict because
`PCPPVerifier.soundness` is an upper-bound field rather than the paper's strict acceptance bound. -/
theorem queryCount_mul_coordinateNoiseRadius_ge_farProb_mul_rejection
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {Z : Type*} [Fintype Z] [Nonempty Z] {γ δ' : ℝ}
    (x : X) (y : ImplicitInput K answerBits) (hxy : L x y)
    (z : Z → ImplicitInput K answerBits) (hfar : γ ≤
      Probability.eventProb (fun z0 : Z => IsFarFromLanguage L x (z z0) δ))
    (hsle : s ≤ 1) (hδ'0 : 0 ≤ δ')
    (hnoise : ∀ k : Fin K, Probability.eventProb (fun z0 : Z => z z0 k ≠ y k) ≤ δ') :
    γ * (1 - s) ≤ (queryCount : ℝ) * δ' := by
  classical
  obtain ⟨π, hπ⟩ := V.completeness x y hxy
  have hcoord : ∀ R : Rand, ∀ j : Fin queryCount,
      Probability.eventProb (fun z0 : Z =>
        V.toQueryVerifier.localView x (combineProof (z z0) π) R j ≠
          V.toQueryVerifier.localView x (combineProof y π) R j) ≤ δ' := by
    intro R j
    let pos := V.toQueryVerifier.query x R j
    change Probability.eventProb (fun z0 : Z =>
      combineProof (z z0) π pos ≠ combineProof y π pos) ≤ δ'
    induction pos using Fin.addCases with
    | left k =>
        simpa [combineProof] using hnoise k
    | right p =>
        simpa [combineProof] using hδ'0
  let Reject : Z → Rand → Prop := fun z0 R =>
    ¬ V.toQueryVerifier.accepts x (combineProof (z z0) π) R
  let Changed : Z → Rand → Prop := fun z0 R =>
    ∃ j : Fin queryCount,
      V.toQueryVerifier.localView x (combineProof (z z0) π) R j ≠
        V.toQueryVerifier.localView x (combineProof y π) R j
  have hfarFiber : ∀ z0 : Z, (1 - s) *
      (if IsFarFromLanguage L x (z z0) δ then (1 : ℝ) else 0) ≤
        Probability.eventProb (Reject z0) := by
    intro z0
    by_cases hz : IsFarFromLanguage L x (z z0) δ
    · have hacc := V.soundness x (z z0) hz π
      have hrej : 1 - s ≤ Probability.eventProb (Reject z0) := by
        change Probability.eventProb (fun R : Rand =>
          V.toQueryVerifier.accepts x (combineProof (z z0) π) R) ≤ s at hacc
        have hcomp := eventProb_not_eq_one_sub
          (fun R : Rand => V.toQueryVerifier.accepts x (combineProof (z z0) π) R)
        have hrej' : 1 - s ≤ Probability.eventProb (fun R : Rand =>
            ¬ V.toQueryVerifier.accepts x (combineProof (z z0) π) R) := by
          rw [hcomp]
          linarith
        simpa [Reject] using hrej'
      simpa [hz, Reject] using hrej
    · simp only [hz, ite_false, mul_zero]
      exact Probability.eventProb_nonneg _
  have hfarAvg : (1 - s) * Probability.eventProb
      (fun z0 : Z => IsFarFromLanguage L x (z z0) δ) ≤
      Probability.avg (fun z0 : Z => Probability.eventProb (Reject z0)) := by
    have havg := Probability.avg_le_avg hfarFiber
    have hleft : Probability.avg (fun z0 : Z => (1 - s) *
        (if IsFarFromLanguage L x (z z0) δ then (1 : ℝ) else 0)) =
        (1 - s) * Probability.eventProb
          (fun z0 : Z => IsFarFromLanguage L x (z z0) δ) := by
      rw [Probability.avg_mul_left, eventProb_eq_avg_ite]
    rw [hleft] at havg
    exact havg
  have hrejectChanged : Probability.eventProb (fun p : Z × Rand => Reject p.1 p.2) ≤
      Probability.eventProb (fun p : Z × Rand => Changed p.1 p.2) := by
    apply Probability.eventProb_mono
    rintro ⟨z0, R⟩ hp
    change ¬ V.toQueryVerifier.accepts x (combineProof (z z0) π) R at hp
    by_contra hnot
    apply hp
    unfold Changed at hnot
    push Not at hnot
    have hview : V.toQueryVerifier.localView x (combineProof (z z0) π) R =
        V.toQueryVerifier.localView x (combineProof y π) R := by
      funext j
      simpa using hnot j
    unfold PCP.QueryPCPVerifier.accepts
    change V.toQueryVerifier.acceptLocal x R
      (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
    rw [hview]
    exact hπ R
  have hchangedUnion : Probability.eventProb (fun p : Z × Rand => Changed p.1 p.2) ≤
      ∑ j : Fin queryCount, Probability.eventProb (fun p : Z × Rand =>
        V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
          V.toQueryVerifier.localView x (combineProof y π) p.2 j) := by
    exact Probability.eventProb_exists_le_sum (Ω := Z × Rand) (ι := Fin queryCount)
      (fun j (p : Z × Rand) =>
      V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
        V.toQueryVerifier.localView x (combineProof y π) p.2 j)
  have hcoordProd : ∀ j : Fin queryCount, Probability.eventProb (fun p : Z × Rand =>
      V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
        V.toQueryVerifier.localView x (combineProof y π) p.2 j) ≤ δ' := by
    intro j
    calc
      Probability.eventProb (fun p : Z × Rand =>
          V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
            V.toQueryVerifier.localView x (combineProof y π) p.2 j) =
          Probability.avg (fun R : Rand => Probability.eventProb (fun z0 : Z =>
            V.toQueryVerifier.localView x (combineProof (z z0) π) R j ≠
              V.toQueryVerifier.localView x (combineProof y π) R j)) := by
                simpa using Probability.eventProb_prod_eq_avg_left (fun p : Z × Rand =>
                  V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
                    V.toQueryVerifier.localView x (combineProof y π) p.2 j)
      _ ≤ Probability.avg (fun _ : Rand => δ') := by
            apply Probability.avg_le_avg
            intro R
            exact hcoord R j
      _ = δ' := Probability.avg_const δ'
  have hchangedUpper : Probability.eventProb (fun p : Z × Rand => Changed p.1 p.2) ≤
      (queryCount : ℝ) * δ' := by
    have hsum : (∑ j : Fin queryCount, Probability.eventProb (fun p : Z × Rand =>
        V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
          V.toQueryVerifier.localView x (combineProof y π) p.2 j)) ≤
        ∑ _j : Fin queryCount, δ' :=
      Finset.sum_le_sum (fun j _hj => hcoordProd j)
    calc
      Probability.eventProb (fun p : Z × Rand => Changed p.1 p.2) ≤
          ∑ j : Fin queryCount, Probability.eventProb (fun p : Z × Rand =>
            V.toQueryVerifier.localView x (combineProof (z p.1) π) p.2 j ≠
              V.toQueryVerifier.localView x (combineProof y π) p.2 j) := hchangedUnion
      _ ≤ ∑ _j : Fin queryCount, δ' := hsum
      _ = (queryCount : ℝ) * δ' := by simp [Finset.sum_const]
  have hprodUpper : Probability.avg (fun z0 : Z => Probability.eventProb (Reject z0)) ≤
      (queryCount : ℝ) * δ' := by
    have heq : Probability.avg (fun z0 : Z => Probability.eventProb (Reject z0)) =
        Probability.eventProb (fun p : Z × Rand => Reject p.1 p.2) := by
      symm
      simpa using Probability.eventProb_prod_eq_avg_right (fun p : Z × Rand => Reject p.1 p.2)
    rw [heq]
    exact hrejectChanged.trans hchangedUpper
  have hleft : γ * (1 - s) ≤ (1 - s) * Probability.eventProb
      (fun z0 : Z => IsFarFromLanguage L x (z z0) δ) := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hfar (sub_nonneg.mpr hsle)
  exact hleft.trans (hfarAvg.trans hprodUpper)

/-- **Proposition 2.10** (robust-soundness implies expected robustness; the direction the paper
proves elementarily). If `V` has probabilistic robust-soundness error `s'` with robustness `ρ`
(`RobustSoundnessProb`), then `V` has expected robustness `(1 - s') * ρ` (`RobustSoundness`). This
passes from the paper's literal Definition 2.6 to this file's expected `RobustSoundness`. An
expectation bound alone does not recover the probabilistic bound. -/
theorem robustSoundnessProb_imp_robustSoundness
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {ρ s' : ℝ} (h : V.RobustSoundnessProb ρ s') (hρ0 : 0 ≤ ρ) :
    V.RobustSoundness ((1 - s') * ρ) := by
  classical
  intro x y hfar π
  set d : Rand → ℝ := fun R => V.localDistToAccept x (combineProof y π) R with hd
  have hbad : Probability.eventProb (fun R : Rand => d R ≤ ρ) ≤ s' := h x y hfar π
  have hpoint : ∀ R : Rand, ρ * (if ρ < d R then (1 : ℝ) else 0) ≤ d R := by
    intro R
    have hnonneg : 0 ≤ d R := RobustLTC.distanceToCode_nonneg _ _
    by_cases hR : ρ < d R
    · simp only [hR, ite_true]
      nlinarith
    · simp only [hR, ite_false]
      nlinarith
  have hsum : Probability.avg (fun R : Rand => ρ * (if ρ < d R then (1 : ℝ) else 0)) ≤ Probability.avg d :=
    Probability.avg_le_avg hpoint
  have hlhs : Probability.avg (fun R : Rand => ρ * (if ρ < d R then (1 : ℝ) else 0)) =
      ρ * Probability.eventProb (fun R : Rand => ρ < d R) := by
    rw [Probability.avg_mul_left, eventProb_eq_avg_ite]
  rw [hlhs] at hsum
  have hcompl : Probability.eventProb (fun R : Rand => ρ < d R) = 1 - Probability.eventProb (fun R : Rand => d R ≤ ρ) := by
    classical
    have hpointwise : ∀ R : Rand,
        (if ρ < d R then (1 : ℝ) else 0) + (if d R ≤ ρ then (1 : ℝ) else 0) = 1 := by
      intro R
      by_cases hR : ρ < d R
      · simp [hR, not_le.mpr hR]
      · simp [hR, not_lt.mp hR]
    have hcard : (Fintype.card Rand : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hunion : Probability.eventProb (fun R : Rand => ρ < d R) +
        Probability.eventProb (fun R : Rand => d R ≤ ρ) = 1 := by
      unfold Probability.eventProb Probability.avg
      rw [← add_div, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun R _ => hpointwise R), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, div_self hcard]
    linarith
  rw [hcompl] at hsum
  have hge : (1 : ℝ) - s' ≤ 1 - Probability.eventProb (fun R : Rand => d R ≤ ρ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hge hρ0]

/-- Expected robustness implies probabilistic robust soundness, the converse direction of
Proposition 2.10.  If the expected local distance is at least `ρ`, then the event that the local
distance is at most `ρ - ε` has probability at most `1 - ε`, for `0 ≤ ε ≤ ρ`. -/
theorem robustSoundness_imp_robustSoundnessProb
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {ρ ε : ℝ} (h : V.RobustSoundness ρ) (hε0 : 0 ≤ ε) (hερ : ε ≤ ρ) :
    V.RobustSoundnessProb (ρ - ε) (1 - ε) := by
  classical
  intro x y hfar π
  set d : Rand → ℝ := fun R => V.localDistToAccept x (combineProof y π) R with hd
  have havgLower : ρ ≤ Probability.avg d := h x y hfar π
  have havgUpper : Probability.avg d ≤ 1 := by
    exact le_trans (Probability.avg_le_avg (fun R => V.localDistToAccept_le_one x
      (combineProof y π) R)) (by
        exact (Probability.avg_const (α := Rand) 1).le)
  have hρ1 : ρ ≤ 1 := havgLower.trans havgUpper
  by_cases hε : ε = 0
  · subst ε
    simpa using (Probability.eventProb_le_one (fun R : Rand =>
      V.localDistToAccept x (combineProof y π) R ≤ ρ))
  let A : Rand → Prop := fun R => d R ≤ ρ - ε
  let p : ℝ := Probability.eventProb A
  have hAcompl : Probability.eventProb (fun R => ¬ A R) = 1 - p := by
    calc
      Probability.eventProb (fun R => ¬ A R) =
          Probability.avg (fun R => if ¬ A R then (1 : ℝ) else 0) := by
        symm
        exact eventProb_eq_avg_ite (fun R => ¬ A R)
      _ = Probability.avg (fun R => 1 - (if A R then (1 : ℝ) else 0)) := by
        congr 1
        funext R
        by_cases hR : A R <;> simp [hR]
      _ = Probability.avg (fun _ : Rand => (1 : ℝ)) -
          Probability.avg (fun R => if A R then (1 : ℝ) else 0) := by
        rw [Probability.avg_sub]
      _ = 1 - p := by
        rw [Probability.avg_const, eventProb_eq_avg_ite]
  have hpoint : ∀ R : Rand,
      d R ≤ (ρ - ε) * (if A R then (1 : ℝ) else 0) +
        (if ¬ A R then (1 : ℝ) else 0) := by
    intro R
    by_cases hR : A R
    · simp [A, hR]
    · have hdle := V.localDistToAccept_le_one x (combineProof y π) R
      simp [hR]
      exact hdle
  have havgThreshold : Probability.avg d ≤ (ρ - ε) * p + (1 - p) := by
    have hle := Probability.avg_le_avg hpoint
    rw [Probability.avg_add, Probability.avg_mul_left] at hle
    have hAavg := eventProb_eq_avg_ite A
    have hnotAavg := eventProb_eq_avg_ite (fun R => ¬ A R)
    rw [hAavg, hnotAavg, hAcompl] at hle
    simpa [p] using hle
  have hp : p ≤ 1 - ε := by
    have hp0 : 0 ≤ p := Probability.eventProb_nonneg A
    have hp1 : p ≤ 1 := Probability.eventProb_le_one A
    have hρeps : 0 ≤ ρ - ε := sub_nonneg.mpr hερ
    have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε)
    have hcpos : 0 < 1 - ρ + ε := by linarith
    by_contra hpnot
    have hpdiff : 0 < p - (1 - ε) := by linarith
    have hprodpos : 0 < (1 - ρ + ε) * (p - (1 - ε)) :=
      mul_pos hcpos hpdiff
    have hepsprod : 0 ≤ ε * (ρ - ε) :=
      mul_nonneg hε0 hρeps
    nlinarith [havgLower, havgThreshold, hprodpos, hepsprod]
  simpa [A, p, d] using hp

/-! ### Proposition 2.15: robustness versus proximity -/

/-- **Proposition 2.15, lower-bound step.**

For a valid pair `(x, y)`, completeness supplies one fixed proof `π`.  If a finite perturbation
source produces a `δ`-far implicit input with probability at least `γ`, then expected robustness
forces the joint average local view distance from the fixed accepting view of `y` to be at least
`γ * ρ`.  The upper bound on this joint distance from the perturbation radius is the separate
query/noise step below. -/
theorem robustSoundness_mul_farProb_le_avg_localViewDistance
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {Z : Type*} [Fintype Z] [Nonempty Z]
    {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hrobust : V.RobustSoundness ρ)
    (x : X) (y : ImplicitInput K answerBits) (hxy : L x y)
    (z : Z → ImplicitInput K answerBits)
    (hfar : γ ≤ Probability.eventProb (fun z0 : Z => IsFarFromLanguage L x (z z0) δ)) :
    ∃ π : Fin proofLen → Fin (2 ^ answerBits),
      γ * ρ ≤ Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand =>
        RobustLTC.relativeDistance
          (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
          (V.toQueryVerifier.localView x (combineProof y π) R))) := by
  classical
  obtain ⟨π, hπ⟩ := V.completeness x y hxy
  refine ⟨π, ?_⟩
  let P : Z → Prop := fun z0 => IsFarFromLanguage L x (z z0) δ
  let d : Z → Rand → ℝ := fun z0 R =>
    V.localDistToAccept x (combineProof (z z0) π) R
  have hpointView : ∀ z0 R,
      d z0 R ≤ RobustLTC.relativeDistance
        (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
        (V.toQueryVerifier.localView x (combineProof y π) R) := by
    intro z0 R
    have hcandidate : V.toQueryVerifier.acceptLocal x R
        (V.toQueryVerifier.localView x (combineProof y π) R) := by
      exact hπ R
    exact RobustLTC.distanceToCode_le hcandidate
  have hpointNonneg : ∀ z0, 0 ≤ Probability.avg (fun R : Rand => d z0 R) := by
    intro z0
    calc
      0 = Probability.avg (fun _ : Rand => (0 : ℝ)) := by
        symm
        exact Probability.avg_const 0
      _ ≤ Probability.avg (fun R : Rand => d z0 R) := by
        apply Probability.avg_le_avg
        intro R
        exact RobustLTC.distanceToCode_nonneg _ _
  have hpointFar : ∀ z0, ρ * (if P z0 then (1 : ℝ) else 0) ≤
      Probability.avg (fun R : Rand => d z0 R) := by
    intro z0
    by_cases hz : P z0
    · simp only [hz, ite_true, mul_one]
      exact hrobust x (z z0) hz π
    · simp only [hz, ite_false, mul_zero]
      exact hpointNonneg z0
  have hlower : ρ * Probability.eventProb P ≤
      Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand => d z0 R)) := by
    have havg := Probability.avg_le_avg hpointFar
    have hlhs : Probability.avg (fun z0 : Z => ρ * (if P z0 then (1 : ℝ) else 0)) =
        ρ * Probability.eventProb P := by
      rw [Probability.avg_mul_left, eventProb_eq_avg_ite]
    rw [hlhs] at havg
    exact havg
  have hprob : γ * ρ ≤ ρ * Probability.eventProb P := by
    have hmul := mul_le_mul_of_nonneg_right hfar hρ0
    nlinarith [hmul]
  have hupper : Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand => d z0 R)) ≤
      Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand =>
        RobustLTC.relativeDistance
          (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
          (V.toQueryVerifier.localView x (combineProof y π) R))) := by
    apply Probability.avg_le_avg
    intro z0
    apply Probability.avg_le_avg
    intro R
    exact hpointView z0 R
  exact hprob.trans (hlower.trans hupper)

/-- A finite Hamming-distance calculation used by Proposition 2.15.  If every coordinate of a
finite perturbation source disagrees with a fixed word with probability at most `δ'`, then the
expected relative distance of the perturbed word from that fixed word is at most `δ'`. -/
theorem avg_relativeDistance_le_of_coordinate_noise
    {Z Alphabet : Type*} [Fintype Z] [Fintype Alphabet] [DecidableEq Alphabet]
    {q : ℕ} (a : Z → Fin q → Alphabet) (b : Fin q → Alphabet)
    {δ' : ℝ} (hδ'0 : 0 ≤ δ')
    (hcoord : ∀ j : Fin q, Probability.eventProb (fun z : Z => a z j ≠ b j) ≤ δ') :
    Probability.avg (fun z : Z => RobustLTC.relativeDistance (a z) b) ≤ δ' := by
  classical
  by_cases hq : q = 0
  · subst q
    simpa [RobustLTC.relativeDistance, RobustLTC.hammingDistance, Probability.avg] using hδ'0
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
    have hcard : ∀ z : Z,
        RobustLTC.hammingDistance (a z) b =
          ∑ j : Fin q, (if a z j ≠ b j then (1 : ℕ) else 0) := by
      intro z
      unfold RobustLTC.hammingDistance
      exact Finset.card_filter _ _
    have havgHam : Probability.avg (fun z : Z =>
        (RobustLTC.hammingDistance (a z) b : ℝ)) =
        ∑ j : Fin q, Probability.eventProb (fun z : Z => a z j ≠ b j) := by
      calc
        Probability.avg (fun z : Z =>
            (RobustLTC.hammingDistance (a z) b : ℝ)) =
            Probability.avg (fun z : Z =>
              ((∑ j : Fin q, (if a z j ≠ b j then (1 : ℕ) else 0) : ℕ) : ℝ)) := by
                apply congrArg Probability.avg
                funext z
                rw [hcard z]
        _ = Probability.avg (fun z : Z =>
              ∑ j : Fin q, (if a z j ≠ b j then (1 : ℝ) else 0)) := by
                congr 1
                funext z
                rw [Nat.cast_sum]
                simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        _ = ∑ j : Fin q, Probability.avg (fun z : Z =>
              if a z j ≠ b j then (1 : ℝ) else 0) := by
                exact Probability.avg_sum_comm _
        _ = ∑ j : Fin q, Probability.eventProb (fun z : Z => a z j ≠ b j) := by
          apply Finset.sum_congr rfl
          intro j _hj
          exact eventProb_eq_avg_ite (fun z : Z => a z j ≠ b j)
    have hsum : (∑ j : Fin q, Probability.eventProb (fun z : Z => a z j ≠ b j)) ≤
        ∑ _j : Fin q, δ' := by
      exact Finset.sum_le_sum (fun j _hj => hcoord j)
    calc
      Probability.avg (fun z : Z => RobustLTC.relativeDistance (a z) b) =
          (1 / (q : ℝ)) * Probability.avg (fun z : Z =>
            (RobustLTC.hammingDistance (a z) b : ℝ)) := by
              unfold RobustLTC.relativeDistance
              simp only [Fintype.card_fin]
              rw [show (fun z : Z =>
                (RobustLTC.hammingDistance (a z) b : ℝ) / (q : ℝ)) =
                (fun z : Z => (1 / (q : ℝ)) *
                  (RobustLTC.hammingDistance (a z) b : ℝ)) by
                    funext z
                    field_simp
              , Probability.avg_mul_left]
      _ = (1 / (q : ℝ)) *
          (∑ j : Fin q, Probability.eventProb (fun z : Z => a z j ≠ b j)) := by
            rw [havgHam]
      _ ≤ (1 / (q : ℝ)) * (∑ _j : Fin q, δ') := by
            exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = δ' := by
            simp [Finset.sum_const, hqR.ne']

/-- **Proposition 2.15, query/noise upper-bound step.**

For a fixed proof and pair of implicit inputs that differ only in the input block, if every input
coordinate changes with probability at most `δ'`, then the joint local-view distance is at most
`δ'`.  The proof follows the paper: split each query into its input and proof cases, expand the
relative Hamming distance into query-coordinate indicators, and commute the finite averages. -/
theorem avg_localViewDistance_le_of_coordinate_noise
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {Z : Type*} [Fintype Z] [Nonempty Z] {δ' : ℝ}
    (x : X) (y : ImplicitInput K answerBits) (z : Z → ImplicitInput K answerBits)
    (π : Fin proofLen → Fin (2 ^ answerBits)) (hδ'0 : 0 ≤ δ')
    (hnoise : ∀ k : Fin K, Probability.eventProb (fun z0 : Z => z z0 k ≠ y k) ≤ δ') :
    Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand =>
      RobustLTC.relativeDistance
        (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
        (V.toQueryVerifier.localView x (combineProof y π) R))) ≤ δ' := by
  classical
  have hcoord : ∀ R : Rand, ∀ j : Fin queryCount,
      Probability.eventProb (fun z0 : Z =>
        V.toQueryVerifier.localView x (combineProof (z z0) π) R j ≠
          V.toQueryVerifier.localView x (combineProof y π) R j) ≤ δ' := by
    intro R j
    let pos := V.toQueryVerifier.query x R j
    change Probability.eventProb (fun z0 : Z =>
      combineProof (z z0) π pos ≠ combineProof y π pos) ≤ δ'
    induction pos using Fin.addCases with
    | left k =>
        simpa [combineProof] using hnoise k
    | right p =>
        simpa [combineProof] using hδ'0
  have hfixed : ∀ R : Rand, Probability.avg (fun z0 : Z =>
      RobustLTC.relativeDistance
        (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
        (V.toQueryVerifier.localView x (combineProof y π) R)) ≤ δ' := by
    intro R
    apply avg_relativeDistance_le_of_coordinate_noise
    · exact hδ'0
    · intro j
      exact hcoord R j
  calc
    Probability.avg (fun z0 : Z => Probability.avg (fun R : Rand =>
        RobustLTC.relativeDistance
          (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
          (V.toQueryVerifier.localView x (combineProof y π) R))) =
        Probability.avg (fun R : Rand => Probability.avg (fun z0 : Z =>
          RobustLTC.relativeDistance
            (V.toQueryVerifier.localView x (combineProof (z z0) π) R)
            (V.toQueryVerifier.localView x (combineProof y π) R))) := by
              exact Probability.avg_avg_comm _
    _ ≤ Probability.avg (fun _ : Rand => δ') := by
          apply Probability.avg_le_avg
          intro R
          exact hfixed R
    _ = δ' := Probability.avg_const δ'

/-- **Proposition 2.15, coordinate-noise formulation.**

If a valid pair has a perturbation source that is `δ`-far from the language with probability at
least `γ`, and every input coordinate is changed with probability at most `δ'`, then the expected
robustness parameter satisfies `ρ ≤ δ' / γ` (for `γ > 0`).  The two finite-average inequalities
used here are the lower-bound and query/noise steps immediately above. -/
theorem robustSoundness_le_coordinateNoiseRadius_div_farProb
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {Z : Type*} [Fintype Z] [Nonempty Z]
    {ρ γ δ' : ℝ} (hρ0 : 0 ≤ ρ) (hγ0 : 0 < γ)
    (hrobust : V.RobustSoundness ρ)
    (x : X) (y : ImplicitInput K answerBits) (hxy : L x y)
    (z : Z → ImplicitInput K answerBits)
    (hfar : γ ≤ Probability.eventProb (fun z0 : Z => IsFarFromLanguage L x (z z0) δ))
    (hδ'0 : 0 ≤ δ')
    (hnoise : ∀ k : Fin K, Probability.eventProb (fun z0 : Z => z z0 k ≠ y k) ≤ δ') :
    ρ ≤ δ' / γ := by
  obtain ⟨π, hlower⟩ := robustSoundness_mul_farProb_le_avg_localViewDistance
    V hρ0 hrobust x y hxy z hfar
  have hupper := avg_localViewDistance_le_of_coordinate_noise
    V x y z π hδ'0 hnoise
  have hmul : γ * ρ ≤ δ' := hlower.trans hupper
  rw [le_div_iff₀ hγ0]
  nlinarith [hmul]

/-- **Reverse-Markov threshold bound.** Under expected robustness `RobustSoundness ρ`, the
probability that the outer random string `R1` is "bad" (local distance below `level`) is at
most `(1 - ρ) / (1 - level)`.

The same reverse-Markov argument appears as `div_le_eventProb_of_avg_ge` in `PCP.MRLowDegree`.
The bound is `(1-ρ)/(1-δ2)`, not `s1`, which is why the `s1 + s2` bound of `compositionTheorem`
needs the probabilistic `RobustSoundnessProb` rather than `RobustSoundness`. -/
theorem badR1_eventProb_le
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {ρ : ℝ} (hrobust : V.RobustSoundness ρ)
    {x : X} {y : ImplicitInput K answerBits} (hfar : IsFarFromLanguage L x y δ)
    (π : Fin proofLen → Fin (2 ^ answerBits))
    {level : ℝ} (hlevel : level < 1) :
    Probability.eventProb (fun R : Rand => V.localDistToAccept x (combineProof y π) R < level)
      ≤ (1 - ρ) / (1 - level) := by
  classical
  set d : Rand → ℝ := fun R => V.localDistToAccept x (combineProof y π) R with hd
  have hbound : ρ ≤ Probability.avg d := hrobust x y hfar π
  have hpoint : ∀ R : Rand, (1 - level) * (if d R < level then (1 : ℝ) else 0) ≤ 1 - d R := by
    intro R
    have h1 : d R ≤ 1 := V.localDistToAccept_le_one x (combineProof y π) R
    by_cases h : d R < level
    · simp only [h, ite_true]
      nlinarith
    · simp only [h, ite_false]
      nlinarith
  have hsum : Probability.avg (fun R : Rand => (1 - level) * (if d R < level then (1 : ℝ) else 0)) ≤
      Probability.avg (fun R : Rand => 1 - d R) := Probability.avg_le_avg hpoint
  have hlhs : Probability.avg (fun R : Rand => (1 - level) * (if d R < level then (1 : ℝ) else 0)) =
      (1 - level) * Probability.eventProb (fun R : Rand => d R < level) := by
    rw [Probability.avg_mul_left, eventProb_eq_avg_ite]
  have hrhs : Probability.avg (fun R : Rand => 1 - d R) = 1 - Probability.avg d := by
    have hsub := Probability.avg_sub (fun _ : Rand => (1 : ℝ)) d
    rwa [Probability.avg_const] at hsub
  rw [hlhs, hrhs] at hsum
  have hlevelpos : (0 : ℝ) < 1 - level := by linarith
  rw [le_div_iff₀ hlevelpos]
  nlinarith [hsum, hbound]

end PCPPVerifier

/-- **Abstract fiber-combination lemma** for the Composition Theorem's soundness half: given a
bound `B` on the probability of a "bad" outer random string (one where the inner-verifier
soundness hypothesis does not apply), and an inner-soundness bound `s2 ∈ [0,1]` applicable on
every "good" outer random string, the combined acceptance probability over the product randomness
is at most `B + s2`.

The lemma is generic (no `PCPPVerifier` structure, proof-length encoding, or completeness):
it is the probabilistic core of Theorem 2.7's soundness argument, used both by
`compositionTheorem` and by the robust soundness of the composed verifier. -/
theorem eventProb_prod_le_of_badFiber_and_innerSoundness
    {Rand1 Rand2 : Type*} [Fintype Rand1] [Nonempty Rand1] [Fintype Rand2]
    {d : Rand1 → ℝ} {level B s2 : ℝ} (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1)
    (hBad : Probability.eventProb (fun R1 : Rand1 => d R1 < level) ≤ B)
    (accept2 : Rand1 → Rand2 → Prop)
    (hinner : ∀ R1, level ≤ d R1 → Probability.eventProb (accept2 R1) ≤ s2) :
    Probability.eventProb (fun p : Rand1 × Rand2 => accept2 p.1 p.2) ≤ B + s2 := by
  classical
  have hfiber : ∀ R1 : Rand1, Probability.eventProb (accept2 R1) ≤
      s2 + (1 - s2) * (if d R1 < level then (1 : ℝ) else 0) := by
    intro R1
    by_cases h : d R1 < level
    · simp only [h, ite_true, mul_one]
      linarith [Probability.eventProb_le_one (accept2 R1)]
    · simp only [h, ite_false, mul_zero, add_zero]
      exact hinner R1 (not_lt.mp h)
  have hstep1 : Probability.eventProb (fun p : Rand1 × Rand2 => accept2 p.1 p.2)
      = Probability.avg (fun R1 : Rand1 => Probability.eventProb (accept2 R1)) :=
    Probability.eventProb_prod_eq_avg_right (fun p : Rand1 × Rand2 => accept2 p.1 p.2)
  have hstep2 : Probability.avg (fun R1 : Rand1 => Probability.eventProb (accept2 R1)) ≤
      Probability.avg (fun R1 : Rand1 => s2 + (1 - s2) * (if d R1 < level then (1 : ℝ) else 0)) :=
    Probability.avg_le_avg hfiber
  have hstep3 : Probability.avg (fun R1 : Rand1 => s2 + (1 - s2) * (if d R1 < level then (1 : ℝ) else 0))
      = s2 + (1 - s2) * Probability.eventProb (fun R1 : Rand1 => d R1 < level) := by
    rw [Probability.avg_const_add, Probability.avg_mul_left, eventProb_eq_avg_ite]
  have hB0 : 0 ≤ B := le_trans (Probability.eventProb_nonneg _) hBad
  have hstep4 : s2 + (1 - s2) * Probability.eventProb (fun R1 : Rand1 => d R1 < level) ≤ B + s2 := by
    have h5 : (1 - s2) * Probability.eventProb (fun R1 : Rand1 => d R1 < level) ≤ (1 - s2) * B :=
      mul_le_mul_of_nonneg_left hBad (by linarith)
    nlinarith [h5]
  linarith [hstep1, hstep2, hstep3, hstep4]

namespace PCPPVerifier

variable {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {L : PairLanguage X K answerBits} {δ s : ℝ}

/-- **Composition Theorem soundness half, Markov form.** Combines `badR1_eventProb_le` with
`eventProb_prod_le_of_badFiber_and_innerSoundness`: given `RobustSoundness ρ` for the outer
verifier and an inner-acceptance predicate meeting inner soundness `s2` whenever the outer local
distance is `≥ δ2`, the combined acceptance probability is at most `(1 - ρ) / (1 - δ2) + s2`.

This is the bound available from the expected-distance hypothesis `RobustSoundness`; it is
not `s1 + s2`, which `compositionTheorem` obtains from the probabilistic `RobustSoundnessProb`. -/
theorem compositionSoundnessMarkovBound
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) [Nonempty Rand]
    {ρ : ℝ} (hrobust : V.RobustSoundness ρ)
    {x : X} {y : ImplicitInput K answerBits} (hfar : IsFarFromLanguage L x y δ)
    (π : Fin proofLen → Fin (2 ^ answerBits))
    {δ2 s2 : ℝ} (hδ2lt1 : δ2 < 1) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1)
    {Rand2 : Type*} [Fintype Rand2] (accept2 : Rand → Rand2 → Prop)
    (hinner : ∀ R1, δ2 ≤ V.localDistToAccept x (combineProof y π) R1 →
      Probability.eventProb (accept2 R1) ≤ s2) :
    Probability.eventProb (fun p : Rand × Rand2 => accept2 p.1 p.2) ≤ (1 - ρ) / (1 - δ2) + s2 :=
  eventProb_prod_le_of_badFiber_and_innerSoundness hs2_0 hs2_1
    (badR1_eventProb_le V hrobust hfar π hδ2lt1) accept2 hinner

end PCPPVerifier

/-! ### Composition Theorem construction

This section builds the composed verifier for **Theorem 2.7**. The combined
proof carries one inner proof *per outer random string* `R1 : Rand1` (proof length
`proofLen1 + Fintype.card Rand1 * proofLen2`), and soundness uses `RobustSoundnessProb` (the
paper's Definition 2.6) to get the `s1 + s2` bound with no Markov slack.

The inner reduction is applied **once**, to the "bundled" pair language over explicit input
`X × Rand1` (rather than once per `R1`, which would force the inner randomness type `Rand2` to vary
with `R1`, i.e. a dependent sigma type): `HasPCPPVerifierOfSize`'s bare `∀ X' K' L', ∃ Rand' ...`
shape already licenses this, since `X × Rand1` together with the language `compositionInnerLang`
below is a single valid `(X', K', L')` triple. This keeps `Rand3 = Rand1 × Rand2` a plain product,
with `Rand2` uniform in `x` and `R1`.

The combined oracle is `(y, π)` with `π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → ...`,
laid out as `Vout`'s own proof block (`proofLen1`) followed by `Fintype.card Rand1` blocks of size
`proofLen2` (one inner proof per `R1`, reindexed via `finProdFinEquiv`/`Fintype.equivFin`). The
composed verifier's query map (`compositionQueryPos`) translates each of the inner verifier's own
`q1 + proofLen2` query positions into a position in this combined oracle: positions `< q1` chase
through `Vout`'s own query map into the shared `(y, π1)` block (`compositionOuterEmbed`), and
positions `≥ q1` land in the `R1`-th inner-proof block. -/

/-- The inner pair language the composition applies the inner reduction to: the explicit input is
the pair `(x, R1)` picking out *which* outer random string's local view is being certified, and
the "language" is exactly "`Vout`'s local decision predicate accepts". -/
def compositionInnerLang {X : Type*} {K proofLen1 answerBits q1 : ℕ} {Rand1 : Type*}
    [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1) :
    PairLanguage (X × Rand1) q1 answerBits :=
  fun p y' => Vout.toQueryVerifier.acceptLocal p.1 p.2 y'

/-- Embed a position of `Vout`'s own combined oracle (`Fin (K + proofLen1)`) into the composed
oracle `Fin (K + (proofLen1 + Fintype.card Rand1 * proofLen2))`: the `y`-block embeds directly, and
`Vout`'s own proof block `proofLen1` embeds as the first sub-block of the composed proof. -/
def compositionOuterEmbed (proofLen1 : ℕ) (Rand1 : Type*) [Fintype Rand1] (proofLen2 K : ℕ) :
    Fin (K + proofLen1) → Fin (K + (proofLen1 + Fintype.card Rand1 * proofLen2)) :=
  Fin.addCases
    (fun kK : Fin K => Fin.castAdd (proofLen1 + Fintype.card Rand1 * proofLen2) kK)
    (fun kP1 : Fin proofLen1 => Fin.natAdd K (Fin.castAdd (Fintype.card Rand1 * proofLen2) kP1))

/-- Extract the shared, `Vout`-facing block of a composed proof. -/
def compositionExtractOuter {answerBits proofLen1 proofLen2 : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits)) :
    Fin proofLen1 → Fin (2 ^ answerBits) :=
  fun i => π (Fin.castAdd (Fintype.card Rand1 * proofLen2) i)

/-- Extract the `R1`-th inner-proof block of a composed proof. -/
def compositionExtractInner {answerBits proofLen1 proofLen2 : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (R1 : Rand1) : Fin proofLen2 → Fin (2 ^ answerBits) :=
  fun j => π (Fin.natAdd proofLen1 (finProdFinEquiv (Fintype.equivFin Rand1 R1, j)))

theorem combineProof_compositionOuterEmbed {answerBits K proofLen1 proofLen2 : ℕ}
    (Rand1 : Type*) [Fintype Rand1]
    (y : ImplicitInput K answerBits)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (pos1 : Fin (K + proofLen1)) :
    combineProof y π (compositionOuterEmbed proofLen1 Rand1 proofLen2 K pos1)
      = combineProof y (compositionExtractOuter Rand1 π) pos1 := by
  induction pos1 using Fin.addCases with
  | left kK => simp [compositionOuterEmbed, combineProof]
  | right kP1 => simp [compositionOuterEmbed, compositionExtractOuter, combineProof]

/-- Translate a query position of the inner verifier (an index into its own combined oracle,
`Fin (q1 + proofLen2)`) into a position in the composed oracle: an index `< q1` refers to one of
the `q1` positions `Vout` itself queries at `R1` (chased through `compositionOuterEmbed`), and an
index `≥ q1` refers to the `R1`-th `proofLen2`-sized inner-proof block. -/
def compositionQueryPos {q1 proofLen1 proofLen2 K : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (query1 : Rand1 → Fin q1 → Fin (K + proofLen1)) (R1 : Rand1) (idx1 : Fin (q1 + proofLen2)) :
    Fin (K + (proofLen1 + Fintype.card Rand1 * proofLen2)) :=
  Fin.addCases
    (fun k : Fin q1 => compositionOuterEmbed proofLen1 Rand1 proofLen2 K (query1 R1 k))
    (fun j2 : Fin proofLen2 =>
      Fin.natAdd K (Fin.natAdd proofLen1 (finProdFinEquiv (Fintype.equivFin Rand1 R1, j2))))
    idx1

theorem compositionQueryPos_left {q1 proofLen1 proofLen2 K : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (query1 : Rand1 → Fin q1 → Fin (K + proofLen1)) (R1 : Rand1) (k : Fin q1) :
    compositionQueryPos Rand1 query1 R1 (Fin.castAdd proofLen2 k)
      = compositionOuterEmbed proofLen1 Rand1 proofLen2 K (query1 R1 k) := by
  simp [compositionQueryPos]

theorem compositionQueryPos_right {q1 proofLen1 proofLen2 K : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (query1 : Rand1 → Fin q1 → Fin (K + proofLen1)) (R1 : Rand1) (j2 : Fin proofLen2) :
    compositionQueryPos Rand1 query1 R1 (Fin.natAdd q1 j2)
      = Fin.natAdd K (Fin.natAdd proofLen1 (finProdFinEquiv (Fintype.equivFin Rand1 R1, j2))) := by
  simp [compositionQueryPos]

/-- Index-translation correctness: reading the composed oracle at a translated inner
query position agrees with reading the "combined view" oracle `(Vout's local view at R1, R1's own
inner proof block)` directly at the original inner query position. -/
theorem combineProof_compositionQueryPos {answerBits q1 proofLen1 proofLen2 K : ℕ}
    (Rand1 : Type*) [Fintype Rand1]
    (query1 : Rand1 → Fin q1 → Fin (K + proofLen1))
    (y : ImplicitInput K answerBits)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (R1 : Rand1) (idx1 : Fin (q1 + proofLen2)) :
    combineProof y π (compositionQueryPos Rand1 query1 R1 idx1)
      = combineProof (fun k => combineProof y (compositionExtractOuter Rand1 π) (query1 R1 k))
          (compositionExtractInner Rand1 π R1) idx1 := by
  induction idx1 using Fin.addCases with
  | left k =>
    rw [compositionQueryPos_left, combineProof_compositionOuterEmbed]
    simp [combineProof]
  | right j2 =>
    rw [compositionQueryPos_right]
    simp [combineProof, compositionExtractInner]

/-- The composed `QueryPCPVerifier`: query positions are translated via `compositionQueryPos`, and
local acceptance is delegated directly to the inner verifier `V2` at `(x, R1)`. `validProof` is
unused by `PCPPVerifier`'s completeness/soundness (both are phrased directly via `accepts`), so it
is set to the trivial predicate. -/
def compositionQueryVerifier {X : Type*} {K proofLen1 answerBits q1 : ℕ} {Rand1 : Type*}
    [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2) :
    QueryPCPVerifier X (K + (proofLen1 + Fintype.card Rand1 * proofLen2)) answerBits q2
      (Rand1 × Rand2) where
  query := fun x p j =>
    compositionQueryPos Rand1 (Vout.toQueryVerifier.query x) p.1
      (V2.toQueryVerifier.query (x, p.1) p.2 j)
  acceptLocal := fun x p ans => V2.toQueryVerifier.acceptLocal (x, p.1) p.2 ans
  validProof := fun _ _ => True

theorem compositionQueryVerifier_localView {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (x : X) (y : ImplicitInput K answerBits)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (R1 : Rand1) (R2 : Rand2) :
    (compositionQueryVerifier Vout V2).localView x (combineProof y π) (R1, R2)
      = V2.toQueryVerifier.localView (x, R1)
          (combineProof
            (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π))
              R1)
            (compositionExtractInner Rand1 π R1)) R2 := by
  funext j
  show combineProof y π (compositionQueryPos Rand1 (Vout.toQueryVerifier.query x) R1
    (V2.toQueryVerifier.query (x, R1) R2 j)) = _
  rw [combineProof_compositionQueryPos]
  rfl

theorem compositionQueryVerifier_accepts {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (x : X) (y : ImplicitInput K answerBits)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (R1 : Rand1) (R2 : Rand2) :
    (compositionQueryVerifier Vout V2).accepts x (combineProof y π) (R1, R2)
      ↔ V2.toQueryVerifier.accepts (x, R1)
          (combineProof
            (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π))
              R1)
            (compositionExtractInner Rand1 π R1)) R2 := by
  unfold QueryPCPVerifier.accepts
  rw [compositionQueryVerifier_localView]
  rfl

/-- Reassemble a combined proof from `Vout`'s own proof block and an `R1`-indexed family of inner
proof blocks; the constructive witness `compositionTheorem`'s completeness half produces. -/
def compositionCombinedProof {answerBits proofLen1 proofLen2 : ℕ} (Rand1 : Type*) [Fintype Rand1]
    (π1 : Fin proofLen1 → Fin (2 ^ answerBits))
    (π2 : Rand1 → Fin proofLen2 → Fin (2 ^ answerBits)) :
    Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits) :=
  Fin.append π1 (fun k =>
    π2 ((Fintype.equivFin Rand1).symm (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

theorem compositionExtractOuter_combinedProof {answerBits proofLen1 proofLen2 : ℕ}
    (Rand1 : Type*) [Fintype Rand1]
    (π1 : Fin proofLen1 → Fin (2 ^ answerBits))
    (π2 : Rand1 → Fin proofLen2 → Fin (2 ^ answerBits)) :
    compositionExtractOuter Rand1 (compositionCombinedProof Rand1 π1 π2) = π1 := by
  funext i
  simp [compositionExtractOuter, compositionCombinedProof]

theorem compositionExtractInner_combinedProof {answerBits proofLen1 proofLen2 : ℕ}
    (Rand1 : Type*) [Fintype Rand1]
    (π1 : Fin proofLen1 → Fin (2 ^ answerBits))
    (π2 : Rand1 → Fin proofLen2 → Fin (2 ^ answerBits))
    (R1 : Rand1) :
    compositionExtractInner Rand1 (compositionCombinedProof Rand1 π1 π2) R1 = π2 R1 := by
  funext j
  unfold compositionExtractInner compositionCombinedProof
  rw [Fin.append_right, Equiv.symm_apply_apply]
  simp

/-- **Theorem 2.7** (Composition Theorem).

An outer PCPP verifier `Vout` for `L`, robust with the *probabilistic* robustness parameter `ρ`
(`RobustSoundnessProb ρ s1`, the paper's Definition 2.6, not the weaker expected-distance
`RobustSoundness`), composed with an inner PCPP reduction applicable to any pair language whose
implicit input has length at most `q1` (in particular, applicable to `Vout`'s own local views) and
proximity `δ2 ≤ ρ`, yields a new PCPP verifier for `L` with the outer proximity `δ1`, combined
soundness error `s1 + s2`, and combined proof length `proofLen1 + Fintype.card Rand1 * proofLen2`
(one inner proof per outer random string, the standard PCP composition construction; a single
inner proof of length `proofLen2` could not serve every outer random string at once, so
`proofLen1 + proofLen2` would not support completeness).

`[Nonempty Rand1]` and `0 ≤ s2 ≤ 1` are mild added hypotheses (as in
`PCP.DinurReingold.composeRobust`): the former is needed by
`eventProb_prod_le_of_badFiber_and_innerSoundness`'s fiber-combination argument (an empty outer
randomness type makes "probability of a bad `R1`" degenerate), and the latter pins `s2` to its
range as an acceptance-probability bound.

`X` and `Rand1` are pinned to `Type` (rather than the rest of this file's `Type*`) because the
inner reduction is applied once, uniformly, to the explicit input `X × Rand1`
(see the section docstring above), and `HasPCPPVerifierOfSize` itself universally quantifies its
explicit-input type over `Type` (not `Type*`). -/
theorem compositionTheorem {X : Type} {K proofLen1 answerBits q1 : ℕ} {Rand1 : Type}
    [Fintype Rand1] [Nonempty Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1)
    {proofLen2 q2 : ℕ} {δ2 s2 : ℝ} (hVin : HasPCPPVerifierOfSize q1 proofLen2 answerBits q2 δ2 s2)
    (hδ2 : δ2 ≤ ρ) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1) :
    ∃ (Rand3 : Type) (_ : Fintype Rand3),
      Nonempty (PCPPVerifier X K (proofLen1 + Fintype.card Rand1 * proofLen2) answerBits q2 Rand3
        L δ1 (s1 + s2)) := by
  obtain ⟨Rand2, instRand2, ⟨V2⟩⟩ := hVin (X × Rand1) q1 le_rfl (compositionInnerLang Vout)
  refine ⟨Rand1 × Rand2, inferInstance, ⟨⟨compositionQueryVerifier Vout V2, ?_, ?_⟩⟩⟩
  · -- Completeness: build a separate inner proof `π2 R1` for every `R1 : Rand1`, then reassemble.
    intro x y hLxy
    obtain ⟨π1, hπ1⟩ := Vout.completeness x y hLxy
    have hex2 : ∀ R1 : Rand1, ∃ π2i : Fin proofLen2 → Fin (2 ^ answerBits),
        ∀ R2, V2.toQueryVerifier.accepts (x, R1)
          (combineProof (Vout.toQueryVerifier.localView x (combineProof y π1) R1) π2i) R2 := by
      intro R1
      exact V2.completeness (x, R1) _ (hπ1 R1)
    choose π2 hπ2 using hex2
    refine ⟨compositionCombinedProof Rand1 π1 π2, ?_⟩
    rintro ⟨R1, R2⟩
    rw [compositionQueryVerifier_accepts, compositionExtractOuter_combinedProof,
      compositionExtractInner_combinedProof]
    exact hπ2 R1 R2
  · -- Soundness: `Pr[bad R1] ≤ s1` directly from `RobustSoundnessProb` (no Markov slack), combined
    -- with `V2`'s own soundness on every "good" `R1` via
    -- `eventProb_prod_le_of_badFiber_and_innerSoundness`.
    intro x y hfar π
    set outerπ1 := compositionExtractOuter Rand1 π with houter
    have hbad : Probability.eventProb (fun R1 : Rand1 =>
        Vout.localDistToAccept x (combineProof y outerπ1) R1 < δ2) ≤ s1 := by
      refine le_trans (Probability.eventProb_mono (E := fun R1 : Rand1 =>
        Vout.localDistToAccept x (combineProof y outerπ1) R1 < δ2)
        (F := fun R1 : Rand1 => Vout.localDistToAccept x (combineProof y outerπ1) R1 ≤ ρ)
        (fun R1 h => by linarith)) ?_
      exact hrobust x y hfar outerπ1
    have hinner : ∀ R1 : Rand1, δ2 ≤ Vout.localDistToAccept x (combineProof y outerπ1) R1 →
        Probability.eventProb (fun R2 : Rand2 => V2.toQueryVerifier.accepts (x, R1)
          (combineProof (Vout.toQueryVerifier.localView x (combineProof y outerπ1) R1)
            (compositionExtractInner Rand1 π R1)) R2) ≤ s2 := by
      intro R1 hge
      apply V2.soundness (x, R1) (Vout.toQueryVerifier.localView x (combineProof y outerπ1) R1)
      intro y' hy'
      have hle := RobustLTC.distanceToCode_le
        (C := {w | Vout.toQueryVerifier.acceptLocal x R1 w})
        (r := Vout.toQueryVerifier.localView x (combineProof y outerπ1) R1) hy'
      have hunfold : Vout.localDistToAccept x (combineProof y outerπ1) R1
          = RobustLTC.distanceToCode {w | Vout.toQueryVerifier.acceptLocal x R1 w}
            (Vout.toQueryVerifier.localView x (combineProof y outerπ1) R1) := rfl
      rw [hunfold] at hge
      linarith
    have hcomb := eventProb_prod_le_of_badFiber_and_innerSoundness hs2_0 hs2_1 hbad
      (fun R1 : Rand1 => fun R2 : Rand2 => V2.toQueryVerifier.accepts (x, R1)
        (combineProof (Vout.toQueryVerifier.localView x (combineProof y outerπ1) R1)
          (compositionExtractInner Rand1 π R1)) R2) hinner
    have heq : Probability.eventProb (fun p : Rand1 × Rand2 =>
        (compositionQueryVerifier Vout V2).accepts x (combineProof y π) p)
        = Probability.eventProb (fun p : Rand1 × Rand2 => V2.toQueryVerifier.accepts (x, p.1)
          (combineProof (Vout.toQueryVerifier.localView x (combineProof y outerπ1) p.1)
            (compositionExtractInner Rand1 π p.1)) p.2) := by
      apply le_antisymm
      · exact Probability.eventProb_mono
          (fun p h => (compositionQueryVerifier_accepts Vout V2 x y π p.1 p.2).mp h)
      · exact Probability.eventProb_mono
          (fun p h => (compositionQueryVerifier_accepts Vout V2 x y π p.1 p.2).mpr h)
    show Probability.eventProb (fun R : Rand1 × Rand2 =>
      (compositionQueryVerifier Vout V2).accepts x (combineProof y π) R) ≤ s1 + s2
    rw [heq]
    exact hcomb

/-- The explicit inputs of the Circuit Value problem used by `exists_mainConstruct`.

`k` is the number of input wires, padded to the paper's size parameter `n`; the equality on
`numVars` makes the straight-line circuit model have exactly `n` gate slots. -/
def CircuitValueInput (n : ℕ) :=
  Σ k : {k : ℕ // k ≤ n}, {C : PCP.Circuit k.1 // C.numVars = k.1 + n}

/-- Circuit Value for the finite binary encoding used by `exists_mainConstruct`.

The oracle has `n` binary coordinates. A circuit with `k ≤ n` input wires reads the first `k`
coordinates, and ignores the padding. -/
def circuitValueLanguage (n : ℕ) :
    PairLanguage (CircuitValueInput n) n 1 :=
  fun C y =>
    C.2.1.satByInput (fun i => decide (y (Fin.castLE C.1.2 i) = 1))

/-- Extend a Boolean assignment on the first `k` input positions, preserving a padded word on
the remaining positions. -/
def padBinaryInput {n k : ℕ} (y : Fin n → Fin 2)
    (inp : Fin k → Bool) : Fin n → Fin 2 :=
  fun j => if hj : (j : ℕ) < k then
    if inp ⟨j, hj⟩ then 1 else 0
  else y j

theorem hammingDistance_padBinaryInput
    {n k : ℕ} (hk : k ≤ n) (y : Fin n → Fin 2) (inp : Fin k → Bool) :
    RobustLTC.hammingDistance y (padBinaryInput y inp) =
      RobustLTC.hammingDistance
        (fun i : Fin k => y (Fin.castLE hk i))
        (fun i => if inp i then 1 else 0) := by
  classical
  unfold RobustLTC.hammingDistance
  let s : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => y j ≠ padBinaryInput y inp j)
  let t : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => y (Fin.castLE hk i) ≠
      (if inp i then 1 else 0))
  change s.card = t.card
  symm
  apply Finset.card_bij (s := t) (t := s) (fun i _ => Fin.castLE hk i)
  · intro i hi
    have hi' : y (Fin.castLE hk i) ≠ (if inp i then 1 else 0) := by
      exact (Finset.mem_filter.mp (show i ∈ t from hi)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [padBinaryInput, i.isLt] using hi'
  · intro i₁ hi₁ i₂ hi₂ heq
    apply Fin.ext
    simpa using congrArg Fin.val heq
  · intro j hj
    have hj' : y j ≠ padBinaryInput y inp j := by
      exact (Finset.mem_filter.mp (show j ∈ s from hj)).2
    by_cases hjk : (j : ℕ) < k
    · refine ⟨⟨j, hjk⟩, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [padBinaryInput, hjk] using hj'
      · rfl
    · simp [padBinaryInput, hjk] at hj'

theorem relativeDistance_padBinaryInput
    {n k : ℕ} (hk : k ≤ n) (y : Fin n → Fin 2) (inp : Fin k → Bool) :
    RobustLTC.relativeDistance y (padBinaryInput y inp) =
      (k : ℝ) / n *
        RobustLTC.relativeDistance
          (fun i : Fin k => y (Fin.castLE hk i))
          (fun i => if inp i then 1 else 0) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst k
    simp [padBinaryInput, RobustLTC.relativeDistance,
      RobustLTC.hammingDistance]
  · rw [RobustLTC.relativeDistance, RobustLTC.relativeDistance,
      hammingDistance_padBinaryInput hk]
    simp only [Fintype.card_fin]
    have hkreal : (k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hkpos)
    field_simp [hkreal]

theorem isFarFrom_circuitValueLanguage_iff
    {n : ℕ} (hn : 0 < n) (C : CircuitValueInput n)
    (y : ImplicitInput n 1) (δ : ℝ) :
    IsFarFromLanguage (circuitValueLanguage n) C y δ ↔
      ∀ inp : Fin C.1.1 → Bool, C.2.1.satByInput inp →
        δ ≤ RobustLTC.relativeDistance y (padBinaryInput y inp) := by
  constructor
  · intro hfar inp hsat
    have hy : circuitValueLanguage n C (padBinaryInput y inp) := by
      change C.2.1.satByInput
        (fun i => decide ((padBinaryInput y inp) (Fin.castLE C.1.2 i) = 1))
      rw [show (fun i => decide ((padBinaryInput y inp) (Fin.castLE C.1.2 i) = 1)) = inp by
        funext i
        simp [padBinaryInput]]
      exact hsat
    exact hfar (padBinaryInput y inp) hy
  · intro hdist y' hy'
    have hcard :
        (Finset.univ.filter (fun j : Fin n =>
          y j ≠ padBinaryInput y
            (fun i : Fin C.1.1 => decide (y' (Fin.castLE C.1.2 i) = 1)) j)).card ≤
        (Finset.univ.filter (fun j : Fin n => y j ≠ y' j)).card := by
      apply Finset.card_le_card
      intro j hj
      have hj' : y j ≠ padBinaryInput y
          (fun i : Fin C.1.1 => decide (y' (Fin.castLE C.1.2 i) = 1)) j := by
        exact (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hjk : (j : ℕ) < C.1.1
      · have hbin : (if y' j = 1 then (1 : Fin 2) else 0) = y' j := by
          have hval : (y' j).val = 0 ∨ (y' j).val = 1 := by
            omega
          rcases hval with h0 | h1
          · have hz : y' j = 0 := Fin.ext h0
            simp [hz]
          · have hz : y' j = 1 := Fin.ext h1
            simp [hz]
        have hpad :
            padBinaryInput y
                (fun i : Fin C.1.1 => decide (y' (Fin.castLE C.1.2 i) = 1)) j = y' j := by
          simp only [padBinaryInput, dite_eq_left hjk]
          simp [hbin]
        intro hEq
        apply hj'
        rw [hEq, hpad]
      · simp [padBinaryInput, hjk] at hj'
    have hrel :
        RobustLTC.relativeDistance y
            (padBinaryInput y
              (fun i : Fin C.1.1 => decide (y' (Fin.castLE C.1.2 i) = 1))) ≤
          RobustLTC.relativeDistance y y' := by
      unfold RobustLTC.relativeDistance
      simp only [Fintype.card_fin]
      apply (div_le_div_iff_of_pos_right (by exact_mod_cast hn)).mpr
      exact_mod_cast hcard
    exact (hdist _ hy').trans hrel

/-- The padded binary encoding preserves satisfiability of each circuit instance. -/
theorem circuitValueLanguage_exists_iff_satisfiable
    {n k : ℕ} (hk : k ≤ n) (C : PCP.Circuit k)
    (hnum : C.numVars = k + n) :
    (∃ y : ImplicitInput n 1,
      circuitValueLanguage n ⟨⟨k, hk⟩, ⟨C, hnum⟩⟩ y) ↔
      C.Satisfiable := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i => decide (y (Fin.castLE hk i) = 1), ?_⟩
    exact hy
  · rintro ⟨inp, hsat⟩
    let y : Fin n → Fin 2 := padBinaryInput (fun _ => 0) inp
    refine ⟨y, ?_⟩
    unfold circuitValueLanguage
    change C.satByInput
      (fun i => decide (y (Fin.castLE hk i) = 1))
    rw [show (fun i => decide (y (Fin.castLE hk i) = 1)) = inp by
      funext i
      simp [y, padBinaryInput]]
    exact hsat

/-! ### The composed verifier as a named object

`compositionTheorem` above asserts only `∃ Rand3, _, Nonempty (PCPPVerifier …)`. That hides the
verifier itself, so nothing further can be said about it, in particular not the robust soundness
that a composition chain (Lemma 7.3 of the polylogarithmic-time paper,
`PCP.BGHSV05.composeRobustVerifierSpecs`) needs at the next level.

This section names the verifier that `compositionTheorem`'s proof builds,
`compositionQueryVerifier Vout V2`, as a `PCPPVerifier` (`composedPCPPVerifier`), and proves
its robust soundness (`composedPCPPVerifier_robustSoundnessProb`): on the composed random string
`(R1, R2)` the composed local view is the inner verifier's local view, so the composed distance to
acceptance is the inner one, and the `ρ2`-closeness event is contained in the union of the outer
"bad `R1`" event (probability `≤ s1`) and, on each good `R1`, the inner robust-soundness event
(probability `≤ s2`), combined by `eventProb_prod_le_of_badFiber_and_innerSoundness` as in the
ordinary soundness half. -/

/-- Uniform event probabilities are invariant under a relabelling of the sample space. -/
theorem eventProb_comp_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω)
    (E : Ω → Prop) :
    Probability.eventProb (fun ω' : Ω' => E (e ω')) = Probability.eventProb E := by
  classical
  rw [← eventProb_eq_avg_ite (fun ω' : Ω' => E (e ω')), ← eventProb_eq_avg_ite E]
  unfold Probability.avg
  rw [Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω : Ω => if E ω then (1 : ℝ) else 0)

/-- Relabel a PCPP verifier's randomness type along an equivalence.

Both completeness ("every random string accepts") and soundness (a uniform average over the
randomness) are invariant under such a relabelling. It is used to present a composed verifier
over `Rand1 × Rand2` with the randomness type `Fin (2 ^ (r₁ + r₂))` of verifier
specifications. -/
def PCPPVerifier.reindexRand {X : Type*} {K proofLen answerBits queryCount : ℕ}
    {Rand Rand' : Type*} [Fintype Rand] [Fintype Rand']
    {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) (e : Rand' ≃ Rand) :
    PCPPVerifier X K proofLen answerBits queryCount Rand' L δ s where
  toQueryVerifier :=
    { query := fun x R' => V.toQueryVerifier.query x (e R')
      acceptLocal := fun x R' => V.toQueryVerifier.acceptLocal x (e R')
      validProof := V.toQueryVerifier.validProof }
  completeness := by
    intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨π, fun R' => hπ (e R')⟩
  soundness := by
    intro x y hfar π
    show Probability.eventProb
        (fun R' : Rand' => V.toQueryVerifier.accepts x (combineProof y π) (e R')) ≤ s
    rw [eventProb_comp_equiv e (fun R : Rand => V.toQueryVerifier.accepts x (combineProof y π) R)]
    exact V.soundness x y hfar π

/-- Relabelling the randomness does not change the local distance to acceptance. -/
theorem PCPPVerifier.reindexRand_localDistToAccept {X : Type*}
    {K proofLen answerBits queryCount : ℕ} {Rand Rand' : Type*} [Fintype Rand] [Fintype Rand']
    {L : PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) (e : Rand' ≃ Rand)
    (x : X) (proof : QueryProof (K + proofLen) answerBits) (R' : Rand') :
    (V.reindexRand e).localDistToAccept x proof R' = V.localDistToAccept x proof (e R') := rfl

/-- Robust soundness (Definition 2.6) survives a relabelling of the randomness. -/
theorem PCPPVerifier.reindexRand_robustSoundnessProb {X : Type*}
    {K proofLen answerBits queryCount : ℕ} {Rand Rand' : Type*} [Fintype Rand] [Fintype Rand']
    {L : PairLanguage X K answerBits} {δ s ρ s' : ℝ}
    (V : PCPPVerifier X K proofLen answerBits queryCount Rand L δ s) (e : Rand' ≃ Rand)
    (h : V.RobustSoundnessProb ρ s') :
    (V.reindexRand e).RobustSoundnessProb ρ s' := by
  intro x y hfar π
  calc Probability.eventProb
        (fun R' : Rand' => (V.reindexRand e).localDistToAccept x (combineProof y π) R' ≤ ρ)
      = Probability.eventProb (fun R : Rand => V.localDistToAccept x (combineProof y π) R ≤ ρ) :=
        eventProb_comp_equiv e (fun R : Rand => V.localDistToAccept x (combineProof y π) R ≤ ρ)
    _ ≤ s' := h x y hfar π

/-- Completeness of the composed query verifier: one inner proof per outer random string,
reassembled with `compositionCombinedProof`, is accepted on every random string. This is the
completeness half of `compositionTheorem`, stated for the composed verifier itself. -/
theorem compositionQueryVerifier_completeness {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (x : X) (y : ImplicitInput K answerBits) (hLxy : L x y) :
    ∃ π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits),
      ∀ R, (compositionQueryVerifier Vout V2).accepts x (combineProof y π) R := by
  obtain ⟨π1, hπ1⟩ := Vout.completeness x y hLxy
  have hex2 : ∀ R1 : Rand1, ∃ π2i : Fin proofLen2 → Fin (2 ^ answerBits),
      ∀ R2, V2.toQueryVerifier.accepts (x, R1)
        (combineProof (Vout.toQueryVerifier.localView x (combineProof y π1) R1) π2i) R2 := by
    intro R1
    exact V2.completeness (x, R1) _ (hπ1 R1)
  choose π2 hπ2 using hex2
  refine ⟨compositionCombinedProof Rand1 π1 π2, ?_⟩
  rintro ⟨R1, R2⟩
  rw [compositionQueryVerifier_accepts, compositionExtractOuter_combinedProof,
    compositionExtractInner_combinedProof]
  exact hπ2 R1 R2

/-- The composition's "bad outer random string" event — the one on which the inner verifier's
soundness hypothesis does not apply — has probability at most `s1`.

Immediate from the outer verifier's Definition-2.6 robust soundness together with `δ2 ≤ ρ`. -/
theorem compositionBadOuter_eventProb_le {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ δ2 : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1) (hδ2 : δ2 ≤ ρ)
    (x : X) (y : ImplicitInput K answerBits) (hfar : IsFarFromLanguage L x y δ1)
    (π1 : Fin proofLen1 → Fin (2 ^ answerBits)) :
    Probability.eventProb (fun R1 : Rand1 =>
      Vout.localDistToAccept x (combineProof y π1) R1 < δ2) ≤ s1 := by
  refine le_trans (Probability.eventProb_mono (E := fun R1 : Rand1 =>
    Vout.localDistToAccept x (combineProof y π1) R1 < δ2)
    (F := fun R1 : Rand1 => Vout.localDistToAccept x (combineProof y π1) R1 ≤ ρ)
    (fun R1 h => by linarith)) ?_
  exact hrobust x y hfar π1

/-- On a "good" outer random string `R1` (one whose local view is at distance at least `δ2` from
acceptance), that local view is `δ2`-far from the inner pair language
`compositionInnerLang Vout`, which is the hypothesis of the inner verifier's soundness and robust
soundness. -/
theorem compositionInner_isFar {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] {L : PairLanguage X K answerBits} {δ1 s1 δ2 : ℝ}
    (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    (x : X) (y : ImplicitInput K answerBits)
    (π1 : Fin proofLen1 → Fin (2 ^ answerBits)) (R1 : Rand1)
    (hge : δ2 ≤ Vout.localDistToAccept x (combineProof y π1) R1) :
    IsFarFromLanguage (compositionInnerLang Vout) (x, R1)
      (Vout.toQueryVerifier.localView x (combineProof y π1) R1) δ2 := by
  intro y' hy'
  have hle := RobustLTC.distanceToCode_le
    (C := {w | Vout.toQueryVerifier.acceptLocal x R1 w})
    (r := Vout.toQueryVerifier.localView x (combineProof y π1) R1) hy'
  have hunfold : Vout.localDistToAccept x (combineProof y π1) R1
      = RobustLTC.distanceToCode {w | Vout.toQueryVerifier.acceptLocal x R1 w}
        (Vout.toQueryVerifier.localView x (combineProof y π1) R1) := rfl
  rw [hunfold] at hge
  linarith

/-- Soundness of the composed query verifier: every proof is accepted with probability at most
`s1 + s2` on a `δ1`-far input. This is the soundness half of `compositionTheorem`, stated for
the composed verifier itself. -/
theorem compositionQueryVerifier_acceptanceProb_le {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] [Nonempty Rand1] {L : PairLanguage X K answerBits}
    {δ1 s1 : ℝ} (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (hδ2 : δ2 ≤ ρ) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1)
    (x : X) (y : ImplicitInput K answerBits) (hfar : IsFarFromLanguage L x y δ1)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits)) :
    (compositionQueryVerifier Vout V2).acceptanceProb x (combineProof y π) ≤ s1 + s2 := by
  have hbad := compositionBadOuter_eventProb_le Vout hrobust hδ2 x y hfar
    (compositionExtractOuter Rand1 π)
  have hinner : ∀ R1 : Rand1,
      δ2 ≤ Vout.localDistToAccept x (combineProof y (compositionExtractOuter Rand1 π)) R1 →
      Probability.eventProb (fun R2 : Rand2 => V2.toQueryVerifier.accepts (x, R1)
        (combineProof
          (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π)) R1)
          (compositionExtractInner Rand1 π R1)) R2) ≤ s2 := by
    intro R1 hge
    exact V2.soundness (x, R1) _
      (compositionInner_isFar Vout x y (compositionExtractOuter Rand1 π) R1 hge) _
  have hcomb := eventProb_prod_le_of_badFiber_and_innerSoundness hs2_0 hs2_1 hbad
    (fun R1 : Rand1 => fun R2 : Rand2 => V2.toQueryVerifier.accepts (x, R1)
      (combineProof
        (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π)) R1)
        (compositionExtractInner Rand1 π R1)) R2) hinner
  refine le_trans (Probability.eventProb_mono ?_) hcomb
  rintro ⟨R1, R2⟩ h
  exact (compositionQueryVerifier_accepts Vout V2 x y π R1 R2).mp h

/-- **The composed verifier of Theorem 2.7, as a named object.**

Same data and same bounds as `compositionTheorem`'s output — proof length
`proofLen1 + Fintype.card Rand1 * proofLen2`, randomness `Rand1 × Rand2`, query count `q2`,
proximity `δ1`, soundness error `s1 + s2` — but with the inner verifier `V2` taken as an explicit
argument, so that the resulting verifier is nameable and further properties of it (robust
soundness, below) can be stated. -/
def composedPCPPVerifier {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] [Nonempty Rand1] {L : PairLanguage X K answerBits}
    {δ1 s1 : ℝ} (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (hδ2 : δ2 ≤ ρ) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1) :
    PCPPVerifier X K (proofLen1 + Fintype.card Rand1 * proofLen2) answerBits q2 (Rand1 × Rand2)
      L δ1 (s1 + s2) where
  toQueryVerifier := compositionQueryVerifier Vout V2
  completeness := fun x y hLxy => compositionQueryVerifier_completeness Vout V2 x y hLxy
  soundness := fun x y hfar π =>
    compositionQueryVerifier_acceptanceProb_le Vout hrobust V2 hδ2 hs2_0 hs2_1 x y hfar π

/-- The composed verifier's distance to acceptance at `(R1, R2)` equals the inner verifier's.

On the composed random string `(R1, R2)` the composed local view is `V2`'s local view of the
combined oracle "(`Vout`'s local view at `R1`, the `R1`-th inner proof block)", and the composed
local predicate is `V2`'s own; so the two distances to acceptance are the same real number. This
identity is what makes robustness pass through composition. -/
theorem composedPCPPVerifier_localDistToAccept {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] [Nonempty Rand1] {L : PairLanguage X K answerBits}
    {δ1 s1 : ℝ} (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (hδ2 : δ2 ≤ ρ) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1)
    (x : X) (y : ImplicitInput K answerBits)
    (π : Fin (proofLen1 + Fintype.card Rand1 * proofLen2) → Fin (2 ^ answerBits))
    (R1 : Rand1) (R2 : Rand2) :
    (composedPCPPVerifier Vout hrobust V2 hδ2 hs2_0 hs2_1).localDistToAccept x
        (combineProof y π) (R1, R2)
      = V2.localDistToAccept (x, R1)
          (combineProof
            (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π))
              R1)
            (compositionExtractInner Rand1 π R1)) R2 := by
  show RobustLTC.distanceToCode {w | V2.toQueryVerifier.acceptLocal (x, R1) R2 w}
      ((compositionQueryVerifier Vout V2).localView x (combineProof y π) (R1, R2)) = _
  rw [compositionQueryVerifier_localView]
  rfl

/-- **Robust soundness of the composed verifier** (the robustness clause of Theorem 2.7).

The composed verifier is robustly sound at the *inner* verifier's robustness parameter `ρ2`, with
the composed soundness error `s1 + s2`. This is the clause that makes repeated composition
possible; `compositionTheorem` cannot state it because its output verifier is existentially
quantified.

Proof: by `composedPCPPVerifier_localDistToAccept` the composed distance to acceptance at
`(R1, R2)` is the inner distance, so the `ρ2`-closeness event is `{(R1, R2) | inner view at
(R1, R2) is ρ2-close}`. Its probability is bounded by the fiber-combination lemma
`eventProb_prod_le_of_badFiber_and_innerSoundness`: the outer bad-`R1` fiber has mass `≤ s1`
(`compositionBadOuter_eventProb_le`), and on every good `R1` the inner statement is `δ2`-far
(`compositionInner_isFar`), so `V2`'s own robust soundness bounds that fiber by `s2`. -/
theorem composedPCPPVerifier_robustSoundnessProb {X : Type*} {K proofLen1 answerBits q1 : ℕ}
    {Rand1 : Type*} [Fintype Rand1] [Nonempty Rand1] {L : PairLanguage X K answerBits}
    {δ1 s1 : ℝ} (Vout : PCPPVerifier X K proofLen1 answerBits q1 Rand1 L δ1 s1)
    {ρ : ℝ} (hrobust : Vout.RobustSoundnessProb ρ s1)
    {proofLen2 q2 : ℕ} {Rand2 : Type*} [Fintype Rand2] {δ2 s2 : ℝ}
    (V2 : PCPPVerifier (X × Rand1) q1 proofLen2 answerBits q2 Rand2 (compositionInnerLang Vout)
      δ2 s2)
    (hδ2 : δ2 ≤ ρ) (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1)
    {ρ2 : ℝ} (hrobustIn : V2.RobustSoundnessProb ρ2 s2) :
    (composedPCPPVerifier Vout hrobust V2 hδ2 hs2_0 hs2_1).RobustSoundnessProb ρ2 (s1 + s2) := by
  intro x y hfar π
  have hbad := compositionBadOuter_eventProb_le Vout hrobust hδ2 x y hfar
    (compositionExtractOuter Rand1 π)
  have hinner : ∀ R1 : Rand1,
      δ2 ≤ Vout.localDistToAccept x (combineProof y (compositionExtractOuter Rand1 π)) R1 →
      Probability.eventProb (fun R2 : Rand2 => V2.localDistToAccept (x, R1)
        (combineProof
          (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π)) R1)
          (compositionExtractInner Rand1 π R1)) R2 ≤ ρ2) ≤ s2 := by
    intro R1 hge
    exact hrobustIn (x, R1) _
      (compositionInner_isFar Vout x y (compositionExtractOuter Rand1 π) R1 hge) _
  have hcomb := eventProb_prod_le_of_badFiber_and_innerSoundness hs2_0 hs2_1 hbad
    (fun R1 : Rand1 => fun R2 : Rand2 => V2.localDistToAccept (x, R1)
      (combineProof
        (Vout.toQueryVerifier.localView x (combineProof y (compositionExtractOuter Rand1 π)) R1)
        (compositionExtractInner Rand1 π R1)) R2 ≤ ρ2) hinner
  refine le_trans (Probability.eventProb_mono ?_) hcomb
  rintro ⟨R1, R2⟩ h
  rwa [composedPCPPVerifier_localDistToAccept] at h

end

end
end PCP.BGHSV04
