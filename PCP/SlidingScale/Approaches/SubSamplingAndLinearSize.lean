import PCP.Verifier.Query
import Probability.Events.ProductConditioning
import PCP.SlidingScale.CSP
import PCP.SlidingScale.Conjectures

/-!
# Query density and finite subsampling
-/

namespace PCP.SlidingScale
section

noncomputable section

open scoped BigOperators

section
open PCP.QueryPCPVerifier

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]
variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)

/-- The tuple of proof positions queried on random string `R` for statement `φ`. -/
def _root_.PCP.QueryPCPVerifier.queryTuple (φ : Stmt) (R : Rand) : Fin queryCount → Fin proofSize :=
  fun i => V.query φ R i

/-- The set of `q`-tuples of proof positions that are actually queried by *some* random
string, at statement `φ`. -/
def _root_.PCP.QueryPCPVerifier.queriedTuples (φ : Stmt) : Finset (Fin queryCount → Fin proofSize) :=
  Finset.univ.image (V.queryTuple φ)

/-- The density of the verifier at `φ`: the number of queried tuples divided by the number
`proofSize ^ queryCount` of all `q`-tuples of proof positions. -/
def _root_.PCP.QueryPCPVerifier.density (φ : Stmt) : ℝ := ((V.queriedTuples φ).card : ℝ) / (proofSize : ℝ) ^ queryCount

/-- **Density** of the verifier at `φ`: the queried tuples make up at least a `rho` fraction
of all `q`-tuples of proof positions. -/
def _root_.PCP.QueryPCPVerifier.Dense (φ : Stmt) (rho : ℝ) : Prop :=
  rho * (proofSize : ℝ) ^ queryCount ≤ ((V.queriedTuples φ).card : ℝ)

/-- There are at most `proofSize ^ queryCount` queried tuples. -/
theorem _root_.PCP.QueryPCPVerifier.card_queriedTuples_le_pow (φ : Stmt) :
    (V.queriedTuples φ).card ≤ proofSize ^ queryCount := by
  have h := Finset.card_le_univ (V.queriedTuples φ)
  simpa [Fintype.card_fun] using h

/-- The queried tuples are at most as numerous as the random strings: each queried tuple
arises from at least one random string. -/
theorem _root_.PCP.QueryPCPVerifier.card_queriedTuples_le_card_Rand (φ : Stmt) :
    (V.queriedTuples φ).card ≤ Fintype.card Rand := by
  have h := Finset.card_image_le (s := (Finset.univ : Finset Rand)) (f := V.queryTuple φ)
  simpa [queriedTuples] using h

/-- The density is nonnegative. -/
theorem _root_.PCP.QueryPCPVerifier.density_nonneg (φ : Stmt) : 0 ≤ V.density φ := by
  unfold density
  positivity

/-- The density is at most `1` when the proof is nonempty. -/
theorem _root_.PCP.QueryPCPVerifier.density_le_one (φ : Stmt) (hproof : 0 < proofSize) : V.density φ ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (proofSize : ℝ) ^ queryCount := by
    have : (0 : ℝ) < (proofSize : ℝ) := by exact_mod_cast hproof
    positivity
  have hle : ((V.queriedTuples φ).card : ℝ) ≤ (proofSize : ℝ) ^ queryCount := by
    exact_mod_cast V.card_queriedTuples_le_pow φ
  unfold density
  rw [div_le_one hpow_pos]
  exact hle

/-- A `rho`-dense verifier with `0 < proofSize` has `rho ≤ 1`. -/
theorem _root_.PCP.QueryPCPVerifier.dense_le_one (φ : Stmt) {rho : ℝ} (hproof : 0 < proofSize)
    (hdense : V.Dense φ rho) : rho ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (proofSize : ℝ) ^ queryCount := by
    have : (0 : ℝ) < (proofSize : ℝ) := by exact_mod_cast hproof
    positivity
  have hle : ((V.queriedTuples φ).card : ℝ) ≤ (proofSize : ℝ) ^ queryCount := by
    exact_mod_cast V.card_queriedTuples_le_pow φ
  have : rho * (proofSize : ℝ) ^ queryCount ≤ (proofSize : ℝ) ^ queryCount :=
    hdense.trans hle
  exact le_of_mul_le_mul_right (by linarith) hpow_pos

/-- When the proof is nonempty, `V.Dense φ rho` holds iff `rho ≤ V.density φ`. -/
theorem _root_.PCP.QueryPCPVerifier.dense_iff_rho_le_density (φ : Stmt) {rho : ℝ} (hproof : 0 < proofSize) :
    V.Dense φ rho ↔ rho ≤ V.density φ := by
  have hpow_pos : (0 : ℝ) < (proofSize : ℝ) ^ queryCount := by
    have : (0 : ℝ) < (proofSize : ℝ) := by exact_mod_cast hproof
    positivity
  unfold PCP.QueryPCPVerifier.Dense density
  rw [le_div_iff₀ hpow_pos]

/-- A `rho`-dense verifier has at least `rho * proofSize ^ queryCount` random strings, since each
queried tuple comes from a random string (`card_queriedTuples_le_card_Rand`). -/
theorem _root_.PCP.QueryPCPVerifier.rho_mul_pow_le_card_Rand (φ : Stmt) {rho : ℝ} (hdense : V.Dense φ rho) :
    rho * (proofSize : ℝ) ^ queryCount ≤ (Fintype.card Rand : ℝ) := by
  have hle : ((V.queriedTuples φ).card : ℝ) ≤ (Fintype.card Rand : ℝ) := by
    exact_mod_cast V.card_queriedTuples_le_card_Rand φ
  exact hdense.trans hle

/-- **A dense verifier needs many random bits** (§6.3): if `V` is `rho`-dense at `φ` with
`0 < rho` and `0 < proofSize`, then
`queryCount * log proofSize + log rho ≤ log (card Rand)`.

This is the content behind §6.3's caveat "this idea works for dense PCPs": the density
hypothesis that makes sub-sampling meaningful forces the random-string space to have size of
order `proofSize ^ queryCount`. -/
theorem _root_.PCP.QueryPCPVerifier.log_card_Rand_ge_of_dense (φ : Stmt) {rho : ℝ} (hrho : 0 < rho)
    (hproof : 0 < proofSize) (hdense : V.Dense φ rho) :
    (queryCount : ℝ) * Real.log proofSize + Real.log rho ≤ Real.log (Fintype.card Rand) := by
  have hproofR : (0 : ℝ) < (proofSize : ℝ) := by exact_mod_cast hproof
  have hpow_pos : (0 : ℝ) < (proofSize : ℝ) ^ queryCount := by positivity
  have hmul_pos : (0 : ℝ) < rho * (proofSize : ℝ) ^ queryCount := by positivity
  have hcard : rho * (proofSize : ℝ) ^ queryCount ≤ (Fintype.card Rand : ℝ) :=
    V.rho_mul_pow_le_card_Rand φ hdense
  have hlog : Real.log (rho * (proofSize : ℝ) ^ queryCount) ≤ Real.log (Fintype.card Rand) :=
    Real.log_le_log hmul_pos hcard
  rw [Real.log_mul hrho.ne' hpow_pos.ne', Real.log_pow] at hlog
  linarith

end

/-- `eventProb E` is the ratio `card {ω // E ω} / card Ω`, for any decidability instance on `E`.
Used for the conditional-probability identity below. -/
private theorem eventProb_eq_cardSubtype_div {Ω : Type*} [Fintype Ω]
    (E : Ω → Prop) [DecidablePred E] :
    Probability.eventProb E = (Fintype.card {ω : Ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  have hcard : (Fintype.card {ω : Ω // E ω} : ℝ) =
      ((@Finset.filter Ω E (Classical.decPred E) Finset.univ).card : ℝ) := by
    have hcongr :
        Fintype.card {ω : Ω // E ω} = Fintype.card {ω : Ω // ω ∈
          (@Finset.filter Ω E (Classical.decPred E) Finset.univ)} := by
      refine Fintype.card_congr ?_
      letI : DecidablePred E := Classical.decPred E
      exact
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcongr, Fintype.card_coe]
  rw [Probability.eventProb_eq_filter_card_div E, hcard]

/-- **Conditional probability, finite form.** On a finite uniform sample space with
`P(B) ≠ 0`, the probability of `A` on the subtype `{ω // B ω}` (with its uniform measure) equals
`P(A ∧ B) / P(B)`. In sub-sampling, `B` is "the random string survives" and `A` is "the
verifier accepts". -/
theorem eventProb_subtype_eq_div {Ω : Type*} [Fintype Ω] (B : Ω → Prop) [DecidablePred B]
    (A : Ω → Prop) [DecidablePred A] (hB : Probability.eventProb B ≠ 0) :
    Probability.eventProb (fun x : {ω // B ω} => A x.1) =
      Probability.eventProb (fun ω : Ω => A ω ∧ B ω) / Probability.eventProb B := by
  classical
  have hLHS : Probability.eventProb (fun x : {ω // B ω} => A x.1) =
      (Fintype.card {x : {ω // B ω} // A x.1} : ℝ) / (Fintype.card {ω // B ω} : ℝ) :=
    eventProb_eq_cardSubtype_div (Ω := {ω // B ω}) (fun x => A x.1)
  have hcard : Fintype.card {x : {ω // B ω} // A x.1} = Fintype.card {ω // A ω ∧ B ω} :=
    Fintype.card_congr <|
      (Equiv.subtypeSubtypeEquivSubtypeInter B A).trans
        (Equiv.subtypeEquivRight fun ω => and_comm)
  have hRHS1 : Probability.eventProb (fun ω : Ω => A ω ∧ B ω) =
      (Fintype.card {ω // A ω ∧ B ω} : ℝ) / (Fintype.card Ω : ℝ) :=
    eventProb_eq_cardSubtype_div (fun ω => A ω ∧ B ω)
  have hRHS2 : Probability.eventProb B = (Fintype.card {ω // B ω} : ℝ) / (Fintype.card Ω : ℝ) :=
    eventProb_eq_cardSubtype_div B
  have hcardB_ne : (Fintype.card {ω // B ω} : ℝ) ≠ 0 := by
    intro h0
    rw [hRHS2, h0, zero_div] at hB
    exact hB rfl
  have hcardOmega_ne : (Fintype.card Ω : ℝ) ≠ 0 := by
    intro h0
    rw [hRHS2, h0, div_zero] at hB
    exact hB rfl
  rw [hLHS, hcard, hRHS1, hRHS2]
  field_simp

section
open PCP.QueryPCPVerifier

variable {Stmt Rand : Type*} {proofSize answerBits queryCount : ℕ} [Fintype Rand]
variable (V : QueryPCPVerifier Stmt proofSize answerBits queryCount Rand)

/-- A random string `R` **survives** sub-sampling to `S` if every position it queries lies
in `S`. -/
def _root_.PCP.QueryPCPVerifier.Survives (S : Finset (Fin proofSize)) (φ : Stmt) (R : Rand) : Prop :=
  ∀ i : Fin queryCount, V.query φ R i ∈ S

instance _root_.PCP.QueryPCPVerifier.survives_decidablePred (S : Finset (Fin proofSize)) (φ : Stmt) :
    DecidablePred (V.Survives S φ) :=
  fun _ => Fintype.decidableForallFintype

/-- The surviving random strings: those whose entire query tuple lands inside `S`. This is the
smaller randomness space of §6.3. -/
def _root_.PCP.QueryPCPVerifier.SurvivingRand (S : Finset (Fin proofSize)) (φ : Stmt) : Type _ :=
  {R : Rand // V.Survives S φ R}

instance _root_.PCP.QueryPCPVerifier.survivingRand_fintype (S : Finset (Fin proofSize)) (φ : Stmt) :
    Fintype (V.SurvivingRand S φ) :=
  Subtype.fintype _

/-- **Sub-sampling** (§6.3): restrict the random-string space to the strings surviving `S` at
`φ`, running the same tests as `V` on them. The proof format and `validProof` are unchanged. -/
def _root_.PCP.QueryPCPVerifier.subSample (S : Finset (Fin proofSize)) (φ : Stmt) :
    QueryPCPVerifier Stmt proofSize answerBits queryCount (V.SurvivingRand S φ) where
  query := fun ψ R i => V.query ψ R.1 i
  acceptLocal := fun ψ R answers => V.acceptLocal ψ R.1 answers
  validProof := fun ψ π => V.validProof ψ π

/-- The sub-sampled randomness space is no larger than the original one. -/
theorem _root_.PCP.QueryPCPVerifier.card_survivingRand_le (S : Finset (Fin proofSize)) (φ : Stmt) :
    Fintype.card (V.SurvivingRand S φ) ≤ Fintype.card Rand :=
  Fintype.card_subtype_le _

/-- Sub-sampling does not change the notion of a valid proof: `validProof` is untouched. -/
@[simp] theorem _root_.PCP.QueryPCPVerifier.subSample_hasValidProof_iff (S : Finset (Fin proofSize)) (φ ψ : Stmt) :
    (V.subSample S φ).HasValidProof ψ ↔ V.HasValidProof ψ := Iff.rfl

/-- A surviving string's acceptance under `subSample` is exactly the original acceptance on
that same string. -/
@[simp] theorem _root_.PCP.QueryPCPVerifier.subSample_accepts_iff (S : Finset (Fin proofSize)) (φ ψ : Stmt)
    (π : QueryProof proofSize answerBits) (R : V.SurvivingRand S φ) :
    (V.subSample S φ).accepts ψ π R ↔ V.accepts ψ π R.1 := Iff.rfl

/-- **Completeness is preserved by sub-sampling.** A proof that `V` always accepts is always
accepted on the surviving strings, since sub-sampling only removes tests. -/
theorem _root_.PCP.QueryPCPVerifier.subSample_completenessOne_of_completenessOne (S : Finset (Fin proofSize)) (φ : Stmt)
    (hc : V.CompletenessOne) : (V.subSample S φ).CompletenessOne := by
  intro ψ hvalid
  obtain ⟨π, hπ⟩ := hc ψ ((V.subSample_hasValidProof_iff S φ ψ).mp hvalid)
  exact ⟨π, fun R => (V.subSample_accepts_iff S φ ψ π R).mpr (hπ R.1)⟩

/-- **Soundness under sub-sampling**: if the survival probability is nonzero, the acceptance
probability of `subSample S φ` at `φ` is the probability that `V` accepts and the string
survives, divided by the survival probability `eventProb (V.Survives S φ)`. -/
theorem _root_.PCP.QueryPCPVerifier.subSample_acceptanceProb_eq_div (S : Finset (Fin proofSize)) (φ : Stmt)
    (π : QueryProof proofSize answerBits)
    (hSurvives : Probability.eventProb (V.Survives S φ) ≠ 0) :
    (V.subSample S φ).acceptanceProb φ π =
      Probability.eventProb (fun R : Rand => V.accepts φ π R ∧ V.Survives S φ R) /
        Probability.eventProb (V.Survives S φ) := by
  classical
  unfold acceptanceProb
  have heq : (fun R : V.SurvivingRand S φ => (V.subSample S φ).accepts φ π R) =
      (fun R : V.SurvivingRand S φ => V.accepts φ π R.1) := by
    funext R
    exact propext (V.subSample_accepts_iff S φ φ π R)
  rw [heq]
  exact eventProb_subtype_eq_div (V.Survives S φ) (fun R : Rand => V.accepts φ π R) hSurvives

end

end
end
end PCP.SlidingScale

namespace PCP.SlidingScale

noncomputable section

open PCP.SlidingScale PCP.SlidingScale

namespace CSP

variable {Var Alpha : Type*} {q : ℕ} [Fintype Var] [DecidableEq Var] (I : CSP Var Alpha q)

/-- The set of `q`-tuples of variables that occur as some test's scope. -/
def scopeTuples : Finset (Fin q → Var) := Finset.univ.image I.scope

/-- **Density** of a CSP instance: the tuples occurring as a test's scope make up at least a
`rho` fraction of all `q`-tuples of variables. This has the same form as
`PCP.QueryPCPVerifier.Dense` for the CSP `cspOfVerifier` read off a verifier. -/
def Dense (rho : ℝ) : Prop := rho * (Fintype.card Var : ℝ) ^ q ≤ ((I.scopeTuples).card : ℝ)

/-- **Restriction to a core** `Core ⊆ Var`: the sub-CSP whose variables are `Core` and whose
tests are the tests of `I` whose entire scope lies in `Core`. The hypothesis `hCore`, that some
test survives, is needed because a `CSP` has a nonempty set of tests. -/
def restrictTo (Core : Finset Var) (hCore : ∃ t : I.Test, ∀ i, I.scope t i ∈ Core) :
    CSP {v // v ∈ Core} Alpha q where
  Test := {t : I.Test // ∀ i, I.scope t i ∈ Core}
  testFintype := Subtype.fintype _
  testNonempty := ⟨hCore.choose, hCore.choose_spec⟩
  scope := fun t i => ⟨I.scope t.1 i, t.2 i⟩
  rel := fun t a => I.rel t.1 a

end CSP

/--
**The sampling statement behind §6.3's "dense PCPs have efficient algorithms [2, 9, 1]"**
(Alon–de la Vega–Kannan–Karpinski, *Random sampling and approximation of MAX-CSPs*;
Barak–Hardt–Holenstein–Steurer; Aaronson–Impagliazzo–Moshkovitz, *AM with multiple merlins*):
there is a bound `coreSize q rho eps` such that every `rho`-dense CSP instance of arity `q` has a
set `Core` of at most `coreSize q rho eps` variables, containing the scope of some test, whose
restricted instance has optimum value within `eps` of the optimum value of the whole instance.
The bound does not depend on the number of variables or on the alphabet.

The library has no computational model (see the module docstring of
`PCP.SlidingScale.Conjectures`), so "efficient algorithm" is not expressible here. What is
recorded is the sampling guarantee that underlies such an algorithm: find a core of bounded
size, solve the small instance exactly, and its optimum approximates the whole.
-/
def DensePCPsAreEasy : Prop :=
  ∃ coreSize : ℕ → ℝ → ℝ → ℕ,
    ∀ {Var Alpha : Type} [Fintype Var] [DecidableEq Var] [Fintype Alpha] [Nonempty Alpha]
      (q : ℕ) (I : CSP.{0, 0, 0} Var Alpha q) (rho eps : ℝ), 0 < rho → 0 < eps →
      I.Dense rho →
      ∃ (Core : Finset Var) (hCore : ∃ t : I.Test, ∀ i, I.scope t i ∈ Core),
        Core.card ≤ coreSize q rho eps ∧
          |I.optValue - (I.restrictTo Core hCore).optValue| ≤ eps

/-- **Constant error**: `eps n ≤ c` for all `n`, for some fixed constant `0 < c < 1`. -/
def ConstantError (eps : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ, eps n ≤ c

/-- **`r ≤ log₂ n + C` random bits**, i.e. `card (Rand x) ≤ 2 ^ C * n`: §6.4's "constant error
using only `r = log n + O(1)` random bits." -/
def PCPVerifierFamily.HasLogNPlusConstantRandomness {P : SizedPromiseProblem} {eps : ℕ → ℝ}
    (F : PCPVerifierFamily P eps) : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (x : P.Inst n), @Fintype.card (F.Rand x) (F.randFintype x) ≤ 2 ^ C * n

/-- **A PCP verifier family with `O(1)` error and `log n + O(1)` randomness**, the antecedent
of §6.4's conditional: "PCP verifiers that achieve constant error using only
`r = log n + O(1)` random bits, a notorious open problem in PCP [16]." -/
def LinearRandomnessPCP (P : SizedPromiseProblem) : Prop :=
  ∃ (eps : ℕ → ℝ) (F : PCPVerifierFamily P eps),
    ConstantError eps ∧ F.HasLogNPlusConstantRandomness

/-- `h = o(n)`: `h ≥ 0` and, for every `c > 0`, eventually `h n ≤ c * n`. This is the scale of the
exponent in `2 ^ (o(n))`; compare `PCP.SlidingScale.SubLogOverhead` for the `o(log n)` scale. -/
def LittleOInN (h : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 ≤ h n) ∧ ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → h n ≤ c * n

/-- `g n ≤ 2 ^ h n` for some `h = o(n)`: the column's "mildly sub-exponential" size
`2 ^ {o(n)}`; compare `PCP.SlidingScale.PolyInN` and `PCP.SlidingScale.AlmostLinearIn`. -/
def MildlySubExponentialIn (g : ℕ → ℝ) : Prop :=
  ∃ h : ℕ → ℝ, LittleOInN h ∧ ∀ n : ℕ, g n ≤ (2 : ℝ) ^ (h n)

/-- **The easy half of §6.4**: a family with `r ≤ log₂ n + C` random bits has at most
`2 ^ C * n` random strings, i.e. tests; this is the "linear size" of the section title, since
each random string is one test of the induced CSP (`PCP.SlidingScale.cspOfVerifier` takes the
random-string type as the test-index type). -/
theorem linearTestCount_of_linearRandomnessPCP {P : SizedPromiseProblem}
    (h : LinearRandomnessPCP P) :
    ∃ (eps : ℕ → ℝ) (F : PCPVerifierFamily P eps) (C : ℕ),
      ∀ (n : ℕ) (x : P.Inst n), @Fintype.card (F.Rand x) (F.randFintype x) ≤ 2 ^ C * n := by
  obtain ⟨eps, F, -, C, hC⟩ := h
  exact ⟨eps, F, C, hC⟩

end
end PCP.SlidingScale
