import PCP.BGHSV05.Core
import PCP.BGHSV05.Theorem25.Parameters

/-! Verifier specifications and parameter accounting independent of the source machine. -/

namespace PCP.BGHSV05

noncomputable section

/--
Theorem 2.5's numerical conditions hold for any positive polylogarithmic query count `q` and any
positive randomness `r = log₂ T + O(log log T)`, with proof length `2 ^ r * q` and
`δ = 1 / theorem25Log T`. This is the form used with the query count of the §5 construction,
which is not constant.
-/
theorem theorem25_parameterBounds_of_polylog_queryBound (T q r : ℕ → ℕ)
    (_hT : ∀ m, 0 < T m) (hqpos : ∀ m, 0 < q m) (hrpos : ∀ m, 0 < r m)
    (hq : IsPolylogOf q T) (hr : IsLogPlusLogLogOf r T) :
    Theorem25ParameterBounds T r q
      (fun m => 2 ^ r m * q m)
      (fun m => 1 / (theorem25Log T m : ℝ)) (fun _ _ => 1) := by
  let proofLen : ℕ → ℕ := fun m => 2 ^ r m * q m
  let δ : ℕ → ℝ := fun m => (1 : ℝ) / (theorem25Log T m : ℝ)
  let timeBound : ℕ → ℕ → ℕ := fun _ _ => 1
  change Theorem25ParameterBounds T r q proofLen δ timeBound
  constructor
  · intro m
    simp [proofLen]
  constructor
  · intro m
    have hlogR : (0 : ℝ) < (theorem25Log T m : ℝ) := by
      have hlog : 0 < theorem25Log T m := by
        dsimp [theorem25Log]
        omega
      exact_mod_cast hlog
    have hlog1 : 1 ≤ theorem25Log T m := by
      dsimp [theorem25Log]
      omega
    have hlog1R : (1 : ℝ) ≤ (theorem25Log T m : ℝ) := by
      exact_mod_cast hlog1
    refine ⟨hrpos m, hqpos m, ?_, ?_⟩
    · dsimp [δ]
      exact one_div_pos.mpr hlogR
    · dsimp [δ]
      apply (div_le_iff₀ hlogR).2
      simpa using hlog1R
  constructor
  · refine ⟨1, 1, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro m
    simp [δ]
  constructor
  · exact hr
  constructor
  · exact hq
  · refine ⟨1, 0, 0, 0, by norm_num, ?_⟩
    intro n K
    simp [timeBound]

/-- Some parameter choice satisfies the numerical conditions of Theorem 2.5. -/
theorem exists_theorem25_parameterBounds (T : ℕ → ℕ)
    (_hT : ∀ m, 0 < T m) :
    ∃ (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ) (timeBound : ℕ → ℕ → ℕ),
      Theorem25ParameterBounds T r q proofLen δ timeBound := by
  exact ⟨theorem25Log T, (fun _ => 1), (fun m => 2 ^ theorem25Log T m),
    (fun m => 1 / (theorem25Log T m : ℝ)), (fun _ _ => 1),
    theorem25_explicitParameterBounds T _hT⟩

/-! ### Theorem 2.6's parameter family -/

/-- A regularized third iterated logarithm for the small-query parameter condition. -/
def theorem26LogLogLog (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.log 2 (theorem25LogLog T m + 1) + 1

/-- The regularized lower bound on `ε` from Theorem 2.6. -/
def theorem26EpsilonLowerBound (T : ℕ → ℕ) (m : ℕ) : ℝ :=
  (theorem26LogLogLog T m : ℝ) / (2 * (theorem25LogLog T m : ℝ))

/-- The admissible range for the query-complexity tradeoff in Theorem 2.6:
`0 < ε m < 1` and `ε m` is at least the regularized lower bound `theorem26EpsilonLowerBound`.

The paper states the lower bound asymptotically. The regularized logarithms used here make the
condition total on `ℕ`; it is required at every index `m`, which is stronger than the
asymptotic condition. -/
def Theorem26EpsilonAdmissible (T : ℕ → ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ m, 0 < ε m ∧ ε m < 1 ∧ theorem26EpsilonLowerBound T m ≤ ε m

/-- The numerical conditions of Theorem 2.6 (the small-query family).

`A` records the additive randomness overhead from Theorem 2.6, while the two eventually-holding
bounds record its displayed `O` terms and the query bound `O(1 / ε)`. The conditions also require
`0 < proofLen m ≤ 2 ^ r m * q m`, the size of a proof oracle that `r m` random bits and `q m`
queries can address, and the running-time bound `IsPolyTimeInExplicitAndLogsOf`. -/
def Theorem26ParameterBounds (T : ℕ → ℕ) (ε : ℕ → ℝ)
    (r q proofLen : ℕ → ℕ) (timeBound : ℕ → ℕ → ℕ) : Prop :=
  (∀ m, 0 < r m ∧ 0 < q m ∧ 0 < proofLen m ∧ proofLen m ≤ 2 ^ r m * q m) ∧
    (∃ A : ℕ → ℕ, ∃ cA cq : ℕ, 0 < cA ∧ 0 < cq ∧
      (∀ m, r m = Nat.log 2 (T m + 1) + A m) ∧
      (∀ᶠ m in Filter.atTop,
        (A m : ℝ) ≤ (cA : ℝ) *
          (Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
              (theorem25LogLog T m : ℝ)) ∧
      (∀ᶠ m in Filter.atTop, (q m : ℝ) ≤ (cq : ℝ) / ε m))) ∧
    IsPolyTimeInExplicitAndLogsOf timeBound T

/-- An explicit parameter choice satisfies the numerical conditions of Theorem 2.6 for every
admissible `ε`.

This concerns the parameters only; the verifier family of Theorem 2.6 is `exists_theorem26`. -/
theorem exists_theorem26_parameterBounds (T : ℕ → ℕ) (ε : ℕ → ℝ)
    (hε : Theorem26EpsilonAdmissible T ε) :
    ∃ (r q proofLen : ℕ → ℕ) (timeBound : ℕ → ℕ → ℕ),
      Theorem26ParameterBounds T ε r q proofLen timeBound := by
  let r : ℕ → ℕ := theorem25Log T
  let q : ℕ → ℕ := fun _ => 1
  let proofLen : ℕ → ℕ := fun m => 2 ^ r m
  let timeBound : ℕ → ℕ → ℕ := fun _ _ => 1
  refine ⟨r, q, proofLen, timeBound, ?_⟩
  constructor
  · intro m
    have hlog : 0 < theorem25Log T m := by
      dsimp [theorem25Log]
      omega
    refine ⟨hlog, ?_, ?_, ?_⟩
    · simp [q]
    · simp [proofLen]
    · simp [proofLen, q]
  constructor
  · refine ⟨fun _ => 1, 1, 1, ?_⟩
    constructor
    · norm_num
    constructor
    · norm_num
    constructor
    · intro m
      simp [r, theorem25Log]
    · refine Filter.Eventually.of_forall ?_
      intro m
      constructor
      · have hεpos : 0 < ε m := (hε m).1
        have hεlt : ε m < 1 := (hε m).2.1
        have hlog : 0 < theorem25Log T m := by
          dsimp [theorem25Log]
          omega
        have hlogR : (0 : ℝ) < (theorem25Log T m : ℝ) := by
          exact_mod_cast hlog
        have hloglog : 1 ≤ theorem25LogLog T m := by
          dsimp [theorem25LogLog]
          omega
        have hloglogR : (1 : ℝ) ≤ (theorem25LogLog T m : ℝ) := by
          exact_mod_cast hloglog
        have hinv : (1 : ℝ) ≤ (1 : ℝ) / ε m := by
          apply (le_div_iff₀ hεpos).2
          simpa using (le_of_lt hεlt)
        have hpowε : 0 < Real.rpow (theorem25Log T m : ℝ) (ε m) :=
          Real.rpow_pos_of_pos hlogR _
        have hpow2ε : 0 < Real.rpow (theorem25Log T m : ℝ) (2 * ε m) :=
          Real.rpow_pos_of_pos hlogR _
        have hsum : (1 : ℝ) ≤
            (1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m) := by
          linarith
        have hprod : (1 : ℝ) ≤
            ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
              (theorem25LogLog T m : ℝ) := by
          calc
            (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
                (theorem25LogLog T m : ℝ) := by
              exact mul_le_mul hsum hloglogR (by norm_num) (by positivity)
        have hbound : (1 : ℝ) ≤
            Real.rpow (theorem25Log T m : ℝ) (2 * ε m) +
              ((1 : ℝ) / ε m + Real.rpow (theorem25Log T m : ℝ) (ε m)) *
                (theorem25LogLog T m : ℝ) := by
          linarith
        simpa using hbound
      · refine Filter.Eventually.of_forall ?_
        intro m
        have hεpos : 0 < ε m := (hε m).1
        have hεlt : ε m < 1 := (hε m).2.1
        have hinv : (1 : ℝ) ≤ (1 : ℝ) / ε m := by
          apply (le_div_iff₀ hεpos).2
          simpa using (le_of_lt hεlt)
        simpa [q] using hinv
  · refine ⟨1, 0, 0, 0, by norm_num, ?_⟩
    intro n K
    simp [timeBound]

/-- A non-vacuous PCPP cannot have both a non-positive proximity parameter and negative soundness.

If `L x y` holds, then `y` is `δ`-far under the convention for `δ ≤ 0`, because relative
distance is nonnegative. Completeness then supplies an accepted proof, while soundness would bound
its nonnegative acceptance probability by `s < 0`. The theorem assumes a member of the language;
it does not use an empty-language witness to reach the contradiction. -/
theorem not_nonempty_restrictedPCPP_of_mem_of_nonpos_delta_of_neg_soundness
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ} {timeBound : ℕ}
    (hmem : ∃ x y, L x y) (hδ : δ ≤ 0) (hs : s < 0) :
    ¬ Nonempty (RestrictedPCPP X K proofLen answerBits queryCount Rand L δ s timeBound) := by
  rintro ⟨V⟩
  obtain ⟨x, y, hxy⟩ := hmem
  obtain ⟨π, hπ⟩ := V.toPCPPVerifier.completeness x y hxy
  have hfar : PCP.BGHSV04.IsFarFromLanguage L x y δ := by
    intro y' hy'
    exact hδ.trans (PCP.RobustLTC.relativeDistance_nonneg y y')
  have hsound := V.toPCPPVerifier.soundness x y hfar π
  have hnonneg : 0 ≤ PCP.QueryPCPVerifier.acceptanceProb
      V.toPCPPVerifier.toQueryVerifier x (PCP.BGHSV04.combineProof y π) :=
    Probability.eventProb_nonneg _
  linarith

/-- **Definition 2.3** (PCP): the `K = 0` (no implicit input) specialization of `RestrictedPCPP`,
recovering an ordinary PCP verifier for a plain language `Lang : X → Prop`. Since there is a
unique implicit input of length `0`, the proximity parameter degenerates to `δ = 1`: `Lang x`
holding forces distance `0` from itself, which is `< 1`, so the soundness clause fires exactly
when `¬ Lang x` — matching ordinary (non-proximity) PCP soundness. -/
def PlainPCP (X : Type*) (proofLen answerBits queryCount : ℕ) (Rand : Type*) [Fintype Rand]
    (Lang : X → Prop) (s : ℝ) (timeBound : ℕ) : Type _ :=
  RestrictedPCPP X 0 proofLen answerBits queryCount Rand (fun x _ => Lang x) 1 s timeBound

/-- **Definition 2.4** (Efficient PCPP for pure languages): the specialization where the explicit
input carries no data (`X = PUnit`, matching the paper's `x = |y|`: the explicit part is only the
*length* `K`, which is already a static parameter here rather than data). -/
def EffPCPP (K proofLen answerBits queryCount : ℕ) (Rand : Type*) [Fintype Rand]
    (Lang : PCP.BGHSV04.ImplicitInput K answerBits → Prop) (δ s : ℝ) (timeBound : ℕ) : Type _ :=
  RestrictedPCPP PUnit K proofLen answerBits queryCount Rand (fun _ y => Lang y) δ s timeBound

/-- **Definition 7.1** (Verifier Specification).

The paper's key efficiency abstraction: instead of tracking only the total query complexity
`queryCount`, a verifier specification separately tracks the time needed to compute a *single*
query position (`perQueryTimeBound`) and to evaluate the local decision predicate
(`decisionTimeBound`) — the point being that these can be far smaller than `queryCount` itself,
which is exactly what makes polylogarithmic-time composition (Lemma 7.3) possible. As data, a
verifier specification is the same `PCP.BGHSV04.PCPPVerifier`; it differs from `RestrictedPCPP`
only in which numeric parameters its type records. -/
structure VerifierSpecification (X : Type*) (K proofLen answerBits queryCount : ℕ) (Rand : Type*)
    [Fintype Rand] (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ) where
  /-- The underlying PCPP verifier. -/
  toPCPPVerifier : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s

/-- A size-indexed family of verifier specifications for a fixed pair language.

The random carrier and all verifier sizes are functions of the common instance length
`m = n + K`. The nominal per-query and decision bounds are retained separately, as required by
Definition 7.1, and are bounded by the family time function at the corresponding `(n, K)`.

This mirrors `RestrictedPCPPFamily` exactly, and for the same reason. Indexing the family by an
explicit *word* rather than by its length would demand, for each `(x, K)`, a single verifier
covering statements of every other length as well, with the sizes pinned at `|x| + K`; the paper
does not ask for that. Indexing by `n` and taking statements in `Fin n → Bool` keeps every
verifier's proof length, query count and random carrier dependent on `m` alone, which is the
uniformity over explicit inputs that Definition 7.1 asserts. -/
def VerifierSpecificationFamily
    (L : BinaryPairLanguageFamily)
    (r q proofLen : ℕ → ℕ) (δ s : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ → ℕ)
    (timeBound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n K : ℕ),
    Nonempty (VerifierSpecification (Fin n → Bool) K (proofLen (n + K)) 1 (q (n + K))
      (Fin (2 ^ r (n + K))) (fun x y => L K (List.ofFn x) y) δ s
      (perQueryTimeBound (n + K)) (decisionTimeBound (n + K))) ∧
      perQueryTimeBound (n + K) ≤ timeBound n K ∧
      decisionTimeBound (n + K) ≤ timeBound n K

/-- The input length convention in **Definition 7.4** (simplified verifier specifications).

The paper writes this as `K = T / 100`; naming it keeps the convention fixed, rather than a free
`K` parameter, in the statements that use it. -/
def simplifiedInputLength (T : ℕ) : ℕ := T / 100

/-- **Definition 7.4** (simplified verifier specification), in the single-instance API.

The paper removes the explicit input and fixes the implicit-input length to `T / 100`. Since this
file's verifier data is a fixed-size PCPP object rather than a machine-indexed family, the
specialization available here is `X = PUnit` and `K = simplifiedInputLength T`. The
machine-indexed output quadruple and its query-circuit semantics (Proposition 7.2/Lemma 7.5) are
not part of this definition; this alias does not assert those properties. -/
abbrev SimplifiedVerifierSpecification (T proofLen answerBits queryCount : ℕ) (Rand : Type*)
    [Fintype Rand]
    (L : PCP.BGHSV04.PairLanguage PUnit (simplifiedInputLength T) answerBits) (δ s : ℝ)
    (perQueryTimeBound decisionTimeBound : ℕ) : Type _ :=
  VerifierSpecification PUnit (simplifiedInputLength T) proofLen answerBits queryCount Rand L δ s
    perQueryTimeBound decisionTimeBound

/-- **Lemma 7.3** (composition of verifier specifications).

Composing two verifier specifications yields a new one whose running-time bounds grow only with
the *sizes* of the ingredient specifications, not with their query complexities, which is what
makes polylogarithmic-time composition possible. The paper states its soundness analysis is
"almost identical to the Composition Theorem of [BGH+04a]", i.e. to
`PCP.BGHSV04.compositionTheorem`.

The completeness/soundness combinatorics come directly from `PCP.BGHSV04.compositionTheorem`
(the composed `VerifierSpecification`'s `toPCPPVerifier` field is exactly the composed
`PCP.BGHSV04.PCPPVerifier` that theorem produces); the new per-query/decision time bounds are
the summed nominal fields (see the module docstring: these are not enforced complexity bounds).

This signature mirrors `PCP.BGHSV04.compositionTheorem` (see that theorem's docstring for the
construction): the combined proof length is
`proofLen1 + Fintype.card Rand1 * proofLen2` (one inner proof per outer random string, not a
single shared block), the robustness hypothesis is the paper's probabilistic
`RobustSoundnessProb ρ s1` (Definition 2.6) rather than the weaker expected-distance
`RobustSoundness`, `X`/`Rand1` are pinned to `Type` (not `Type*`) because the inner reduction is
applied uniformly to the bundled explicit input `X × Rand1` (`HasPCPPVerifierOfSize` itself
quantifies over `Type`), and `[Nonempty Rand1]`/`0 ≤ s2 ≤ 1` are the same mild side conditions
`compositionTheorem` needs. -/
theorem composeVerifierSpecifications {X : Type} {K proofLen1 answerBits q1 : ℕ} {Rand1 : Type}
    [Fintype Rand1] [Nonempty Rand1] {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ1 s1 : ℝ}
    {perQ1 dec1 : ℕ}
    (Vout : VerifierSpecification X K proofLen1 answerBits q1 Rand1 L δ1 s1 perQ1 dec1)
    {ρ : ℝ} (hrobust : Vout.toPCPPVerifier.RobustSoundnessProb ρ s1)
    {proofLen2 q2 perQ2 dec2 : ℕ} {δ2 s2 : ℝ}
    (hVin : PCP.BGHSV04.HasPCPPVerifierOfSize q1 proofLen2 answerBits q2 δ2 s2) (hδ2 : δ2 ≤ ρ)
    (hs2_0 : 0 ≤ s2) (hs2_1 : s2 ≤ 1) :
    ∃ (Rand3 : Type) (_ : Fintype Rand3),
      Nonempty (VerifierSpecification X K (proofLen1 + Fintype.card Rand1 * proofLen2) answerBits
        q2 Rand3 L δ1 (s1 + s2) (perQ1 + perQ2) (dec1 + dec2)) := by
  obtain ⟨Rand3, hRand3, ⟨V3⟩⟩ :=
    PCP.BGHSV04.compositionTheorem Vout.toPCPPVerifier hrobust hVin hδ2 hs2_0 hs2_1
  exact ⟨Rand3, hRand3, ⟨⟨V3⟩⟩⟩

end

end PCP.BGHSV05
