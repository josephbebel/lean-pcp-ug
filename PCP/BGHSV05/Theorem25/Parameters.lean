import PCP.BGHSV04.Basic
import PCP.BGHSV05.Core

/-! The verifier interfaces, parameter bounds and degenerate cases of Theorem 2.5. -/

namespace PCP.BGHSV05

noncomputable section

/-- `log₂` is subadditive on products, up to one bit. -/
theorem nat_log_mul_le (a b : ℕ) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have ha' : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hb' : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt ha' hb'
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
          rw [← pow_add]; ring_nf
  have hne : a * b ≠ 0 := by positivity
  have := Nat.log_lt_of_lt_pow hne hmul
  omega

/-- `log₂` of a power, with an explicit linear bound in the exponent. -/
theorem nat_log_pow_le (a c : ℕ) :
    Nat.log 2 (a ^ c) ≤ c * (Nat.log 2 a + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
      have hstep : Nat.log 2 (a ^ (c + 1)) ≤ Nat.log 2 a + Nat.log 2 (a ^ c) + 1 := by
        rw [pow_succ, mul_comm]
        exact nat_log_mul_le a (a ^ c)
      have : c * (Nat.log 2 a + 1) + (Nat.log 2 a + 1) = (c + 1) * (Nat.log 2 a + 1) := by ring
      omega

/-- **Adding one `O(log ·)` term preserves the `log₂ T + O(log log T)` shape.** -/
theorem nat_addLogLog_le {LT c x : ℕ} (d : ℕ)
    (hx : x ≤ LT + c * (Nat.log 2 (LT + 1) + 1)) :
    x + d * (Nat.log 2 (x + 1) + 1) ≤
      LT + (c + d * (Nat.log 2 (c + 1) + 2)) * (Nat.log 2 (LT + 1) + 1) := by
  set Ψ := Nat.log 2 (LT + 1) + 1 with hΨ
  set A := Nat.log 2 (c + 1) with hA
  have hΨpos : 0 < Ψ := by omega
  have hΨle : Ψ ≤ LT + 1 := by
    have := Nat.log_lt_self 2 (x := LT + 1) (by omega)
    omega
  have hx1 : x + 1 ≤ (c + 1) * (LT + 1) := by
    have h : c * Ψ ≤ c * (LT + 1) := Nat.mul_le_mul_left _ hΨle
    have hexp : (c + 1) * (LT + 1) = c * (LT + 1) + (LT + 1) := by ring
    omega
  have hlog : Nat.log 2 (x + 1) ≤ A + Nat.log 2 (LT + 1) + 1 :=
    le_trans (Nat.log_mono_right hx1) (nat_log_mul_le (c + 1) (LT + 1))
  have hstep : Nat.log 2 (x + 1) + 1 ≤ (A + 2) * Ψ := by
    have h1 : A ≤ A * Ψ := Nat.le_mul_of_pos_right _ hΨpos
    have hexp : (A + 2) * Ψ = A * Ψ + 2 * Ψ := by ring
    omega
  have hmul : d * (Nat.log 2 (x + 1) + 1) ≤ (d * (A + 2)) * Ψ := by
    calc d * (Nat.log 2 (x + 1) + 1) ≤ d * ((A + 2) * Ψ) := Nat.mul_le_mul_left _ hstep
      _ = (d * (A + 2)) * Ψ := by ring
  have hexp : (c + d * (A + 2)) * Ψ = c * Ψ + (d * (A + 2)) * Ψ := by ring
  omega

/-- **Definitions 2.1–2.2** (Restricted PCPP verifier / PCPP for pair languages, with an
explicit running-time bound).

The time-annotated refinement of `PCP.BGHSV04.PCPPVerifier`: the same completeness/soundness
guarantee, together with a nominal bound `timeBound` standing in for the paper's `t(|x|, K)`
(collapsed to a single number, since this file formalizes one instance rather than a
size-indexed family; see the module docstring). -/
structure RestrictedPCPP (X : Type*) (K proofLen answerBits queryCount : ℕ) (Rand : Type*)
    [Fintype Rand] (L : PCP.BGHSV04.PairLanguage X K answerBits) (δ s : ℝ) (timeBound : ℕ) where
  /-- The underlying (no time bound) PCPP verifier, `PCP.BGHSV04.PCPPVerifier`. -/
  toPCPPVerifier : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s

/-- The size-indexed restricted PCPP family in Theorem 2.5.

An entry is indexed by the explicit input length `n`, so every statement seen by its verifier is
the same-size word `Fin n → Bool`.  The source language remains stored on explicit lists and is
restricted to that size by `List.ofFn`. This matches the paper's families indexed by input size
and keeps the verifier's proof and query lengths dependent only on `m = n + K`. -/
def RestrictedPCPPFamily
    (L : BinaryPairLanguageFamily)
    (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ) (s : ℝ)
    (timeBound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n K : ℕ),
    Nonempty (RestrictedPCPP (Fin n → Bool) K (proofLen (n + K)) 1
      (q (n + K)) (Fin (2 ^ r (n + K)))
      (fun x y => L K (List.ofFn x) y) (δ (n + K)) s (timeBound n K))

/-- A regularized natural logarithm, used to state the paper's asymptotic bounds without
undefined divisions at the finitely many small values of `T`. -/
def theorem25Log (T : ℕ → ℕ) (m : ℕ) : ℕ := Nat.log 2 (T m + 1) + 1

/-- The corresponding iterated logarithm. -/
def theorem25LogLog (T : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.log 2 (theorem25Log T m) + 1

/-- Eventual upper polynomial-in-`log T` growth. -/
def IsPolylogOf (f T : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧
    ∀ᶠ m in Filter.atTop, f m ≤ c * (theorem25Log T m) ^ d

/-- Eventual two-sided meaning of `1 / polylog T`. -/
def IsReciprocalPolylogOf (δ : ℕ → ℝ) (T : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧
    ∀ᶠ m in Filter.atTop,
      (1 : ℝ) / ((c : ℝ) * (theorem25Log T m : ℝ) ^ d) ≤ δ m ∧
        δ m ≤ (c : ℝ) / (theorem25Log T m : ℝ) ^ d

/-- Eventual meaning of `r(m) = log₂ T(m) + O(log log T(m))`. -/
def IsLogPlusLogLogOf (r T : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ᶠ m in Filter.atTop,
      |(r m : ℝ) - (Nat.log 2 (T m + 1) : ℝ)| ≤
        c * (theorem25LogLog T m : ℝ)

/-- The explicit-input/implicit-length runtime bound from Theorem 2.5. -/
def IsPolyTimeInExplicitAndLogsOf (timeBound : ℕ → ℕ → ℕ) (T : ℕ → ℕ) : Prop :=
  ∃ c a b d : ℕ, 0 < c ∧
    ∀ n K,
      timeBound n K ≤
        c * (n + 1) ^ a * (Nat.log 2 (K + 1) + 1) ^ b *
          (Nat.log 2 (T (n + K) + 1) + 1) ^ d

/-- The numerical conditions of Theorem 2.5: proof length at most `2 ^ r * q`, positive `r`,
`q` and `δ` with `δ ≤ 1`, `δ = 1 / polylog T`, `r = log₂ T + O(log log T)`, `q = polylog T`, and the
running-time bound `IsPolyTimeInExplicitAndLogsOf`. -/
def Theorem25ParameterBounds (T : ℕ → ℕ)
    (r q proofLen : ℕ → ℕ) (δ : ℕ → ℝ)
    (timeBound : ℕ → ℕ → ℕ) : Prop :=
  (∀ m, proofLen m ≤ 2 ^ r m * q m) ∧
    (∀ m, 0 < r m ∧ 0 < q m ∧ 0 < δ m ∧ δ m ≤ 1) ∧
    IsReciprocalPolylogOf δ T ∧
    IsLogPlusLogLogOf r T ∧
    IsPolylogOf q T ∧
    IsPolyTimeInExplicitAndLogsOf timeBound T

/-- An explicit parameter choice satisfying the numerical conditions of Theorem 2.5:
`r = theorem25Log T`, `q = 1`, proof length `2 ^ r`, `δ = 1 / theorem25Log T` and a constant
time bound.

The regularization in `theorem25Log` makes these conditions total even at small values of `T`.
This lemma concerns the parameters only, not the PCPP family. -/
theorem theorem25_explicitParameterBounds (T : ℕ → ℕ)
    (_hT : ∀ m, 0 < T m) :
    Theorem25ParameterBounds T (theorem25Log T) (fun _ => 1)
      (fun m => 2 ^ theorem25Log T m)
      (fun m => 1 / (theorem25Log T m : ℝ)) (fun _ _ => 1) := by
  let r : ℕ → ℕ := theorem25Log T
  let q : ℕ → ℕ := fun _ => 1
  let proofLen : ℕ → ℕ := fun m => 2 ^ r m
  let δ : ℕ → ℝ := fun m => (1 : ℝ) / (theorem25Log T m : ℝ)
  let timeBound : ℕ → ℕ → ℕ := fun _ _ => 1
  change Theorem25ParameterBounds T r q proofLen δ timeBound
  constructor
  · intro m
    simp [proofLen, q]
  constructor
  · intro m
    have hlog : 0 < theorem25Log T m := by
      dsimp [theorem25Log]
      omega
    have hlogR : (0 : ℝ) < (theorem25Log T m : ℝ) := by
      exact_mod_cast hlog
    have hlog1 : 1 ≤ theorem25Log T m := by
      dsimp [theorem25Log]
      omega
    have hlog1R : (1 : ℝ) ≤ (theorem25Log T m : ℝ) := by
      exact_mod_cast hlog1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hlog
    · simp [q]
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
  · refine ⟨1, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro m
    have hloglog : 1 ≤ theorem25LogLog T m := by
      dsimp [theorem25LogLog]
      omega
    have hloglogR : (1 : ℝ) ≤ (theorem25LogLog T m : ℝ) := by
      exact_mod_cast hloglog
    have hdiff :
        (r m : ℝ) - (Nat.log 2 (T m + 1) : ℝ) = 1 := by
      dsimp [r, theorem25Log]
      rw [Nat.cast_add]
      norm_num
    rw [hdiff, abs_of_nonneg (by norm_num)]
    simpa using hloglogR
  constructor
  · refine ⟨1, 0, by norm_num, Filter.Eventually.of_forall ?_⟩
    intro m
    simp [q]
  · refine ⟨1, 0, 0, 0, by norm_num, ?_⟩
    intro n K
    simp [timeBound]

/-- The case `1 ≤ s` of Theorem 2.5 is trivial: a verifier that always accepts has acceptance
probability at most `1`, hence at most `s`. -/
theorem restrictedPCPPFamily_of_language_one_le_soundness
    (language : BinaryPairLanguageFamily) (time : ℕ → ℕ) (s : ℝ) (hs : 1 ≤ s) :
    RestrictedPCPPFamily language
      (theorem25Log time) (fun _ => 1) (fun m => 2 ^ theorem25Log time m)
      (fun m => 1 / (theorem25Log time m : ℝ)) s (fun _ _ => 1) := by
  intro n K
  let m := n + K
  let r := theorem25Log time m
  let Vq : PCP.QueryPCPVerifier (Fin n → Bool) (K + 2 ^ r) 1 1 (Fin (2 ^ r)) :=
    { query := fun _ _ _ => ⟨0, Nat.add_pos_right K (Nat.two_pow_pos r)⟩
      acceptLocal := fun _ _ _ => True
      validProof := fun _ _ => True }
  let V : PCP.BGHSV04.PCPPVerifier (Fin n → Bool) K (2 ^ r) 1 1 (Fin (2 ^ r))
      (fun x y => language K (List.ofFn x) y) (1 / (r : ℝ)) s :=
    { toQueryVerifier := Vq
      completeness := by
        intro x' y hy
        refine ⟨fun _ => ⟨0, by norm_num⟩, ?_⟩
        intro R
        change True
        trivial
      soundness := by
        intro x' y hfar π
        have hle : Vq.acceptanceProb x' (PCP.BGHSV04.combineProof y π) ≤ 1 :=
          Probability.eventProb_le_one _
        exact hle.trans hs }
  exact ⟨{ toPCPPVerifier := V }⟩

/-- The `K = 0` entries of the Theorem 2.5 family, which the positive-`K` construction does not
cover. There is only one implicit word at `K = 0`, so the local predicate can test the source
language directly.

The proof length (positive) and the query count are arbitrary, so that these entries can be
built at whatever layout the positive-`K` construction fixes. -/
theorem restrictedPCPP_zero_entry_of_language
    (language : BinaryPairLanguageFamily) (time : ℕ → ℕ) (s : ℝ) (hs : 0 < s) (n rexp proofLen queryCount : ℕ)
    (hproof : 0 < proofLen) :
    Nonempty (RestrictedPCPP (Fin n → Bool) 0
      proofLen 1 queryCount
      (Fin (2 ^ rexp))
      (fun x y => language 0 (List.ofFn x) y)
      (1 / (theorem25Log time n : ℝ)) s 1) := by
  let r := theorem25Log time n
  let emptyWord : Fin 0 → Fin 2 := Fin.elim0
  let Vq : PCP.QueryPCPVerifier (Fin n → Bool) (0 + proofLen) 1 queryCount (Fin (2 ^ rexp)) :=
    { query := fun _ _ _ => ⟨0, by omega⟩
      acceptLocal := fun x' _ _ => language 0 (List.ofFn x') emptyWord
      validProof := fun _ _ => True }
  let V : PCP.BGHSV04.PCPPVerifier (Fin n → Bool) 0 proofLen 1 queryCount (Fin (2 ^ rexp))
      (fun x y => language 0 (List.ofFn x) y) (1 / (r : ℝ)) s :=
    { toQueryVerifier := Vq
      completeness := by
        intro x' y hy
        refine ⟨fun _ => ⟨0, by norm_num⟩, ?_⟩
        intro R
        change language 0 (List.ofFn x') emptyWord
        have hyEq : y = emptyWord := Subsingleton.elim _ _
        simpa [hyEq] using hy
      soundness := by
        intro x' y hfar π
        by_cases hLang : language 0 (List.ofFn x') emptyWord
        · have hfarSelf := hfar emptyWord hLang
          have hyEq : y = emptyWord := Subsingleton.elim _ _
          have hdist :
              PCP.RobustLTC.relativeDistance y emptyWord = 0 := by
            rw [hyEq]
            simp [PCP.RobustLTC.relativeDistance]
          have hlog : 0 < r := by
            dsimp [r, theorem25Log]
            omega
          have hlogR : (0 : ℝ) < (r : ℝ) := by
            exact_mod_cast hlog
          have hδ : 0 < (1 / (r : ℝ)) := one_div_pos.mpr hlogR
          have hbad : (1 / (r : ℝ)) ≤ 0 := by
            rw [← hdist]
            exact hfarSelf
          exact (not_lt_of_ge hbad hδ).elim
        · simp [Vq, PCP.QueryPCPVerifier.acceptanceProb,
            PCP.QueryPCPVerifier.accepts, hLang]
          exact le_of_lt hs }
  exact ⟨{ toPCPPVerifier := by simpa [r] using V }⟩

end

end PCP.BGHSV05
