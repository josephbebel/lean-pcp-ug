import PCP.RobustLTC.Basic
import PCP.Verifier.AsymptoticScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic

/-!
# BSVW §5: locally testable code families

Section 5 ("Locally Testable Codes") of Ben-Sasson, Sudan, Vadhan, Wigderson, *Randomness-efficient
Low Degree Tests and Short PCPs via Epsilon-Biased Sets* (STOC'03) states two results, Lemma 5.1
and Theorem 5.2, whose proofs the paper only sketches: "A proof can be reconstructed using [17]
and details will be given in the final version" (§5). Here [17] is Goldreich–Sudan, *Locally
Testable Codes and PCPs of Almost-Linear Length*.

This file defines the kind of code family both results are about: `sqrtLog`, the tester's
`localView` and `rejectionProb`, and the structure `LTCFamily` with its basic API. Lemma 5.1 and
Theorem 5.2 (the latter restated as Theorem 1.2 in §1.2) are stated and proved in
`PCP.BSVW03.LTCConstruction`, from code families built in the Goldreich–Sudan component
`PCP.GoldreichSudan`; that component imports this file for `LTCFamily`.

## The definition of `LTCFamily`

* **Local testability** follows §1.2: "A code `C : Σ^n → Σ^m` is locally testable (with `q`
  queries), if there is a (probabilistic) testing procedure that on every vector `v ∈ Σ^m`, reads
  `q` coordinates of `v`, and rejects it with probability proportional to its distance from the
  code (i.e., the image of `C`). That is, elements of the code should always be accepted, and
  vectors far away from the code should be rejected with constant probability." The three
  clauses become `query` (`q` coordinates, with `q` independent of the message length),
  `completeness`, and `soundness`.
* **The coin space is finite** (`Fin (numCoins k)`), so "probability" is the uniform counting
  measure `rejectionProb`.
* **Linearity.** `encode k` is an `R`-linear map from messages `Fin k → R` to codewords
  `Fin (blockLength k) → (Fin (alphabetBits k) → R)`; the alphabet `{0,1}^l` is the module
  `Fin (alphabetBits k) → R`. The two theorems take `R = ZMod 2`, which is the paper's
  "`GF(2)`-linear". Injectivity is a separate field.
* **Distance `Ω(n)`** is a single positive `distanceConst`, valid for every `k ∈ Idx`, applied to
  the unnormalized `PCP.RobustLTC.hammingDistance`.
* **Per-coin acceptance.** Each coin sequence `R` has its own set `accept k R` of acceptable
  local views. The codes of §5 (the test of §4 on truncated Friedl–Sudan codes, and
  Goldreich–Sudan's Propositions 5.2 and 5.3) have acceptance conditions that vary with the coin
  sequence (for the line-vs-line test, the evaluation points `e, e'` of the paper's Eq. (2)
  depend on the sampled lines), and distinct linear conditions cannot in general be folded into
  the single local test `C` of a Tanner product `PCP.RobustLTC.tannerProduct G C`: their union
  accepts too much and their intersection too little. See the module docstring of
  `PCP.GoldreichSudan.InnerVerifier.Linear`.
* **Soundness, not robustness.** `soundness` is §1.2's "rejects it with probability
  proportional to its distance from the code". Robust local testability
  (`PCP.RobustLTC.IsRobust`: expected local distance dominates global distance) is a stronger
  property, which neither paper establishes for these codes.
* The characterization `Set.range encode = {w | ∀ R, the tester accepts w on R}` is not a field:
  it follows from `completeness` and `soundness` (`LTCFamily.range_encode_eq_alwaysAccepted`).
* Polynomial-time constructibility is not modelled (as for
  `PCP.MRAlmostLinear.Theorem2VerifierFamily`); only the combinatorial content (linearity,
  local testability, block length, alphabet size and distance) is.

## Non-degeneracy

The size bounds in `lemma5_1` and `theorem5_2` are what make those statements nontrivial:

1. *One codeword.* Excluded: `Idx_infinite` gives arbitrarily large `k ∈ Idx`, and
   `encode_injective` gives `2^k` codewords there; `LTCFamily.le_blockLength_mul_alphabetBits`
   proves `k ≤ blockLength k * alphabetBits k`.
2. *An always-accepting tester.* Then `rejectionProb ≡ 0`, so `soundness` puts every word at
   distance `0` from the code; by `LTCFamily.range_encode_eq_alwaysAccepted` the encoding is
   surjective, so `k = blockLength k * alphabetBits k`. A surjective code has minimum distance
   `1`, so `distance_ge` gives `distanceConst * blockLength k ≤ 1`: `blockLength k` is bounded
   and `alphabetBits k ≥ distanceConst * k` grows linearly. `theorem5_2` fixes
   `alphabetBits ≡ 1`, so `blockLength k ≥ k` is unbounded; `lemma5_1` bounds
   `alphabetBits k ≤ 2^{Õ(√log k)} = k^{o(1)}`. Either contradicts the above. The case `q = 0`
   reduces to this one: the only local view is the empty word, and `completeness` at the
   message `0` forces every `accept k R` to contain it.
3. *A tester that reads the whole word.* One symbol carries `alphabetBits k` bits, so the
   tester reads `q * alphabetBits k` of the codeword's `blockLength k * alphabetBits k ≥ k` bits:
   a `k^{o(1)}` fraction under `lemma5_1`'s alphabet bound, and `q` bits out of at least `k`
   under `theorem5_2`'s.
4. *Trivial soundness.* `soundness` quantifies over all words, with one `soundnessConst` for
   every `k ∈ Idx`; a code with `distanceToCode ≡ 0` is the surjective code of item 2.

Without the size bounds, `LTCFamily R q` has a degenerate inhabitant: `Idx = ℕ`,
`blockLength k = 2`, `alphabetBits k = k`, `encode x = fun _ => x` (two copies of the message,
one symbol each), `q = 2`, one coin reading both coordinates, and `accept = {v | v 0 = v 1}`.
Here `distanceConst = 1` and `soundnessConst = 1` work, since `distanceToCode ≤ 1` and a
non-codeword is rejected on the only coin. So the content of Lemma 5.1 and Theorem 5.2 lies in
their alphabet bounds; the same holds for the paper's §1.2 definition, which is meaningful only
together with the parameters of each statement.
-/

namespace PCP.BSVW03
section

open scoped BigOperators

noncomputable section

/-- `sqrt(log₂ n)` (stabilized at `n = 2` via `PCP.logInputSize`), the
paper's core sub-logarithmic parameter appearing in every `2^{O(√log n)}` /
`2^{Õ(√log n)}` bound in Sections 5 and 6. -/
def sqrtLog (n : ℕ) : ℝ := Real.sqrt (PCP.logInputSize n)

theorem sqrtLog_nonneg (n : ℕ) : 0 ≤ sqrtLog n := Real.sqrt_nonneg _

/-! ## Auxiliary facts about `PCP.RobustLTC.distanceToCode`

`PCP.RobustLTC.Basic` supplies `distanceToCode_le` and `distanceToCode_nonneg`; this section
proves that a word at distance zero from a nonempty code is in the code. -/

namespace Aux

variable {Index A : Type*} [Fintype Index] [Fintype A] [DecidableEq Index] [DecidableEq A]

omit [Fintype A] [DecidableEq Index] in
theorem eq_of_hammingDistance_eq_zero {x y : PCP.RobustLTC.Word Index A}
    (h : PCP.RobustLTC.hammingDistance x y = 0) : x = y := by
  classical
  funext i
  by_contra hne
  have hmem : i ∈ (Finset.univ : Finset Index).filter (fun i => x i ≠ y i) := by
    simp [hne]
  rw [PCP.RobustLTC.hammingDistance, Finset.card_eq_zero] at h
  simp [h] at hmem

/-- A word strictly outside a nonempty code is at strictly positive distance
from it. -/
theorem distanceToCode_pos_of_not_mem [Nonempty Index]
    {C : Set (PCP.RobustLTC.Word Index A)} {w : PCP.RobustLTC.Word Index A}
    (hC : C.Nonempty) (hw : w ∉ C) : 0 < PCP.RobustLTC.distanceToCode C w := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  split
  · next h =>
      refine (Finset.lt_inf'_iff h).2 ?_
      intro c hc
      have hcC : c ∈ C := by simpa using (Finset.mem_filter.mp hc).2
      have hne : w ≠ c := fun heq => hw (heq ▸ hcC)
      have hpos : 0 < PCP.RobustLTC.hammingDistance w c := by
        rcases Nat.eq_zero_or_pos (PCP.RobustLTC.hammingDistance w c) with h0 | h0
        · exact absurd (eq_of_hammingDistance_eq_zero h0) hne
        · exact h0
      have : (0 : ℝ) < (PCP.RobustLTC.hammingDistance w c : ℝ) := by exact_mod_cast hpos
      exact div_pos this hcard
  · next h =>
      rcases hC with ⟨c, hcC⟩
      exact absurd ⟨c, by simp [hcC]⟩ h

/-- Distance zero to a nonempty code means membership. -/
theorem mem_of_distanceToCode_eq_zero [Nonempty Index]
    {C : Set (PCP.RobustLTC.Word Index A)} {w : PCP.RobustLTC.Word Index A}
    (hC : C.Nonempty) (h : PCP.RobustLTC.distanceToCode C w = 0) : w ∈ C := by
  by_contra hw
  exact absurd h (ne_of_gt (distanceToCode_pos_of_not_mem hC hw))

end Aux

/-! ## The tester's local view and rejection probability -/

/-- The `q`-symbol local view of a word `w` through one query pattern
(§1.2, "reads `q` coordinates of `v`"). -/
def localView {n q : ℕ} {A : Type*} (query : Fin q → Fin n)
    (w : PCP.RobustLTC.Word (Fin n) A) : PCP.RobustLTC.Word (Fin q) A :=
  fun i => w (query i)

/-- The probability, over the uniform choice of one of `m` coin sequences, that
the tester rejects `w`. Each coin sequence `R` selects `q` coordinates
`query R` and a set `accept R` of acceptable local views; the acceptance
condition is allowed to depend on `R`, which is exactly the generality that a
single `PCP.RobustLTC.tannerProduct` local test lacks. -/
def rejectionProb {n q m : ℕ} {A : Type*} (query : Fin m → Fin q → Fin n)
    (accept : Fin m → Set (PCP.RobustLTC.Word (Fin q) A))
    (w : PCP.RobustLTC.Word (Fin n) A) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin m)).filter
    fun R => localView (query R) w ∉ accept R).card : ℝ) / (m : ℝ)

theorem rejectionProb_nonneg {n q m : ℕ} {A : Type*} (query : Fin m → Fin q → Fin n)
    (accept : Fin m → Set (PCP.RobustLTC.Word (Fin q) A))
    (w : PCP.RobustLTC.Word (Fin n) A) : 0 ≤ rejectionProb query accept w := by
  classical
  unfold rejectionProb
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A word accepted on every coin sequence is rejected with probability zero. -/
theorem rejectionProb_eq_zero {n q m : ℕ} {A : Type*} (query : Fin m → Fin q → Fin n)
    (accept : Fin m → Set (PCP.RobustLTC.Word (Fin q) A))
    (w : PCP.RobustLTC.Word (Fin n) A)
    (h : ∀ R, localView (query R) w ∈ accept R) :
    rejectionProb query accept w = 0 := by
  classical
  unfold rejectionProb
  have : ((Finset.univ : Finset (Fin m)).filter
      fun R => localView (query R) w ∉ accept R) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 ?_
    intro R _
    simpa using h R
  simp [this]

/-! ## The structure -/

/-- A `q`-query, `R`-linear, locally testable code family indexed by message
length `k`, matching the common shape of Lemma 5.1 and Theorem 5.2: "a ...
family of ... LTCs mapping `k` bits to `n` symbols ... tested with `q` queries.
Furthermore the codes have distance `Ω(n)`."

Local testability is §1.2 and nothing more: a tester reading `q`
coordinates (`q` fixed, independent of `k`), perfect completeness, and
rejection probability proportional to the distance from the code. The
quantitative size bounds specific to each theorem are added on top of this
shared shape by `lemma5_1` / `theorem5_2` (in `PCP.BSVW03.LTCConstruction`);
the module docstring explains why the statements need them. -/
structure LTCFamily (R : Type*) [CommRing R] [Fintype R] [DecidableEq R] [Nontrivial R]
    (q : ℕ) where
  /-- The (infinite) set of message lengths the family is defined for
  ("for infinitely many `k`"). -/
  Idx : Set ℕ
  Idx_infinite : Idx.Infinite
  /-- Block length `n(k)`. -/
  blockLength : ℕ → ℕ
  /-- Alphabet bit-width `l(k)`; the alphabet is `R^{l(k)}`, i.e. `{0,1}^{l(k)}`
  when `R = ZMod 2`. -/
  alphabetBits : ℕ → ℕ
  /-- The `R`-linear encoding map. -/
  encode : ∀ k, (Fin k → R) →ₗ[R]
    (Fin (blockLength k) → (Fin (alphabetBits k) → R))
  /-- A code must not collapse distinct messages. -/
  encode_injective : ∀ k ∈ Idx, Function.Injective (encode k)
  /-- Number of coin sequences of the (probabilistic) tester. -/
  numCoins : ℕ → ℕ
  numCoins_pos : ∀ k ∈ Idx, 0 < numCoins k
  /-- Which `q` codeword positions the tester reads on each coin sequence.
  `q` does not depend on `k`. -/
  query : ∀ k, Fin (numCoins k) → Fin q → Fin (blockLength k)
  /-- The acceptance predicate on the `q`-symbol local view. It may depend on
  the coin sequence. -/
  accept : ∀ k, Fin (numCoins k) →
    Set (PCP.RobustLTC.Word (Fin q) (Fin (alphabetBits k) → R))
  /-- Perfect completeness: "elements of the code should always be accepted"
  (§1.2). -/
  completeness : ∀ k ∈ Idx, ∀ x : Fin k → R, ∀ Rd,
    localView (query k Rd) (encode k x) ∈ accept k Rd
  /-- The (fixed, `k`-independent) soundness constant. -/
  soundnessConst : ℝ
  soundnessConst_pos : 0 < soundnessConst
  /-- Soundness: the tester "rejects [a word] with probability proportional to
  its distance from the code" (§1.2), with a single constant of
  proportionality valid for every `k ∈ Idx`. -/
  soundness : ∀ k ∈ Idx, ∀ w : Fin (blockLength k) → (Fin (alphabetBits k) → R),
    soundnessConst *
        PCP.RobustLTC.distanceToCode (Set.range (encode k)) w ≤
      rejectionProb (query k) (accept k) w
  /-- The (fixed, `k`-independent) relative-distance constant witnessing
  distance `Ω(n)`. -/
  distanceConst : ℝ
  distanceConst_pos : 0 < distanceConst
  distance_ge : ∀ k ∈ Idx, ∀ x y : Fin k → R, x ≠ y →
    distanceConst * (blockLength k : ℝ) ≤
      (PCP.RobustLTC.hammingDistance (encode k x) (encode k y) : ℝ)

namespace LTCFamily

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R] [Nontrivial R] {q : ℕ}
  (Fam : LTCFamily R q)

/-- A codeword carries at least as many `R`-symbols as the message does:
`k ≤ n(k) · l(k)`. This is the quantitative form of "the code is not a
one-codeword code" -- see item 1 of the module docstring's non-degeneracy
analysis. -/
theorem le_blockLength_mul_alphabetBits {k : ℕ} (hk : k ∈ Fam.Idx) :
    k ≤ Fam.blockLength k * Fam.alphabetBits k := by
  classical
  have hcard := Fintype.card_le_of_injective _ (Fam.encode_injective k hk)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul] at hcard
  rw [Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).1 hcard

theorem blockLength_pos {k : ℕ} (hk : k ∈ Fam.Idx) (hk0 : k ≠ 0) :
    0 < Fam.blockLength k := by
  have := Fam.le_blockLength_mul_alphabetBits hk
  rcases Nat.eq_zero_or_pos (Fam.blockLength k) with h | h
  · simp [h] at this; omega
  · exact h

theorem alphabetBits_pos {k : ℕ} (hk : k ∈ Fam.Idx) (hk0 : k ≠ 0) :
    0 < Fam.alphabetBits k := by
  have := Fam.le_blockLength_mul_alphabetBits hk
  rcases Nat.eq_zero_or_pos (Fam.alphabetBits k) with h | h
  · simp [h] at this; omega
  · exact h

/-- For `k ∈ Idx` with `k ≠ 0`, the code is exactly the set of words the tester accepts on every
coin sequence: `Set.range encode = {w | ∀ R, localView (query k R) w ∈ accept k R}`.

`completeness` gives `⊆`, and `soundness` with `soundnessConst > 0` gives `⊇`, since an
always-accepted word is at distance `0` from the code.

The hypothesis `k ≠ 0` is needed: at `k = 0` the block length may be `0`,
and `PCP.RobustLTC.relativeDistance` divides by the block length, so every word
is at distance `0` from every code. -/
theorem range_encode_eq_alwaysAccepted {k : ℕ} (hk : k ∈ Fam.Idx) (hk0 : k ≠ 0) :
    Set.range (Fam.encode k) =
      {w | ∀ Rd, localView (Fam.query k Rd) w ∈ Fam.accept k Rd} := by
  classical
  have hpos := Fam.blockLength_pos hk hk0
  have : Nonempty (Fin (Fam.blockLength k)) := ⟨⟨0, hpos⟩⟩
  ext w
  constructor
  · rintro ⟨x, rfl⟩ Rd
    exact Fam.completeness k hk x Rd
  · intro hw
    have hzero : rejectionProb (Fam.query k) (Fam.accept k) w = 0 :=
      rejectionProb_eq_zero _ _ _ hw
    have hle := Fam.soundness k hk w
    rw [hzero] at hle
    have hd0 : PCP.RobustLTC.distanceToCode (Set.range (Fam.encode k)) w = 0 :=
      le_antisymm
        (nonpos_of_mul_nonpos_right hle Fam.soundnessConst_pos |>.trans_eq rfl)
        (PCP.RobustLTC.distanceToCode_nonneg _ _)
    exact Aux.mem_of_distanceToCode_eq_zero ⟨Fam.encode k 0, ⟨0, rfl⟩⟩ hd0

end LTCFamily

end

end
end PCP.BSVW03
