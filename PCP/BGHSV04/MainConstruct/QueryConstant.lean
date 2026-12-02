import PCP.BGHSV04.General.Window.BalancedUniform
import PCP.BGHSV04.General.Parameters.EnlargedSize
import PCP.BGHSV04.General.Parameters.EnlargedNumerics
import PCP.BGHSV04.Transform.BoundedWalkLength
import PCP.BGHSV04.MainConstruct.Assembly
import PCP.BGHSV04.General.Window.BalancedArityCycle
import PCP.BGHSV04.General.Window.RepBound
import PCP.BGHSV04.General.Parameters.WindowChoices
import PCP.BGHSV04.General.Window.QuadraticDelta
import PCP.BGHSV04.General.Window.BundleWidth

/-!
# The query count and query constant of the general-`m` Main Construct

The numeric definitions behind the query bound of `exists_generalMainConstruct`: the binary query
count `generalWindowPackagedQueryCount` of the general-`m` window verifier (§1), with its
`n^{1/m}` bound, and the constant `generalMainConstructQueryConstant` (§2) that bounds the factor
multiplying `n^{1/m}`.  Section 4 of `PCP.BGHSV04.MainConstruct.General` derives the exponent
`c·m` of that constant.
-/

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-! ### 1. The query count of the general-`m` window verifier -/

/-- The binary query count of the general-`m` window verifier, as a natural number:
`((7 + rep)·|F| + |H|) · width` with `|F| = 2^{blockHeight m n + fieldExp}` and
`|H| = 2^{blockHeight m n}`.

`(7 + rep)·|F| + |H|` is the query count of the underlying verifier, which does not depend on the
random string (`bundledPhysicalGeneralFullQueryCountRep_eq`).  The later transformations (the
arity balancing `balancedQueryCount · L`, the `(inputRepeat, proofRepeat)` weighting and the
block error-correcting code) each multiply it by a fixed width, and `width` is their product; it
carries the `poly(log n, 1/δ)` factor.  `generalWindowPackagedQueryCount_pow_lt_of_le` shows that
a fixed width keeps the `n^{1/m}` shape, which the factorial `M !` would destroy, since its
multiplier `(M-1)!` grows with `n`. -/
def generalWindowPackagedQueryCount (m n rep fieldExp width : ℕ) : ℕ :=
  ((7 + rep) * 2 ^ (blockHeight m n + fieldExp) + 2 ^ blockHeight m n) * width

/-- At a field of size `2^{blockHeight m n + fieldExp}`, `generalWindowPackagedQueryCount` equals
`bundledPhysicalGeneralFullQueryCountRep rep F |H|` times the width. -/
theorem generalWindowPackagedQueryCount_eq_carrier
    (m n rep fieldExp width : ℕ) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    generalWindowPackagedQueryCount m n rep fieldExp width =
      bundledPhysicalGeneralFullQueryCountRep rep F (2 ^ blockHeight m n) * width := by
  rw [generalWindowPackagedQueryCount, bundledPhysicalGeneralFullQueryCountRep_eq, hF]

/-- `generalWindowPackagedQueryCount` is the balanced binary query count of the general-`m` window
verifier, with `width` the product of the three widths `L`, `inputRepeat + proofRepeat` and
`bundleBits + eccBlockLength bundleBits`.

The left-hand side is the query-count expression of the balanced general-window verifiers of
`PCP.BGHSV04.General.Window.BalancedPCPP`, the form without a factorial. -/
theorem generalWindowPackagedQueryCount_eq_balancedBinary
    (m n rep fieldExp L inputRepeat proofRepeat bundleBits : ℕ) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + fieldExp)) :
    binaryQueryCount bundleBits
        (weightedQueryCount
          (balancedQueryCount
            (bundledPhysicalGeneralFullQueryCountRep rep F (2 ^ blockHeight m n)) L)
          inputRepeat proofRepeat) =
      generalWindowPackagedQueryCount m n rep fieldExp
        (L * ((inputRepeat + proofRepeat) * (bundleBits + eccBlockLength bundleBits))) := by
  rw [balancedGeneralWindowBinaryQueryCount_eq,
    generalWindowPackagedQueryCount_eq_carrier m n rep fieldExp _ F hF]
  ring

/-- The node block is no larger than the field, so the query count is at most
`(8 + rep)·2^{fieldExp}·width·|H|`. -/
theorem generalWindowPackagedQueryCount_le (m n rep fieldExp width : ℕ) :
    generalWindowPackagedQueryCount m n rep fieldExp width ≤
      (8 + rep) * 2 ^ fieldExp * width * 2 ^ blockHeight m n := by
  have hle : (2 : ℕ) ^ blockHeight m n ≤ 2 ^ (blockHeight m n + fieldExp) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcarrier : (7 + rep) * 2 ^ (blockHeight m n + fieldExp) + 2 ^ blockHeight m n ≤
      (8 + rep) * 2 ^ (blockHeight m n + fieldExp) := by
    have hsplit : (8 + rep) * 2 ^ (blockHeight m n + fieldExp) =
        (7 + rep) * 2 ^ (blockHeight m n + fieldExp) + 2 ^ (blockHeight m n + fieldExp) := by
      ring
    omega
  have hshape : (8 + rep) * 2 ^ (blockHeight m n + fieldExp) * width =
      (8 + rep) * 2 ^ fieldExp * width * 2 ^ blockHeight m n := by
    rw [pow_add]
    ring
  calc generalWindowPackagedQueryCount m n rep fieldExp width
      ≤ (8 + rep) * 2 ^ (blockHeight m n + fieldExp) * width :=
        Nat.mul_le_mul_right _ hcarrier
    _ = (8 + rep) * 2 ^ fieldExp * width * 2 ^ blockHeight m n := hshape

/-- **The `n^{1/m}` bound for the general-`m` window query count.**

The `blockHeight` form of the bounds of `PCP.BGHSV04.General.Window.QueryCount`, for the whole
binary query count `Q`: `Q^m < C^m·2^m·5(3n+19)`, i.e. `Q = O(C·n^{1/m})`, for
`C = (8 + rep)·2^{fieldExp}·width`. -/
theorem generalWindowPackagedQueryCount_pow_lt {m n rep fieldExp width : ℕ}
    (hm : 0 < m) (hw : 0 < width) :
    generalWindowPackagedQueryCount m n rep fieldExp width ^ m <
      ((8 + rep) * 2 ^ fieldExp * width) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hpos : 0 < ((8 + rep) * 2 ^ fieldExp * width) ^ m := Nat.pow_pos (by positivity)
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  calc generalWindowPackagedQueryCount m n rep fieldExp width ^ m
      ≤ ((8 + rep) * 2 ^ fieldExp * width * 2 ^ blockHeight m n) ^ m :=
        Nat.pow_le_pow_left (generalWindowPackagedQueryCount_le m n rep fieldExp width) m
    _ = ((8 + rep) * 2 ^ fieldExp * width) ^ m * (2 ^ blockHeight m n) ^ m := by
        rw [Nat.mul_pow]
    _ < ((8 + rep) * 2 ^ fieldExp * width) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
        exact Nat.mul_lt_mul_of_le_of_lt le_rfl hblock hpos

/-- The same bound with `C` replaced by any upper bound on `(8 + rep)·2^{fieldExp}·width`.  The
Main Construct uses it with an explicit `poly(log n, 1/δ)` bound `C`. -/
theorem generalWindowPackagedQueryCount_pow_lt_of_le {m n rep fieldExp width C : ℕ}
    (hm : 0 < m) (hw : 0 < width) (hC : (8 + rep) * 2 ^ fieldExp * width ≤ C) :
    generalWindowPackagedQueryCount m n rep fieldExp width ^ m <
      C ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  refine lt_of_lt_of_le (generalWindowPackagedQueryCount_pow_lt hm hw) ?_
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC m)

/-- Multiplying the width by `t` multiplies the query count by `t`.

This absorbs the Lemma 2.11 walk length: the error-reduced verifier queries `t · Q` positions,
which is the query count at width `width · t`. -/
theorem generalWindowPackagedQueryCount_mul (m n rep fieldExp width t : ℕ) :
    generalWindowPackagedQueryCount m n rep fieldExp (width * t) =
      t * generalWindowPackagedQueryCount m n rep fieldExp width := by
  simp only [generalWindowPackagedQueryCount]
  ring

/-- The query count is positive when the width is. -/
theorem generalWindowPackagedQueryCount_pos {m n rep fieldExp width : ℕ} (hw : 0 < width) :
    0 < generalWindowPackagedQueryCount m n rep fieldExp width := by
  have h : 0 < (7 + rep) * 2 ^ (blockHeight m n + fieldExp) + 2 ^ blockHeight m n := by
    have := Nat.two_pow_pos (blockHeight m n)
    omega
  exact Nat.mul_pos h hw

/-! ### 2. The query constant of the general-`m` Main Construct -/

/-- The base of the query constant of the general-`m` Main Construct:
`m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2`.

This is the base of Theorem 3.1's `poly(m, log n, 1/γ, 1/δ)`.  It contains `γ` as well as `δ`; the
paper absorbs the soundness error into the `poly` because Theorem 3.1's hypothesis `δ ≤ γ/c` gives
`1/γ ≤ 1/(cδ)`.  It is `≥ 4` whenever `2 ≤ m` (`four_le_generalMainConstructQueryBase`), so
raising it to a larger power weakens a bound. -/
def generalMainConstructQueryBase (m n : ℕ) (γ δ : ℝ) : ℕ :=
  m + Nat.log 2 n + ⌈1 / γ⌉₊ + ⌈1 / δ⌉₊ + 2

/-- At `2 ≤ m` the base is at least `4`; in particular it is `> 1`, so the query constant is
monotone in its exponent (`generalMainConstructQueryConstant_le_of_le`). -/
theorem four_le_generalMainConstructQueryBase {m : ℕ} (hm : 2 ≤ m) (n : ℕ) (γ δ : ℝ) :
    4 ≤ generalMainConstructQueryBase m n γ δ := by
  simp only [generalMainConstructQueryBase]
  omega

/-- **The query constant of the general-`m` Main Construct**, as an explicit natural number:

`generalMainConstructQueryConstant c m n γ δ = (m + log₂ n + ⌈1/γ⌉ + ⌈1/δ⌉ + 2)^(c·m)`.

**The exponent is `c·m`, not `c`.**  §3 of the paper states the decision (hence query) complexity
of the Main Construct as `n^{1/m}·poly(log n, 1/δ)`, a fixed power of the base.  Section 4 of
`PCP.BGHSV04.MainConstruct.General` shows that the general-window
construction cannot reach a fixed power: `hFsize` forces `2^{fieldExp} ≥ 100·(118·m·(m+1) + 1)`
for any admissible field, and the input term of
`bundledPhysicalGeneralWindowWeightedRobustThreshold` forces
`rep = Θ(|F|^m/n) = Θ(2^{fieldExp·m})` independently of `n`, so
`(8 + rep)·2^{fieldExp}·width` is `m^{Θ(m)}`.  The exponent `c·m` is reachable.

**The factor `m` comes from the query accounting, not from the construction** (same section).
`rep` is charged against the whole line (`K = |F|`), not against the input locations on it; the
complementary proof share bounds the local view by `12·C/γ` with no `K` at all
(`baseGeneralQueryCardDen_le_of_proofShare`).

Each factor of the query count fits inside `base ^ (c·m)` for a large enough universal `c`, and
each is bounded by a fixed power of the base except `rep`:

* the field exponent `2^{blockWindowFieldExponent m ε} ≤ (m + ⌈1/ε⌉ + 2)^20 = Θ(m²/ε)`
  (`pow_blockWindowFieldExponent_le_poly`), with no `n`;
* the bundle width `bundleBits + eccBlockLength bundleBits = poly(m, log n)` (the §8.2 bundle
  holds the `l = Θ(log n)` layers, module `PCP.BGHSV04.General.QueryComplexity`);
* the weighting towards input queries, `inputRepeat + proofRepeat = Θ(1/γ)`;
* the arity-balancing width `L = Θ(1/δ)` (module `PCP.BGHSV04.Verifier.BalancedArity`);
* the Lemma 2.11 walk length `goldreichWalkLengthBound = poly(1/ε, 1/γ, 1/(1-s))`
  (`goldreichWalkLengthBound_le`);
* the constant `α` of the Ben-Sasson–Sudan–Vadhan–Wigderson low-degree test, unknown but
  independent of `n`, absorbed by `∃ c`;
* `rep = Θ(2^{fieldExp·m}/γ) = Θ(m^{Θ(m)})`, the one factor whose exponent grows with `m`, and the
  reason the exponent here is `c·m` rather than `c`.

A fixed exponent `c` is reached instead with the line-independent input width
`generalWindowInputWidth C γ = ⌈6C/γ⌉` (`generalWindowFixedWidth_le_field : … ≤ 72·|F|/γ`),
which changes the construction; see `exists_generalMainConstructFixed`. -/
def generalMainConstructQueryConstant (c m n : ℕ) (γ δ : ℝ) : ℕ :=
  generalMainConstructQueryBase m n γ δ ^ (c * m)

/-- The query constant is monotone in the universal constant `c` (at `2 ≤ m`, where the base
exceeds `1`), so the parameter selection may take `c` as large as it needs. -/
theorem generalMainConstructQueryConstant_le_of_le {c c' m : ℕ} (hm : 2 ≤ m) (hcc : c ≤ c')
    (n : ℕ) (γ δ : ℝ) :
    generalMainConstructQueryConstant c m n γ δ ≤ generalMainConstructQueryConstant c' m n γ δ := by
  have hbase : 1 ≤ generalMainConstructQueryBase m n γ δ :=
    le_trans (by norm_num) (four_le_generalMainConstructQueryBase hm n γ δ)
  exact Nat.pow_le_pow_right hbase (Nat.mul_le_mul_right _ hcc)

/-- If `A` is at most the base and `k ≤ c·m`, then `A ^ k` is at most the query constant.

The parameter selection bounds `(8 + rep)·2^{fieldExp}·width` this way, as a product of `O(m)`
factors each `poly(m, log n, 1/γ, 1/δ)`, `Θ(m)` of them coming from `rep = Θ(2^{fieldExp·m})`. -/
theorem pow_le_generalMainConstructQueryConstant {A k c m n : ℕ} {γ δ : ℝ}
    (hA : A ≤ generalMainConstructQueryBase m n γ δ) (hk : k ≤ c * m) :
    A ^ k ≤ generalMainConstructQueryConstant c m n γ δ := by
  refine le_trans (Nat.pow_le_pow_left hA k) ?_
  refine Nat.pow_le_pow_right ?_ hk
  simp only [generalMainConstructQueryBase]
  omega

end

end
end PCP.BGHSV04
