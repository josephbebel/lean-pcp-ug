import PCP.BGHSV04.Fanout.PaddedStructured
import PCP.BGHSV04.Fanout.BlockRegrouping
import PCP.BGHSV04.General.QueryComplexity

/-!
# Padding the route dimension to a multiple of `m`

`PCP.BGHSV04.Fanout.BlockRegrouping` presents the wrapped de Bruijn node name as `m` blocks of `h`
bits, for any factorization `m * h = RouteDimension C`. That factorization needs `m` to divide the
route dimension, which this file arranges.

The `m = 1` construction pads every Circuit Value instance so that its expanded-node count is
exactly `2 ^ uniformRouteDimension n` (`PCP.BGHSV04.Fanout.PaddedStructured`), hence its route
dimension is exactly `uniformRouteDimension n = ⌈log₂ (5·(3n+19))⌉`. Here the same padding targets
`blockedRouteDimension m n = m · ⌈uniformRouteDimension n / m⌉` instead, the least multiple of `m`
that is at least as large. The cost is a factor of at most `2^{m-1}` in the node count, a constant
for fixed `m`, and the gain is that the §6.2 block height

`blockHeight m n = ⌈uniformRouteDimension n / m⌉`

satisfies `(2 ^ blockHeight m n) ^ m < 2 ^ m · (5 · (3n + 19))`, i.e. `|H| = O(n^{1/m})`
(`pow_blockHeight_pow_lt`). Since the general-`m` construction needs only `blockHeight m n ≤
dim_{𝔽₂} F`, this gives the paper's `|F| = poly(m)·n^{1/m}`, in place of `|F| = Θ(n)` for
`m = 1`. The file ends with the resulting `n^{1/m}` bound on the query count
(`bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight`).
-/

namespace PCP.BGHSV04.TwoIndex

open PCP.BGHSV04

open PCP.BGHSV04

namespace StraightLineBridge

open CircuitNormalization
open CircuitPadding
open FanoutCircuit
open FanoutRoute

noncomputable section

/-! ## The `m`-divisible uniform route dimension -/

/-- The §6.2 **block height** at ambient dimension `m` and input size `n`: the number of name bits
carried by one field coordinate, `⌈uniformRouteDimension n / m⌉`. -/
def blockHeight (m n : ℕ) : ℕ := (uniformRouteDimension n + (m - 1)) / m

/-- The uniform route dimension rounded up to a multiple of `m`. -/
def blockedRouteDimension (m n : ℕ) : ℕ := m * blockHeight m n

theorem uniformRouteDimension_pos (n : ℕ) : 0 < uniformRouteDimension n :=
  Nat.clog_pos (by norm_num) (by omega)

theorem blockHeight_pos {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 < blockHeight m n := by
  have h1 : m * ((uniformRouteDimension n + (m - 1)) / m) +
      (uniformRouteDimension n + (m - 1)) % m = uniformRouteDimension n + (m - 1) :=
    Nat.div_add_mod _ _
  have h2 : (uniformRouteDimension n + (m - 1)) % m < m := Nat.mod_lt _ hm
  have h3 : 0 < uniformRouteDimension n := uniformRouteDimension_pos n
  rcases Nat.eq_zero_or_pos (blockHeight m n) with h | h
  · rw [blockHeight] at h
    rw [h] at h1
    omega
  · exact h

theorem uniformRouteDimension_le_blockedRouteDimension {m : ℕ} (hm : 0 < m) (n : ℕ) :
    uniformRouteDimension n ≤ blockedRouteDimension m n := by
  have h1 : m * ((uniformRouteDimension n + (m - 1)) / m) +
      (uniformRouteDimension n + (m - 1)) % m = uniformRouteDimension n + (m - 1) :=
    Nat.div_add_mod _ _
  have h2 : (uniformRouteDimension n + (m - 1)) % m < m := Nat.mod_lt _ hm
  simp only [blockedRouteDimension, blockHeight]
  omega

theorem blockedRouteDimension_lt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    blockedRouteDimension m n < uniformRouteDimension n + m := by
  have h1 : m * ((uniformRouteDimension n + (m - 1)) / m) +
      (uniformRouteDimension n + (m - 1)) % m = uniformRouteDimension n + (m - 1) :=
    Nat.div_add_mod _ _
  simp only [blockedRouteDimension, blockHeight]
  omega

/-- The defining property of `uniformRouteDimension` in the direction the `n^{1/m}` bound needs:
one bit below the ceiling logarithm is already below the node count. -/
theorem pow_pred_uniformRouteDimension_lt (n : ℕ) :
    2 ^ (uniformRouteDimension n - 1) < 5 * (3 * n + 19) := by
  have key : ∀ x : ℕ, 1 < x → (2 : ℕ) ^ (Nat.clog 2 x - 1) < x := fun x hx =>
    Nat.pow_pred_clog_lt_self 2 hx
  exact key _ (by omega)

/-- **`|H| = O(n^{1/m})`.**

The §6.2 block alphabet `H = 𝔽₂^{blockHeight m n}` satisfies `|H|^m < 2^m · (5·(3n+19))`; the right
side is the node-count bound `5·(3n+19)` of the padded Circuit Value instance, inflated by the
constant `2^m` paid for rounding the route dimension up to a multiple of `m`. For `m = 1` the
corresponding quantity is `|H| = 2^{uniformRouteDimension n} = Θ(n)`. -/
theorem pow_blockHeight_pow_lt {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) := by
  have hlt := blockedRouteDimension_lt hm n
  have hstep : (2 ^ blockHeight m n) ^ m = 2 ^ blockedRouteDimension m n := by
    rw [← pow_mul, blockedRouteDimension, Nat.mul_comm m (blockHeight m n)]
  have hmono : 2 ^ blockedRouteDimension m n ≤ 2 ^ (uniformRouteDimension n + (m - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hclog : 2 ^ (uniformRouteDimension n - 1) < 5 * (3 * n + 19) :=
    pow_pred_uniformRouteDimension_lt n
  have hsplit : 2 ^ (uniformRouteDimension n + (m - 1)) =
      2 ^ m * 2 ^ (uniformRouteDimension n - 1) := by
    rw [← pow_add]
    congr 1
    have := uniformRouteDimension_pos n
    omega
  calc (2 ^ blockHeight m n) ^ m = 2 ^ blockedRouteDimension m n := hstep
    _ ≤ 2 ^ (uniformRouteDimension n + (m - 1)) := hmono
    _ = 2 ^ m * 2 ^ (uniformRouteDimension n - 1) := hsplit
    _ < 2 ^ m * (5 * (3 * n + 19)) := by
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        gcongr

/-! ## The `m`-divisibly padded Circuit Value instance -/

/-- The number of unreachable constant nodes appended so that the padded expanded-node count is
exactly `2 ^ blockedRouteDimension m n`.  This is `routePadCount` with the `m`-divisible target. -/
def blockRoutePadCount {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) : ℕ :=
  max 17
    (2 ^ blockedRouteDimension m n -
      Fintype.card (ExpandedNode
        (CircuitNormalization.normalizeCircuit (liftInputCircuit (translatedCircuit C) hk))))

theorem blockRoutePadCount_def {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    blockRoutePadCount m C hk =
      max 17
        (2 ^ blockedRouteDimension m n -
          Fintype.card (ExpandedNode
            (CircuitNormalization.normalizeCircuit
              (liftInputCircuit (translatedCircuit C) hk)))) := rfl

attribute [irreducible] blockRoutePadCount

theorem blockRoutePadCount_ge_seventeen {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    17 ≤ blockRoutePadCount m C hk := by
  rw [blockRoutePadCount_def]
  exact le_max_left _ _

/-- The Circuit Value instance padded so that its route dimension is a multiple of `m`. -/
def blockPaddedTranslatedCircuit {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    Circuit (n + (C.numVars + 2) + blockRoutePadCount m C hk) n :=
  CircuitPadding.appendCircuit
    (CircuitNormalization.normalizeCircuit
      (liftInputCircuit (translatedCircuit C) hk)) (blockRoutePadCount m C hk)

theorem blockPaddedTranslatedCircuit_oneInputNodePerVar
    {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    OneInputNodePerVar (blockPaddedTranslatedCircuit m C hk) := by
  simpa [blockPaddedTranslatedCircuit] using
    (CircuitPadding.appendCircuit_oneInputNodePerVar
      (CircuitNormalization.normalizeCircuit
        (liftInputCircuit (translatedCircuit C) hk)) (blockRoutePadCount m C hk)
      (CircuitNormalization.normalizeCircuit_oneInputNodePerVar
        (liftInputCircuit (translatedCircuit C) hk)))

theorem blockPaddedTranslatedCircuit_routeDimension_ge_five
    {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    5 ≤ RouteDimension (blockPaddedTranslatedCircuit m C hk) := by
  simpa [blockPaddedTranslatedCircuit] using
    (CircuitPadding.appendCircuit_routeDimension_ge_five
      (CircuitNormalization.normalizeCircuit
        (liftInputCircuit (translatedCircuit C) hk)) (blockRoutePadCount m C hk)
      (blockRoutePadCount_ge_seventeen m C hk))

theorem blockPaddedTranslatedCircuit_satisfiable_iff
    {n k : ℕ} (m : ℕ) (C : PCP.Circuit k) (hk : k ≤ n) :
    (blockPaddedTranslatedCircuit m C hk).Satisfiable ↔ C.Satisfiable := by
  have hpad :
      (blockPaddedTranslatedCircuit m C hk).Satisfiable ↔
        (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable :=
    CircuitPadding.appendCircuit_satisfiable_iff _ _
  have hnorm :
      (CircuitNormalization.normalizeCircuit
          (liftInputCircuit (translatedCircuit C) hk)).Satisfiable ↔
        (liftInputCircuit (translatedCircuit C) hk).Satisfiable := by
    constructor
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, (CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ).symm ▸ hσ⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨σ, CircuitNormalization.normalizeCircuit_preserves_function
        (liftInputCircuit (translatedCircuit C) hk) σ ▸ hσ⟩
  exact hpad.trans (hnorm.trans
    ((liftInputCircuit_satisfiable_iff (translatedCircuit C) hk).trans
      (translatedCircuit_satisfiable_iff C)))

/-- **The `m`-divisible route dimension is attained exactly.**

The analogue of `inputPaddedTranslatedCircuit_routeDimension_eq` with the `m`-divisible target. -/
theorem blockPaddedTranslatedCircuit_routeDimension_eq
    {n : ℕ} (m : ℕ) (hm : 0 < m) (X : CircuitValueInput n) :
    RouteDimension (blockPaddedTranslatedCircuit m X.2.1 X.1.2) = blockedRouteDimension m n := by
  set base := CircuitNormalization.normalizeCircuit
    (liftInputCircuit (translatedCircuit X.2.1) X.1.2) with hbase
  have hle : Fintype.card (ExpandedNode base) ≤ 5 * (3 * n + 2) :=
    normalized_expandedNode_card_le X
  have huniform : 5 * (3 * n + 19) ≤ 2 ^ uniformRouteDimension n :=
    Nat.le_pow_clog (by norm_num) _
  have hgrow : 2 ^ uniformRouteDimension n ≤ 2 ^ blockedRouteDimension m n :=
    Nat.pow_le_pow_right (by norm_num) (uniformRouteDimension_le_blockedRouteDimension hm n)
  have htarget : 5 * (3 * n + 19) ≤ 2 ^ blockedRouteDimension m n := huniform.trans hgrow
  have hpad : blockRoutePadCount m X.2.1 X.1.2 =
      2 ^ blockedRouteDimension m n - Fintype.card (ExpandedNode base) := by
    rw [blockRoutePadCount_def, ← hbase]
    exact max_eq_right (by omega)
  have hsum : Fintype.card (ExpandedNode base) + blockRoutePadCount m X.2.1 X.1.2 =
      2 ^ blockedRouteDimension m n := by
    rw [hpad]
    omega
  exact CircuitPadding.appendCircuit_routeDimension_eq_of_card base
    (blockRoutePadCount m X.2.1 X.1.2) hsum

/-- **The §6.2 factorization is available on the `m`-divisibly padded instance.**

This is the hypothesis `m * h = RouteDimension C` that
`PCP.BGHSV04.Fanout.BlockRegrouping`'s general-`m` declarations take: the padded Circuit Value
instance carries an `m`-block name of height `blockHeight m n`. -/
theorem blockPaddedTranslatedCircuit_blockFactorization
    {n : ℕ} (m : ℕ) (hm : 0 < m) (X : CircuitValueInput n) :
    m * blockHeight m n = RouteDimension (blockPaddedTranslatedCircuit m X.2.1 X.1.2) :=
  (blockPaddedTranslatedCircuit_routeDimension_eq m hm X).symm

/-- **The general-`m` §6.2 statement for a padded Circuit Value instance.**

Combining `blockPaddedTranslatedCircuit_blockFactorization` with
`exists_fullStructuredCktSatBlocked`: a satisfiable Circuit Value instance yields a legal
Structured-CktSAT instance whose node names are `m` field coordinates carrying `blockHeight m n`
bits each — so the arithmetization lives in `MvPolynomial (Fin m) F` for a field of `𝔽₂`-dimension
only `blockHeight m n`, not `uniformRouteDimension n`. -/
theorem exists_blockPadded_fullStructuredCktSat
    {n : ℕ} (m : ℕ) (hm : 0 < m) (X : CircuitValueInput n) (hC : X.2.1.Satisfiable) :
    ∃ gateTable : Fin (5 * RouteDimension (blockPaddedTranslatedCircuit m X.2.1 X.1.2)) →
        (Fin (m * blockHeight m n) → ZMod 2) →
          PaddedGateOf (blockPaddedTranslatedCircuit m X.2.1 X.1.2),
      ∃ assignmentTable : Fin (5 * RouteDimension (blockPaddedTranslatedCircuit m X.2.1 X.1.2)) →
          (Fin (m * blockHeight m n) → ZMod 2) → (Fin 4 → ZMod 2),
        structuredCktSatLegal (m := m) (h := blockHeight m n)
          (l := 5 * RouteDimension (blockPaddedTranslatedCircuit m X.2.1 X.1.2))
          hm (blockHeight_pos hm n)
          (by
            have := blockPaddedTranslatedCircuit_routeDimension_ge_five m X.2.1 X.1.2
            omega)
          (paddedFourGateRule (F := ZMod 2))
          gateTable assignmentTable :=
  FanoutCircuit.exists_fullStructuredCktSatBlocked
    (C := blockPaddedTranslatedCircuit m X.2.1 X.1.2) hm (blockHeight_pos hm n)
    (blockPaddedTranslatedCircuit_blockFactorization m hm X)
    (blockPaddedTranslatedCircuit_routeDimension_ge_five m X.2.1 X.1.2)
    ((blockPaddedTranslatedCircuit_satisfiable_iff m X.2.1 X.1.2).mpr hC)

end

end StraightLineBridge

end PCP.BGHSV04.TwoIndex

namespace PCP.BGHSV04
section

open PCP.BGHSV04.TwoIndex.StraightLineBridge

noncomputable section

/-- **The `n^{1/m}` query bound of Theorem 3.1 for the bundled verifier over the general-`m`
field.**

The number of bundled symbols the verifier reads,
`bundledPhysicalAlgebraicQueryCount F h = 5|F| + h` (`bundledPhysicalAlgebraicQueryCount_eq`), is
independent of the layer count and of the ambient dimension, so the `n^{1/m}` claim reduces to the
size of the field. If `|F| = 2^(blockHeight m n + c)` (the §6.2 field, the general-`m` counterpart
of `mainConstructField n = GaloisField 2 (uniformRouteDimension n + 14)` for `m = 1`), the query
count `q` satisfies

`q ^ m < (6·2^c)^m · 2^m · (5·(3n + 19))`,

i.e. `q = O_{m,c}(n^{1/m})`, stated in `ℕ` without real exponentiation. At `m = 1` the inequality
only says `q = O(n)`; the content is in the `m`-th power on the left. -/
theorem bundledPhysicalAlgebraicQueryCount_pow_lt_of_blockHeight
    {m c n : ℕ} (hm : 0 < m) (F : Type*) [Fintype F]
    (hF : Fintype.card F = 2 ^ (blockHeight m n + c)) :
    bundledPhysicalAlgebraicQueryCount F (blockHeight m n) ^ m <
      (6 * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by
  have hhF : blockHeight m n ≤ Fintype.card F := by
    rw [hF]
    calc blockHeight m n ≤ 2 ^ blockHeight m n := Nat.le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (blockHeight m n + c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : bundledPhysicalAlgebraicQueryCount F (blockHeight m n) ≤ 6 * Fintype.card F := by
    rw [bundledPhysicalAlgebraicQueryCount_eq]
    omega
  have hpow : bundledPhysicalAlgebraicQueryCount F (blockHeight m n) ^ m ≤
      (6 * Fintype.card F) ^ m := Nat.pow_le_pow_left hq m
  have hcard : (6 * Fintype.card F) ^ m = (6 * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := by
    rw [hF, ← Nat.mul_pow]
    congr 1
    rw [pow_add]
    ring
  have hblock : (2 ^ blockHeight m n) ^ m < 2 ^ m * (5 * (3 * n + 19)) :=
    pow_blockHeight_pow_lt hm n
  have hpos : 0 < (6 * 2 ^ c) ^ m := Nat.pow_pos (by positivity)
  calc bundledPhysicalAlgebraicQueryCount F (blockHeight m n) ^ m
      ≤ (6 * Fintype.card F) ^ m := hpow
    _ = (6 * 2 ^ c) ^ m * (2 ^ blockHeight m n) ^ m := hcard
    _ < (6 * 2 ^ c) ^ m * (2 ^ m * (5 * (3 * n + 19))) := by gcongr

end

end
end PCP.BGHSV04
