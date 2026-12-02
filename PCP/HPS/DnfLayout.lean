import PCP.HPS.RawProgram

/-!
# The DNF layout realizing an arbitrary Boolean predicate

This file fixes the straight-line layout of the disjunctive-normal-form circuit for a predicate
`P : (Fin k → Bool) → Bool` (`k ≥ 1`), and assembles it as a `PCP.RawProgram k`.  The semantics
is proved in `PCP.HPS.CircuitOfPredicate`.

Variable layout (`k ≥ 1` throughout; gate `t` defines variable `k + t`):

* `0, …, k-1` — the inputs `x₀, …, x_{k-1}`;
* `k + i` — the negated input `¬xᵢ`, for `i < k`;
* `2k` — the constant `false`, as `x₀ ∧ ¬x₀`;
* `2k + 1` — the constant `true`, as `¬false`;
* one block of `k + 2` variables per truth-table row `a < 2 ^ k`, starting at
  `rowBase k a = 2k + 2 + a·(k+2)`: `k` chained conjunctions accumulating "the input equals row
  `a`", then a negation `¬(P a ∧ ⋯)`, then one conjunction accumulating the negated disjunction
  over all rows so far;
* the last variable `rowBase k (2 ^ k)` negates the accumulator, giving `P` itself.
-/

namespace PCP.HPS

namespace DnfCircuit

open scoped Nat

noncomputable section

/-- A bijection between row indices and Boolean inputs on `k` bits. -/
def rowEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  (finFunctionFinEquiv (m := 2) (n := k)).symm.trans
    (Equiv.piCongrRight fun _ : Fin k => finTwoEquiv)

/-- The `a`-th row of the truth table, and the all-`false` input for `a ≥ 2 ^ k`. -/
def row (k a : ℕ) : Fin k → Bool :=
  if h : a < 2 ^ k then rowEquiv k ⟨a, h⟩ else fun _ => false

/-- Coordinate `j` of a Boolean input, as a total function of `j : ℕ`. -/
def bitOf {k : ℕ} (inp : Fin k → Bool) (j : ℕ) : Bool :=
  if h : j < k then inp ⟨j, h⟩ else false

/-- Variable index of the literal of row `a` in coordinate `j`. -/
def litIdx (k a j : ℕ) : ℕ := if bitOf (row k a) j then j else k + j

theorem litIdx_lt {k : ℕ} (a j : ℕ) (hj : j < k) : litIdx k a j < 2 * k := by
  unfold litIdx
  split_ifs <;> omega

/-- Variable index of the first gate of the block for row `a`. -/
def rowBase (k a : ℕ) : ℕ := 2 * k + 2 + a * (k + 2)

theorem rowBase_succ (k a : ℕ) : rowBase k (a + 1) = rowBase k a + (k + 2) := by
  unfold rowBase; ring

/-- Number of gates in the row region. -/
def rowGateCount (k : ℕ) : ℕ := 2 ^ k * (k + 2)

/-- Total number of gates of the DNF layout: `2^k·(k+2) + k + 3`. -/
def gateCount (k : ℕ) : ℕ := k + 3 + rowGateCount k

/-- The gate of the block for row `a` at offset `j`, defining variable `v = rowBase k a + j`. -/
def rowGate (k : ℕ) (P : (Fin k → Bool) → Bool) (a j v : ℕ) : RawGate :=
  if j < k then .and (if j = 0 then 2 * k + 1 else v - 1) (litIdx k a j)
  else if j = k then .not (if P (row k a) then v - 1 else 2 * k)
  else .and (if a = 0 then 2 * k + 1 else v - (k + 2)) (v - 1)

/-- The gate defining variable `k + t` in the DNF layout. -/
def gateAt (k : ℕ) (P : (Fin k → Bool) → Bool) (t : ℕ) : RawGate :=
  if t < k then .not t
  else if t = k then .and 0 k
  else if t = k + 1 then .not (2 * k)
  else if t = k + 2 + rowGateCount k then .not (k + t - 1)
  else rowGate k P ((t - (k + 2)) / (k + 2)) ((t - (k + 2)) % (k + 2)) (k + t)

theorem rowGate_maxRef_lt {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) (a j v : ℕ)
    (hj : j < k + 2) (hv : v = rowBase k a + j) : (rowGate k P a j v).maxRef < v := by
  have hc : 0 ≤ a * (k + 2) := Nat.zero_le _
  unfold rowGate
  split_ifs with h1 h2 h3 h4
  · have := litIdx_lt (k := k) a j h1
    show max (2 * k + 1) (litIdx k a j) < v
    simp only [Nat.max_lt]
    unfold rowBase at hv
    omega
  · have := litIdx_lt (k := k) a j h1
    show max (v - 1) (litIdx k a j) < v
    simp only [Nat.max_lt]
    unfold rowBase at hv
    omega
  · show v - 1 < v
    unfold rowBase at hv
    omega
  · show 2 * k < v
    unfold rowBase at hv
    omega
  · show max (2 * k + 1) (v - 1) < v
    simp only [Nat.max_lt]
    unfold rowBase at hv
    omega
  · show max (v - (k + 2)) (v - 1) < v
    simp only [Nat.max_lt]
    unfold rowBase at hv
    omega

theorem rowGate_andDistinct {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) (a j v x y : ℕ)
    (hj : j < k + 2) (hv : v = rowBase k a + j) (hg : rowGate k P a j v = .and x y) : x ≠ y := by
  have hc : 0 ≤ a * (k + 2) := Nat.zero_le _
  unfold rowGate at hg
  unfold rowBase at hv
  split_ifs at hg with h1 h2 h3 h4
  · have := litIdx_lt (k := k) a j h1
    rw [RawGate.and.injEq] at hg
    omega
  · have := litIdx_lt (k := k) a j h1
    rw [RawGate.and.injEq] at hg
    omega
  · have hzero : a * (k + 2) = 0 := by simp [h4]
    rw [RawGate.and.injEq] at hg
    omega
  · rw [RawGate.and.injEq] at hg
    omega

theorem rowOffset_lt {k a j : ℕ} (ha : a < 2 ^ k) (hj : j < k + 2) :
    a * (k + 2) + j < rowGateCount k := by
  have h : (a + 1) * (k + 2) ≤ 2 ^ k * (k + 2) := Nat.mul_le_mul_right _ ha
  have h' : (a + 1) * (k + 2) = a * (k + 2) + (k + 2) := by ring
  unfold rowGateCount
  omega

/-- Identification of the gate at a row-region index. -/
theorem gateAt_row {k : ℕ} (P : (Fin k → Bool) → Bool) {a j : ℕ} (ha : a < 2 ^ k)
    (hj : j < k + 2) :
    gateAt k P (k + 2 + (a * (k + 2) + j)) = rowGate k P a j (rowBase k a + j) := by
  have hb := rowOffset_lt ha hj
  have hcomm : a * (k + 2) + j = j + (k + 2) * a := by ring
  have hdiv : (a * (k + 2) + j) / (k + 2) = a := by
    rw [hcomm, Nat.add_mul_div_left _ _ (show 0 < k + 2 by omega), Nat.div_eq_of_lt hj,
      Nat.zero_add]
  have hmod : (a * (k + 2) + j) % (k + 2) = j := by
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold gateAt
  split_ifs with h1 h2 h3 h4
  · exact absurd h1 (by omega)
  · exact absurd h2 (by omega)
  · exact absurd h3 (by omega)
  · exact absurd h4 (by omega)
  · rw [show k + 2 + (a * (k + 2) + j) - (k + 2) = a * (k + 2) + j by omega, hdiv, hmod,
      show k + (k + 2 + (a * (k + 2) + j)) = rowBase k a + j by unfold rowBase; ring]

/-- Every gate index outside the four special regions is a row-region index. -/
theorem exists_row_of_lt {k t : ℕ} (h2 : k + 2 ≤ t) (hne : t ≠ k + 2 + rowGateCount k)
    (ht : t < gateCount k) :
    ∃ a j, a < 2 ^ k ∧ j < k + 2 ∧ t = k + 2 + (a * (k + 2) + j) := by
  have hs : t - (k + 2) < rowGateCount k := by unfold gateCount at ht; omega
  refine ⟨(t - (k + 2)) / (k + 2), (t - (k + 2)) % (k + 2), ?_, Nat.mod_lt _ (by omega), ?_⟩
  · exact (Nat.div_lt_iff_lt_mul (by omega)).2 hs
  · have := Nat.div_add_mod (t - (k + 2)) (k + 2)
    rw [Nat.mul_comm] at this
    omega

/-- Gate `i < k` negates input `i`. -/
theorem gateAt_neg {k : ℕ} (P : (Fin k → Bool) → Bool) {i : ℕ} (hi : i < k) :
    gateAt k P i = .not i := by
  unfold gateAt
  split_ifs
  rfl

/-- Gate `k` is the constant `false`. -/
theorem gateAt_false {k : ℕ} (P : (Fin k → Bool) → Bool) (hk : 0 < k) :
    gateAt k P k = .and 0 k := by
  unfold gateAt
  split_ifs <;> first | rfl | exact absurd hk (by omega)

/-- Gate `k + 1` is the constant `true`. -/
theorem gateAt_true {k : ℕ} (P : (Fin k → Bool) → Bool) (hk : 0 < k) :
    gateAt k P (k + 1) = .not (2 * k) := by
  unfold gateAt
  split_ifs <;> first | rfl | exact absurd hk (by omega)

/-- The last gate negates the accumulator. -/
theorem gateAt_output {k : ℕ} (P : (Fin k → Bool) → Bool) (hk : 0 < k) :
    gateAt k P (k + 2 + rowGateCount k) = .not (rowBase k (2 ^ k) - 1) := by
  have hb : k + (k + 2 + rowGateCount k) - 1 = rowBase k (2 ^ k) - 1 := by
    unfold rowBase rowGateCount
    omega
  unfold gateAt
  split_ifs <;> first | rw [hb] | exact absurd hk (by omega)

theorem gateAt_wf {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) (t : ℕ) (ht : t < gateCount k) :
    (gateAt k P t).maxRef < k + t := by
  by_cases h1 : t < k
  · rw [gateAt_neg P h1]
    show t < k + t
    omega
  by_cases h2 : t = k
  · rw [h2, gateAt_false P hk]
    show max 0 k < k + k
    omega
  by_cases h3 : t = k + 1
  · rw [h3, gateAt_true P hk]
    show 2 * k < k + (k + 1)
    omega
  by_cases hout : t = k + 2 + rowGateCount k
  · rw [hout, gateAt_output P hk]
    show rowBase k (2 ^ k) - 1 < k + (k + 2 + rowGateCount k)
    unfold rowBase rowGateCount
    omega
  obtain ⟨a, j, ha, hj, rfl⟩ := exists_row_of_lt (by omega) hout ht
  rw [gateAt_row P ha hj]
  have := rowGate_maxRef_lt hk P a j (rowBase k a + j) hj rfl
  unfold rowBase at this ⊢
  omega

theorem gateAt_andDistinct {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) (t x y : ℕ)
    (ht : t < gateCount k) (hg : gateAt k P t = .and x y) : x ≠ y := by
  by_cases h1 : t < k
  · rw [gateAt_neg P h1] at hg
    exact absurd hg (by simp)
  by_cases h2 : t = k
  · rw [h2, gateAt_false P hk, RawGate.and.injEq] at hg
    omega
  by_cases h3 : t = k + 1
  · rw [h3, gateAt_true P hk] at hg
    exact absurd hg (by simp)
  by_cases hout : t = k + 2 + rowGateCount k
  · rw [hout, gateAt_output P hk] at hg
    exact absurd hg (by simp)
  obtain ⟨a, j, ha, hj, rfl⟩ := exists_row_of_lt (by omega) hout ht
  rw [gateAt_row P ha hj] at hg
  exact rowGate_andDistinct hk P a j (rowBase k a + j) x y hj rfl hg

/-- The DNF straight-line program computing `P`. -/
def prog {k : ℕ} (hk : 0 < k) (P : (Fin k → Bool) → Bool) : RawProgram k where
  numGates := gateCount k
  gate := gateAt k P
  wf := gateAt_wf hk P
  andDistinct := fun t a b ht hgt => gateAt_andDistinct hk P t a b ht hgt
  out := rowBase k (2 ^ k)
  out_lt := by
    unfold rowBase gateCount rowGateCount
    omega

end

end DnfCircuit

end PCP.HPS
