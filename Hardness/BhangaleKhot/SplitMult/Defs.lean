import Hardness.BhangaleKhot.Poly.AcceptedLabels
import Hardness.BhangaleKhot.StrongValue

/-!
# Bhangale–Khot split, as a computable map on encoded games

`bkSplitMult : MultWeightedGame → MultWeightedGame` is the generic (Step 1) split of an encoded
game whose `A`-side alphabet is `2^ℓ`, in the shape expected of a `2`-to-`1` XOR game
(`XorPairShape`).  Every definition is plain `ℕ` / `Bool` arithmetic with no choice: labels are
read as bit vectors, `par x σ` is the parity of `popcount (x &&& σ)`.

Copies of an `A`-vertex `a`: `(a, x, b)` with `x < sA`, `b ∈ {0,1}`, at index
`a * (2 * sA) + 2 * x + b`; edges `(e, x, b)` likewise.  The label alphabet of every copy is
`Fin sB` (the new `sA' = sB' = sB`); label `i` of the copy `(·, x, b)` stands for the `A`-label
`ins x b i`, an explicit bijection `[0, 2^(ℓ-1)) → {σ : par x σ = b}`.

Edges whose `x` does not separate the two fibre points (`sep = false`) get multiplicity `0` and the
identity constraint, so the output stays a unique game.
-/

namespace Hardness.BhangaleKhot.Poly

open UniqueGames.DKKMS

/-- Fuelled parity (structural recursion; `fuel = x` always suffices). -/
def parAux : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, x, σ => if x = 0 then false else xor (decide (x % 2 = 1 ∧ σ % 2 = 1)) (parAux f (x / 2) (σ / 2))

/-- Parity of the number of common set bits of `x` and `σ`. -/
def par (x σ : ℕ) : Bool := parAux x x σ

/-- Fuelled lowest-set-bit index (structural recursion). -/
def lowBitAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else if x % 2 = 1 then 0 else lowBitAux f (x / 2) + 1

/-- Index of the lowest set bit of `x`; `0` for `x = 0`. -/
def lowBit (x : ℕ) : ℕ := lowBitAux x x

/-- `i` with a `0` bit inserted at position `p`. -/
def insZero (p i : ℕ) : ℕ := i / 2 ^ p * 2 ^ (p + 1) + i % 2 ^ p

/-- `σ` with bit `p` deleted (bits above shift down). -/
def delBit (p σ : ℕ) : ℕ := σ / 2 ^ (p + 1) * 2 ^ p + σ % 2 ^ p

/-- The explicit bijection `[0, 2^(ℓ-1)) → {σ < 2^ℓ : par x σ = b}` (for `0 ≠ x < 2^ℓ`): insert a
`0` bit at `lowBit x`, then set that bit to `b xor par x σ0`. -/
def ins (x : ℕ) (b : Bool) (i : ℕ) : ℕ :=
  insZero (lowBit x) i + (if xor b (par x (insZero (lowBit x) i)) then 2 ^ lowBit x else 0)

/-- Inverse of `ins`: delete bit `lowBit x`. -/
def del (x σ : ℕ) : ℕ := delBit (lowBit x) σ

/-- `τ_e`: the xor of the first two `A`-labels (increasing) accepted against `B`-label `0`;
`0` if there are fewer than two. -/
def pairDiff (Q : MultWeightedGame) (e : Fin Q.nE) : ℕ :=
  match (List.range Q.sA).filter (fun σ => accNat Q e σ 0) with
  | a :: b :: _ => a ^^^ b
  | _ => 0

/-- Does the copy `x` separate the fibre of edge `e`? -/
def sep (Q : MultWeightedGame) (e : Fin Q.nE) (x : ℕ) : Bool := par x (pairDiff Q e)

/-! ### Index arithmetic -/

/-- The number of edges of the split game, `nE' = nE * (2 * sA)`. -/
def nE' (Q : MultWeightedGame) : ℕ := Q.nE * (2 * Q.sA)
/-- The number of `A`-vertices of the split game, `nA' = nA * (2 * sA)`. -/
def nA' (Q : MultWeightedGame) : ℕ := Q.nA * (2 * Q.sA)

/-- The index `a * (2 sA) + 2 x + b` (vertex or edge copy). -/
def copyIdx (sA a x : ℕ) (b : Bool) : ℕ := a * (2 * sA) + 2 * x + b.toNat

/-- The base index (`/`) of a copy index. -/
def baseOf (sA k : ℕ) : ℕ := k / (2 * sA)
/-- The `x` of a copy index. -/
def xOf (sA k : ℕ) : ℕ := k % (2 * sA) / 2
/-- The `b` of a copy index (`k % 2`, as `2 ∣ 2 * sA`). -/
def bOf (k : ℕ) : Bool := decide (k % 2 = 1)

theorem two_mul_pos_of_lt {n sA k : ℕ} (h : k < n * (2 * sA)) : 0 < 2 * sA := by
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at h
  simp at h

theorem baseOf_lt {Q : MultWeightedGame} (k : Fin (nE' Q)) : baseOf Q.sA k < Q.nE := by
  have hp := two_mul_pos_of_lt k.2
  exact (Nat.div_lt_iff_lt_mul hp).2 k.2

/-- The original edge of a split edge index. -/
def edgeOf (Q : MultWeightedGame) (k : Fin (nE' Q)) : Fin Q.nE := ⟨baseOf Q.sA k, baseOf_lt k⟩

theorem xOf_lt (sA k : ℕ) (hp : 0 < 2 * sA) : xOf sA k < sA := by
  unfold xOf
  have := Nat.mod_lt k hp
  omega

theorem copyIdx_lt {sA nA a x : ℕ} {b : Bool} (ha : a < nA) (hx : x < sA) :
    copyIdx sA a x b < nA * (2 * sA) := by
  unfold copyIdx
  have hb : b.toNat ≤ 1 := by cases b <;> simp
  have : (a + 1) * (2 * sA) ≤ nA * (2 * sA) := Nat.mul_le_mul_right _ ha
  nlinarith

/-! ### The split game -/

/-- Multiplicity table of the split game: the copy `(e, x, b)` has the multiplicity of `e` if `x`
separates the fibre of `e`, and `0` otherwise. -/
def mult' (Q : MultWeightedGame) (k : Fin (nE' Q)) : ℕ :=
  Q.mult (edgeOf Q k) * (if sep Q (edgeOf Q k) (xOf Q.sA k) then 1 else 0)

/-- Left endpoint table of the split game: the copy `(e, x, b)` goes to the copy
`(left e, x, b)`. -/
def leftIdx' (Q : MultWeightedGame) (k : Fin (nE' Q)) : ℕ :=
  copyIdx Q.sA (Q.leftIdx (edgeOf Q k)) (xOf Q.sA k) (bOf k)

/-- Right endpoint table of the split game: the right endpoint of the original edge. -/
def rightIdx' (Q : MultWeightedGame) (k : Fin (nE' Q)) : ℕ := Q.rightIdx (edgeOf Q k)

/-- Constraint table of the split game: on a separating copy, label `i` is read as the `A`-label
`ins x b i`; on a non-separating copy, the identity constraint. -/
def acc' (Q : MultWeightedGame) (k : Fin (nE' Q)) (i j : Fin Q.sB) : Bool :=
  if sep Q (edgeOf Q k) (xOf Q.sA k) then accNat Q (edgeOf Q k) (ins (xOf Q.sA k) (bOf k) i) j
  else decide (i.val = j.val)

theorem leftIdx'_lt (Q : MultWeightedGame) (k : Fin (nE' Q)) : leftIdx' Q k < nA' Q := by
  have hp := two_mul_pos_of_lt k.2
  exact copyIdx_lt (Q.leftIdx_lt _) (xOf_lt _ _ hp)

/-- The split game, given positive total mass. -/
def splitCore (Q : MultWeightedGame) (h : 0 < ∑ k, mult' Q k) : MultWeightedGame where
  nA := nA' Q
  nB := Q.nB
  sA := Q.sB
  sB := Q.sB
  nE := nE' Q
  leftIdx := leftIdx' Q
  rightIdx := rightIdx' Q
  mult := mult' Q
  acc := acc' Q
  leftIdx_lt := leftIdx'_lt Q
  rightIdx_lt := fun _ => Q.rightIdx_lt _
  total_pos := h

/-- A fixed fallback game (off-promise totality). -/
def fallbackGame : MultWeightedGame := MultWeightedGame.trivial

/-- **The split.**  Off-promise (zero total mass after splitting) returns `fallbackGame`. -/
def bkSplitMult (Q : MultWeightedGame) : MultWeightedGame :=
  if h : 0 < ∑ k, mult' Q k then splitCore Q h else fallbackGame

/-! ### Shape predicates -/

/-- The encoded form of "`2`-to-`1` with fibres `{σ, σ ⊕ τ_e}`", `sA = 2^ℓ`, `sB = 2^(ℓ-1)`. -/
def XorPairShape (Q : MultWeightedGame) (ell : ℕ) : Prop :=
  1 ≤ ell ∧ Q.sA = 2 ^ ell ∧ Q.sB = 2 ^ (ell - 1) ∧
    ∀ e, ∃ f : Fin Q.sA → Fin Q.sB, (∀ σ j, Q.acc e σ j = true ↔ f σ = j) ∧
      ∃ τ : ℕ, τ ≠ 0 ∧ τ < Q.sA ∧
        ∀ σ σ' : Fin Q.sA, (f σ = f σ' ↔ (σ'.val = σ.val ∨ σ'.val = σ.val ^^^ τ))

/-- Strong completeness at deficiency `δ`: labelings of both sides and a set `RA` of `A`-vertices of
left-marginal mass at most `δ` such that every positive-mass edge at a vertex outside `RA` is
accepted.  This matches `toWeighted.strongValue` via `labelA`/`labelB` of
`UniqueGames.DKKMS.WeightedGame.Assignment`. -/
def StrongYesA (Q : MultWeightedGame) (δ : ℝ) : Prop :=
  ∃ (labA : Fin Q.nA → Fin Q.sA) (labB : Fin Q.nB → Fin Q.sB) (RA : Finset (Fin Q.nA)),
    (∑ e ∈ Finset.univ.filter (fun e => (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA) ∈ RA),
        (Q.mult e : ℝ)) ≤ δ * ((∑ e, Q.mult e : ℕ) : ℝ) ∧
    ∀ e, 0 < Q.mult e → (⟨Q.leftIdx e, Q.leftIdx_lt e⟩ : Fin Q.nA) ∉ RA →
      Q.acc e (labA ⟨Q.leftIdx e, Q.leftIdx_lt e⟩) (labB ⟨Q.rightIdx e, Q.rightIdx_lt e⟩) = true

/-! ### Sanity checks -/

example : ∀ x ∈ List.range 16, x ≠ 0 → ∀ i ∈ List.range 8, ∀ b : Bool,
    par x (ins x b i) = b := by decide
example : ∀ x ∈ List.range 16, x ≠ 0 → ∀ i ∈ List.range 8, ∀ b : Bool,
    del x (ins x b i) = i := by decide
example : ∀ x ∈ List.range 16, x ≠ 0 → ∀ s ∈ List.range 16,
    ins x (par x s) (del x s) = s := by decide
example : ∀ x ∈ List.range 16, x ≠ 0 → ∀ i ∈ List.range 8, ∀ b : Bool,
    ins x b i < 16 := by decide

/-- Tiny XOR-shaped game: `sA = 4`, `sB = 2`, one edge, `f σ = σ / 2`.  The map `σ / 2`
identifies `{0,1}` and `{2,3}`, so the fibres are `{σ, σ ⊕ 1}` and `τ = 1`. -/
def toyGame : MultWeightedGame where
  nA := 1
  nB := 1
  sA := 4
  sB := 2
  nE := 1
  leftIdx := fun _ => 0
  rightIdx := fun _ => 0
  mult := fun _ => 3
  acc := fun _ σ j => decide (σ.val / 2 = j.val)
  leftIdx_lt := fun _ => Nat.zero_lt_one
  rightIdx_lt := fun _ => Nat.zero_lt_one
  total_pos := by simp

-- pairDiff = 0 ^^^ 1 = 1; sep x = par x 1 = x % 2.  Copies x = 1, 3 separate.
/-- The unique edge of `toyGame`. -/
def e0 : Fin toyGame.nE := ⟨0, by decide⟩
example : pairDiff toyGame e0 = 1 := by decide
example : (List.range 4).map (fun x => sep toyGame e0 x) = [false, true, false, true] := by decide
example : nE' toyGame = 8 ∧ nA' toyGame = 8 := by decide
example : (bkSplitMult toyGame).nE = 8 ∧ (bkSplitMult toyGame).nA = 8 ∧
    (bkSplitMult toyGame).sA = 2 ∧ (bkSplitMult toyGame).sB = 2 ∧
    (bkSplitMult toyGame).nB = 1 := by decide
-- mult table: edge index 2x+b, nonzero exactly at x ∈ {1,3} (indices 2,3,6,7), value 3
example : (List.range 8).map (fun k => if h : k < nE' toyGame then mult' toyGame ⟨k, h⟩ else 0)
    = [0, 0, 3, 3, 0, 0, 3, 3] := by decide
-- left endpoints 2x+b
example : (List.range 8).map (fun k => if h : k < nE' toyGame then leftIdx' toyGame ⟨k, h⟩ else 0)
    = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
-- acc at x = 1, b = 0 (k = 2): σ ∈ {0,2} (par 1 σ = 0); i=0 -> σ=0 -> f=0, i=1 -> σ=2 -> f=1
example : (List.range 2).map (fun i => (List.range 2).map (fun j => accNat toyGame e0 (ins 1 false i) j))
    = [[true, false], [false, true]] := by decide
-- x = 1, b = 1: σ ∈ {1,3}; f = 0, 1: also a permutation
example : (List.range 2).map (fun i => (List.range 2).map (fun j => accNat toyGame e0 (ins 1 true i) j))
    = [[true, false], [false, true]] := by decide
-- non-separating copy x = 0 or 2: identity constraint
example : (List.finRange 2).map (fun i => (List.finRange 2).map (fun j =>
    acc' toyGame ⟨0, by decide⟩ (i : Fin toyGame.sB) (j : Fin toyGame.sB))) =
    [[true, false], [false, true]] := by decide

end Hardness.BhangaleKhot.Poly
