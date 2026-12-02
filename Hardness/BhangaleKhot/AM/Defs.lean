import Hardness.BhangaleKhot.Poly.UGView
import Hardness.BhangaleKhot.Poly.Target
import Hardness.BhangaleKhot.Poly.Rounding
import Hardness.BhangaleKhot.AM.PairwiseIndependent

/-!
# The Austrin–Mossel reduction of Bhangale–Khot §6 as an explicit map on encoded unique games

`amMult D ε L η Q` is the `P`-CSP that §6 of Bhangale–Khot, *UG-hardness to NP-hardness by Losing
Half*, builds from the unique game `Q` (alphabet `[L]`) following Austrin–Mossel,
*Approximation Resistant Predicates from Pairwise Independence*.  It is written as a
`WeightedTupleInstance` of arity `k`:

* **variables**: `Fin (nB · q^(L-1))`, the pair `(v, r)` with `v` a `B`-vertex and `r` the index of
  a fold class of `[q]^L` (`repOf x = (x_{i+1} - x_0)_{i < L-1}` read in base `q`).  A folded
  assignment `f(v, x + α·1) = f(v, x) + α` is determined by its values on the representatives
  (`gFold`, `gUnfold` in `Hardness.BhangaleKhot.AM.Bridge`);
* **constraints**: `Fin (nA · (nE^k · (q^k)^L))`, a triple `(u, e, z)` with `u` a left vertex, `e`
  a `k`-tuple of edges and `z ∈ ([q]^k)^L` the noise string.  Slot `j` reads the variable
  `(right e_j, repOf y^j)` with literal offset `y^j_0`, where `y^j_i = z_{π_j(i)}^j` and
  `π_j(i) = firstA Q e_j i` (the computed permutation of `Q.toUG`);
* **weights**: the exact weight `leftMass(u) · ∏ⱼ w(e_j)/leftMass(u) · ∏ᵢ ν(z_i)` is the rational
  `numV / denV` (`numV = M_u · ∏ⱼ [left e_j = u] mult e_j · ρ_num z`, `denV = M · M_u^k · ρ_den z`);
  it is rounded at precision `N = c₀(η) · #constraints + 1` to `⌊N · numV / denV⌋`, which
  moves every CSP value by at most `η` (`core_bridge` in `Hardness.BhangaleKhot.AM.Bridge`).

The parameters the map reads (`D`, `ε`, `η`) are rational, and `k`, `q`, `L` are fixed.  The map
uses no choice: the permutation is `firstA` and the numberings are `finFunctionFinEquiv`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.Poly.Apps.AM

open UniqueGames.DKKMS BhangaleKhot.Poly BhangaleKhot.PairwiseIndependent

/-- A balanced pairwise-independent distribution on `P⁻¹(1)` with rational weights: the weights
are nonnegative, sum to `1`, vanish off `P⁻¹(1)`, every one-coordinate marginal is uniform on
`[q]`, and every two-coordinate marginal is uniform on `[q]²`. -/
structure PairwiseDistQ (k q : ℕ) (P : (Fin k → Fin q) → Bool) where
  weight : (Fin k → Fin q) → ℚ
  nonneg : ∀ t, 0 ≤ weight t
  total : ∑ t, weight t = 1
  supp : ∀ t, weight t ≠ 0 → P t = true
  balanced : ∀ (j : Fin k) (a : Fin q),
    ∑ t, (if t j = a then weight t else 0) = 1 / (q : ℚ)
  pairwise : ∀ (i j : Fin k), i ≠ j → ∀ a b : Fin q,
    ∑ t, (if t i = a ∧ t j = b then weight t else 0) = 1 / (q : ℚ) ^ 2

variable {k q : ℕ} {P : (Fin k → Fin q) → Bool}

/-- The real distribution of a rational one. -/
def PairwiseDistQ.toReal (D : PairwiseDistQ k q P) : PairwiseDist k q P where
  weight t := (D.weight t : ℝ)
  nonneg t := by exact_mod_cast D.nonneg t
  total := by exact_mod_cast D.total
  supp t h := D.supp t (by exact_mod_cast h)
  balanced j a := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (D.balanced j a)
    simpa [apply_ite (fun x : ℚ => (x : ℝ))] using h
  pairwise i j hij a b := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (D.pairwise i j hij a b)
    simpa [apply_ite (fun x : ℚ => (x : ℝ))] using h

@[simp] theorem PairwiseDistQ.toReal_weight (D : PairwiseDistQ k q P) (t : Fin k → Fin q) :
    D.toReal.weight t = (D.weight t : ℝ) := rfl

/-! ## The noise law and its table -/

/-- The per-coordinate tuple law `(1-ε) 𝒟 + ε · uniform`, rational. -/
def nuQ (D : PairwiseDistQ k q P) (ε : ℚ) (t : Fin k → Fin q) : ℚ :=
  (1 - ε) * D.weight t + ε / (q : ℚ) ^ k

theorem nuQ_cast (D : PairwiseDistQ k q P) (ε : ℚ) (t : Fin k → Fin q) :
    (nuQ D ε t : ℝ) = noisyWeight D.toReal (ε : ℝ) t := by
  unfold nuQ noisyWeight
  push_cast
  rfl

/-- The number of noise strings `z ∈ ([q]^k)^L`. -/
def nZ (k q L : ℕ) : ℕ := (q ^ k) ^ L

/-- Noise strings, numbered. -/
def zEquiv (k q L : ℕ) : (Fin L → Fin k → Fin q) ≃ Fin (nZ k q L) :=
  (Equiv.arrowCongr (Equiv.refl _) finFunctionFinEquiv).trans finFunctionFinEquiv

/-- The noise string with a given number. -/
def zFun {k q L : ℕ} (z : Fin (nZ k q L)) : Fin L → Fin k → Fin q :=
  fun i => finFunctionFinEquiv.symm ((finFunctionFinEquiv.symm z : Fin L → Fin (q ^ k)) i)

theorem zFun_eq {k q L : ℕ} (z : Fin (nZ k q L)) : zFun z = (zEquiv k q L).symm z := rfl

theorem zFun_val {k q L : ℕ} (z : Fin (nZ k q L)) (i : Fin L) (j : Fin k) :
    (zFun z i j : ℕ) = z / (q ^ k) ^ (i : ℕ) % q ^ k / q ^ (j : ℕ) % q := by
  unfold zFun
  rw [finFunctionFinEquiv_symm_apply_val]
  exact congrArg (fun x => x / q ^ (j : ℕ) % q)
    (finFunctionFinEquiv_symm_apply_val (m := q ^ k) (n := L) z i)

/-- The weight `∏ᵢ ν(z_i)` of a noise string. -/
def rhoQ (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (z : Fin (nZ k q L)) : ℚ :=
  ∏ i, nuQ D ε (zFun z i)

/-- Numerator of `rhoQ` (a constant table of the map). -/
def rhoNum (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (z : Fin (nZ k q L)) : ℕ :=
  (rhoQ D ε L z).num.toNat

/-- Denominator of `rhoQ` (a constant table of the map). -/
def rhoDen (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) (z : Fin (nZ k q L)) : ℕ :=
  (rhoQ D ε L z).den

/-! ## Reading the unique game -/

/-- Total multiplicity `M`. -/
def mTot (Q : MultWeightedGame) : ℕ := ∑ e, Q.mult e

/-- Left multiplicity `M_u`. -/
def mAt (Q : MultWeightedGame) (u : ℕ) : ℕ := ∑ e, if Q.leftIdx e = u then Q.mult e else 0

/-- The `k`-tuple of edges with a given number. -/
def eFun (Q : MultWeightedGame) (k : ℕ) (x : Fin (Q.nE ^ k)) : Fin k → Fin Q.nE :=
  finFunctionFinEquiv.symm x

/-- The number of constraints. -/
def nCon (k q L : ℕ) (Q : MultWeightedGame) : ℕ := Q.nA * (Q.nE ^ k * nZ k q L)

section Decode

variable {L : ℕ} {Q : MultWeightedGame}

/-- The left vertex of a constraint. -/
def cU (c : Fin (nCon k q L Q)) : Fin Q.nA := (finProdFinEquiv.symm c).1

/-- The edge-tuple number of a constraint. -/
def cE (c : Fin (nCon k q L Q)) : Fin (Q.nE ^ k) :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).1

/-- The noise-string number of a constraint. -/
def cZ (c : Fin (nCon k q L Q)) : Fin (nZ k q L) :=
  (finProdFinEquiv.symm (finProdFinEquiv.symm c).2).2

end Decode

/-- An `A`-label clamped into `Fin L` (the identity on `[0, L)`). -/
def clampL (L : ℕ) [NeZero L] (p : ℕ) : Fin L := if h : p < L then ⟨p, h⟩ else 0

/-- `i + 1` as an element of `Fin L`, for `i < L - 1`. -/
def succL {L : ℕ} (i : Fin (L - 1)) : Fin L := ⟨i + 1, by have := i.2; omega⟩

/-- The string `y_i = z_{π(i)}^j` that slot `j` reads on edge `e`, with `π(i) = firstA Q e i`. -/
def yv (Q : MultWeightedGame) (L : ℕ) [NeZero L] (e : Fin Q.nE) (z : Fin (nZ k q L))
    (j : Fin k) : Fin L → Fin q :=
  fun i => zFun z (clampL L (firstA Q e i)) j

/-- **The fold class of `x ∈ [q]^L`**: `(x_{i+1} - x_0)_{i<L-1}` read in base `q`. -/
def repOf {L : ℕ} [NeZero L] (y : Fin L → Fin q) : Fin (q ^ (L - 1)) :=
  finFunctionFinEquiv (fun i : Fin (L - 1) => y (succL i) - y 0)

/-! ## The map -/

section Map

variable (D : PairwiseDistQ k q P) (ε : ℚ) (L : ℕ) [NeZero L] (η : ℚ) (Q : MultWeightedGame)

/-- Slot `j`'s variable: `(right e_j, repOf y^j)` as an index of `Fin (nB · q^(L-1))`. -/
def tupV (c : Fin (nCon k q L Q)) (j : Fin k) : ℕ :=
  (finProdFinEquiv (⟨Q.rightIdx (eFun Q k (cE c) j), Q.rightIdx_lt _⟩,
    repOf (yv Q L (eFun Q k (cE c) j) (cZ c) j)) : Fin (Q.nB * q ^ (L - 1))).val

/-- Slot `j`'s literal offset `y^j_0`. -/
def labV (c : Fin (nCon k q L Q)) (j : Fin k) : ℕ :=
  (yv Q L (eFun Q k (cE c) j) (cZ c) j 0).val

/-- The numerator of a constraint's exact weight. -/
def numV (c : Fin (nCon k q L Q)) : ℕ :=
  mAt Q (cU c) * (∏ j, if Q.leftIdx (eFun Q k (cE c) j) = cU c then
    Q.mult (eFun Q k (cE c) j) else 0) * rhoNum D ε L (cZ c)

/-- The denominator of a constraint's exact weight. -/
def denV (c : Fin (nCon k q L Q)) : ℕ :=
  mTot Q * mAt Q (cU c) ^ k * rhoDen D ε L (cZ c)

/-- The precision factor `c₀ = ⌈2/η⌉ + 1`, a constant of the map. -/
def c0 (η : ℚ) : ℕ := ⌈2 / η⌉₊ + 1

/-- The rounding precision `N = c₀ · #constraints + 1`. -/
def precN : ℕ := c0 η * nCon k q L Q + 1

/-- The rounded multiplicity `⌊N · numV / denV⌋`. -/
def cmultV (c : Fin (nCon k q L Q)) : ℕ := precN (k := k) (q := q) L η Q * numV D ε L Q c / denV D ε L Q c

theorem tupV_lt (c : Fin (nCon k q L Q)) (j : Fin k) : tupV L Q c j < Q.nB * q ^ (L - 1) :=
  Fin.is_lt _

omit [NeZero L] in
theorem vtotal_pos [NeZero q] : 0 < ∑ _v : Fin (Q.nB * q ^ (L - 1)), (1 : ℕ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.mul_pos Q.nB_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) _)

/-- The encoded Austrin–Mossel instance: variables `Fin (nB · q^(L-1))` of multiplicity `1`,
constraints `Fin (nCon k q L Q)` with slots `tupV`, literal offsets `labV` and rounded
multiplicities `cmultV`, given that the rounded total is positive. -/
def amCore [NeZero q] (h : 0 < ∑ c, cmultV D ε L η Q c) : WeightedTupleInstance where
  nV := Q.nB * q ^ (L - 1)
  vmult := fun _ => 1
  nC := nCon k q L Q
  k := k
  tup := tupV L Q
  lab := labV L Q
  cmult := cmultV D ε L η Q
  tup_lt := tupV_lt L Q
  vtotal_pos := vtotal_pos L Q
  ctotal_pos := h

/-- **The Austrin–Mossel map** on encoded unique games: `amCore` when the rounded total
multiplicity is positive, and the one-constraint instance `trivial k` otherwise.  The total is
positive whenever `0 ≤ ε ≤ 1` and `Q` is a unique game with both alphabets of size `L`
(`total_pos`). -/
def amMult [NeZero q] : WeightedTupleInstance :=
  if h : 0 < ∑ c, cmultV D ε L η Q c then amCore D ε L η Q h else WeightedTupleInstance.trivial k

theorem amMult_k [NeZero q] : (amMult D ε L η Q).k = k := by
  unfold amMult
  split_ifs <;> rfl

theorem amMult_eq_core [NeZero q] (h : 0 < ∑ c, cmultV D ε L η Q c) :
    amMult D ε L η Q = amCore D ε L η Q h := by
  unfold amMult
  rw [dite_eq_left h]

end Map

end Hardness.BhangaleKhot.Poly.Apps.AM
