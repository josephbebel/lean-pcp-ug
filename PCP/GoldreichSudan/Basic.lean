import PCP.RobustLTC.Basic
import Probability.Events.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Goldreich–Sudan §2: codes, codeword testers and linear conditions

> Oded Goldreich, Madhu Sudan, *Locally Testable Codes and PCPs of Almost-Linear Length*
> (ECCC TR02-050).

This file formalizes §2 ("Formal Setting") of Goldreich–Sudan (GS) and the notions from §3.3
and §5.1 that the later constructions use: codes, distance, codeword testers, `F`-linearity,
systems of linear conditions, and local testability. Words and their distances are
`PCP.RobustLTC.Word`, `PCP.RobustLTC.hammingDistance`, `PCP.RobustLTC.relativeDistance` and
`PCP.RobustLTC.distanceToCode`; probabilities are finite uniform averages
(`Probability.eventProb`).

## Main definitions

* `Code`: a code `Σ^k → Σ^n`, with `Code.codewords`, `Code.minDistance` and
  `Code.distanceFrom`.
* `IsLinearCode`: `F`-linearity of a code.
* `CodewordTester`: a nonadaptive codeword test, with `CodewordTester.localView`.
* `LinearConditions`: GS's `𝓛_{F,m}`, a system of homogeneous linear conditions given by a
  matrix.
* `Sym`, `LinearCodewordTester`: a codeword tester over `Σ = F^ℓ` whose acceptance condition
  on the `q · ℓ` field elements read is a `LinearConditions` value.
* `LocallyTestable`: a code admitting a constant-query codeword test.

## Main results

* `PCP.RobustLTC.hammingDistance_triangle`, `PCP.RobustLTC.relativeDistance_triangle`: the
  triangle inequality.
* `PCP.RobustLTC.relativeDistance_comm`: symmetry of relative distance.
* `PCP.RobustLTC.relativeDistance_prod_eq_avg_block`: the distance of two words indexed by a
  product `I × J` is the average over `i : I` of the distances of their `J`-indexed blocks (used
  in GS Lemma 5.4).
* `Code.minDistance_le`: the minimum distance is at most the distance of any two distinct
  codewords.
* `Code.unique_decode`: two codewords within relative distance `< δ/2` of the same word, in a
  code of minimum distance `≥ δ`, coincide (GS's unique decoder `D₂`).
* `LinearCodewordTester.acceptedCode_isSubmodule`: the words a `LinearCodewordTester` accepts on
  every random string form an `F`-submodule (the "Linearity" requirement of GS §5.1).

## Implementation notes

* `LinearConditions` stores the matrix, not only its kernel. GS define `𝓛_{F,m}` as the set of
  linear subspaces of `F^m`, but Lemma 5.5 takes random linear combinations of the rows of `M`,
  and Lemma 5.4 builds a new system `L_{R₁}` from the conditions checked by `Verdict₁`; both need
  the matrix.
* `CodewordTester` (§2.1) assumes no linearity, as in GS's definition and Theorem 2.2.
* `LinearCodewordTester` is a separate structure whose acceptance condition is a
  `LinearConditions` value, so that Proposition 5.3 can pass the condition `L_ω` checked on coins
  `ω` to an inner verifier.
* `LinearCodewordTester.RejectsFar` has a multiplicative constant `c` and an additive slack `o`,
  matching GS's "rejects with probability `Ω(ε) − o(1)`"; Lemma 3.1 is stated in this form.
-/

namespace PCP.GoldreichSudan
section
open PCP.RobustLTC

open scoped BigOperators

noncomputable section

variable {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
  [DecidableEq Index] [DecidableEq Alphabet]

omit [Fintype Alphabet] in
/-- The Hamming distance satisfies the triangle inequality:
`dist x z ≤ dist x y + dist y z`. -/
theorem _root_.PCP.RobustLTC.hammingDistance_triangle (x y z : Word Index Alphabet) :
    hammingDistance x z ≤ hammingDistance x y + hammingDistance y z := by
  have hsub : (Finset.univ.filter fun i => x i ≠ z i) ⊆
      (Finset.univ.filter fun i => x i ≠ y i) ∪ (Finset.univ.filter fun i => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    push Not at h
    exact hi (h.1.trans h.2)
  calc hammingDistance x z = (Finset.univ.filter fun i => x i ≠ z i).card := rfl
    _ ≤ ((Finset.univ.filter fun i => x i ≠ y i) ∪
          (Finset.univ.filter fun i => y i ≠ z i)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun i => x i ≠ y i).card +
          (Finset.univ.filter fun i => y i ≠ z i).card := Finset.card_union_le _ _
    _ = hammingDistance x y + hammingDistance y z := rfl

omit [Fintype Alphabet] in
/-- The relative Hamming distance satisfies the triangle inequality. -/
theorem _root_.PCP.RobustLTC.relativeDistance_triangle (x y z : Word Index Alphabet) :
    relativeDistance x z ≤ relativeDistance x y + relativeDistance y z := by
  have h := hammingDistance_triangle x y z
  have hR : (hammingDistance x z : ℝ) ≤
      (hammingDistance x y : ℝ) + (hammingDistance y z : ℝ) := by exact_mod_cast h
  unfold relativeDistance
  rw [← add_div]
  gcongr

omit [Fintype Alphabet] [DecidableEq Index] in
/-- The Hamming distance is symmetric. -/
theorem _root_.PCP.RobustLTC.hammingDistance_comm (x y : Word Index Alphabet) :
    hammingDistance x y = hammingDistance y x := by
  unfold hammingDistance
  congr 1
  ext i
  simp [Finset.mem_filter, ne_comm]

omit [Fintype Alphabet] [DecidableEq Index] in
/-- The relative Hamming distance is symmetric. -/
theorem _root_.PCP.RobustLTC.relativeDistance_comm (x y : Word Index Alphabet) :
    relativeDistance x y = relativeDistance y x := by
  unfold relativeDistance
  rw [hammingDistance_comm]

omit [Fintype Alphabet] [DecidableEq Index] in
/-- The relative distance of two words indexed by a product `I × J` equals the average, over
`i : I`, of the relative distances of their `J`-indexed blocks (used in GS Lemma 5.4). -/
theorem _root_.PCP.RobustLTC.relativeDistance_prod_eq_avg_block
    {I J : Type*} [Fintype I] [Fintype J] (x y : I × J → Alphabet) :
    relativeDistance x y
      = Probability.avg fun i : I => relativeDistance (fun j => x (i, j)) (fun j => y (i, j)) := by
  classical
  have hsum : hammingDistance x y =
      ∑ i : I, hammingDistance (fun j => x (i, j)) (fun j => y (i, j)) := by
    unfold hammingDistance
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
  have hsumR : (hammingDistance x y : ℝ) =
      ∑ i : I, (hammingDistance (fun j => x (i, j)) (fun j => y (i, j)) : ℝ) := by
    exact_mod_cast hsum
  unfold relativeDistance Probability.avg
  rw [Fintype.card_prod, hsumR, Nat.cast_mul, ← Finset.sum_div, div_div]
  ring

end
end
end PCP.GoldreichSudan

namespace PCP.GoldreichSudan
section

open scoped BigOperators

/-- Words of length `Index` over `Alphabet` (GS's `Σ^n`), as `PCP.RobustLTC.Word`. -/
abbrev Word (Index Alphabet : Type*) := PCP.RobustLTC.Word Index Alphabet

variable {Index Alphabet : Type*} [Fintype Index] [Fintype Alphabet]
  [DecidableEq Index] [DecidableEq Alphabet]

noncomputable section

/-- **A code** (GS §2.1): a map `C : Σ^k → Σ^n`, i.e. `encode : (Fin k →
Alphabet) → (Fin n → Alphabet)`. -/
structure Code (Alphabet : Type*) (k n : ℕ) where
  /-- The encoding map `Σ^k → Σ^n`. -/
  encode : (Fin k → Alphabet) → (Fin n → Alphabet)

namespace Code

variable {k n : ℕ}

/-- The set of codewords, i.e. the range of `encode`. -/
def codewords (C : Code Alphabet k n) : Set (Fin n → Alphabet) :=
  Set.range C.encode

/-- **The distance of a code** (GS §2.1): the minimum relative distance between the encodings of
two distinct messages, `min_{a ≠ b} Δ(C(a), C(b))`, as a fraction of `n`. -/
noncomputable def minDistance [DecidableEq (Fin n)]
    [Nonempty (Fin k → Alphabet)] (C : Code Alphabet k n) : ℝ := by
  classical
  exact
    let candidates :=
      (Finset.univ : Finset ((Fin k → Alphabet) × (Fin k → Alphabet))).filter
        (fun p => p.1 ≠ p.2)
    if h : candidates.Nonempty then
      candidates.inf' h (fun p => PCP.RobustLTC.relativeDistance (C.encode p.1) (C.encode p.2))
    else 0

/-- The minimum distance is at most the relative distance of the encodings of two distinct
messages. -/
theorem minDistance_le [DecidableEq (Fin n)] [Nonempty (Fin k → Alphabet)]
    (C : Code Alphabet k n) {a b : Fin k → Alphabet} (hab : a ≠ b) :
    C.minDistance ≤ PCP.RobustLTC.relativeDistance (C.encode a) (C.encode b) := by
  classical
  unfold minDistance
  dsimp only
  have hmem : (a, b) ∈ (Finset.univ : Finset ((Fin k → Alphabet) × (Fin k → Alphabet))).filter
      (fun p => p.1 ≠ p.2) := by simp [hab]
  split
  · next h =>
      exact Finset.inf'_le _ hmem
  · next h =>
      exact (h ⟨(a, b), hmem⟩).elim

/-- **The distance of a word from a code** (GS §2.1): the minimum relative
distance from `w` to a codeword, `min_a Δ(w, C(a))`. This is `PCP.RobustLTC.distanceToCode`
applied to `C.codewords`. -/
noncomputable def distanceFrom [DecidableEq (Fin n)]
    (C : Code Alphabet k n) (w : Fin n → Alphabet) : ℝ :=
  PCP.RobustLTC.distanceToCode C.codewords w

/-- **Unique decoding** (GS's `D₂`): two codewords of a code with minimum
distance at least `δ`, each within relative distance `< δ / 2` of the same word `w`, must
coincide. This is the fact `D₂` is used for: `D₂(X) = x` is well-defined exactly because no two
distinct codewords can both be within the decoding radius `δ / 2` of `X`. -/
theorem unique_decode [DecidableEq (Fin n)] [Nonempty (Fin k → Alphabet)]
    (C : Code Alphabet k n) {δ : ℝ} (hδ : δ ≤ C.minDistance) {a b : Fin k → Alphabet}
    {w : Fin n → Alphabet}
    (ha : PCP.RobustLTC.relativeDistance (C.encode a) w < δ / 2)
    (hb : PCP.RobustLTC.relativeDistance (C.encode b) w < δ / 2) :
    a = b := by
  by_contra hne
  have hmin : δ ≤ PCP.RobustLTC.relativeDistance (C.encode a) (C.encode b) :=
    hδ.trans (C.minDistance_le hne)
  have htri := PCP.RobustLTC.relativeDistance_triangle (C.encode a) w (C.encode b)
  rw [PCP.RobustLTC.relativeDistance_comm w (C.encode b)] at htri
  linarith

end Code

/-- **`F`-linearity of a code** (GS): the individual `Σ`-elements in the
codeword sequence are `F`-linear combinations of the `F`-elements in the message, i.e. `encode`
is `F`-linear coordinatewise: `C(a•p + b•q) = a•C(p) + b•C(q)`. -/
def IsLinearCode {F : Type*} [Field F] {k n : ℕ} (C : Code F k n) : Prop :=
  ∀ (a b : F) (p q : Fin k → F), C.encode (a • p + b • q) = a • C.encode p + b • C.encode q

/-- **A codeword tester** (GS §2.1): a randomized, nonadaptive oracle machine that, given oracle
access to `w : Fin n → Alphabet`, queries `queryCount` positions and accepts or rejects. It accepts
every codeword on every random string, and rejects a word at distance at least `ε` from the code
with probability at least `rejectRate ε`; the function `rejectRate` stands for GS's
`Ω(ε) − o(1)`.

This is the general notion of §2.1, with no linearity assumed; `LinearCodewordTester` is the
linear version used from §3.3 on. -/
structure CodewordTester (Alphabet : Type*) [Fintype Alphabet] [DecidableEq Alphabet]
    {n : ℕ} (C : Set (Fin n → Alphabet)) (queryCount : ℕ) (Rand : Type*) [Fintype Rand]
    (rejectRate : ℝ → ℝ) where
  /-- The (nonadaptive) query positions, as a function of the random string. -/
  query : Rand → Fin queryCount → Fin n
  /-- The acceptance predicate on the answer tuple. -/
  accept : Rand → (Fin queryCount → Alphabet) → Prop
  /-- **Accepting codewords**: every codeword is accepted with probability 1,
  i.e. for every random string. -/
  completeness : ∀ w ∈ C, ∀ R, accept R (fun i => w (query R i))
  /-- **Rejection of non-codewords**: a word at relative distance at least
  `ε` from the code is rejected with probability at least `rejectRate ε`. -/
  soundness : ∀ (w : Fin n → Alphabet) (ε : ℝ),
    ε ≤ PCP.RobustLTC.distanceToCode C w →
    rejectRate ε ≤ Probability.eventProb (fun R => ¬ accept R (fun i => w (query R i)))

namespace CodewordTester

variable {n : ℕ} {C : Set (Fin n → Alphabet)} {queryCount : ℕ} {Rand : Type*} [Fintype Rand]
  {rejectRate : ℝ → ℝ}

/-- The local answer table read by a codeword tester on word `w` and random string `R`. -/
def localView (T : CodewordTester Alphabet C queryCount Rand rejectRate)
    (w : Fin n → Alphabet) (R : Rand) : Fin queryCount → Alphabet :=
  fun i => w (T.query R i)

/-- `completeness`, restated via `localView`. -/
theorem completeness_localView (T : CodewordTester Alphabet C queryCount Rand rejectRate)
    (w : Fin n → Alphabet) (hw : w ∈ C) (R : Rand) :
    T.accept R (T.localView w R) :=
  T.completeness w hw R

/-- `soundness`, restated via `localView`. -/
theorem soundness_localView (T : CodewordTester Alphabet C queryCount Rand rejectRate)
    (w : Fin n → Alphabet) {ε : ℝ} (hε : ε ≤ PCP.RobustLTC.distanceToCode C w) :
    rejectRate ε ≤ Probability.eventProb (fun R => ¬ T.accept R (T.localView w R)) :=
  T.soundness w ε hε

end CodewordTester

/-- **Local testability** (GS): the code has a codeword test making `queryCount` queries whose
rejection rate is `c · ε` for some `c > 0` (the `Ω(ε)` bound of GS §2.1, without the `o(1)`
slack). -/
def LocallyTestable {n k : ℕ} (C : Code Alphabet k n) (queryCount : ℕ) : Prop :=
  ∃ (Rand : Type) (_ : Fintype Rand) (c : ℝ), 0 < c ∧
    Nonempty (CodewordTester Alphabet C.codewords queryCount Rand (fun ε => c * ε))

/-! ## Linear conditions and linear codeword testers (§3.3 Notes, §5.1) -/

/-- **`𝓛_{F,m}`** (GS): a system of homogeneous `F`-linear conditions on `F^m`, given by a matrix
`M ∈ F^{m×m}`; the conditions are `L = {x | Mx = 0}`. The matrix is stored because Lemma 5.5
takes random linear combinations of its rows and Lemma 5.4 builds new systems from it. -/
structure LinearConditions (F : Type*) [Field F] (m : ℕ) where
  /-- The matrix `M` defining the conditions `Mx = 0`. -/
  matrix : Matrix (Fin m) (Fin m) F

namespace LinearConditions

variable {F : Type*} [Field F] {m : ℕ}

/-- `x` satisfies the conditions `L`, i.e. `Mx = 0`. -/
def Sat (L : LinearConditions F m) (x : Fin m → F) : Prop :=
  L.matrix.mulVec x = 0

/-- The solution set of `L`, the kernel of `M`, as a submodule of `F^m`. -/
def carrier (L : LinearConditions F m) : Submodule F (Fin m → F) :=
  LinearMap.ker (Matrix.mulVecLin L.matrix)

@[simp]
theorem sat_iff_mem_carrier (L : LinearConditions F m) (x : Fin m → F) :
    L.Sat x ↔ x ∈ L.carrier := by
  simp [Sat, carrier, LinearMap.mem_ker]

/-- The conditions are homogeneous: the zero vector always satisfies them. -/
@[simp]
theorem zero_sat (L : LinearConditions F m) : L.Sat 0 := by
  simp [Sat]

/-- `Sat` is closed under addition. -/
theorem sat_add {L : LinearConditions F m} {x y : Fin m → F} (hx : L.Sat x) (hy : L.Sat y) :
    L.Sat (x + y) := by
  rw [sat_iff_mem_carrier] at hx hy ⊢
  exact L.carrier.add_mem hx hy

/-- `Sat` is closed under scalar multiplication. -/
theorem sat_smul {L : LinearConditions F m} (a : F) {x : Fin m → F} (hx : L.Sat x) :
    L.Sat (a • x) := by
  rw [sat_iff_mem_carrier] at hx ⊢
  exact L.carrier.smul_mem a hx

end LinearConditions

/-- `Σ = F^ℓ` (GS §5.1's alphabet). -/
abbrev Sym (F : Type*) (ℓ : ℕ) := Fin ℓ → F

/-- **A linear codeword tester** (GS §3.3 Notes, and the "Queries and Linearity" part of
Definition 5.1): a codeword tester over `Σ = F^ℓ` making `q` queries, whose acceptance condition
on the `q · ℓ` field elements read is a `LinearConditions` system. Proposition 5.3 and Lemma 5.4
use the matrix `L_ω` checked on coins `ω`. -/
structure LinearCodewordTester (F : Type*) [Field F] (n ℓ q : ℕ)
    (Rand : Type*) [Fintype Rand] where
  /-- The `q` query positions (each reading a full `Σ = F^ℓ` symbol), as a function of the
  random string. -/
  query : Rand → Fin q → Fin n
  /-- The linear conditions checked on coins `R`, i.e. GS's `L_R`. -/
  cond : Rand → LinearConditions F (q * ℓ)

namespace LinearCodewordTester

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n ℓ q : ℕ} {Rand : Type*}
  [Fintype Rand]

/-- The `q · ℓ` field elements read on coins `R`: the `q` queried `Σ`-symbols, concatenated. -/
def view (T : LinearCodewordTester F n ℓ q Rand) (w : Fin n → Sym F ℓ) (R : Rand) :
    Fin (q * ℓ) → F :=
  fun i => w (T.query R (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- The map `w ↦ view w R` as an `F`-linear map, for fixed `R`. -/
def viewLin (T : LinearCodewordTester F n ℓ q Rand) (R : Rand) :
    (Fin n → Sym F ℓ) →ₗ[F] (Fin (q * ℓ) → F) where
  toFun w := T.view w R
  map_add' w w' := by ext i; simp [view]
  map_smul' a w := by ext i; simp [view]

omit [Fintype F] [DecidableEq F] in
theorem viewLin_apply (T : LinearCodewordTester F n ℓ q Rand) (R : Rand) (w : Fin n → Sym F ℓ) :
    T.viewLin R w = T.view w R := rfl

/-- The acceptance predicate: `w` is accepted on coins `R` iff the read-off field elements
satisfy the linear conditions `cond R`. -/
def accepts (T : LinearCodewordTester F n ℓ q Rand) (w : Fin n → Sym F ℓ) (R : Rand) : Prop :=
  (T.cond R).Sat (T.view w R)

/-- The rejection probability of a word `w`. -/
def rejProb (T : LinearCodewordTester F n ℓ q Rand) (w : Fin n → Sym F ℓ) : ℝ :=
  Probability.eventProb fun R => ¬ T.accepts w R

/-- **Perfect completeness**: every word of `C` is accepted on every random
string. -/
def PerfectCompleteness (T : LinearCodewordTester F n ℓ q Rand) (C : Set (Fin n → Sym F ℓ)) :
    Prop :=
  ∀ w ∈ C, ∀ R, T.accepts w R

/-- **Rejection of far words, `Ω(ε) − o(1)`**: every word `w` is rejected with probability at
least `c` times its distance from `C`, minus the additive slack `o`. GS Lemma 3.1 is stated in this
form. -/
def RejectsFar (T : LinearCodewordTester F n ℓ q Rand) (C : Set (Fin n → Sym F ℓ)) (c o : ℝ) :
    Prop :=
  ∀ w, c * PCP.RobustLTC.distanceToCode C w - o ≤ T.rejProb w

omit [Fintype F] [DecidableEq F] in
/-- **GS §5.1's "Linearity" requirement**: the set of words accepted on every random string is an
`F`-submodule. -/
theorem acceptedCode_isSubmodule (T : LinearCodewordTester F n ℓ q Rand) :
    ∃ S : Submodule F (Fin n → Sym F ℓ), (S : Set (Fin n → Sym F ℓ)) = {w | ∀ R, T.accepts w R} := by
  refine ⟨⨅ R, Submodule.comap (T.viewLin R) (T.cond R).carrier, ?_⟩
  ext w
  simp only [Submodule.coe_iInf, Set.mem_iInter, SetLike.mem_coe, Submodule.mem_comap,
    Set.mem_ofPred_eq, viewLin_apply, ← LinearConditions.sat_iff_mem_carrier, accepts]

end LinearCodewordTester

end
end
end PCP.GoldreichSudan
