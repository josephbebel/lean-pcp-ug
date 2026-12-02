import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Span.Defs

import Probability.Average.Basic

/-!
# The BKM balanced multislice: basic definitions

Source: the unpublished notes *The BKM Balanced Multislice: Exact Extremizers, a Constant
Spectral Gap, and Robust Stability*, on the no-self-loop walk on the balanced 3-color multislice
from Braverman, Khot and Minzer, *On Rich 2-to-1 Games*.

Throughout, `N = 6 * n` and `V_n` is the balanced 3-color Johnson multislice: the words
`x : Fin N → Fin 3` in which each of the three colors occurs exactly `2n` times.  The BKM
no-self-loop walk connects `x` to `y` exactly when every coordinate changes color and, for each
ordered pair of distinct colors `(a,b)`, exactly `n` coordinates move from `a` to `b`.

## Main definitions

* `MultiSlice n` -- the balanced multislice `V_n`.
* `IsBKMEdge n x y` -- the BKM no-self-loop edge relation.
* `walkOp n h` -- the normalized adjacency (Markov) operator `T_n`.
* `degreeOneSpace n` -- the centered degree-one subspace `L_1`.
* `innerProd n f g` -- the normalized inner product `E_x[f(x)g(x)]` on `V_n`.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- **The balanced 3-color Johnson multislice `V_n`.**

Words `x : Fin (6n) → Fin 3` in which every color `a ∈ {0,1,2}` occurs on exactly `2n`
coordinates. -/
def MultiSlice (n : ℕ) : Type :=
  { x : Fin (6 * n) → Fin 3 // ∀ a : Fin 3, (Finset.univ.filter (fun i => x i = a)).card = 2 * n }

namespace MultiSlice

instance instFintype {n : ℕ} : Fintype (MultiSlice n) := by
  classical
  exact Subtype.fintype _

instance instDecidableEq {n : ℕ} : DecidableEq (MultiSlice n) := by
  classical
  infer_instance

end MultiSlice

/-- **The BKM no-self-loop edge relation.**

`x` and `y` (as raw color words on `Fin (6n)`) are BKM-adjacent when, for every ordered pair of
distinct colors `(a,b)`, exactly `n` coordinates satisfy `x_i = a` and `y_i = b`.  The six
off-diagonal counts then sum to `6n`, so every coordinate changes color (`isBKMEdge_ne_coord`). -/
def IsBKMEdge (n : ℕ) (x y : Fin (6 * n) → Fin 3) : Prop :=
  ∀ a b : Fin 3, a ≠ b → (Finset.univ.filter (fun i => x i = a ∧ y i = b)).card = n

/-- The BKM edge relation is symmetric: swapping the roles of `x` and `y` swaps each ordered
pair `(a,b)` to `(b,a)`, and the defining condition is quantified over all ordered pairs. -/
lemma isBKMEdge_symm {n : ℕ} {x y : Fin (6 * n) → Fin 3} (h : IsBKMEdge n x y) :
    IsBKMEdge n y x := by
  intro a b hab
  have hba := h b a hab.symm
  have heq : (Finset.univ.filter (fun i => y i = a ∧ x i = b))
      = (Finset.univ.filter (fun i => x i = b ∧ y i = a)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  rw [heq]
  exact hba

/-- **No self-loops (for `n ≥ 1`).**

If `x` were BKM-adjacent to itself, then in particular no coordinate could satisfy both
`x_i = 0` and `x_i = 1`, forcing the count `n` in the definition of `IsBKMEdge` to vanish -- so
the relation is loopless as soon as `n ≥ 1`.  (At `n = 0` the multislice is a single point and
the vacuous relation is reflexive, matching the paper's implicit standing assumption `n ≥ 1`.) -/
lemma isBKMEdge_irrefl {n : ℕ} (hn : 1 ≤ n) (x : Fin (6 * n) → Fin 3) :
    ¬ IsBKMEdge n x x := by
  intro h
  have h01 := h 0 1 (by decide)
  have hpred : ∀ i ∈ (Finset.univ : Finset (Fin (6 * n))), ¬ (x i = (0 : Fin 3) ∧ x i = 1) := by
    intro i _ hi
    obtain ⟨h1, h2⟩ := hi
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hzero : (Finset.univ.filter (fun i => x i = (0 : Fin 3) ∧ x i = 1)).card = 0 := by
    rw [Finset.filter_false_of_mem hpred, Finset.card_empty]
  rw [hzero] at h01
  omega

/-- The number of coordinates carrying the ordered color pair `(a,b)` between `x` and `y`; used in
the double-counting proof of `isBKMEdge_ne_coord`. -/
private def pairCount2 {n : ℕ} (x y : Fin (6 * n) → Fin 3) (a b : Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin (6 * n) => x i = a ∧ y i = b).card

private lemma sum_pairCount2_fixed_left {n : ℕ} (x y : Fin (6 * n) → Fin 3) (b : Fin 3) :
    ∑ c : Fin 3, pairCount2 x y b c
      = (Finset.univ.filter fun i : Fin (6 * n) => x i = b).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := y) (t := (Finset.univ : Finset (Fin 3)))
      (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pairCount2, Finset.filter_filter]

private lemma sum_sum_pairCount2 {n : ℕ} (x y : Fin (6 * n) → Fin 3) :
    ∑ b : Fin 3, ∑ c : Fin 3, pairCount2 x y b c = 6 * n := by
  classical
  have h1 : (Finset.univ : Finset (Fin (6 * n))).card
      = ∑ b : Fin 3, (Finset.univ.filter fun i : Fin (6 * n) => x i = b).card :=
    Finset.card_eq_sum_card_fiberwise (f := x) (t := (Finset.univ : Finset (Fin 3)))
      (fun i _ => Finset.mem_univ _)
  calc ∑ b : Fin 3, ∑ c : Fin 3, pairCount2 x y b c
      = ∑ b : Fin 3, (Finset.univ.filter fun i : Fin (6 * n) => x i = b).card :=
        Finset.sum_congr rfl fun b _ => sum_pairCount2_fixed_left x y b
    _ = (Finset.univ : Finset (Fin (6 * n))).card := h1.symm
    _ = 6 * n := by rw [Finset.card_univ, Fintype.card_fin]

private lemma isBKMEdge_pairCount2_diag_eq_zero {n : ℕ} {x y : Fin (6 * n) → Fin 3}
    (h : IsBKMEdge n x y) (a : Fin 3) : pairCount2 x y a a = 0 := by
  classical
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hsplit : ∀ b : Fin 3, ∑ c : Fin 3, pairCount2 x y b c = pairCount2 x y b b + 2 * n := by
    intro b
    have hcarderase : ((Finset.univ : Finset (Fin 3)).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), hu]
    have hconst : ∀ c ∈ (Finset.univ : Finset (Fin 3)).erase b, pairCount2 x y b c = n := by
      intro c hc
      exact h b c (fun hh => (Finset.mem_erase.1 hc).1 hh.symm)
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) (pairCount2 x y b)
        (Finset.mem_univ b)]
    congr 1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcarderase, smul_eq_mul]
  have hstep : ∑ b : Fin 3, (pairCount2 x y b b + 2 * n) = 6 * n :=
    (Finset.sum_congr rfl fun b _ => (hsplit b).symm).trans (sum_sum_pairCount2 x y)
  rw [Finset.sum_add_distrib, Finset.sum_const, hu, smul_eq_mul] at hstep
  have hsum0 : ∑ b : Fin 3, pairCount2 x y b b = 0 := by omega
  have hnonneg : ∀ b ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ pairCount2 x y b b :=
    fun b _ => Nat.zero_le _
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum0 a (Finset.mem_univ a)

/-- **A BKM edge changes every coordinate.** By double counting, the six
off-diagonal `pairCount2` values already sum to `6n = N`, forcing every diagonal `pairCount2`
value (in particular the one witnessed by `x i = y i`) to vanish. -/
lemma isBKMEdge_ne_coord {n : ℕ} {x y : Fin (6 * n) → Fin 3} (h : IsBKMEdge n x y)
    (i : Fin (6 * n)) : x i ≠ y i := by
  classical
  intro heq
  have hz := isBKMEdge_pairCount2_diag_eq_zero h (x i)
  have hmem : i ∈ (Finset.univ.filter fun i' : Fin (6 * n) => x i' = x i ∧ y i' = x i) := by
    simp [heq]
  have hpos : 0 < pairCount2 x y (x i) (x i) := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

/-- Some color of `Fin 3` differs from both `a` and `b`. -/
lemma thirdColor_sdiff_nonempty (a b : Fin 3) :
    ((Finset.univ : Finset (Fin 3)) \ ({a, b} : Finset (Fin 3))).Nonempty := by
  apply Finset.sdiff_nonempty_of_card_lt_card
  have h1 : ({a, b} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two
  have h2 : (Finset.univ : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- **The third color.**  For `a ≠ b` in `Fin 3`, `thirdColor a b` is the unique color different
from both; for `a = b` it is the least color different from `a`.  It gives the forced
triangle-completion `z` of a BKM edge `x ~ y`. -/
def thirdColor (a b : Fin 3) : Fin 3 :=
  ((Finset.univ : Finset (Fin 3)) \ ({a, b} : Finset (Fin 3))).min' (thirdColor_sdiff_nonempty a b)

lemma thirdColor_mem (a b : Fin 3) :
    thirdColor a b ∈ (Finset.univ : Finset (Fin 3)) \ ({a, b} : Finset (Fin 3)) :=
  Finset.min'_mem _ _

/-- `thirdColor a b` differs from `a`. -/
lemma thirdColor_ne_left (a b : Fin 3) : thirdColor a b ≠ a := by
  have hmem := thirdColor_mem a b
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
  exact fun h => hmem.2 (Or.inl h)

/-- `thirdColor a b` differs from `b`. -/
lemma thirdColor_ne_right (a b : Fin 3) : thirdColor a b ≠ b := by
  have hmem := thirdColor_mem a b
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hmem
  exact fun h => hmem.2 (Or.inr h)

/-- **The neighbor set of a vertex**: the vertices BKM-adjacent to `x`. -/
def neighbors (n : ℕ) (x : MultiSlice n) : Finset (MultiSlice n) := by
  classical
  exact Finset.univ.filter (fun y => IsBKMEdge n x.1 y.1)

/-- **`T_n`, the normalized adjacency (Markov) operator of the BKM walk.**

`walkOp n h x` is the average of `h` over the BKM-neighbors of `x`, so constant functions are
fixed by `T_n` at every vertex with a neighbor. -/
def walkOp (n : ℕ) (h : MultiSlice n → ℝ) (x : MultiSlice n) : ℝ :=
  Probability.avgOn (neighbors n x) h

/-- **The normalized inner product on `V_n`.**

`innerProd n f g = E_x[f(x) g(x)]`, the uniform average of the pointwise product. The spectral
statements about `T_n` and the triangle-incidence operator `triangleIncidence` of
`Slice.BKM.Gap.Triangle` are expressed in this inner product. -/
def innerProd (n : ℕ) (f g : MultiSlice n → ℝ) : ℝ :=
  Probability.avg (fun x => f x * g x)

/-- **The centered coordinate-color indicator.**

`coordIndicator n i a = 1[x_i = a] - 1/3`, a generator of the degree-one space `L_1`. -/
def coordIndicator (n : ℕ) (i : Fin (6 * n)) (a : Fin 3) : MultiSlice n → ℝ :=
  fun x => (if x.1 i = a then (1 : ℝ) else 0) - 1 / 3

/-- **`L_1`, the centered degree-one multislice space.**

The span of the centered coordinate-color indicators `coordIndicator n i a`, `i ∈ Fin (6n)`,
`a ∈ Fin 3`. -/
def degreeOneSpace (n : ℕ) : Submodule ℝ (MultiSlice n → ℝ) :=
  Submodule.span ℝ (Set.range (fun p : Fin (6 * n) × Fin 3 => coordIndicator n p.1 p.2))

/-- **The (normalized) measure of a subset of `V_n`.** -/
def measure (n : ℕ) (A : Finset (MultiSlice n)) : ℝ :=
  (A.card : ℝ) / (Fintype.card (MultiSlice n) : ℝ)

/-- **The `{0,1}`-valued indicator function of a subset of `V_n`.** -/
def indicatorFn (n : ℕ) (A : Finset (MultiSlice n)) : MultiSlice n → ℝ :=
  fun x => if x ∈ A then (1 : ℝ) else 0

/-- **A dictator color class**: `{x : x_i = a}`. -/
def dictator (n : ℕ) (i : Fin (6 * n)) (a : Fin 3) : Finset (MultiSlice n) := by
  classical
  exact Finset.univ.filter (fun x => x.1 i = a)

/-- **Independence** of a subset `A ⊆ V_n` with respect to the BKM edge relation. -/
def isIndependent (n : ℕ) (A : Finset (MultiSlice n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ IsBKMEdge n x.1 y.1

/-- The empty set is (vacuously) independent. -/
lemma isIndependent_empty (n : ℕ) : isIndependent n (∅ : Finset (MultiSlice n)) :=
  fun x hx => absurd hx (Finset.notMem_empty x)

end Slice.BKM.Gap
